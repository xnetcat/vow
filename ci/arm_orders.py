#!/usr/bin/env python3
"""Checks the order of memory in the runtime for threads on ARM64 (crates/backend/src/a64par.rs) against the
model of the architecture (ARMv8, in the form of its definition in `herd7`). `docs/internals/arm64.md` has the table of the
words that threads share; for each pair of accesses that has to keep an order there is a short program here.
Nothing bad may happen in it, and it has to happen once an order that the table calls needed is taken away.
A processor shows only some of what the model allows, so the stress tests in
`crates/backend/tests/par.rs` cannot show that an order is enough. This can, for the short programs.

    python3 ci/arm_orders.py

It tries every execution of a program: whom each read reads from (rf) and the order
of the writes to each word (co). It keeps those that the model allows:

  internal   acyclic (po on one word | rf | co | fr)
  atomic     no write of another thread between the read and the write of an atomic instruction
  external   acyclic (obs | dob | aob | bob)

Barriers are left out, since the runtime has none. An atomic instruction is a load and a store, as
`ldaxr` and `stlxr` are, and as `casa`, `swpl` and `ldadda` are in the model (which orders more around those that
acquire and release).

Instructions of a thread, as tuples:
  ("W", word, value, rel)            value: a number or a function of the registers (then it depends on them)
  ("R", word, reg, acq)              word: a name or a function of the registers (an address that depends)
  ("RMW", word, reg, f, acq, rel)    f(old, registers) = the new value, or None: it does not store (a failed cas)
  ("IF", regs, f)                    goes on only if f(registers): a branch on those registers

Standard library only."""
import itertools
import sys


class Regs(dict):
    """Registers that remember which of them were read."""
    def __init__(self, *a):
        super().__init__(*a)
        self.used = set()

    def __getitem__(self, k):
        self.used.add(k)
        return super().__getitem__(k)


def unfold(thread, values):
    """All ways a thread can go, given the values that a word may have: lists of events and the registers."""
    done = []

    def go(i, regs, origin, events, ctrl):
        # origin: register -> the event that read it
        if i == len(thread):
            done.append((events, dict(regs)))
            return
        ins = thread[i]
        if ins[0] == "IF":
            r = Regs(regs)
            if ins[2](r):
                go(i + 1, regs, origin, events, ctrl | {origin[x] for x in ins[1] if x in origin})
            return
        r = Regs(regs)
        word = ins[1](r) if callable(ins[1]) else ins[1]
        if word is None:
            return
        addr = {origin[x] for x in r.used if x in origin}
        n = len(events)
        if ins[0] == "W":
            r = Regs(regs)
            v = ins[2](r) if callable(ins[2]) else ins[2]
            data = {origin[x] for x in r.used if x in origin}
            e = dict(k="W", w=word, v=v, a=False, l=ins[3], addr=addr, data=data, ctrl=set(ctrl), rmw=None)
            go(i + 1, regs, origin, events + [e], ctrl)
        elif ins[0] == "R":
            for v in values[word]:
                e = dict(k="R", w=word, v=v, a=ins[3], l=False, addr=addr, data=set(), ctrl=set(ctrl), rmw=None)
                go(i + 1, {**regs, ins[2]: v}, {**origin, ins[2]: n}, events + [e], ctrl)
        else:
            for v in values[word]:
                r = Regs(regs)
                new = ins[3](v, r)
                data = {origin[x] for x in r.used if x in origin}
                e = dict(k="R", w=word, v=v, a=ins[4], l=False, addr=addr, data=set(), ctrl=set(ctrl), rmw=None)
                evs = events + [e]
                if new is not None:
                    evs = evs + [dict(k="W", w=word, v=new, a=False, l=ins[5], addr=addr, data=data | {n}, ctrl=set(ctrl), rmw=n)]
                go(i + 1, {**regs, ins[2]: v}, {**origin, ins[2]: n}, evs, ctrl)

    go(0, {}, {}, [], set())
    return done


def acyclic(n, edges):
    out = [[] for _ in range(n)]
    into = [0] * n
    for a, b in edges:
        out[a].append(b)
        into[b] += 1
    todo = [i for i in range(n) if into[i] == 0]
    seen = 0
    while todo:
        a = todo.pop()
        seen += 1
        for b in out[a]:
            into[b] -= 1
            if into[b] == 0:
                todo.append(b)
    return seen == n


def allowed(threads, start, bad):
    """An execution in which bad(registers of all threads, final memory) holds, or None. Also how many were looked at."""
    values = {w: {v} for w, v in start.items()}
    # The values that can be written: no chain of them is longer than the number of writes.
    for _ in range(sum(map(len, threads))):
        ways = [unfold(t, values) for t in threads]
        new = {w: set(vs) for w, vs in values.items()}
        for way in ways:
            for events, _ in way:
                for e in events:
                    if e["k"] == "W":
                        new[e["w"]].add(e["v"])
        if new == values:
            break
        values = new
    ways = [unfold(t, values) for t in threads]
    looked = 0
    for combo in itertools.product(*ways):
        events, po, regs, tid = [], [], [], []
        for w, v in start.items():
            events.append(dict(k="W", w=w, v=v, a=False, l=False, addr=set(), data=set(), ctrl=set(), rmw=None))
            tid.append(-1)
        first = []
        for t, (evs, rg) in enumerate(combo):
            base = len(events)
            first.append(base)
            regs.append(rg)
            for e in evs:
                e = dict(e)
                for f in ("addr", "data", "ctrl"):
                    e[f] = {x + base for x in e[f]}
                if e["rmw"] is not None:
                    e["rmw"] += base
                events.append(e)
                tid.append(t)
            po += [(i, j) for i in range(base, len(events)) for j in range(i + 1, len(events))]
        n = len(events)
        reads = [i for i in range(n) if events[i]["k"] == "R"]
        writes = {w: [i for i in range(n) if events[i]["k"] == "W" and events[i]["w"] == w] for w in start}
        choices = [[j for j in writes[events[i]["w"]] if events[j]["v"] == events[i]["v"]] for i in reads]
        if any(not c for c in choices):
            continue
        # What does not depend on rf and co.
        fixed = []
        for i, j in po:
            a, b = events[i], events[j]
            if (a["l"] and b["a"]) or a["a"] or b["l"]:
                fixed.append((i, j))
            if i in b["addr"] or i in b["data"] or (i in b["ctrl"] and b["k"] == "W"):
                fixed.append((i, j))
            if b["k"] == "W":
                fixed += [(x, j) for x in a["addr"]]  # addr; po; [W]
            if b["rmw"] == i:
                fixed.append((i, j))
        poloc = [(i, j) for i, j in po if events[i]["w"] == events[j]["w"]]
        orders = [[(ws[0],) + p for p in itertools.permutations(ws[1:])] for ws in writes.values()]
        for co_choice in itertools.product(*orders):
            place = {}
            co = []
            for order in co_choice:
                for k, e in enumerate(order):
                    place[e] = k
                co += [(order[k], order[k + 1]) for k in range(len(order) - 1)]
            following = {a: b for a, b in co}
            if any(tid[a] == tid[b] >= 0 and a > b for order in co_choice for a, b in itertools.combinations(order, 2)):
                continue
            for rf_choice in itertools.product(*choices):
                looked += 1
                rf = list(zip(rf_choice, reads))
                fr = [(r, following[w]) for w, r in rf if w in following]
                ok = True
                for w, r in rf:  # atomic: the write comes right after what was read, among those of others
                    for j in range(r + 1, min(r + 2, n)):
                        if events[j]["rmw"] == r and any(place[w] < place[x] < place[j] and tid[x] != tid[j] for x in writes[events[r]["w"]]):
                            ok = False
                if not ok or not acyclic(n, poloc + rf + co + fr):
                    continue
                ext = lambda a, b: tid[a] != tid[b]
                # co and fr are not transitive here; take all pairs for the external ones.
                obs = [(a, b) for a, b in rf if ext(a, b)]
                for order in co_choice:
                    obs += [(a, b) for a, b in itertools.combinations(order, 2) if ext(a, b)]
                for w, r in rf:
                    obs += [(r, x) for x in writes[events[r]["w"]] if place[x] > place[w] and ext(r, x)]
                internal = {r: w for w, r in rf if not ext(w, r)}
                extra = []
                for r, w in internal.items():
                    extra += [(x, r) for x in events[w]["addr"] | events[w]["data"]]  # (addr | data); rfi
                    if events[w]["rmw"] is not None and events[r]["a"]:
                        extra.append((w, r))  # [range(rmw)]; rfi; [A]
                if not acyclic(n, fixed + obs + extra):
                    continue
                memory = {w: events[order[-1]]["v"] for w, order in zip(writes, co_choice)}
                if bad(regs, memory):
                    return (regs, memory), looked
    return None, looked


A, L, N = True, True, False


# ----- The runtime -----
# Each takes the names of the accesses whose order is taken away.

def records(weak):
    """Arguments: written, push (add, releases); take (load acquires, cas acquires), read."""
    o = lambda s: s not in weak
    owner = [("W", "arg", 1, N), ("RMW", "queue", "_", lambda v, r: v + 1, N, o("push"))]
    thief = [("R", "queue", "q", o("look")), ("IF", ["q"], lambda r: r["q"] == 1),
             ("RMW", "queue", "c", lambda v, r: v + 10 if v == r["q"] else None, o("take"), N),
             ("IF", ["c", "q"], lambda r: r["c"] == r["q"]), ("R", "arg", "a", N)]
    return allowed([owner, thief], {"arg": 0, "queue": 0}, lambda r, m: r[1].get("a") == 0)


def second_thief(weak):
    """The same for a thief that reads what another thief left, whose cas does not release."""
    o = lambda s: s not in weak
    owner = [("W", "arg", 1, N), ("RMW", "queue", "_", lambda v, r: 2, N, o("push"))]
    one = [("RMW", "queue", "c", lambda v, r: 12 if v == 2 else None, A, N)]
    two = [("RMW", "queue", "c", lambda v, r: 22 if v == 12 else None, o("take"), N),
           ("IF", ["c"], lambda r: r["c"] == 12), ("R", "arg", "a", N)]
    return allowed([owner, one, two], {"arg": 0, "queue": 0}, lambda r, m: r[2].get("a") == 0)


def results(weak):
    """Results: written, status (swap, releases); the owner's load acquires, read."""
    o = lambda s: s not in weak
    thief = [("W", "res", 1, N), ("RMW", "status", "_", lambda v, r: 1, N, o("done"))]
    owner = [("R", "status", "s", o("await")), ("IF", ["s"], lambda r: r["s"] == 1), ("R", "res", "x", N)]
    return allowed([thief, owner], {"res": 0, "status": 0}, lambda r, m: r[1].get("x") == 0)


def results_when_going_to_sleep(weak):
    """The owner finds out that it is done when it wants to sleep: its cas fails."""
    o = lambda s: s not in weak
    thief = [("W", "res", 1, N), ("RMW", "status", "_", lambda v, r: 1, N, o("done"))]
    owner = [("RMW", "status", "s", lambda v, r: 2 if v == 0 else None, o("sleep"), N), ("IF", ["s"], lambda r: r["s"] == 1), ("R", "res", "x", N)]
    return allowed([thief, owner], {"res": 0, "status": 0}, lambda r, m: r[1].get("x") == 0)


def not_what_comes_after(weak):
    """The owner takes from the thief's queue only what belongs to the call it waits for: a queue word from after the
    end of the call says, with a status read after it, that the call is done."""
    o = lambda s: s not in weak
    thief = [("RMW", "status", "_", lambda v, r: 1, N, o("done")), ("RMW", "queue", "_", lambda v, r: 5, N, o("push"))]
    owner = [("R", "queue", "q", o("await queue")), ("IF", ["q"], lambda r: r["q"] == 5), ("R", "status", "s", A)]
    return allowed([thief, owner], {"queue": 0, "status": 0}, lambda r, m: r[1].get("s") == 0)


def lock(weak):
    """What was written under a lock is there for the next one; the word may be taken by cas or by swap."""
    o = lambda s: s not in weak
    one = [("W", "x", 1, N), ("RMW", "lock", "_", lambda v, r: 0, N, o("unlock"))]
    two = [("RMW", "lock", "l", lambda v, r: 1 if v == 0 else None, o("lock"), N), ("IF", ["l"], lambda r: r["l"] == 0), ("R", "x", "x", N)]
    return allowed([one, two], {"x": 0, "lock": 1}, lambda r, m: r[1].get("x") == 0)


def lock_keeps_inside(weak):
    """Nothing written before an unlock lands in the next owner's part."""
    o = lambda s: s not in weak
    one = [("W", "x", 1, N), ("RMW", "lock", "_", lambda v, r: 0, N, o("unlock"))]
    two = [("RMW", "lock", "l", lambda v, r: 1 if v == 0 else None, o("lock"), N), ("IF", ["l"], lambda r: r["l"] == 0), ("W", "x", 2, N)]
    return allowed([one, two], {"x": 0, "lock": 1}, lambda r, m: r[1].get("l") == 0 and m["x"] == 1)


def push_and_sleep(weak):
    """The push sees that a thread sleeps, or the thread sees the record."""
    o = lambda s: s not in weak
    push = [("RMW", "queue", "_", lambda v, r: v + 1, N, o("push")), ("R", "idle", "i", o("push looks at idle"))]
    sleep = [("RMW", "idle", "_", lambda v, r: v + 1, A, o("to sleep")), ("R", "queue", "q", o("look"))]
    return allowed([push, sleep], {"queue": 0, "idle": 0}, lambda r, m: r[0]["i"] == 0 and r[1]["q"] == 0)


def push_and_sleep_new_block(weak):
    """The same when the pushing thread's block is new: the list of blocks is read after `idle` was written."""
    o = lambda s: s not in weak
    # `made`: the start of the thread, an edge the system gives.
    maker = [("W", "blocks", 1, L), ("W", "made", 1, L)]
    push = [("R", "made", "m", A), ("IF", ["m"], lambda r: r["m"] == 1), ("RMW", "queue", "_", lambda v, r: 1, N, L), ("R", "idle", "i", A)]
    sleep = [("RMW", "idle", "_", lambda v, r: 1, A, o("to sleep")), ("R", "blocks", "b", o("look at blocks"))]
    return allowed([maker, push, sleep], {"blocks": 0, "made": 0, "queue": 0, "idle": 0}, lambda r, m: r[1].get("i") == 0 and r[2]["b"] == 0)


def finder_and_sleeper(weak):
    """One that searched found a record and saw nobody who sleeps; the one that goes to sleep afterwards sees the
    queue as the finder left it."""
    o = lambda s: s not in weak
    finder = [("RMW", "queue", "_", lambda v, r: 7, A, N), ("RMW", "idle", "i", lambda v, r: v + 10, N, o("found"))]
    sleeper = [("RMW", "idle", "i", lambda v, r: v + 1, o("to sleep acquires"), L), ("IF", ["i"], lambda r: r["i"] == 10), ("R", "queue", "q", A)]
    return allowed([finder, sleeper], {"queue": 0, "idle": 0}, lambda r, m: r[1].get("q") == 0)


def token(weak):
    """Who gets a token finds the record it was given for."""
    o = lambda s: s not in weak
    push = [("RMW", "queue", "_", lambda v, r: 1, N, L), ("RMW", "tokens", "_", lambda v, r: v + 1, N, o("give"))]
    woken = [("RMW", "tokens", "t", lambda v, r: v - 1 if v else None, o("get"), N), ("IF", ["t"], lambda r: r["t"] == 1), ("R", "queue", "q", A)]
    return allowed([push, woken], {"queue": 0, "tokens": 0}, lambda r, m: r[1].get("q") == 0)


def pool_started(weak):
    """`POOL` is written by the first push, before a thread of the pool can count itself as sleeping. Who moves that
    one to those that search sees it."""
    o = lambda s: s not in weak
    first = [("W", "pool", 1, N), ("W", "made", 1, L)]
    member = [("R", "made", "m", A), ("IF", ["m"], lambda r: r["m"] == 1), ("RMW", "idle", "_", lambda v, r: 1, N, o("to sleep"))]
    other = [("RMW", "idle", "i", lambda v, r: 2 if v == 1 else None, o("call"), N), ("IF", ["i"], lambda r: r["i"] == 1), ("R", "pool", "p", N)]
    return allowed([first, member, other], {"pool": 0, "made": 0, "idle": 0}, lambda r, m: r[2].get("p") == 0)


def block_again(weak):
    """The last a thread writes to its block comes before what the next user of the block writes."""
    o = lambda s: s not in weak
    old = [("W", "own", 7, N), ("W", "busy", 0, o("not busy"))]
    new = [("R", "busy", "b", N), ("IF", ["b"], lambda r: r["b"] == 0),
           ("RMW", "busy", "c", lambda v, r: 1 if v == 0 else None, o("busy"), N), ("IF", ["c"], lambda r: r["c"] == 0), ("W", "own", 0, N)]
    return allowed([old, new], {"own": 5, "busy": 1}, lambda r, m: r[1].get("c") == 0 and m["own"] == 7)


def new_block(weak):
    """What is in a new block is there for who finds the block in the list: the address depends on the load."""
    o = lambda s: s not in weak
    maker = [("W", "next", 1, N), ("RMW", "blocks", "_", lambda v, r: 1, N, o("insert"))]
    other = [("R", "blocks", "b", o("list")), ("R", lambda r: "next" if r["b"] else None, "n", N)]
    return allowed([maker, other], {"next": 0, "blocks": 0}, lambda r, m: r[1].get("n") == 0)


def own_word(weak):
    """The plain addition of the owner to its queue word loses no take: it has seen the last one."""
    owner = [("RMW", "queue", "a", lambda v, r: v - 1, N, N), ("IF", ["a"], lambda r: r["a"] == 11),
             ("R", "queue", "b", N), ("W", "queue", lambda r: r["b"] + 1, N)]
    thief = [("RMW", "queue", "c", lambda v, r: 11 if v == 1 else None, A, N)]
    return allowed([owner, thief], {"queue": 1}, lambda r, m: r[0].get("a") == 11 and m["queue"] != 11)


# With the orders that each needs, and those that it could do without: the same access needs them in
# another program, or, as for `busy`, they cost nothing and make the reason shorter.
TESTS = [
    (records, ["push"], ["take", "look"]),
    (second_thief, ["push", "take"], []),
    (results, ["done", "await"], []),
    (results_when_going_to_sleep, ["done", "sleep"], []),
    (not_what_comes_after, ["await queue"], ["done"]),
    (lock, ["lock", "unlock"], []),
    (lock_keeps_inside, ["unlock"], ["lock"]),
    (push_and_sleep, ["push", "push looks at idle", "to sleep", "look"], []),
    (push_and_sleep_new_block, ["to sleep", "look at blocks"], []),
    (finder_and_sleeper, ["found"], ["to sleep acquires"]),
    (token, ["give", "get"], []),
    (pool_started, ["call"], ["to sleep"]),
    (block_again, ["not busy"], ["busy"]),
    (new_block, ["insert"], ["list"]),
    (own_word, [], []),
]


def self_test():
    """Known results: message passing, store buffering, load buffering, coherence, IRIW."""
    mp = lambda l, a: allowed([[("W", "x", 1, N), ("W", "y", 1, l)], [("R", "y", "a", a), ("R", "x", "b", N)]], {"x": 0, "y": 0}, lambda r, m: r[1]["a"] == 1 and r[1]["b"] == 0)[0]
    assert mp(N, N) and mp(L, N) and mp(N, A) and not mp(L, A)
    sb = lambda l, a: allowed([[("W", "x", 1, l), ("R", "y", "a", a)], [("W", "y", 1, l), ("R", "x", "b", a)]], {"x": 0, "y": 0}, lambda r, m: r[0]["a"] == 0 and r[1]["b"] == 0)[0]
    assert sb(N, N) and sb(L, N) and sb(N, A) and not sb(L, A)
    lb = lambda a: allowed([[("R", "x", "a", a), ("W", "y", 1, N)], [("R", "y", "b", a), ("W", "x", 1, N)]], {"x": 0, "y": 0}, lambda r, m: r[0]["a"] == 1 and r[1]["b"] == 1)[0]
    assert lb(N) and not lb(A)
    dep = allowed([[("W", "x", 1, N), ("W", "y", 1, L)], [("R", "y", "a", N), ("R", lambda r: "x" if r["a"] else "x", "b", N)]], {"x": 0, "y": 0}, lambda r, m: r[1]["a"] == 1 and r[1]["b"] == 0)[0]
    assert not dep
    ctrl = allowed([[("W", "x", 1, N), ("W", "y", 1, L)], [("R", "y", "a", N), ("IF", ["a"], lambda r: r["a"] == 1), ("R", "x", "b", N)]], {"x": 0, "y": 0}, lambda r, m: r[1].get("b") == 0)[0]
    assert ctrl
    co = allowed([[("W", "x", 1, N)], [("R", "x", "a", N), ("R", "x", "b", N)]], {"x": 0}, lambda r, m: r[1]["a"] == 1 and r[1]["b"] == 0)[0]
    assert not co
    two = allowed([[("RMW", "x", "a", lambda v, r: v + 1, N, N)], [("RMW", "x", "a", lambda v, r: v + 1, N, N)]], {"x": 0}, lambda r, m: m["x"] != 2)[0]
    assert not two
    iriw = allowed([[("W", "x", 1, N)], [("W", "y", 1, N)], [("R", "x", "a", A), ("R", "y", "b", N)], [("R", "y", "a", A), ("R", "x", "b", N)]], {"x": 0, "y": 0},
                   lambda r, m: r[2] == {"a": 1, "b": 0} and r[3] == {"a": 1, "b": 0})[0]
    assert not iriw


def main():
    self_test()
    failures = 0
    for test, needed, spare in TESTS:
        cases = [(set(), False)] + [({k}, True) for k in needed] + [({k}, False) for k in spare]
        looked = 0
        for taken, breaks in cases:
            found, n = test(taken)
            looked += n
            if (found is not None) != breaks:
                failures += 1
                print(f"FAIL {test.__name__} without {sorted(taken) or 'nothing'}: {found or 'nothing bad happens'}")
        print(f"{test.__name__}: {looked} executions, needs {', '.join(needed) or 'nothing'}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
