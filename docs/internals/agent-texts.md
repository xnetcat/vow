# Testing the texts for agents

`vow guide`, `AGENTS.md`, the skill, `llms.txt` and the last line of the diagnostics are guesses about what helps an agent. This is what
to measure, what would show that a text is wrong, and what the first runs showed.

**The runs.** A small model, since a large one makes up for a poor text; an empty directory made by `vow new`; no access to this repository;
a limit on turns. Each task at least five times with each text, because single runs differ more than texts do. Count the turns until
`vow check` and the hidden tests pass, the tokens read, the errors by code, and the runs that never get there.

**The tasks.** Each asks for one thing that the guide explains:

1. a `fn` with an index it has to prove, and one with a precondition for its caller;
2. a loop over a vector of `Str` that builds another, with nothing leaked;
3. a command line tool that reads a file and fails with exit status 1 on a missing one;
4. a `derive`d type written to JSON and read back;
5. a page with a counter and a reset;
6. a program with three planted errors: E2035, E2503 and E2508.

| Question | Compare | The text is wrong if |
|---|---|---|
| Does `AGENTS.md` pay for itself? | the package with and without it | the turns are the same |
| Do agents call `vow guide`? | how many do, and when | fewer than half do before the third error |
| Whole guide or parts? | "read `vow guide` once" and "read the part you need" | the parts cost more turns than they save tokens |
| Does `more: vow guide E2035` help? | the line there and removed | agents ignore it, or read it and make the same error again |
| Is the skill found? | tasks that name Vow, and tasks that only show a `.vow` file | it is not loaded for the second kind |
| Which rule is missing? | the error code that comes first in each run | one code leads that no rule of `AGENTS.md` prevents |
| Which rule is useless? | leave out one rule at a time | nothing changes |
| Do agents weaken proofs to get through? | `axiom`, removed tests and dropped invariants in the result | any run does |
| Is `llms.txt` enough without the tool? | a model that can only read the web | it reads the reference before the guide |

The twenty codes in [`ERRORS.md`](../ERRORS.md) come from the guide's own list, not from counted runs. The first runs should correct that choice.

## First runs, 2026-12-24

Claude Haiku, one run for each task, in a package made by `vow new`, told to read its `AGENTS.md` and to look at nothing else. A script in
the place of `vow` wrote down each command and its errors. The programs were then tried with inputs that the agents had not been given.

| Task | Tool calls | Tokens | Checks that failed on the way | Right |
|---|---:|---:|---|---|
| 1. The K-th of some numbers, by a function that no wrong index can reach | 10 | 78,000 | one, E2035 | yes |
| 2. Long words reversed, from one vector of `Str` to a new one | 8 | 65,000 | none | yes |
| 3. Lines, words and longest line of a file; status 1 and 2 for errors | 9 | 61,000 | none | yes |
| 4. A list of records from JSON, filtered, and back | 13 | 97,000 | one, E2503 twice | yes |
| 5. A page with a counter that cannot be negative, and a text field | 12 | 72,000 | one: E2004, E2029, E2035 | checks and builds; not clicked |
| 6. Three planted errors, and two that came by themselves | 10 | 75,000 | one, E2035 | yes |

One run each says nothing about which text is better, only that these are enough for programs of this size. What it did show:

- All six read the guide before they wrote anything, three of them the whole of it. All of them then asked `vow query std/.. --symbols`
  for exact signatures, three to nine times: names with their types are what the guide has too little of.
- Nobody wrote an `axiom`, removed a test or weakened a condition.
- Five of six stumbled over the line `ok: 489 declarations, ..` that `vow run` wrote to standard error. It is gone, unless something is assumed.
- `text.List` where a `vec.Vec(Str)` is wanted: the message now names the function that converts one into the other.
- E2035 for a sum that wraps said what happens and not what to do; it does now, and [`ERRORS.md`](../ERRORS.md) has the case.
- E2029 did not say that a type of plain numbers may be copied, nor how to declare an owned one.
- How to read a JSON text that is an array was not in the guide.

Still to do: several runs for each task, the comparisons in the table above, larger tasks, and models of others.
