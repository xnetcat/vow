# Tasks for agents

Twelve tasks that a small model gets, with the compiler and the skill and nothing else on Vow. Tests that it does not see say whether what it
hands in is right. They show what an agent stumbles over, and whether a change to the [guide](../../docs/AGENT_GUIDE.md), the
[skill](../../skills/vow/SKILL.md) or a message of the compiler helps.

```sh
python3 bench/agents/run.py --solutions                 # the hidden tests against the solutions here; no model, 40 s
python3 bench/agents/run.py --label mine --jobs 2       # every task once, with `claude -p --model haiku`; it costs quota
python3 bench/agents/run.py --table results/before.json results/after.json
```

## The tasks

| Task | What is asked for | What it needs of Vow |
|---|---|---|
| `digits` | The sum of the digits of a number, for every `i64` | a loop, the smallest number |
| `rle` | Run-length encoding of a text, and back | texts, indices |
| `repair` | A program with three mistakes, to be repaired | the messages |
| `brackets` | Whether brackets match, and the place where they do not | standard input, a stack, exit status |
| `lower` | A binary search that proves its result | invariants, a type with proofs in it |
| `words` | The most frequent words of a file | files, a map, sorting |
| `adults` | JSON in, filtered, JSON out | `derive`, vectors of owned values |
| `cache` | Texts that expire, with a clock that a test can set | services, a map, tests |
| `sums` | The sums of many files, read by four threads | threads, failures |
| `counter` | A page with two buttons | `std/ui.vow` |
| `notes` | An HTTP server that keeps notes | requests, state shared by connections |
| `calc` | A calculator with brackets and exact errors | recursion, overflow |

`tasks/NAME/task.md` is the text that the model gets, `given/` the files it begins with, `hidden/` and [`checks.py`](checks.py) the tests, and
`solution/` one that passes them. CI runs the tests against the solutions.

## How a run goes

- `claude -p --model haiku` starts in a new directory with the files of the task and the skill in `.claude/skills/vow`. It has a shell, may read
  and write files, and gets at most 80 turns and 25 minutes. Settings, notes and other skills of the person who starts it are left out.
- `vow` is a script in front of the compiler that writes down each command, its status and the codes of its errors.
- The run cannot read this checkout ([`closed.py`](closed.py), on Linux). `--hide` names other places with sources of Vow.
- What it hands in is copied and tried with the hidden tests. A program with an `axiom` of its own does not count.
- `results/LABEL.json` has a line for each run: right or not, turns, tokens read and written, which references it opened, the checks that failed
  and their codes. *Read* counts all input tokens of all turns, also those from the cache, so a page that is read early counts again in every
  turn after it.

## Results of 25 December 2026

Claude Haiku 5.5. *Before* is the compiler, the guide and the skill of version 0.1.0. *After* is the state after the changes below, which were made
while the 31 runs went on: `texts` in `results/after.json` says which of three states a run had. Means of the runs of a task.

| Task | before: right | before: turns | before: failed checks | before: read, thousands | after: right | after: turns | after: failed checks | after: read, thousands |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| digits | 2/2 | 11 | 1.0 | 125 | 4/4 | 12 | 1.5 | 231 |
| rle | 2/2 | 20 | 5.0 | 464 | 3/3 | 16 | 4.0 | 346 |
| repair | 2/2 | 11 | 2.0 | 204 | 2/2 | 13 | 2.0 | 156 |
| brackets | 2/2 | 12 | 0.0 | 254 | 2/2 | 10 | 0.5 | 183 |
| lower | 2/2 | 9 | 0.5 | 112 | 2/2 | 10 | 0.0 | 139 |
| words | 2/2 | 16 | 1.0 | 538 | 3/3 | 14 | 1.3 | 324 |
| adults | 2/2 | 20 | 0.5 | 572 | 3/3 | 14 | 0.3 | 339 |
| cache | 2/2 | 31 | 4.5 | 1076 | 3/3 | 19 | 3.3 | 517 |
| sums | 2/2 | 16 | 1.5 | 362 | 2/2 | 12 | 0.5 | 280 |
| counter | 2/2 | 19 | 2.5 | 477 | 3/3 | 17 | 3.0 | 405 |
| notes | 2/2 | 19 | 1.0 | 542 | 2/2 | 15 | 1.5 | 372 |
| calc | 2/2 | 18 | 1.0 | 474 | 2/2 | 14 | 0.0 | 306 |
| all | 24/24 | 17 | 1.7 | 433 | 31/31 | 14 | 1.6 | 309 |

- Every run on both sides was right, so these tasks say nothing about whether an agent succeeds more often now. They say what it costs: 31% fewer
  tokens read in the mean over the tasks (300,000 a run after 433,000), and 14 turns after 17.
- `digits` got more expensive. With the new texts the model reads the list of the library first, and tests more. The last of its four runs, with
  the third state, read 119,000 tokens, as before.
- Checks that failed are nearly as many as before, 1.5 a run after 1.7. Fewer are for a proof that is missing (E2035, 0.26 a run after 0.42) and for a wrong type
  (E2002, 0.10 after 0.25). More are for a loop in a `fn` (E1010, 0.23 after 0.08): the new texts did not say it clearly until the third state.
- `vow query std/FILE --symbols`, which prints a whole file of the library, was asked for 5.9 times a run and is now asked for 0.1 times.
- Two or three runs of a task are few. Single runs of the same task differ by up to a half, so only the sums are worth comparing, not one task.
- Three runs of the first series had found another copy of the sources on the machine. They were repeated with that copy hidden. The other runs of
  that series could have looked, and did not find it. Two runs were stopped after a few seconds and are not counted here.

## What went wrong, and what was changed

| What the runs did | What it cost | What is there now |
|---|---|---|
| Read whole files of the library for a few signatures, 13 KB for vectors and 46 KB for sorting | all of it is read again in every later turn | `vow guide vec`, 3 KB, and `vow guide vec.push` |
| Searched the disk for `std/io.vow`, which is only in the compiler | in one run more than ten minutes | the skill says so, and an import that looks for one there gets the right one named |
| Imported the file to test by its absolute path (E4004) | a turn | the message has the relative path |
| Wrote `red` for `Colour.red`, `option.Option.none` without `()`, `ref` at a call, a `proc` where a `fn` is wanted | one to four checks | the table [Write this, not that](../../docs/AGENT_GUIDE.md#write-this-not-that), and messages that name the repair |
| Went on by an unknown length, `continue(i + k)` | three checks, one for each condition that was missing | one message with the whole condition, `0 <= k && k <= Str.len(s) - i` |
| Tried out how `i64.div` rounds, which the new guide had lost | two turns | the table says it, and `vow guide i64` |
| Did not free a map or a vector (E2503) | a turn | the message names the function: `map.free(m, Str.drop)` |
| Asked `map.look` for an owned value, or gave `vec.drop` a vector of them (E2002) | one to three checks | the message says that this is for values that are copied, and names `map.find` and `vec.free_all` |

The last two came out of the last runs and are not measured. Nor is a gap that was found on the way: `map.len(m)` had to be written `map.len(i64, m)`, since
`map.Map` is another name for a type.

## Open questions

- Tasks that a small model does not solve every time, to see whether the texts change that.
- Other models, and agents without skills, which have only `vow guide` or only `agents.txt`.
- Whether `AGENTS.md`, which `vow new` writes, pays for itself.
