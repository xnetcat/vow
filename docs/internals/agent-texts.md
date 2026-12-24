# Testing the texts for agents

`vow guide`, `AGENTS.md`, the skill, `llms.txt` and the last line of the diagnostics are guesses about what helps an agent. Nobody has
measured them yet. This is what to measure, and what would show that a text is wrong.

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
