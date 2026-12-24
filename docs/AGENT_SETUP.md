# Setting up an agent

No model has seen much Vow. What an agent needs is the guide, the commands, and the habit of checking after each small step.
There are three ways to give it these, and they go together.

## Nothing to install

The guide is in the compiler: `vow guide` prints it, `vow guide proofs` one part of it, and `vow guide E2035` what an error means
and how it is repaired. A package made with `vow new` has an `AGENTS.md` that says so, with the commands and the ten rules that
save the most turns, and a `CLAUDE.md` that points to it. For a package that you have already, make a new one beside it and copy
the two files:

```sh
vow new example
cp example/AGENTS.md example/CLAUDE.md my-package/
```

## The skill

A skill is a directory with a `SKILL.md`, which an agent reads by itself when a task is about Vow, and more files that it reads when it
needs them. This one is in [`skills/vow`](../skills/vow). In the root of your project, for Codex, Cursor and OpenCode:

```sh
mkdir -p .agents/skills
curl -fsSL https://github.com/xnetcat/vow/archive/refs/heads/main.tar.gz |
  tar xz -C .agents/skills --strip-components=2 vow-main/skills/vow
```

For Claude Code:

```sh
mkdir -p .claude/skills
curl -fsSL https://github.com/xnetcat/vow/archive/refs/heads/main.tar.gz |
  tar xz -C .claude/skills --strip-components=2 vow-main/skills/vow
```

To have it in all your projects, use a directory in your home instead:

| Agent | In one project | In all projects |
|---|---|---|
| Claude Code | `.claude/skills` | `~/.claude/skills` |
| Codex | `.agents/skills` | `~/.agents/skills` |
| Cursor | `.agents/skills` or `.cursor/skills` | `~/.agents/skills` or `~/.cursor/skills` |
| OpenCode | `.agents/skills`, `.claude/skills` or `.opencode/skills` | `~/.agents/skills`, `~/.claude/skills` or `~/.config/opencode/skills` |

The same command brings a newer version. To remove the skill, delete the directory `vow` in there.

The directories are those that the documentation of each agent gave in December 2026. Claude Code 2.1.354 and Codex 0.178.0 were
tried, with the skill in a project: both list it. OpenCode 2.6.6 gave no clear answer, because it listed other skills each time
it was asked, and never this one. Cursor was not tried. The commands need the repository to be public.

## A text by its address

An agent that can read the web but not run `vow` begins with [llms.txt](https://xnetcat.github.io/vow/llms.txt), a short list of the
documents with when to read which. [llms-full.txt](https://xnetcat.github.io/vow/llms-full.txt) has guide, reference and library in one
file. Each page of the site is there as Markdown, too: write `.md` for `.html` in its address.

## In an editor

`vow lsp` gives an editor, and an agent in it, diagnostics while a file is changed; [`EDITORS.md`](EDITORS.md) says how to set it up. An
agent on a command line asks the same questions with `vow query FILE --at LINE:COL`.
