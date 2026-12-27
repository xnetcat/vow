# Setting up an agent

No model has seen much Vow. Give an agent the compiler and one of these.

## A package made by `vow new`

It has an `AGENTS.md` with the commands and the ten rules that save the most turns, and a `CLAUDE.md` that points to it. For a package that you have
already, make a new one beside it and copy the two files:

```sh
vow new example
cp example/AGENTS.md example/CLAUDE.md my-package/
```

They send the agent to the guide in the compiler: `vow guide` prints all of it, `vow guide proofs` one part, `vow guide vec` the functions of a library
module, and `vow guide E2035` what an error means and how it is repaired.

## The skill

A skill is a directory with a `SKILL.md`, which an agent reads by itself when a task is about Vow, and more files that it reads when it needs them. This one is
[`skills/vow`](../skills/vow). In the root of your project, for Codex, Cursor and OpenCode:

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

The same command brings a newer version. To remove the skill, delete the directory `vow` in there. For all your projects, use a directory in your home:

| Agent | In one project | In all projects |
|---|---|---|
| Claude Code | `.claude/skills` | `~/.claude/skills` |
| Codex | `.agents/skills` | `~/.agents/skills` |
| Cursor | `.agents/skills` or `.cursor/skills` | `~/.agents/skills` or `~/.cursor/skills` |
| OpenCode | `.agents/skills`, `.claude/skills` or `.opencode/skills` | `~/.agents/skills`, `~/.claude/skills` or `~/.config/opencode/skills` |

The directories are those that the documentation of each agent gave in December 2026. Claude Code 2.1.354 and Codex 0.178.0 were tried with the skill in a
project, and both list it. OpenCode 2.6.6 gave no clear answer: it listed other skills each time, and never this one. Cursor was not tried.

## An address

| Address | Has |
|---|---|
| [agents.txt](https://xnetcat.github.io/vow/agents.txt) | the way from nothing to a program that runs |
| [llms.txt](https://xnetcat.github.io/vow/llms.txt) | the documents, with when to read which |
| [llms-full.txt](https://xnetcat.github.io/vow/llms-full.txt) | guide, reference, library and tools in one file |

Each page of the site is there as Markdown, too: write `.md` for `.html` in its address.

## The commands as tools

`vow mcp` is a server of the Model Context Protocol. It gives an agent five tools: `check`, `query`, `expand`, `guide` and `test`. This helps clients that run no commands, and
those that ask before each one: all but `test` are marked as tools that change nothing. For Claude Code, in the directory of the project:

```sh
claude mcp add vow -- vow mcp
```

Other clients take a file with

```json
{ "mcpServers": { "vow": { "command": "vow", "args": ["mcp", "/path/to/the/project"] } } }
```

The server reads only programs in the directory that it is given, or else in the one that it is started in, besides the library and the packages that `vow fetch` got. An import
such as `../other/x.vow` that leads out of it, a link in the project that does, or a `vow.pkg` above it is an error: start the server in the directory above. `test` runs the tests, which
may do what the user may do. A call ends after 600 seconds, or `--timeout SECONDS`. Up to three calls run at the same time. Claude Code 2.1.354 was tried.

## In an editor

`vow lsp` gives an editor, and an agent in it, diagnostics while a file is changed: [`EDITORS.md`](EDITORS.md).

[How a small model does with these texts](../bench/agents/README.md) is measured with twelve tasks.
