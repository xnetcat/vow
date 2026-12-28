# The Model Context Protocol

A program that works with a language model, such as Claude Code, an editor or a chat, can ask other programs for
tools, texts and prompts. The [Model Context Protocol](https://modelcontextprotocol.io) says how. `std/mcp.vow` writes
such servers and clients. `vow mcp` is a server that gives an agent the commands of the compiler:
[`AGENT_SETUP.md`](AGENT_SETUP.md) says how to use it.

## A server

```vow
import "std/mcp.vow";

type Sum {
  sum(
    // The first number.
    a: i64,
    b: i64,
  ) where 0 <= b && b <= 1000,
} derive (json, schema)

proc tools() -> mcp.Server {
  let s = mcp.server("calculator", "1.0.0", "Adds whole numbers.");
  mcp.tool(
    s, "add", "Adds two whole numbers.", Sum.schema(), Sum.from_json, Unit.unit,
    proc(ref e: Unit, ref x: mcp.Call, q: Sum) => mcp.text($"{q.a + q.b}"), proc(e) => e
  )
}

proc main() -> i64 {
  match mcp.serve_stdio(Unit.unit, 4, proc(ref c: Unit) => tools()) { ok => 0, error(code) => code }
}
```

A client starts the program and talks to it over its standard input and output. For Claude Code that is `claude mcp
add calculator -- /path/to/calculator`. The program must print nothing else on standard output; what it has to say
goes to `io.eprint_line`.

**What a tool takes is a type.** `derive (schema)` writes `Sum.schema()`, the JSON Schema that the client shows to the
model, and `derive (json)` reads what the model sends. The tool runs only with a value of the type: for a `b` of 5000
the model reads that `0 <= b && b <= 1000` does not hold, and the tool is not called. The schema has the comment above
or behind a field as its description, and of a `where` the bounds of a number, the length of a text and the number of
elements. Any other condition is in the description as text. A field whose type is a refinement has the bounds and the
description of that type as well.

`mcp.tool` takes, behind the schema and the reader, a value `e` that the tool owns, the proc that does the work, and
the one that frees `e`. Four threads serve the calls here, each with a server of its own, so what the calls share is
in a cell (`std/shared.vow`), which each tool gets a handle of. `examples/notebook.vow` does this.

A tool gives an `mcp.Result`:

| | |
|---|---|
| `mcp.text(s)` | a text |
| `mcp.value(v)` | a JSON value, for programs as value and for the model as text; `mcp.gives(s, T.schema())` tells the client its type |
| `mcp.Result.ok(content, value)` | several texts, images, sounds and links to resources |
| `mcp.Result.failed(why)` | it did not work; the model reads why, and may try again |
| `mcp.Result.ask(name, what, schema, state)` | asks the person at the client, see below |

Behind `mcp.tool`, `mcp.only_reads(s)` says that the tool changes nothing, so that a client need not ask before each
call, and `mcp.also(s, "title", ..)` adds any other member of its description. `mcp.bare_tool` is for a tool without
arguments.

**Long work.** `mcp.progress(x, done, total, "reading")` tells the client how far it is, when it wants to know.
`x.stop` is stopped when the client cancels the call or goes away: give it to what waits, or look at
`task.stopped(x.stop)` ([`THREADS.md`](THREADS.md)).

**Asking the person.** The tool returns `mcp.Result.ask` with a schema for a form. The client shows it and calls the
tool again. `mcp.answer(x, name, T.from_json)` is `none` the first time, and then `yes` with the value, `no`, or
`wrong`. Between the two calls the server keeps nothing: what the tool has to remember goes into `state`, and comes
back as `x.state`. A client could change it, so it must not decide what somebody may do. A client that cannot ask gets
an error.

## Resources and prompts

`mcp.resource(s, uri, name, about, kind, e, read, free)` adds a text or a file that the client may read. With a `{` in
the address, as in `note:///{title}`, `read` gets every address that begins with `note:///`; it comes from outside, so
check it before it becomes the name of a file. `mcp.prompt(s, name, about, A.schema(), A.from_json, e, run, free)`
adds a prompt, which people choose from a list; its arguments are texts.

## Over HTTP

`mcp.serve_http(listener, threads, limits, c, make)` serves the same tools at `/mcp`. In a server with other
addresses, `mcp.respond(s, w, q)` answers a request, for `http.serve_with`.

- The rule is that of `http.is_own_as`. Requests for another host than `localhost`, `127.0.0.1` and `[::1]` get status 403, and so do those that a page of
  another site has made ([`HTTP.md`](HTTP.md#pages-of-other-sites)). Otherwise a page in a browser could use the server through a name that points to 127.0.0.1.
  `mcp.at(s, "tools.example.org")` names other hosts.
- There is no login. Look at the `authorization` of a request before `mcp.respond`, or let what stands before the
  server do it.
- `mcp.header(s, "region", "Region")` says that the client repeats the argument `region` of the last tool as the
  header `Mcp-Param-Region`, for what stands between them. A request whose headers say something else than its body
  gets status 400.

## A client

```vow
import "std/mcp.vow";

type Sum { sum(a: i64, b: i64) } derive (json)

proc add(url: Str) {
  match mcp.connect(url, "my-program", "1.0.0", http.Headers.nil, http.limits()) {
    error(code) => std.print_line(io.message(code)),
    refused(code, why) => std.print_line(why),
    ok(c) => match mcp.call(c, "add", Sum.to_json(Sum.sum(2, 3))) {
      lost(code) => std.print_line(io.message(code)),
      refused(c, code, why, data) => {
        std.print_line(why);
        json.free(data);
        mcp.close(c)
      },
      ok(c, result) => {
        std.print_line(mcp.said(result));
        json.free(result);
        mcp.close(c)
      },
    },
  }
}

// Nobody listens here now.
// prints: connection refused
proc main() { add("http://127.0.0.1:1/mcp") }
```

`mcp.tools(c)` lists the tools, of which there may be 1000 pages and 64 MiB together: with more, or a list without an end, the answer is
`lost(io.too_long())`. A tool that wants more than 100 arguments in headers is left out. `mcp.request(c, method, params)` asks for anything else, such as `resources/read`.
`mcp.connect_lines(reader, handle, ..)` speaks to a server whose messages are lines. For a server that is a program on this
machine, start it with [`std/process.vow`](TERMINAL.md#starting-programs), pipes to its input and from its output
(`process.input(c, process.Stream.pipe)`, `process.output_to`), and give `io.reader` of the one and the other.

## Revisions and limits

The revision is 2026-07-28, in which every request stands alone. Servers also answer clients of the revisions
2024-11-05 to 2025-11-25, which begin with `initialize`, and clients speak these when the server does.

- There are no subscriptions to changes, no completions, no logging and no tasks. A server cannot ask the client's
  model for an answer (sampling).
- The client reads a whole answer before it gives it back, so it does not show progress, and it cannot answer
  `input_required`.
- Lists come whole, in one page. The client reads lists that come in several.
- Of a type that contains itself no schema is written (`E1042`).
- A message may have 64 MiB on lines, and over HTTP what `http.Limits` allow.

`crates/cli/tests/mcp.rs` compares both sides with the text of the revisions and sends them damaged messages. Claude
Code 2.1.354 was tried by hand with a server of each kind.
