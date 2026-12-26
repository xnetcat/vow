# Tools written in Vow

Command line tools for daily work, each made after a well-known one. In the part that a tool has it prints the same bytes; what is different or missing
stands in its README.

| Tool | Like | For |
|---|---|---|
| [`vawk`](vawk/README.md) | gawk | working on lines and their fields by a program |
| [`vbat`](vbat/README.md) | bat, cat | showing files with line numbers, colours and marks for what git does not have yet |
| [`vdiff`](vdiff/README.md) | GNU diff, patch | what two files or directories have different, and applying it |
| [`vdu`](vdu/README.md) | GNU du | how much room files and directories take |
| [`vfd`](vfd/README.md) | fd | finding files and directories by their names |
| [`vgrep`](vgrep/README.md) | ripgrep | finding lines in directories full of files |
| [`vhash`](vhash/README.md) | b3sum, sha256sum, cksum | checksums of files, and checking lists of them |
| [`vjq`](vjq/README.md) | jq | picking, changing and printing values of JSON |
| [`vloc`](vloc/README.md) | cloc | counting lines of code, comments and nothing by language |
| [`vmd`](vmd/README.md) | glow, markdown-it | showing Markdown in a terminal, and as HTML |
| [`vproto`](vproto/README.md) | protoc | Vow for the messages of Protocol Buffers files |
| [`vps`](vps/README.md) | ps of procps-ng | what runs on a Linux machine |
| [`vreplace`](vreplace/README.md) | sd | finding and replacing in files |
| [`vsed`](vsed/README.md) | GNU sed | editing lines by a script |
| [`vsort`](vsort/README.md) | GNU sort | sorting lines, also of files that are larger than the memory |
| [`vtoml`](vtoml/README.md) | taplo, dasel | reading values of TOML, changing them with remarks and layout kept, and one layout for files |
| [`vwc`](vwc/README.md) | GNU wc | counting lines, words, characters and bytes |

```sh
curl -fsSL https://raw.githubusercontent.com/xnetcat/vow/main/install.sh | sh -s -- --tools      # vow and all of them
vow build apps/vgrep/main.vow -o vgrep                                                           # one, from this directory
```

A program with one of these names that is there already and did not come from `install.sh` stays as it is, and `install.sh` says so;
`--tools --force` replaces it.

They are native programs for Linux and macOS, on x86-64 and ARM64, without libraries of the system, and for Windows on x86-64. What a tool can reach is in its `vow.pkg`:
`vgrep` has `allow read-files environment arguments clock threads input output`, so the compiler refuses a version of it that writes files or opens connections.

On Windows texts are UTF-8 for `vawk` and `vsed`, unless `LC_ALL`, `LC_CTYPE` or `LANG` says something else. A file that is written again stays
read-only if it was. `vfd` and `vgrep` look for your settings in `HOME` and `XDG_CONFIG_HOME`, which are not
set there by themselves.

## Names on a terminal

A name of a file, or a line of a patch, can hold what a terminal obeys: it can set its title, move the cursor or hide text. In messages, and in the names that a tool prints on a terminal,
each control character stands as `?`, also those from U+0080 to U+009F and bytes that are no UTF-8. In a pipe or a file a name that belongs to the output is what it is. The lines
that a tool prints from a file are not changed.

## Files that a tool writes again

`vsed -i`, `vreplace`, `vtoml`, `vdiff --apply` and `vproto -o` make a new file beside the old one, and give it the name of the old one when it is complete. Who may do what with the
file stays: the new file gets the owner, the group, the permissions with setuid and setgid, and the access list of the old one (the ACL of POSIX, of macOS, the DACL of Windows),
and none that only its directory gives. On Linux and macOS it also gets the extended attributes, such as the label of SELinux. It has all of that before anything is written to
it.

If a new file cannot have one of these, for example because the old one belongs to somebody else, the old one is written over in its place. The new content is on the disk beside it until that
is done. If the old one may not be written, or would lose setuid, setgid or a capability by that, it stays as it is, and the tool says so.

What the new file does not have: the time at which the old one was made, on Windows its hidden streams and the attributes "hidden" and "system", on macOS its flags (`chflags`).
On macOS an empty new file has the access list that its directory gives until the next two calls of the system have replaced it.

## The parts of a tool

A directory in `apps/` with a `main.vow` is a tool, and there is no other list of them for the release, the tests and the measurements.

| `apps/NAME/` | |
|---|---|
| `vow.pkg` | `package NAME` and an `allow` line with what it needs |
| `main.vow` | the program; `vow build apps/NAME/main.vow` makes `NAME` |
| `README.md` | what it has, what is different from the original, and how fast it is |
| `cases.txt` | what the original printed for some hundred command lines; `python3 apps/cases.py NAME` asks it again |
| `bench.py` | what is measured; `python3 apps/bench.py NAME` prints the table for the README |

In a file beside `main.vow` every name begins with `NAME.`. `crates/cli/tests/apps/NAME.rs` runs the cases and holds what they cannot say, such as a full disk or
a file that changes; a new tool also gets its `mod` line in `crates/cli/tests/apps/main.rs` and a row in the table above.

```sh
cargo test -p vow-cli --test apps vgrep            # the tests of one tool
ci/package_tools.sh x86_64-unknown-linux-musl dist # the archive of a release with all of them
```

A directory without a `main.vow` is a package that tools share: `walk` has directories, globs and `.gitignore`; `posix` has the regular expressions of
POSIX with the longest match, options as GNU programs take them, files that get a new text in one step, and what a tool says on a terminal (`shown.vow`).

`python3 ci/apps_test.py TOOL PROGRAM` compares `vjq`, `vawk`, `vsed` and `vdiff` with the programs that they are like on random work; the tests run it where these are there.
