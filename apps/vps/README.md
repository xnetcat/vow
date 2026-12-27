# vps

`vps [OPTION]...` prints the processes of a Linux machine as `ps` of procps-ng 4.0 does.

```console
$ vps
    PID TTY          TIME CMD
  88102 pts/0    00:00:00 bash
  88311 pts/0    00:00:04 vow
  88312 pts/0    00:00:00 vps
$ vps -C vow -o pid,etime,rss,args
    PID     ELAPSED   RSS COMMAND
  88311       00:09 48812 vow check apps/vps/main.vow
$ vps -e f -o pid,args            # a tree
$ vps aux --sort=-rss | head      # what has the most memory
```

- It takes options of all three kinds: `-ef`, `aux` and `--sort`, and in any order. `-u` without a name is `u`: at the end, and before a long option or `-p` (`vps -u --pid 1`).
- Which processes: `-e -A -a -d -N a x g r T`, and lists for `-p --ppid -C -u -U -g -G -s -t`. A number alone is a process.
- What about them: `-f -F -l -j -y`, `u l j`, `-o` and `-O` with 92 columns (`vps L`), titles and widths, `-H`, `f`, `--sort`, `k`, `c`, `h`, `w`, `--cols`.
- `--proc DIR` reads another directory in place of `/proc`: that of a container, or one that was copied.

The names, arguments and users of processes are not trusted: a control character is shown as `?`, so that no process can write orders to the terminal of whoever
looks. A line feed in the arguments is a blank, as in `ps`. In a directory of `--proc` only plain files are read, and at most 4 MB of each.

What is different from `ps`:

- There are no threads (`-L`, `-T`, `-m`, `H`), no signals (`s`, `X`), no `v`, `n`, `e`, `S`, `-c`, `-M`, `Z`, `q`, `-q`, `--quick-pid` and `--headers`, and no columns about
  signals, namespaces, containers and `cgroup`.
- Users and groups have the names of `/etc/passwd` and `/etc/group`. A user that comes from a server is a number, and on Windows, which has neither file, each one is.
- Without `COLUMNS`, `--cols` or `w`, lines are as long as they are, on a terminal, too: the library cannot ask a terminal for its width.
- `-o 'user=A long title'` takes the title up to the end, as POSIX says. `ps` refuses it.
- A tree with `--sort` has all processes, and those at the top are in the order that was asked for. `ps` 4.0.4 leaves some out (of nine children of three shells it prints four
  with `f --sort -pid`) and turns those at the top around.
- `--sort stat` goes by the letters, and `--sort vsize` by the size. `ps` has other orders for both.
- On a narrow line (`--cols 40 -o pid,args,user`) a name of a user that has no room is cut in other places. So is the last column behind one that was too wide for its place.
- A width behind `:` is 65535 at most, and `+5` is no number of a process.
- Errors have words of their own. The status is the same for 406 of the 409 combinations of options that were compared; the other three are named above.
- It reads `/proc`, which only Linux has. On macOS and Windows it works with `--proc` alone.

## Speed

Measured on 26 December 2026. `python3 apps/bench.py --runs 3 vps` prints this table: medians of three runs on a virtual machine with much other work on it, so the
instructions say more than the times. The machine had some 730 processes, and they changed from run to run, which is why the outputs differ.

### The processes of this machine

| | | time | instructions | cycles | kernel | memory | output |
|---|---|--:|--:|--:|--:|--:|---|
| `aux`<br>all, with their users and memory | vps | 89 ms | 52 M | 28 M | 144 M | 2 MB | **not the same** |
|  | ps | 197 ms | 76 M | 56 M | 195 M | 5 MB | 136,239 bytes |
| `-ef`<br>all, with their parents | vps | 113 ms | 47 M | 26 M | 141 M | 2 MB | **not the same** |
|  | ps | 379 ms | 74 M | 54 M | 188 M | 5 MB | 118,629 bytes |
| `-e`<br>only the names | vps | 52 ms | 13 M | 9 M | 61 M | 1 MB | **not the same** |
|  | ps | 139 ms | 45 M | 38 M | 186 M | 4 MB | 26,363 bytes |
| `axf`<br>a tree | vps | 76 ms | 45 M | 24 M | 140 M | 2 MB | **not the same** |
|  | ps | 145 ms | 71 M | 53 M | 199 M | 4 MB | 104,919 bytes |
| `-eo pid,rss,args --sort=-rss`<br>the largest first | vps | 125 ms | 39 M | 22 M | 146 M | 2 MB | **not the same** |
|  | ps | 132 ms | 70 M | 48 M | 171 M | 4 MB | 93,147 bytes |
| `-p 1 -f`<br>one process | vps | 128 ms | 15 M | 13 M | 145 M | 2 MB | the same |
|  | ps | 180 ms | 42 M | 37 M | 192 M | 5 MB | 160 bytes |
