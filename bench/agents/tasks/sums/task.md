Write `sums.vow`: `vow run sums.vow -- FILE..` adds up the numbers of each file, which has one whole number on each line, and prints a line for each file in the order
of the arguments: `FILE: SUM`. Lines with nothing on them do not count. The files are read by several threads, at most four at the same time.

For a file that cannot be read, or that has a line that is no number, the line is `FILE: error`, and the exit status at the end is 1; otherwise it is 0. With no
arguments it prints nothing.
