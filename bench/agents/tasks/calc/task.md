Write `calc.vow`, a program that reads its standard input line by line and works out each line: whole numbers with `+ - * /`, a minus in front of a number or a bracket,
round brackets, spaces anywhere between the parts. `*` and `/` bind more tightly than `+` and `-`, and operators of the same rank go from left to right. `/` rounds toward zero, so
`-7 / 2` is `-3`.

For each line it prints one line: the value, or `error: syntax` when the line is not such a calculation, or `error: division by zero`. A line whose syntax is wrong is a syntax
error even if it has a division by zero in it. Lines with nothing but spaces are left out. The exit status is always 0. Numbers fit an `i64`, and so do all values.
