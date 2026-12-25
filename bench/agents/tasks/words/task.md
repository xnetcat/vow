Write `words.vow`, a program that counts words: `vow run words.vow -- FILE N` prints the N words that are in FILE most often, one on a line as `COUNT WORD`.
A word is a run of the letters a to z and A to Z; upper and lower case are the same word, printed in lower case. The most frequent comes
first, and words that are there equally often come in the order of the alphabet. When there are fewer than N words it prints them all.

A file that cannot be read: a message on standard error and exit status 1. Not exactly two arguments, or an N that is no number or negative: a line
about the usage on standard error and exit status 2.
