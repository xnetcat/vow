Write `adults.vow`, a program that reads JSON from its standard input: an array of objects such as `{"name": "Ada", "age": 36, "tags": ["math"]}`. All three
members are there, `age` is a whole number and `tags` an array of strings.

It writes the array of those whose age is 18 or more to standard output, as JSON on one line, with the same three members in the same order and no spaces between
the parts. The youngest comes first, and people of the same age stay in the order they had. When the input is not such an array, it writes a message to
standard error, nothing to standard output, and its exit status is 1.
