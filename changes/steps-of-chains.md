### The language and its checkers

- A function that changes records in a vector several times in a row, each from what the change before left, is checked. After four changes or so it was `E2038: gave up after 20000000 steps`. Sixteen changes of
  records with 8 fields take 217,000 steps in the kernel and 122,000 in the second checker.
