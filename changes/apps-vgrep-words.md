### Tools

- **`vgrep -F -f words`** takes any number of words. It ended with "the expression is too large" from about 1,000 words on, and was slow below: 900 words in 50 MB took 8.9 s and
  take 0.06 s now. 20,000 words take 0.3 s. A list with an empty line in it is still one expression, with the old limit.
