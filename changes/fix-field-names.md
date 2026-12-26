### Fixed

- A path such as `ring.len`, where `ring` is a parameter with a field `len`, was refused with `E4109` in a signature or a type when a function
  `ring.len` was declared further down in the file, and `T.n` in `type T { n(T: A) where 0 <= T.n }` because of the constructor `T.n`. The
  second checker took the path for the declaration, which is not there yet. It is the field, and now `derive`, `vow query` and the editor say
  so, too. In the signature of the function `ring.len` itself the path is also the field; that was `E2004`.
