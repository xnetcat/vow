# The standard library: how far it is

For whoever goes on with the branch. Deleted when everything is done.

**Done** (code, tests in `crates/cli/tests/std/`, run by `crates/cli/tests/stdlib.rs`): deque, heap, set, intset, ordmap.

**Next**, in this order: docs for the containers; encoding, url; args; regex; bigint, decimal; csv, log, path,
uuid, semver; gzip; calendar; examples for args, regex, bigint; benchmarks (`bench/apps/NAME`, Vow and Rust).

**How to work on a module without building the compiler again:** copy it to a directory of its own with
`import "NAME.vow"` instead of `import "std/NAME.vow"` for the new modules, and run `vow test` there.

**Decisions**

- `deque` is two vectors and no ring: a ring of linear values needs a tag in every slot (twice the memory).
- `heap.Heap(T, le)` and `ordmap.Map(K, V, le)` have the order in their type.
- base64 and hex are in `std/encoding.vow`. `feat/tls` has only a decoder of base64 for keys in `std/crypto/pem.vow`, whose
  time does not depend on the secret: that one stays there.

**Speed** (cycles of Vow over cycles of Rust 1.100, one run on a busy machine): deque 1.9, heap 0.7, ordmap 1.07.

**Problems of the language and the compiler**

- A pattern can leave out a last ghost field only when it is an equation of `i64` or `Bool`
  (`crates/kernel/src/rest.rs:32`): one of a function type, or `Eq(T, ..)`, must be named in every `let` of every
  caller. So `heap.pop` cannot give its proof along, and there are two functions.
- `match d { .. }` on a ghost variable does not carry the facts about `d` into the arm; it takes a `match` whose
  arms are functions of the fact (`deque.len_push_back`), or `eq.cong` for each field (`deque.parts`).
- `vec.swap(.., auto, h)` and the same call with a variable for a proof are different terms: a lemma about a call
  needs `vec.at_irrel` and two more parameters (`heap.swapped_first`).
- A `ref` argument of a generic function must be a variable, a place or a string literal also when its type may be
  copied: `ordmap.get(i64, i64, up, m, 5, 0)` is E2506, and every number needs a `let` first (`crates/cli/tests/std/ordmap.vow`).
- A `fn` over a tree whose nodes hold vectors of nodes has no way to free it: recursion through `vec.at` or `vec.pop` is
  not structural, and with fuel the values that are left when it runs out cannot be dropped. `std/ordmap.vow` keeps its
  nodes in one vector for that reason (which is also faster).
