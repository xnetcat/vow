# Pages that are not on the site yet

Drafts, with their programs in files, so that `vow fmt --light` can rewrite these before they go into the text. A line that is only a
link to a program stands for that program. `crates/cli/tests/guide.rs` runs all of them. When a page is done it moves to `docs/`,
its programs into blocks, and `site/pages.toml` gets it under "Start here".

| Draft | Will be |
|---|---|
| [install.md](install.md) | `docs/INSTALL.md` |
| [first.md](first.md) | `docs/FIRST.md` |
| [tour.md](tour.md) | `docs/TOUR.md` |
| [from.md](from.md) | `docs/FROM.md`, one page for each language |
| [proofs.md](proofs.md) | `docs/PROOFS.md` |

`seat.vow` and `seats.vow` belong to the start page.
