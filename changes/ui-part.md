### The standard library

- `std/ui/parts.vow`: parts of a page of `std/html.vow` that are drawn again only when their value changes. For the others neither their function runs nor
  are their elements compared. A part cannot show something that is not in its value; the checker refuses it. New names: everything that begins with `parts.`, and
  `html.stamp_at`, `html.take_some`, `html.unchecked_part`, `html.unchecked_again`, `ui.Frame`, `ui.is_frame`, `ui.happen`, `ui.turn`.
- `dom.first` of `std/ui/dom.vow` draws an interface of controls on a server, and `site.page_styled` of `std/site.vow` answers with it as HTML, its style sheet and its state. The program in
  the browser keeps the elements, corrects what is different, and keeps what the user has typed in the meantime. New names: `dom.First`, `dom.Names`, `dom.Told`, `dom.element`, `dom.entry`,
  `dom.first`, `dom.free_out`, `dom.is_layer`, `dom.names`, `dom.no_out`, `dom.past`, `dom.placed`, `dom.styled`, `dom.ten_thousandths`, `dom.told`, `site.inline`, `site.lines`, `site.page_styled`, `site.policy_with`.
- `std/ui/files.vow`: a field for files, and effects that open the dialog of the browser, read a file as text and send all of them to a server. New names: everything that begins
  with `files.`.
- `std/ui/prose.vow`: a field for Markdown with a bar for bold, italic, heading, list and link, and `prose.show`, which draws a parsed text without loading anything. New names: everything that
  begins with `prose.`.
- On a page of `std/ui/dom.vow` a paragraph is a `div` with the role `paragraph` and no `p`, so that boxes can stand in one that a server sends.
- `hash.add` mixes the hash of what came before once more, so `derive (hash)` gives different hashes to values that differ only in their constructor or in how they are nested. Before,
  `open(1, s)` and `done(0, s)` had the same one, and so had the lists `[[0]]` and `[[], []]`; tables with such keys were right but slower.
- A page that takes over the HTML of a server keeps what was typed, ticked or chosen only in the field with the same `id`.
