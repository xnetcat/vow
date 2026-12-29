### The standard library

- `std/ui/parts.vow`: parts of a page of `std/html.vow` that are drawn again only when their value changes. For the others neither their function runs nor
  are their elements compared. A part cannot show something that is not in its value; the checker refuses it. New names: everything that begins with `parts.`, and
  `html.stamp_at`, `html.take_some`, `html.unchecked_part`, `html.unchecked_again`, `ui.Frame`, `ui.is_frame`, `ui.happen`, `ui.turn`.
