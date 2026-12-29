### The standard library

- `std/ui/parts.vow`: parts of a page of `std/html.vow` that are drawn again only when their value changes. For the others neither their function runs nor
  are their elements compared. A part cannot show something that is not in its value; the checker refuses it. New names: everything that begins with `parts.`, and
  `html.stamp_at`, `html.take_some`, `html.unchecked_part`, `html.unchecked_again`, `ui.Frame`, `ui.is_frame`, `ui.happen`, `ui.turn`.
- `dom.first` of `std/ui/dom.vow` draws an interface of controls on a server, and `site.page_styled` of `std/site.vow` answers with it as HTML, its style sheet and its state. The program in
  the browser keeps the elements, corrects what is different, and keeps what the user has typed in the meantime. New names: `dom.First`, `dom.Names`, `dom.Told`, `dom.element`, `dom.entry`,
  `dom.first`, `dom.free_out`, `dom.names`, `dom.no_out`, `dom.past`, `dom.placed`, `dom.styled`, `dom.ten_thousandths`, `dom.told`, `site.inline`, `site.page_styled`, `site.policy_with`.
