Write `counter.vow`, a page for the browser with `std/ui.vow`: a number, which begins at 0, in an element `output`, and two buttons with the texts `less` and `more` that change it by one.
It never leaves the range from 0 to 10: at 0 the button `less` has the attribute `disabled`, at 10 the button `more` has it, and otherwise neither.

Use the names `type Model : Own`, `type Msg { less, more }`, `init`, `update` and `view` with the signatures that such a page has, and `proc free_model(m: Model)`, which
frees a state. `vow build counter.vow --target web -o out` has to work.
