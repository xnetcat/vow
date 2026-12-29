# What a screen has to do

`std/ui/draw.vow` describes an interface as a tree of boxes and knows nothing about any screen. This is the contract for whoever puts that tree
on one. `std/ui/dom.vow` does it for pages and `std/tui.vow` for terminals. `std/ui/stage.vow` is a screen for tests that shows nothing. A window that draws its own pixels
reads the same tree. How to write an interface is in [`docs/UI.md`](../UI.md).

## One round

A screen keeps a `draw.Draw(M)` and the state of the application, and does this for each picture:

1. `draw.ready(d, now, width, height, screen)`: the time in milliseconds, the window in pixels, and how the user has set the screen: 1 dark,
   2 no motion, 4 a finger instead of a mouse, added up.
2. `draw.frame(d, fn(d) => show(d, state))` draws the next picture. The one before is still there.
3. Compare the scope `draw.get(d, draw.WAS())` with `draw.get(d, draw.ROOT())` and change the screen. `WAS` is -1 the first time.
4. `draw.sweep(d)` frees what only the old picture had.
5. When `draw.get(d, draw.MOVING())` is 1, ask for another picture at the next refresh. Otherwise wait for an event. Nothing runs while nothing moves.

When something happens, `draw.deliver` finds what the picture does about it and gives back the message to send, if there is one, and `how`:

| `how` | Meaning |
|---|---|
| 0 | nothing in the picture did anything about it: what the screen does by itself may happen |
| 1 | something was done, and the picture stays as it is |
| 3 | something was done, and there has to be a new picture |
| 4 | the picture has no such box: the screen shows something else than it was told to |

The application gets the message with a `draw.Input` and starts effects, which are those of `std/ui.vow` for every screen (`ui.Step`).

## The tree in memory

A picture is made of **scopes**: strings of frames, each scope with its messages (`msgs`), its parts (`kids`) and the numbers it keeps (`locals`).
A scope is what is drawn at once: the whole picture, or one part of `draw.part` or `draw.each`. It has exactly one outermost box, at byte 0; that of the whole picture is always a plain one around what the application drew. All
numbers are little-endian. A frame begins with a word of 8 bytes: its size in bytes with that word (32 bits), 24 bits, and its kind (8 bits).

| Kind | Word | Then |
|---|---|---|
| 1 text | size, 0 | the text: UTF-8 without the byte 0. Never empty, and never next to another text |
| 2 box | size, role (8), flags (16) | a word: offset of the children from the start of the frame (32), mask of the look (16); the numbers of the look that are not 0, lowest bit of the mask first; the facts; the frames of the children |
| 3 parts | 16, 0 | a word: number of the first part in `kids` of this scope (32), how many (32). Each stands for one box in a scope of its own |

Flags of a box: 1 it has a key (fact 24) or an id (fact 3). 2 it, or something in it, keeps a state that the tree does not tell: a field, what scrolls, a dialog, a layer, a table, a box with `roam`. A
screen that copies parts of itself must not copy such a box.

Two parts of the same scope number are the same part, unchanged: `Kid.was` says which one of the old scope a part was, or -1 for a new one. When `was` is
not -1 and the scope is another one, the part was drawn again, and the two scopes are to be compared. `Kid.key` stays the same for the same thing in the same list.

The box that a child of a box became is found by comparing. `std/ui/dom.vow` takes two boxes for the same one when they have the same role, key and id, first from the start of the children and then from the end; what is left in the middle is new.

### Looks

Fourteen numbers of 64 bits (`look.Look`), in the order of the mask. Bits are counted from the lowest.

| Number | Bits |
|---|---|
| 0 flow | 0-2 children: 0 below each other as text flows, 1 column, 2 row, 3 stack, 4 grid; 3-5 across: 0 as large as the box, 1 start, 2 middle, 3 end, 4 first lines of text level; 6-8 along: 0 start, 1 middle, 2 end, 3 apart; 9 new lines; 10 scrolls sideways; 11 scrolls down; 12 cut off; 13-16 share of the room that is left; 17 never smaller than its content; 18-20 its own place across: 1 start, 2 middle, 3 end, 5 as large as the box around; 21 stays at the top of what scrolls; 22 the lines have a gap of their own; 24-35 gap; 36-47 gap of the lines; 48-55 columns of a grid; 56-58 pointer: 1 hand, 2 text, 3 grab, 4 grabbing, 5 column edge, 6 row edge, 7 not allowed; 59 text cannot be selected; 60-61 seen only while the pointer is over the box around it or the focus is in there: 1 at once, 3 after half a second |
| 1 pad | top, right, bottom, left, 16 bits each |
| 2 size | width, height, as lengths |
| 3 wide | least and largest width |
| 4 tall | least and largest height |
| 5 paint | fill, colour of the text, 32 bits each |
| 6 edge | 0-31 colour; 32-47 width of the border at the top, right, bottom, left, 4 bits each; 48 dashed |
| 7 shape | 0-15 corners from the top left clockwise, 4 bits each: steps of the theme, 15 a half circle; 16-19 how far it lies above the page, 1 to 3; 20-27 opacity in percent + 1 |
| 8 words | 0-4 step of type; 5-14 weight; 15-16 typeface: 2 headings, 3 code; 17-18 2 middle, 3 end; 19-22 most lines; 23 one line; 24 digits of the same width; 25 underlined; 26 struck; 27 slanted; 28 spaces and line ends as written; 32-39 room between letters in thousandths + 128; 40-49 line height in percent |
| 9 hover | fill and colour of the text while the pointer is over it |
| 10 press | the same while it is pressed |
| 11 rim | colour of the border while the pointer is over it, and while the focus is in it |
| 12 moves | 0-33 a motion (`motion.unpacked`); 36-38 how the box appears: 1 it fades in, 2 it rises, 3 it grows from the side of the box that it is next to, 4 it fades in after half a second; 60-62 what goes to a new value instead of jumping: 1 colours, 2 opacity, 4 place, size and scale |
| 13 area | 0-15 least width of the columns of a grid with as many as there is room for; 16-31 and 32-47 x and y + 32768, 58 set when they are, 60-61 across and 62-63 down: where the box stands in a stack, 0 from edge to edge, 1 start, 2 middle, 3 end |

**Lengths** have a unit in the highest 4 of 32 bits and a number in the rest: 0 nothing said, 1 pixels, 2 hundredths of a percent of the box around, 3 the
same of the window, 4 as large as its content, 5 hundredths of the width of the digit 0. **Colours** are RRGGBBAA. One with AA = 0 is a name: the highest 8 bits are its number in the theme, the next 8
how much of it covers what is below, in percent; `look.resolve` turns it into a colour. The name 0 is the colour that the text has there. 0 is no colour. Gaps and padding are multiplied by the theme's `space`, in percent. Type, weight, typeface, colour of the text and how it is broken into lines hold for all boxes inside
that say nothing else. `draw.tone` and `draw.theme` leave the tree as it is: `DRESS` counts the changes of the theme.

Layout is that of CSS flexible boxes and grids with these defaults: a size includes padding and border; a box may be made smaller than it wants to be, but not smaller than its content, unless
it scrolls, is cut off, or has a share of the room; a box in a stack lies in the same place as the others and is as large as the stack unless it says where it stands.

### Facts

A fact is a word, `[bytes that follow (32) | small (16) | which (8) | kind (8)]`, and what follows it: a text, or a number of 8 bytes. Unknown kinds are to be passed over.

| Kind | Function | What follows |
|---|---|---|
| 1, 2 | `draw.name`, `draw.about` | the name for a reader of the screen, and more about it |
| 3 | `draw.id` | a name of the box for the facts 4 to 7 and `ui.focus` |
| 4-7 | `named_by`, `about_by`, `controls`, `active` | the id of the other box |
| 8 | `draw.is` | `which`: 1 checked, 2 chosen, 3 open, 4 off, 5 busy, 6 wrong, 7 needed, 8 modal, 9 locked, 10 pressed, 11 current, 12 silent, 13 rising, 14 falling, 15 many, 16 upright. `small`: 0 no, 1 yes, 2 partly |
| 9 | `draw.has` | a number; `which`: 1 level, 2 place, 3 of how many, 4 value, 5 least, 6 most, 7 row, 8 column, 9 rows, 10 columns. In a `drawing` 10 and 9 are the width and height that its paths count in; it is stretched to the size of the box |
| 10 | `draw.value_text` | the value in words |
| 11 | `draw.leads` | an address; `small` 1: in a window of its own |
| 12 | `draw.on` | what is done about an event: see below |
| 13 | `draw.at` | a 64-bit float; `which`: 1 width, 2 height, 3 x, 4 y in pixels, 5 scale, 6 how much of it is there, 0 to 1, 7 turn in full turns. x to turn move the box after the layout |
| 14-16 | `value`, `hint`, `typed` | the text in a field; what is shown while it is empty; `which`: 0 a line, 1 secret, 2 number, 3 mail, 4 search, 5 address, 6 phone, 7 `small` lines |
| 17, 18 | `source`, `along` | the address of a picture; a path: `M L C Q Z` with absolute places, which is as large as its `drawing` makes it and drawn as thick as the top border of its look says, in pixels |
| 19 | `draw.beside` | a layer next to the box around it. `which`: 0-3 side: 0 below, 1 above, 2 right, 3 left; 4-5 along: 0 starts level, 1 middles, 2 ends, 3 at least as wide. `small`: gap. On the other side when there is no room, and always inside of the window |
| 20 | `draw.roam` | arrow keys move the focus. `which`: 1 up and down, 2 left and right, 3 both |
| 21 | `draw.focused` | the focus goes there when the box appears, or to where Tab would stop first in it when the box cannot have it. A number above 0 (`draw.focused_at`): also when the number changes |
| 22 | `draw.target` | the number for `Input.over` |
| 23 | `draw.reach` | 32 bits each: from and to, the pixels that are to be seen in a box that scrolls |
| 24 | `draw.key` | a number that tells the box from its siblings |
| 25 | `draw.filled` | what a browser may fill in |
| 26 | `draw.above` | a layer over the page. `which`: 0-1 across, 2-3 down, as in a stack. `small`: distance from the edges |
| 27 | `draw.stop` | the focus can be here though the role does not say so |

A handler (12) has the event in `which` and in `small` 1 it sends a message, 2 it keeps a number, 4 it keeps the number that comes with the event. Then the number of the message in
the scope's `msgs` (with 1), the id of the slot and a value or divisor (with 2 or 4), and the name of the key.

## Events

`draw.deliver(d, path, e, bubbles, key, number)`: `path` has the number of the child at each level, from the outermost box on. Texts and parts count as children. While nothing has the focus, keys go to the first box in the outermost one. All events but `enter`, `leave`, `scroll`, `size`, `submit`
and `dismiss` bubble: they go to the nearest box around the place that does something about them. In a box that is `off` nothing happens.

| Number | Event | When | `number`, `text` |
|---|---|---|---|
| 1 | press | a click or a tap; Enter or the space bar on the focus, for a link only Enter | |
| 2 | key | a key goes down while the focus is in the box. Names as in `html.on_key`: `Ctrl+Alt+Shift+Meta+k`, `Enter`, `ArrowUp`, `a`, `?` | the name |
| 3, 4 | edit, commit | the text of a field changed; it was left or Enter was pressed after that | the text |
| 5, 6 | focus, blur | the focus came into the box or left it | |
| 7, 8 | enter, leave | the pointer | |
| 9, 10, 11 | grab, drag, drop | the pointer went down on the box; moved, wherever it is; went up or was taken away | how far the pointer is from the left edge of the box around the one that is dragged, in pixels |
| 18 | lift | the pointer went down on the box and moved by 4 pixels, or a finger rested on it for a third of a second. Then `drag` and `drop`, and no press | as for grab |
| 12 | scroll | | how far down, in pixels |
| 13 | size | the box has another height, and once when it appears | the height |
| 14 | submit | Enter in a field inside of a `form` | |
| 15 | dismiss | see layers | |
| 16, 17 | menu, twice | the other button or the menu key; two presses | |

`Input.left`, `top`, `width` and `height` are the place of the box that does something about the event, for all events of the pointer and of keys. `over` is the number of the nearest `draw.target` below the pointer that is not in the grabbed box, or -1.

## The focus and the keyboard

- What can be used can have the focus: the roles button, link, check, switch, radio, slider, field, tab and entry; in a box with `roam` also choice, branch, a row that says whether it is `chosen`, and a cell in a row that does not; and a box with `stop`. Not when it is `off`.
- Tab goes through them in the order of the tree. It stops once in a box with `roam`: where the focus was last, else at the entry that is chosen or checked, else at the current one, else at the first.
- In a box with `roam` the arrow keys go to the next entry and from the last to the first, Home and End to the ends, and a letter to the next entry whose text begins with it.
  When the keys of both directions do so and the entries are in rows, up and down lead to the same place of the next row. In a tree right leads into an open branch and left to the one around it.
  Among `radio` and `tab` boxes the arrow keys also press what they lead to.
- The program is told about a key first. Only when nothing was done about it does the screen do any of this, press what has the focus, or scroll.
- A press on a `choice` that cannot have the focus leaves the focus where it is.
- The focus must be seen when it came by the keyboard, and it stays where it is when boxes around it move. When the box that has it goes, and nothing else gets it, it goes back to where it was before the layer with it appeared, or to the first thing in the nearest box around there that can have it.

## Layers

A box with `beside` or `above`, and a `dialog`, lie above the page and are not cut off by the boxes around them. Later ones lie above earlier ones. While a dialog with `modal` is there, nothing else can be used or read, and the focus stays in it; it goes to the
box with `focused`, or to the first that can have it.

Escape sends `dismiss` to the topmost layer, then to the one below it, until one does something about it; it does not go past a dialog. A press outside of the topmost layer and of the box that it is next to does the same, for a modal dialog a press on the shade around it. The screen never closes a layer by itself: the program does, by not drawing it.

## Motion

`motion.at(run, now)` is the only place where something is, on every screen. `draw.moving` draws with it and sets `MOVING`. What a look says about motion (`eased`, `arriving`) the screen does by itself, with the same function (`motion.after`), without asking the program. When the user
wants no motion, things are at their goal at once.

## In the terminal

`std/tui.vow` is a `stage.Stage`, which has the state, the focus, the keyboard, the layers and the timers, with a layout, a painter and the events of a terminal around it.

- A column is 9 pixels and a row is 18. `std/tui/placed.vow` goes over the boxes four times: widths from the leaves up, widths from the window down, heights up, places down. The edge of a box is a line of its own
  only when it has one on every side or below, and what a page would show as a shadow or a rounded corner is left out. A row that says that it is 40 pixels high gets the rows that its text needs.
- The painter fills a `cells.Grid` and writes for each cell which box is on top there; the pointer is looked up in that. `cells.changes` compares the grid with the last one that was written.
- An effect with an answer runs on its own thread and puts the answer into a `shared.Cell`. A `task.Stop` in the cell wakes the wait for the next event.
- After a new size the whole grid is written, because terminals move lines around when they get narrower.

## A window that draws its own pixels

`vow run --window` puts these modules in place of `std/ui/dom.vow`. Each knows only those above it, and only the last row knows a system.

| Module | What it does |
|---|---|
| `layout.vow` | where each box is, for any screen that says how large a text is. The view calls it with typefaces. The terminal has its own, `std/tui/placed.vow`, in whole cells. |
| `paint.vow`, `truetype.vow`, `face.vow` | pixels: boxes, shadows, paths, letters |
| `view.vow` | keeps for each node its place and what was painted, and finds the areas that differ in the next picture |
| `shell.vow` | the window without a system: events go in (`shell.event`), and out come the pixels, the areas of them that are new (`hurt`), and orders such as "copy this text" |
| `mac.vow` with `macfonts.vow` and `macread.vow`; `linux.vow` with `x11.vow` and `wayland.vow` | show the pixels and make events of what the system says. `desk.vow` has what X11 and Wayland share: keys, dead keys, double presses. `keymap.vow` reads the keyboard map of Wayland. |

- Lengths are 64ths of a pixel of the layout, so places are the same at every size of the screen.
- When a box only scrolls, `view.slide` moves what is in it instead of a new layout. Boxes that are pinned, lie above the page or move by themselves
  inside of it make a whole layout necessary.
- A record with `with` costs stack slots by the square of its fields (`E3012` says when a function has too many), so what a connection knows is in four records of 10 to 18 fields.
- `window.vow` keeps the state of the program in a block of the heap (`window.Kept`), so the functions of a window have the same frames for every program:
  7,425 slots of the 8,192 that are allowed in `linux.loop_`, and 4,720 on macOS in `shell.move`. A field more in `linux.Host` costs about 26 in `linux.loop_`.
- The modules that call C cannot be imported by programs. `vow check --window FILE` lists their functions of C. A file at the path `std/ui/NAME` can import them for
  `vow check` and in an editor (`load_to_read`), so that they can be worked on. No command that makes or runs a program allows that.
- On Linux one loop waits for the connection, for the pipes of the open requests and for the text that is to be pasted (`socket.wait`). A request is sent by a copy of
  the process, which writes the status, the length and the text into its pipe. An answer that is shorter than its length counts as failed, so a process that is ended gives an answer, too.
- `x11.request` and `wayland.message` ask for a proof (`where`) that the text fits into the two bytes that a message has for its length. X11 gets longer copied texts in
  parts of 16,000 bytes (INCR). By Wayland a file belongs to the message whose signature has one, and is taken from the queue before anything looks at the object.
- `truetype.vow` counts the work for each sign (`WORK`, `STEPS`, `LOOKUPS`), so a broken typeface gives wrong letters in a bounded time.

`crates/cli/tests/view.rs` plays 400 events in a random order on each program of `examples/ui/`, and compares the picture and the layout after each fourth with new ones that have no past.

## The first picture on a server

`dom.first` draws a state as for a new page and lets `dom.make` write its operations. `dom.told` reads them and calls the functions of `std/html.vow`, so texts and addresses are written by the same code
as in every other page. `dom.names` has the tables `KINDS` and `ATTRIBUTES` of `web/vow-ui.js` once more; a test compares them. In the browser the first frame says `anew`, and `apply` looks for an element of
the same kind and role in each place before it makes one. The style sheet of the server, `style#vow-look`, goes when the program has drawn once, in the same step in which its own sheets come.
Nothing in it depends on chance: the looks get their numbers in the order in which they are drawn, so both sides have the same classes when they draw the same.

## What the tests check

`crates/cli/tests/kit.rs` runs the kit's tests on the stage, and the pages of `examples/ui` in Chromium with the keyboard only. A new screen should pass the first kind of test with its own events, and show the
gallery of `examples/ui/gallery.vow`.
