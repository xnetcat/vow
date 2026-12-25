### The standard library

- `std/api.vow`: a type is an HTTP API. A constructor is a call, with its path and the type of its answer: `one(id: i64) @get("/books/{id}", Book)`. `derive (api)` makes the router of the server, which
  does not compile when a call has no function, a client, the requests of a page and an OpenAPI 3.1 description. `examples/books/` uses one type for all of them.
  Another site cannot call it: `wire.answer` says 403 to a request from one, unless the program names the site, and 415 to a body that is not JSON.
  It answers only as `localhost`, `127.0.0.1` and `[::1]`; a server with a name gives it, `wire.answer_to("shop.example", "", q, route)`. `http.is_asked_as(q, hosts)` is that test by itself.
- `std/soa.vow`: `derive (soa)` makes a container with one array for each field. A sum of one field of 2 million records takes 0.14 ms instead of 3.1 ms. That it behaves like a vector of records is
  proved for each type.

### The compiler and the tools

- Hover, definition, references, completion, help with arguments and colours know what a `derive` of the program made, such as `Shop.route`, also in other files and over packages.
  Before, only completion did. A rename of the type takes it along, and a rename of such a function says which `derive` it comes from.
