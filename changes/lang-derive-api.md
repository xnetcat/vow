### The standard library

- `std/api.vow`: a type is an HTTP API. A constructor is a call, with its path and the type of its answer: `one(id: i64) @get("/books/{id}", Book)`. `derive (api)` makes the router of the server, which
  does not compile when a call has no function, a client, the requests of a page and an OpenAPI 3.1 description. `examples/books/` uses one type for all of them.
- `std/soa.vow`: `derive (soa)` makes a container with one array for each field. A sum of one field of 2 million records takes 0.14 ms instead of 3.1 ms. That it behaves like a vector of records is
  proved for each type.
