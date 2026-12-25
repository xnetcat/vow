Write `notes.vow`, an HTTP server that keeps notes in memory. `vow run notes.vow -- PORT` listens on 127.0.0.1.

- `PUT /notes/NAME`: keeps the body of the request under NAME. Status 201 when there was none with this name, 200 when it takes the place of an older one.
- `GET /notes/NAME`: status 200 with the text, or 404.
- `DELETE /notes/NAME`: status 204, or 404 when there is none.
- `GET /notes`: status 200 with the names, sorted, one on a line, each with a line feed after it.
- Any other method on these two kinds of paths: 405. Any other path: 404.

It goes on until it is stopped, also when a client closes its connection.
