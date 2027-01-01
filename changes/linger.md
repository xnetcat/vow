### The library

- A server that closes a connection behind its last answer goes on reading for longer, until it has heard nothing for a second instead of 200 ms, and for about 5 seconds at most. A client that is far away and still sends, for example an upload that was refused, gets the answer and no broken connection.
