### The compiler and the tools

- On Windows, about one `vow` command in a thousand never ended on a busy machine, after it had done and printed everything: Windows
  killed its second thread while that held a lock, and the first one waited for the lock. The second thread now ends first.
