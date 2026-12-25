### Speed

- **A heap on Linux asks for pages of 2 MB only while the system has some.** On a machine that has run for weeks its memory is often so scattered that there are none, and each try
  cost milliseconds in vain: sorting 50 MB with eight threads took 22 s and takes 6 s now. Where there are such pages, nothing changes.
