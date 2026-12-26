# varc

`varc pack DIRECTORY FILE`, `varc unpack FILE DIRECTORY` and `varc list FILE` work on `.tar`, `.tar.gz`, `.tgz`, `.tar.zst`, `.tar.lz4` and `.zip` files. The contents of files go
through in pieces, so 4 GB take no more memory than 4 MB. The list of what is in a zip file, with all names, is in memory. `tar`, `unzip` and Python's `tarfile` and `zipfile` read what it writes, and it reads what they write.

A name that leads out of the directory, such as `../../.ssh/authorized_keys`, is left out with a message and the status 1. The same holds, on every system, for a name with a `\` or with a disk (`C:`) in
front, and for links and devices, which Vow's library cannot make. The times of the files are not set. A link that is in the directory already is not followed. Another process that may write to the directory can lead `varc` out of it while
it unpacks, and out of the source while it packs, because files are opened by their whole path.

A new archive replaces an old one when it is complete. If DIRECTORY cannot be opened or a file cannot be read to its end, the status is 2 and the old archive stays. What cannot be
opened inside of DIRECTORY is left out, with the status 1.

Each file that is unpacked replaces what was there when all of it came. Whether its bytes are right depends on the format:

- `.zip` has a checksum for each file. It is compared first, and a damaged file replaces nothing.
- `.tar.gz`, `.tar.xz`, `.tar.zst` and `.tar.lz4` have checksums behind many files or all of them. If one is wrong, the status is 2, and the files before it have been replaced.
- `.tar` has none for the contents of files, and the program that wrote a `.tar.zst` or `.tar.lz4` may have left them out. Damage can stay unnoticed there.

To keep what is there until all is known to be right, unpack into a new directory.
