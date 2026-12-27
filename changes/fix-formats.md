### The standard library

- **`zip`**: `zip.open` reads the whole directory of an archive. It believed the number of entries in the end record, so a file with another number
  there had fewer entries than for other programs. An archive that contradicts itself, so that programs could see different files in it, is refused
  and the message says where: two ends, two directories, another number of entries, or an entry that is not what the directory says. `zip.Entry` has a new field `raw`.
- **`tar`**: a length in the header of a link, a directory, a device or a pipe means nothing, as with GNU tar. Bytes were read over behind some of
  them, and entries could be missing. Archives that programs read in different ways are refused. The pax header of Solaris is read.
- **`yaml`**: names, tags and empty values that come through an alias count for the limit, too, and all documents of a text share it.
- **`jpeg`**: a progressive picture may not have the same scan twice, so that a short file cannot take any amount of time.
- `tar`, `html.field`, cookies, `content.wanted`, `sse.next` and the headers of `jsonrpc` take time in proportion to the length of what they read. A search in
  one part of a text went on to its end. New: `text.find_byte_until(s, b, from, to)`.
- **`zone`**: a file of a time zone whose last name has no end is `broken`. The name ran into the next one.
- **`gzip`, `zip`, `png` and all else that unpacks deflate**: a block whose first literal, length and distance together take 50 to 55 bits could be unpacked
  wrongly. With a checksum, as in gzip, zlib, zip and PNG files, that was an error; `gzip.inflate` for data without a header gave wrong bytes. No packer that we
  tried writes such blocks, but they are valid.
