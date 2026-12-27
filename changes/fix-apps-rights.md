### The compiler and the tools

- `vsed -i`, `vreplace`, `vtoml set`, `del` and `fmt`, `vdiff --apply` and `vproto -o` leave the access rights of a file as they were. The new file has the access list of the old
  one (POSIX ACL, the ACL of macOS, the DACL of Windows) and none that only its directory gave it, its owner, its group, setuid and setgid, and on Linux and macOS its extended
  attributes, all before anything is written to it. Before, the list was lost, and with it the owning group or somebody in the list of the directory could read a file that was closed to them.
- Where a new file cannot have all of that, for example because the old one belongs to somebody else, the old one is written over, and if it would lose something by that or may not be
  written, it stays as it is and the tool says so. Before, it became a file of whoever ran the tool.

### The standard library

- `fs.copy_access`, `fs.attributes`, `fs.attribute`, `fs.set_attribute` and `fs.remove_attribute`: access lists and extended attributes of open files.
