# Vendored dependencies

SQLite's official amalgamation is linked into `oksolc` and `libsolc` for the
persistent compiler cache and browser snapshots.

## SQLite provenance

SQLite 3.54.1 was downloaded from the official project over HTTPS on
2026-11-20.

- Archive URL `https://www.sqlite.org/2026/sqlite-amalgamation-3540100.zip`
- Archive SHA3-256 `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30`
- `sqlite3.c` SHA3-256 `e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81`

The archive hash and source-file hash match SQLite's download and 3.54.1
release pages. The vendored amalgamation consists of `sqlite3.c`,
`sqlite3.h`, and `sqlite3ext.h`. SQLite is dedicated to the public domain.
[SQLite copyright](https://www.sqlite.org/copyright.html)
