//! The diagnostic codes of the driver itself. `E4xxx` codes come from loading the files
//! of a program (LANGUAGE.md 9.2); the one `E3xxx` code here is about the chosen target.
//! Codes are stable: never reuse or renumber one.

/// An import that leads, through any chain of imports, back to the importing file.
pub const E_IMPORT_CYCLE: &str = "E4001";
/// An imported file that does not exist or cannot be read.
pub const E_IMPORT_UNREADABLE: &str = "E4002";
/// An import path that does not end in `.vow`.
pub const E_IMPORT_NOT_VOW: &str = "E4003";
/// An absolute import path.
pub const E_IMPORT_ABSOLUTE: &str = "E4004";
/// An imported file that is not valid UTF-8.
pub const E_IMPORT_NOT_UTF8: &str = "E4005";
/// A program of more files than [`crate::load::MAX_FILES`].
pub const E_TOO_MANY_FILES: &str = "E4006";
/// A program that uses something the chosen target does not provide: an `extern proc`
/// on `linux-x86_64`.
pub const E_UNSUPPORTED_ON_TARGET: &str = "E3900";

/// Every code with its one-line description.
pub const ALL: &[(&str, &str)] = &[
    (E_IMPORT_CYCLE, "an import cycle"),
    (E_IMPORT_UNREADABLE, "an imported file that does not exist or cannot be read"),
    (E_IMPORT_NOT_VOW, "an import path that does not end in `.vow`"),
    (E_IMPORT_ABSOLUTE, "an absolute import path"),
    (E_IMPORT_NOT_UTF8, "an imported file that is not valid UTF-8"),
    (E_TOO_MANY_FILES, "a program of more than 10,000 files"),
    (E_UNSUPPORTED_ON_TARGET, "an `extern proc` in a program built for linux-x86_64"),
];
