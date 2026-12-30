//! The diagnostic codes of the driver itself. `E4xxx` codes come from loading the files
//! of a program (LANGUAGE.md 4.1) and from its packages (E4010 to E4089); the `E3xxx` codes here are about the chosen target;
//! `E5050` is about what a program may reach, and `E5070` about what a test may in many orders of its threads.
//! `E2700` and `E2701` are about the stack a program needs (`vow check --stack`), `E2709` about locks in an order.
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
/// A program that uses something the chosen target does not provide, such as an `extern proc`
/// in a native program or a socket for WASI.
pub const E_UNSUPPORTED_ON_TARGET: &str = "E3900";
/// `vow build --target web` of a program that does not have the exports of a page.
pub const E_NO_PAGE: &str = "E3058";

/// A malformed `vow.pkg`.
pub const E_MANIFEST_SYNTAX: &str = "E4010";
/// A name that no package may have.
pub const E_PACKAGE_NAME: &str = "E4011";
/// A package version that is not MAJOR.MINOR.PATCH.
pub const E_PACKAGE_VERSION: &str = "E4012";
/// A dependency listed twice, out of order or on itself.
pub const E_DEPENDENCY_ENTRY: &str = "E4013";
/// A dependency address that is refused: an absolute path, a git address that may not be fetched, a partial commit hash.
pub const E_DEPENDENCY_SOURCE: &str = "E4014";
/// A dependency that cannot be read, has no `vow.pkg` or has another name there.
pub const E_DEPENDENCY_UNREADABLE: &str = "E4015";
/// Two versions of one package in a program.
pub const E_VERSION_CONFLICT: &str = "E4016";
/// A git package with a path dependency or a `file:` dependency it may not have.
pub const E_GIT_PATH_DEPENDENCY: &str = "E4017";
/// A `vow.lock` that is missing or does not match the manifests.
pub const E_LOCK_STALE: &str = "E4018";
/// A malformed `vow.lock`.
pub const E_LOCK_SYNTAX: &str = "E4019";
/// A git dependency that has not been fetched.
pub const E_NOT_FETCHED: &str = "E4020";
/// Package contents that do not match `vow.lock`.
pub const E_HASH_MISMATCH: &str = "E4021";
/// A package with contents that are not allowed: a symbolic link, a special file, too much.
pub const E_PACKAGE_CONTENTS: &str = "E4022";
/// A `pkg:` import in a file that belongs to no package.
pub const E_NO_PACKAGE: &str = "E4023";
/// An import of a package that is not a direct dependency.
pub const E_NOT_A_DEPENDENCY: &str = "E4024";
/// A malformed `pkg:` import path.
pub const E_PACKAGE_IMPORT_PATH: &str = "E4025";
/// An import of a file outside the importing package's directory.
pub const E_LEAVES_PACKAGE: &str = "E4026";
/// A declaration in a package file outside the package's names.
pub const E_PACKAGE_DECL_NAME: &str = "E4027";
/// An `extern "C"` in a file whose package does not say `ffi`.
pub const E_FFI_NOT_ALLOWED: &str = "E4040";
/// A dependency that calls C without `ffi` on its line.
pub const E_FFI_DEPENDENCY: &str = "E4041";
/// A library of C of which nothing says which file it is on the target.
pub const E_NO_LIBRARY: &str = "E4046";
/// `vow build --emit` of a program without an `export`.
pub const E_NO_EXPORTS: &str = "E4050";
/// `vow build --emit` of an `export` whose name cannot be one in C, or is that of another one there.
pub const E_NAME_IN_C: &str = "E4051";
/// A program that calls C and is built for Windows.
pub const E_NO_C_ON_WINDOWS: &str = "E4070";
/// A `test.` declaration that is not a `proc` returning `Bool`.
pub const E_NOT_A_TEST: &str = "E4028";
/// Fetching a git dependency failed.
pub const E_FETCH: &str = "E4029";
/// The validator found machine code that does not do what the program says: a mistake of the compiler.
pub const E_MISCOMPILED: &str = "E4120";

/// A program or a dependency that reaches more of the system than a `vow.pkg` allows.
pub const E_NOT_ALLOWED: &str = "E5050";

/// A test that is to run in many orders of its threads (`vow test --schedules`), but reaches files, the network or
/// something else outside, which are not the same each time.
pub const E_ORDERS_OUTSIDE: &str = "E5070";

/// `vow check --stack --most N`: a thread for which there is no bound.
pub const E_STACK_UNBOUNDED: &str = "E2700";
/// The same: one that may need more than that.
pub const E_STACK_TOO_LARGE: &str = "E2701";

/// Every code with its one-line description.
pub const ALL: &[(&str, &str)] = &[
    (E_IMPORT_CYCLE, "an import cycle"),
    (E_IMPORT_UNREADABLE, "an imported file that does not exist or cannot be read"),
    (E_IMPORT_NOT_VOW, "an import path that does not end in `.vow`"),
    (E_IMPORT_ABSOLUTE, "an absolute import path"),
    (E_IMPORT_NOT_UTF8, "an imported file that is not valid UTF-8"),
    (E_TOO_MANY_FILES, "a program of more than 10,000 files"),
    (E_UNSUPPORTED_ON_TARGET, "something that the target does not have: an `extern proc` in a native program, a socket for WASI preview 1, a thread for WASI and in a component, a type that nothing frees in a component"),
    (E_MANIFEST_SYNTAX, "a malformed `vow.pkg`"),
    (E_PACKAGE_NAME, "a name that no package may have"),
    (E_PACKAGE_VERSION, "a package version that is not MAJOR.MINOR.PATCH"),
    (E_DEPENDENCY_ENTRY, "a dependency listed twice, out of order or on itself"),
    (
        E_DEPENDENCY_SOURCE,
        "a dependency address that is refused: an absolute path, a git address that may not be fetched, a partial commit hash",
    ),
    (E_DEPENDENCY_UNREADABLE, "a dependency that cannot be read, has no `vow.pkg` or has another name there"),
    (E_VERSION_CONFLICT, "two versions of one package in a program"),
    (E_GIT_PATH_DEPENDENCY, "a git package with a path dependency or a `file:` dependency it may not have"),
    (E_LOCK_STALE, "a `vow.lock` that is missing or does not match the manifests"),
    (E_LOCK_SYNTAX, "a malformed `vow.lock`"),
    (E_NOT_FETCHED, "a git dependency that has not been fetched"),
    (E_HASH_MISMATCH, "package contents that do not match `vow.lock`"),
    (E_PACKAGE_CONTENTS, "a package with contents that are not allowed: a symbolic link, a special file, too much"),
    (E_NO_PACKAGE, "a `pkg:` import in a file that belongs to no package"),
    (E_NOT_A_DEPENDENCY, "an import of a package that is not a direct dependency"),
    (E_PACKAGE_IMPORT_PATH, "a malformed `pkg:` import path"),
    (E_LEAVES_PACKAGE, "an import of a file outside the importing package's directory"),
    (E_PACKAGE_DECL_NAME, "a declaration in a package file outside the package's names"),
    (E_NOT_A_TEST, "a `test.` declaration that is not a `proc` returning `Bool`"),
    (E_FETCH, "fetching a git dependency failed"),
    (E_MISCOMPILED, "a mistake of the compiler: the machine code is not that of the program"),
    (E_NO_PAGE, "a program without the exports of a page, built for the web"),
    (E_NOT_ALLOWED, "a program or a dependency that reaches more of the system than an `allow` of `vow.pkg` lists"),
    (E_ORDERS_OUTSIDE, "a test for `vow test --schedules` that reaches the outside world"),
    (E_STACK_UNBOUNDED, "a thread whose stack has no bound, with `vow check --stack --most`"),
    (E_STACK_TOO_LARGE, "a thread that may need more stack than `vow check --stack --most` allows"),
    (E_FFI_NOT_ALLOWED, "an `extern \"C\" proc` in a file without a package or in a package without the line `ffi`"),
    (E_FFI_DEPENDENCY, "a dependency that calls C, without `ffi` in its `dep` line"),
    (E_NO_LIBRARY, "a library of C without a file for the target, or with two"),
];
/// An example in a comment that does not hold (`vow doc`).
pub const E_EXAMPLE: &str = "E5101";
/// A program from an address that imports something else than the library.
pub const E_FAR_IMPORT: &str = "E5102";
