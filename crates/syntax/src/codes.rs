//! Every diagnostic code the front end emits. `E0xxx` codes come from the lexer and the
//! parser, `E1xxx` codes from name resolution and desugaring. Codes are stable: never
//! reuse or renumber one.

/// A character that cannot start any token, or that no source text may have: a lone carriage return, a control of the
/// direction of writing, a line separator, or a byte order mark.
pub const UNEXPECTED_CHAR: &str = "E0001";
/// An integer literal outside the range of `i64`.
pub const INT_OUT_OF_RANGE: &str = "E0002";
/// An integer literal with a `_` separator that is not between two digits.
pub const MALFORMED_INT: &str = "E0003";
/// A string literal with no closing `"` before the end of the file.
pub const UNTERMINATED_STRING: &str = "E0004";
/// A line break inside a string literal.
pub const NEWLINE_IN_STRING: &str = "E0005";
/// A backslash in a string or byte literal not followed by one of the escapes of section 2, or
/// a number in `\u{..}` that no character has.
pub const BAD_ESCAPE: &str = "E0006";
/// A float literal without a digit on both sides of its decimal point, without a decimal
/// point, without a digit in its exponent, or with a misplaced `_`.
pub const MALFORMED_FLOAT: &str = "E0007";
/// A float literal too large for an `f64`.
pub const FLOAT_OUT_OF_RANGE: &str = "E0008";
/// A token that the grammar does not allow at this point, including end of file.
pub const UNEXPECTED_TOKEN: &str = "E0100";
/// Two different arithmetic operators in one chain, or two different comparisons,
/// without parentheses (LANGUAGE.md 3.3).
pub const MIXED_OPERATORS: &str = "E0101";
/// A comparison used as an operand of the same comparison, such as `a < b < c`.
pub const CHAINED_COMPARISON: &str = "E0102";
/// Expressions nested deeper than the parser allows, or a declaration whose core term
/// would be too deep to build safely.
pub const NESTING_TOO_DEEP: &str = "E0103";
/// A universe level `Type(n)` with `n` larger than `u32::MAX - 1`.
pub const LEVEL_OUT_OF_RANGE: &str = "E0104";

/// `ref` on a parameter that cannot be borrowed: a lambda parameter, a function type
/// binder, a data type parameter, a constructor field, a `builtin type` parameter or a
/// loop variable.
pub const REF_NOT_ALLOWED: &str = "E0105";
/// `decreases` on a `proc`.
pub const DECREASES_ON_PROC: &str = "E0106";
/// An `import` after the first declaration of a file.
pub const IMPORT_AFTER_DECL: &str = "E0107";
/// A string literal that must be valid UTF-8 (an import path or an extern module or
/// name) and is not.
pub const NOT_UTF8: &str = "E0108";

/// A constructor in a pattern written with its type, as in expressions.
pub const PATTERN_PATH: &str = "E0110";
/// Patterns of one match that do not fit together: a constructor and a number for the same
/// value, or a constructor with different numbers of fields.
pub const PATTERNS_DISAGREE: &str = "E0111";
/// An arm that no value reaches, because the arms before it take them all.
pub const UNREACHABLE_ARM: &str = "E0112";
/// A match on numbers or strings without a last arm `_`.
pub const NO_DEFAULT: &str = "E0113";
/// `as`, `with` or `returns` on a match with nested patterns, numbers or strings.
pub const PATTERN_ANNOTATION: &str = "E0114";
/// Patterns whose translation would be too large.
pub const TOO_MANY_CASES: &str = "E0115";
/// A byte literal `'..'` that is not one byte.
pub const NOT_ONE_BYTE: &str = "E0116";

/// A name that is neither a local binder nor a global declared earlier.
pub const UNKNOWN_NAME: &str = "E1001";
/// `_` referenced, or used to name a declaration, a constructor or an arm pattern.
pub const UNDERSCORE: &str = "E1002";
/// A declaration whose name is already declared.
pub const DUPLICATE_DECL: &str = "E1003";
/// Two constructors with the same name in one data type.
pub const DUPLICATE_CTOR: &str = "E1004";
/// Two binders with the same name in one `match` arm, counting `with h`.
pub const DUPLICATE_BINDER: &str = "E1005";
/// A `fn` or `proc` with no parameters referenced other than as `f()`.
pub const ZERO_PARAM_CALL: &str = "E1006";
/// An empty argument list `()` on something that is not a zero-parameter `fn` or `proc`.
pub const EMPTY_ARGS: &str = "E1007";
/// A `proc` called with the wrong number of arguments or referenced without a call.
pub const PROC_ARITY: &str = "E1008";
/// A special form (`Eq`, `refl`, `Eq.elim`) not applied to exactly its arguments.
pub const SPECIAL_ARITY: &str = "E1009";
/// A `proc` call or a `loop` where only pure code is allowed: a `ghost let` value, a
/// type, a lambda, a `fn` body, a `decreases` measure or a known ghost argument.
pub const PROC_CALL_FORBIDDEN: &str = "E1010";
/// A declaration under a path prefix reserved by [`crate::Globals::reserve_prefix`],
/// such as `std.foo` in a user file.
pub const RESERVED_PREFIX: &str = "E1011";
/// A `builtin` declaration in a file parsed without
/// [`crate::ParseOptions::allow_builtin`].
pub const BUILTIN_NOT_ALLOWED: &str = "E1012";
/// `continue` or `break` outside any loop, or inside a lambda inside a loop.
pub const OUTSIDE_LOOP: &str = "E1013";
/// `continue` with a different number of arguments than the innermost loop has variables.
pub const CONTINUE_ARITY: &str = "E1014";
/// A global declared in a file that is neither this file nor visible to it.
pub const NOT_VISIBLE: &str = "E1015";
/// A `proc(..) => ..` as the value of a `let` without a type.
pub const PROC_WITHOUT_TYPE: &str = "E1016";
/// In the range of ownership codes: a rule of `par let`, which only the source can show.
pub const PAR_EARLIER_RESULT: &str = "E2531";

/// In the range of the codes of views: `-> ref T` where nothing can be lent.
pub const LENDS: &str = "E2550";

/// A word in `derive (..)` that is not one of those of LANGUAGE.md 5.8, or one that comes twice.
pub const DERIVE_WORD: &str = "E1040";
/// A derived function needs a function that does not exist or that the file does not see.
pub const DERIVE_FUNCTION: &str = "E1041";
/// A field whose type has no name, so that nothing can be derived for it.
pub const DERIVE_FIELD: &str = "E1042";
/// A ghost field that `from_json` or a generator cannot fill in.
pub const DERIVE_PROOF: &str = "E1043";
/// A word after `derive` names something that is no `fn` or `proc` from `ref derive.Data` to `derive.Made` of another file.
pub const DERIVE_NOT_ONE: &str = "E1085";
/// A `derive` of the program that does not end, needs too much memory or stops.
pub const DERIVE_RUN: &str = "E1086";
/// A `derive` of the program that reaches the system.
pub const DERIVE_SYSTEM: &str = "E1087";
/// A `derive` of the program says that it cannot be used for this type.
pub const DERIVE_REFUSED: &str = "E1088";
/// An option `@name` that no word of the `derive` reads, that comes twice, or with a value that it cannot have.
pub const DERIVE_OPTION: &str = "E1089";
/// A `derive` of the program made something that it may not declare.
pub const DERIVE_MADE: &str = "E1090";
/// In what a `derive` of the program made, a variable hides a name of the program.
pub const DERIVE_CAPTURE: &str = "E1091";
/// A group `rec { .. }` that is empty or holds something other than procs.
pub const GROUP_MEMBER: &str = "E1044";
/// `derive (gen)` for a type whose values all contain another one.
pub const GEN_ENDLESS: &str = "E1060";
/// A parameter of a test for which no value can be made.
pub const PROPERTY_PARAM: &str = "E1061";
/// The name of a `bench "..." { .. }` that cannot be one.
pub const BENCH_NAME: &str = "E5100";
/// A type in an `extern "C"` that C has no counterpart for.
pub const FOREIGN_TYPE: &str = "E4042";
/// A proof that an `extern "C"` wants from C.
pub const FOREIGN_PROOF: &str = "E4043";
/// What cannot be the name of a function of C or of a library.
pub const FOREIGN_SYMBOL: &str = "E4044";
/// A `}` in a text with values that ends no value.
pub const TEXT_BRACE: &str = "E1070";
/// A `where` with something that is not a condition.
pub const WHERE_CONDITION: &str = "E1071";
/// What follows the condition of a constructor looks like another condition, and would be a
/// constructor.
pub const WHERE_LIST: &str = "E1072";

/// A proc that needs a service, or an operation of one, where nothing gives it.
pub const SERVICE_MISSING: &str = "E1050";
/// A name after `needs` or `provide` that is no service, or a service elsewhere.
pub const NOT_A_SERVICE: &str = "E1051";
/// A service with the wrong number of arguments, or twice in one `needs` or `provide`.
pub const SERVICE_ARGUMENTS: &str = "E1052";
/// A `provide` that does not give each operation of its service once, with its parameters.
pub const SERVICE_OPERATIONS: &str = "E1053";
/// `needs` on what is started from outside, for a service with an operation that no proc
/// carries out.
pub const SERVICE_NOT_REAL: &str = "E1054";
/// `needs` on a `fn`, or an operation of a service in one.
pub const SERVICE_IN_FN: &str = "E1055";
/// A proc with `needs` as a function value, or a call of one that is started from outside:
/// what it needs would get lost.
pub const SERVICE_LOST: &str = "E1056";
/// `e?` where the rest of the function cannot be left out.
pub const TRY_NO_REST: &str = "E1058";
/// The lines of a `"""` string that do not stand between its quotes, or that are indented less.
pub const TEXT_LINES: &str = "E0120";
/// A range or a string after `in` that says nothing about a number.
pub const EMPTY_SET: &str = "E0121";
pub const FIELD_TWICE: &str = "E0122";
pub const NO_BOUND: &str = "E0123";
pub const FOR_CONTINUE: &str = "E0124";
pub const FOR_OVER: &str = "E0125";
/// `f(count = 3)` where the parameter at that place has another name, or none.
pub const ARGUMENT_NAME: &str = "E0126";
pub const CONST_VALUE: &str = "E0127";
/// A pattern would give the name of a constant to whatever value is there.
pub const CONST_PATTERN: &str = "E0128";
/// An interface that is not about one type, asks for nothing, or has a member twice, without a name or without parameters.
pub const INTERFACE: &str = "E1120";
/// Something that is no interface after `instance` or after `T:` in a `where`.
pub const NOT_AN_INTERFACE: &str = "E1121";
/// `where T: Name` for something that is no type parameter, or in a declaration that cannot ask for it.
pub const BOUND: &str = "E1122";
/// An instance for something that is no type, or for some of the types that a type with parameters makes.
pub const INSTANCE_TYPE: &str = "E1123";
/// An instance that is neither in the file of its interface nor in that of its type.
pub const INSTANCE_PLACE: &str = "E1124";
/// A second instance of an interface for a type.
pub const INSTANCE_TWICE: &str = "E1125";
/// An instance that lacks a function, or that has a member which does not fit its interface.
pub const INSTANCE_MEMBER: &str = "E1126";
/// `by derive` for an interface of which nothing says how.
pub const INSTANCE_DERIVE: &str = "E1129";
/// A function that would hide what an instance gives the operators.
pub const INSTANCE_HIDDEN: &str = "E1130";

/// `ends` or `forever` on a `fn`.
pub const ENDS_ON_FN: &str = "E2704";
/// A loop with `ends` and no measure.
pub const ENDS_WITHOUT_MEASURE: &str = "E2705";

/// Every code with its one-line description.
pub const ALL: &[(&str, &str)] = &[
    (UNEXPECTED_CHAR, "a character that cannot start any token"),
    (INT_OUT_OF_RANGE, "an integer literal outside the range of i64"),
    (MALFORMED_INT, "an integer literal with a misplaced `_` separator"),
    (UNTERMINATED_STRING, "a string literal without a closing quote"),
    (NEWLINE_IN_STRING, "a line break inside a string literal"),
    (BAD_ESCAPE, "an invalid escape in a string or byte literal, or a number in `\\u{..}` that no character has"),
    (UNEXPECTED_TOKEN, "a token the grammar does not allow here"),
    (MIXED_OPERATORS, "two different comparisons in one chain, without parentheses"),
    (CHAINED_COMPARISON, "a comparison used as an operand of the same comparison"),
    (NESTING_TOO_DEEP, "expressions nested too deeply or a core term too deep"),
    (LEVEL_OUT_OF_RANGE, "a universe level larger than u32::MAX - 1"),
    (REF_NOT_ALLOWED, "`ref` on a parameter that cannot be borrowed"),
    (DECREASES_ON_PROC, "`decreases` on a proc"),
    (IMPORT_AFTER_DECL, "an import after a declaration"),
    (NOT_UTF8, "an import path or extern name that is not valid UTF-8"),
    (UNKNOWN_NAME, "a name that is not a local or an earlier global"),
    (UNDERSCORE, "`_` referenced or used where a real name is required"),
    (DUPLICATE_DECL, "a declaration name that is already declared"),
    (DUPLICATE_CTOR, "two constructors with the same name in one type"),
    (DUPLICATE_BINDER, "two binders with the same name in one match arm"),
    (ZERO_PARAM_CALL, "a zero-parameter fn or proc used other than as `f()`"),
    (EMPTY_ARGS, "`()` on something that is not a zero-parameter fn or proc"),
    (PROC_ARITY, "a proc not called with exactly its number of arguments"),
    (SPECIAL_ARITY, "a special form not applied to exactly its arguments"),
    (PROC_CALL_FORBIDDEN, "a proc call or loop in a ghost let, type, lambda, fn body or known ghost argument"),
    (RESERVED_PREFIX, "a declaration under a reserved path prefix such as `std`"),
    (BUILTIN_NOT_ALLOWED, "a builtin declaration outside the standard library"),
    (OUTSIDE_LOOP, "continue or break outside a loop"),
    (CONTINUE_ARITY, "continue with the wrong number of arguments"),
    (NOT_VISIBLE, "a global declared in a file that is not imported"),
    (MALFORMED_FLOAT, "a float literal not of the form `1.0` or `2.5e-3`"),
    (FLOAT_OUT_OF_RANGE, "a float literal too large for an f64"),
    (PROC_WITHOUT_TYPE, "a `proc(..) => ..` as the value of a `let` without a type"),
    (PATTERN_PATH, "a constructor in a pattern written with its type"),
    (PATTERNS_DISAGREE, "patterns of one match that do not fit together"),
    (UNREACHABLE_ARM, "an arm that is never reached"),
    (NO_DEFAULT, "a match on numbers or strings without a last arm `_`"),
    (PATTERN_ANNOTATION, "`as`, `with` or `returns` on a match with nested patterns, numbers or strings"),
    (TOO_MANY_CASES, "patterns whose translation would be too large"),
    (PAR_EARLIER_RESULT, "a branch of a `par let` mentions the result of an earlier branch"),
    (DERIVE_WORD, "a word after `derive` that is none, or that comes twice"),
    (DERIVE_FUNCTION, "a type does not have the function that is needed: for a field, by a `derive` of the type around it; for a parameter of a test, `gen`, from `import \"std/gen.vow\";` or `derive (gen)`"),
    (DERIVE_FIELD, "`derive` for a field whose type has no name, such as a function type"),
    (DERIVE_PROOF, "`derive (json)` or `derive (gen)` for a ghost field that is not an equation"),
    (DERIVE_NOT_ONE, "a word after `derive` that names something other than a `fn` or `proc` from `ref derive.Data` to `derive.Made` in an imported file"),
    (DERIVE_RUN, "a `derive` of the program that does not end, needs too much memory or stops"),
    (DERIVE_SYSTEM, "a `derive` of the program that reaches the system"),
    (DERIVE_REFUSED, "a `derive` of the program that says it cannot be used for this type"),
    (DERIVE_OPTION, "an option `@name` that no word of the `derive` reads, that comes twice, or with a value that it cannot have"),
    (DERIVE_MADE, "a `derive` of the program that made something it may not declare"),
    (DERIVE_CAPTURE, "a variable in what a `derive` of the program made that hides a name of the program"),
    (GROUP_MEMBER, "a group `rec { .. }` that is empty or holds something other than only procs or only `fn`s"),
    (TEXT_BRACE, "a `}` in a text with values `$\"..\"` that ends no value"),
    (WHERE_CONDITION, "a `where` with something that is not a condition"),
    (WHERE_LIST, "a second condition after the `where` of a constructor, which would be a constructor"),
    (SERVICE_MISSING, "a proc that needs a service, or an operation of one, where nothing gives it"),
    (NOT_A_SERVICE, "something that is no service after `needs` or `provide`, or a service anywhere else"),
    (SERVICE_ARGUMENTS, "a service with the wrong number of arguments, or twice in one `needs` or `provide`"),
    (SERVICE_OPERATIONS, "a `provide` that does not give every operation of its service once, with its parameters"),
    (SERVICE_NOT_REAL, "`needs` on `main`, an export or a test for a service with an operation that no proc carries out"),
    (SERVICE_IN_FN, "`needs` on a `fn`, or an operation of a service in one"),
    (SERVICE_LOST, "a proc with `needs` as a function value, or a call of one that is started from outside"),
    (TRY_NO_REST, "`e?` where the function cannot be left"),
    (GEN_ENDLESS, "`derive (gen)` for a type without a constructor that a value could end with"),
    (PROPERTY_PARAM, "a parameter of a test for which no value can be made at random"),
    (BENCH_NAME, "the name of a `bench` block that is empty, too long, or has a control character, a quote or a backslash"),
    (FOREIGN_TYPE, "a type in an `extern \"C\"` that C has no counterpart for"),
    (FOREIGN_PROOF, "a proof that an `extern \"C\"` wants from C"),
    (FOREIGN_SYMBOL, "what cannot be the name of a function of C, a message of Objective-C or a library"),
    (TEXT_LINES, "a `\"\"\"` string whose quotes do not stand on lines of their own, or a line of it that is indented less than its closing quotes"),
    (EMPTY_SET, "a range or a string after `in` without any number in it, or a string with a character outside ASCII"),
    (FIELD_TWICE, "a field given twice after `with`"),
    (NO_BOUND, "`type T = ..` without a `where`"),
    (FOR_CONTINUE, "`continue` in a `for` with more values than the loop has"),
    (FOR_OVER, "`for x in v` over a value that nothing owns"),
    (LENDS, "`-> ref T` on what has no `ref` parameter, on an `export`, an `extern` or an operation of a service, or `ref(a)` with an `a` that is no `ref` parameter"),
    (CONST_VALUE, "a `const` with a value that is not made of literals, operators, constructors and other constants, or a list that does not fit its type"),
    (ARGUMENT_NAME, "an argument with a name that is not that of the parameter at its place"),
    (CONST_PATTERN, "the name of a constant in a pattern, which does not compare with it"),
    (INTERFACE, "an interface that is not about one type, asks for nothing, or has a member twice, without a name or without parameters, or a parameter twice"),
    (NOT_AN_INTERFACE, "something that is no interface after `instance`, or after `T:` in a `where`"),
    (BOUND, "`where T: Name` for something that is no type parameter, or in a declaration that cannot ask for it"),
    (INSTANCE_TYPE, "an instance for something that is no type, for only some of the types that a type with parameters makes, or for an owned type when the interface is for values that may be copied"),
    (INSTANCE_PLACE, "an instance that is neither in the file of its interface nor in that of its type"),
    (INSTANCE_TWICE, "a second instance of an interface for a type"),
    (INSTANCE_MEMBER, "an instance that lacks a function or an instance that its interface asks for, or has a member that does not fit or names a parameter twice"),
    (INSTANCE_DERIVE, "`instance .. by derive` for an interface of which nothing says how to derive it"),
    (INSTANCE_HIDDEN, "A function that would hide what an instance gives the operators"),
    (ENDS_ON_FN, "`ends` or `forever` on a `fn`, which always ends"),
    (ENDS_WITHOUT_MEASURE, "a loop with `ends` that does not say by what"),
];
