//! Kernel diagnostic codes. Codes are stable: never renumber, only append.

pub const E_HOLE: &str = "E2001";
pub const E_MISMATCH: &str = "E2002";
pub const E_UNBOUND: &str = "E2003";
pub const E_UNKNOWN_GLOBAL: &str = "E2004";
pub const E_REDECLARED: &str = "E2005";
pub const E_NOT_TYPE: &str = "E2006";
pub const E_NOT_FUNCTION: &str = "E2007";
pub const E_FIELD_UNIVERSE: &str = "E2008";
pub const E_UNIVERSE_OVERFLOW: &str = "E2009";
pub const E_POSITIVITY: &str = "E2010";
pub const E_TERMINATION: &str = "E2011";
pub const E_GHOST_AT_RUNTIME: &str = "E2012";
pub const E_PROC_IN_GHOST: &str = "E2013";
pub const E_PROC_IN_FN: &str = "E2014";
pub const E_PROC_PLACEMENT: &str = "E2015";
pub const E_NOT_DATA: &str = "E2016";
pub const E_MISSING_ARM: &str = "E2017";
pub const E_DUPLICATE_ARM: &str = "E2018";
pub const E_ARM_ARITY: &str = "E2019";
pub const E_UNKNOWN_CTOR: &str = "E2020";
pub const E_CANNOT_INFER: &str = "E2021";
pub const E_CANNOT_GENERALISE: &str = "E2022";
pub const E_MULT_MISMATCH: &str = "E2023";
pub const E_ELIM_MOTIVE: &str = "E2024";
pub const E_TOO_LARGE: &str = "E2025";
pub const E_TOO_DEEP: &str = "E2026";
pub const E_STR_TYPE: &str = "E2027";
pub const E_LINEAR_FIELD: &str = "E2028";
pub const E_REF: &str = "E2029";
pub const E_EXTERN_LINK: &str = "E2030";
pub const E_LOOP_PLACEMENT: &str = "E2031";
pub const E_LOOP_TAIL: &str = "E2032";
pub const E_CONTINUE_ARITY: &str = "E2033";
pub const E_AUTO_GOAL: &str = "E2034";
pub const E_AUTO_UNPROVED: &str = "E2035";
pub const E_DECREASES: &str = "E2036";
pub const E_DECREASES_UNPROVED: &str = "E2037";
pub const E_ENDS: &str = "E2702";
pub const E_ROUNDS: &str = "E2703";
pub const E_COMPILE: &str = "E2720";
pub const E_GAVE_UP: &str = "E2038";
pub const E_NOT_PLACE: &str = "E2050";
pub const E_PROJECTION_PARTIAL: &str = "E2051";
pub const E_FIELD_ACCESS: &str = "E2052";
pub const E_UNKNOWN_FIELD: &str = "E2053";
pub const E_LEFT_OUT: &str = "E2070";
/// Numbered with the other errors about interfaces, which the parser reports.
pub const E_NO_INSTANCE: &str = "E1128";
pub const E_TWO_INSTANCES: &str = "E1127";
pub const E_PARAMETER_TYPE: &str = "E2071";
pub const E_NOT_INDEXED: &str = "E2072";
pub const E_NO_TEXT: &str = "E2073";
pub const E_NO_EQUALITY: &str = "E1100";
pub const E_LENDS_NOTHING: &str = "E1101";
pub const E_REST_IS_CTOR: &str = "E1102";
pub const E_WITH_CTORS: &str = "E1103";
pub const E_NOT_REFINED: &str = "E1104";
pub const E_CONSTANT: &str = "E1105";
pub const E_OVERFLOW: &str = "E1150";
pub const E_REST_USELESS: &str = "E2080";
pub const E_REST_LINEAR: &str = "E2081";
pub const E_REST_TOO_LARGE: &str = "E2082";
pub const E_VARIABLE_IS_CTOR: &str = "E2083";
pub const E_LENDS_COPY: &str = "E2551";
pub const E_PAR_RESULT: &str = "E2539";
pub const E_REC_MEMBER: &str = "E2540";
pub const E_INTERNAL: &str = "E2099";
pub const E_FLOAT_TYPE: &str = "E2040";
pub const E_TRY_TYPE: &str = "E2060";
pub const E_TRY_MISMATCH: &str = "E2061";
pub const E_TRY_NOT_FREED: &str = "E2062";
pub const E_TRY_BORROWED: &str = "E2063";
pub const E_TRY_RESULT_UNKNOWN: &str = "E2064";

/// Every kernel code with a one-line description.
pub const ALL: &[(&str, &str)] = &[
    (E_HOLE, "a hole `?`; lists the goal and the variables in scope"),
    (E_MISMATCH, "type mismatch; notes give the expected and actual types in normal form"),
    (E_UNBOUND, "a de Bruijn index outside the variables in scope"),
    (E_UNKNOWN_GLOBAL, "a global name that is not declared (yet)"),
    (E_REDECLARED, "a declaration or constructor name that is already declared"),
    (E_NOT_TYPE, "a term in a type position whose type is not a universe"),
    (E_NOT_FUNCTION, "an application whose function does not have a function type"),
    (E_FIELD_UNIVERSE, "a constructor field lives in a higher universe than its data type"),
    (E_UNIVERSE_OVERFLOW, "a universe level too large to represent"),
    (E_POSITIVITY, "a data type occurs in its own constructor other than as a whole field type applied to its parameters, or as the element type of a vec.Vec"),
    (E_TERMINATION, "a recursive fn whose recursive calls are not all structurally decreasing on one parameter"),
    (E_GHOST_AT_RUNTIME, "a ghost variable used in runtime mode"),
    (E_PROC_IN_GHOST, "a proc mentioned in ghost mode (a type, a ghost argument, a ghost let, a motive or a proof)"),
    (E_PROC_IN_FN, "a proc mentioned in the body of a fn"),
    (E_PROC_PLACEMENT, "a proc call that is unsaturated, nested in an expression, inside a lambda, or not a let value or tail of a proc body"),
    (E_NOT_DATA, "a match scrutinee whose type is not a data type"),
    (E_MISSING_ARM, "a match with no arm for some constructor"),
    (E_DUPLICATE_ARM, "a match with two arms for the same constructor"),
    (E_ARM_ARITY, "a match arm binding a different number of fields than its constructor has"),
    (E_UNKNOWN_CTOR, "a match arm naming a constructor that the scrutinee's type does not have"),
    (E_CANNOT_INFER, "a term whose type cannot be inferred here (a match without `returns`, a hole, an escaping opaque let)"),
    (E_CANNOT_GENERALISE, "a match goal that cannot be generalised over the scrutinee because other hypotheses mention it"),
    (E_MULT_MISMATCH, "a lambda whose binder multiplicity differs from the expected function type"),
    (E_ELIM_MOTIVE, "an Eq.elim motive that does not have type (y: A) -> Eq(A, a, y) -> Type(k)"),
    (E_TOO_LARGE, "a normal form the kernel must write out (an inferred let type, a match motive) exceeds its size limit"),
    (E_TOO_DEEP, "a declaration whose terms are nested more deeply than the kernel supports"),
    (E_STR_TYPE, "a string literal while `Str` is not a declared builtin type with no parameters of sort Own"),
    (E_LINEAR_FIELD, "a data type in Type(n) with a non-ghost field of linear type"),
    (E_REF, "a `ref` binder that is not a parameter of a fn, proc, extern or builtin, or whose type is not linear"),
    (E_EXTERN_LINK, "an imported (extern) function that is not a proc"),
    (E_LOOP_PLACEMENT, "a loop outside a proc body, in ghost code, inside a lambda, or not where a proc call may appear"),
    (E_LOOP_TAIL, "a continue or break that is not in tail position of a loop body, or a loop-body tail that is neither"),
    (E_CONTINUE_ARITY, "a continue whose number of arguments differs from the number of loop variables"),
    (E_AUTO_GOAL, "an auto whose goal is unknown, or is no arithmetic fact and was not proved"),
    (E_AUTO_UNPROVED, "an auto goal the arithmetic solver could not prove; lists the goal and the facts available"),
    (E_DECREASES, "a recursive occurrence that is not a fully applied call, in a function with a measure"),
    (E_DECREASES_UNPROVED, "a recursive call whose measure the solver could not show to decrease; lists the goals and facts"),
    (E_GAVE_UP, "the kernel gave up after its step budget for evaluation and conversion (or their depth limit): the declaration is not verified"),
    (E_NOT_PLACE, "a linear part of a value (a projection such as vec.at, or a field) used at run time other than as a `ref` argument or the scrutinee of a match"),
    (E_PROJECTION_PARTIAL, "a projection such as vec.at used at run time without all its arguments"),
    (E_FIELD_ACCESS, "field access on a value whose type is not a data type with exactly one constructor"),
    (E_UNKNOWN_FIELD, "field access with a name that is not a field; lists the fields"),
    (E_LENDS_COPY, "a result `-> ref T` of a type whose values are copied"),
    (E_PAR_RESULT, "a branch of a `par let` that mentions the result of an earlier one, or a `par let` without its last branch"),
    (E_INTERNAL, "the kernel failed without a more specific diagnostic (a kernel bug)"),
    (E_FLOAT_TYPE, "a float literal while `f64` is not a declared builtin type with no parameters of sort Type"),
    (E_NO_INSTANCE, "a function asks for an interface that the type has no instance of, or is recorded as a member and has another type"),
    (E_TWO_INSTANCES, "a call whose arguments have different types, each with its own instance of the interface that the call needs"),
    (E_LEFT_OUT, "an argument that a call leaves out and that does not follow from the other arguments or from the expected type"),
    (E_PARAMETER_TYPE, "a parameter of a lambda without a type, where nothing says what it is"),
    (E_NOT_INDEXED, "`a[i]` on a value that has no elements by number"),
    (E_NO_TEXT, "a value in a `$\"..{x}..\"` whose type has no text"),
    (E_TRY_TYPE, "`e?` where the type of `e` has not one constructor `ok` or `some`, with at most one value, and others"),
    (E_TRY_MISMATCH, "`e?` where the result type of the function has not every other constructor of the type of `e`"),
    (E_TRY_NOT_FREED, "`?` may leave the function while a value is alive that it cannot free"),
    (E_TRY_BORROWED, "`?` would pass on a part of a value that is only borrowed"),
    (E_TRY_RESULT_UNKNOWN, "`?` where the result type of the function is not known"),
    (E_REST_USELESS, "an arm `_` although every constructor has an arm"),
    (E_LENDS_NOTHING, "`match ref` on a new value, which nothing owns"),
    (E_OVERFLOW, "a sum, difference or product that is not shown to fit into an `i64`, in a package with `overflow prove`"),
    (E_NOT_REFINED, "a value whose refinement type has a condition that `auto` does not prove of it"),
    (E_CONSTANT, "the value of a `const` that is not known when the program is compiled"),
    (E_WITH_CTORS, "`x with { .. }` for a value whose type does not have one constructor"),
    (E_REST_IS_CTOR, "the name for the value in the last arm of a match is a constructor of its type"),
    (E_REST_LINEAR, "an arm `_` for a constructor with a linear field, which it would lose"),
    (E_REST_TOO_LARGE, "arms `_` that stand for too much text"),
    (E_VARIABLE_IS_CTOR, "an unused variable in a pattern with the name of a constructor of its type"),
    (E_REC_MEMBER, "a member of a `rec` group that is a `fn` without a measure, or not of the same kind as the others"),
    (E_NO_EQUALITY, "`a == b` or `a != b` for a type without a function that compares two of its values"),
    (E_ENDS, "a proc with `ends` in which something may go on for ever, or one with `forever` in which something other than such a loop may"),
    (E_ROUNDS, "a `continue` where the measure of a loop is not shown to get smaller; lists the goal and facts"),
    (E_COMPILE, "a `compile fn` whose statement is not `Eq(T, f(x), g(x))` for two functions of the same type"),
];
