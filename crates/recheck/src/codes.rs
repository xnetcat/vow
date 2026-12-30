//! Diagnostic codes of the rechecker. Every code in one table, with its meaning.

pub const E_INTERNAL: &str = "E2600";
pub const E_HOLE: &str = "E2601";
pub const E_MISMATCH: &str = "E2602";
pub const E_UNBOUND: &str = "E2603";
pub const E_UNKNOWN_GLOBAL: &str = "E2604";
pub const E_REDECLARED: &str = "E2605";
pub const E_NOT_TYPE: &str = "E2606";
pub const E_NOT_FUNCTION: &str = "E2607";
pub const E_FIELD_UNIVERSE: &str = "E2608";
pub const E_UNIVERSE_OVERFLOW: &str = "E2609";
pub const E_POSITIVITY: &str = "E2610";
pub const E_TERMINATION: &str = "E2611";
pub const E_GHOST_AT_RUNTIME: &str = "E2612";
pub const E_PROC_IN_GHOST: &str = "E2613";
pub const E_PROC_IN_FN: &str = "E2614";
pub const E_PROC_PLACEMENT: &str = "E2615";
pub const E_NOT_DATA: &str = "E2616";
pub const E_COVERAGE: &str = "E2617";
pub const E_MULT_SORT: &str = "E2618";
pub const E_LAM_MULT: &str = "E2619";
pub const E_ELIM_MOTIVE: &str = "E2620";
pub const E_NOT_ELABORATED: &str = "E2621";
pub const E_CANNOT_INFER: &str = "E2622";
pub const E_STR_TYPE: &str = "E2623";
pub const E_LINEAR_FIELD: &str = "E2624";
pub const E_REF: &str = "E2625";
pub const E_EXTERN_FN: &str = "E2626";
pub const E_LOOP_PLACEMENT: &str = "E2627";
pub const E_LOOP_TAIL: &str = "E2628";
pub const E_CONTINUE_ARITY: &str = "E2629";
pub const E_AUTO_GOAL: &str = "E2630";
pub const E_AUTO_UNPROVED: &str = "E2631";
pub const E_DECREASES: &str = "E2632";
pub const E_DECREASES_UNPROVED: &str = "E2633";
pub const E_SCRUT_TY: &str = "E2634";
pub const E_PROJECTION: &str = "E2650";
pub const E_BORROW_MARK: &str = "E2651";
pub const E_RUN_MARK: &str = "E2538";
pub const E_TOO_DEEP: &str = "E2690";
pub const E_GAVE_UP: &str = "E2691";
pub const E_FLOAT_TYPE: &str = "E2640";
pub const E_REC_MEMBER: &str = "E2660";
pub const E_MEMBER: &str = "E2661";
/// Ownership (own.rs). The kernel's ownership checker has accepted the declaration when one of these is
/// reported, so each is a disagreement of the two.
pub const E_OWN_AGAIN: &str = "E4100";
pub const E_OWN_LEFT: &str = "E4101";
pub const E_OWN_ARMS: &str = "E4102";
pub const E_OWN_BORROWED: &str = "E4103";
pub const E_OWN_PLACE: &str = "E4104";
pub const E_OWN_SHARED: &str = "E4105";
pub const E_OWN_LOOP: &str = "E4106";
pub const E_OWN_FUNCTION: &str = "E4107";
pub const E_OWN_THREAD: &str = "E4108";
pub const E_OWN_VIEW: &str = "E2560";
/// Statements (statement.rs).
pub const E_STATEMENT: &str = "E4109";
pub const E_NO_STATEMENT: &str = "E4110";

pub const E_ENDS: &str = "E2706";
pub const E_ROUNDS: &str = "E2707";
pub const E_COMPILE: &str = "E2721";

/// Every code with a one-line meaning.
pub const ALL: &[(&str, &str)] = &[
    (E_INTERNAL, "internal failure of the rechecker (a bug in it); the declaration is not verified"),
    (E_HOLE, "a hole `?` in an elaborated declaration"),
    (E_MISMATCH, "a term whose type is not definitionally equal to the expected type"),
    (E_UNBOUND, "a de Bruijn index outside the variables in scope"),
    (E_UNKNOWN_GLOBAL, "a global name that has not been accepted before"),
    (E_REDECLARED, "a declaration, constructor or derived lemma name that already exists"),
    (E_NOT_TYPE, "a term in a type position whose type is not Type(n) or Own"),
    (E_NOT_FUNCTION, "an application of a term whose type is not a function type"),
    (E_FIELD_UNIVERSE, "a constructor field in a higher universe than its data type"),
    (E_UNIVERSE_OVERFLOW, "a universe level whose successor is not representable"),
    (E_POSITIVITY, "a data type occurring in its constructors other than as a whole field type on its own parameters, or as the element type of a vector"),
    (E_TERMINATION, "a recursive fn with no parameter decreasing structurally at every recursive occurrence"),
    (E_GHOST_AT_RUNTIME, "a ghost variable used in runtime mode"),
    (E_PROC_IN_GHOST, "a proc mentioned in ghost mode"),
    (E_PROC_IN_FN, "a proc mentioned in the body of a fn"),
    (E_PROC_PLACEMENT, "a proc call that is unsaturated or not a let value or tail position of a proc body"),
    (E_NOT_DATA, "a match scrutinee whose type is not a fully applied data type"),
    (E_COVERAGE, "a match whose arms are not exactly one per constructor binding every field"),
    (E_MULT_SORT, "a binder multiplicity that disagrees with the sort of its type (LANGUAGE.md 7.1)"),
    (E_LAM_MULT, "a lambda whose ghost-ness differs from the expected function type"),
    (E_ELIM_MOTIVE, "an Eq.elim motive without type (y: A) -> Eq(A, a, y) -> Type(k) or Own"),
    (E_NOT_ELABORATED, "a missing annotation the kernel fills in (let type, match type or motive, arm multiplicities)"),
    (E_CANNOT_INFER, "a term whose type cannot be inferred (auto, continue, break, an escaping opaque let)"),
    (E_STR_TYPE, "a string literal while `Str` is not a declared builtin type without parameters"),
    (E_LINEAR_FIELD, "a non-ghost field of linear type in a data type of sort Type(n)"),
    (E_REF, "a `ref` binder that is not a parameter of a function declaration, or not of linear type"),
    (E_EXTERN_FN, "an extern (host) function that is not a proc"),
    (E_LOOP_PLACEMENT, "a loop outside a statement position of a proc body in runtime mode"),
    (E_LOOP_TAIL, "a continue or break outside a loop tail position, or a loop tail that is neither"),
    (E_CONTINUE_ARITY, "a continue whose argument count differs from the loop's variable count"),
    (E_AUTO_GOAL, "an auto whose goal is not an arithmetic fact"),
    (E_AUTO_UNPROVED, "an auto goal the solver did not prove from the facts in scope"),
    (E_DECREASES, "a recursive occurrence that is not a full call, in a function with a measure"),
    (E_DECREASES_UNPROVED, "a recursive call whose measure the solver did not show to decrease and stay non-negative"),
    (E_SCRUT_TY, "a match's recorded scrutinee type that is not the scrutinee's type"),
    (E_PROJECTION, "a projection used at run time without all its arguments, or with a linear result outside place position"),
    (E_BORROW_MARK, "a match whose mark for borrowing disagrees with what it looks at"),
    (E_TOO_DEEP, "terms nested beyond the rechecker's limit; not verified"),
    (E_GAVE_UP, "the reduction budget ran out, or a proof of the solver is too long to be followed; not verified"),
    (E_FLOAT_TYPE, "a float literal while `f64` is not a declared builtin type with no parameters of sort Type"),
    (E_RUN_MARK, "a `let` marked as a branch of a `par let` or as spawned that breaks a rule for these"),
    (E_REC_MEMBER, "a member of a `rec` group that is a `fn` without a measure, or not of the same kind as the others"),
    (E_MEMBER, "an argument for a member of an interface that is not the one of the type, or a function recorded as a member that has another type"),
    (E_OWN_AGAIN, "second ownership checker: a variable, or a part of it, is used after it was consumed"),
    (E_OWN_LEFT, "second ownership checker: a linear variable is not consumed on some path through its scope"),
    (E_OWN_ARMS, "second ownership checker: the arms of a match consume different variables"),
    (E_OWN_BORROWED, "second ownership checker: a borrowed variable is consumed"),
    (E_OWN_PLACE, "second ownership checker: a linear value is lent and is not a place"),
    (E_OWN_SHARED, "second ownership checker: a variable is borrowed and consumed by one call or by one `par let`"),
    (E_OWN_LOOP, "second ownership checker: a loop consumes a variable from outside of it"),
    (E_OWN_FUNCTION, "second ownership checker: a function consumes what is outside of it, or it borrows something or holds an argument where it might be kept"),
    (E_OWN_THREAD, "second ownership checker: a thread is given a borrow"),
    (E_OWN_VIEW, "second ownership checker: a view leaves the scope of what it is a part of, is a part of what `-> ref` does not name, or needs a block of the heap"),
    (E_STATEMENT, "the statement of a declaration that was checked is not the one in the file"),
    (E_NO_STATEMENT, "a declaration that was checked is not in the file, or one in the file was not checked"),
    (E_ENDS, "second checker: a proc that is said to end, or to go on only in loops with `forever`, and has a place that may not"),
    (E_ROUNDS, "second checker: a `continue` where the measure of the loop is not shown to get smaller"),
    (E_COMPILE, "a `compile fn` whose statement does not say that one function is another of the same type"),
];
