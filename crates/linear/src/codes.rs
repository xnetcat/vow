//! Ownership diagnostic codes (LANGUAGE.md 7.2). Codes are stable: never renumber, only
//! append. The range `E2501` to `E2549` belongs to this crate, and `E2552`
//! and `E2553`.

pub const E_USE_AFTER_CONSUME: &str = "E2501";
pub const E_CONSUMED_TWICE: &str = "E2502";
pub const E_NOT_CONSUMED: &str = "E2503";
pub const E_ARMS_DISAGREE: &str = "E2504";
pub const E_BORROW_CONSUMED: &str = "E2505";
pub const E_REF_NOT_VAR: &str = "E2506";
pub const E_BORROW_AND_CONSUME: &str = "E2507";
pub const E_LOOP_OUTER_CONSUMED: &str = "E2508";
pub const E_CAPTURED: &str = "E2509";
pub const E_PART_OF_CONSUMED: &str = "E2510";
pub const E_PAR_NOT_A_CALL: &str = "E2530";
pub const E_PAR_BORROW_AND_CONSUME: &str = "E2532";
pub const E_SPAWN_BORROWS: &str = "E2533";
pub const E_HOLDS_CONSUMED: &str = "E2520";
/// Found by the kernel (`kept.rs`) from what each declaration keeps, and once more by lowering (`vow-lower`), which sees every function that a
/// lambda reaches.
pub const E_HOLDER_KEPT: &str = "E2521";
pub const E_VIEW_IN_BLOCKS: &str = "E2552";
pub const E_VIEW_LEAVES: &str = "E2553";
pub const E_INTERNAL: &str = "E2549";

/// Every ownership code with a one-line description.
pub const ALL: &[(&str, &str)] = &[
    (E_USE_AFTER_CONSUME, "a linear variable is borrowed after it was consumed"),
    (E_CONSUMED_TWICE, "a linear variable is consumed a second time"),
    (E_NOT_CONSUMED, "a linear variable is not consumed on some path through its scope"),
    (E_ARMS_DISAGREE, "one arm of a match consumes an outer linear variable and another does not"),
    (E_BORROW_CONSUMED, "a borrowed (`ref`) variable is returned, stored, bound or otherwise consumed"),
    (E_REF_NOT_VAR, "what is borrowed, such as a `ref` argument or the result of a function `-> ref T`, is a new value and not a view"),
    (E_BORROW_AND_CONSUME, "a variable is passed as a `ref` argument and consumed in the same call"),
    (E_LOOP_OUTER_CONSUMED, "a loop body consumes a linear variable declared outside the loop"),
    (E_CAPTURED, "a function value consumes a linear value from outside, or borrows one where it may not"),
    (E_PART_OF_CONSUMED, "a borrowed part of a linear variable is used after that variable was consumed"),
    (E_PAR_NOT_A_CALL, "a branch of a `par let`, or what `spawn` starts, is not a call that can run on its own"),
    (E_PAR_BORROW_AND_CONSUME, "a variable is borrowed by one branch of a `par let` and consumed by another"),
    (E_SPAWN_BORROWS, "a `ref` parameter of what `spawn` starts"),
    (E_HOLDS_CONSUMED, "a function that borrows a variable is used after that variable was consumed"),
    (E_HOLDER_KEPT, "a function that borrows a variable is kept beyond the call that it was given to"),
    (E_VIEW_IN_BLOCKS, "a view put together with a constructor that has a field of its own type, which is in a block of the heap"),
    (E_VIEW_LEAVES, "a view goes where something that it is a part of is not known or not there any more"),
    (E_INTERNAL, "malformed input: the declaration was not elaborated by the kernel as expected"),
];
