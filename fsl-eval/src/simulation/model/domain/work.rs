// SPDX-License-Identifier: AGPL-3.0-or-later
// The pure verified body and its fallible caller-work sibling share the
// SAME source. Plain expansion preserves the original proof return type;
// funded expansion adds only original-caller admission/error propagation.
macro_rules! domain_work {
    (plain, $before:ident) => {};
    (funded, $before:ident) => {
        $before()?;
    };
}
macro_rules! domain_result {
    (plain, $value:expr) => {
        $value
    };
    (funded, $value:expr) => {
        Ok($value)
    };
}
// This helper is referenced by the macro bodies expanded in sibling modules;
// rustc's unused-macro lint does not see calls inside those macro definitions.
#[allow(unused_macros)]
macro_rules! domain_call {
    (plain, $before:ident, $plain:path, $funded:path, [$($argument:expr),*]) => {
        $plain($($argument),*)
    };
    (funded, $before:ident, $plain:path, $funded:path, [$($argument:expr),*]) => {
        $funded($($argument,)* $before)?
    };
}
