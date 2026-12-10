// SPDX-License-Identifier: AGPL-3.0-or-later
// Select the pure or funded sibling while keeping their shared proof body.
macro_rules! domain_call {
    (plain, $before:ident, $plain:path, $funded:path, [$($argument:expr),*]) => {
        $plain($($argument),*)
    };
    (funded, $before:ident, $plain:path, $funded:path, [$($argument:expr),*]) => {
        $funded($($argument,)* $before)?
    };
}
