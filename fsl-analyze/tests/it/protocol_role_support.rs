// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol source shared by the role and claim-family tests.

use crate::fill::{attempt, contracts};

/// `activation on each` over the four trigger values of `M::Level`.
pub(crate) const EACH: &str = "on each (x: M::Level) when (true)";

/// A unit of protocol `R` over `k: M::Cell`, activated `activation`, with
/// the role declarations `roles`, the members `members` and the control
/// `run`. `bump` has a precondition that is false in every state.
pub(crate) fn unit(activation: &str, roles: &str, members: &str, run: &str) -> String {
    let body = contracts("self.v = 0")
        + "pre StuckPre using v on M::Cell::bump { false }\n"
        + &format!(
            "protocol R using p over (k: M::Cell) {activation} {{\n\
             role w on M::Cell;\n\
             {roles}\n\
             {members}\n\
             run {run}\n\
             finish Done as (d: Boolean) {{ true }};\n\
             }}\n"
        );
    body
}

/// An always-enabled attempt `node`.
pub(crate) fn touch(node: &str) -> String {
    attempt(node, "touch", "TouchPre", &node.to_lowercase(), "true")
}
