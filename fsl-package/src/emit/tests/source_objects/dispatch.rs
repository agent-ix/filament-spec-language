// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reading fixture S's dispatch table from its wire.

use super::*;

/// The candidates of the one dispatch table whose context is `Order`'s node.
pub(super) fn order_candidates(wire: &Value) -> Vec<Value> {
    let order = nodes(wire)[source_object_node(wire, "Order")]["node_id"].clone();
    let tables = wire["checked_term_data"]["dispatch_tables"]
        .as_array()
        .expect("the package carries dispatch tables");
    let [table] = &tables
        .iter()
        .filter(|table| table["context"] == order)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one dispatch table over `Order`: {tables:?}");
    };
    table["candidates"].as_array().expect("candidates").clone()
}
