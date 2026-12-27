// SPDX-License-Identifier: AGPL-3.0-or-later
//! The graph walk and operator test of FR-357 that the spine's callable
//! binding reads. Planned for the spine crate (QSL-4182); `scalar_site`
//! re-exports them.

use std::borrow::Borrow;

use filament_exact::NodeKey;
use fsl_semantics::{
    check::{LawRole, LeafTerm, NodeTag, SemanticGraph, SemanticNode},
    value::DefinitionRole,
};

use crate::scalar::operator::{CatalogOperator as _, ScalarOperator};

/// Whether `target` is `function`'s node or one its body reaches. The walk
/// follows every node a body names through its leaves, and stops at another
/// function's node: a call to another function is not that function's body.
#[doc(hidden)]
pub fn in_body(graph: &SemanticGraph, function: &NodeKey, target: impl Borrow<NodeKey>) -> bool {
    let target = target.borrow();
    let mut seen = std::collections::BTreeSet::from([function.clone()]);
    let mut pending = vec![function.clone()];
    while let Some(key) = pending.pop() {
        if &key == target {
            return true;
        }
        let Some(node) = graph.node(key.clone()) else {
            continue;
        };
        if &key != function && node.node_tag() == NodeTag::Function {
            continue;
        }
        for referenced in node.body().leaves().into_iter().filter_map(LeafTerm::key) {
            if seen.insert(referenced.clone()) {
                pending.push(referenced);
            }
        }
    }
    false
}

/// Whether `node` is an application of `operator`: its body's operation
/// identity is the operator's catalog identity.
#[doc(hidden)]
pub fn applies(node: &SemanticNode, operator: ScalarOperator) -> bool {
    let Some(term) = node.body().application_term() else {
        return false;
    };
    if term.operation.identity() != operator.catalog_identity() {
        return false;
    }
    match operator {
        ScalarOperator::Divide(profile) | ScalarOperator::Remainder(profile) => {
            let [law] = term.operation.laws() else {
                return false;
            };
            law.role == LawRole::IntegerDivision
                && DefinitionRole::ALL.into_iter().any(|role| {
                    let (authority, identity) = role.reference_parts();
                    role.division_profile() == Some(profile)
                        && law.definition.authority == authority
                        && law.definition.identity == identity
                })
        }
        ScalarOperator::Modulo => term.operation.laws().is_empty(),
        ScalarOperator::Add
        | ScalarOperator::Subtract
        | ScalarOperator::Multiply
        | ScalarOperator::Negate => true,
    }
}
