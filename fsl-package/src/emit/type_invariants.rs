// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-366, FSpec FR-832: the shared checked-package carrier of a unit's type
//! invariants, written from the nodes lowering gave each original clause.
//!
//! The row type, its strict admission and its funded reader belong to the
//! Contract IR provider; this module only names the original declaring type,
//! clause, level-zero receiver, checked Boolean body and complete effective
//! applicability that the compiler produced.

use std::collections::HashMap;

use filament_contract_model::{CheckedNodeId, TypeInvariantFormRow};
use filament_exact::NodeKey;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use super::EmitRefusal;

/// The complete table of `graph`'s carried type invariants, ordered as the
/// reader requires: by declaring model and original clause identity.
///
/// `None` is the unit that selects no model, whose invariants cannot exist,
/// and the unit one of whose carried nodes the wire omits: the table is
/// unavailable there, never emptied or narrowed. `Some` of no rows is
/// complete only because every carried invariant of a model-selecting unit
/// was checked and none is eligible.
#[implements("FR-366-AC-7")]
pub(super) fn rows(
    graph: &SourceCheckedGraph,
    ids: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Option<Vec<TypeInvariantFormRow>>, EmitRefusal> {
    if graph.model_roots().next().is_none() {
        return Ok(None);
    }
    let mut keyed = Vec::new();
    for invariant in graph.checked().type_invariants() {
        let Some(lowered) = graph.type_invariant_lowered(invariant) else {
            continue;
        };
        let clause = graph
            .type_invariant_clause_id(invariant)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let id = |key: &NodeKey| ids.get(key).cloned();
        let (Some(owner), Some(body), Some(self_parameter)) = (
            id(lowered.owner()),
            id(lowered.body()),
            id(lowered.self_parameter()),
        ) else {
            return Ok(None);
        };
        let mut applies_to = Vec::with_capacity(lowered.applies_to().len());
        for key in lowered.applies_to() {
            let Some(id) = id(key) else {
                return Ok(None);
            };
            applies_to.push(id);
        }
        applies_to.sort();
        applies_to.dedup();
        keyed.push((
            (invariant.owner().package.clone(), clause.to_owned()),
            TypeInvariantFormRow {
                owner,
                clause: clause.into(),
                body,
                self_parameter,
                applies_to,
            },
        ));
    }
    keyed.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(Some(keyed.into_iter().map(|(_, row)| row).collect()))
}
