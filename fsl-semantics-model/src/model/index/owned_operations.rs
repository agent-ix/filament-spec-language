// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model references retain their ordered structural comparison and formatting.

use core::fmt;
use std::sync::Arc;

use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;

use super::ModelIndex;

impl PartialEq for ModelIndex {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            // Diagnostic spellings have never participated in index equality.
            if left.package != right.package
                || left.records != right.records
                || left.type_fact_counts != right.type_fact_counts
                || left.reference_models.len() != right.reference_models.len()
            {
                return false;
            }
            pending.extend(
                left.reference_models
                    .iter()
                    .zip(&right.reference_models)
                    .rev()
                    .filter(|(left, right)| !Arc::ptr_eq(left, right))
                    .map(|(left, right)| (left.as_ref(), right.as_ref())),
            );
        }
        true
    }
}

impl fmt::Debug for ModelIndex {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |index| {
            DebugNode::record(
                "ModelIndex",
                [
                    ("package", DebugField::Value(&index.package)),
                    ("records", DebugField::Value(&index.records)),
                    (
                        "type_fact_counts",
                        DebugField::Value(&index.type_fact_counts),
                    ),
                    (
                        "reference_models",
                        DebugField::Nodes(
                            index.reference_models.iter().map(AsRef::as_ref).collect(),
                        ),
                    ),
                    (
                        "source_spellings",
                        DebugField::Value(&index.source_spellings),
                    ),
                ],
            )
        })
    }
}
