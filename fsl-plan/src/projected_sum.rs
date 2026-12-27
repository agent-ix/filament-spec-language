// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare the shared operation for a host-projected named integer sum.

use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_eval::value::NamedSumSite;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

/// Select a sum by the child positions from a checked clause root. The path
/// is resolved in the actual checked body. Its identity is retained in the
/// descriptor, independently of the node's authored source location.
///
/// # Errors
/// Preparation cancellation or exhaustion while selecting the operation.
#[implements("FR-1077-AC-1", "FR-1077-AC-2")]
pub fn lower_named_integer_sum<'g>(
    graph: &'g SourceCheckedGraph,
    clause: &str,
    path: &[usize],
    meter: &mut PrepareSteps<'_>,
) -> Result<Option<NamedSumSite<'g>>, PrepareFailure> {
    for declaration in graph.checked().state_clauses() {
        meter.visit_node()?;
        if declaration.name() != clause {
            continue;
        }
        let mut node = declaration.body().root();
        for &position in path {
            let mut selected = None;
            for (index, child) in node.children_iter().enumerate() {
                meter.visit_node()?;
                if index == position {
                    selected = Some(child);
                    break;
                }
            }
            let Some(child) = selected else {
                return Ok(None);
            };
            node = child;
        }
        return NamedSumSite::admit(declaration, node, meter);
    }
    Ok(None)
}
