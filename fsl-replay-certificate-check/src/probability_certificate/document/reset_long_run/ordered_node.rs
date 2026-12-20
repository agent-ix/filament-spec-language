// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

/// Insert one policy node with its actions in canonical wire order.
#[implements("FR-921-AC-30")]
pub(super) fn insert_ordered_node(
    graph: &mut Graph,
    root_key: ProbabilityProductKey,
    mut node: Node,
    cx: &mut Context<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let mut ordered = node
        .actions
        .into_iter()
        .map(|action| {
            action
                .choice
                .to_bytes()
                .map(|bytes| (bytes, action))
                .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    ordered.sort_by(|left, right| left.0.cmp(&right.0));
    node.actions = ordered.into_iter().map(|(_, action)| action).collect();
    cx.add_node(&mut graph.nodes, root_key, node)
}
