// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer assembly of retained protocol paths.

/// Materialize a retained seed and closure chain as one native trace.
pub(crate) fn materialize_protocol_path(
    path: &fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef,
) -> fsl_replay_base::certificate::simulation::vocabulary::ProtocolTrace {
    let mut chain = Vec::new();
    let mut current = path.tail.as_deref();
    while let Some(node) = current {
        chain.push(node);
        current = node.previous.as_deref();
    }
    let mut trace = path.seed.as_ref().clone();
    for node in chain.into_iter().rev() {
        trace.transitions.push(node.transition.as_ref().clone());
        trace.candidates.push(node.candidate.as_ref().clone());
        trace.candidate_keys.push(node.candidate_key.clone());
    }
    trace
}

/// Materialize a retained path for cross-crate analyzer tests.
#[cfg(feature = "test-support")]
pub fn materialize_protocol_path_for_test(
    path: &fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef,
) -> fsl_replay_base::certificate::simulation::vocabulary::ProtocolTrace {
    materialize_protocol_path(path)
}
