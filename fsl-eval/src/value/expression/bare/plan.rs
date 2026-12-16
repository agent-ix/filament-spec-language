// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluate original plan terms in the package's admitted world.

use super::{
    BTreeMap, BareWorld, Evaluation, InternalFault, Machine, Meter, ObjectEnvironment, ReaderNode,
    Value, World,
};
use ix_trace_rs::implements;

/// Evaluate an original package plan node using the same plan operation mode
/// as checked source, with the original world, local frame and meter.
///
/// # Errors
/// The original evaluator's contract fault.
#[implements("FSpec-FR-802-AC-7")]
pub(in crate::value::expression) fn evaluate_bare_plan_node(
    world: &BareWorld,
    node: ReaderNode<'_>,
    mut frame: Vec<Option<Value>>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    frame.resize(node.frame_slots(), None);
    let objects = ObjectEnvironment::default();
    let reads = BTreeMap::new();
    Machine::with_world(
        World::Bytes(world),
        &objects,
        None,
        Some(&reads),
        meter,
        &[],
    )
    .for_plan_objective()
    .run_frame(node, frame)
}
