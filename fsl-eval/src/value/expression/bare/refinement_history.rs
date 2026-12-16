// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary evaluation of admitted refinement history updates.

use std::collections::BTreeMap;

use filament_eval::Evaluation;
use filament_exact::{Meter, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_package_read::BareWorld;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use super::super::evaluate::reader_source::ReaderNode;
use super::super::evaluate::{Machine, World};

/// Use the clause evaluator over a package history update's two observations.
#[implements("FR-138-AC-3", "FR-138-AC-11")]
pub(crate) fn evaluate_bare_history_update(
    world: &BareWorld,
    expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    (pre, post): (&ObjectEnvironment, &ObjectEnvironment),
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    // The ordinary history observation has no provenance trail. The
    // machine's lexical `pre` anchor selects the earlier observation,
    // including reads in a function reached from that anchor.
    let reads = BTreeMap::new();
    #[cfg(feature = "test-support")]
    let mut allocation = super::super::history_update_allocation::reservation();
    let machine = Machine::with_world(
        World::Bytes(world),
        post,
        Some(pre),
        Some(&reads),
        meter,
        &[],
    );
    #[cfg(feature = "test-support")]
    let machine = match allocation.as_mut() {
        Some(allocation) => machine.with_ordinary_allocation(allocation),
        None => machine,
    };
    machine.run(
        ReaderNode::root(expression),
        expression.frame_slots(),
        bindings,
    )
}
