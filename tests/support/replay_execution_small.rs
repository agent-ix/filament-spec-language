// SPDX-License-Identifier: AGPL-3.0-or-later
// Common replay request inputs and the proved small fixture.

include!("replay_execution_core.rs");

/// A request replaying `small(x)` against the proved unit.
pub(crate) fn small(x: i64) -> ReplayRequestWire {
    let source = proved();
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    request(
        compiled.source.text().as_bytes(),
        &compiled,
        name(&["small"]),
        input(parameter(&compiled, "small", 0), x),
    )
}
