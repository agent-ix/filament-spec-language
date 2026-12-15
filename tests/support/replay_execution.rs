// SPDX-License-Identifier: AGPL-3.0-or-later
// Replay execution and facade fixtures.

include!("replay_execution_core.rs");

/// The model profile, for units that dereference or write model queries.
pub(crate) const MODEL_PROFILE: &str = "profile v = \"filament.model.complete/v1\";\n";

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
