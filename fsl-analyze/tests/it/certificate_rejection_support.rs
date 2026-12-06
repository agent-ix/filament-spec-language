// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-331's spelling of a written certificate rejection, shared by split
//! integration test binaries.

use fsl_eval::simulation::StateKey;
use fsl_foundation::BackendId;
use fsl_replay::{OutcomeItem, RequestIndex, TerminalRecord, TerminalValue};
use serde_json::json;

/// The `cause` the outcome writer writes for an item settled `value`, under
/// FR-331's member name `type` for the writer's `kind`.
pub(crate) fn written_cause(
    value: TerminalValue,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> serde_json::Value {
    assert!(
        matches!(value.native_value(), TerminalValue::Inconclusive(_)),
        "a rejected certificate settles inconclusive: {value:?}"
    );
    let terminal = TerminalRecord::of_model_settlement::<
        filament_semantic_value::model_transition::ModelTransition,
    >(RequestIndex::new(0), BackendId::new("en-1"), value, None)
    .expect("an inconclusive rejection needs no refutation evidence");
    let mut entry = OutcomeItem::wire_from_terminal_using(&terminal, output_owner)
        .expect("the actual fixture request admits the rejection wire");
    let mut cause = entry["cause"].take();
    let kind = cause
        .as_object_mut()
        .and_then(|members| members.remove("kind"))
        .expect("the cause names its kind");
    cause["type"] = kind;
    cause
}

/// The State locus FSpec FR-331 spells for the state key `key`.
pub(crate) fn state_locus(key: &StateKey) -> serde_json::Value {
    use base64::Engine as _;
    json!({"key": base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(key.as_bytes())})
}
