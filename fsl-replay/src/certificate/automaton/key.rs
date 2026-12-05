// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned assembly of the native automaton-state envelope.
pub(super) use fsl_eval::automaton::{AutomatonStateKey, SubjectKind};
use serde_json::Value as Enc;

pub(super) fn canonical_state_key_value(context: &Enc, state: Enc) -> Enc {
    Enc::Array(vec![
        crate::certificate::automaton::key::text(fsl_eval::automaton::AUTOMATON_STATE_KEY_V1),
        context.clone(),
        state,
    ])
}

pub(super) fn canonical_key_value(
    value: &Enc,
    max_bytes: u64,
) -> Result<AutomatonStateKey, filament_canonical::Error> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(max_bytes))
        .map(AutomatonStateKey::imported)
}

/// A string leaf of an independently assembled key value.
pub(super) fn text(value: impl Into<String>) -> Enc {
    Enc::String(value.into())
}
