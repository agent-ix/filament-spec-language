// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural details of a refused execution backend.

use filament_eval::{
    EnvironmentRefusal, UnsupportedCause, UnsupportedEntry, UntranslatableLocation,
};
use ix_trace_rs::implements;
use serde_json::{json, Value};

pub(super) fn details(entry: &UnsupportedEntry) -> Value {
    let payload = entry.payload();
    let mut details = json!({"backend": payload.backend});
    match &entry.cause {
        UnsupportedCause::NotSupplied => {}
        UnsupportedCause::Untranslatable { location, .. } => {
            details["construct"] = json!(payload.construct);
            details["construct_name"] = json!(untranslatable_construct_name(entry));
            details["location"] = match location {
                UntranslatableLocation::Expression(location) => {
                    fsl_replay_base::result::expression_location_json(location)
                }
                UntranslatableLocation::FunctionParameter { function, slot } => {
                    function_parameter_location_json(function, *slot)
                }
            };
        }
        UnsupportedCause::EnvironmentRefused(EnvironmentRefusal::ExecutableMemoryRefused) => {
            details["resource"] = json!("executable-memory");
        }
    }
    details
}

/// The `construct_name` FSL writes for `entry`: an operation is named by its
/// whole node, whose kernel `Debug` text omits the package and path; every
/// other construct keeps the name its payload gives.
#[must_use]
#[implements("FR-401-AC-11")]
pub fn untranslatable_construct_name(entry: &filament_eval::UnsupportedEntry) -> Option<String> {
    match &entry.cause {
        filament_eval::UnsupportedCause::Untranslatable {
            construct: filament_eval::UntranslatableConstruct::Operation(key),
            ..
        } => Some(fsl_foundation::identity_text::node_for_message(key)),
        _ => entry.payload().construct_name,
    }
}

/// The backend refusal's parameter location, with the declaring function's
/// structural identity and the original zero-based slot.
#[doc(hidden)]
pub fn function_parameter_location_json(
    function: &filament_exact::NodeKey,
    slot: usize,
) -> serde_json::Value {
    serde_json::json!({
        "kind": "function-parameter",
        "function": super::super::identity_form::node_form(function.view()),
        "slot": slot,
    })
}
