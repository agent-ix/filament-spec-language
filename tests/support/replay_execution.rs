// SPDX-License-Identifier: AGPL-3.0-or-later
// Replay execution and facade fixtures.

include!("replay_execution_small.rs");

/// The model profile, for units that dereference or write model queries.
pub(crate) const MODEL_PROFILE: &str = "profile v = \"filament.model.complete/v1\";\n";
