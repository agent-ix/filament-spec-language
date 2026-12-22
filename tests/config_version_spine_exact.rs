// Temporary isolated harness for one exact root integration test. The full `it`
// target has unrelated migration compile errors, so keep only its dependencies.
#[path = "it/command_harness.rs"]
mod command_harness;
#[path = "it/negotiation.rs"]
mod negotiation;
#[path = "support/mod.rs"]
pub(crate) mod support;
#[path = "it/config_version_spine.rs"]
mod config_version_spine;
