// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]

//! The `analyze` operation and the facade over the engine-family crates.
//!
//! [`analyze`] is the `analyze` operation (FR-281): it routes each item to the
//! engine family that advertises it in its manifest, adapts the item and
//! settles each result.
//!
//! The engines are in their own crates, and this crate re-exports their public
//! modules at their established paths:
//!
//! - `fsl-engine-kernel`: claim families and the shared model-check kernel;
//! - `fsl-engine-explicit`: EN-1 explicit-state model checking ([`model_check`]);
//! - `fsl-engine-zone`: EN-6 zone search, EN-7 schedulability and task
//!   admission ([`zone_check`], [`schedulability`], [`task_admission`]);
//! - `fsl-engine-statistical`: EN-4 statistical model checking ([`statistical`]);
//! - `fsl-engine-probabilistic`: EN-5's probabilistic product
//!   ([`exact_probabilistic`]);
//! - `fsl-engine-protocol`: protocol realization, replay and recording
//!   ([`protocol_analysis`]);
//! - `fsl-engine-plan`: FR-650 plan search ([`plan_search`]);
//! - `fsl-engine-arms`: value-validity and operation-contract check arms
//!   ([`contract_check`]);
//! - `fsl-monitor`: the runtime monitor engine ([`monitor`]).
//!
//! The independent certificate checks are in `fsl-replay-certificate-check`,
//! which names no engine code (ADR-026 CF-6, FR-1051).
//!
//! This is the ADR-011 §6.1 layer **A** crate (ADR-029 CB-3), above the
//! qualified core. Nothing in layers K to 6, R or tool depends on it.

#![forbid(unsafe_code)]

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* mod $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub mod $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback mod $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* struct $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub struct $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback struct $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* trait $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub trait $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback trait $($item)*
    };
}

#[cfg(test)]
#[path = "../tests/support/world.rs"]
mod shared_world;

#[cfg(test)]
#[path = "../tests/support/schedule_source.rs"]
pub(crate) mod schedule_source;

#[cfg(test)]
pub(crate) mod test_support;

#[cfg(test)]
#[path = "../../tests/support/ring_queue.rs"]
mod native_allocation_location_fixture;

/// FR-286: the typed refusal pairs produced by analysis.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("cancelled", "caller-cancelled"),
    fsl_foundation::diagnostic::CatalogCode::new("cardinality_out_of_bound", "above-maximum"),
    fsl_foundation::diagnostic::CatalogCode::new("integer_out_of_domain", "outside-domain"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "duplicate-backend"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "inapplicable-kind"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "inconsistent-candidates"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "invalid-option-value"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "model-alias"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "not-statistical"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "unknown-claim"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "unknown-option"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "absent-kind"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "unknown-backend"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_capability", "unknown-evidence-kind"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_result", "invalid-value"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "invalid-value"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "invalid_runtime_input",
        "strict-clock-constraint",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "wrong-value-kind"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_import", "missing-selection"),
    fsl_foundation::diagnostic::CatalogCode::new("missing_declaration", "missing-name"),
    fsl_foundation::diagnostic::CatalogCode::new("resource_exhausted", "insufficient-next-charge"),
    fsl_foundation::diagnostic::CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    ),
    fsl_foundation::diagnostic::CatalogCode::new(
        "unavailable_observation",
        "missing-required-artifact",
    ),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_required_feature", "unsupported-feature"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "missing-member"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "unknown-member"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "expression-form"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "not-yet-implemented"),
    fsl_foundation::diagnostic::CatalogCode::new("requires_bound", "requires-bound"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_runtime_input", "wrong-role-mapping"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_projection", "unbounded-extent"),
];

pub mod analyze;
mod graph_replay_preparation;
pub use fsl_engine_arms::contract_check;
pub use fsl_engine_kernel::claim_family;
pub(crate) use fsl_engine_kernel::engine_kernel;
pub(crate) use fsl_engine_kernel::extent_failure;
pub use fsl_engine_probabilistic::exact_probabilistic;
pub mod model_check;
mod source_acquisition;
#[cfg(test)]
#[path = "../tests/support/claims.rs"]
pub(crate) mod test_claims;
/// Read package refinement mappings through the producer-owned admission.
pub use analyze::refinement_item::read_package_refinement;
pub mod hybrid_plan_adapter;
pub mod hybrid_plan_rendering;
pub use fsl_monitor::{monitor, monitor_entries, monitor_plan, monitor_session};
pub mod monitor_root;
pub mod plan;
pub mod plan_adapter;
pub mod plan_search;
pub(crate) mod plan_source;
pub mod protocol_analysis;
pub mod provider;
pub mod schedulability;
pub mod statistical;
pub mod step_simulation;
pub mod task_admission;
pub mod tie_rule;
pub mod tl_adapter;
pub mod tl_lowering_result;
pub mod transfer_adapter;
pub mod value_check;
pub mod zone_check;

#[cfg(test)]
pub(crate) mod test_ids;

#[cfg(test)]
#[path = "../tests/support/letters.rs"]
pub(crate) mod letters;

#[cfg(test)]
#[expect(
    dead_code,
    reason = "shared fixture helpers are used by integration targets"
)]
#[path = "../tests/support/counter.rs"]
pub(crate) mod counter;

#[cfg(test)]
#[path = "../tests/support/units.rs"]
pub(crate) mod units;

#[cfg(test)]
#[path = "../tests/support/timed_world.rs"]
pub(crate) mod timed_world;

#[cfg(test)]
#[allow(
    dead_code,
    reason = "private solver tests reuse the concrete timed hand models"
)]
#[path = "../tests/support/timed_hand_models.rs"]
pub(crate) mod timed_hand_models;

#[cfg(test)]
#[path = "../tests/support/zone_search.rs"]
pub(crate) mod zone_search;

#[cfg(test)]
#[path = "../tests/it/zone_orbits.rs"]
mod zone_orbits;

#[cfg(test)]
use fsl_replay::spine::default_accounting as units_default_accounting;
