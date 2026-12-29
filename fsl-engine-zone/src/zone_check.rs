// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native zone engine EN-6 (ADR-026 §8).
//!
//! [`Dbm`] is its zone representation (EZ-2, FR-238): a difference-bound
//! matrix over arbitrary-precision integer bounds, after every constant of
//! the model and the claim has been scaled once to an integer by
//! [`scale_constants`]. [`check_timed_model`] is its search (FR-239), with
//! FR-240's liveness phase on a symbolic product, and counterexamples,
//! finite or lassos, concretised to exact delays (FR-241). A proof
//! carries `fsl_replay`'s [`fsl_replay_base::certificate::zone_certificate::vocabulary::StoredZoneCertificate`] (FR-244), which
//! the core reads with `read_stored_certificate` and checks with its own code
//! (FR-245). [`check_timed_refinement`]
//! decides the safety half of a refinement whose concrete model is timed
//! on the same search, with FR-142's discrete product (FSpec FR-430).

mod certificate;
pub use certificate::state_graph_certificate;
mod concretise;
pub use fsl_engine_kernel::zone_check::dbm;
mod divergence;
mod lasso;
mod live_certificate;
mod liveness;
mod refine;
mod scale;
mod search;
mod state_graph;
mod state_graph_zones;
mod task_certificate;
mod task_product;

pub(crate) fn state_key_failure(
    failure: fsl_foundation::stop_record::NotAStop,
) -> fsl_eval::simulation::ExpansionFailure {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_eval::simulation::ExpansionFailure;
    match failure.0 {
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            ExpansionFailure::allocation(requested_bytes)
        }
        Stop::Physical(PhysicalStop::Capacity { .. }) => {
            ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "reservation-size-overflow",
            ))
        }
        Stop::Semantic(_) => {
            ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            ))
        }
        Stop::Cancelled { .. }
        | Stop::ValueLimit { .. }
        | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            unreachable!("portable kernel stops carry StopRecord")
        }
    }
}
mod task_symbolic;
#[cfg(test)]
pub(crate) mod test_exec;
mod time_lock;

pub use refine::{
    check_free_delay_refinement, check_timed_refinement, TimedLivenessHalf, TimedLivenessOutcome,
    TimedRefinementOutcome, TimedRefinementRefusal, TimedRefinementRequest, TimedRefinementStop,
    TimedRefinementUndecided, TimedSafetyOutcome,
};
pub use refine::{check_timed_refinement_retaining_systems, TimedRefinementRun};
pub mod manifest;
pub use dbm::{Bound, Dbm, DbmError};
pub use scale::{scale_constants, ScaledConstants};
pub use search::{
    canonical_symbolic_state, check_timed_model, check_timed_model_with_evidence,
    concretise_timed_state_graph_path,
    explore_timed_state_graph, TimedStateGraph, TimedStateGraphEdge, TimedStateGraphNode,
    TimedStateGraphUndefined, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneCheckRequest, ZoneReduction, ZoneStats, ZoneStop, ZoneUndecided,
};
pub use state_graph::{
    decide_timed_state_graph, decide_timed_state_graph_with_constraint, TimedStateGraphDecision,
};
pub use task_certificate::{
    no_release_task_product_certificate, task_product_certificate, TaskCertificateRefusal,
};
pub use task_product::{
    check_task_product, TaskProductSearchFrontier, TaskProductSearchOutcome,
    TaskProductSearchRefusal, TaskProductSearchRefutation, TaskProductSearchStop,
};
pub use task_symbolic::{
    explore as explore_task_symbolic, SymbolicEdge, SymbolicGraph, SymbolicIdentity, SymbolicStop,
    SymbolicVertex,
};
