// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-checking primitives shared by producer engines.

pub mod fair_summary;
pub mod fair_walk;
pub mod false_extension;
pub mod graph;
pub mod instance_end;
/// One shared FIFO publication driver for graph producers.
///
/// The implementation lives in `fsl-eval-kernel`; this path exposes that
/// single implementation at the engine-kernel graph boundary.
pub use fsl_eval_kernel::model_check::ordered_frontier;
pub mod product;
pub mod protocol_certificate;
pub mod reduce;
pub mod refinement_kernel;
pub mod refinement_liveness;
pub mod refinement_protocol_system;
pub mod refusal;
pub mod runtime_contract;
pub mod scc;
pub mod store;

/// Classify a state-key failure which is not a portable stop record.
pub(crate) fn state_key_failure(
    failure: fsl_foundation::stop_record::NotAStop,
) -> fsl_eval::simulation::ExpansionFailure {
    use filament_exact::{PhysicalStop, Stop};
    match failure.0 {
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            fsl_eval::simulation::ExpansionFailure::allocation(requested_bytes)
        }
        Stop::Physical(PhysicalStop::Capacity { .. }) => {
            fsl_eval::simulation::ExpansionFailure::fault(
                filament_semantic_value::catalog::CatalogCode::new(
                    "resource_exhausted",
                    "reservation-size-overflow",
                ),
            )
        }
        Stop::Semantic(_) => fsl_eval::simulation::ExpansionFailure::fault(
            filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            ),
        ),
        Stop::Cancelled { .. }
        | Stop::ValueLimit { .. }
        | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            unreachable!("portable kernel stops carry StopRecord")
        }
    }
}
#[cfg(any(test, feature = "test-support"))]
pub mod scripted;
