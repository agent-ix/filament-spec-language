// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Product qualification APIs shared by FSL and its driver.

#![forbid(unsafe_code)]

/// FSL release version recorded in qualification reports.
pub const VERSION: &str = env!("FSL_VERSION");

mod call_input;
mod cases;
mod deep_json;
#[cfg(any(test, feature = "test-support"))]
mod differential;
mod fault_backend;
mod matrix;
mod parity;
mod run;
pub mod runtime_authority;
pub mod runtime_owner_input;
pub mod specialized_run_input;
#[cfg(feature = "test-support")]
pub mod specialized_test_assets;

/// Dependency paths used by the lifecycle conformance test package.
///
/// The facade keeps test-only direct dependencies at the product qualification
/// boundary, where those crates are already declared and classified.
#[cfg(feature = "test-support")]
pub mod conformance_support {
    pub use filament_canonical;
    pub use filament_checked;
    pub use filament_eval;
    pub use filament_exact;
    pub use filament_observation;
    pub use filament_semantic_value;
    pub use filament_specification;
    pub use fsl_eval;
    pub use fsl_foundation;
    pub use fsl_model_intake;
    pub use fsl_replay;
    pub use fsl_route;
}

pub mod error;
pub mod qualification;
pub mod qualify;
pub mod refinement;
#[cfg(any(test, feature = "test-support"))]
mod test_support;

pub use cases::{lifecycle_matrix, task_set_case};
#[cfg(feature = "test-support")]
pub use differential::{
    compare_routes, find_disagreement, generated_models, run_differential, DifferentialExclusion,
    DifferentialFinding, DifferentialLimits, DifferentialReport, GeneratedModel, NamedRoute,
    RouteComparison, RouteResult,
};
pub use error::{Code, Error, QualificationCause, QualificationLocus, Result};
pub use fault_backend::FaultInjectingBackend;
pub use matrix::{
    AnalyzeInput, ArgumentValue, BackendPlan, Cancellation, CaseInput, EngineItem, ExecuteArgument,
    ExecuteInput, FrontEndInput, FrontEndLimit, Input, MatrixCase, MatrixCell, MonitorInput,
    OutcomeKind, PluginSettlement, PopulationInput, ProveInput, RequestParameters, SubjectInput,
    Verb, WorkingDirectory,
};
pub use parity::{
    run_parity, BackendEntry, BackendReport, Finding, FindingKind, NativeOutcomeReport,
    ParityInputs, ParityLimits, ParityMember, ParityRefusal, ParityReport, SourceFile,
    UnbuildableCase, UnbuildableCause, UnsupportedRecord, DEFAULT_PARITY_SEED,
};
#[cfg(feature = "test-support")]
pub use parity::{run_parity_with_reference, ParityClauseCase};
pub use run::{run_case, run_case_with, CaseError, CaseOutcome, CaseStage, Report};

/// Shared native request subset used by corpus execution and parity.
pub mod native_run_input;

/// Output from a product qualification operation, formatted by the command wrapper.
#[derive(Debug)]
pub struct Outcome {
    /// The text written to stdout.
    pub stdout: String,
    /// The process exit code.
    pub code: u8,
}

impl Outcome {
    /// A gate that passed: its summary and exit code 0.
    pub fn success(stdout: String) -> Self {
        Self { stdout, code: 0 }
    }
}
