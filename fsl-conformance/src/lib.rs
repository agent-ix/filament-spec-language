// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-564, FR-565 (ADR-029 CB-4): the lifecycle conformance matrix.
//!
//! [`lifecycle_matrix`] publishes a cell for each (verb, outcome kind) pair of
//! the verbs it holds: a [`MatrixCase`] with every input byte it needs where
//! FSL's library operation reaches that kind, a
//! [`MatrixCell::NotApplicable`] with FR-564's reason where it does not.
//! [`run_case`] runs a case through
//! the library and returns the typed outcome and its exit code. The driver
//! repository can run the same cases through its CLI and compare; this crate
//! holds the only copy of a case.
//!
#![cfg_attr(
    not(feature = "test-support"),
    doc = "```compile_fail\nuse fsl_conformance::run_parity_with_reference;\n```"
)]
#![cfg_attr(
    feature = "test-support",
    doc = "```\nuse fsl_conformance::{run_parity_with_reference, BackendEntry, ParityInputs, ParityLimits};\nuse fsl_eval::execution::SuppliedBackend;\nuse filament_exact::Cancel;\nfn control(reference: &dyn SuppliedBackend, backends: &[BackendEntry<'_>], inputs: &ParityInputs, limits: &ParityLimits, cancel: &Cancel) {\n    let _ = run_parity_with_reference(reference, backends, inputs, limits, cancel);\n}\n```"
)]

mod call_input;
mod cases;
mod deep_json;
#[cfg(any(test, feature = "test-support"))]
mod differential;
mod fault;
mod fault_backend;
mod matrix;
mod parity;
mod run;
pub mod runtime_authority;
pub mod runtime_owner_input;
pub mod specialized_run_input;
#[cfg(feature = "test-support")]
pub mod specialized_test_assets;

pub use matrix::{
    AnalyzeInput, ArgumentValue, BackendPlan, Cancellation, CaseInput, EngineItem, ExecuteArgument,
    ExecuteInput, FrontEndInput, FrontEndLimit, Input, MatrixCase, MatrixCell, MonitorInput,
    OutcomeKind, PluginSettlement, PopulationInput, ProveInput, RequestParameters, SubjectInput,
    Verb, WorkingDirectory,
};
pub use run::{run_case, run_case_with, CaseError, CaseOutcome, CaseStage, Report};

pub use cases::{lifecycle_matrix, task_set_case};
#[cfg(feature = "test-support")]
pub use differential::{
    compare_routes, find_disagreement, generated_models, run_differential, DifferentialExclusion,
    DifferentialFinding, DifferentialLimits, DifferentialReport, GeneratedModel, NamedRoute,
    RouteComparison, RouteResult,
};
pub use fault_backend::FaultInjectingBackend;
pub use parity::{
    run_parity, BackendEntry, BackendReport, Finding, FindingKind, NativeOutcomeReport,
    ParityInputs, ParityLimits, ParityMember, ParityRefusal, ParityReport, SourceFile,
    UnbuildableCase, UnbuildableCause, UnsupportedRecord, DEFAULT_PARITY_SEED,
};
#[cfg(feature = "test-support")]
pub use parity::{run_parity_with_reference, ParityClauseCase};

/// Shared native request subset used by corpus execution and parity.
pub mod native_run_input;
