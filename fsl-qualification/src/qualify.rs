// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-567: the `qualify` gate's verdict covers the final path the driver
//! calls. The gate runs three parts in every run: the FR-350 `corpus`, the
//! FR-565 `lifecycle-matrix` and the FR-563 `parity` over the non-interpreter
//! backends the workspace links.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::path::Path;
use std::path::PathBuf;

use crate::qualification::ResolvedSelection;
use crate::{
    lifecycle_matrix, run_case, BackendEntry, MatrixCell, ParityInputs, ParityLimits, ParityReport,
};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::error::{Error, Result};
use crate::{qualification, Outcome};

/// The existing corpus subject and oracle types shared with the operation host.
pub use crate::qualification::{ConsumerType, Expected, Operation, Subject};

/// Canonical encoding, then the complete native read, and retained categories.
/// The nested results preserve each owner's original typed error; the tuple
/// is not a replacement outcome or a policy permission.
pub type NativeOutcomeAssessment = (
    std::result::Result<
        std::result::Result<fsl_replay::OutcomeDocumentRead, fsl_replay::OutcomeReadError>,
        fsl_foundation::canonical_json::CanonicalJsonError,
    >,
    Option<filament_semantic_value::catalog::Category>,
    Vec<Option<filament_semantic_value::catalog::Category>>,
);

/// Assess a carrier already selected as a genuine native outcome by its adapter.
///
/// Both canonical encoding and the complete owner read must succeed before any
/// whole-outcome permission. Their original typed failures remain separate.
/// Known category observations remain available when it fails; an unknown item
/// never hides an earlier known unsupported item. This function does not select
/// carrier mode from user JSON and does not rewrite the oracle or operation bytes.
#[implements("FR-350-AC-30", "FR-350-AC-31")]
pub fn assess_native_outcome(value: &serde_json::Value) -> NativeOutcomeAssessment {
    use filament_semantic_value::catalog::Category;

    let category = |value: &serde_json::Value| {
        value.as_str().and_then(|spelling| {
            Category::ALL
                .into_iter()
                .find(|category| category.as_str() == spelling)
        })
    };
    let root = value.get("category").and_then(category);
    let items = value
        .get("items")
        .and_then(serde_json::Value::as_array)
        .map(|items| {
            items
                .iter()
                .map(|item| item.get("category").and_then(category))
                .collect()
        })
        .unwrap_or_default();
    let document = fsl_foundation::canonical_json::encode_value(value)
        .map(|bytes| fsl_replay::read_outcome_document(&bytes));
    (document, root, items)
}

/// How a part of the gate settled.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum PartResult {
    /// The part passed.
    Passed,
    /// The part failed; its `failures` name what.
    Failed,
    /// `parity` only: the workspace links no non-interpreter backend, which
    /// passes.
    NoBackend,
}

impl PartResult {
    /// The result's report spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Passed => "passed",
            Self::Failed => "failed",
            Self::NoBackend => "no-backend",
        }
    }
}

/// What one part of the gate settled. The report lists the parts as
/// `corpus`, `lifecycle-matrix`, `parity`.
#[derive(Debug, Serialize)]
pub struct PartReport {
    /// The part's name: `corpus`, `lifecycle-matrix` or `parity`.
    pub part: &'static str,
    /// How the part settled.
    pub result: PartResult,
    /// What failed, as `lifecycle-matrix/<verb>/<kind>` or `parity/<backend>`.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub failures: Vec<String>,
    /// For parity, the result of every supplied backend kind under its
    /// `parity/<backend>` name.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub backends: BTreeMap<String, PartResult>,
}

impl PartReport {
    /// Whether the part lets the run be `qualified`: `no-backend` is a pass.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.result != PartResult::Failed
    }
}

/// The inputs of [`run`].
pub struct QualifyInputs<'a> {
    /// The FSpec checkout the corpus schema is read from.
    pub fspec: PathBuf,
    /// The `qualify` command's operands.
    pub operands: Vec<OsString>,
    /// A replacement matrix cell set. A test may make the `lifecycle-matrix`
    /// part fail with it; the command line offers none.
    #[cfg(feature = "test-support")]
    pub matrix: Option<Vec<MatrixCell>>,
    /// A test-only parity replacement; the CLI cannot select an oracle or
    /// backend.
    #[cfg(feature = "test-support")]
    pub parity: Option<ParityTestOverride<'a>>,
    /// A replacement generated-unit count for the `parity` part. A test that
    /// asserts nothing about generated coverage sets a small one; the command
    /// line offers none.
    #[cfg(feature = "test-support")]
    pub parity_count: Option<u64>,
    /// Optional cancellation handle shared by all selected vector operations.
    /// Without one, qualification creates a fresh handle for this invocation.
    pub cancel: Option<&'a fsl_replay::Cancel>,
}

impl QualifyInputs<'_> {
    /// Inputs for `fspec` and `operands`, with no test-only replacement. A
    /// consumer outside this crate cannot tell which fields feature
    /// unification compiled in, so it builds the inputs here.
    #[implements("FR-350-AC-85", "FR-350-AC-86")]
    pub fn new(fspec: PathBuf, operands: Vec<OsString>) -> Self {
        Self {
            fspec,
            operands,
            #[cfg(feature = "test-support")]
            matrix: None,
            #[cfg(feature = "test-support")]
            parity: None,
            #[cfg(feature = "test-support")]
            parity_count: None,
            cancel: None,
        }
    }
}

/// Inputs to settlement through the host's original analyze operation (FR-287).
pub struct NativeCompositionRequest<'a> {
    /// The staged native analyze request's path.
    pub path: &'a Path,
    /// The original command invocation's byte ceilings.
    pub limits: fsl_command::command::RunLimits,
    /// The caller's original command limits.
    pub caller: &'a fsl_command::command::CommandLimits,
    /// The caller's cancellation authority.
    pub cancel: &'a fsl_replay::Cancel,
    /// The effective composition request selected by the original operation.
    pub request_index: u64,
    /// The full planner-settlement request bytes.
    pub settlement: &'a [u8],
    /// The planner request reader's original limits.
    pub read_limits: &'a fsl_replay::planner::ReadLimits,
    /// The original fallback planner work budget.
    pub budget: fsl_replay::planner::Budget,
}

/// Production native-analysis operation supplied by the Driver host.
///
/// This port does not select a parity reference or backend. Its types are
/// the public FSL command boundary, including the caller's cancellation.
pub trait NativeAnalysis {
    /// Classify whether the entire expected outcome is unsupported for policy
    /// preflight. Mixed or ordinary outcomes return `Some(false)`; unavailable
    /// owner classification returns `None`, never permission.
    #[implements("FSpec-FR-336-AC-16", "FSpec-FR-336-AC-17")]
    fn classify_expected(&self, subject: &Subject, expected: &Expected) -> Option<bool>;

    /// Analyze one staged request through the host's public operation.
    ///
    /// # Errors
    /// Returns the operation's original typed error and admitted sources.
    #[implements("FR-567-AC-11", "FR-567-AC-12")]
    fn analyze(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        caller: &fsl_command::command::CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> std::result::Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>;

    /// Settle a full planner request while the host's original analyze operation lives.
    /// The host supplies its own production negotiation and provider policy.
    ///
    /// # Errors
    /// The default has no admitted authority and refuses. A supporting host
    /// forwards original command and planner refusals without replacing owners.
    #[implements("FR-287-AC-15")]
    fn settle_composition(
        &self,
        _request: NativeCompositionRequest<'_>,
    ) -> std::result::Result<fsl_replay::planner::PlannerResult, Box<fsl_command::command::RunError>>
    {
        Err(Box::new(fsl_command::command::RunError::new(
            fsl_replay::Operation::Analyze,
            fsl_command::command::RunCause::AnalyzeComposition(Box::new(
                fsl_analyze::analyze::document::CompositionSettlementRefusal::BudgetUnavailable,
            )),
            fsl_command::Sources::default(),
        )))
    }

    /// Execute one staged specialized request through Driver's provider-aware
    /// public run operation, retaining the original result, sources and error.
    /// Pass the supplied handle to both cancellation fields of the run request.
    ///
    /// # Errors
    /// The operation's original typed error with its admitted sources.
    #[implements("FR-567-AC-13")]
    fn run_specialized(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        overrides: &fsl_command::command::RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> std::result::Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>;
}

/// Test-only substitution for the parity oracle and supplied backends.
#[cfg(feature = "test-support")]
pub struct ParityTestOverride<'a> {
    /// The substituted reference evaluator.
    pub reference: &'a dyn fsl_eval::execution::SuppliedBackend,
    /// The non-interpreter backends to qualify.
    pub backends: Vec<crate::BackendEntry<'a>>,
}

/// The `lifecycle-matrix` part: every `Case` gives a document or item whose
/// category and exit code are the case's expected ones.
fn lifecycle_matrix_part(cells: &[MatrixCell]) -> PartReport {
    let failures: Vec<String> = cells
        .iter()
        .filter_map(|cell| {
            let MatrixCell::Case(case) = cell else {
                return None;
            };
            let passes = run_case(case).is_ok_and(|outcome| {
                outcome.category() == case.expected_category
                    && outcome.exit_code() == case.expected_exit
            });
            (!passes).then(|| format!("lifecycle-matrix/{}/{}", case.verb.name(), case.kind.name()))
        })
        .collect();
    PartReport {
        part: "lifecycle-matrix",
        result: if failures.is_empty() {
            PartResult::Passed
        } else {
            PartResult::Failed
        },
        failures,
        backends: BTreeMap::new(),
    }
}

/// The `parity` part when the host supplies no non-interpreter backend.
pub(crate) fn no_backend_part() -> PartReport {
    PartReport {
        part: "parity",
        result: PartResult::NoBackend,
        failures: Vec::new(),
        backends: BTreeMap::new(),
    }
}

/// Run the parity part with exactly the backends supplied by the host.
#[implements("FR-563-AC-21")]
pub(crate) fn parity_part_with_backends(
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    selection: &ResolvedSelection,
    cancel: &fsl_replay::Cancel,
) -> Result<PartReport> {
    if backends.is_empty() {
        return Ok(no_backend_part());
    }
    let report = crate::parity::run_selected(
        backends,
        inputs,
        &ParityLimits::default(),
        cancel,
        selection,
    )
    .map_err(|refusal| parity_error(refusal, cancel))?;
    Ok(parity_report_part(report))
}

#[cfg(feature = "test-support")]
#[implements("FR-563-AC-21")]
pub(crate) fn parity_part_with_reference(
    reference: &dyn fsl_eval::execution::SuppliedBackend,
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    selection: &ResolvedSelection,
    cancel: &fsl_replay::Cancel,
) -> Result<PartReport> {
    if backends.is_empty() {
        return Ok(no_backend_part());
    }
    let report = crate::parity::run_selected_with_reference(
        reference,
        backends,
        inputs,
        &ParityLimits::default(),
        cancel,
        selection,
    )
    .map_err(|refusal| parity_error(refusal, cancel))?;
    Ok(parity_report_part(report))
}

fn parity_error(refusal: crate::ParityRefusal, cancel: &fsl_replay::Cancel) -> Error {
    match cancel.cause() {
        Some(cause) => Error::Cancelled(cause),
        None => Error::QualificationRefusal(refusal.to_string()),
    }
}

#[implements("FR-563-AC-19", "FR-567-AC-18")]
fn parity_report_part(report: ParityReport) -> PartReport {
    let mut backends = BTreeMap::new();
    for backend in &report.backends {
        let name = format!("parity/{}", backend.backend.name());
        if backend.total_findings == 0 {
            backends.entry(name).or_insert(PartResult::Passed);
        } else {
            backends.insert(name, PartResult::Failed);
        }
    }
    let mut failures = report
        .backends
        .iter()
        .flat_map(|backend| {
            backend.findings.iter().map(move |finding| {
                let mut line = format!(
                    "parity/{}: {:?}: unit={} entry={} arguments={:?} reference={:?} result={:?}",
                    backend.backend.name(),
                    finding.kind,
                    finding.unit,
                    finding.entry,
                    finding.arguments,
                    finding.reference,
                    finding.result,
                );
                if let Some(failure) = &finding.prepare_failure {
                    line.push_str(&format!(" prepare_failure={failure:?}"));
                }
                line
            })
        })
        .collect::<Vec<_>>();
    failures.extend(
        report
            .native_outcomes
            .iter()
            .filter(|outcome| !outcome.matched)
            .map(|outcome| {
                format!(
                    "parity/native-outcome: vector={} expected={:?} actual={:?}",
                    outcome.id, outcome.expected, outcome.actual
                )
            }),
    );
    PartReport {
        part: "parity",
        result: if report.exit_code() == 0 {
            PartResult::Passed
        } else {
            PartResult::Failed
        },
        failures,
        backends,
    }
}

/// The parts after `corpus`, in report order.
pub(crate) fn lifecycle_part(replacement: Option<&[MatrixCell]>) -> PartReport {
    lifecycle_matrix_part(replacement.unwrap_or_else(|| lifecycle_matrix()))
}

/// Run the gate: the corpus against FSL, the lifecycle matrix and the parity
/// of the linked backends, with the verdict `qualified` only when all three
/// pass (FR-567). The exit contract is FR-353's.
///
/// # Errors
///
/// [`crate::error::Error::QualificationRefusal`] for other preflight refusals
/// and [`crate::error::Error::QualificationScopeRefusal`] for an empty resolved
/// scope, with its typed cause and locus. Cancellation at a selected vector
/// boundary or during its execution returns [`crate::error::Error::Cancelled`]
/// with the caller's cause and no verdict or partial results.
pub fn run(inputs: &QualifyInputs<'_>) -> Result<Outcome> {
    execute(inputs).map(|execution| execution.outcome)
}

/// [`run`], keeping the operation bytes of the passed corpus vectors as
/// [`qualification::execute`] does.
///
/// # Errors
///
/// As [`run`].
#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11")]
pub fn execute(inputs: &QualifyInputs<'_>) -> Result<qualification::Execution> {
    execute_with_analysis(inputs, None)
}

/// Run all qualification parts with the host's production analysis operation.
/// The existing library entry passes no host and remains available to runs
/// that do not select native analysis.
///
/// # Errors
/// As [`execute`], including typed refusal when a selected analysis vector
/// requires an absent host.
#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11", "FR-1061-AC-6")]
pub fn execute_with_analysis(
    inputs: &QualifyInputs<'_>,
    analysis: Option<&dyn NativeAnalysis>,
) -> Result<qualification::Execution> {
    execute_with_backends_and_analysis(inputs, &[], analysis)
}

/// Run qualification over the backend descriptors supplied by the host.
/// The product crate does not link any backend implementation itself.
#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11")]
pub fn execute_with_backends(
    inputs: &QualifyInputs<'_>,
    backends: &[BackendEntry<'_>],
) -> Result<qualification::Execution> {
    execute_with_backends_and_analysis(inputs, backends, None)
}

/// Run qualification with caller-supplied backend descriptors and analysis host.
#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11", "FR-1061-AC-6")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
pub fn execute_with_backends_and_analysis(
    inputs: &QualifyInputs<'_>,
    backends: &[BackendEntry<'_>],
    analysis: Option<&dyn NativeAnalysis>,
) -> Result<qualification::Execution> {
    execute_configured(inputs, backends, |matrix, parity, cancel| {
        qualification::execute_with_host(
            &inputs.fspec,
            &inputs.operands,
            matrix,
            parity,
            analysis,
            cancel,
        )
    })
}

/// Run qualification with a registered real native I11 caller. The caller's
/// associated native types remain retained through complete vector settlement.
/// No integration implementation or default caller is provided by this entry.
///
/// # Errors
/// As [`execute_with_analysis`]. Native operational faults, intake, projection,
/// serialization and panic failures are vector tool failures, never policy refusals.
#[implements("FR-1061-AC-5", "FR-1061-AC-6")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
pub fn execute_with_i11<C: qualification::runtime_i11::NativeI11Caller>(
    inputs: &QualifyInputs<'_>,
    analysis: Option<&dyn NativeAnalysis>,
    caller: &C,
) -> Result<qualification::Execution> {
    execute_configured(inputs, &[], |matrix, parity, cancel| {
        qualification::execute_with_i11_host(
            &inputs.fspec,
            &inputs.operands,
            matrix,
            parity,
            analysis,
            caller,
            cancel,
        )
    })
}

#[implements(
    "FR-567-AC-7",
    "FR-567-AC-9",
    "FR-567-AC-10",
    "FR-567-AC-11",
    "FR-1061-AC-5"
)]
#[implements("FR-563-AC-21")]
#[implements("FR-567-AC-19")]
#[implements("FR-350-AC-85", "FR-350-AC-86")]
fn execute_configured(
    inputs: &QualifyInputs<'_>,
    backends: &[BackendEntry<'_>],
    run: impl FnOnce(
        Option<&[MatrixCell]>,
        Option<qualification::ParityRunner<'_>>,
        &fsl_replay::Cancel,
    ) -> Result<qualification::Execution>,
) -> Result<qualification::Execution> {
    let fallback;
    let cancel = match inputs.cancel {
        Some(handle) => handle,
        None => {
            fallback = fsl_replay::Cancel::new();
            &fallback
        }
    };
    #[cfg(feature = "test-support")]
    let replacement = inputs.matrix.as_deref();
    #[cfg(not(feature = "test-support"))]
    let replacement = None;
    #[cfg(feature = "test-support")]
    let backends = inputs
        .parity
        .as_ref()
        .map_or(backends, |parity| &parity.backends);
    crate::parity::validate_backend_entries(backends)
        .map_err(|refusal| Error::QualificationRefusal(refusal.to_string()))?;
    let run_parity = |corpus: &Path, selection: &ResolvedSelection| {
        #[cfg_attr(not(feature = "test-support"), allow(unused_mut))]
        let mut parity_inputs = ParityInputs::new(corpus);
        #[cfg(feature = "test-support")]
        {
            if let Some(count) = inputs.parity_count {
                parity_inputs.count = count;
            }
            if let Some(parity) = &inputs.parity {
                return parity_part_with_reference(
                    parity.reference,
                    backends,
                    &parity_inputs,
                    selection,
                    cancel,
                );
            }
        }
        parity_part_with_backends(backends, &parity_inputs, selection, cancel)
    };
    run(replacement, Some(&run_parity), cancel)
}
