// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-567: the `qualify` gate's verdict covers the final path the driver
//! calls. The gate runs three parts in every run: the FR-350 `corpus`, the
//! FR-565 `lifecycle-matrix` and the FR-563 `parity` over the non-interpreter
//! backends the workspace links.

use std::ffi::OsString;
use std::path::Path;
use std::path::PathBuf;

use fsl_conformance::{lifecycle_matrix, run_case, MatrixCell};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::error::Result;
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
    /// Keep the test-support lifetime well-formed in normal builds.
    #[cfg(not(feature = "test-support"))]
    pub _marker: std::marker::PhantomData<&'a ()>,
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

    /// Execute one staged specialized request through Driver's provider-aware
    /// public run operation, retaining the original result, sources and error.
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
    pub backends: Vec<fsl_conformance::BackendEntry<'a>>,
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
    }
}

/// The `parity` part (FR-563, FR-567) over the corpus already preflighted by
/// this qualification run.
pub(crate) fn parity_part(corpus: &Path) -> Result<PartReport> {
    let report = crate::parity::report_with_corpus(corpus)?;
    Ok(parity_report_part(report))
}

#[cfg(feature = "test-support")]
pub(crate) fn parity_part_with_reference(
    reference: &dyn fsl_eval::execution::SuppliedBackend,
    backends: &[fsl_conformance::BackendEntry<'_>],
    inputs: &fsl_conformance::ParityInputs,
) -> Result<PartReport> {
    if backends.is_empty() {
        return Ok(PartReport {
            part: "parity",
            result: PartResult::NoBackend,
            failures: Vec::new(),
        });
    }
    let report = fsl_conformance::run_parity_with_reference(
        reference,
        backends,
        inputs,
        &fsl_conformance::ParityLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .map_err(|refusal| crate::error::Error::QualificationRefusal(refusal.to_string()))?;
    Ok(parity_report_part(report))
}

fn parity_report_part(report: fsl_conformance::ParityReport) -> PartReport {
    let failures = report
        .backends
        .iter()
        .flat_map(|backend| {
            backend.findings.iter().map(move |finding| {
                format!(
                    "parity/{}: {:?}: unit={} entry={} arguments={:?} reference={:?} result={:?}",
                    format!("{:?}", backend.backend).to_ascii_lowercase(),
                    finding.kind,
                    finding.unit,
                    finding.entry,
                    finding.arguments,
                    finding.reference,
                    finding.result,
                )
            })
        })
        .collect::<Vec<_>>();
    PartReport {
        part: "parity",
        result: if report.exit_code() == 0 {
            PartResult::Passed
        } else {
            PartResult::Failed
        },
        failures,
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
/// scope, with its typed cause and locus.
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
    execute_configured(inputs, |matrix, parity| {
        qualification::execute_with_host(&inputs.fspec, &inputs.operands, matrix, parity, analysis)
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
pub fn execute_with_i11<C: qualification::runtime_i11::NativeI11Caller>(
    inputs: &QualifyInputs<'_>,
    analysis: Option<&dyn NativeAnalysis>,
    caller: &C,
) -> Result<qualification::Execution> {
    execute_configured(inputs, |matrix, parity| {
        qualification::execute_with_i11_host(
            &inputs.fspec,
            &inputs.operands,
            matrix,
            parity,
            analysis,
            caller,
        )
    })
}

#[implements("FR-567-AC-9", "FR-567-AC-10", "FR-567-AC-11", "FR-1061-AC-5")]
fn execute_configured(
    inputs: &QualifyInputs<'_>,
    run: impl FnOnce(
        Option<&[MatrixCell]>,
        Option<qualification::ParityRunner<'_>>,
    ) -> Result<qualification::Execution>,
) -> Result<qualification::Execution> {
    #[cfg(not(feature = "test-support"))]
    let _ = inputs;
    #[cfg(feature = "test-support")]
    let replacement = inputs.matrix.as_deref();
    #[cfg(not(feature = "test-support"))]
    let replacement = None;
    #[cfg(feature = "test-support")]
    if inputs.parity.is_some() || inputs.parity_count.is_some() {
        let run_parity = |corpus: &Path| {
            let mut parity_inputs = fsl_conformance::ParityInputs::new(corpus);
            if let Some(count) = inputs.parity_count {
                parity_inputs.count = count;
            }
            match &inputs.parity {
                Some(parity) => {
                    parity_part_with_reference(parity.reference, &parity.backends, &parity_inputs)
                }
                None => crate::parity::report_with_inputs(&parity_inputs).map(parity_report_part),
            }
        };
        return run(replacement, Some(&run_parity));
    }
    run(replacement, None)
}

/// One executed vector, as the Required-row check reads it: whether the engine
/// that owns the row answered it with an `Unsupported::*` outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExecutedVector<'a> {
    /// The corpus vector's id.
    pub vector_id: &'a str,
    /// The inventory capability the vector belongs to.
    pub capability_id: &'a str,
    /// The engine returned an `Unsupported::*` outcome for this vector.
    pub engine_unsupported: bool,
}

/// A Required row that fails the check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RequiredRowFailure {
    /// The engine refused a Required row's vector as unsupported and no
    /// ticket-bearing binding of the standard records the refusal.
    UnsupportedWithoutTicket {
        /// The Required capability.
        capability: String,
        /// The vector the engine refused.
        vector: String,
    },
    /// The standard records a refusal (with its ticket) that the engine no
    /// longer produces: the fixed feature forces the vector to flip.
    StaleRecordedRefusal {
        /// The Required capability.
        capability: String,
        /// The vector the binding records.
        vector: String,
        /// The ticket that was to remove the refusal.
        ticket: String,
    },
}

impl std::fmt::Display for RequiredRowFailure {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedWithoutTicket { capability, vector } => write!(
                formatter,
                "required-row/{capability}/{vector}: unsupported outcome without a recorded ticket"
            ),
            Self::StaleRecordedRefusal {
                capability,
                vector,
                ticket,
            } => write!(
                formatter,
                "required-row/{capability}/{vector}: recorded refusal ({ticket}) is no longer produced"
            ),
        }
    }
}

/// The Required-row check. The Required marker comes from the published
/// inventory rows and the recorded refusal with its ticket key from the
/// published policy bindings; neither is copied into this repository.
///
/// Only executed vectors are judged: a binding for a vector outside the run's
/// scope is neither confirmed nor stale.
#[must_use]
#[implements("FR-351-AC-5")]
pub fn check_required_rows(
    inventory: &[filament_specification::InventoryCapability<'_>],
    bindings: &[filament_specification::ConformancePolicyBinding<'_>],
    executed: &[ExecutedVector<'_>],
) -> Vec<RequiredRowFailure> {
    use filament_specification::{CapabilityClass, UnsupportedVectorPolicy};

    let required = |id: &str| {
        inventory
            .iter()
            .any(|row| row.id == id && row.class == CapabilityClass::Required)
    };
    let binding = |vector: &ExecutedVector<'_>| {
        bindings.iter().find(|binding| {
            binding.vector_id == vector.vector_id && binding.capability_id == vector.capability_id
        })
    };
    let mut failures = Vec::new();
    for vector in executed.iter().filter(|v| required(v.capability_id)) {
        match (vector.engine_unsupported, binding(vector)) {
            (true, None) => failures.push(RequiredRowFailure::UnsupportedWithoutTicket {
                capability: vector.capability_id.to_owned(),
                vector: vector.vector_id.to_owned(),
            }),
            (false, Some(binding)) => {
                let (UnsupportedVectorPolicy::RequiredException { ticket }
                | UnsupportedVectorPolicy::IntentionalNegative { ticket, .. }) = binding.policy;
                failures.push(RequiredRowFailure::StaleRecordedRefusal {
                    capability: vector.capability_id.to_owned(),
                    vector: vector.vector_id.to_owned(),
                    ticket: ticket.as_str().to_owned(),
                });
            }
            _ => {}
        }
    }
    failures.sort_by(|left, right| left.to_string().cmp(&right.to_string()));
    failures
}

/// The analysis host the `xtask qualify` command line supplies: FSL's own
/// public analyze and run operations with no provider negotiation. It admits
/// no policy classification, so no vector is excused from its oracle.
/// The Driver-hosted assembly supplies its own host through
/// [`execute_with_analysis`]; this one only lets the published corpus run from
/// the command line and `make ci`.
#[derive(Clone, Copy, Debug, Default)]
pub struct FslHost;

struct NoNegotiation;

impl fsl_analyze::analyze::document::Negotiate for NoNegotiation {
    fn negotiate(
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::Disposition,
        Option<fsl_analyze::analyze::Diagnostic>,
    ) {
        (fsl_route::routing::Disposition::InvalidRequest, None)
    }
}

impl NativeAnalysis for FslHost {
    fn classify_expected(&self, _subject: &Subject, _expected: &Expected) -> Option<bool> {
        Some(false)
    }

    fn analyze(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        caller: &fsl_command::command::CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> std::result::Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>
    {
        fsl_command::command::analyze_with_providers_and_limits(
            path,
            limits,
            caller,
            &NoNegotiation,
            Vec::new(),
            &fsl_analyze::provider::ProviderOptions::default(),
            cancel,
        )
    }

    fn run_specialized(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        overrides: &fsl_command::command::RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> std::result::Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>
    {
        fsl_command::command::run_with_providers_and_limits_and_overrides(
            path,
            limits,
            overrides,
            &NoNegotiation,
            Vec::new(),
            &fsl_analyze::provider::ProviderOptions::default(),
            cancel,
        )
    }
}
