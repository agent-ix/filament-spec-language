// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-280's in-process provider boundary over the same admitted analyze request.

mod emission;
mod hyper;
mod induction;
mod refinement;
mod temporal;
mod value;
pub(crate) use emission::{
    emit_selected, emit_selected_for_analysis, package_provision_for_analysis,
};
pub(crate) use hyper::item as hyper_smt_item;
pub use hyper::{
    BoundHyperSmt, HyperSmtFailure, HyperSmtInvocationEvidence, HyperSmtQuery, HyperSmtSelection,
};
pub(crate) use induction::RetainedAuthoredInduction;
pub use induction::{
    induction_check_limits, AuthoredInductionDocument, AuthoredInductionScope,
    InductionEncodingRefusal, InductionEvidenceRefusal, InductionInvocation,
    InductionInvocationEvidence, InductionQueries, InductionQueryPart, InductionSelection,
    InductionSelectionRefusal,
};
pub(crate) use refinement::item as refinement_smt_item;
pub use refinement::{
    RefinementSmtFailure, RefinementSmtInvocationEvidence, RefinementSmtQuery,
    RefinementSmtSelection,
};
pub(crate) use temporal::item as temporal_smt_item;
pub(crate) use temporal::unsupported as unsupported_temporal_smt_form;
pub use temporal::{
    capture_exact_temporal_proof, ExactTemporalModelAttempt, ExactTemporalModelFailure,
    ExactTemporalModelInvocation, ExactTemporalSolverObservation, ExactTemporalSolverResult,
    PreparedLinkedTemporalQueries, TemporalSmtAnswerRefusal, TemporalSmtFailure,
    TemporalSmtSelection,
};

use crate::analyze::{
    analyze_bound, AnalyzeLimits, AnalyzeRefusal, Engines, ItemCounterexample, NegotiatedItem,
    SourceProvision, SubjectBinding,
};
use filament_exact::{Bounds, Cancel, Stop, StorageLease};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::context::EvalContext;
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_package::CheckedPackage;
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::CertificationPolicy;
use fsl_replay::ToolFailure;
use fsl_replay::{DeclineCode, ProofRefusalCause, SolverStatus, TerminalRecord};
pub use fsl_replay::{
    HybridAnswer, HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
    UnsupportedConstruct,
};
use fsl_semantics::check::capability_wire;
use std::collections::BTreeMap;

use filament_checked::model::capability::Capability;
use filament_exact::NodeKey;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{EmitLimits, EmittedPackage};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::planner::InterfaceMismatch;
use fsl_replay::value_check::{ValueCheckSelection, ValueTarget};
use fsl_replay::{Certification, InconclusiveCause, Value};
use fsl_route::request::{ExtentClassification, ItemKind, RequirementItem};
use fsl_route::{BackendDescriptor, CandidateOutcome, ProviderParty, Registry};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use crate::analyze::{AnalyzeItem, Engine, EngineReport, Refusal};
use crate::claim_family::claim_family;
use crate::value_check::{manifest, ValueCounterexample, ValueReport};

/// Records and reproduced counterexamples for one provider request.
#[derive(Debug)]
pub struct ProviderResults {
    /// One terminal record per requested item, in input order.
    pub records: Vec<TerminalRecord>,
    /// Exactly one reproduced counterexample for each refuted record.
    pub counterexamples: Vec<ItemCounterexample>,
    /// Diagnostics admitted from provider results, associated with their item indices.
    pub diagnostics: Vec<(RequestIndex, fsl_replay::OutcomeDiagnostic)>,
    /// The canonical stop record that made the whole provider run incomplete.
    pub stopped: Option<fsl_foundation::stop_record::StopRecord>,
    /// One request-scoped output owner shared by repeated document projections.
    output_admission: std::cell::RefCell<fsl_foundation::budget::OutputAdmission>,
    /// The caller-bounded context used by later item and document projection.
    route_root: crate::analyze::RouteRoot,
}

#[cfg(test)]
mod scalar_smt_model_tests {
    use super::{parse_scalar_value, ScalarSexpParser};
    use filament_exact::{Integer, Value};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1065-AC-5")]
    fn scalar_model_reader_accepts_exact_large_signed_smt_values() {
        let source = "((p0 true) (p1 (- 1267650600228229401496703205376)))";
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let mut parser = ScalarSexpParser {
            text: source,
            offset: 0,
            nodes: 0,
            bounds: exec.bounds(),
        };
        let parsed = match parser.parse(0) {
            Ok(parsed) => parsed.expect("model"),
            Err(super::ScalarSmtModelFailure::ExecutionStopped(stop)) => {
                std::panic::panic_any(stop)
            }
            Err(failure) => panic!("well-formed model: {failure:?}"),
        };
        let end = match parser.skip_space() {
            Ok(end) => end,
            Err(stop) => std::panic::panic_any(stop),
        };
        assert_eq!(end, source.len());
        let super::ScalarSexp::List(entries) = parsed else {
            panic!("model root is a list");
        };
        let super::ScalarSexp::List(pair) = &entries[1] else {
            panic!("value entry is a pair");
        };
        let decoded = match parse_scalar_value(&pair[1], 4096, &exec) {
            Ok(value) => value.expect("funded exact parse"),
            Err(stop) => std::panic::panic_any(stop),
        };
        let Value::Integer(decoded) = decoded else {
            panic!("the model value is an exact integer")
        };
        let expected = Integer::parse_canonical(
            "-1267650600228229401496703205376",
            exec.bounds(),
            exec.builder(),
        )
        .expect("exact integer");
        assert_eq!(decoded, expected);
    }
}

impl ProviderResults {
    /// Project the requested original terminal item under this request's
    /// existing output owner. An absent request index returns `None`.
    ///
    /// # Errors
    /// Preserves the canonical item projection or output-admission refusal.
    #[implements("FR-286-AC-14")]
    pub fn item(
        &mut self,
        index: RequestIndex,
    ) -> Result<Option<fsl_replay::OutcomeItem>, fsl_replay::OutcomeItemError> {
        let Some(record) = self
            .records
            .iter_mut()
            .find(|record| record.request_index() == index)
        else {
            return Ok(None);
        };
        let mut output_admission = self.output_admission.borrow_mut();
        let exec = self.route_root.exec();
        crate::analyze::analyze_item(record, &self.counterexamples, &exec, &mut output_admission)
            .map(Some)
    }

    /// The FR-286 document of these results: the one [`crate::analyze::analyze_document`]
    /// writes for the same records.
    ///
    /// # Errors
    ///
    /// As [`crate::analyze::analyze_document`].
    pub fn document(
        &mut self,
    ) -> Result<fsl_replay::OutcomeDocument, fsl_replay::OutcomeItemError> {
        let mut output_admission = self.output_admission.borrow_mut();
        let exec = self.route_root.exec();
        crate::analyze::analyze_document(
            &mut self.records,
            &self.counterexamples,
            &exec,
            &mut output_admission,
        )
        .map(|document| {
            document.with_diagnostics(self.diagnostics.iter().map(|(_, d)| d.clone()).collect())
        })
    }
}

/// The incomplete verdict corresponding to the caller's stopped route.
pub(crate) fn incomplete_stop(stop: filament_exact::Stop) -> fsl_replay::IncompleteCause {
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    ) {
        Ok(stop) => fsl_replay::IncompleteCause::Stopped {
            stop: Box::new(stop),
        },
        Err(_) => fsl_replay::IncompleteCause::ResourceExhausted,
    }
}

/// The diagnostic category of a stopped route when a terminal record is not
/// available to project the original stop in more detail.
pub(crate) fn stop_catalog(stop: &filament_exact::Stop) -> CatalogCode {
    match stop {
        filament_exact::Stop::Cancelled { .. } => CatalogCode::new("cancelled", "caller-cancelled"),
        filament_exact::Stop::ValueLimit { .. }
        | filament_exact::Stop::Semantic(_)
        | filament_exact::Stop::Physical(_) => {
            CatalogCode::new("resource_exhausted", "insufficient-next-charge")
        }
    }
}

fn record_stop_catalog(stop: &fsl_foundation::stop_record::StopRecord) -> CatalogCode {
    let (code, cause) = fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(stop);
    CatalogCode::new(code.as_str(), cause)
}

/// Run the caller's negotiated items over its checked package, source bytes
/// and subject binding. This boundary chooses no engine and reads no file.
#[allow(
    clippy::too_many_arguments,
    reason = "the public boundary takes the checked subject, its items, the engines and the caller's limits, cancellation and certification policy"
)]
#[implements("FSpec-FR-520-AC-11")]
pub fn run(
    package: &CheckedPackage,
    binding: &SubjectBinding<'_>,
    provision: &SourceProvision,
    items: &[NegotiatedItem],
    engines: &Engines,
    limits: &AnalyzeLimits,
    cancel: &Cancel,
    certification: CertificationPolicy,
) -> ProviderResults {
    let route_root = limits.route_root(cancel);
    let run = crate::analyze::RunInput::source(package);
    match analyze_bound(
        run,
        binding,
        provision,
        items,
        &std::collections::BTreeMap::new(),
        crate::analyze::AnalyzeExecution {
            engines,
            limits,
            cancel,
            certification,
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Off,
            source_read: None,
            source_catalog: None,
            checkpoint: &|_| None,
        },
    ) {
        Ok(staged) => {
            let outcome = staged.into_value();
            ProviderResults {
                records: outcome.records,
                counterexamples: outcome.counterexamples,
                diagnostics: outcome.diagnostics,
                stopped: None,
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            projected_nodes: limits.subject.emit.projected_nodes,
                        },
                    ),
                ),
                route_root,
            }
        }
        Err(failure) => {
            let stopped_before_item_run = match &failure {
                StageFailure::Stopped(stop) => {
                    fsl_foundation::stop_record::StopRecord::from_kernel(
                        stop.clone(),
                        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
                    )
                    .ok()
                }
                StageFailure::Cancelled(cause) => {
                    fsl_foundation::stop_record::StopRecord::from_kernel(
                        Stop::Cancelled { cause: *cause },
                        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
                    )
                    .ok()
                }
                StageFailure::Refused(
                    AnalyzeRefusal::Binding(failure) | AnalyzeRefusal::Document(failure),
                ) => failure.stop_record(),
                _ => None,
            };
            if let Some(stop) = stopped_before_item_run {
                let records = items
                    .iter()
                    .map(|item| match item.item.backend.clone() {
                        Some(backend) => TerminalRecord::incomplete(
                            item.item.request_index,
                            backend,
                            crate::analyze::stop_cause(&stop),
                        ),
                        None => TerminalRecord::disposition_declined(
                            item.item.request_index,
                            ProofRefusalCause::IncompleteInput,
                            DeclineCode::Fsl(
                                Code::from_code(record_stop_catalog(&stop).code())
                                    .unwrap_or(Code::RuntimeInvariant),
                            ),
                            record_stop_catalog(&stop),
                        ),
                    })
                    .collect();
                return ProviderResults {
                    records,
                    counterexamples: Vec::new(),
                    diagnostics: Vec::new(),
                    stopped: Some(stop),
                    output_admission: std::cell::RefCell::new(
                        fsl_foundation::budget::OutputAdmission::new(
                            fsl_foundation::budget::OutputAdmissionLimits {
                                projected_nodes: limits.subject.emit.projected_nodes,
                            },
                        ),
                    ),
                    route_root,
                };
            }
            let (cause, diagnostic, stopped) = match failure {
                StageFailure::Refused(AnalyzeRefusal::EffectDecision(refusal)) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", refusal.cause().as_str()),
                    None,
                ),
                StageFailure::Refused(AnalyzeRefusal::DiagnosticGrantRequired { .. }) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", "missing-member"),
                    None,
                ),
                StageFailure::Refused(AnalyzeRefusal::Provision(refusal)) => (
                    Some(ProofRefusalCause::IncompleteInput),
                    refusal.catalog_code(),
                    None,
                ),
                StageFailure::Refused(AnalyzeRefusal::Package(refusal)) => (
                    Some(if refusal.code == Code::ResourceExhausted {
                        ProofRefusalCause::IncompleteInput
                    } else {
                        ProofRefusalCause::InvalidInput
                    }),
                    CatalogCode::new(refusal.code.as_str(), refusal.catalog_cause()),
                    None,
                ),
                StageFailure::Refused(
                    AnalyzeRefusal::Binding(failure) | AnalyzeRefusal::Document(failure),
                ) => match failure {
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record) => {
                        (Some(ProofRefusalCause::InvalidInput), record.catalog, None)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => (
                        Some(ProofRefusalCause::IncompleteInput),
                        record.catalog,
                        None,
                    ),
                    fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                        (None, fault.catalog_code(), None)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => (
                        Some(ProofRefusalCause::IncompleteInput),
                        stop_catalog(&stop),
                        None,
                    ),
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => (
                        Some(ProofRefusalCause::IncompleteInput),
                        record_stop_catalog(&record),
                        None,
                    ),
                },
                _ => (
                    None,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    None,
                ),
            };
            let records = items
                .iter()
                .map(|item| match cause {
                    Some(cause) => TerminalRecord::disposition_declined(
                        item.item.request_index,
                        cause,
                        DeclineCode::Fsl(
                            Code::from_code(diagnostic.code()).unwrap_or(Code::RuntimeInvariant),
                        ),
                        diagnostic,
                    ),
                    None => TerminalRecord::disposition_failed(item.item.request_index, diagnostic),
                })
                .collect();
            ProviderResults {
                records,
                counterexamples: Vec::new(),
                diagnostics: Vec::new(),
                stopped,
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            projected_nodes: limits.subject.emit.projected_nodes,
                        },
                    ),
                ),
                route_root,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The external provider arm (FR-281 "External provider arm").
//
// A registered decision procedure outside FSL decides a `value-validity`
// item over unbounded mathematical `Integer` operands, which no in-process
// engine decides (FR-495). `analyze` owns routing, negotiation and the routed
// items (FR-635, FSpec FR-711), so it also builds the FSpec FR-331 request a
// provider decides ([`ProviderRequest`]): after every item is routed and
// negotiated, one request per backend carries the package bytes of the
// unit's own S4 emission as the strict reader admitted them back, the items
// routed to that backend, the negotiated manifest entry and the caller's
// FSpec FR-462 limits. A process provider's caller only transports it.
//
// The provider's verdict is the provider's. FSL settles a `proved` verdict as
// `proved` (`uncertified` for a linked provider, `trusted` for a plugin) and
// an `unknown` verdict as `inconclusive`, but a `refuted` verdict is only a
// candidate violation: the counterexample is replayed through the native
// evaluator at its own integers, and the item settles `refuted` only when the
// replay reproduces the violation. Every type here is FSL's own, so FSL
// depends on no CG crate for the seam (FR-280).
// ---------------------------------------------------------------------------

/// The FSpec FR-462 limits of one provider's runs, by the names and with
/// the defaults FR-287 gives `--provider-limit`. The caller resolves them
/// once for the run as [`ProviderOptions`]; every request the run sends
/// carries them. `deadline_ms` binds every provider, as the
/// FR-331 request's `deadline_ms`; the other six are transport limits of a
/// process plugin, which a linked provider ignores.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProviderLimits {
    /// The maximum frame length, in either direction, in bytes.
    pub max_frame_bytes: u64,
    /// The maximum total frame bytes of one plugin run, both directions.
    pub max_total_bytes: u64,
    /// The provider deadline, in milliseconds (FR-331 `request.deadline_ms`).
    pub deadline_ms: u64,
    /// The grace period after `cancel` before the host ends the process, in
    /// milliseconds.
    pub grace_ms: u64,
    /// The standard-error bytes captured from the plugin.
    pub max_stderr_bytes: u64,
    /// The process memory limit, in bytes, where the platform provides one.
    pub max_memory_bytes: u64,
    /// The process CPU-time limit, in milliseconds, where the platform
    /// provides one.
    pub max_cpu_ms: u64,
}

impl ProviderLimits {
    /// The largest value a limit takes: the FR-331 count range.
    pub const MAX_VALUE: u64 = 9_007_199_254_740_991;

    /// The limit FR-287 names `name`, for the caller to set; `None` for a
    /// name FR-287 does not give.
    #[ix_trace_rs::string_edge]
    pub fn named_mut(&mut self, name: &str) -> Option<&mut u64> {
        match name {
            "max_frame_bytes" => Some(&mut self.max_frame_bytes),
            "max_total_bytes" => Some(&mut self.max_total_bytes),
            "deadline_ms" => Some(&mut self.deadline_ms),
            "grace_ms" => Some(&mut self.grace_ms),
            "max_stderr_bytes" => Some(&mut self.max_stderr_bytes),
            "max_memory_bytes" => Some(&mut self.max_memory_bytes),
            "max_cpu_ms" => Some(&mut self.max_cpu_ms),
            _ => None,
        }
    }
}

/// The provider options of one provider-routing run (FR-964): its FSpec
/// FR-462 limits, by FR-287's names and defaults. Every provider-routing
/// entry takes one and every `ProviderRequest` the run builds carries its
/// limits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProviderOptions {
    /// The run's FSpec FR-462 limits.
    pub provider_limits: ProviderLimits,
    /// The registry the run starts from, before the caller's providers
    /// register beside it.
    pub engine_set: EngineSet,
}

/// The registry a provider-routing run starts from (FR-964).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum EngineSet {
    /// FSL's linked engines, `Engines::fsl()`: EN-1 and EN-6 advertise
    /// `temporal-satisfaction`, so an infinite-trace item has a candidate.
    #[default]
    Linked,
    /// No preloaded engine: the registry holds exactly the caller's providers.
    /// With none, an infinite-trace item has no candidate and settles
    /// `unsupported`, naming `temporal-satisfaction` (FR-332).
    Empty,
}

impl Default for ProviderLimits {
    /// FR-287's defaults: a 64 MiB frame, 1 GiB per run, a ten-minute
    /// deadline, five seconds of grace, 1 MiB of standard error, 4 GiB of
    /// memory and ten minutes of CPU time.
    fn default() -> Self {
        Self {
            max_frame_bytes: 67_108_864,
            max_total_bytes: 1_073_741_824,
            deadline_ms: 600_000,
            grace_ms: 5_000,
            max_stderr_bytes: 1_048_576,
            max_memory_bytes: 4_294_967_296,
            max_cpu_ms: 600_000,
        }
    }
}

/// The v2 bytes of the package a provider request carries and the name they
/// declare: those of the unit's own S4 emission that the strict reader admitted
/// back, or, on the package route, the admitted bytes the request selected.
#[derive(Clone, Copy, Debug)]
pub struct PackageBytes<'r> {
    bytes: &'r [u8],
    name: &'r str,
}

impl<'r> PackageBytes<'r> {
    fn of(emitted: &'r EmittedPackage) -> Self {
        Self {
            bytes: emitted.bytes(),
            name: emitted.name(),
        }
    }

    /// The package's `filament.checked-package/v2` bytes.
    pub const fn bytes(&self) -> &'r [u8] {
        self.bytes
    }

    /// The package name these bytes declare.
    pub const fn name(&self) -> &'r str {
        self.name
    }
}

/// The package route's strict read and the transport bytes it admitted.
#[derive(Debug)]
pub(crate) struct AdmittedProviderPackage<'p> {
    /// The package authenticated by the original strict reader.
    pub(crate) checked: &'p filament_contract_model::CheckedPackageV2,
    /// The admitted v2 bytes.
    pub(crate) bytes: Vec<u8>,
    /// The dependency closure by identity, each after its own dependencies.
    pub(crate) dependencies: Vec<fsl_replay::HybridProcessDependency>,
    /// The view and original sidecar bytes admitted together by the package route.
    pub(crate) handoff: AuthoredInductionHandoff<'p>,
}

/// The original admitted view and raw handoff files for an exact induction.
pub type AuthoredInductionHandoff<'a> = (
    &'a fsl_package::BarePackage<'a>,
    fsl_replay::HandoffSupply<'a>,
);

pub(crate) trait SourceAuthoredInductionHandoff: Sync {
    fn handoff(&self) -> Option<AuthoredInductionHandoff<'_>>;
}

/// The package a provider item's request is built from.
#[derive(Clone)]
enum WorkPackage<'a> {
    /// The checked package of the source route: its bytes are emitted and
    /// admitted back when the request is built.
    Checked(&'a CheckedPackage),
    /// The admitted package of the package route.
    Admitted(std::sync::Arc<AdmittedProviderPackage<'a>>),
}

impl WorkPackage<'_> {
    /// Whether `other` is the same package, so one request carries both.
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Checked(left), Self::Checked(right)) => std::ptr::eq(*left, *right),
            (Self::Admitted(left), Self::Admitted(right)) => std::sync::Arc::ptr_eq(left, right),
            (Self::Checked(_), Self::Admitted(_)) | (Self::Admitted(_), Self::Checked(_)) => false,
        }
    }
}

/// The FSpec FR-331 provider request `analyze` builds for the items it
/// negotiated to one external provider (FR-635 "How a process provider runs
/// an item"). It is a typed mirror of FR-331's `request` member and
/// serializes to exactly that member: the package's v2 bytes as `package`,
/// the caller's `deadline_ms`, and the routed items, each at its zero-based
/// position in this request, with the routed backend among its candidates
/// and `backend` only when the analyze request named one. Beside the wire
/// members it holds the registry snapshot and the negotiated manifest entry
/// within it, the whole FR-462
/// limit set, and each item's claim target: what a linked provider reads to
/// build its query, and what a reported counterexample is replayed at.
pub struct ProviderRequest<'r> {
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    induction: induction::Bindings,
    batch: std::sync::Arc<()>,
    package: PackageBytes<'r>,
    checked: &'r filament_contract_model::CheckedPackageV2,
    authored_induction_handoff: Option<AuthoredInductionHandoff<'r>>,
    graph: &'r WireGraph,
    items: Vec<RequirementItem>,
    targets: Vec<ProviderTarget<'r>>,
    /// Caller's explicit case ceiling for each value item, by local index.
    value_max_cases: BTreeMap<RequestIndex, std::num::NonZeroU64>,
    smt_run: Vec<fsl_replay::SmtRunLimits>,
    /// Original native checker ceilings for selected induction items.
    induction_check: BTreeMap<RequestIndex, fsl_replay::CertificateCheckLimits>,
    manifest: Vec<&'r BackendDescriptor>,
    descriptor: &'r BackendDescriptor,
    limits: ProviderLimits,
    /// The package's dependency closure, each after the dependencies it
    /// imports (FSpec FR-331 `request.dependencies`).
    dependencies: Vec<fsl_replay::HybridProcessDependency>,
    /// The evaluator's execution owner supplied to this analyze request.
    /// External providers may use it for bounded decoding and related work.
    exec: &'r filament_eval::Exec<'r>,
    /// The request wire value, fully projected under the route's bounded
    /// execution context before the provider is called.
    wire: serde_json::Value,
    /// Owns the conservative route storage reservation for `wire` until the
    /// provider returns.
    _wire_storage: filament_exact::StorageLease,
}

impl<'r> ProviderRequest<'r> {
    /// Whether this request authorizes optional independent solver checking
    /// and evidence materialization.
    pub fn evidence_mode(&self) -> fsl_foundation::evidence::EvidenceMode {
        self.evidence_mode
    }

    /// The original strict view and retained handoff bytes, if both were acquired.
    #[implements("FR-621-AC-51")]
    pub(crate) fn authored_induction_handoff(&self) -> Option<AuthoredInductionHandoff<'r>> {
        self.authored_induction_handoff
    }

    /// The exact execution owner used to build this provider request. Its
    /// bounds and storage ledger belong to the caller's analyze route; this
    /// accessor creates no new owner.
    pub fn exec(&self) -> &'r filament_eval::Exec<'r> {
        self.exec
    }

    /// The package's dependency closure by identity with each package's v2
    /// bytes, empty when it imports nothing.
    pub fn dependencies(&self) -> &[fsl_replay::HybridProcessDependency] {
        &self.dependencies
    }

    /// The package's v2 bytes: those of the unit's own S4 emission that the
    /// strict reader admitted back (FR-331 `request.package`).
    pub fn package(&self) -> PackageBytes<'r> {
        self.package
    }

    /// The routed request items, in request order (FR-331 `request.items`),
    /// each at its position in this request; [`Self::targets`] keeps their
    /// order, and `analyze` joins each verdict back to its own item by it.
    pub fn items(&self) -> &[RequirementItem] {
        &self.items
    }

    /// The claim target of each item, in [`Self::items`] order.
    pub fn targets(&self) -> &[ProviderTarget<'r>] {
        &self.targets
    }

    /// The registry snapshot the items were negotiated against: every
    /// registered backend's descriptor, linked and external (FR-331
    /// `manifest`). [`Self::descriptor`] is one of them.
    pub fn manifest(&self) -> &[&'r BackendDescriptor] {
        &self.manifest
    }

    /// The negotiated manifest entry: the descriptor of the backend every
    /// item was negotiated to.
    pub fn descriptor(&self) -> &'r BackendDescriptor {
        self.descriptor
    }

    /// The backend every item was negotiated to.
    pub fn backend(&self) -> &'r BackendId {
        self.descriptor.id()
    }

    /// Report an existing FR-272 tool diagnostic for a supported linked SMT item.
    /// An executable that did not run contributes no execution accounting.
    #[implements("FSpec-FR-331-AC-102")]
    pub fn smt_tool_unavailable(
        &self,
        index: RequestIndex,
        cause: SmtToolUnavailable,
        cross_check: Option<fsl_replay::CrossCheckRun>,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        self.smt_tool_refusal(index, cause, None, cross_check)
    }

    /// Report launch-time loss after an earlier query of this item started
    /// with the checked primary tool. The earlier tool remains in accounting.
    #[implements("FSpec-FR-331-AC-102")]
    pub fn smt_tool_lost_after_queries(
        &self,
        index: RequestIndex,
        prior_tool: crate::analyze::BackendTool,
        cross_check: Option<fsl_replay::CrossCheckRun>,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        if prior_tool.name() != "cvc5" {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        self.smt_tool_refusal(
            index,
            SmtToolUnavailable::ToolLost,
            Some(prior_tool),
            cross_check,
        )
    }

    fn smt_tool_refusal(
        &self,
        index: RequestIndex,
        cause: SmtToolUnavailable,
        prior_tool: Option<crate::analyze::BackendTool>,
        cross_check: Option<fsl_replay::CrossCheckRun>,
    ) -> Result<ProviderAnswer, TemporalSmtAnswerRefusal> {
        let Some(item) = self
            .items
            .get(index.get())
            .filter(|_| self.linked_smt_target(index))
        else {
            return Err(TemporalSmtAnswerRefusal::Association);
        };
        let mut answer = ProviderAnswer::new(index, item.kind(), ProviderVerdict::Unknown)?;
        if let Some(tool) = &prior_tool {
            answer.set_tool(tool.clone())?;
        }
        answer.smt_tool_unavailable = Some(SmtToolRefusal {
            index,
            cause,
            prior_tool,
        });
        answer.cross_check = cross_check;
        Ok(answer)
    }

    fn linked_smt_target(&self, index: RequestIndex) -> bool {
        self.descriptor.origin() == fsl_route::ProviderOrigin::Linked
            && !self.descriptor.obligation_forms().is_empty()
            && matches!(
                self.targets.get(index.get()),
                Some(
                    ProviderTarget::Value(_)
                        | ProviderTarget::Temporal(_)
                        | ProviderTarget::Refinement(_)
                        | ProviderTarget::Hyper(_)
                )
            )
    }

    /// Attribute an actual started Z3 query to this linked provider answer.
    /// Pass the tool version confirmed by both probes for the original
    /// attempt. The accounting member is installed at result admission.
    ///
    /// # Errors
    /// Refuses a nonmatching answer, unsupported provider or non-Z3 tool.
    #[implements("FR-950-AC-7")]
    pub fn attach_smt_cross_check_tool(
        &self,
        index: RequestIndex,
        answer: &mut ProviderAnswer,
        tool: crate::analyze::BackendTool,
    ) -> Result<(), TemporalSmtAnswerRefusal> {
        use fsl_replay::outcome::accounting::AccountingSettlement;

        if self.descriptor.party() != ProviderParty::FirstParty
            || !self.linked_smt_target(index)
            || self.items.get(index.get()).map(RequirementItem::kind) != Some(answer.kind)
            || answer.smt_cross_check_tool.is_some()
            || answer.accounting.cross_check_tool().is_some()
            || fsl_replay::SmtCrossCheckTool::from_name(tool.name()).is_none()
        {
            return Err(TemporalSmtAnswerRefusal::Association);
        }
        answer
            .accounting
            .validate_identity(index, AccountingSettlement::Result)?;
        answer.smt_cross_check_tool = Some(SmtCrossCheckToolAttribution {
            batch: std::sync::Arc::clone(&self.batch),
            index,
            tool,
        });
        Ok(())
    }

    #[implements("FR-950-AC-7")]
    fn admit_smt_cross_check_tool(
        &self,
        index: RequestIndex,
        answer: &mut ProviderAnswer,
    ) -> Result<(), fsl_replay::outcome::accounting::AccountingError> {
        use fsl_replay::outcome::accounting::AccountingError;

        if answer.accounting.cross_check_tool().is_some() {
            return Err(AccountingError::CrossCheckTool);
        }
        if let Some(attribution) = answer.smt_cross_check_tool.take() {
            if attribution.index != index
                || !std::sync::Arc::ptr_eq(&attribution.batch, &self.batch)
            {
                return Err(AccountingError::CrossCheckTool);
            }
            answer.accounting.set_cross_check_tool(attribution.tool)?;
        }
        Ok(())
    }

    /// The caller's FSpec FR-462 limits for this provider.
    pub fn limits(&self) -> ProviderLimits {
        self.limits
    }

    /// The selected item's FR-315 run limits in the existing provider-local
    /// request index space.
    pub fn smt_run_limits(&self, index: RequestIndex) -> Option<fsl_replay::SmtRunLimits> {
        self.smt_run.get(index.get()).copied()
    }

    /// The provider deadline: FR-331 `request.deadline_ms`.
    pub fn deadline_ms(&self) -> u64 {
        self.limits.deadline_ms
    }
}

/// Why an FR-1065 scalar selection could not be derived from one provider request.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarQuerySelectionRefusal {
    /// The request has no item with the requested index.
    #[error("the provider request has no item at that index")]
    MissingItem,
    /// The request repeats the requested index, so its target is ambiguous.
    #[error("the provider request repeats that item index")]
    DuplicateItem,
    /// The indexed item has no paired target entry.
    #[error("the provider request has no target paired with that item")]
    MissingTarget,
    /// The indexed item is not a value-validity target.
    #[error("the provider request item is not a value-validity target")]
    NonValueTarget,
    /// The paired target names a different exact occurrence than the item.
    #[error("the provider request item and target occurrences differ")]
    MismatchedOccurrence,
}

/// The exact provider request, item index, and value target selected together.
///
/// The request borrow prevents a caller from detaching the target from its
/// package bytes, dependencies, manifest, limits, or routed item while an
/// FSL scalar query is prepared and settled.
#[derive(Clone, Copy)]
pub struct ScalarQuerySelection<'s, 'r> {
    request: &'s ProviderRequest<'r>,
    position: usize,
    target: &'s fsl_replay::value_check::ValueTarget<'r>,
}

impl<'s, 'r> ScalarQuerySelection<'s, 'r> {
    /// The selected item in the original request's provider-local order.
    pub fn item(&self) -> &'s RequirementItem {
        &self.request.items[self.position]
    }

    /// The target paired with [`Self::item`] by the original request.
    pub fn target(&self) -> &'s fsl_replay::value_check::ValueTarget<'r> {
        self.target
    }

    /// The exact provider-local request index of the selected item.
    pub fn request_index(&self) -> RequestIndex {
        self.item().index()
    }

    fn case_budget(&self) -> std::num::NonZeroU64 {
        self.request
            .value_max_cases
            .get(&self.request_index())
            .copied()
            .or_else(|| self.request.descriptor().max_cases())
            .unwrap_or(manifest::DEFAULT_MAX_CASES)
    }
}

/// Why the selected scalar query could not be encoded.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarQueryEncodingRefusal {
    /// The original request's projected-node owner refused encoding.
    #[error("output admission refused: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Bounds or storage stopped the preparation of the provider answer.
    #[error("provider answer preparation stopped: {0:?}")]
    Stopped(Stop),
    /// FSL refused the target or expression before creating an executable query.
    #[error(transparent)]
    Encoding(fsl_replay::ScalarSmtEncodingRefusal),
}

/// Which linked invocation the scalar solver handoff represents.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarSmtInvocationRole {
    /// The primary cvc5 run whose result FSL settles.
    Primary,
    /// The optional independent Z3 run on the same bytes.
    Z3,
}

/// An opaque FSL binding between one exact request selection, query, solver
/// role, and nonzero process-attempt identity.
#[derive(Clone)]
pub struct ScalarSmtInvocation<'s, 'r> {
    selection: ScalarQuerySelection<'s, 'r>,
    query: fsl_replay::ScalarSmtQuery,
    attempt: std::num::NonZeroU64,
    role: ScalarSmtInvocationRole,
}

impl ScalarSmtInvocation<'_, '_> {
    /// The exact immutable QF_LIA bytes the process must receive.
    pub fn query_bytes(&self) -> &[u8] {
        self.query.bytes()
    }

    /// The process-attempt identity assigned by the bounded runner.
    pub fn attempt(&self) -> std::num::NonZeroU64 {
        self.attempt
    }

    /// Whether this is the primary query or the independent Z3 check.
    pub fn role(&self) -> ScalarSmtInvocationRole {
        self.role
    }

    /// The original provider-local request item index.
    pub fn request_index(&self) -> RequestIndex {
        self.selection.request_index()
    }

    fn matches(
        &self,
        selection: &ScalarQuerySelection<'_, '_>,
        query: &fsl_replay::ScalarSmtQuery,
    ) -> bool {
        std::ptr::eq(self.selection.request, selection.request)
            && self.selection.position == selection.position
            && std::ptr::eq(self.selection.target, selection.target)
            && self.query.has_same_binding(query)
            && self.query.bytes() == query.bytes()
            && self.query.is_for_target(selection.target())
            && self.query.claim() == selection.item().occurrence()
    }
}

/// Why an invocation could not be bound to its original FSL selection/query.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarSmtAssociationRefusal {
    /// The query's private target facts do not select this request item.
    #[error("scalar query and request selection differ")]
    SelectionMismatch,
}

/// Bind one solver attempt to the exact FSL selection and immutable query.
#[implements("FR-1065-AC-6", "FR-1065-AC-9")]
pub fn scalar_smt_invocation<'s, 'r>(
    selection: &ScalarQuerySelection<'s, 'r>,
    query: &fsl_replay::ScalarSmtQuery,
    attempt: std::num::NonZeroU64,
    role: ScalarSmtInvocationRole,
) -> Result<ScalarSmtInvocation<'s, 'r>, ScalarSmtAssociationRefusal> {
    if !query.is_for_target(selection.target()) || query.claim() != selection.item().occurrence() {
        return Err(ScalarSmtAssociationRefusal::SelectionMismatch);
    }
    Ok(ScalarSmtInvocation {
        selection: *selection,
        query: query.clone(),
        attempt,
        role,
    })
}

/// Read-only view of one completed linked process run, implemented by the
/// Codegen execution type that owns the same-run output buffers.
pub trait ScalarSmtInvocationEvidence {
    /// The FSL invocation binding that was supplied to the bounded runner.
    fn invocation(&self) -> &ScalarSmtInvocation<'_, '_>;
    /// The bounded runner's typed process status.
    fn status(&self) -> fsl_replay::SolverStatus;
    /// The raw response stream from this invocation, when captured.
    fn stdout(&self) -> Option<&[u8]>;
    /// The model captured from this invocation, when requested and available.
    fn model(&self) -> Option<&[u8]>;
    /// The proof captured from this invocation, when requested and available.
    fn proof(&self) -> Option<&[u8]>;
}

/// Why the authenticated scalar result could not be settled.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarSmtSettlementRefusal {
    /// The original query, selected request item, or process attempt changed.
    #[error("scalar solver evidence is not bound to this selection and query")]
    Association,
    /// The same-run process result did not contain a bounded model.
    #[error("scalar sat response has no captured model")]
    MissingModel,
}

/// A completed primary run and its optional distinct Z3 cross-check.
pub trait ScalarSmtExecutionEvidence {
    /// The completed primary run.
    fn primary(&self) -> &dyn ScalarSmtInvocationEvidence;
    /// The optional Z3 run, which must carry the identical query bytes and a
    /// different nonzero attempt identity.
    fn z3(&self) -> Option<&dyn ScalarSmtInvocationEvidence>;
}

/// Why an authentic scalar SMT response could not produce a terminal result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarQueryInconclusiveCause {
    /// A runner result, selection, attempt, or query did not associate.
    Association,
    /// The primary and independently attempted Z3 invocations disagree.
    CrossCheckDisagreement,
    /// The selected solver status does not decide this query.
    Solver(fsl_replay::SolverStatus),
    /// The model was missing, malformed, incomplete, or outside the target domain.
    Model(ScalarSmtModelFailure),
    /// The exact assignment did not reproduce the selected native violation.
    ReplayParity,
    /// An exhaustive native demand check found no assignment reaching the site.
    Vacuous,
    /// A restricted native search established no demand for the site.
    DemandUnestablished,
    /// The native demand check exhausted its value-validity case budget.
    DemandCaseLimit(u64),
    /// Native value evaluation returned an internal fault.
    ReplayFault,
    /// Cancellation stopped preparation or replay.
    Cancelled(filament_exact::CancelCause),
    /// A value, storage or search bound of the route stopped the native
    /// replay; the stop is carried as it is.
    Stopped(fsl_replay_base::outcome::label::Stop),
}

/// The scalar query's first-party terminal and the optional Z3 observation.
#[derive(Debug)]
pub enum ScalarQuerySettlement {
    /// The primary invocation returned unsat; this remains uncertified.
    Proved {
        /// The status of the Z3 cross-check run, when one was supplied.
        z3: Option<fsl_replay::SolverStatus>,
    },
    /// Native replay reproduced the decoded assignment's selected violation.
    Refuted {
        /// The decoded parameter values, in parameter order.
        assignment: Vec<Value>,
        /// Keeps the assignment buffer charged to the execution context.
        assignment_storage: StorageLease,
        /// The status of the Z3 cross-check run, when one was supplied.
        z3: Option<fsl_replay::SolverStatus>,
    },
    /// No proof or refutation is authorized by the captured evidence.
    Inconclusive {
        /// Why the evidence did not settle the query.
        cause: ScalarQueryInconclusiveCause,
        /// The status of the Z3 cross-check run, when one was supplied.
        z3: Option<fsl_replay::SolverStatus>,
    },
}

/// Typed failures from exact bounded model decoding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScalarSmtModelFailure {
    /// The sat invocation did not capture a model.
    MissingModel,
    /// The captured model exceeded the finite byte ceiling.
    TooManyBytes,
    /// The bounded parser exceeded its node or nesting ceiling.
    TooComplex,
    /// An integer numeral exceeded its finite digit ceiling.
    TooManyDigits,
    /// A declared target parameter was absent.
    MissingParameter,
    /// A target parameter was repeated.
    DuplicateParameter,
    /// The model named a parameter not declared by this query.
    UnknownParameter,
    /// A value had the wrong Boolean or Integer sort.
    WrongSort,
    /// An integer value fell outside its declared bounded domain.
    OutOfDomain,
    /// The solver's value form was not an exact Boolean or integer numeral.
    NonIntegralValue,
    /// Caller cancellation stopped bounded model preparation.
    Cancelled,
    /// A bounded integer read stopped on the route's value or storage limits.
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    /// A parser visit observed the caller's bound or cancellation.
    ExecutionStopped(Stop),
}

/// Authenticate one completed primary invocation and its optional Z3 run
/// before interpreting any captured model, proof, or raw solver output.
#[implements("FR-1065-AC-5", "FR-1065-AC-6", "FR-1065-AC-8", "FR-1065-AC-9")]
#[implements("FR-1065-AC-10")]
pub fn settle_scalar_smt_query(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    evidence: &dyn ScalarSmtExecutionEvidence,
    exec: &mut EvalContext<'_>,
) -> Result<ScalarQuerySettlement, Stop> {
    let cancel = exec.bounds().cancel();
    let primary = evidence.primary();
    let z3 = evidence.z3();

    // Do not read model/stdout/proof bytes until every invocation has been
    // checked against this original request, query, role, and attempt.
    let primary_invocation = primary.invocation();
    let primary_bound = primary_invocation.matches(selection, query)
        && primary_invocation.role() == ScalarSmtInvocationRole::Primary;
    let z3_bound = z3.is_none_or(|run| {
        let invocation = run.invocation();
        invocation.matches(selection, query)
            && invocation.role() == ScalarSmtInvocationRole::Z3
            && invocation.attempt() != primary_invocation.attempt()
    });
    if !primary_bound || !z3_bound {
        return Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::Association,
            z3: None,
        });
    }
    let z3_status = z3.map(|run| run.status());
    if let Some(cause) = cancel.cause() {
        return Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::Cancelled(cause),
            z3: z3_status,
        });
    }

    match primary.status() {
        fsl_replay::SolverStatus::Unsat => {
            settle_scalar_smt_unsat(selection, query, z3_status, exec)
        }
        fsl_replay::SolverStatus::Sat => {
            // Model decoding and native replay are performed only after the
            // authenticated attempt association above. The result remains
            // inconclusive until exact decoding and replay succeed.
            let Some(model) = primary.model() else {
                return Ok(ScalarQuerySettlement::Inconclusive {
                    cause: ScalarQueryInconclusiveCause::Model(ScalarSmtModelFailure::MissingModel),
                    z3: z3_status,
                });
            };
            let (assignment, assignment_storage) =
                match decode_scalar_model(selection, query, model, exec)? {
                    Ok(assignment) => assignment,
                    Err(failure) => {
                        if matches!(&failure, ScalarSmtModelFailure::Cancelled) {
                            return Ok(ScalarQuerySettlement::Inconclusive {
                                cause: ScalarQueryInconclusiveCause::Cancelled(
                                    cancel
                                        .cause()
                                        .unwrap_or(filament_exact::CancelCause::Requested),
                                ),
                                z3: z3_status,
                            });
                        }
                        if let ScalarSmtModelFailure::Stopped(stop) = &failure {
                            return Ok(ScalarQuerySettlement::Inconclusive {
                                cause: ScalarQueryInconclusiveCause::Stopped(
                                    fsl_replay_base::outcome::label::Stop::Stopped(stop.clone()),
                                ),
                                z3: z3_status,
                            });
                        }
                        return Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::Model(failure),
                            z3: z3_status,
                        });
                    }
                };
            if let Some(cause) = cancel.cause() {
                return Ok(ScalarQuerySettlement::Inconclusive {
                    cause: ScalarQueryInconclusiveCause::Cancelled(cause),
                    z3: z3_status,
                });
            }
            match selection.target().evaluate(&assignment, exec) {
                Ok(fsl_replay::value_check::ValueCheckVerdict::Violated(violation)) => {
                    match selection.target().replay(&assignment, &violation, exec) {
                        Ok(Ok(Some(_))) => Ok(ScalarQuerySettlement::Refuted {
                            assignment,
                            assignment_storage,
                            z3: z3_status,
                        }),
                        Ok(Ok(None)) => Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::ReplayParity,
                            z3: z3_status,
                        }),
                        Ok(Err(stop)) => Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::Stopped(stop),
                            z3: z3_status,
                        }),
                        Err(_) => Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::ReplayFault,
                            z3: z3_status,
                        }),
                    }
                }
                Ok(fsl_replay::value_check::ValueCheckVerdict::Stopped(stop)) => {
                    Ok(ScalarQuerySettlement::Inconclusive {
                        cause: ScalarQueryInconclusiveCause::Stopped(stop),
                        z3: z3_status,
                    })
                }
                Ok(_) => Ok(ScalarQuerySettlement::Inconclusive {
                    cause: ScalarQueryInconclusiveCause::ReplayParity,
                    z3: z3_status,
                }),
                Err(_) => Ok(ScalarQuerySettlement::Inconclusive {
                    cause: ScalarQueryInconclusiveCause::ReplayFault,
                    z3: z3_status,
                }),
            }
        }
        status => Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::Solver(status),
            z3: z3_status,
        }),
    }
}

#[implements("FR-1065-AC-10", "FSpec-FR-483-AC-2", "FSpec-FR-483-AC-4")]
fn settle_scalar_smt_unsat(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    z3: Option<fsl_replay::SolverStatus>,
    exec: &mut EvalContext<'_>,
) -> Result<ScalarQuerySettlement, Stop> {
    use crate::value_check::{ValueOutcome, ValueRefusal};

    if query.operation() == fsl_replay::ScalarSmtOperation::IntegerSetUniversal {
        return settle_universal_smt_unsat(selection, query, z3, exec);
    }
    let demand = crate::value_check::check_proved_value_target(
        selection.target(),
        selection.case_budget(),
        &query.demand_boundaries(selection.target()),
        exec,
    );
    if let Some(source) = exec.bounds().cancel().cause() {
        return Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::Cancelled(source),
            z3,
        });
    }
    let cause = match demand {
        Ok(ValueOutcome::Proved { .. }) => return Ok(ScalarQuerySettlement::Proved { z3 }),
        Ok(ValueOutcome::Vacuous) => ScalarQueryInconclusiveCause::Vacuous,
        Ok(ValueOutcome::Undecided) | Err(ValueRefusal::RequiresBound) => {
            ScalarQueryInconclusiveCause::DemandUnestablished
        }
        Ok(ValueOutcome::MaxCases(limit)) => ScalarQueryInconclusiveCause::DemandCaseLimit(limit),
        Ok(ValueOutcome::Stopped(stop)) => ScalarQueryInconclusiveCause::Stopped(stop),
        Err(ValueRefusal::KernelStop(stop)) => return Err(stop),
        Err(ValueRefusal::Fault(_)) => ScalarQueryInconclusiveCause::ReplayFault,
        Ok(_) | Err(ValueRefusal::Unsupported(..)) => ScalarQueryInconclusiveCause::ReplayParity,
    };
    Ok(ScalarQuerySettlement::Inconclusive { cause, z3 })
}

#[implements("FR-1065-AC-11")]
fn settle_universal_smt_unsat(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    z3: Option<fsl_replay::SolverStatus>,
    exec: &mut EvalContext<'_>,
) -> Result<ScalarQuerySettlement, Stop> {
    use fsl_replay::value_check::ValueCheckVerdict;

    let target = selection.target();
    let demand = query.singleton_demand(target, exec)?;
    let Some(singleton) = demand else {
        return Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::DemandUnestablished,
            z3,
        });
    };
    let limit = selection.case_budget().get();
    let verdict = target.evaluate_with_case_budget(&[singleton], exec, limit);
    if let Some(source) = exec.bounds().cancel().cause() {
        return Ok(ScalarQuerySettlement::Inconclusive {
            cause: ScalarQueryInconclusiveCause::Cancelled(source),
            z3,
        });
    }
    let cause = match verdict {
        Ok((ValueCheckVerdict::Holds, _)) => return Ok(ScalarQuerySettlement::Proved { z3 }),
        Ok((ValueCheckVerdict::CaseLimit, _)) => {
            ScalarQueryInconclusiveCause::DemandCaseLimit(limit)
        }
        Ok((ValueCheckVerdict::Stopped(stop), _)) => ScalarQueryInconclusiveCause::Stopped(stop),
        Ok((ValueCheckVerdict::Violated(_), _)) => ScalarQueryInconclusiveCause::ReplayParity,
        Ok(_) => ScalarQueryInconclusiveCause::DemandUnestablished,
        Err(_) => ScalarQueryInconclusiveCause::ReplayFault,
    };
    Ok(ScalarQuerySettlement::Inconclusive { cause, z3 })
}

/// Settle authenticated scalar evidence directly into the existing provider
/// answer type. Codegen supplies only its private completed-run evidence.
#[implements("FR-1065-AC-5", "FR-1065-AC-6", "FR-1065-AC-8", "FR-1065-AC-9")]
pub fn settle_scalar_smt_provider_answer(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    evidence: &dyn ScalarSmtExecutionEvidence,
    exec: &mut EvalContext<'_>,
) -> Result<ProviderAnswer, Stop> {
    let settled = settle_scalar_smt_query(selection, query, evidence, exec)?;
    let (verdict, assignment_storage, inconclusive, z3_status) = match settled {
        ScalarQuerySettlement::Proved { z3 } => (ProviderVerdict::Proved, None, None, z3),
        ScalarQuerySettlement::Refuted {
            assignment,
            assignment_storage,
            z3,
        } => (
            ProviderVerdict::Refuted {
                counterexample: assignment,
            },
            Some(assignment_storage),
            None,
            z3,
        ),
        ScalarQuerySettlement::Inconclusive { cause, z3 } => {
            let ordinary_unknown = matches!(
                &cause,
                ScalarQueryInconclusiveCause::Solver(fsl_replay::SolverStatus::Unknown)
            );
            (
                ProviderVerdict::Unknown,
                None,
                (!ordinary_unknown).then_some(cause),
                z3,
            )
        }
    };
    let storage = exec
        .builder()
        .reserve((std::mem::size_of::<ProviderAnswer>() + "z3".len()) as u64)?;
    // This index is copied from an already admitted ProviderRequest item, so
    // constructing its existing accounting record cannot fail its index check.
    let mut answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        verdict,
    )
    .expect("the selected provider request index admits an accounting record")
    .with_storage(storage, assignment_storage);
    if let Some(cause) = inconclusive {
        answer = answer.with_plugin_input(ProviderPluginInput::ScalarSmtInconclusive(cause));
    }
    if evidence.z3().is_none() || z3_status == Some(fsl_replay::SolverStatus::MissingTool) {
        answer = answer.with_cross_check(fsl_replay::CrossCheckRun::Absent {
            tool: "z3".to_owned(),
        });
    } else {
        let z3_status = z3_status.expect("a captured Z3 execution has a typed status");
        let verdict = match z3_status {
            fsl_replay::SolverStatus::Unsat => fsl_replay::CrossCheckVerdict::Proved,
            fsl_replay::SolverStatus::Sat => fsl_replay::CrossCheckVerdict::Refuted,
            _ => fsl_replay::CrossCheckVerdict::Inconclusive,
        };
        answer = answer.with_cross_check(fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict,
        }));
    }
    Ok(answer)
}

/// Convert an FSL encoding refusal into the existing typed provider terminal.
/// Funding failures keep their original owner error; semantic out-of-fragment
/// refusal remains an FSL unsupported result.
#[implements("FR-1065-AC-1", "FR-1065-AC-2", "FR-1065-AC-4", "FR-1065-AC-9")]
pub fn scalar_smt_encoding_refusal_answer(
    selection: &ScalarQuerySelection<'_, '_>,
    refusal: ScalarQueryEncodingRefusal,
    exec: &EvalContext<'_>,
) -> Result<ProviderAnswer, ScalarQueryEncodingRefusal> {
    let unsupported = match refusal {
        ScalarQueryEncodingRefusal::OutputAdmission(_) | ScalarQueryEncodingRefusal::Stopped(_) => {
            return Err(refusal);
        }
        ScalarQueryEncodingRefusal::Encoding(
            fsl_replay::ScalarSmtEncodingRefusal::Unsupported(_),
        ) => true,
        ScalarQueryEncodingRefusal::Encoding(_) => false,
    };
    let bytes = std::mem::size_of::<ProviderAnswer>()
        + usize::from(unsupported) * std::mem::size_of::<fsl_replay::TerminalValue>();
    let storage = exec
        .builder()
        .reserve(bytes as u64)
        .map_err(ScalarQueryEncodingRefusal::Stopped)?;
    let answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the selected provider request index admits an accounting record")
    .with_storage(storage, None);
    let answer = if unsupported {
        answer.with_plugin_input(ProviderPluginInput::Terminal {
            value: Box::new(fsl_replay::TerminalValue::Unsupported(
                fsl_replay::UnavailabilityCause::ValueCheck {
                    form: fsl_replay::value_check::ClaimForm::ScalarOperation,
                    reason: fsl_replay::ValueCheckUnsupported::EvaluationRefused,
                },
            )),
            diagnostic: None,
        })
    } else {
        answer
    };
    Ok(answer)
}

/// Convert an invalid provider-local item/target pairing into FSL's existing
/// `invalid-request` terminal before any query or solver process exists.
#[implements("FR-1065-AC-6", "FR-1065-AC-9")]
pub fn scalar_query_selection_refusal_answer(
    request_index: RequestIndex,
    refusal: ScalarQuerySelectionRefusal,
    exec: &EvalContext<'_>,
) -> Result<ProviderAnswer, Stop> {
    let message = "scalar query selection does not match the original provider item";
    let bytes = std::mem::size_of::<ProviderAnswer>()
        + std::mem::size_of::<fsl_replay::TerminalValue>()
        + std::mem::size_of::<fsl_replay::OutcomeDiagnostic>()
        + message.len()
        + "invalid-input".len()
        + Code::InvalidRequest.as_str().len();
    let storage = exec.builder().reserve(bytes as u64)?;
    let _ = refusal;
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some("invalid-input"),
        fsl_foundation::diagnostic::Code::InvalidRequest.as_str(),
        None,
        message,
    );
    let answer = ProviderAnswer::new(
        request_index,
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the existing provider request index admits an accounting record")
    .with_storage(storage, None)
    .with_plugin_input(ProviderPluginInput::Terminal {
        value: Box::new(fsl_replay::TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(fsl_foundation::diagnostic::Code::InvalidRequest),
        }),
        diagnostic: Some(Box::new(diagnostic)),
    });
    Ok(answer)
}

/// Convert failure to bind the encoded query back to its FSL selection into
/// the existing invalid-request result without interpreting solver evidence.
#[implements("FR-1065-AC-6", "FR-1065-AC-9")]
pub fn scalar_smt_association_refusal_answer(
    request_index: RequestIndex,
    refusal: ScalarSmtAssociationRefusal,
    exec: &EvalContext<'_>,
) -> Result<ProviderAnswer, Stop> {
    let message = "scalar query binding does not match the original request selection";
    let bytes = std::mem::size_of::<ProviderAnswer>()
        + std::mem::size_of::<fsl_replay::TerminalValue>()
        + std::mem::size_of::<fsl_replay::OutcomeDiagnostic>()
        + message.len()
        + "invalid-input".len()
        + Code::InvalidRequest.as_str().len();
    let storage = exec.builder().reserve(bytes as u64)?;
    let _ = refusal;
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some("invalid-input"),
        Code::InvalidRequest.as_str(),
        None,
        message,
    );
    let answer = ProviderAnswer::new(
        request_index,
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the existing provider request index admits an accounting record")
    .with_storage(storage, None)
    .with_plugin_input(ProviderPluginInput::Terminal {
        value: Box::new(fsl_replay::TerminalValue::Declined {
            cause: ProofRefusalCause::InvalidInput,
            code: DeclineCode::Fsl(Code::InvalidRequest),
        }),
        diagnostic: Some(Box::new(diagnostic)),
    });
    Ok(answer)
}

/// Represent bounded process-attempt exhaustion with the existing solver
/// inconclusive answer; no fabricated attempt token or evidence is created.
#[implements("FR-1065-AC-6", "FR-1065-AC-9")]
pub fn scalar_smt_attempt_unavailable_answer(
    selection: &ScalarQuerySelection<'_, '_>,
    exec: &EvalContext<'_>,
) -> Result<ProviderAnswer, Stop> {
    let storage = exec
        .builder()
        .reserve(std::mem::size_of::<ProviderAnswer>() as u64)?;
    let answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the selected provider request index admits an accounting record")
    .with_storage(storage, None);
    Ok(answer)
}

const SCALAR_MODEL_MAX_BYTES: usize = 1 << 20;
const SCALAR_MODEL_MAX_NODES: usize = 1 << 16;
const SCALAR_MODEL_MAX_DEPTH: usize = 64;
const SCALAR_MODEL_MAX_DIGITS: usize = 4096;

enum ScalarSexp<'a> {
    Atom(&'a str),
    List(Vec<ScalarSexp<'a>>),
}

fn decode_scalar_model(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    bytes: &[u8],
    exec: &EvalContext<'_>,
) -> Result<Result<(Vec<Value>, StorageLease), ScalarSmtModelFailure>, Stop> {
    let target = selection.target();
    let singleton = query.operation() == fsl_replay::ScalarSmtOperation::IntegerSetUniversal;
    let shape = if singleton {
        ModelShape::SetElement
    } else {
        ModelShape::Parameters
    };
    let (mut assignment, storage) =
        match decode_parameter_model(target.parameters(), bytes, shape, exec)? {
            Ok(found) => found,
            Err(failure) => return Ok(Err(failure)),
        };
    if singleton {
        let Some(element) = assignment.pop() else {
            return Ok(Err(ScalarSmtModelFailure::MissingParameter));
        };
        let Some(value) = query.singleton_witness(target, element, exec)? else {
            return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
        };
        assignment.push(value);
    }
    if !target.admits(&assignment) {
        return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
    }
    Ok(Ok((assignment, storage)))
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum ModelShape {
    Parameters,
    ExactIntegers,
    SetElement,
}

fn read_smt_model<'a>(
    bytes: &'a [u8],
    exec: &EvalContext<'_>,
) -> Result<Result<(Vec<ScalarSexp<'a>>, StorageLease), ScalarSmtModelFailure>, Stop> {
    if bytes.len() > SCALAR_MODEL_MAX_BYTES {
        return Ok(Err(ScalarSmtModelFailure::TooManyBytes));
    }
    exec.bounds().poll()?;
    let Some(node_bound) = bytes
        .len()
        .checked_add(1)
        .filter(|n| *n <= SCALAR_MODEL_MAX_NODES)
    else {
        return Ok(Err(ScalarSmtModelFailure::TooComplex));
    };
    let tree_bytes = node_bound.saturating_mul(std::mem::size_of::<ScalarSexp<'_>>() * 3);
    let tree_storage = exec.builder().reserve(tree_bytes as u64)?;
    let text = match std::str::from_utf8(bytes) {
        Ok(text) => text,
        Err(_) => return Ok(Err(ScalarSmtModelFailure::NonIntegralValue)),
    };
    let model_text = match text.trim_start().strip_prefix("sat") {
        Some(rest) => rest.trim_start(),
        None => text.trim_start(),
    };
    if model_text.is_empty() {
        return Ok(Err(ScalarSmtModelFailure::MissingModel));
    }
    let mut parser = ScalarSexpParser {
        text: model_text,
        offset: 0,
        nodes: 0,
        bounds: exec.bounds(),
    };
    let root = match parser.parse(0) {
        Ok(Some(root)) if parser.skip_space()? == model_text.len() => root,
        Ok(_) => return Ok(Err(ScalarSmtModelFailure::TooComplex)),
        Err(ScalarSmtModelFailure::ExecutionStopped(stop)) => return Err(stop),
        Err(failure) => return Ok(Err(failure)),
    };
    let ScalarSexp::List(mut entries) = root else {
        return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
    };
    if matches!(entries.first(), Some(ScalarSexp::Atom("model"))) {
        entries.remove(0);
    }
    Ok(Ok((entries, tree_storage)))
}

fn model_definition<'a, 'r>(
    entry: &'r ScalarSexp<'a>,
) -> Option<(&'a str, Option<&'a str>, &'r ScalarSexp<'a>)> {
    let ScalarSexp::List(pair) = entry else {
        return None;
    };
    match pair.as_slice() {
        [ScalarSexp::Atom(name), value] => Some((*name, None, value)),
        [ScalarSexp::Atom("define-fun"), ScalarSexp::Atom(name), ScalarSexp::List(args), ScalarSexp::Atom(sort), value]
            if args.is_empty() && matches!(*sort, "Int" | "Bool" | "Real") =>
        {
            Some((*name, Some(*sort), value))
        }
        _ => None,
    }
}

fn decode_parameter_model(
    parameters: &[fsl_replay::value_check::TargetParameter],
    bytes: &[u8],
    shape: ModelShape,
    exec: &EvalContext<'_>,
) -> Result<Result<(Vec<Value>, StorageLease), ScalarSmtModelFailure>, Stop> {
    let (entries, _tree_storage) = match read_smt_model(bytes, exec)? {
        Ok(model) => model,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let assignment_bytes = parameters
        .len()
        .saturating_mul(std::mem::size_of::<Value>());
    let assignment_storage = exec.builder().reserve(assignment_bytes as u64)?;
    let _seen_storage = exec.builder().reserve(parameters.len() as u64)?;
    let mut assignment = Vec::with_capacity(parameters.len());
    let mut seen = vec![false; parameters.len()];
    for entry in &entries {
        exec.bounds().poll()?;
        let Some((name, sort, value_sexp)) = model_definition(entry) else {
            return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
        };
        let Some(index) = name.strip_prefix('p').and_then(|n| n.parse::<usize>().ok()) else {
            return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
        };
        if index >= parameters.len() {
            return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
        }
        if shape != ModelShape::Parameters {
            if name != format!("p{index}") {
                return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
            }
            if sort.is_some_and(|sort| sort != "Int") {
                return Ok(Err(ScalarSmtModelFailure::WrongSort));
            }
        }
        if seen[index] {
            return Ok(Err(ScalarSmtModelFailure::DuplicateParameter));
        }
        let value = match parse_scalar_value(value_sexp, SCALAR_MODEL_MAX_DIGITS, exec)? {
            Ok(value) => value,
            Err(failure) => return Ok(Err(failure)),
        };
        use fsl_replay::value_check::ParameterDomain;
        match (shape, parameters[index].domain(), &value) {
            (ModelShape::SetElement, _, Value::Integer(_))
            | (ModelShape::Parameters, ParameterDomain::Boolean, Value::Boolean(_))
            | (
                _,
                ParameterDomain::Unbounded | ParameterDomain::Integers(Some(_)),
                Value::Integer(_),
            ) => {}
            (_, ParameterDomain::Integers(None), _) => {
                return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
            }
            _ => return Ok(Err(ScalarSmtModelFailure::WrongSort)),
        }
        seen[index] = true;
        if assignment.len() <= index {
            assignment.resize_with(index + 1, || Value::Boolean(false));
        }
        assignment[index] = value;
    }
    if seen.iter().any(|present| !present) {
        return Ok(Err(ScalarSmtModelFailure::MissingParameter));
    }
    Ok(Ok((assignment, assignment_storage)))
}

fn parse_scalar_value(
    sexp: &ScalarSexp<'_>,
    digit_limit: usize,
    exec: &EvalContext<'_>,
) -> Result<Result<Value, ScalarSmtModelFailure>, Stop> {
    match sexp {
        ScalarSexp::Atom("true") => Ok(Ok(Value::Boolean(true))),
        ScalarSexp::Atom("false") => Ok(Ok(Value::Boolean(false))),
        ScalarSexp::Atom(number) => parse_scalar_integer(number, false, digit_limit, exec),
        ScalarSexp::List(parts)
            if parts.len() == 2 && matches!(&parts[0], ScalarSexp::Atom("-")) =>
        {
            let ScalarSexp::Atom(number) = &parts[1] else {
                return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
            };
            parse_scalar_integer(number, true, digit_limit, exec)
        }
        _ => Ok(Err(ScalarSmtModelFailure::NonIntegralValue)),
    }
}

fn parse_scalar_integer(
    spelling: &str,
    negative: bool,
    digit_limit: usize,
    exec: &EvalContext<'_>,
) -> Result<Result<Value, ScalarSmtModelFailure>, Stop> {
    if spelling.len() > digit_limit {
        return Ok(Err(ScalarSmtModelFailure::TooManyDigits));
    }
    let digits = spelling.strip_prefix('+').unwrap_or(spelling);
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
    }
    if digits.len() > 1 && digits.starts_with('0') {
        return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
    }
    let value = if negative {
        let _spelling_storage = exec.builder().reserve((digits.len() + 1) as u64)?;
        let spelling = format!("-{digits}");
        filament_exact::Integer::parse_canonical(&spelling, exec.bounds(), exec.builder())?
    } else {
        filament_exact::Integer::parse_canonical(digits, exec.bounds(), exec.builder())?
    };
    Ok(Ok(Value::Integer(value)))
}

struct ScalarSexpParser<'a, 'c> {
    text: &'a str,
    offset: usize,
    nodes: usize,
    bounds: &'c Bounds,
}

impl<'a, 'c> ScalarSexpParser<'a, 'c> {
    fn skip_space(&mut self) -> Result<usize, Stop> {
        while self.offset < self.text.len()
            && self.text.as_bytes()[self.offset].is_ascii_whitespace()
        {
            self.bounds.poll()?;
            self.offset += 1;
        }
        Ok(self.offset)
    }

    fn parse(&mut self, depth: usize) -> Result<Option<ScalarSexp<'a>>, ScalarSmtModelFailure> {
        self.bounds
            .poll()
            .map_err(ScalarSmtModelFailure::ExecutionStopped)?;
        self.skip_space()
            .map_err(ScalarSmtModelFailure::ExecutionStopped)?;
        if self.offset == self.text.len() {
            return Ok(None);
        }
        if depth > SCALAR_MODEL_MAX_DEPTH || self.nodes >= SCALAR_MODEL_MAX_NODES {
            return Err(ScalarSmtModelFailure::TooComplex);
        }
        self.nodes += 1;
        if self.text.as_bytes()[self.offset] == b'(' {
            self.offset += 1;
            let mut children = Vec::new();
            loop {
                self.skip_space()
                    .map_err(ScalarSmtModelFailure::ExecutionStopped)?;
                if self.offset >= self.text.len() {
                    return Err(ScalarSmtModelFailure::TooComplex);
                }
                if self.text.as_bytes()[self.offset] == b')' {
                    self.offset += 1;
                    return Ok(Some(ScalarSexp::List(children)));
                }
                children.push(
                    self.parse(depth + 1)?
                        .ok_or(ScalarSmtModelFailure::TooComplex)?,
                );
            }
        }
        let start = self.offset;
        if self.text.as_bytes()[start] == b'|' {
            self.offset += 1;
            while self.offset < self.text.len() {
                self.bounds
                    .poll()
                    .map_err(ScalarSmtModelFailure::ExecutionStopped)?;
                self.offset += 1;
                if self.text.as_bytes()[self.offset - 1] == b'|' {
                    return Ok(Some(ScalarSexp::Atom(&self.text[start..self.offset])));
                }
            }
            return Err(ScalarSmtModelFailure::TooComplex);
        }
        while self.offset < self.text.len()
            && !self.text.as_bytes()[self.offset].is_ascii_whitespace()
            && !matches!(self.text.as_bytes()[self.offset], b'(' | b')')
        {
            self.bounds
                .poll()
                .map_err(ScalarSmtModelFailure::ExecutionStopped)?;
            self.offset += 1;
        }
        if start == self.offset {
            return Err(ScalarSmtModelFailure::TooComplex);
        }
        Ok(Some(ScalarSexp::Atom(&self.text[start..self.offset])))
    }
}

/// Encode the FSL-authenticated scalar selection with the original request's
/// shared output owner. The returned query is immutable and keeps its target
/// binding private.
#[implements("FR-1065-AC-1", "FR-1065-AC-4", "FR-1065-AC-9")]
pub fn encode_scalar_smt_query(
    selection: &ScalarQuerySelection<'_, '_>,
    limits: &fsl_replay::SmtEncodingLimits,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    exec: &EvalContext<'_>,
) -> Result<fsl_replay::ScalarSmtQuery, ScalarQueryEncodingRefusal> {
    fsl_replay::encode_scalar_smt_query(selection.target(), limits, output_admission, exec).map_err(
        |failure| match failure {
            fsl_replay::ScalarSmtEncodingRefusal::OutputAdmission(failure) => {
                ScalarQueryEncodingRefusal::OutputAdmission(failure)
            }
            fsl_replay::ScalarSmtEncodingRefusal::Stopped(stop) => {
                ScalarQueryEncodingRefusal::Stopped(stop)
            }
            failure => ScalarQueryEncodingRefusal::Encoding(failure),
        },
    )
}

/// The typed claim target paired with an FR-331 provider request item.
pub enum ProviderTarget<'r> {
    /// A composition: its derived premise slot keys travel with the item
    /// (FSpec FR-348-AC-3). There is nothing to replay for it.
    Composition(&'r CompositionTarget),
    /// A value-validity target whose counterexample is replayed by the value
    /// evaluator.
    Value(&'r ValueTarget<'r>),
    /// An operation-contract claim selected by FR-485.
    Contract(&'r fsl_replay::contract_check::ContractClaim),
    /// An authored temporal formula over its already selected model subject.
    Temporal(&'r TemporalSmtSelection<'r>),
    /// A checked model refinement with its concrete and abstract subjects.
    Refinement(&'r RefinementSmtSelection<'r>),
    /// A checked universal two-run item over the exact selected subjects.
    Hyper(&'r HyperSmtSelection<'r>),
}

impl ProviderTarget<'_> {
    fn temporal_projection(&self) -> Option<&temporal::TemporalProviderItem<'_>> {
        match self {
            Self::Temporal(selected) => Some(selected.projection()),
            Self::Refinement(selected) => Some(selected.projection()),
            Self::Hyper(selected) => Some(selected.projection()),
            _ => None,
        }
    }
}

/// The members of a `composition` provider item beside its claim (FSpec
/// FR-331 `premises`): the derived premise slots, each `{role, key}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositionTarget {
    claim: OccurrenceKey,
    premises: Vec<serde_json::Value>,
    assumptions: Vec<Vec<usize>>,
    components: fsl_semantics::check::ComponentPackages,
}

impl CompositionTarget {
    /// The composition at `claim` over the derived `premises` and the
    /// derived `assumptions` beside them, whose slots' node ids index the
    /// graphs `components` names.
    pub fn new(
        claim: OccurrenceKey,
        premises: Vec<serde_json::Value>,
        assumptions: Vec<Vec<usize>>,
        components: fsl_semantics::check::ComponentPackages,
    ) -> Self {
        Self {
            claim,
            premises,
            assumptions,
            components,
        }
    }

    /// The derived `assumptions`: one array per `component-guarantee` entry
    /// of the premises, in order, of the premise indices of the peer entries
    /// it assumes.
    pub fn assumptions(&self) -> &[Vec<usize>] {
        &self.assumptions
    }

    /// The packages whose graphs the ids of the premise slots index.
    pub fn components(&self) -> &fsl_semantics::check::ComponentPackages {
        &self.components
    }

    /// The composition's claim occurrence.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    /// The derived premise slots, each `{role, key}`.
    pub fn premises(&self) -> &[serde_json::Value] {
        &self.premises
    }
}

impl ProviderTarget<'_> {
    /// The exact occurrence named by the paired provider request item.
    pub fn claim(&self) -> &OccurrenceKey {
        match self {
            Self::Value(target) => target.claim(),
            Self::Contract(target) => target.claim(),
            Self::Composition(target) => target.claim(),
            Self::Temporal(target) => target.claim(),
            Self::Refinement(target) => &target.projection().item.claim,
            Self::Hyper(target) => &target.projection().item.claim,
        }
    }
}

impl serde::Serialize for ProviderRequest<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.wire.serialize(serializer)
    }
}

/// `node`'s FR-331 `NodeId`: the document-held id the package's bytes,
/// whose node graph is `graph`, give it, each operand an index segment.
fn node_wire(graph: &WireGraph, node: &NodeKey) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    graph
        .wire_value(node)
        .map_err(|error| serde_json::Error::custom(error.to_string()))
}

/// `key`'s FR-331 `DomainKey`.
fn domain_key_wire(
    graph: &WireGraph,
    key: &DomainKey,
) -> Result<serde_json::Value, serde_json::Error> {
    domain_key_wire_with(key, &|node| node_wire(graph, node))
}

#[implements("FSpec-FR-491-AC-11")]
fn domain_key_wire_with(
    key: &DomainKey,
    node: &impl Fn(&NodeKey) -> Result<serde_json::Value, serde_json::Error>,
) -> Result<serde_json::Value, serde_json::Error> {
    Ok(match key {
        DomainKey::Node { node: key, path } => {
            serde_json::json!({"type": "node", "node": node(key)?, "path": path})
        }
        DomainKey::Population {
            member_type,
            ordinal,
        } => serde_json::json!({
            "type": "population",
            "member_type": node(member_type)?,
            "ordinal": ordinal,
        }),
    })
}

/// Encode the original unbounded domains, using the route's node identity form.
#[implements("FSpec-FR-491-AC-11")]
pub(crate) fn unbounded_extent_wire<'a>(
    domains: impl IntoIterator<Item = (&'a DomainKey, DomainKind)>,
    finite_bound_available: bool,
    node: impl Fn(&NodeKey) -> Result<serde_json::Value, serde_json::Error>,
) -> Result<serde_json::Value, serde_json::Error> {
    let domains = domains
        .into_iter()
        .map(|(key, kind)| {
            Ok(serde_json::json!({
                "domain": domain_key_wire_with(key, &node)?,
                "kind": kind.to_wire(),
            }))
        })
        .collect::<Result<Vec<_>, serde_json::Error>>()?;
    Ok(serde_json::json!({
        "classification": "unbounded",
        "domains": domains,
        "finite_bound_available": finite_bound_available,
    }))
}

/// `bound`'s FR-331 `ProofBound`.
fn proof_bound_wire(
    graph: &WireGraph,
    bound: &ProofBound,
    text: fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<serde_json::Value, ProviderWireError> {
    let finite = match bound.bound() {
        FiniteBound::Cardinality { maximum } => {
            serde_json::json!({"type": "cardinality", "maximum": maximum})
        }
        FiniteBound::IntegerRange(interval) => serde_json::json!({
            "type": "integer-range",
            "lower": text
                .integer_text(interval.lower())
                .map_err(ProviderWireError::Stop)?,
            "upper": text
                .integer_text(interval.upper())
                .map_err(ProviderWireError::Stop)?,
        }),
        FiniteBound::Depth { maximum } => {
            serde_json::json!({"type": "depth", "maximum": maximum.get()})
        }
        FiniteBound::Variants { .. } => {
            return Err(ProviderWireError::Wire);
        }
    };
    Ok(serde_json::json!({
        "domain": domain_key_wire(graph, bound.domain())?,
        "kind": bound.kind().map(DomainKind::to_wire),
        "bound": finite,
    }))
}

#[derive(Debug)]
enum ProviderWireError {
    Stop(filament_exact::Stop),
    Graph,
    Wire,
}

fn provider_capacity_stop() -> filament_exact::Stop {
    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Unrepresentable,
    })
}

fn provider_wire_storage_bound(
    package: PackageBytes<'_>,
    dependencies: &[fsl_replay::HybridProcessDependency],
    items: &[RequirementItem],
    projected_rows: usize,
    bounds: &filament_exact::Bounds,
) -> Result<u64, filament_exact::Stop> {
    fn add(total: &mut u64, amount: u64) -> Result<(), filament_exact::Stop> {
        *total = total
            .checked_add(amount)
            .ok_or_else(provider_capacity_stop)?;
        Ok(())
    }
    fn scaled(bytes: usize, numerator: u64) -> Result<u64, filament_exact::Stop> {
        u64::try_from(bytes)
            .map_err(|_| provider_capacity_stop())?
            .checked_mul(numerator)
            .ok_or_else(provider_capacity_stop)
    }

    // One node id as the request writes it: the package name, escaped, and
    // its path, with the sizing `WireGraph::wire_value_bounded` uses.
    fn node_id(node: &NodeKey) -> Result<u64, filament_exact::Stop> {
        let mut total = scaled(node.package().len(), 6)?;
        add(&mut total, scaled(node.view().path().count(), 64)?)?;
        add(&mut total, 128)?;
        Ok(total)
    }
    let mut total = scaled(package.bytes().len(), 2)?;
    add(&mut total, 256)?;
    for dependency in dependencies {
        // Base64 grows by at most 4/3; factor 2 also covers the JSON string
        // and temporary encoding storage. Identity escaping can grow sixfold.
        add(&mut total, scaled(dependency.package.len(), 2)?)?;
        add(&mut total, scaled(dependency.identity.len(), 6)?)?;
        add(&mut total, 256)?;
    }
    let limits = bounds.limits();
    let integer_text = limits.integer_bits / 2 + 1;
    let text_json = limits
        .text_input_bytes
        .checked_mul(6)
        .ok_or_else(provider_capacity_stop)?;
    // The checked temporal projection and composition premises can carry
    // subject identities and proof bounds beyond the base requirement row.
    for _ in 0..projected_rows {
        add(&mut total, text_json)?;
        add(&mut total, integer_text)?;
    }
    for item in items {
        // The fixed member names, numbers and kind.
        add(&mut total, 4096)?;
        add(&mut total, node_id(item.node())?)?;
        add(
            &mut total,
            scaled(item.occurrence().origin().role().as_str().len(), 6)?,
        )?;
        for (domain, _) in item.unbounded() {
            let bytes = match domain {
                DomainKey::Node { node, path } => {
                    let mut bytes = node_id(node)?;
                    add(&mut bytes, scaled(path.len(), 64)?)?;
                    bytes
                }
                DomainKey::Population { member_type, .. } => node_id(member_type)?,
            };
            add(&mut total, bytes)?;
            add(&mut total, 128)?;
        }
        let named = match item.candidates() {
            CandidateOutcome::Candidates(set) => {
                for candidate in set.candidates() {
                    add(&mut total, scaled(candidate.id().as_str().len(), 6)?)?;
                    add(&mut total, 8)?;
                }
                set.requested_backend()
            }
            CandidateOutcome::UnknownBackend(backend) => Some(backend),
        };
        // A named backend is written twice: in `candidates` and in `backend`.
        if let Some(named) = named {
            add(&mut total, scaled(named.as_str().len(), 12)?)?;
        }
        for (key, value) in item.options() {
            add(&mut total, scaled(key.len(), 6)?)?;
            add(&mut total, scaled(value.len(), 6)?)?;
        }
        let proof_count =
            u64::try_from(item.proof_bounds().len()).map_err(|_| provider_capacity_stop())?;
        let per_proof = integer_text
            .checked_add(text_json)
            .and_then(|value| value.checked_add(1024))
            .ok_or_else(provider_capacity_stop)?;
        add(
            &mut total,
            proof_count
                .checked_mul(per_proof)
                .ok_or_else(provider_capacity_stop)?,
        )?;
    }
    Ok(total)
}

impl From<serde_json::Error> for ProviderWireError {
    fn from(_: serde_json::Error) -> Self {
        Self::Wire
    }
}

fn provider_wire_graph_error(
    error: fsl_package_base::wire_id::BoundedWireGraphError,
) -> ProviderWireError {
    match error {
        fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
            ProviderWireError::Stop(stop)
        }
        fsl_package_base::wire_id::BoundedWireGraphError::Graph(_) => ProviderWireError::Graph,
    }
}

fn provider_request_wire(
    package: PackageBytes<'_>,
    dependencies: &[fsl_replay::HybridProcessDependency],
    graph: &WireGraph,
    items: &[RequirementItem],
    targets: &[ProviderTarget<'_>],
    limits: ProviderLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, ProviderWireError> {
    use base64::Engine as _;
    let component_graphs: BTreeMap<String, WireGraph> = dependencies
        .iter()
        .map(|dependency| {
            Ok((
                dependency.identity.clone(),
                WireGraph::read_package_bytes_bounded(&dependency.package, bounds, storage)
                    .map_err(provider_wire_graph_error)?,
            ))
        })
        .collect::<Result<_, ProviderWireError>>()?;
    let items = items
        .iter()
        .zip(targets)
        .map(|(item, target)| {
            request_item_wire(graph, &component_graphs, item, target, bounds, storage)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut ordered_dependencies: Vec<&fsl_replay::HybridProcessDependency> =
        dependencies.iter().collect();
    ordered_dependencies
        .sort_by(|left, right| left.identity.as_bytes().cmp(right.identity.as_bytes()));
    let dependencies: Vec<serde_json::Value> = ordered_dependencies
        .into_iter()
        .map(|dependency| {
            serde_json::json!({
                "identity": dependency.identity,
                "package": base64::engine::general_purpose::URL_SAFE_NO_PAD
                    .encode(&dependency.package),
            })
        })
        .collect();
    let mut wire = serde_json::json!({
        "package": base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(package.bytes()),
        "deadline_ms": limits.deadline_ms,
        "items": items,
    });
    if !dependencies.is_empty() {
        wire.as_object_mut()
            .expect("provider wire is an object")
            .insert(
                "dependencies".to_owned(),
                serde_json::Value::Array(dependencies),
            );
    }
    Ok(wire)
}

/// One routed item as FR-331 `RequestItem`. `request_index` is the item's
/// position in this request; `backend` is written only when the analyze
/// request named one, since the named backend is part of request identity
/// (FR-331 "Identity and validation").
#[implements("FR-1044-AC-11")]
fn request_item_wire(
    graph: &WireGraph,
    components: &BTreeMap<String, WireGraph>,
    item: &RequirementItem,
    target: &ProviderTarget<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, ProviderWireError> {
    use serde::ser::Error as _;
    let text = fsl_foundation::identity_text::WireLimits::new(bounds, storage);
    let origin = item.occurrence().origin();
    let extent = match item.extent() {
        ExtentClassification::Bounded => serde_json::json!({
            "classification": "bounded",
            "bounds": item
                .proof_bounds()
                .iter()
                .map(|bound| proof_bound_wire(graph, bound, text))
                .collect::<Result<Vec<_>, _>>()?,
        }),
        ExtentClassification::Unbounded {
            finite_bound_available,
        } => unbounded_extent_wire(
            item.unbounded().iter().map(|(key, kind)| (key, *kind)),
            finite_bound_available,
            |node| node_wire(graph, node),
        )?,
    };
    let named = match item.candidates() {
        CandidateOutcome::Candidates(set) => set.requested_backend(),
        CandidateOutcome::UnknownBackend(backend) => Some(backend),
    };
    let candidates = match item.candidates() {
        CandidateOutcome::Candidates(set) => serde_json::json!({
            "type": "set",
            "backends": set
                .candidates()
                .iter()
                .map(|candidate| candidate.id().as_str())
                .collect::<Vec<_>>(),
        }),
        CandidateOutcome::UnknownBackend(backend) => {
            serde_json::json!({"type": "unknown-backend", "backend": backend.as_str()})
        }
    };
    let index = u64::try_from(item.index().get())
        .map_err(|_| serde_json::Error::custom("a request index outside the FR-331 count range"))?;
    let mut wire = serde_json::json!({
        "request_index": index,
        "kind": capability_wire(item.kind()),
        "claim": {
            "node": node_wire(graph, item.node())?,
            "occurrence": {"role": origin.role().as_str(), "ordinal": origin.ordinal()},
        },
        "extent": extent,
        "candidates": candidates,
    });
    if let Some(members) = wire.as_object_mut() {
        if let Some(named) = named {
            members.insert("backend".to_owned(), serde_json::json!(named.as_str()));
        }
        if !item.options().is_empty() {
            members.insert("options".to_owned(), serde_json::json!(item.options()));
        }
        if let ProviderTarget::Composition(composition) = target {
            members.insert(
                "premises".to_owned(),
                serde_json::Value::Array(component_premises(
                    components,
                    composition.components(),
                    composition.premises(),
                    composition.assumptions(),
                    bounds,
                    storage,
                )?),
            );
            members.insert(
                "assumptions".to_owned(),
                serde_json::json!(composition.assumptions()),
            );
        }
        if let Some(temporal) = target.temporal_projection() {
            members.insert(
                "temporal".to_owned(),
                temporal.wire(graph, bounds, storage)?,
            );
        }
    }
    Ok(wire)
}

/// What a provider reports for one item. Only `Refuted` carries evidence,
/// and FSL replays it before it counts (FR-281 "External provider arm").
#[derive(Debug)]
pub enum ProviderVerdict {
    /// The provider established that the claim holds for every assignment.
    Proved,
    /// The provider refuted a `composition` item by a declared interface
    /// mismatch (FSpec FR-331 `interface-mismatch`). FSL admits it only when
    /// it equals the first mismatch the checked declaration gives.
    Mismatch(InterfaceMismatch),
    /// The provider reports an assignment of the claim's parameters, in
    /// parameter order, at which the claim is violated.
    Refuted {
        /// The reported assignment.
        counterexample: Vec<Value>,
    },
    /// The provider refuted an `operation-contract` item with an FSpec
    /// FR-485 `contract-counterexample`. FSL replays it by FSpec FR-485
    /// "Replay" before it counts: a bound one settles `inconclusive` with
    /// cause `replay-refused`, one the replay does not reproduce
    /// `inconclusive` with cause `replay-parity`.
    RefutedContract {
        /// The reported counterexample, as the FSpec FR-485 document the
        /// provider wrote: FSL replays it from its state records.
        counterexample: Box<fsl_replay::contract_check::ContractCounterexampleDocument>,
    },
    /// The provider refuted the claim, but its counterexample cannot be
    /// mapped to an assignment of the claim's parameters (FR-290
    /// "Behavior"). It carries the typed reason in place of assignments,
    /// never both and never provider text; FSL settles the item
    /// `inconclusive`/`replay-parity` without replay.
    RefutedUnusable {
        /// Why the counterexample is unusable.
        reason: UnusableCounterexample,
    },
    /// The provider exceeded one of FR-287's transport or process limits.
    Failed {
        /// The FR-287 setting that was exceeded.
        limit: ProviderLimit,
        /// The typed FR-331/FR-462 failure cause.
        cause: ToolFailure,
    },
    /// A process died without enough evidence to attribute its death to a
    /// particular resource limit. This never invents a measured limit breach.
    ProcessFailed {
        /// The observed process failure: `Crash` or `NonzeroExit`.
        cause: ToolFailure,
    },
    /// A transport or admission defect that is not a configured-limit breach:
    /// settles `failed` with `tool-failure{defect}` (FR-968-AC-6).
    ToolFailed {
        /// The typed defect.
        cause: ToolFailure,
    },
    /// The provider overran its deadline: settles `incomplete`/`timed-out`
    /// (FSpec FR-462 "Lifecycle", FR-968-AC-6).
    TimedOut,
    /// The provider neither proved nor refuted the claim.
    Unknown,
}

/// A checked index into the original plugin result array.
///
/// Construct this from the result slice inspected by the owner reader so an
/// offset cannot be paired with an unrelated count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProviderResultArrayOffset(usize);

impl ProviderResultArrayOffset {
    /// Constructs an offset only when it identifies an entry in `results`.
    #[implements("FR-290-AC-11")]
    pub fn new<T>(results: &[T], index: usize) -> Option<Self> {
        results.get(index).map(|_| Self(index))
    }

    fn index(self) -> usize {
        self.0
    }
}

/// The typed owner input a provider supplies with an admitted terminal.
/// FSL selects the terminal and associates it with the routed native item.
#[derive(Debug)]
pub enum ProviderPluginInput {
    /// An owner-validated plugin terminal and its owner diagnostic, when one is present.
    Terminal {
        /// The shared typed terminal value; no wire `Value` is reinterpreted here.
        value: Box<fsl_replay::TerminalValue>,
        /// The owner-validated item diagnostic.
        diagnostic: Option<Box<fsl_replay::OutcomeDiagnostic>>,
    },
    /// An owner diagnostic reported beside the ordinary verdict.
    Diagnostic(Box<fsl_replay::OutcomeDiagnostic>),
    /// An FSL-authenticated scalar nonterminal whose exact internal cause
    /// must survive until FSL selects the existing wire terminal.
    ScalarSmtInconclusive(ScalarQueryInconclusiveCause),
    /// The provider's native induction selection was refused before launch.
    InductionSelectionRefused(InductionSelectionRefusal),
    /// A refusal returned by the plugin result owner reader.
    ResultRefusal {
        /// The typed reader refusal.
        refusal: fsl_replay::PluginResultRefusal,
        /// The index in the provider's result array. The enclosing answer's
        /// accounting record separately identifies its provider-local request
        /// position.
        result_index: ProviderResultArrayOffset,
        /// The spelling or JSON kind received by the reader.
        received: String,
    },
    /// A refusal returned by the planner's result-entry owner reader.
    EntryRefusal {
        /// The typed reader refusal.
        refusal: fsl_replay::planner::ResultEntryRefusal,
        /// The received result spelling.
        received: String,
    },
}

/// One provider answer in provider-local request order, carrying the existing
/// verdict, typed plugin input and shared accounting core together.
#[derive(Debug)]
pub struct ProviderAnswer {
    induction: Option<induction::Evidence>,
    temporal_smt: Option<Box<temporal::Contribution>>,
    refinement_smt: Option<Box<refinement::Contribution>>,
    hyper_smt: Option<Box<hyper::Contribution>>,
    smt_tool_unavailable: Option<SmtToolRefusal>,
    smt_cross_check_tool: Option<SmtCrossCheckToolAttribution>,
    kind: Capability,
    verdict: ProviderVerdict,
    plugin: Option<ProviderPluginInput>,
    cross_check: Option<fsl_replay::CrossCheckRun>,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
    _storage: Option<StorageLease>,
    _assignment_storage: Option<StorageLease>,
}

#[derive(Debug)]
struct SmtCrossCheckToolAttribution {
    batch: std::sync::Arc<()>,
    index: RequestIndex,
    tool: crate::analyze::BackendTool,
}

#[derive(Debug)]
struct SmtToolRefusal {
    index: RequestIndex,
    cause: SmtToolUnavailable,
    prior_tool: Option<crate::analyze::BackendTool>,
}

/// Why the linked primary SMT executable produced no query execution.
#[derive(Debug)]
pub enum SmtToolUnavailable {
    /// The configured primary executable was unavailable at a probe.
    MissingTool,
    /// A selection or final version probe failed or exhausted its own limit.
    ProbeFailed,
    /// The probe printed a version outside the qualified list.
    VersionUnlisted {
        /// The exact version observation.
        observed_version: String,
    },
    /// The final probe did not confirm the admitted version.
    VersionMismatch {
        /// The selection probe's exact observation.
        expected_version: String,
        /// The final probe's exact observation.
        observed_version: String,
    },
    /// The executable was lost during launch after both probes passed.
    ToolLost,
    /// The host could not enforce the required memory ceiling.
    MemoryEnforcementUnavailable,
}

impl SmtToolUnavailable {
    fn terminal(self, index: RequestIndex, kind: Capability, backend: BackendId) -> TerminalRecord {
        let mut detail = serde_json::Map::from_iter([
            ("kind".to_owned(), capability_wire(kind).into()),
            ("backend".to_owned(), backend.as_str().into()),
        ]);
        let lost = matches!(self, Self::ToolLost);
        match self {
            Self::MissingTool | Self::ToolLost => {
                detail.insert("absent".to_owned(), "cvc5".into());
            }
            Self::ProbeFailed => {
                detail.insert("reason".to_owned(), "version-probe-failed".into());
            }
            Self::VersionUnlisted { observed_version } => {
                detail.insert("observed_version".to_owned(), observed_version.into());
            }
            Self::VersionMismatch {
                expected_version,
                observed_version,
            } => {
                detail.insert("expected_version".to_owned(), expected_version.into());
                detail.insert("observed_version".to_owned(), observed_version.into());
            }
            Self::MemoryEnforcementUnavailable => {
                detail.insert("reason".to_owned(), "memory-enforcement-unavailable".into());
            }
        }
        TerminalRecord::linked_tool_unavailable(index, backend, detail, lost)
    }
}

impl ProviderAnswer {
    /// Build an ordinary verdict answer at the provider-local request index,
    /// naming the capability kind it answers. FSL admits it only for an item of
    /// that kind that the descriptor advertises (FR-968 "Result admission").
    pub fn new(
        local_request_index: RequestIndex,
        kind: Capability,
        verdict: ProviderVerdict,
    ) -> Result<Self, fsl_replay::outcome::accounting::AccountingError> {
        Ok(Self {
            kind,
            verdict,
            induction: None,
            temporal_smt: None,
            refinement_smt: None,
            hyper_smt: None,
            smt_tool_unavailable: None,
            smt_cross_check_tool: None,
            plugin: None,
            cross_check: None,
            _storage: None,
            _assignment_storage: None,
            accounting: fsl_replay::outcome::accounting::AccountingRecord::new(
                local_request_index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            )?,
        })
    }

    /// Attach the typed owner input associated with this answer.
    #[must_use]
    pub fn with_plugin_input(mut self, plugin: ProviderPluginInput) -> Self {
        self.plugin = Some(plugin);
        self
    }

    /// Replace the default accounting record with the provider-local record.
    #[must_use]
    pub fn with_accounting(
        mut self,
        accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
    ) -> Self {
        self.accounting = accounting;
        self
    }

    fn with_cross_check(mut self, cross_check: fsl_replay::CrossCheckRun) -> Self {
        self.cross_check = Some(cross_check);
        self
    }

    /// Retain the actual tool that produced this item's result in its
    /// existing accounting record.
    pub fn set_tool(
        &mut self,
        tool: crate::analyze::BackendTool,
    ) -> Result<(), fsl_replay::outcome::accounting::AccountingError> {
        self.accounting.set_tool(tool)
    }

    /// Keep already admitted execution accounting when the caller interrupts
    /// before the ordinary terminal projection.
    #[implements("FR-621-AC-50")]
    pub(crate) fn into_cross_check_accounting(
        self,
    ) -> Option<fsl_replay::outcome::accounting::ItemAccounting> {
        self.accounting.cross_check_tool()?;
        Some(self.accounting)
    }

    fn with_storage(mut self, storage: StorageLease, assignment: Option<StorageLease>) -> Self {
        self._storage = Some(storage);
        self._assignment_storage = assignment;
        self
    }
}

/// Why a refuted provider verdict's counterexample cannot be mapped to an
/// assignment of the claim's parameters: FR-290's closed reason set. The
/// variants are declared in FR-290's classification priority, highest first,
/// so `Ord` selects the reason when several defects apply.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UnusableCounterexample {
    /// The package graph cannot be read to map assignment ids.
    PackageGraphUnreadable,
    /// An assigned node id does not resolve in the package graph.
    NodeIdUnresolved,
    /// An assignment names a node that is not a parameter of the claim.
    AssignmentNotClaimParameter,
    /// A parameter of the claim has no assignment.
    ClaimParameterUnassigned,
    /// An assignment value has the wrong kind for its claim parameter.
    ParameterValueKindMismatch,
}

impl UnusableCounterexample {
    /// The reason's spelling in an item diagnostic's `reason` member.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PackageGraphUnreadable => "package-graph-unreadable",
            Self::NodeIdUnresolved => "node-id-unresolved",
            Self::AssignmentNotClaimParameter => "assignment-not-claim-parameter",
            Self::ClaimParameterUnassigned => "claim-parameter-unassigned",
            Self::ParameterValueKindMismatch => "parameter-value-kind-mismatch",
        }
    }

    /// The reason a spelling names, or `None` for any other text.
    #[must_use]
    pub fn from_spelling(spelling: &str) -> Option<Self> {
        [
            Self::PackageGraphUnreadable,
            Self::NodeIdUnresolved,
            Self::AssignmentNotClaimParameter,
            Self::ClaimParameterUnassigned,
            Self::ParameterValueKindMismatch,
        ]
        .into_iter()
        .find(|reason| reason.as_str() == spelling)
    }

    /// The reason FR-290 selects when every one of `defects` applies: the
    /// first in its declared order. `None` when there is no defect.
    #[must_use]
    pub fn select(defects: impl IntoIterator<Item = Self>) -> Option<Self> {
        defects.into_iter().min()
    }

    /// The FR-290 item diagnostic `{"code":"invalid_result","cause":
    /// "invalid-value","reason":R}` this reason writes (FR-621 `diagnostics`).
    #[must_use]
    pub fn item_diagnostic(self) -> serde_json::Value {
        serde_json::json!({
            "code": "invalid_result",
            "cause": "invalid-value",
            "reason": self.as_str(),
        })
    }
}

/// The FR-287 provider limits that settle an item as failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProviderLimit {
    /// `max_frame_bytes`.
    MaxFrameBytes,
    /// `max_total_bytes`.
    MaxTotalBytes,
    /// `max_memory_bytes`, enforced by the process host.
    MaxMemoryBytes,
    /// `max_cpu_ms`, enforced by the process host.
    MaxCpuMs,
}

impl ProviderLimit {
    /// The FR-287 setting name reported by this limit.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MaxFrameBytes => "max_frame_bytes",
            Self::MaxTotalBytes => "max_total_bytes",
            Self::MaxMemoryBytes => "max_memory_bytes",
            Self::MaxCpuMs => "max_cpu_ms",
        }
    }

    fn matches(self, cause: ToolFailure) -> bool {
        matches!(
            (self, cause),
            (Self::MaxFrameBytes, ToolFailure::FrameLength { .. })
                | (Self::MaxTotalBytes, ToolFailure::TotalBytes { .. })
                | (
                    Self::MaxMemoryBytes,
                    ToolFailure::Crash | ToolFailure::NonzeroExit
                )
                | (Self::MaxCpuMs, ToolFailure::Crash)
        )
    }
}

/// A decision procedure outside FSL for items of its registered capability
/// kinds (FR-968).
pub trait ExternalProvider: std::fmt::Debug + Send + Sync {
    /// Decide every item of `request`, stopping early when `cancel` fires:
    /// one answer per item, in [`ProviderRequest::items`] order. FSL admits
    /// the answers itself (FR-968 "Result admission"): an item with no answer
    /// settles `failed` `missing-terminal-record`, an answer at another local
    /// index or beyond the routed items `unrouted-item`, and an answer for
    /// another or an unadvertised kind `unadvertised-kind`; none is ever
    /// [`ProviderVerdict::Unknown`], which means the provider answered and
    /// decided nothing. `output_admission` is the same mutable
    /// request owner used by analyze for provider preparation and retained
    /// outputs. Return its exact failure without a partial answer; do not
    /// replace it with an unknown verdict.
    #[implements("FR-1065-AC-9")]
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        cancel: &Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure>;
}

/// Why an external provider descriptor cannot be registered.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProviderRegistrationCause {
    /// The descriptor advertises no `(kind, mode)` pair.
    #[error("absent-kind")]
    AbsentKind,
    /// The descriptor advertises value validity only for bounded operands.
    #[error("value-validity-not-unbounded (modes: {modes:?})")]
    ValueValidityNotUnbounded {
        /// The FR-290 wire spellings advertised for `value-validity`.
        modes: Vec<String>,
    },
}

/// `Engine::external` could not register a provider descriptor.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{backend:?}: {cause}")]
pub struct ProviderRegistrationRefusal {
    /// The descriptor's `BackendId`.
    pub backend: BackendId,
    /// The descriptor rule that prevented registration.
    pub cause: ProviderRegistrationCause,
}

/// What the arm reports for one provider item.
pub(crate) enum ProviderReport {
    /// A normal provider settlement with an owner diagnostic that must not
    /// change the selected terminal.
    Reported {
        /// The underlying FSL provider settlement.
        report: Box<ProviderReport>,
        /// The diagnostic reported beside the terminal.
        diagnostic: fsl_replay::OutcomeDiagnostic,
    },
    /// An owner-validated terminal and its item diagnostic.
    Admitted {
        /// The typed terminal selected by the owner reader.
        record: Box<TerminalRecord>,
        /// The owner diagnostic associated with this item.
        diagnostic: Option<Box<fsl_replay::OutcomeDiagnostic>>,
        /// The qualified-core certificate checker that actually accepted the proof.
        checker: Option<fsl_replay::CertificateChecker>,
    },
    /// A provider outcome together with its admitted, provider-local accounting.
    Accounted {
        /// The FSL-selected provider settlement.
        report: Box<ProviderReport>,
        /// The shared accounting record, moved from the answer without cloning.
        accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
    },
    /// A completed scalar SMT settlement with the same-query FR-349 Z3 run.
    CrossChecked {
        /// The primary FSL-selected settlement.
        report: Box<ProviderReport>,
        /// The optional authenticated Z3 result or its absence.
        run: fsl_replay::CrossCheckRun,
    },
    /// The provider proved the claim.
    Proved,
    /// Both authored-induction parts were independently checked.
    AuthoredInduction(Box<RetainedAuthoredInduction>),
    /// The checked provider projection has no executable query for the role.
    InductionUnsupported {
        /// The unsupported fragment.
        reason: &'static str,
        /// The checked role, for an expression refusal.
        role: Option<&'static str>,
    },
    /// The provider could not decide the claim.
    Unknown,
    /// The provider's assignment-shaped counterexample could not be replayed
    /// as an operation-contract counterexample.
    ReplayParity,
    /// The provider's refutation carried an unusable counterexample, which
    /// FSL settles as [`ProviderReport::ReplayParity`] does and explains.
    Unusable(UnusableCounterexample),
    /// The provider's counterexample is for an item with no replay.
    ReplayRefused(fsl_foundation::Code),
    /// The provider transport failed while enforcing a typed byte limit.
    Failed(ToolFailure),
    /// The provider overran its deadline.
    TimedOut,
    /// The provider's counterexample, confirmed by replay or not.
    Replayed(ValueReport),
    /// A contract answer already replayed and sealed under its actual request.
    Contract(
        Box<(
            TerminalRecord,
            Option<(
                fsl_replay::contract_check::ContractCounterexample,
                crate::contract_check::ContractWire,
            )>,
            Option<crate::contract_check::ContractRefusal>,
        )>,
    ),
    /// A source mismatch already issued under its actual checked declaration.
    SettledMismatch(TerminalRecord, InterfaceMismatch),
}

/// Keep a terminal and its owner diagnostic together through item settlement.
#[implements("FR-281-AC-27")]
pub(crate) fn admitted_owner_result(
    record: TerminalRecord,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
) -> ProviderReport {
    ProviderReport::Admitted {
        record: Box::new(record),
        diagnostic: diagnostic.map(Box::new),
        checker: None,
    }
}

fn admitted_smt_result(
    record: TerminalRecord,
    checker: Option<fsl_replay::CertificateChecker>,
) -> ProviderReport {
    ProviderReport::Admitted {
        record: Box::new(record),
        diagnostic: None,
        checker,
    }
}

fn completed_smt_response(status: SolverStatus, stdout: Option<&[u8]>) -> bool {
    let expected: &[u8] = match status {
        SolverStatus::Sat => b"sat",
        SolverStatus::Unsat => b"unsat",
        _ => return true,
    };
    stdout.is_some_and(|stdout| {
        stdout
            .split(|byte| *byte == b'\n')
            .map(<[u8]>::trim_ascii)
            .find(|line| !line.is_empty())
            == Some(expected)
    })
}

/// Settle a refusal from the plugin result reader without translating its
/// typed cause or rebuilding its diagnostic.
#[implements("FR-281-AC-27")]
pub(crate) fn plugin_result_refusal(
    refusal: fsl_replay::PluginResultRefusal,
    request_index: RequestIndex,
    backend: BackendId,
    result_index: ProviderResultArrayOffset,
    received: &str,
) -> ProviderReport {
    let diagnostic = refusal.diagnostic(result_index.index(), received);
    let record = refusal.record(request_index, backend);
    admitted_owner_result(record, Some(diagnostic))
}

/// Settle a refusal from the planner's typed result-entry reader.
#[implements("FR-281-AC-27")]
pub(crate) fn plugin_entry_refusal(
    refusal: fsl_replay::planner::ResultEntryRefusal,
    request_index: RequestIndex,
    backend: BackendId,
    received: &str,
) -> ProviderReport {
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some(refusal.cause.as_str()),
        refusal.cause.code(),
        None,
        format!(
            "result item {}: document_pointer `{}`, received `{received}`",
            refusal.item_index, refusal.pointer
        ),
    );
    admitted_owner_result(
        TerminalRecord::failed(request_index, backend),
        Some(diagnostic),
    )
}

/// The counterexample a settled provider item keeps.
pub(crate) enum ProviderCounterexample {
    /// A replayed violating assignment.
    Assignments(Box<ValueCounterexample>),
    /// A replayed operation-contract counterexample with its wire spelling.
    Contract(crate::analyze::Spelled<fsl_replay::contract_check::ContractCounterexample>),
    /// A composition's declared interface mismatch.
    Mismatch(Box<InterfaceMismatch>),
    /// Why an unusable provider counterexample could not be replayed.
    Unusable(UnusableCounterexample),
}

/// The provider outcome after FSL has selected its terminal, preserving the
/// owner diagnostic and moved accounting record for the item adapter.
pub(crate) struct SettledProviderItem {
    pub(crate) record: TerminalRecord,
    pub(crate) counterexample: Option<ProviderCounterexample>,
    pub(crate) diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
    pub(crate) contract_refusal: Option<crate::contract_check::ContractRefusal>,
    pub(crate) accounting:
        Option<fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>>,
    pub(crate) authored_induction: Option<Box<RetainedAuthoredInduction>>,
    pub(crate) checker: Option<fsl_replay::CertificateChecker>,
}

pub(crate) fn settle_report(
    mut report: ProviderReport,
    index: RequestIndex,
    backend: BackendId,
    party: ProviderParty,
) -> SettledProviderItem {
    let mut diagnostic = None;
    let mut accounting = None;
    let mut cross_check = None;
    loop {
        match report {
            ProviderReport::Accounted {
                report: inner,
                accounting: found,
            } => {
                accounting = Some(found);
                report = *inner;
            }
            ProviderReport::Reported {
                report: inner,
                diagnostic: found,
            } => {
                diagnostic = Some(found);
                report = *inner;
            }
            ProviderReport::CrossChecked { report: inner, run } => {
                cross_check = Some(run);
                report = *inner;
            }
            ProviderReport::Admitted {
                record,
                diagnostic: found,
                checker,
            } => {
                diagnostic = found.map(|diagnostic| *diagnostic).or(diagnostic);
                return SettledProviderItem {
                    record: apply_optional_cross_check(*record, cross_check),
                    counterexample: None,
                    diagnostic,
                    contract_refusal: None,
                    accounting,
                    authored_induction: None,
                    checker,
                };
            }
            ProviderReport::Contract(report) => {
                let (record, found, contract_refusal) = *report;
                return SettledProviderItem {
                    record,
                    counterexample: found.map(|(found, wire)| {
                        ProviderCounterexample::Contract(crate::analyze::Spelled {
                            found: Box::new(found),
                            wire,
                        })
                    }),
                    diagnostic,
                    accounting,
                    contract_refusal,
                    authored_induction: None,
                    checker: None,
                };
            }
            ProviderReport::AuthoredInduction(certificate) => {
                return SettledProviderItem {
                    record: apply_optional_cross_check(
                        TerminalRecord::proved_by_provider(
                            index,
                            backend,
                            Certification::Certified,
                        ),
                        cross_check,
                    ),
                    counterexample: None,
                    diagnostic,
                    contract_refusal: None,
                    accounting,
                    authored_induction: Some(certificate),
                    checker: None,
                };
            }
            base => {
                let (record, counterexample) = settle_record(base, index, backend, party);
                let record = apply_optional_cross_check(record, cross_check);
                let counterexample = if matches!(
                    record.value(),
                    fsl_replay::TerminalValue::Inconclusive(
                        InconclusiveCause::CrossCheckDisagreement { .. }
                    )
                ) {
                    None
                } else {
                    counterexample
                };
                return SettledProviderItem {
                    record,
                    counterexample,
                    diagnostic,
                    contract_refusal: None,
                    accounting,
                    authored_induction: None,
                    checker: None,
                };
            }
        }
    }
}

fn apply_optional_cross_check(
    record: TerminalRecord,
    run: Option<fsl_replay::CrossCheckRun>,
) -> TerminalRecord {
    match run {
        Some(run) => apply_cross_check(record, run),
        None => record,
    }
}

/// The FSpec FR-331 request item of the `value-validity` item at `claim`,
/// at the analyze request's `index`, with its candidates under the
/// registry of `registrations` for the request's `named` backend: the
/// item of `claim`'s requirement record, or, for a `Boolean` value clause,
/// which has no record, the clause's own item over its function's
/// parameter domains (FSpec FR-290, FR-484 "Forms"). `None` when `claim`
/// is neither, or the registrations do not form a registry.
pub fn routed_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<RequirementItem>, filament_exact::Stop> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        if registry.register(descriptor.clone()).is_err() {
            return Ok(None);
        }
    }
    let record = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::ValueValidity);
    if let Some(record) = record {
        return record.at_index(index, bounds, storage).map(Some);
    }
    let Some(extent) =
        crate::analyze::document::boolean_value_clause_extent(package, claim, bounds, storage)?
    else {
        return Ok(None);
    };
    let Some(node) = package
        .checker_record()
        .semantic_graph()
        .node(claim.node().clone())
    else {
        return Ok(None);
    };
    let Some(result_bound) = node.semantic_type() else {
        return Ok(None);
    };
    RequirementItem::value_clause(
        index,
        claim.clone(),
        &extent,
        result_bound.clone(),
        registry.candidates(Capability::ValueValidity, named),
    )
    .checked_copy(bounds, storage)
    .map(Some)
}

/// The FR-331 request item of the Boolean value clause at `claim` over a
/// package held only as its admitted bytes: [`routed_item`]'s clause item
/// from the `extent` of the function's parameters and the `result_bound`
/// the package's rows give, with the same candidates. `None` when the
/// registrations do not form a registry.
pub(crate) fn routed_package_clause_item<'d>(
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    (extent, result_bound): (&fsl_semantics::family::ClaimExtent, NodeKey),
    named: Option<&BackendId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<RequirementItem>, filament_exact::Stop> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        if registry.register(descriptor.clone()).is_err() {
            return Ok(None);
        }
    }
    let item = RequirementItem::value_clause(
        index,
        claim.clone(),
        extent,
        result_bound,
        registry.candidates(Capability::ValueValidity, named),
    );
    item.checked_copy(bounds, storage).map(Some)
}

/// The FR-331 request item for an operation-contract claim, with candidates
/// computed from the current provider registrations (FR-968).
pub(crate) fn routed_contract_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<RequirementItem>, filament_exact::Stop> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        if registry.register(descriptor.clone()).is_err() {
            return Ok(None);
        }
    }
    let record = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::OperationContract);
    if let Some(record) = record {
        return record.at_index(index, bounds, storage).map(Some);
    }
    let Some(extent) =
        crate::analyze::document::boolean_value_clause_extent(package, claim, bounds, storage)?
    else {
        return Ok(None);
    };
    let Some(node) = package
        .checker_record()
        .semantic_graph()
        .node(claim.node().clone())
    else {
        return Ok(None);
    };
    let Some(result_bound) = node.semantic_type() else {
        return Ok(None);
    };
    RequirementItem::operation_contract_clause(
        index,
        claim.clone(),
        &extent,
        result_bound.clone(),
        registry.candidates(Capability::OperationContract, named),
    )
    .checked_copy(bounds, storage)
    .map(Some)
}

/// What a provider item is settled from: the members its request is built
/// from and the target its verdict is replayed at.
pub struct ProviderItemInput<'a> {
    /// The checked package the claim belongs to.
    pub package: &'a CheckedPackage,
    /// The domain packages the package's model selections bind (FR-056),
    /// which the strict reader admits the package's bytes against.
    pub packages: &'a ModelPackageInput,
    /// The claim occurrence the item settles.
    pub claim: &'a OccurrenceKey,
    /// The item's FSpec FR-331 request item ([`routed_item`]).
    pub routed: Option<RequirementItem>,
    /// The ceiling on the package's emission.
    pub emit: EmitLimits,
    /// The strict reader's ceilings on the package read back.
    pub read: fsl_package_base::V2ReadLimits,
    /// The claim's target.
    pub selection: Result<ValueTarget<'a>, ValueCheckSelection>,
    /// The value limits a reported counterexample is replayed under.
    pub value: filament_exact::ValueLimits,
}

/// A provider item's members, held by its [`AnalyzeItem`] until
/// [`settle_items`] sends its request.
pub(crate) struct ProviderWork<'a> {
    package: WorkPackage<'a>,
    shared: Option<Shared<'a>>,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    emit: EmitLimits,
    read: fsl_package_base::V2ReadLimits,
    value_max_cases: Option<std::num::NonZeroU64>,
    smt_run: fsl_replay::SmtRunLimits,
    induction_check: fsl_replay::CertificateCheckLimits,
    selection: ProviderSelection<'a>,
}

impl ProviderWork<'_> {
    pub(crate) fn needs_source_authored_induction_handoff(&self, engine: &Engine) -> bool {
        let descriptor = engine.descriptor();
        if self.shared.is_none()
            || self.routed.is_none()
            || engine.provider().is_none()
            || descriptor.party() != ProviderParty::FirstParty
            || descriptor.origin() != fsl_route::ProviderOrigin::Linked
            || !descriptor.supports_induction()
        {
            return false;
        }
        let ProviderSelection::Value(Ok(target), _) = &self.selection else {
            return false;
        };
        target.induction().is_some_and(|obligation| {
            use filament_exact::{RoundingMode, ValueType};
            let exact = match obligation.domain() {
                ValueType::Rational(_) => true,
                ValueType::Decimal(decimal) => decimal.rounding() == RoundingMode::Exact,
                _ => false,
            };
            exact && self.selection.obligation_refusal(descriptor).is_none()
        })
    }
}

/// The selected target retained until an external provider's verdict settles.
enum ProviderSelection<'a> {
    Composition(CompositionTarget, Option<PackageCompositionScope<'a>>),
    /// The selected value target and the value limits its counterexample
    /// replay runs under.
    Value(
        Result<Box<ValueTarget<'a>>, ValueCheckSelection>,
        filament_exact::ValueLimits,
    ),
    Contract(
        Result<
            Box<crate::contract_check::ContractRequest<'a>>,
            fsl_replay::contract_check::ContractSelection,
        >,
        &'a [fsl_semantics::model::observation::DocumentRef],
        filament_exact::ValueLimits,
    ),
    Temporal(Box<TemporalSmtSelection<'a>>),
    Refinement(Box<RefinementSmtSelection<'a>>),
    Hyper(Box<HyperSmtSelection<'a>>),
}

struct PackageCompositionScope<'a> {
    package: &'a fsl_package::BarePackage<'a>,
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
}

enum CompositionScope<'a> {
    Source(&'a CheckedPackage, OccurrenceKey),
    Admitted(PackageCompositionScope<'a>, OccurrenceKey),
}

impl ProviderSelection<'_> {
    fn is_err(&self) -> bool {
        match self {
            Self::Composition(_, _) => false,
            Self::Temporal(_) | Self::Refinement(_) | Self::Hyper(_) => false,
            Self::Value(selection, _) => selection.is_err(),
            Self::Contract(selection, _, _) => selection.is_err(),
        }
    }

    fn target(&self) -> Option<ProviderTarget<'_>> {
        match self {
            Self::Composition(target, _) => Some(ProviderTarget::Composition(target)),
            Self::Value(Ok(target), _) => Some(ProviderTarget::Value(target)),
            Self::Contract(Ok(request), _, _) => Some(ProviderTarget::Contract(&request.claim)),
            Self::Temporal(target) => Some(ProviderTarget::Temporal(target)),
            Self::Refinement(target) => Some(ProviderTarget::Refinement(target)),
            Self::Hyper(target) => Some(ProviderTarget::Hyper(target)),
            Self::Value(Err(_), _) | Self::Contract(Err(_), _, _) => None,
        }
    }

    #[implements("FR-075-AC-25", "FSpec-FR-349-AC-2")]
    fn obligation_refusal(&self, descriptor: &BackendDescriptor) -> Option<Refusal> {
        use fsl_route::ObligationForm;

        let allowed = descriptor.obligation_forms();
        if allowed.is_empty() {
            return None;
        }
        let (form, kind) = match self {
            Self::Composition(_, _) => (Some(ObligationForm::Composition), Capability::Composition),
            Self::Value(Ok(target), _) => {
                (target.solver_obligation_form(), Capability::ValueValidity)
            }
            Self::Contract(_, _, _) => (None, Capability::OperationContract),
            Self::Temporal(target)
                if matches!(
                    target.proof_basis(),
                    fsl_replay::SmtProofBasis::Inductive { .. }
                ) =>
            {
                (
                    Some(ObligationForm::Induction),
                    Capability::TemporalSatisfaction,
                )
            }
            Self::Refinement(_) => (
                Some(ObligationForm::Induction),
                Capability::TemporalSatisfaction,
            ),
            Self::Hyper(target) if target.method() == fsl_replay::SmtMethod::KInduction => (
                Some(ObligationForm::Induction),
                Capability::TemporalSatisfaction,
            ),
            Self::Value(Err(_), _) | Self::Temporal(_) | Self::Hyper(_) => return None,
        };
        if form.is_some_and(|form| allowed.contains(&form)) {
            return None;
        }
        let kind = capability_wire(kind);
        let detail = serde_json::Map::from_iter([
            ("kind".to_owned(), kind.into()),
            (
                "form".to_owned(),
                form.map_or(kind, ObligationForm::as_str).into(),
            ),
        ]);
        Some(Refusal::unsupported_with_detail(
            fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
            detail,
        ))
    }
}

/// The `value-validity` item at `input.claim` that `backend`, an engine
/// built by `Engine::external`, decides, in the `unbounded` mode. Nothing
/// is sent while the item is built: [`crate::analyze::analyze_items`] sends
/// one request per backend after every item is routed and negotiated. A
/// package whose bytes do not emit or are not admitted back settles the
/// item `unsupported` with no request sent (FSpec FR-331-AC-33).
pub fn provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    input: ProviderItemInput<'a>,
) -> AnalyzeItem<'a> {
    provider_item_over(
        index,
        backend,
        input,
        None,
        None,
        Default::default(),
        Default::default(),
    )
}

/// [`provider_item`] over the run's one strict read of its package, when the
/// run holds it.
pub(crate) fn provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    input: ProviderItemInput<'a>,
    shared: Option<Shared<'a>>,
    value_max_cases: Option<std::num::NonZeroU64>,
    induction_check: fsl_replay::CertificateCheckLimits,
    smt_run: fsl_replay::SmtRunLimits,
) -> AnalyzeItem<'a> {
    let family = claim_family(input.package, ItemKind::Formula, input.claim);
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::ValueValidity,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(input.package),
            shared,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            value_max_cases,
            smt_run,
            induction_check,
            selection: ProviderSelection::Value(input.selection.map(Box::new), input.value),
        },
    )
}

/// The `value-validity` item at `claim` over a package the package route
/// holds only as its admitted bytes, which `backend` decides in the
/// `unbounded` mode: [`provider_item_over`] without a checked package. The
/// request carries the admitted bytes and `dependencies`; `family` is the
/// claim's declaration family the caller read from the package.
pub(crate) fn package_provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    admitted: std::sync::Arc<AdmittedProviderPackage<'a>>,
    input: PackageProviderInput<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_provider(
        index,
        input.family,
        Capability::ValueValidity,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Admitted(admitted),
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            value_max_cases: input.max_cases,
            smt_run: Default::default(),
            induction_check: input.induction_check,
            selection: ProviderSelection::Value(Ok(Box::new(input.target)), input.value),
        },
    )
}

/// The package route's `composition` item at its admitted package bytes,
/// with the derived target and routed request. No source package is needed.
#[implements("FR-940-AC-64")]
#[implements("FR-1051-AC-43")]
pub(crate) fn package_composition_provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    admitted: std::sync::Arc<AdmittedProviderPackage<'a>>,
    input: PackageCompositionProviderInput<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_provider(
        index,
        input.family,
        Capability::Composition,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Admitted(admitted),
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            value_max_cases: None,
            smt_run: Default::default(),
            induction_check: Default::default(),
            selection: ProviderSelection::Composition(
                input.target,
                Some(PackageCompositionScope {
                    package: input.package,
                    bounds: input.bounds,
                    storage: input.storage,
                }),
            ),
        },
    )
}

/// What [`package_composition_provider_item`] builds an item from.
pub(crate) struct PackageCompositionProviderInput<'a> {
    pub(crate) package: &'a fsl_package::BarePackage<'a>,
    pub(crate) bounds: &'a filament_exact::Bounds,
    pub(crate) storage: &'a filament_exact::StorageBudget,
    pub(crate) family: Option<filament_checked::model::capability::DeclarationFamily>,
    pub(crate) packages: &'a ModelPackageInput,
    pub(crate) routed: Option<RequirementItem>,
    pub(crate) emit: EmitLimits,
    pub(crate) read: fsl_package_base::V2ReadLimits,
    pub(crate) target: CompositionTarget,
}

/// What [`package_provider_item`] builds an item from.
pub(crate) struct PackageProviderInput<'a> {
    pub(crate) family: Option<filament_checked::model::capability::DeclarationFamily>,
    pub(crate) packages: &'a ModelPackageInput,
    pub(crate) routed: Option<RequirementItem>,
    pub(crate) emit: EmitLimits,
    pub(crate) read: fsl_package_base::V2ReadLimits,
    pub(crate) target: ValueTarget<'a>,
    /// The value limits a reported counterexample is replayed under.
    pub(crate) value: filament_exact::ValueLimits,
    pub(crate) max_cases: Option<std::num::NonZeroU64>,
    pub(crate) induction_check: fsl_replay::CertificateCheckLimits,
}

/// An `operation-contract` item at `claim` for an external provider. The
/// provider request is emitted only after negotiation (FR-968).
#[allow(
    clippy::too_many_arguments,
    reason = "provider negotiation binds request identity, source package, claim selection, and emission limits"
)]
pub(crate) fn contract_provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    package: &'a CheckedPackage,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    (emit, read): (EmitLimits, fsl_package_base::V2ReadLimits),
    selection: Result<
        crate::contract_check::ContractRequest<'a>,
        fsl_replay::contract_check::ContractSelection,
    >,
    shared: Option<Shared<'a>>,
    claim: &OccurrenceKey,
    universe_selectors: &'a [fsl_semantics::model::observation::DocumentRef],
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    let family = claim_family(package, ItemKind::Formula, claim);
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::OperationContract,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages,
            routed,
            emit,
            read,
            value_max_cases: None,
            smt_run: Default::default(),
            induction_check: Default::default(),
            selection: ProviderSelection::Contract(
                selection.map(Box::new),
                universe_selectors,
                value,
            ),
        },
    )
}

/// The `composition` item at `target` for an external provider (FSpec
/// FR-348-AC-3). The provider request is emitted only after negotiation, and
/// carries the derived `premises` and the item's `options`.
pub(crate) fn composition_provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    package: &'a CheckedPackage,
    packages: &'a ModelPackageInput,
    (routed, emit, read): (
        Option<RequirementItem>,
        EmitLimits,
        fsl_package_base::V2ReadLimits,
    ),
    target: CompositionTarget,
    shared: Option<Shared<'a>>,
) -> AnalyzeItem<'a> {
    let family = claim_family(package, ItemKind::Formula, target.claim());
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::Composition,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            shared,
            packages,
            routed,
            emit,
            read,
            value_max_cases: None,
            smt_run: Default::default(),
            induction_check: Default::default(),
            selection: ProviderSelection::Composition(target, None),
        },
    )
}

/// The FR-331 request item of the `composition` claim at `claim`, with
/// candidates computed from the current provider registrations and the
/// item's `options`.
pub(crate) fn routed_composition_item<'d>(
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<RequirementItem>, filament_exact::Stop> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        if registry.register(descriptor.clone()).is_err() {
            return Ok(None);
        }
    }
    RequirementItem::composition_clause(
        index,
        claim.clone(),
        registry.candidates(Capability::Composition, named),
    )
    .checked_copy(bounds, storage)
    .map(Some)
}

/// Each provider item's verdict, or the refusal it settles with when no
/// request carried it, by request index.
pub(crate) type Settled = BTreeMap<RequestIndex, Result<ProviderAnswer, Refusal>>;

/// The package bytes of `package`'s own S4 emission, as the strict reader
/// admitted them back against `packages` (FR-940 "Inputs": the source
/// route's `AdmittedPackageRead`); `None` when they do not emit or are not
/// admitted.
pub(crate) fn admitted_bytes(
    package: &CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    cancel: &Cancel,
) -> Result<EmittedPackage, NotAdmitted> {
    let read = read_package(package, packages, emit, limits, cancel)?;
    Ok(read.emission().package().clone())
}

/// Why a compiled package has no admitted read.
pub(crate) enum NotAdmitted {
    /// The strict reader refused the package it was given back: the typed
    /// refusal, with the reader's code, cause and pointer.
    Refused(fsl_package::PackageAdmissionRefusal),
    /// A bound, the caller's cancel or the host stopped the strict read.
    Stopped(ReadStop),
    /// The package emitter's cancellation, kept distinct from a later strict
    /// read or analysis stop so its originating stage can be projected.
    EmitterCancelled(filament_exact::CancelCause),
    /// The package did not emit, or the read failed for a reason that is no
    /// admission refusal: the emitter's own refusal when it named one.
    Other(Option<Box<fsl_package_base::EmitRefusal>>),
}

#[implements("FR-531-AC-68")]
fn not_admitted_emission(refusal: fsl_package_base::EmitRefusal) -> NotAdmitted {
    match refusal {
        fsl_package_base::EmitRefusal::Cancelled { cause } => {
            NotAdmitted::EmitterCancelled(cause)
        }
        fsl_package_base::EmitRefusal::Stopped(stop) => match *stop {
            filament_exact::Stop::Cancelled { cause } => NotAdmitted::EmitterCancelled(cause),
            stop => NotAdmitted::Other(Some(Box::new(
                fsl_package_base::EmitRefusal::Stopped(Box::new(stop)),
            ))),
        },
        refusal => NotAdmitted::Other(Some(Box::new(refusal))),
    }
}

#[cfg(test)]
mod emitter_cancellation_tests {
    use super::{not_admitted_emission, NotAdmitted};
    use filament_exact::CancelCause;
    use fsl_package_base::EmitRefusal;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-531-AC-68")]
    fn source_emitter_cancellation_keeps_its_acquisition_marker() {
        for refusal in [
            EmitRefusal::Cancelled {
                cause: CancelCause::Requested,
            },
            EmitRefusal::Stopped(Box::new(filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested,
            })),
        ] {
            assert!(matches!(
                not_admitted_emission(refusal),
                NotAdmitted::EmitterCancelled(CancelCause::Requested)
            ));
        }
    }
}

/// What stopped the strict read of a package.
#[derive(Clone, Debug)]
pub(crate) enum ReadStop {
    /// A stop with its own record. A storage denial of the read names
    /// `i2.read_storage_bytes`, which the route's storage setting is not.
    Storage(fsl_foundation::stop_record::StopRecord),
    /// Any other stop, which its cause names in full.
    Kernel(Stop),
}

impl ReadStop {
    #[implements("FR-255-AC-51")]
    fn new(stop: Stop) -> Self {
        if !matches!(
            stop,
            Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. })
        ) {
            return Self::Kernel(stop);
        }
        match fsl_foundation::stop_record::StopRecord::from_kernel(
            stop,
            fsl_foundation::Setting::I2ReadStorageBytes.name(),
        ) {
            Ok(record) => Self::Storage(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => Self::Kernel(stop),
        }
    }

    /// The request's failure for this stop.
    pub(crate) fn into_stage(self) -> StageFailure<AnalyzeRefusal> {
        match self {
            Self::Storage(record) => {
                StageFailure::Refused(AnalyzeRefusal::Document(AdmissionFailure::Recorded(record)))
            }
            Self::Kernel(stop) => StageFailure::Stopped(stop),
        }
    }

    /// The incomplete result of an item whose read this stop ended.
    pub(crate) fn into_incomplete(self) -> fsl_replay::IncompleteCause {
        match self {
            Self::Storage(record) => fsl_replay::IncompleteCause::Stopped {
                stop: Box::new(record),
            },
            Self::Kernel(stop) => incomplete_stop(stop),
        }
    }

    /// The analyze refusal that carries this stop.
    pub(crate) fn into_refusal(self) -> AnalyzeRefusal {
        AnalyzeRefusal::Document(match self {
            Self::Storage(record) => AdmissionFailure::Recorded(record),
            Self::Kernel(stop) => AdmissionFailure::Stopped(stop),
        })
    }
}

impl From<ReadStop> for fsl_eval::simulation::ExpansionFailure {
    fn from(stop: ReadStop) -> Self {
        match stop {
            ReadStop::Storage(record) => record.into(),
            ReadStop::Kernel(stop) => stop.into(),
        }
    }
}

/// `package` emitted and read back through the strict reader against
/// `packages`, under the request's `cancel`.
pub(crate) fn read_package<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    cancel: &Cancel,
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_temporal_selections(package, packages, emit, limits, &[], cancel)
}

/// Read the source package under its checked acquisition's clock selections.
#[implements("FR-940-AC-21", "FR-621-AC-31")]
pub(crate) fn read_package_with_temporal_selections<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    selections: &[fsl_package_base::TemporalClockSelection],
    cancel: &Cancel,
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_graph(package, packages, emit, limits, selections, cancel).0
}

/// Read the source acquisition once, retaining its canonical graph if only
/// configured temporal clock selections prevent emission from completing.
#[implements("FR-940-AC-21", "FR-621-AC-31", "FR-531-AC-68")]
pub(crate) fn read_package_with_graph<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    selections: &[fsl_package_base::TemporalClockSelection],
    cancel: &Cancel,
) -> (
    Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted>,
    Option<fsl_package_base::EmissionGraph>,
) {
    let Ok(identity) = LibraryName::new(package.checked().package_name()) else {
        return (Err(NotAdmitted::Other(None)), None);
    };
    let emission = match emit_selected_for_analysis(package, selections, emit, cancel) {
        fsl_package_base::AnalysisEmission::Complete(emission) => std::sync::Arc::new(emission),
        fsl_package_base::AnalysisEmission::GraphOnly { graph, refusal } => {
            return (
                Err(NotAdmitted::Other(Some(Box::new(refusal)))),
                Some(graph),
            );
        }
        fsl_package_base::AnalysisEmission::Refused(refusal) => {
            return (Err(not_admitted_emission(refusal)), None);
        }
    };
    let read = fsl_package::read_evaluation_emission_under(
        package,
        &emission,
        identity,
        packages,
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
        cancel,
    )
    .map_err(|refusal| {
        let typed = fsl_package::PackageAdmissionRefusal::of_import_view(&refusal, None);
        // A missing import names its identity from the exact bytes refused
        // by the read, under the same clock selections.
        let typed = match typed {
            Some(typed) if typed.code == Code::MissingImport => {
                fsl_package::PackageAdmissionRefusal::of_import_view(
                    &refusal,
                    Some(emission.package().bytes()),
                )
            }
            other => other,
        };
        typed.map_or_else(
            || {
                NotAdmitted::Other(match &refusal {
                    fsl_package::ImportViewRefusal::Emission { refusal, .. } => refusal.clone(),
                    _ => None,
                })
            },
            |typed| match typed.reader_failure.as_deref() {
                Some(fsl_package::PackageAdmissionReaderFailure::Stopped(stop)) => {
                    NotAdmitted::Stopped(ReadStop::new(stop.clone()))
                }
                Some(_) | None => NotAdmitted::Refused(typed),
            },
        )
    });
    (read, None)
}

/// The one strict read of a run's package, borrowed by every item that
/// needs the admitted package or its bytes.
#[derive(Clone, Copy)]
pub(crate) struct Shared<'r> {
    /// The package as the strict reader admitted it, with what it was read
    /// from and under.
    pub(crate) read: fsl_package::SourceRead<'r>,
    /// The bytes that were read.
    pub(crate) emitted: &'r EmittedPackage,
    authored_induction_handoff: &'r dyn SourceAuthoredInductionHandoff,
}

impl<'r> Shared<'r> {
    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub(crate) fn of(
        read: &'r fsl_package::AdmittedPackageRead<'_>,
        domain_packages: &'r ModelPackageInput,
        selections: &'r [fsl_package_base::TemporalClockSelection],
        authored_induction_handoff: &'r dyn SourceAuthoredInductionHandoff,
    ) -> Self {
        Self {
            read: fsl_package::SourceRead::new(read, domain_packages, selections),
            emitted: read.emission().package(),
            authored_induction_handoff,
        }
    }
}

/// The provider items of one backend over one package, in request order.
type Group<'g, 'w> = (
    &'g Engine,
    &'g WorkPackage<'w>,
    Vec<(RequestIndex, &'g ProviderWork<'w>)>,
);

/// What stopped the items whose package emission `stop` ended: the route's
/// record of it, or the stop itself when it has no record.
fn emission_stop(exec: &EvalContext<'_>, stop: Stop) -> ReadStop {
    match exec.portable_stop(stop, None) {
        Ok(record) => ReadStop::Storage(*record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => ReadStop::Kernel(stop),
    }
}

/// The stop assigned to an item whose package could not be emitted.
#[derive(Clone, Debug)]
enum SettledEmissionStop {
    /// The caller, strict reader, or a kernel bound stopped the route.
    Ordinary(ReadStop),
    /// The package's original source-use owner denied its first unpaid visit.
    Producer {
        stop: fsl_foundation::stop_record::StopRecord,
        locus: fsl_semantics::check::SourceUseLocus,
    },
}

impl SettledEmissionStop {
    fn incomplete(self) -> fsl_replay::IncompleteCause {
        match self {
            Self::Ordinary(stop) => stop.into_incomplete(),
            Self::Producer { stop, locus } => fsl_replay::IncompleteCause::StoppedAtProducer {
                stop: Box::new(stop),
                producer_locus: locus,
            },
        }
    }
}

/// Construct the common typed stop for a source-use ceiling, preserving the
/// producer arena position separately from the ordinary stop fields.
pub(crate) fn source_use_limit_stop(
    limit: fsl_foundation::diagnostic::LimitExceeded,
) -> fsl_foundation::stop_record::StopRecord {
    use fsl_foundation::diagnostic::LimitKind;
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};

    let (cause, unit) = match limit.setting().kind() {
        LimitKind::StepBudget => (StopCause::SearchLimit, StopUnit::Count),
        LimitKind::LogicalStorage => (StopCause::StorageLimit, StopUnit::Bytes),
        _ => unreachable!("source-use owner uses only its registered work and storage limits"),
    };
    StopRecord::named_limit(
        cause,
        limit.setting().name(),
        limit.configured_bound(),
        limit.actual(),
        unit,
    )
    .expect("registered source-use settings construct bounded stop records")
}

/// Send one FSpec FR-331 request to each external provider that `items`
/// route to, after routing and negotiation (FR-635), and return each item's
/// answer. Nothing is sent once `cancel` has fired: `run` settles every
/// item of a cancelled handle `incomplete`.
#[implements("FR-1065-AC-9", "FR-968-AC-5", "FR-290-AC-11", "FSpec-FR-347-AC-2")]
pub(crate) fn settle_items(
    engines: &Engines,
    items: &[AnalyzeItem<'_>],
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Settled, fsl_foundation::budget::OutputAdmissionFailure> {
    let mut settled = Settled::new();
    if cancel.cause().is_some() {
        return Ok(settled);
    }
    // The items of each backend and package, in request order.
    let mut groups: Vec<Group<'_, '_>> = Vec::new();
    for (engine, index, work) in items.iter().filter_map(|item| item.provider_route(engines)) {
        if work.selection.is_err() {
            continue;
        }
        if let Some(refusal) = work.selection.obligation_refusal(engine.descriptor()) {
            settled.insert(index, Err(refusal));
            continue;
        }
        let same = |group: &&mut (&Engine, &WorkPackage<'_>, _)| {
            group.0.id() == engine.id() && group.1.same(&work.package)
        };
        match groups.iter_mut().find(same) {
            Some(group) => group.2.push((index, work)),
            None => groups.push((engine, &work.package, vec![(index, work)])),
        }
    }
    for (engine, package, members) in groups {
        let Some(provider) = engine.provider() else {
            continue;
        };
        let mut routed = Vec::new();
        let mut targets = Vec::new();
        let mut value_max_cases = BTreeMap::new();
        let mut smt_run = Vec::new();
        let mut induction_check = BTreeMap::new();
        let mut indices = Vec::new();
        for (index, work) in &members {
            match (&work.routed, work.selection.target()) {
                (Some(item), Some(target)) => {
                    let mut local = match item.at_index(
                        RequestIndex::new(routed.len()),
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(local) => local,
                        Err(stop) => {
                            settled.insert(*index, Err(Refusal::Incomplete(incomplete_stop(stop))));
                            continue;
                        }
                    };
                    if matches!(&target, ProviderTarget::Value(value) if value.induction().is_some())
                    {
                        local.restrict_to_induction(|id| engines.get(id).map(Engine::descriptor));
                        induction_check.insert(local.index(), work.induction_check);
                    }
                    if let Some(limit) = work.value_max_cases {
                        value_max_cases.insert(local.index(), limit);
                    }
                    routed.push(local);
                    targets.push(target);
                    smt_run.push(work.smt_run);
                    indices.push(*index);
                }
                _ => {
                    settled.insert(
                        *index,
                        Err(Refusal::Failed(
                            InternalFault::new("external-provider", "routed-request-item")
                                .catalog_code(),
                        )),
                    );
                }
            }
        }
        if routed.is_empty() {
            continue;
        }
        let Some((_, first)) = members.first() else {
            continue;
        };
        let owned;
        let (bytes, dependencies, checked, source_read) = match package {
            WorkPackage::Admitted(admitted) => (
                PackageBytes {
                    bytes: &admitted.bytes,
                    name: admitted.checked.name(),
                },
                Some(admitted.dependencies.clone()),
                admitted.checked,
                None,
            ),
            WorkPackage::Checked(package) => {
                let (bytes, read) = match first.shared {
                    Some(shared) => (PackageBytes::of(shared.emitted), shared.read.admitted()),
                    None => {
                        match read_package(package, first.packages, first.emit, first.read, cancel)
                        {
                            Ok(read) => {
                                owned = read;
                                (
                                    PackageBytes::of(owned.emission().package()),
                                    owned.admitted(),
                                )
                            }
                            Err(failure) => {
                                // A read or an emission the caller's bounds,
                                // storage or cancel stopped is its items'
                                // incomplete result, not a package that did
                                // not emit.
                                let stop = match failure {
                                    NotAdmitted::Stopped(stop) => {
                                        Some(SettledEmissionStop::Ordinary(stop))
                                    }
                                    NotAdmitted::EmitterCancelled(cause) => {
                                        Some(SettledEmissionStop::Ordinary(emission_stop(
                                            exec,
                                            filament_exact::Stop::Cancelled { cause },
                                        )))
                                    }
                                    NotAdmitted::Other(Some(refusal)) => match *refusal {
                                        fsl_package_base::EmitRefusal::UseLocationLimit {
                                            limit,
                                            locus,
                                        } => Some(SettledEmissionStop::Producer {
                                            stop: source_use_limit_stop(limit),
                                            locus,
                                        }),
                                        fsl_package_base::EmitRefusal::Stopped(stop) => {
                                            Some(SettledEmissionStop::Ordinary(emission_stop(
                                                exec, *stop,
                                            )))
                                        }
                                        fsl_package_base::EmitRefusal::Cancelled { cause } => {
                                            Some(SettledEmissionStop::Ordinary(emission_stop(
                                                exec,
                                                filament_exact::Stop::Cancelled { cause },
                                            )))
                                        }
                                        _ => None,
                                    },
                                    NotAdmitted::Other(None) | NotAdmitted::Refused(_) => None,
                                };
                                for index in indices {
                                    let refusal =
                                        stop.clone().map_or(Refusal::NotEmitted, |stop| {
                                            Refusal::Incomplete(stop.incomplete())
                                        });
                                    settled.insert(index, Err(refusal));
                                }
                                continue;
                            }
                        }
                    }
                };
                (
                    bytes,
                    crate::analyze::dependency_packages(package, first.emit),
                    read,
                    Some(fsl_package::BarePackage::new(read)),
                )
            }
        };
        let graph = match WireGraph::read_package_bytes_bounded(
            bytes.bytes(),
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(graph) => graph,
            Err(fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop)) => {
                for index in indices {
                    settled.insert(
                        index,
                        Err(Refusal::Incomplete(incomplete_stop(stop.clone()))),
                    );
                }
                continue;
            }
            Err(fsl_package_base::wire_id::BoundedWireGraphError::Graph(_)) => {
                for index in indices {
                    settled.insert(index, Err(Refusal::NotEmitted));
                }
                continue;
            }
        };
        let Some(dependencies) = dependencies else {
            for index in indices {
                settled.insert(index, Err(Refusal::NotEmitted));
            }
            continue;
        };
        let induction = match induction::bindings(
            &targets,
            &indices,
            package,
            source_read.as_ref(),
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(induction) => induction,
            Err(fsl_eval::simulation::ExpansionFailure::Stopped(stop)) => {
                for index in indices {
                    settled.insert(
                        index,
                        Err(Refusal::Incomplete(crate::analyze::stop_cause(&stop))),
                    );
                }
                continue;
            }
            Err(failure) => {
                for index in indices {
                    let refusal = match &failure {
                        fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                            Refusal::Allocation {
                                requested: *requested_bytes,
                                location: None,
                            }
                        }
                        fsl_eval::simulation::ExpansionFailure::Fault(code) => {
                            Refusal::Failed(*code)
                        }
                        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                            Refusal::Incomplete(crate::analyze::stop_cause(record))
                        }
                    };
                    settled.insert(index, Err(refusal));
                }
                continue;
            }
        };
        let limits = engines.options().provider_limits;
        let projected_rows = targets.iter().try_fold(0usize, |total, target| {
            let rows = match target {
                ProviderTarget::Composition(_) => 1,
                _ => target
                    .temporal_projection()
                    .map_or(0, temporal::TemporalProviderItem::projected_rows),
            };
            total.checked_add(rows).ok_or_else(provider_capacity_stop)
        });
        let wire_storage = match projected_rows
            .and_then(|rows| {
                provider_wire_storage_bound(bytes, &dependencies, &routed, rows, exec.bounds())
            })
            .and_then(|bytes| exec.builder().reserve(bytes))
        {
            Ok(lease) => lease,
            Err(stop) => {
                for index in indices {
                    settled.insert(
                        index,
                        Err(Refusal::Incomplete(incomplete_stop(stop.clone()))),
                    );
                }
                continue;
            }
        };
        let wire = match provider_request_wire(
            bytes,
            &dependencies,
            &graph,
            &routed,
            &targets,
            limits,
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(wire) => wire,
            Err(ProviderWireError::Stop(stop)) => {
                for index in indices {
                    settled.insert(
                        index,
                        Err(Refusal::Incomplete(incomplete_stop(stop.clone()))),
                    );
                }
                continue;
            }
            Err(ProviderWireError::Graph) => {
                for index in indices {
                    settled.insert(index, Err(Refusal::NotEmitted));
                }
                continue;
            }
            Err(ProviderWireError::Wire) => {
                for index in indices {
                    settled.insert(index, Err(Refusal::NotEmitted));
                }
                continue;
            }
        };
        let request = ProviderRequest {
            evidence_mode,
            induction,
            batch: std::sync::Arc::new(()),
            dependencies,
            package: bytes,
            checked,
            authored_induction_handoff: match package {
                WorkPackage::Admitted(admitted) => Some(admitted.handoff),
                WorkPackage::Checked(_) => first
                    .shared
                    .and_then(|shared| shared.authored_induction_handoff.handoff()),
            },
            graph: &graph,
            items: routed,
            targets,
            value_max_cases,
            smt_run,
            induction_check,
            manifest: engines.registrations().collect(),
            descriptor: engine.descriptor(),
            limits,
            exec: exec.execution(),
            wire,
            _wire_storage: wire_storage,
        };
        let answers = provider.settle(&request, cancel, output_admission)?;
        // Result admission (FR-968 "Result admission"): one answer per routed
        // item, at the item's local index, for the item's kind. An answer
        // list longer than the routed items cannot be aligned, so every item
        // of the request settles `unrouted-item`.
        let aligned = answers.len() <= indices.len();
        let mut answers = answers.into_iter();
        for (local_position, index) in indices.into_iter().enumerate() {
            let local_index = RequestIndex::new(local_position);
            let Some(kind) = request.items.get(local_position).map(RequirementItem::kind) else {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            };
            let defect = |cause| {
                ProviderAnswer::new(local_index, kind, ProviderVerdict::ToolFailed { cause })
            };
            let admitted = if aligned {
                match answers.next() {
                    None => defect(ToolFailure::MissingTerminalRecord),
                    Some(answer)
                        if answer
                            .accounting
                            .validate_identity(
                                local_index,
                                fsl_replay::outcome::accounting::AccountingSettlement::Result,
                            )
                            .is_err() =>
                    {
                        defect(ToolFailure::UnroutedItem)
                    }
                    Some(answer) if answer.kind != kind => defect(ToolFailure::UnadvertisedKind),
                    Some(answer) if answer.smt_tool_unavailable.is_some() => {
                        let admitted =
                            answer
                                .smt_tool_unavailable
                                .as_ref()
                                .is_some_and(|evidence| {
                                    evidence.index == local_index
                                        && answer.accounting.tool() == evidence.prior_tool.as_ref()
                                });
                        if request.linked_smt_target(local_index) && admitted {
                            Ok(answer)
                        } else {
                            defect(ToolFailure::UnroutedItem)
                        }
                    }
                    Some(answer)
                        if !request.accepts_temporal_smt(local_index, &answer)
                            || !request.accepts_refinement_smt(local_index, &answer)
                            || !request.accepts_hyper_smt(local_index, &answer) =>
                    {
                        defect(ToolFailure::UnroutedItem)
                    }
                    Some(answer) if !request.accepts_evidence(local_index, index, &answer) => {
                        defect(ToolFailure::UnroutedItem)
                    }
                    Some(answer) => Ok(answer),
                }
            } else {
                defect(ToolFailure::UnroutedItem)
            };
            let admitted = admitted.and_then(|mut answer| {
                if request
                    .admit_smt_cross_check_tool(local_index, &mut answer)
                    .is_err()
                {
                    return defect(ToolFailure::UnroutedItem);
                }
                Ok(answer)
            });
            let answer = match admitted {
                Ok(answer) => answer,
                Err(_) => {
                    settled.insert(
                        index,
                        Err(Refusal::Failed(CatalogCode::new(
                            "invalid_result",
                            "invalid-value",
                        ))),
                    );
                    continue;
                }
            };
            let refusal_request_position = match answer.plugin.as_ref() {
                Some(ProviderPluginInput::EntryRefusal { refusal, .. }) => Some(refusal.item_index),
                Some(
                    ProviderPluginInput::Terminal { .. }
                    | ProviderPluginInput::ResultRefusal { .. }
                    | ProviderPluginInput::Diagnostic(_)
                    | ProviderPluginInput::ScalarSmtInconclusive(_)
                    | ProviderPluginInput::InductionSelectionRefused(_),
                )
                | None => None,
            };
            // EntryRefusal.item_index is a provider-local request position.
            // ResultRefusal.result_index points into the provider's result
            // array; the answer's accounting identity above already binds it
            // to this request position, so these coordinates must stay apart.
            if refusal_request_position
                .is_some_and(|request_position| request_position != local_position)
            {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            }
            let mut answer = answer;
            if answer.accounting.rebind(index).is_err() {
                settled.insert(
                    index,
                    Err(Refusal::Failed(CatalogCode::new(
                        "invalid_result",
                        "invalid-value",
                    ))),
                );
                continue;
            }
            settled.insert(index, Ok(answer));
        }
    }
    Ok(settled)
}

/// Settle a provider item from its answer: a refusal of its target first,
/// then the refusal its request settled, then the verdict, whose
/// counterexample is replayed before it is anything but a candidate.
#[implements("FR-1044-AC-14", "FR-281-AC-27")]
pub(crate) fn finish(
    work: ProviderWork<'_>,
    settled: Option<Result<ProviderAnswer, Refusal>>,
    cancel: &Cancel,
    engine: &Engine,
    exec: &fsl_eval::context::EvalContext<'_>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<EngineReport, crate::analyze::AnalyzeRefusal> {
    let settled = match settled {
        Some(Ok(ProviderAnswer {
            smt_tool_unavailable: Some(cause),
            cross_check,
            accounting,
            kind,
            ..
        })) => {
            let Ok(index) = usize::try_from(accounting.request_index()) else {
                return Ok(EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                    "invalid_result",
                    "invalid-value",
                ))));
            };
            let terminal = apply_optional_cross_check(
                cause
                    .cause
                    .terminal(RequestIndex::new(index), kind, engine.id().clone()),
                cross_check,
            );
            return Ok(account_report(
                admitted_owner_result(terminal, None),
                accounting,
            ));
        }
        settled => settled,
    };
    let composition = matches!(work.selection, ProviderSelection::Composition(_, _));
    let mut contract = None;
    let mut composition_scope = None;
    let mut universe_selectors = &[][..];
    let target = match work.selection {
        ProviderSelection::Temporal(target) => {
            return temporal::finish(&target, settled, engine, exec, output)
        }
        ProviderSelection::Refinement(target) => {
            return refinement::finish(&target, settled, engine, exec)
        }
        ProviderSelection::Hyper(target) => {
            return hyper::finish(&target, settled, engine, exec, output)
        }
        ProviderSelection::Value(Ok(target), value) => Some((*target, value)),
        ProviderSelection::Value(Err(ValueCheckSelection::NoForm), _)
        | ProviderSelection::Contract(
            Err(fsl_replay::contract_check::ContractSelection::NoForm),
            _,
            _,
        ) => {
            return Ok(EngineReport::Refused(crate::analyze::invalid_input()));
        }
        ProviderSelection::Value(Err(ValueCheckSelection::MissingNode), _)
        | ProviderSelection::Contract(
            Err(
                fsl_replay::contract_check::ContractSelection::MissingNode
                | fsl_replay::contract_check::ContractSelection::Unbound(_),
            ),
            _,
            _,
        ) => return Ok(EngineReport::Refused(crate::analyze::incomplete_input())),
        ProviderSelection::Value(Err(ValueCheckSelection::Fault(fault)), _)
        | ProviderSelection::Contract(
            Err(fsl_replay::contract_check::ContractSelection::Fault(fault)),
            _,
            _,
        ) => return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code()))),
        ProviderSelection::Value(Err(ValueCheckSelection::Stopped(stop)), _) => {
            return Ok(EngineReport::Refused(Refusal::Incomplete(
                crate::analyze::stop_cause(&stop),
            )));
        }
        // A contract and a composition have no value target to replay a
        // counterexample at: a `refuted` verdict is never accepted for them.
        ProviderSelection::Contract(Ok(request), selectors, value) => {
            contract = Some((*request, value));
            universe_selectors = selectors;
            None
        }
        ProviderSelection::Composition(target, scope) => {
            composition_scope = match (&work.package, scope) {
                (WorkPackage::Checked(package), None) => {
                    Some(CompositionScope::Source(*package, target.claim))
                }
                (WorkPackage::Admitted(_), Some(scope)) => {
                    Some(CompositionScope::Admitted(scope, target.claim))
                }
                (WorkPackage::Checked(_), Some(_)) | (WorkPackage::Admitted(_), None) => {
                    return Ok(EngineReport::Refused(Refusal::Failed(
                        InternalFault::new("composition-provider", "original-scope-not-retained")
                            .catalog_code(),
                    )));
                }
            };
            None
        }
    };
    let answer = match settled {
        Some(Ok(answer)) => answer,
        Some(Err(refusal)) => return Ok(EngineReport::Refused(refusal)),
        None => {
            return Ok(EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "engine-holds-provider").catalog_code(),
            )));
        }
    };
    let index = match work.routed.as_ref() {
        Some(item) => item.index(),
        None => {
            return Ok(EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "invalid_result",
                "invalid-value",
            ))));
        }
    };
    let verdict = (answer.verdict, answer.induction);
    let accounting = answer.accounting;
    let cross_check = answer.cross_check;
    if let Some(plugin) = answer.plugin {
        return Ok(match plugin {
            ProviderPluginInput::Terminal { value, diagnostic } => {
                match settle_plugin_terminal(
                    *value,
                    diagnostic.map(|diagnostic| *diagnostic),
                    index,
                    engine.id().clone(),
                ) {
                    Ok(report) => account_engine_report(
                        with_cross_check(EngineReport::Provider(Box::new(report)), cross_check),
                        accounting,
                    ),
                    Err(refusal) => EngineReport::Refused(*refusal),
                }
            }
            ProviderPluginInput::Diagnostic(diagnostic) => {
                match finish_supported(
                    verdict,
                    cancel,
                    engine,
                    target,
                    contract,
                    composition_scope,
                    composition,
                    index,
                    universe_selectors,
                    exec,
                    output,
                )? {
                    EngineReport::Provider(report) => account_report(
                        ProviderReport::Reported {
                            report,
                            diagnostic: *diagnostic,
                        },
                        accounting,
                    ),
                    refusal => refusal,
                }
            }
            ProviderPluginInput::ScalarSmtInconclusive(cause) => {
                let compare_solvers = !matches!(
                    &cause,
                    ScalarQueryInconclusiveCause::Vacuous
                        | ScalarQueryInconclusiveCause::DemandUnestablished
                );
                let record = scalar_smt_inconclusive_record(index, engine.id().clone(), cause);
                let record = if let Some(run) = cross_check.filter(|_| compare_solvers) {
                    apply_cross_check(record, run)
                } else {
                    record
                };
                account_report(admitted_owner_result(record, None), accounting)
            }
            ProviderPluginInput::InductionSelectionRefused(refusal) => {
                let unsupported = matches!(refusal, InductionSelectionRefusal::Unsupported);
                let reason = match refusal {
                    InductionSelectionRefusal::Selection(_) => "induction-selection",
                    InductionSelectionRefusal::NoInduction => "induction-declaration-missing",
                    InductionSelectionRefusal::Unsupported => "induction-capability",
                    InductionSelectionRefusal::PackageMismatch => "induction-package-mismatch",
                };
                let mut detail = serde_json::Map::new();
                detail.insert("form".to_owned(), reason.into());
                let record = if unsupported {
                    TerminalRecord::disposition_unsupported_by(
                        index,
                        Some(engine.id().clone()),
                        fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        detail,
                    )
                } else {
                    TerminalRecord::disposition_invalid_request_by(
                        index,
                        Some(engine.id().clone()),
                        CatalogCode::new("invalid_runtime_input", "invalid-value"),
                        detail,
                    )
                };
                EngineReport::Provider(Box::new(admitted_owner_result(record, None)))
            }
            input @ (ProviderPluginInput::ResultRefusal { .. }
            | ProviderPluginInput::EntryRefusal { .. }) => {
                match settle_plugin_input(input, index, engine.id().clone()) {
                    Ok(report) => account_report(report, accounting),
                    Err(refusal) => EngineReport::Refused(*refusal),
                }
            }
        });
    }
    let report = finish_supported(
        verdict,
        cancel,
        engine,
        target,
        contract,
        composition_scope,
        composition,
        index,
        universe_selectors,
        exec,
        output,
    )?;
    Ok(account_engine_report(
        with_cross_check(report, cross_check),
        accounting,
    ))
}

fn account_report(
    report: ProviderReport,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
) -> EngineReport {
    EngineReport::Provider(Box::new(ProviderReport::Accounted {
        report: Box::new(report),
        accounting,
    }))
}

#[implements("FR-621-AC-50")]
fn account_engine_report(
    report: EngineReport,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
) -> EngineReport {
    match report {
        EngineReport::Provider(report)
            if matches!(report.as_ref(), ProviderReport::InductionUnsupported { .. }) =>
        {
            EngineReport::Provider(report)
        }
        EngineReport::Provider(report) => {
            EngineReport::Provider(Box::new(ProviderReport::Accounted { report, accounting }))
        }
        report @ EngineReport::Refused(
            Refusal::Incomplete(_)
            | Refusal::Failed(_)
            | Refusal::Allocation { .. }
            | Refusal::NativeReplayAllocation(_),
        ) if accounting.cross_check_tool().is_some() => report.with_accounting(Ok(accounting)),
        refusal => refusal,
    }
}

#[cfg(test)]
mod late_alternate_accounting_tests {
    use super::*;
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-50")]
    fn native_checker_stop_retains_attributed_alternate_and_primary_stop() {
        let index = RequestIndex::new(7);
        let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result).unwrap();
        accounting
            .set_cross_check_tool(crate::analyze::BackendTool::new("z3", "4.16.0").unwrap())
            .unwrap();
        assert!(matches!(
            account_engine_report(
                EngineReport::Refused(unsupported_temporal_smt_form("solver-subject")),
                accounting.clone(),
            ),
            EngineReport::Refused(Refusal::UnsupportedWithDetail(_, _))
        ));
        let stopped = crate::analyze::items::kernel_stop_refusal(Stop::Cancelled {
            cause: filament_exact::CancelCause::Deadline,
        });
        let EngineReport::Accounted {
            original,
            accounting,
            ..
        } = account_engine_report(EngineReport::Refused(stopped), accounting)
        else {
            panic!("checked execution accounting must accompany the native stop");
        };
        assert!(matches!(
            *original,
            EngineReport::Refused(Refusal::Incomplete(fsl_replay::IncompleteCause::Stopped { stop }))
                if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
        let accounting = accounting.unwrap();
        let cross_check = accounting.cross_check_tool().unwrap();
        assert_eq!(
            (accounting.request_index(), cross_check.version()),
            (7, "4.16.0")
        );
    }
}

fn with_cross_check(
    report: EngineReport,
    cross_check: Option<fsl_replay::CrossCheckRun>,
) -> EngineReport {
    match (report, cross_check) {
        (EngineReport::Provider(report), Some(run)) => {
            EngineReport::Provider(Box::new(ProviderReport::CrossChecked { report, run }))
        }
        (report, _) => report,
    }
}

#[implements("FR-1065-AC-6", "FR-1065-AC-8")]
pub(crate) fn apply_cross_check(
    record: TerminalRecord,
    run: fsl_replay::CrossCheckRun,
) -> TerminalRecord {
    match TerminalRecordCrossCheck::with_cross_check(record, run) {
        Ok(record) => record,
        Err(refused) => refused.record,
    }
}

#[implements("FR-1065-AC-6", "FR-1065-AC-8", "FR-1065-AC-9")]
fn scalar_smt_inconclusive_record(
    index: RequestIndex,
    backend: BackendId,
    cause: ScalarQueryInconclusiveCause,
) -> TerminalRecord {
    use fsl_replay::{IncompleteCause, InconclusiveCause, SolverStatus, TerminalRecord};
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    match cause {
        ScalarQueryInconclusiveCause::Cancelled(source)
        | ScalarQueryInconclusiveCause::Stopped(
            fsl_replay_base::outcome::label::Stop::Cancelled(source),
        ) => TerminalRecord::incomplete(index, backend, crate::analyze::interrupted_cause(source)),
        ScalarQueryInconclusiveCause::Stopped(fsl_replay_base::outcome::label::Stop::Stopped(
            record,
        )) => TerminalRecord::incomplete(index, backend, crate::analyze::stop_cause(&record)),
        ScalarQueryInconclusiveCause::Stopped(fsl_replay_base::outcome::label::Stop::Limit(_)) => {
            TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted)
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::MissingTool) => {
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay::UnavailabilityCause::SolverAbsent,
            )
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::MemoryEnforcementUnavailable) => {
            solver_unavailable_record(index, backend, "memory-enforcement-unavailable")
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::ProcessFailed) => {
            TerminalRecord::tool_failed(index, backend, fsl_replay::ToolFailure::Crash)
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::StoppedAtWallClockLimit) => {
            TerminalRecord::incomplete(index, backend, fsl_replay::IncompleteCause::TimedOut)
        }
        ScalarQueryInconclusiveCause::Solver(
            SolverStatus::StoppedAtInputLimit | SolverStatus::StoppedAtOutputLimit,
        ) => TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted),
        ScalarQueryInconclusiveCause::Solver(
            status @ (SolverStatus::StoppedAtStepLimit { .. }
            | SolverStatus::StoppedAtQueryTimeLimit { .. }),
        ) => match status.request_limit_stop() {
            Some(stop) => TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::Stopped {
                    stop: Box::new(stop),
                },
            ),
            None => TerminalRecord::failed(index, backend),
        },
        ScalarQueryInconclusiveCause::Solver(SolverStatus::Cancelled) => {
            TerminalRecord::incomplete(
                index,
                backend,
                crate::analyze::interrupted_cause(filament_exact::CancelCause::Requested),
            )
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::Sat | SolverStatus::Unsat) => {
            TerminalRecord::failed(index, backend)
        }
        ScalarQueryInconclusiveCause::Model(
            ScalarSmtModelFailure::TooManyBytes
            | ScalarSmtModelFailure::TooComplex
            | ScalarSmtModelFailure::TooManyDigits
            | ScalarSmtModelFailure::Stopped(_),
        ) => TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted),
        ScalarQueryInconclusiveCause::ReplayParity => replay_parity_record(index, backend),
        ScalarQueryInconclusiveCause::Vacuous => {
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::KaniVacuousProof)
        }
        ScalarQueryInconclusiveCause::DemandCaseLimit(value) => TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::Stopped {
                stop: Box::new(ModelCheckLimit::ValueCheckMaxCases.stop_record(value, None)),
            },
        ),
        ScalarQueryInconclusiveCause::ReplayFault => TerminalRecord::failed(index, backend),
        ScalarQueryInconclusiveCause::Association
        | ScalarQueryInconclusiveCause::CrossCheckDisagreement
        | ScalarQueryInconclusiveCause::DemandUnestablished
        | ScalarQueryInconclusiveCause::Solver(
            SolverStatus::Unknown
            | SolverStatus::MalformedResponse
            | SolverStatus::StoppedAtMemoryLimit,
        )
        | ScalarQueryInconclusiveCause::Model(_) => TerminalRecord::inconclusive(
            index,
            backend,
            InconclusiveCause::SolverInconclusive {
                trace: None,
                replay: None,
            },
        ),
    }
}

pub(super) fn solver_unavailable_record(
    index: RequestIndex,
    backend: BackendId,
    reason: &'static str,
) -> TerminalRecord {
    let detail = serde_json::Map::from_iter([
        ("backend".to_owned(), backend.as_str().into()),
        ("reason".to_owned(), reason.into()),
    ]);
    TerminalRecord::disposition_unsupported_by(
        index,
        Some(backend),
        CatalogCode::new("unsupported_projection", "tool-unavailable"),
        detail,
    )
}

/// Settle owner-validated plugin input using FSL's routed item identity and
/// terminal constructors. No wire value or diagnostic is reconstructed.
#[implements("FR-281-AC-27", "FR-290-AC-8")]
fn settle_plugin_terminal(
    value: fsl_replay::TerminalValue,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
    index: RequestIndex,
    backend: BackendId,
) -> Result<ProviderReport, Box<Refusal>> {
    if matches!(
        value.native_value(),
        fsl_replay::TerminalValue::Declined { .. }
    ) && diagnostic.is_none()
    {
        return Err(Box::new(Refusal::Failed(
            InternalFault::new("external-provider", "decline-diagnostic-missing").catalog_code(),
        )));
    }
    let record = match value {
        fsl_replay::TerminalValue::Inconclusive(cause) => {
            TerminalRecord::from_plugin_inconclusive(index, backend, cause).map_err(|_| {
                Refusal::Failed(
                    InternalFault::new("external-provider", "plugin-terminal-not-a-refusal")
                        .catalog_code(),
                )
            })?
        }
        value => {
            TerminalRecord::from_plugin_refusal_value(index, backend, value).map_err(|_| {
                Refusal::Failed(
                    InternalFault::new("external-provider", "plugin-terminal-not-a-refusal")
                        .catalog_code(),
                )
            })?
        }
    };
    Ok(admitted_owner_result(record, diagnostic))
}

fn settle_plugin_input(
    plugin: ProviderPluginInput,
    index: RequestIndex,
    backend: BackendId,
) -> Result<ProviderReport, Box<Refusal>> {
    match plugin {
        ProviderPluginInput::ResultRefusal {
            refusal,
            result_index,
            received,
        } => Ok(plugin_result_refusal(
            refusal,
            index,
            backend,
            result_index,
            &received,
        )),
        ProviderPluginInput::EntryRefusal { refusal, received } => {
            Ok(plugin_entry_refusal(refusal, index, backend, &received))
        }
        ProviderPluginInput::Terminal { .. }
        | ProviderPluginInput::Diagnostic(_)
        | ProviderPluginInput::ScalarSmtInconclusive(_)
        | ProviderPluginInput::InductionSelectionRefused(_) => {
            unreachable!(
                "terminal and diagnostic-only plugin inputs are settled by their own paths"
            )
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-968-AC-6")]
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FR-1044-AC-14")]
fn finish_supported(
    answer: (ProviderVerdict, Option<induction::Evidence>),
    cancel: &Cancel,
    engine: &Engine,
    target: Option<(ValueTarget, filament_exact::ValueLimits)>,
    contract: Option<(
        crate::contract_check::ContractRequest<'_>,
        filament_exact::ValueLimits,
    )>,
    composition_scope: Option<CompositionScope<'_>>,
    composition: bool,
    index: RequestIndex,
    universe_selectors: &[fsl_semantics::model::observation::DocumentRef],
    exec: &fsl_eval::context::EvalContext<'_>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<EngineReport, crate::analyze::AnalyzeRefusal> {
    let (verdict, evidence) = answer;
    let budget = engine
        .max_cases()
        .unwrap_or(manifest::DEFAULT_MAX_CASES)
        .get();
    Ok(match target {
        Some((target, limits)) => {
            // The item's own route: its replay runs under the request's cancel
            // handle and the item's value limits.
            let root = crate::analyze::RouteRoot::new(limits, cancel);
            value::report(&target, verdict, evidence, &mut root.exec(), budget)
        }
        None => match verdict {
            ProviderVerdict::Proved => EngineReport::Provider(Box::new(ProviderReport::Proved)),
            ProviderVerdict::Unknown => EngineReport::Provider(Box::new(ProviderReport::Unknown)),
            ProviderVerdict::Failed { limit, cause } if limit.matches(cause) => {
                EngineReport::Provider(Box::new(ProviderReport::Failed(cause)))
            }
            ProviderVerdict::Failed { .. } => EngineReport::Refused(Refusal::Failed(
                InternalFault::new("external-provider", "limit-cause-mismatch").catalog_code(),
            )),
            ProviderVerdict::ProcessFailed { cause } => process_failure(cause),
            ProviderVerdict::ToolFailed { cause } => {
                EngineReport::Provider(Box::new(ProviderReport::Failed(cause)))
            }
            ProviderVerdict::TimedOut => EngineReport::Provider(Box::new(ProviderReport::TimedOut)),
            // FSpec FR-331-AC-63: a well-formed `interface-mismatch` is
            // admitted only when it equals the first mismatch the declaration
            // gives; any other is the reader's `invalid_result`.
            ProviderVerdict::Mismatch(claimed) if composition_scope.is_some() => {
                if let Some(scope) = composition_scope {
                    use fsl_replay::settle::mismatch::{
                        settle_package_interface_mismatch_bounded,
                        settle_source_interface_mismatch, MismatchSettlementRefusal,
                    };
                    let mut native_denial = None;
                    let issued = match scope {
                        CompositionScope::Source(package, claim) => {
                            settle_source_interface_mismatch(
                                index,
                                engine.id().clone(),
                                package,
                                &claim,
                                &claimed,
                                exec.bounds(),
                                exec.builder(),
                            )
                        }
                        CompositionScope::Admitted(scope, claim) => {
                            let result = settle_package_interface_mismatch_bounded(
                                index,
                                engine.id().clone(),
                                scope.package,
                                &claim,
                                &claimed,
                                scope.bounds,
                                scope.storage,
                            );
                            if let Err(MismatchSettlementRefusal::Package(
                                fsl_replay::settle::mismatch::PackageMismatchRefusal::Stopped(stop),
                            )) = &result
                            {
                                native_denial = Some(fsl_package_base::NativeRowError::stopped(
                                    stop.clone(),
                                    filament_contract_model::NativeJoinLocus {
                                        source:
                                            filament_contract_model::NativeJoinLocusSource::Package,
                                        form: "interface-mismatch",
                                    },
                                ));
                            }
                            result
                        }
                    };
                    match issued {
                        Ok(record) => EngineReport::Provider(Box::new(
                            ProviderReport::SettledMismatch(record, claimed),
                        )),
                        Err(MismatchSettlementRefusal::Retention { original, failure }) => {
                            return Err(
                                crate::analyze::AnalyzeRefusal::InterfaceMismatchRetention {
                                    original,
                                    failure,
                                },
                            );
                        }
                        Err(
                            MismatchSettlementRefusal::Selection
                            | MismatchSettlementRefusal::Witness,
                        ) => mismatch_not_admitted(),
                        Err(MismatchSettlementRefusal::Package(original)) => {
                            return Err(crate::analyze::AnalyzeRefusal::InterfaceMismatchPackage {
                                original,
                                denial: native_denial,
                            });
                        }
                    }
                } else {
                    mismatch_not_admitted()
                }
            }
            ProviderVerdict::Mismatch(_) => mismatch_not_admitted(),
            // A composition has no replay: its counterexample is not
            // replayable (FSpec FR-290 "Replay context").
            ProviderVerdict::Refuted { .. } if composition => EngineReport::Provider(Box::new(
                ProviderReport::ReplayRefused(fsl_foundation::Code::UnknownRequiredFeature),
            )),
            ProviderVerdict::Refuted { .. } => {
                EngineReport::Provider(Box::new(ProviderReport::ReplayParity))
            }
            ProviderVerdict::RefutedContract { counterexample } => match contract {
                Some((request, value)) => {
                    let root = crate::analyze::RouteRoot::new(value, cancel);
                    let mut exec = root.exec();
                    match crate::analyze::read_contract_item(
                        index,
                        engine.id().clone(),
                        request,
                        universe_selectors,
                        &counterexample,
                        &mut exec,
                    )? {
                        EngineReport::Contract(report) => {
                            EngineReport::Provider(Box::new(ProviderReport::Contract(report)))
                        }
                        report => report,
                    }
                }
                // A `contract-counterexample` belongs to an `operation-contract`
                // item only (FR-968 "Verdicts").
                None => EngineReport::Provider(Box::new(ProviderReport::ReplayParity)),
            },
            ProviderVerdict::RefutedUnusable { reason } => {
                EngineReport::Provider(Box::new(ProviderReport::Unusable(reason)))
            }
        },
    })
}

/// A candidate not independently admitted keeps the provider reader's exact
/// invalid-result pointer, including for a missing original composition scope.
#[implements("FSpec-FR-331-AC-63")]
fn mismatch_not_admitted() -> EngineReport {
    let mut detail = serde_json::Map::new();
    detail.insert("pointer".to_owned(), "/counterexample".into());
    EngineReport::Refused(Refusal::failed_with_detail(
        CatalogCode::new("invalid_result", "invalid-value"),
        detail,
    ))
}

fn process_failure(cause: ToolFailure) -> EngineReport {
    match cause {
        ToolFailure::Crash | ToolFailure::NonzeroExit => {
            EngineReport::Provider(Box::new(ProviderReport::Failed(cause)))
        }
        _ => EngineReport::Refused(Refusal::Failed(
            InternalFault::new("external-provider", "process-cause-mismatch").catalog_code(),
        )),
    }
}

/// The certification of a provider's proof no core checker re-checked (FSpec
/// FR-331, FR-354; FR-1052): a first-party provider is `uncertified` and a
/// third-party plugin `trusted`, whatever its transport.
#[implements("FR-1052-AC-18")]
fn certification(party: ProviderParty) -> Certification {
    match party {
        ProviderParty::FirstParty => Certification::Uncertified,
        ProviderParty::ThirdParty => Certification::Trusted,
    }
}

/// The `inconclusive`/`replay-parity` record of a provider refutation FSL
/// cannot confirm by replay.
fn replay_parity_record(index: RequestIndex, backend: BackendId) -> TerminalRecord {
    TerminalRecord::inconclusive(
        index,
        backend,
        InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::Verdicts {
            proved: fsl_replay::ReplayResultVerdict::from_category(
                filament_semantic_value::catalog::Category::Violation,
            ),
            replayed: fsl_replay::ReplayResultVerdict::from_category(
                filament_semantic_value::catalog::Category::Success,
            ),
        }),
    )
}

/// Settle the arm's report as the item's FR-331 terminal record, with the
/// counterexample a `refuted` item keeps.
#[implements("FR-1065-AC-6", "FR-1065-AC-8", "FR-968-AC-6")]
pub(crate) fn settle_record(
    report: ProviderReport,
    index: RequestIndex,
    backend: BackendId,
    party: ProviderParty,
) -> (TerminalRecord, Option<ProviderCounterexample>) {
    match report {
        ProviderReport::Accounted { report, .. } | ProviderReport::Reported { report, .. } => {
            settle_record(*report, index, backend, party)
        }
        ProviderReport::CrossChecked { report, run } => {
            let (record, counterexample) = settle_record(*report, index, backend, party);
            (apply_cross_check(record, run), counterexample)
        }
        ProviderReport::Admitted { record, .. } => (*record, None),
        ProviderReport::Proved => (
            TerminalRecord::proved_by_provider(index, backend, certification(party)),
            None,
        ),
        ProviderReport::AuthoredInduction(_) => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ProviderReport::InductionUnsupported { reason, role } => {
            let mut detail = serde_json::Map::new();
            detail.insert("form".to_owned(), reason.into());
            if let Some(role) = role {
                detail.insert("role".to_owned(), role.into());
            }
            (
                TerminalRecord::disposition_unsupported_by(
                    index,
                    Some(backend),
                    fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    detail,
                ),
                None,
            )
        }
        ProviderReport::Unknown => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ProviderReport::ReplayParity => (replay_parity_record(index, backend), None),
        ProviderReport::Unusable(reason) => (
            replay_parity_record(index, backend),
            Some(ProviderCounterexample::Unusable(reason)),
        ),
        ProviderReport::ReplayRefused(code) => (
            TerminalRecord::inconclusive(index, backend, InconclusiveCause::ReplayRefused(code)),
            None,
        ),
        ProviderReport::Failed(cause) => (TerminalRecord::tool_failed(index, backend, cause), None),
        ProviderReport::TimedOut => (
            TerminalRecord::incomplete(index, backend, fsl_replay::IncompleteCause::TimedOut),
            None,
        ),
        ProviderReport::Replayed(report) => {
            let (record, found) = crate::analyze::settlement::value(report, index, backend);
            (
                record,
                found.map(|found| ProviderCounterexample::Assignments(Box::new(found))),
            )
        }
        ProviderReport::Contract(report) => {
            let (record, found, _refusal) = *report;
            (
                record,
                found.map(|(found, wire)| {
                    ProviderCounterexample::Contract(crate::analyze::Spelled {
                        found: Box::new(found),
                        wire,
                    })
                }),
            )
        }
        ProviderReport::SettledMismatch(record, found) => (
            record,
            Some(ProviderCounterexample::Mismatch(Box::new(found))),
        ),
    }
}

/// FSpec FR-322 "Scope": `premises` with the ids of each `component-guarantee`
/// key written against the graph of that slot's component package, which the
/// request's `dependencies` carry. Assumptions remain the slot indices
/// derived from this composition's declaration.
#[ix_trace_rs::string_edge]
#[implements("FR-1044-AC-11", "FR-1044-AC-15")]
fn component_premises(
    graphs: &BTreeMap<String, WireGraph>,
    packages: &fsl_semantics::check::ComponentPackages,
    premises: &[serde_json::Value],
    assumptions: &[Vec<usize>],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<serde_json::Value>, ProviderWireError> {
    use fsl_package_base::wire_id::{component_key_held_bounded, key_subject_package};
    let mut assumed = assumptions.iter();
    premises
        .iter()
        .map(|premise| {
            let mut premise = premise.clone();
            if premise["role"] != "component-guarantee" {
                return Ok(premise);
            }
            let key = premise["key"].clone();
            let graph = key_subject_package(&key)
                .filter(|package| packages.holds_package(package))
                .and_then(|package| graphs.get(package))
                .ok_or(ProviderWireError::Wire)?;
            let expected = assumed.next().ok_or(ProviderWireError::Wire)?;
            premise["key"] = component_key_held_bounded(graph, &key, expected, bounds, storage)
                .map_err(provider_wire_graph_error)?;
            Ok(premise)
        })
        .collect()
}

#[cfg(test)]
mod request_storage_tests {
    use super::*;
    use fsl_route::request::RequirementItemParts;
    use ix_trace_rs::trace;

    /// A hundred items naming `backend`, with no text of their own.
    fn bare_items(
        exec: &fsl_eval::context::EvalContext<'_>,
        backend: &str,
    ) -> Vec<RequirementItem> {
        let role =
            filament_exact::Role::construct("claim".to_owned(), exec.bounds(), exec.builder())
                .expect("a bounded claim role");
        let origin = filament_exact::Origin::construct(role, 0, exec.bounds(), exec.builder())
            .expect("a bounded claim origin");
        (0..100)
            .map(|index| {
                RequirementItem::from_parts(
                    RequirementItemParts {
                        index: RequestIndex::new(index),
                        occurrence: OccurrenceKey::new(
                            crate::test_ids::node_key(b"claim"),
                            origin.clone(),
                        ),
                        kind: Capability::ValueValidity,
                        hybrid_dynamics: false,
                        task_product: false,
                        extent: ExtentClassification::Bounded,
                        unbounded: Vec::new(),
                        proof_bounds: Vec::new(),
                        subject_proof_bounds: Vec::new(),
                        model_subject: false,
                        result_bound: crate::test_ids::node_key(b"result"),
                        conversion_context: None,
                        path_condition: Vec::new(),
                        unsupported: None,
                        evidence: None,
                        options: BTreeMap::new(),
                    },
                    CandidateOutcome::UnknownBackend(BackendId::new(backend)),
                )
            })
            .collect()
    }

    /// The reservation for a batch of bare items covers the text each item
    /// writes and fits the default builder storage.
    #[test]
    #[trace("FR-255-AC-8")]
    fn a_hundred_bare_items_reserve_their_text_and_fit_builder_storage() {
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let package = PackageBytes {
            bytes: &[0; 4096],
            name: "p",
        };
        let reserve = |backend: &str| {
            let items = bare_items(&exec, backend);
            provider_wire_storage_bound(package, &[], &items, 0, exec.bounds())
                .expect("a representable bound")
        };
        let short = reserve("z3");
        let long = "z".repeat(1002);
        let reserved = reserve(&long);
        // Each item writes its backend twice.
        assert!(
            reserved - short >= 100 * 2 * 1000,
            "{short} then {reserved}"
        );
        let claim = crate::test_ids::node_key(b"claim");
        let written = 100 * (claim.package().len() + 2 * long.len());
        assert!(
            u64::try_from(written).is_ok_and(|written| reserved >= written),
            "{reserved} bytes reserved, {written} written"
        );
        assert!(
            short <= fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
            "100 items reserve {short} bytes"
        );
    }
}
