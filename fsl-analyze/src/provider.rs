// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-280's in-process provider boundary over the same admitted analyze request.

mod emission;
mod induction;
mod premises;
mod value;
pub(crate) use emission::{
    emit_selected, emit_selected_for_analysis, package_provision_for_analysis,
};
pub use induction::{InductionSelection, InductionSelectionRefusal};
use premises::rule_premises;

use crate::analyze::{
    analyze_bound, AnalyzeLimits, AnalyzeRefusal, Engines, ItemCounterexample, NegotiatedItem,
    SourceProvision, SubjectBinding,
};
use filament_exact::Cancel;
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_package::CheckedPackage;
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::CertificationPolicy;
use fsl_replay::ToolFailure;
use fsl_replay::{DeclineCode, ProofRefusalCause, TerminalRecord};
pub use fsl_replay::{
    HybridAnswer, HybridProvider, HybridSolveRequest, HybridVerdict, OptionRefusal,
    UnsupportedConstruct,
};
use fsl_semantics::check::capability_wire;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::capability::Capability;
use filament_contract_model::{
    CheckedModelOperationMeter, CheckedNativeTraversalBudget, CheckedOccurrence,
    CheckedTraversalBudget, CheckedTraversalCharge, NativeJoinBudget, NativeJoinChargeKind,
    NativeJoinLocus, NativeJoinLocusSource, SelectedSourceObjects, SelectedSourceOperations,
};
use filament_exact::NodeKey;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::{OccurrenceKey, Origin, Role};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use fsl_foundation::{BackendId, RequestIndex};
pub use fsl_package::{
    AdmittedOperationContract, BoundItem, EntryValue, EntryValueDomain, EntryValueSlot,
    EntryValues, ExportRefusal, PremiseTarget, PreservationEntryValues, ProofInputError, ProofJob,
    ProofJobRefusal, ProviderBoundItem, RulePremise,
};
use fsl_package::{EmitLimits, EmittedPackage};
use fsl_package_base::wire_id::WireGraph;
use fsl_replay::outcome::accounting::{AccountingRecord, AccountingSettlement};
use fsl_replay::planner::InterfaceMismatch;
use fsl_replay::value_check::{ValueCheckSelection, ValueTarget};
use fsl_replay::{Certification, InconclusiveCause, Value};
use fsl_route::request::{ExtentClassification, ItemKind, RequirementItem};
use fsl_route::{BackendDescriptor, CandidateOutcome, ProviderParty, Registry};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use serde_json::Value as JsonValue;

const SOURCE_CENSUS_LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "source_operation_census",
};

struct SourceCensusMeter<'a>(&'a mut NativeJoinBudget);

impl CheckedModelOperationMeter for SourceCensusMeter<'_> {
    fn remaining_work(&self) -> u64 {
        self.0.work_limit().saturating_sub(self.0.consumed().work)
    }

    fn charge_work(&mut self, work: u64) -> bool {
        self.0
            .accounted_charge(
                NativeJoinChargeKind::Work,
                u128::from(work),
                SOURCE_CENSUS_LOCUS,
            )
            .is_ok()
    }
}

fn source_owned_context(
    package: &filament_contract_model::CheckedPackageV2,
    context: &filament_contract_model::CheckedNodeId,
    claim: &OccurrenceKey,
    budget: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Result<bool, ProofInputError> {
    for node in &package.resolved_graph().nodes {
        CheckedNativeTraversalBudget::new(budget, cancel)
            .charge(CheckedTraversalCharge::Work {
                units: 1,
                locus: SOURCE_CENSUS_LOCUS,
            })
            .map_err(ProofInputError::Stopped)?;
        if &node.node_id == context {
            return Ok(matches!(
                node.owner.as_ref(),
                Some(filament_contract_model::CheckedNodeOwner::Source { .. })
            ));
        }
    }
    Err(ProofInputError::ProjectionUnavailable(claim.clone()))
}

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
    /// One request-scoped output owner shared by repeated document projections.
    output_admission: std::cell::RefCell<fsl_foundation::budget::OutputAdmission>,
}

#[cfg(test)]
mod scalar_smt_model_tests {
    use super::{parse_scalar_value, ScalarSexpParser};
    use filament_exact::{Integer, Value};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1065-AC-5")]
    fn scalar_model_reader_accepts_exact_large_signed_smt_values() {
        let source = "((p0 true) (p1 (- 1267650600228229401496703205376)))";
        let cancel = filament_exact::Cancel::new();
        let mut parser = ScalarSexpParser {
            text: source,
            offset: 0,
            nodes: 0,
            cancel: &cancel,
        };
        let parsed = parser.parse(0).expect("well-formed model").expect("model");
        assert_eq!(parser.skip_space(), source.len());
        let super::ScalarSexp::List(entries) = parsed else {
            panic!("model root is a list");
        };
        let super::ScalarSexp::List(pair) = &entries[1] else {
            panic!("value entry is a pair");
        };
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 100_000,
        });
        let decoded = parse_scalar_value(&pair[1], 4096, &mut owner)
            .expect("funded exact parse")
            .expect("integer model value");
        let Value::Integer(decoded) = decoded else {
            panic!("the model value is an exact integer")
        };
        let expected = "-1267650600228229401496703205376"
            .parse::<Integer>()
            .expect("exact integer");
        assert_eq!(decoded.to_string(), expected.to_string());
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
        crate::analyze::analyze_item(record, &self.counterexamples, &mut output_admission).map(Some)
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
        crate::analyze::analyze_document(
            &mut self.records,
            &self.counterexamples,
            &mut output_admission,
        )
        .map(|document| {
            document.with_diagnostics(self.diagnostics.iter().map(|(_, d)| d.clone()).collect())
        })
    }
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
            source_read: None,
        },
    ) {
        Ok(staged) => {
            let outcome = staged.into_value();
            ProviderResults {
                records: outcome.records,
                counterexamples: outcome.counterexamples,
                diagnostics: outcome.diagnostics,
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            work_units: limits.subject.meter.work_units,
                            output_bytes: fsl_package_base::internal::emit_limit_values(
                                &limits.subject.emit,
                            )
                            .0,
                        },
                    ),
                ),
            }
        }
        Err(failure) => {
            let (cause, diagnostic) = match failure {
                StageFailure::Refused(AnalyzeRefusal::EffectDecision(refusal)) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", refusal.cause().as_str()),
                ),
                StageFailure::Refused(AnalyzeRefusal::DiagnosticGrantRequired { .. }) => (
                    Some(ProofRefusalCause::InvalidInput),
                    CatalogCode::new("invalid_runtime_input", "missing-member"),
                ),
                StageFailure::Refused(AnalyzeRefusal::Provision(refusal)) => (
                    Some(ProofRefusalCause::IncompleteInput),
                    refusal.catalog_code(),
                ),
                StageFailure::Refused(AnalyzeRefusal::Package(refusal)) => (
                    Some(if refusal.code == Code::ResourceExhausted {
                        ProofRefusalCause::IncompleteInput
                    } else {
                        ProofRefusalCause::InvalidInput
                    }),
                    CatalogCode::new(refusal.code.as_str(), refusal.catalog_cause()),
                ),
                StageFailure::Refused(
                    AnalyzeRefusal::Binding(failure) | AnalyzeRefusal::Document(failure),
                ) => match failure {
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record) => {
                        (Some(ProofRefusalCause::InvalidInput), record.catalog)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                        (Some(ProofRefusalCause::IncompleteInput), record.catalog)
                    }
                    fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                        (None, fault.catalog_code())
                    }
                },
                _ => (
                    None,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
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
                output_admission: std::cell::RefCell::new(
                    fsl_foundation::budget::OutputAdmission::new(
                        fsl_foundation::budget::OutputAdmissionLimits {
                            work_units: limits.subject.meter.work_units,
                            output_bytes: fsl_package_base::internal::emit_limit_values(
                                &limits.subject.emit,
                            )
                            .0,
                        },
                    ),
                ),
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

/// A package the package route holds only as its admitted bytes (FR-850,
/// FR-940), with its dependency closure: all a provider request is built from
/// when no checked package exists.
#[derive(Debug)]
pub(crate) struct AdmittedProviderPackage<'a> {
    /// The package name its bytes declare.
    pub(crate) name: String,
    /// The admitted v2 bytes.
    pub(crate) bytes: Vec<u8>,
    /// The dependency closure by identity, each after its own dependencies.
    pub(crate) dependencies: Vec<fsl_replay::HybridProcessDependency>,
    /// The checked package retained by package preparation. Provider scope
    /// construction must use this admission context rather than reconstructing
    /// declarations from emitted package bytes.
    pub(crate) checked: &'a filament_contract_model::CheckedPackageV2,
}

/// The package a provider item's request is built from.
#[derive(Clone)]
enum WorkPackage<'a> {
    /// The checked package of the source route: its bytes are emitted and
    /// admitted back when the request is built.
    Checked(&'a CheckedPackage),
    /// The admitted bytes of the package route.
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
    induction: induction::Bindings,
    package: PackageBytes<'r>,
    admitted_package: Option<&'r filament_contract_model::CheckedPackageV2>,
    native_join: &'r std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    items: Vec<RequirementItem>,
    targets: Vec<ProviderTarget<'r>>,
    bound_items: Vec<Option<Result<BoundItem, ProviderBoundItemRefusal>>>,
    package_bound_items:
        Vec<Option<Result<AdmittedOperationContract<'r>, ProviderBoundItemRefusal>>>,
    manifest: Vec<&'r BackendDescriptor>,
    descriptor: &'r BackendDescriptor,
    limits: ProviderLimits,
    /// The node graph of `package`, which writes each node as the
    /// document-held id those bytes give it (FSpec FR-322 "Operand index
    /// segments").
    graph: WireGraph,
    /// The package's dependency closure, each after the dependencies it
    /// imports (FSpec FR-331 `request.dependencies`).
    dependencies: Vec<fsl_replay::HybridProcessDependency>,
    checked_dependencies: Vec<&'r filament_contract_model::CheckedPackageV2>,
    entries: Vec<PreparedEntryValues>,
    replay_requests: Vec<Option<&'r fsl_replay::contract_check::ContractReplayRequest<'r>>>,
    model_contexts: Vec<Option<Result<ProviderModelContext<'r>, ProviderModelContextRefusal>>>,
    claim_loci: Vec<Option<OccurrenceKey>>,
}

impl<'r> ProviderRequest<'r> {
    /// The exact checked package already retained by request preparation.
    #[implements("FR-940-AC-28")]
    pub fn checked_package(&self) -> Option<&'r fsl_package::CheckedPackageV2> {
        self.admitted_package
    }

    /// The same native-join ledger used by command preparation and package
    /// admission; no budget is copied or synthesized from provider limits.
    pub fn native_join(&self) -> &std::sync::Mutex<filament_contract_model::NativeJoinBudget> {
        self.native_join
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

    /// The strict package owner used to project this request's checked facts.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn admitted_package(&self) -> Option<&filament_contract_model::CheckedPackageV2> {
        self.admitted_package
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

    /// The checked entry values for this request position, grouped by
    /// operation when the invariant calls bound code.
    #[implements("FR-940-AC-28", "FSpec-FR-331-AC-95")]
    pub fn entry_values(&self, position: usize) -> Option<&EntryValues> {
        self.entries.get(position)?.values.as_ref()
    }

    /// The typed refusal when the checked entry projection is unavailable.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn proof_input_error(&self, position: usize) -> Option<&ProofInputError> {
        self.entries.get(position)?.projection_error.as_ref()
    }

    /// The rule-defined premises of the selected item, by checked occurrence and target.
    /// An empty slice means the checked selection has no rule premises.
    #[implements("FSpec-FR-485-AC-2", "FSpec-FR-485-AC-13")]
    pub fn rule_premises(&self, position: usize) -> Option<&[RulePremise]> {
        self.entries.get(position)?.rule_premises.as_deref()
    }

    /// The shared proof inputs for this selected request position.
    ///
    /// The returned job borrows the admitted package, values, premises,
    /// dependency closure, and initial cases already retained by preparation.
    /// Direct FR-307 source bindings remain available through [`Self::bound_item`];
    /// invariant operation links are represented in the job's binding field.
    pub fn proof_job(
        &self,
        position: usize,
    ) -> Option<Result<ProofJob<'_>, ProviderProofJobRefusal<'_>>> {
        let package = self.admitted_package?;
        let target = self.targets.get(position)?;
        let prepared = self.entries.get(position)?;
        if let Some(error) = prepared.projection_error.as_ref() {
            return Some(Err(ProviderProofJobRefusal::Input(error)));
        }
        let obligation = prepared.obligation.as_ref()?;
        let entries = prepared.values.as_ref()?;
        let premises = prepared.rule_premises.as_deref()?;
        if let Some(Err(refusal)) = self.bound_item(position) {
            return Some(Err(ProviderProofJobRefusal::BoundItem(refusal)));
        }
        let invariant = matches!(
            target,
            ProviderTarget::Contract(claim)
                if matches!(claim.subject(), fsl_replay::contract_check::ContractSubject::Invariant { .. })
        );
        let initial = match self.model_contexts.get(position).and_then(Option::as_ref) {
            Some(Ok(context)) => context.initial_cases(),
            Some(Err(error)) => {
                return Some(Err(ProviderProofJobRefusal::ModelContext(error)));
            }
            None if invariant => return None,
            None => &[],
        };
        let binding = match self.bound_item(position) {
            Some(Ok(ProviderBoundItemView::InvariantOperations(
                ProviderBoundItem::InvariantOperations(operations),
            ))) => Some(ProviderBoundItem::InvariantOperations(operations)),
            Some(Ok(ProviderBoundItemView::Admitted(
                item @ ProviderBoundItem::AdmittedOperationContract(_),
            ))) => Some(item),
            _ => None,
        };
        Some(
            ProofJob::new(
                package,
                target.claim(),
                self.items.get(position)?.kind(),
                obligation,
                entries,
                binding,
                None,
                premises,
                &self.checked_dependencies,
                initial,
            )
            .map_err(ProviderProofJobRefusal::Job),
        )
    }

    /// Authenticated invariant operation bindings at this request position.
    /// The bindings borrow the groups used by the entry-value reader.
    #[implements("FR-307-AC-7")]
    pub fn bound_item(
        &self,
        position: usize,
    ) -> Option<Result<ProviderBoundItemView<'_>, &ProviderBoundItemRefusal>> {
        let bound = self.bound_items.get(position)?;
        if let Some(bound) = bound.as_ref() {
            return Some(match bound {
                Ok(bound) => Ok(ProviderBoundItemView::Bound(bound)),
                Err(refusal) => Err(refusal),
            });
        }
        let ProviderTarget::Contract(claim) = self.targets.get(position)? else {
            return None;
        };
        if self.admitted_package.is_some() {
            if matches!(
                claim.subject(),
                fsl_replay::contract_check::ContractSubject::Invariant { .. }
            ) {
                let links = self.entry_values(position)?.preservation();
                return Some(Ok(ProviderBoundItemView::InvariantOperations(
                    ProviderBoundItem::InvariantOperations(links),
                )));
            }
            if !claim.bound() {
                return None;
            }
            return self
                .package_bound_items
                .get(position)?
                .as_ref()
                .map(|result| {
                    result
                        .as_ref()
                        .map(|binding| {
                            ProviderBoundItemView::Admitted(
                                ProviderBoundItem::AdmittedOperationContract(*binding),
                            )
                        })
                        .map_err(|refusal| refusal)
                });
        }
        if !matches!(
            claim.subject(),
            fsl_replay::contract_check::ContractSubject::Invariant { .. }
        ) {
            return None;
        }
        let operations = self.entry_values(position)?.preservation();
        Some(Ok(ProviderBoundItemView::InvariantOperations(
            ProviderBoundItem::InvariantOperations(operations),
        )))
    }

    /// The exact claim locus retained from the selected item.
    #[implements("FSpec-FR-834-AC-5")]
    pub fn claim_locus(&self, position: usize) -> Option<&OccurrenceKey> {
        self.claim_loci.get(position)?.as_ref()
    }

    /// The prepared replay request also used by FSL's result reader.
    pub fn contract_replay_request(
        &self,
        position: usize,
    ) -> Option<&fsl_replay::contract_check::ContractReplayRequest<'r>> {
        self.replay_requests.get(position)?.as_ref().copied()
    }

    /// Prepared checked model state and operation parameter identities.
    pub fn model_context(
        &self,
        position: usize,
    ) -> Option<Result<&ProviderModelContext<'r>, &ProviderModelContextRefusal>> {
        self.model_contexts
            .get(position)?
            .as_ref()
            .map(Result::as_ref)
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

    /// The caller's FSpec FR-462 limits for this provider.
    pub fn limits(&self) -> ProviderLimits {
        self.limits
    }

    /// The provider deadline: FR-331 `request.deadline_ms`.
    pub fn deadline_ms(&self) -> u64 {
        self.limits.deadline_ms
    }
}

/// One selected item’s directly exported binding or canonical preservation
/// operation links.
#[derive(Clone, Copy)]
pub enum ProviderBoundItemView<'a> {
    /// A direct FR-307 bound item.
    Bound(&'a BoundItem),
    /// Core’s typed invariant-operation binding view.
    InvariantOperations(ProviderBoundItem<'a>),
    /// A borrowed binding joined from the admitted package's typed records.
    Admitted(ProviderBoundItem<'a>),
}

/// Why a ProviderRequest has no binding result for one item.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProviderBoundItemRefusal {
    /// Preserve the source exporter’s exact refusal.
    Export(ExportRefusal),
}

impl From<ExportRefusal> for ProviderBoundItemRefusal {
    fn from(value: ExportRefusal) -> Self {
        Self::Export(value)
    }
}

/// One operation's parameter identities, in the model's declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProviderOperationParameters {
    /// The checked operation frame.
    pub operation_node: filament_contract_model::CheckedNodeId,
    /// The checked invariant context.
    pub context: filament_contract_model::CheckedNodeId,
    /// The declaring model type.
    pub declaring: filament_exact::EffectiveId,
    /// The declared operation name.
    pub name: String,
    /// Parameter identities in signature order.
    pub parameters: Vec<String>,
}

/// Model state and names projected from the exact prepared replay request.
pub struct ProviderModelContext<'r> {
    replay_request: &'r fsl_replay::contract_check::ContractReplayRequest<'r>,
    initial_cases: Vec<fsl_package::InitialCase>,
    state_shape: fsl_eval::simulation::model::StateRecordShape,
    operations: Vec<ProviderOperationParameters>,
}

impl ProviderModelContext<'_> {
    /// The retained replay request.
    pub fn replay_request(&self) -> &fsl_replay::contract_check::ContractReplayRequest<'_> {
        self.replay_request
    }

    /// The checked subject used by FSL's replay reader.
    pub fn checked_subject(&self) -> &fsl_replay::CheckedSubject<'_> {
        &self.replay_request.subject
    }

    /// The receiver's canonical object reference, if the context has one.
    pub fn receiver_reference(&self) -> Option<&JsonValue> {
        self.initial_cases.first()?.context_object()
    }

    /// The receiver state record from the admitted initial state.
    pub fn receiver_state(&self) -> &JsonValue {
        &self
            .initial_cases
            .first()
            .expect("provider model context has an admitted initial state")
            .state()
    }

    /// The admitted initial cases in the checked system's original order.
    pub fn initial_cases(&self) -> &[fsl_package::InitialCase] {
        &self.initial_cases
    }

    /// The checked shape of state records for this context.
    pub fn state_shape(&self) -> &fsl_eval::simulation::model::StateRecordShape {
        &self.state_shape
    }

    /// Bound operation links and parameter identities in checked order.
    pub fn operations(&self) -> &[ProviderOperationParameters] {
        &self.operations
    }
}

/// Why the exact prepared model context could not be read.
#[derive(Debug)]
pub enum ProviderModelContextRefusal {
    /// Cancellation stopped the projection.
    Cancelled(filament_exact::CancelCause),
    /// Admission refused the same prepared subject.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// State enumeration refused.
    InitialState(fsl_eval::simulation::ExpansionStop),
    /// The model has no initial state.
    NoInitialState,
    /// The context state shape was unavailable.
    StateShape,
    /// The state or receiver reference could not be spelled.
    StateRecord(fsl_eval::simulation::model::ContractStateError),
    /// The checked census and retained preservation links differ.
    OperationCensus,
    /// An operation's parameter identities were unavailable.
    OperationParameters,
}

/// A typed preparation failure while assembling a request-position proof job.
#[derive(Debug)]
pub enum ProviderProofJobRefusal<'a> {
    /// The checked entry or obligation projection refused.
    Input(&'a ProofInputError),
    /// The selected item has a typed FR-307 binding refusal.
    BoundItem(&'a ProviderBoundItemRefusal),
    /// The exact prepared model context refused.
    ModelContext(&'a ProviderModelContextRefusal),
    /// The package and typed facts did not form one checked handoff.
    Job(ProofJobRefusal),
}

fn provider_model_context<'r>(
    replay: &'r fsl_replay::contract_check::ContractReplayRequest<'r>,
    request: &crate::contract_check::ContractRequest<'_>,
    checked_package: Option<&filament_contract_model::CheckedPackageV2>,
    graph: &WireGraph,
    bound_item: Option<&ProviderBoundItemView<'_>>,
    cancel: &Cancel,
) -> Result<Option<ProviderModelContext<'r>>, ProviderModelContextRefusal> {
    use fsl_eval::simulation::TransitionSystem as _;
    use fsl_replay::contract_check::ContractSubject;

    let ContractSubject::Invariant { context, .. } = request.claim.subject() else {
        return Ok(None);
    };
    let links = match bound_item {
        Some(ProviderBoundItemView::InvariantOperations(
            ProviderBoundItem::InvariantOperations(links),
        )) => *links,
        Some(ProviderBoundItemView::Bound(_))
        | Some(ProviderBoundItemView::InvariantOperations(ProviderBoundItem::Bound(_)))
        | Some(ProviderBoundItemView::InvariantOperations(
            ProviderBoundItem::AdmittedOperationContract(_),
        ))
        | Some(ProviderBoundItemView::Admitted(_)) => {
            return Err(ProviderModelContextRefusal::OperationCensus);
        }
        None => &[],
    };
    if let Some(cause) = cancel.cause() {
        return Err(ProviderModelContextRefusal::Cancelled(cause));
    }
    let model_request =
        fsl_replay_certificate_check::certificate::subject::subject_simulation(&replay.subject);
    let system = fsl_eval::simulation::model::ModelSystem::new_with_cancel(model_request, cancel)
        .map_err(ProviderModelContextRefusal::Admission)?;
    if let Some(cause) = cancel.cause() {
        return Err(ProviderModelContextRefusal::Cancelled(cause));
    }
    let context_key = system
        .declaration_key_of_type(context)
        .ok_or(ProviderModelContextRefusal::StateShape)?;
    let state_shape = system
        .contract_state_shape(&context_key)
        .ok_or(ProviderModelContextRefusal::StateShape)?;
    let package = checked_package.ok_or(ProviderModelContextRefusal::StateShape)?;
    let context_node = context_node_id(package, graph, &request.subject.input, context)
        .ok_or(ProviderModelContextRefusal::StateShape)?;
    if links
        .iter()
        .any(|link| link.binding.context != context_node)
    {
        return Err(ProviderModelContextRefusal::OperationCensus);
    }
    let mut initial = system.initial_iter();
    let mut initial_cases = Vec::new();
    loop {
        if let Some(cause) = cancel.cause() {
            return Err(ProviderModelContextRefusal::Cancelled(cause));
        }
        let Some(state) = initial.next() else {
            break;
        };
        let state = state.map_err(ProviderModelContextRefusal::InitialState)?;
        let objects = system
            .objects_of(&state)
            .map_err(ProviderModelContextRefusal::InitialState)?;
        let receiver = objects
            .into_iter()
            .find(|object| object.object_type() == context);
        let context_object = receiver
            .as_ref()
            .map(|object| {
                system
                    .contract_context_object(&context_key, Some(object))
                    .map_err(ProviderModelContextRefusal::StateRecord)
            })
            .transpose()?
            .flatten();
        let state = system
            .contract_state_record(state.state(), &context_key, receiver.as_ref(), &[])
            .map_err(ProviderModelContextRefusal::StateRecord)?;
        initial_cases.push(fsl_package::InitialCase::new(
            package,
            &context_node,
            context_object,
            state,
        ));
    }
    if initial_cases.is_empty() {
        return Err(ProviderModelContextRefusal::NoInitialState);
    }
    let operations = system.context_operations(context.clone());
    let package_view = fsl_package::BarePackage::new(package);
    let mut matched_operations = BTreeSet::new();
    let mut parameter_rows = Vec::with_capacity(links.len());
    for link in links {
        let (anchor_context, anchor_name) = package_view
            .operation_anchor(&link.anchor)
            .ok_or(ProviderModelContextRefusal::OperationCensus)?;
        if anchor_name != link.binding.operation.as_ref() {
            return Err(ProviderModelContextRefusal::OperationCensus);
        }
        let mut candidates = operations
            .iter()
            .enumerate()
            .filter(|(_, (declaring, name))| {
                name == &anchor_name
                    && context_node_id(package, graph, &request.subject.input, declaring).as_ref()
                        == Some(anchor_context)
            });
        let Some((index, (declaring, name))) = candidates.next() else {
            return Err(ProviderModelContextRefusal::OperationCensus);
        };
        if candidates.next().is_some() || !matched_operations.insert(index) {
            return Err(ProviderModelContextRefusal::OperationCensus);
        }
        let parameters = system
            .operation_parameter_identities(&declaring, &name)
            .ok_or(ProviderModelContextRefusal::OperationParameters)?;
        parameter_rows.push(ProviderOperationParameters {
            operation_node: link.operation_node.clone(),
            context: link.binding.context.clone(),
            declaring: declaring.clone(),
            name: name.clone(),
            parameters,
        });
    }
    Ok(Some(ProviderModelContext {
        replay_request: replay,
        initial_cases,
        state_shape,
        operations: parameter_rows,
    }))
}

fn checked_dependency_closure<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
) -> Vec<&'a filament_contract_model::CheckedPackageV2> {
    let mut pending: Vec<_> = package
        .direct_dependencies()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    let mut seen = BTreeSet::new();
    let mut dependencies = Vec::new();
    while let Some(dependency) = pending.pop() {
        let identity = std::ptr::from_ref(dependency) as usize;
        if !seen.insert(identity) {
            continue;
        }
        dependencies.push(dependency);
        pending.extend(
            dependency
                .direct_dependencies()
                .collect::<Vec<_>>()
                .into_iter()
                .rev(),
        );
    }
    dependencies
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
}

/// Why the selected scalar query could not be encoded.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ScalarQueryEncodingRefusal {
    /// The original request's shared funding owner refused encoding work or bytes.
    #[error("output admission refused: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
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
    /// Native value evaluation returned an internal fault.
    ReplayFault,
    /// Cancellation stopped preparation or replay.
    Cancelled(filament_exact::CancelCause),
}

/// The scalar query's first-party terminal and the optional Z3 observation.
#[derive(Clone, Debug)]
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
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
}

/// Authenticate one completed primary invocation and its optional Z3 run
/// before interpreting any captured model, proof, or raw solver output.
#[implements("FR-1065-AC-5", "FR-1065-AC-6", "FR-1065-AC-8", "FR-1065-AC-9")]
pub fn settle_scalar_smt_query(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    evidence: &dyn ScalarSmtExecutionEvidence,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<ScalarQuerySettlement, fsl_foundation::budget::OutputAdmissionFailure> {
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
        fsl_replay::SolverStatus::Unsat => Ok(ScalarQuerySettlement::Proved { z3: z3_status }),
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
            let assignment = match decode_scalar_model(selection, model, output_admission, cancel)?
            {
                Ok(assignment) => assignment,
                Err(failure) => {
                    if failure == ScalarSmtModelFailure::Cancelled {
                        return Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::Cancelled(
                                cancel
                                    .cause()
                                    .unwrap_or(filament_exact::CancelCause::Requested),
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
            let replay_assignment_bytes = assignment
                .len()
                .saturating_mul(std::mem::size_of::<Value>());
            output_admission.admit_output_materialization(replay_assignment_bytes)?;
            match selection.target().evaluate(&assignment, cancel) {
                Ok(fsl_replay::value_check::ValueCheckVerdict::Violated(violation)) => {
                    output_admission.admit_output_materialization(replay_assignment_bytes)?;
                    match selection.target().replay(&assignment, &violation, cancel) {
                        Ok(Some(_)) => Ok(ScalarQuerySettlement::Refuted {
                            assignment,
                            z3: z3_status,
                        }),
                        Ok(None) => Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::ReplayParity,
                            z3: z3_status,
                        }),
                        Err(_) => Ok(ScalarQuerySettlement::Inconclusive {
                            cause: ScalarQueryInconclusiveCause::ReplayFault,
                            z3: z3_status,
                        }),
                    }
                }
                Ok(fsl_replay::value_check::ValueCheckVerdict::Stopped(
                    fsl_foundation::budget::BudgetStop::Cancelled(_),
                )) => Ok(ScalarQuerySettlement::Inconclusive {
                    cause: ScalarQueryInconclusiveCause::Cancelled(
                        cancel
                            .cause()
                            .unwrap_or(filament_exact::CancelCause::Requested),
                    ),
                    z3: z3_status,
                }),
                Ok(fsl_replay::value_check::ValueCheckVerdict::Stopped(_)) => {
                    Ok(ScalarQuerySettlement::Inconclusive {
                        cause: ScalarQueryInconclusiveCause::ReplayFault,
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

/// Settle authenticated scalar evidence directly into the existing provider
/// answer type. Codegen supplies only its private completed-run evidence.
#[implements("FR-1065-AC-5", "FR-1065-AC-6", "FR-1065-AC-8", "FR-1065-AC-9")]
pub fn settle_scalar_smt_provider_answer(
    selection: &ScalarQuerySelection<'_, '_>,
    query: &fsl_replay::ScalarSmtQuery,
    evidence: &dyn ScalarSmtExecutionEvidence,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<ProviderAnswer, fsl_foundation::budget::OutputAdmissionFailure> {
    let settled = settle_scalar_smt_query(selection, query, evidence, output_admission, cancel)?;
    let (verdict, inconclusive, z3_status) = match settled {
        ScalarQuerySettlement::Proved { z3 } => (ProviderVerdict::Proved, None, z3),
        ScalarQuerySettlement::Refuted { assignment, z3 } => (
            ProviderVerdict::Refuted {
                counterexample: assignment,
            },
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
                (!ordinary_unknown).then_some(cause),
                z3,
            )
        }
    };
    output_admission.admit_output_materialization(std::mem::size_of::<ProviderAnswer>())?;
    // This index is copied from an already admitted ProviderRequest item, so
    // constructing its existing accounting record cannot fail its index check.
    let mut answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        verdict,
    )
    .expect("the selected provider request index admits an accounting record");
    if let Some(cause) = inconclusive {
        answer = answer.with_plugin_input(ProviderPluginInput::ScalarSmtInconclusive(cause));
    }
    if evidence.z3().is_none() || z3_status == Some(fsl_replay::SolverStatus::MissingTool) {
        output_admission.admit_output_materialization(
            std::mem::size_of::<fsl_replay::CrossCheckRun>() + "z3".len(),
        )?;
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
        output_admission.admit_output_materialization(
            std::mem::size_of::<fsl_replay::CrossCheckRun>() + "z3".len(),
        )?;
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
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ProviderAnswer, fsl_foundation::budget::OutputAdmissionFailure> {
    let unsupported = match refusal {
        ScalarQueryEncodingRefusal::OutputAdmission(failure) => return Err(failure),
        ScalarQueryEncodingRefusal::Encoding(
            fsl_replay::ScalarSmtEncodingRefusal::Unsupported(_),
        ) => true,
        ScalarQueryEncodingRefusal::Encoding(_) => false,
    };
    output_admission.admit_output_materialization(std::mem::size_of::<ProviderAnswer>())?;
    let answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the selected provider request index admits an accounting record");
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
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ProviderAnswer, fsl_foundation::budget::OutputAdmissionFailure> {
    let message = "scalar query selection does not match the original provider item";
    output_admission.admit_output_materialization(
        std::mem::size_of::<ProviderAnswer>()
            + message.len()
            + "invalid-input".len()
            + Code::InvalidRequest.as_str().len(),
    )?;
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
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ProviderAnswer, fsl_foundation::budget::OutputAdmissionFailure> {
    let message = "scalar query binding does not match the original request selection";
    output_admission.admit_output_materialization(
        std::mem::size_of::<ProviderAnswer>()
            + message.len()
            + "invalid-input".len()
            + Code::InvalidRequest.as_str().len(),
    )?;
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
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ProviderAnswer, fsl_foundation::budget::OutputAdmissionFailure> {
    output_admission.admit_output_materialization(std::mem::size_of::<ProviderAnswer>())?;
    let answer = ProviderAnswer::new(
        selection.request_index(),
        Capability::ValueValidity,
        ProviderVerdict::Unknown,
    )
    .expect("the selected provider request index admits an accounting record");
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
    bytes: &[u8],
    owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> Result<Result<Vec<Value>, ScalarSmtModelFailure>, fsl_foundation::budget::OutputAdmissionFailure>
{
    if bytes.len() > SCALAR_MODEL_MAX_BYTES {
        return Ok(Err(ScalarSmtModelFailure::TooManyBytes));
    }
    if cancel.cause().is_some() {
        return Ok(Err(ScalarSmtModelFailure::Cancelled));
    }
    let Some(node_bound) = bytes
        .len()
        .checked_add(1)
        .filter(|n| *n <= SCALAR_MODEL_MAX_NODES)
    else {
        return Ok(Err(ScalarSmtModelFailure::TooComplex));
    };
    let scan_work = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    owner.admit_work(scan_work)?;
    let tree_bytes = node_bound.saturating_mul(std::mem::size_of::<ScalarSexp<'_>>() * 3);
    owner.admit_output_materialization(tree_bytes)?;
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
        cancel,
    };
    let root = match parser.parse(0) {
        Ok(Some(root)) if parser.skip_space() == model_text.len() => root,
        Err(ScalarSmtModelFailure::Cancelled) => {
            return Ok(Err(ScalarSmtModelFailure::Cancelled));
        }
        _ => return Ok(Err(ScalarSmtModelFailure::TooComplex)),
    };
    let ScalarSexp::List(entries) = root else {
        return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
    };
    let is_model = matches!(entries.first(), Some(ScalarSexp::Atom("model")));
    let entries = entries.into_iter().skip(if is_model { 1 } else { 0 });
    let parameters = selection.target().parameters();
    let assignment_bytes = parameters
        .len()
        .saturating_mul(std::mem::size_of::<Value>() + std::mem::size_of::<bool>());
    owner.admit_output_materialization(assignment_bytes)?;
    let mut assignment = Vec::with_capacity(parameters.len());
    let mut seen = vec![false; parameters.len()];
    for entry in entries {
        if cancel.cause().is_some() {
            return Ok(Err(ScalarSmtModelFailure::Cancelled));
        }
        owner.admit_work(1)?;
        let ScalarSexp::List(pair) = entry else {
            return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
        };
        let (name, value_sexp) = match pair.as_slice() {
            [ScalarSexp::Atom(name), value] => (*name, value),
            [ScalarSexp::Atom("define-fun"), ScalarSexp::Atom(name), ScalarSexp::List(args), ScalarSexp::Atom(sort), value]
                if args.is_empty() && matches!(*sort, "Int" | "Bool") =>
            {
                (*name, value)
            }
            _ => return Ok(Err(ScalarSmtModelFailure::NonIntegralValue)),
        };
        let Some(index) = name.strip_prefix('p').and_then(|n| n.parse::<usize>().ok()) else {
            return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
        };
        if index >= parameters.len() {
            return Ok(Err(ScalarSmtModelFailure::UnknownParameter));
        }
        if seen[index] {
            return Ok(Err(ScalarSmtModelFailure::DuplicateParameter));
        }
        let value = match parse_scalar_value(value_sexp, SCALAR_MODEL_MAX_DIGITS, owner)? {
            Ok(value) => value,
            Err(failure) => return Ok(Err(failure)),
        };
        match (parameters[index].domain(), &value) {
            (fsl_replay::value_check::ParameterDomain::Boolean, Value::Boolean(_))
            | (fsl_replay::value_check::ParameterDomain::Unbounded, Value::Integer(_))
            | (fsl_replay::value_check::ParameterDomain::Integers(Some(_)), Value::Integer(_)) => {}
            (fsl_replay::value_check::ParameterDomain::Integers(None), _) => {
                return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
            }
            (_, Value::Boolean(_)) => return Ok(Err(ScalarSmtModelFailure::WrongSort)),
            (_, Value::Integer(_)) => return Ok(Err(ScalarSmtModelFailure::WrongSort)),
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
    if !selection.target().admits(&assignment) {
        return Ok(Err(ScalarSmtModelFailure::OutOfDomain));
    }
    Ok(Ok(assignment))
}

fn parse_scalar_value(
    sexp: &ScalarSexp<'_>,
    digit_limit: usize,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Result<Value, ScalarSmtModelFailure>, fsl_foundation::budget::OutputAdmissionFailure> {
    match sexp {
        ScalarSexp::Atom("true") => Ok(Ok(Value::Boolean(true))),
        ScalarSexp::Atom("false") => Ok(Ok(Value::Boolean(false))),
        ScalarSexp::Atom(number) => parse_scalar_integer(number, false, digit_limit, owner),
        ScalarSexp::List(parts)
            if parts.len() == 2 && matches!(&parts[0], ScalarSexp::Atom("-")) =>
        {
            let ScalarSexp::Atom(number) = &parts[1] else {
                return Ok(Err(ScalarSmtModelFailure::NonIntegralValue));
            };
            parse_scalar_integer(number, true, digit_limit, owner)
        }
        _ => Ok(Err(ScalarSmtModelFailure::NonIntegralValue)),
    }
}

fn parse_scalar_integer(
    spelling: &str,
    negative: bool,
    digit_limit: usize,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Result<Value, ScalarSmtModelFailure>, fsl_foundation::budget::OutputAdmissionFailure> {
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
    let limbs = digits
        .len()
        .saturating_mul(10)
        .div_ceil(3)
        .div_ceil(32)
        .max(1);
    let initialized = limbs.saturating_mul(std::mem::size_of::<u32>());
    owner.admit_work(u64::try_from(digits.len().saturating_mul(limbs)).unwrap_or(u64::MAX))?;
    owner.admit_output_materialization(initialized)?;
    let magnitude = match digits.parse::<filament_exact::Integer>() {
        Ok(value) => value,
        Err(_) => return Ok(Err(ScalarSmtModelFailure::NonIntegralValue)),
    };
    let value = if negative { magnitude.neg() } else { magnitude };
    Ok(Ok(Value::Integer(value)))
}

struct ScalarSexpParser<'a, 'c> {
    text: &'a str,
    offset: usize,
    nodes: usize,
    cancel: &'c Cancel,
}

impl<'a, 'c> ScalarSexpParser<'a, 'c> {
    fn skip_space(&mut self) -> usize {
        while self.offset < self.text.len()
            && self.text.as_bytes()[self.offset].is_ascii_whitespace()
        {
            self.offset += 1;
        }
        self.offset
    }

    fn parse(&mut self, depth: usize) -> Result<Option<ScalarSexp<'a>>, ScalarSmtModelFailure> {
        if self.cancel.cause().is_some() {
            return Err(ScalarSmtModelFailure::Cancelled);
        }
        self.skip_space();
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
                self.skip_space();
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
        while self.offset < self.text.len()
            && !self.text.as_bytes()[self.offset].is_ascii_whitespace()
            && !matches!(self.text.as_bytes()[self.offset], b'(' | b')')
        {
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
    cancel: &Cancel,
) -> Result<fsl_replay::ScalarSmtQuery, ScalarQueryEncodingRefusal> {
    fsl_replay::encode_scalar_smt_query(selection.target(), limits, output_admission, cancel)
        .map_err(|failure| match failure {
            fsl_replay::ScalarSmtEncodingRefusal::OutputAdmission(failure) => {
                ScalarQueryEncodingRefusal::OutputAdmission(failure)
            }
            failure => ScalarQueryEncodingRefusal::Encoding(failure),
        })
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
        }
    }
}

impl serde::Serialize for ProviderRequest<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use base64::Engine as _;
        use serde::ser::{Error as _, SerializeMap as _};
        let component_graphs: BTreeMap<String, WireGraph> = self
            .dependencies
            .iter()
            .filter_map(|dependency| {
                Some((
                    dependency.identity.clone(),
                    WireGraph::read_package_bytes(&dependency.package).ok()?,
                ))
            })
            .collect();
        let items = self
            .items
            .iter()
            .zip(&self.targets)
            .map(|(item, target)| request_item_wire(&self.graph, &component_graphs, item, target))
            .collect::<Result<Vec<_>, _>>()
            .map_err(S::Error::custom)?;
        let mut dependencies: Vec<&fsl_replay::HybridProcessDependency> =
            self.dependencies.iter().collect();
        dependencies.sort_by(|left, right| left.identity.as_bytes().cmp(right.identity.as_bytes()));
        let dependencies: Vec<serde_json::Value> = dependencies
            .into_iter()
            .map(|dependency| {
                serde_json::json!({
                    "identity": dependency.identity,
                    "package": base64::engine::general_purpose::URL_SAFE_NO_PAD
                        .encode(&dependency.package),
                })
            })
            .collect();
        let mut map = serializer.serialize_map(Some(3 + usize::from(!dependencies.is_empty())))?;
        map.serialize_entry(
            "package",
            &base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(self.package.bytes()),
        )?;
        if !dependencies.is_empty() {
            map.serialize_entry("dependencies", &dependencies)?;
        }
        map.serialize_entry("deadline_ms", &self.limits.deadline_ms)?;
        map.serialize_entry("items", &items)?;
        map.end()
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
) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    let finite = match bound.bound() {
        FiniteBound::Cardinality { maximum } => {
            serde_json::json!({"type": "cardinality", "maximum": maximum})
        }
        FiniteBound::IntegerRange(interval) => serde_json::json!({
            "type": "integer-range",
            "lower": interval.lower().to_string(),
            "upper": interval.upper().to_string(),
        }),
        FiniteBound::Depth { maximum } => {
            serde_json::json!({"type": "depth", "maximum": maximum.get()})
        }
        FiniteBound::Variants { .. } => {
            return Err(serde_json::Error::custom(
                "a variants bound is a harness bound, never an FR-331 substitution",
            ));
        }
    };
    Ok(serde_json::json!({
        "domain": domain_key_wire(graph, bound.domain())?,
        "kind": bound.kind().map(DomainKind::to_wire),
        "bound": finite,
    }))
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
) -> Result<serde_json::Value, serde_json::Error> {
    use serde::ser::Error as _;
    let origin = item.occurrence().origin();
    let extent = match item.extent() {
        ExtentClassification::Bounded => serde_json::json!({
            "classification": "bounded",
            "bounds": item
                .proof_bounds()
                .iter()
                .map(|bound| proof_bound_wire(graph, bound))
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
                )?),
            );
            members.insert(
                "assumptions".to_owned(),
                serde_json::json!(composition.assumptions()),
            );
        }
    }
    Ok(wire)
}

/// What a provider reports for one item. Only `Refuted` carries evidence,
/// and FSL replays it before it counts (FR-281 "External provider arm").
#[derive(Clone, Debug)]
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

/// An FR-331 row joined to its counterexample in the actual linked dispatch.
#[derive(Debug)]
struct LinkedResult {
    entry: fsl_replay::planner::ResultEntry,
    counterexample: Option<JsonValue>,
    assignments: Option<Vec<fsl_replay::CanonicalAssignment>>,
}

#[derive(Debug)]
enum LinkedDisposition {
    RequiresBound { name: Option<String> },
    Unsupported(fsl_replay::outcome::ItemDiagnostic),
    InvalidRequest(fsl_replay::outcome::ItemDiagnostic),
}

enum LinkedValueReplay {
    Candidate(ValueReport),
    Refused(InternalFault),
    Unusable(UnusableCounterexample),
}

fn linked_value_assignment(
    target: &ValueTarget<'_>,
    assignments: &[fsl_replay::CanonicalAssignment],
) -> Result<Vec<Value>, UnusableCounterexample> {
    let parameters = target.parameters();
    if assignments.len() != parameters.len() {
        return Err(UnusableCounterexample::ClaimParameterUnassigned);
    }
    let mut values = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let mut matches = assignments
            .iter()
            .filter(|assignment| assignment.parameter == parameter.node());
        let Some(assignment) = matches.next() else {
            return Err(UnusableCounterexample::ClaimParameterUnassigned);
        };
        if matches.next().is_some() {
            return Err(UnusableCounterexample::AssignmentNotClaimParameter);
        }
        let Some(value) = linked_witness_value(parameter.domain(), &assignment.value) else {
            return Err(UnusableCounterexample::ParameterValueKindMismatch);
        };
        values.push(value);
    }
    if assignments.iter().any(|assignment| {
        !parameters
            .iter()
            .any(|parameter| parameter.node() == assignment.parameter)
    }) {
        return Err(UnusableCounterexample::AssignmentNotClaimParameter);
    }
    if !target.admits(&values) {
        return Err(UnusableCounterexample::ParameterValueKindMismatch);
    }
    Ok(values)
}

fn linked_witness_value(
    domain: &fsl_replay::value_check::ParameterDomain,
    witness: &fsl_replay::WitnessValue,
) -> Option<Value> {
    use fsl_replay::value_check::ParameterDomain;
    use fsl_replay::WitnessValue as Witness;
    match (domain, witness) {
        (ParameterDomain::Boolean, Witness::Boolean(value)) => Some(Value::Boolean(*value)),
        (ParameterDomain::Unbounded, Witness::Integer(value))
        | (ParameterDomain::Integers(Some(_)), Witness::Integer(value)) => {
            Some(Value::Integer((*value).into()))
        }
        (ParameterDomain::Unbounded, Witness::ExactInteger(value))
        | (ParameterDomain::Integers(Some(_)), Witness::ExactInteger(value)) => {
            Some(Value::Integer(value.clone()))
        }
        (
            ParameterDomain::Values(values),
            Witness::Enum {
                declaration,
                member,
            },
        ) => values.iter().find_map(|value| match value {
            Value::Enum(enum_member)
                if enum_member.variant().owner() == declaration
                    && enum_member.variant().case() == member =>
            {
                Some(value.clone())
            }
            _ => None,
        }),
        (
            ParameterDomain::Union(members),
            Witness::Union {
                declaration,
                member,
                components,
            },
        ) => {
            let (member_spec, component_domains) = members.iter().find(|(candidate, _)| {
                candidate.declaration() == declaration && candidate.identifier() == member
            })?;
            if component_domains.len() != components.len() {
                return None;
            }
            let payload = component_domains
                .iter()
                .zip(components)
                .map(|(domain, value)| linked_witness_value(domain, value))
                .collect::<Option<Vec<_>>>()?;
            Some(filament_exact::UnionValue::from_admitted(
                member_spec.clone(),
                payload,
            ))
        }
        _ => None,
    }
}

fn replay_linked_value(
    target: &ValueTarget<'_>,
    assignments: &[fsl_replay::CanonicalAssignment],
    cancel: &Cancel,
    budget: u64,
) -> LinkedValueReplay {
    let values = match linked_value_assignment(target, assignments) {
        Ok(values) => values,
        Err(reason) => return LinkedValueReplay::Unusable(reason),
    };
    // A linked assignment is only a witness candidate. The shared confirmer
    // evaluates and replays it; only its replay evidence can produce Refuted.
    match crate::value_check::confirm_reported(target, &values, cancel, budget) {
        Ok((outcome, _used)) => {
            let parameters = target
                .parameters()
                .iter()
                .map(|parameter| parameter.wire())
                .collect();
            LinkedValueReplay::Candidate(ValueReport::Found(
                outcome,
                parameters,
                target.claim().clone(),
            ))
        }
        Err(crate::value_check::ValueRefusal::Unsupported(form, reason)) => {
            LinkedValueReplay::Candidate(ValueReport::Unsupported(form, reason))
        }
        Err(crate::value_check::ValueRefusal::Fault(fault)) => LinkedValueReplay::Refused(fault),
        Err(crate::value_check::ValueRefusal::RequiresBound) => {
            LinkedValueReplay::Refused(InternalFault::new(
                "linked-value-replay",
                "reported-assignment-needs-unavailable-bound",
            ))
        }
    }
}

/// One provider answer in provider-local request order, carrying the existing
/// verdict, typed plugin input and shared accounting core together.
#[derive(Debug)]
pub struct ProviderAnswer {
    induction: Option<induction::Evidence>,
    kind: Capability,
    verdict: ProviderVerdict,
    plugin: Option<ProviderPluginInput>,
    linked: Option<Box<LinkedResult>>,
    disposition: Option<Box<LinkedDisposition>>,
    cross_check: Option<fsl_replay::CrossCheckRun>,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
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
            plugin: None,
            linked: None,
            disposition: None,
            cross_check: None,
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
    }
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
}

pub(crate) fn settle_report(
    mut report: ProviderReport,
    index: RequestIndex,
    backend: BackendId,
    party: ProviderParty,
) -> SettledProviderItem {
    let mut diagnostic = None;
    let mut accounting = None;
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
            ProviderReport::Admitted {
                record,
                diagnostic: found,
            } => {
                diagnostic = found.map(|diagnostic| *diagnostic).or(diagnostic);
                return SettledProviderItem {
                    record: *record,
                    counterexample: None,
                    diagnostic,
                    contract_refusal: None,
                    accounting,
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
                };
            }
            base => {
                let (record, counterexample) = settle_record(base, index, backend, party);
                return SettledProviderItem {
                    record,
                    counterexample,
                    diagnostic,
                    contract_refusal: None,
                    accounting,
                };
            }
        }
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
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    let record = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::ValueValidity);
    if let Some(record) = record {
        return Some(record.at_index(index));
    }
    let extent = crate::analyze::document::boolean_value_clause_extent(package, claim)?;
    let result_bound = package
        .checker_record()
        .semantic_graph()
        .node(claim.node().clone())?
        .semantic_type()?;
    Some(RequirementItem::value_clause(
        index,
        claim.clone(),
        &extent,
        result_bound,
        registry.candidates(Capability::ValueValidity, named),
    ))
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
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    Some(RequirementItem::value_clause(
        index,
        claim.clone(),
        extent,
        result_bound,
        registry.candidates(Capability::ValueValidity, named),
    ))
}

/// The FR-331 request item for an operation-contract claim, with candidates
/// computed from the current provider registrations (FR-968).
#[implements("FSpec-FR-331-AC-95")]
pub(crate) fn routed_contract_item<'d>(
    package: &CheckedPackage,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    let record = fsl_route::request::items_from_requirements(
        package.checker_record().requirements(),
        &registry,
        named,
    )
    .into_iter()
    .find(|item| item.occurrence() == claim && item.kind() == Capability::OperationContract);
    if let Some(record) = record {
        return Some(record.at_index(index));
    }
    if claim.origin().role().as_str() == "anchor" && claim.origin().ordinal() == 0 {
        let checker = package.checker_record();
        let frame = checker.operation_frame_by_anchor(claim.node().clone())?;
        let occurrence = OccurrenceKey::new(frame.frame(), frame.frame_origin().clone());
        let record = checker
            .requirements()
            .get_kind(&occurrence, Capability::OperationContract)?;
        return Some(RequirementItem::operation_contract_clause(
            index,
            claim.clone(),
            record.requirements().extent(),
            record.result_bound().node(),
            registry.candidates(Capability::OperationContract, named),
        ));
    }
    let extent = crate::analyze::document::boolean_value_clause_extent(package, claim)?;
    let result_bound = package
        .checker_record()
        .semantic_graph()
        .node(claim.node().clone())?
        .semantic_type()?
        .clone();
    Some(RequirementItem::operation_contract_clause(
        index,
        claim.clone(),
        &extent,
        result_bound,
        registry.candidates(Capability::OperationContract, named),
    ))
}

/// Build the routed operation-contract request from the admitted requirement.
#[implements("FR-940-AC-28", "FSpec-FR-331-AC-95")]
pub(crate) fn routed_package_contract_item<'d>(
    package: &fsl_package::BarePackage<'_>,
    registrations: impl IntoIterator<Item = &'d BackendDescriptor>,
    index: RequestIndex,
    claim: &OccurrenceKey,
    named: Option<&BackendId>,
) -> Option<RequirementItem> {
    let row = fsl_engine_arms::contract_check::package_contract_requirement(package, claim)?;
    let (record, extent) =
        crate::analyze::document::package_value::operation_contract_record(package, row)?;
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    Some(RequirementItem::operation_contract_clause(
        index,
        claim.clone(),
        &extent,
        package.node_key(&record.result_bound)?,
        registry.candidates(Capability::OperationContract, named),
    ))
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
    /// The command's shared native-join ledger.
    pub native_join: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    /// The claim's target.
    pub selection: Result<ValueTarget<'a>, ValueCheckSelection>,
}

/// A provider item's members, held by its [`AnalyzeItem`] until
/// [`settle_items`] sends its request.
pub(crate) struct ProviderWork<'a> {
    package: WorkPackage<'a>,
    native_join: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    shared: Option<Shared<'a>>,
    packages: &'a ModelPackageInput,
    routed: Option<RequirementItem>,
    emit: EmitLimits,
    read: fsl_package_base::V2ReadLimits,
    selection: ProviderSelection<'a>,
    prepared_replay: Option<fsl_replay::contract_check::ContractReplayRequest<'a>>,
}

/// The selected target retained until an external provider's verdict settles.
enum ProviderSelection<'a> {
    Composition(CompositionTarget, Option<PackageCompositionScope<'a>>),
    Value(Result<Box<ValueTarget<'a>>, ValueCheckSelection>),
    Contract(
        Result<
            Box<crate::contract_check::ContractRequest<'a>>,
            fsl_replay::contract_check::ContractSelection,
        >,
        &'a [fsl_semantics::model::observation::DocumentRef],
    ),
}

struct PackageCompositionScope<'a> {
    package: &'a fsl_package::BarePackage<'a>,
    budget: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
}

enum CompositionScope<'a> {
    Source(&'a CheckedPackage, OccurrenceKey),
    Admitted(PackageCompositionScope<'a>, OccurrenceKey),
}

impl ProviderSelection<'_> {
    fn is_err(&self) -> bool {
        match self {
            Self::Composition(_, _) => false,
            Self::Value(selection) => selection.is_err(),
            Self::Contract(selection, _) => selection.is_err(),
        }
    }

    fn target(&self) -> Option<ProviderTarget<'_>> {
        match self {
            Self::Composition(target, _) => Some(ProviderTarget::Composition(target)),
            Self::Value(Ok(target)) => Some(ProviderTarget::Value(target)),
            Self::Contract(Ok(request), _) => Some(ProviderTarget::Contract(&request.claim)),
            Self::Value(Err(_)) | Self::Contract(Err(_), _) => None,
        }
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
    provider_item_over(index, backend, input, None)
}

/// [`provider_item`] over the run's one strict read of its package, when the
/// run holds it.
pub(crate) fn provider_item_over<'a>(
    index: RequestIndex,
    backend: &BackendId,
    input: ProviderItemInput<'a>,
    shared: Option<Shared<'a>>,
) -> AnalyzeItem<'a> {
    let family = claim_family(input.package, ItemKind::Formula, input.claim);
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::ValueValidity,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(input.package),
            native_join: input.native_join,
            shared,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Value(input.selection.map(Box::new)),
            prepared_replay: None,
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
            native_join: input.native_join,
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Value(Ok(Box::new(input.target))),
            prepared_replay: None,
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
            native_join: std::sync::Arc::clone(&input.budget),
            shared: None,
            packages: input.packages,
            routed: input.routed,
            emit: input.emit,
            read: input.read,
            selection: ProviderSelection::Composition(
                input.target,
                Some(PackageCompositionScope {
                    package: input.package,
                    budget: input.budget,
                }),
            ),
            prepared_replay: None,
        },
    )
}

/// What [`package_composition_provider_item`] builds an item from.
pub(crate) struct PackageCompositionProviderInput<'a> {
    pub(crate) package: &'a fsl_package::BarePackage<'a>,
    pub(crate) budget: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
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
    pub(crate) native_join:
        std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    pub(crate) target: ValueTarget<'a>,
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
    native_join: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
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
) -> AnalyzeItem<'a> {
    let family = claim_family(package, ItemKind::Formula, claim);
    let prepared_replay = selection.as_ref().ok().and_then(|request| {
        crate::analyze::prepare_contract_replay_request(request, universe_selectors)
    });
    AnalyzeItem::new_with_provider(
        index,
        family,
        Capability::OperationContract,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Checked(package),
            native_join,
            shared,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Contract(selection.map(Box::new), universe_selectors),
            prepared_replay,
        },
    )
}

/// An operation-contract provider item over the original admitted package bytes.
#[allow(
    clippy::too_many_arguments,
    reason = "retain the negotiated item and admitted subject"
)]
#[implements("FR-940-AC-28", "FSpec-FR-331-AC-91")]
pub(crate) fn package_contract_provider_item<'a>(
    index: RequestIndex,
    backend: &BackendId,
    admitted: std::sync::Arc<AdmittedProviderPackage<'a>>,
    native_join: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    (routed, emit, read): (
        Option<RequirementItem>,
        EmitLimits,
        fsl_package_base::V2ReadLimits,
    ),
    packages: &'a ModelPackageInput,
    selection: Result<
        crate::contract_check::ContractRequest<'a>,
        fsl_replay::contract_check::ContractSelection,
    >,
    universe_selectors: &'a [fsl_semantics::model::observation::DocumentRef],
) -> AnalyzeItem<'a> {
    let prepared_replay = selection.as_ref().ok().and_then(|request| {
        crate::analyze::prepare_contract_replay_request(request, universe_selectors)
    });
    AnalyzeItem::new_with_provider(
        index,
        Some(filament_checked::model::capability::DeclarationFamily::StateModel),
        Capability::OperationContract,
        backend.as_str(),
        ProviderWork {
            package: WorkPackage::Admitted(admitted),
            native_join,
            shared: None,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Contract(selection.map(Box::new), universe_selectors),
            prepared_replay,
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
    native_join: std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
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
            native_join,
            shared,
            packages,
            routed,
            emit,
            read,
            selection: ProviderSelection::Composition(target, None),
            prepared_replay: None,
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
) -> Option<RequirementItem> {
    let mut registry = Registry::new();
    for descriptor in registrations {
        registry.register(descriptor.clone()).ok()?;
    }
    Some(RequirementItem::composition_clause(
        index,
        claim.clone(),
        registry.candidates(Capability::Composition, named),
    ))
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
) -> Result<EmittedPackage, NotAdmitted> {
    let read = read_package(package, packages, emit, limits)?;
    Ok(read.emission().package().clone())
}

/// Why a compiled package has no admitted read.
pub(crate) enum NotAdmitted {
    /// The strict reader refused the package it was given back: the typed
    /// refusal, with the reader's code, cause and pointer.
    Refused(fsl_package::PackageAdmissionRefusal),
    /// The strict reader's admitted allocation was refused by the host.
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
    /// The package did not emit, or the read failed for a reason that is no
    /// admission refusal: the emitter's own refusal when it named one.
    Other(Option<Box<fsl_package_base::EmitRefusal>>),
}

/// `package` emitted and read back through the strict reader against
/// `packages`.
pub(crate) fn read_package<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_temporal_selections(package, packages, emit, limits, &[])
}

/// Read the source package under its checked acquisition's clock selections.
#[implements("FR-940-AC-21", "FR-621-AC-31")]
pub(crate) fn read_package_with_temporal_selections<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted> {
    read_package_with_graph(package, packages, emit, limits, selections).0
}

/// Read the source acquisition once, retaining its canonical graph if only
/// configured temporal clock selections prevent emission from completing.
#[implements("FR-940-AC-21", "FR-621-AC-31")]
pub(crate) fn read_package_with_graph<'p>(
    package: &'p CheckedPackage,
    packages: &ModelPackageInput,
    emit: EmitLimits,
    limits: fsl_package_base::V2ReadLimits,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> (
    Result<fsl_package::AdmittedPackageRead<'p>, NotAdmitted>,
    Option<fsl_package_base::EmissionGraph>,
) {
    let Ok(identity) = LibraryName::new(package.checked().package_name()) else {
        return (Err(NotAdmitted::Other(None)), None);
    };
    let emission = match emit_selected_for_analysis(package, selections, emit) {
        fsl_package_base::AnalysisEmission::Complete(emission) => emission,
        fsl_package_base::AnalysisEmission::GraphOnly { graph, refusal } => {
            return (
                Err(NotAdmitted::Other(Some(Box::new(refusal)))),
                Some(graph),
            );
        }
        fsl_package_base::AnalysisEmission::Refused(refusal) => {
            return (Err(NotAdmitted::Other(Some(Box::new(refusal)))), None);
        }
    };
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        identity,
        packages,
        limits,
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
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
                Some(fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(failure)) => {
                    NotAdmitted::HostAllocationFailed(*failure)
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
    /// The exact admitted read, retaining its source emission and identity rows.
    pub(crate) admitted_read: &'r fsl_package::AdmittedPackageRead<'r>,
    /// The bytes that were read.
    pub(crate) emitted: &'r EmittedPackage,
}

impl<'r> Shared<'r> {
    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub(crate) fn of(
        read: &'r fsl_package::AdmittedPackageRead<'_>,
        domain_packages: &'r ModelPackageInput,
        selections: &'r [fsl_package_base::TemporalClockSelection],
    ) -> Self {
        Self {
            read: fsl_package::SourceRead::new(read, domain_packages, selections),
            admitted_read: read,
            emitted: read.emission().package(),
        }
    }
}

/// The provider items of one backend over one package, in request order.
type Group<'g, 'w> = (
    &'g Engine,
    &'g WorkPackage<'w>,
    &'g std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    Vec<(RequestIndex, &'g ProviderWork<'w>)>,
);

/// Send one FSpec FR-331 request to each external provider that `items`
/// route to, after routing and negotiation (FR-635), and return each item's
/// answer. Nothing is sent once `cancel` has fired: `run` settles every
/// item of a cancelled handle `incomplete`.
#[implements("FR-1065-AC-9", "FR-968-AC-5", "FR-290-AC-11", "FSpec-FR-347-AC-2")]
pub(crate) fn settle_items(
    engines: &Engines,
    items: &[AnalyzeItem<'_>],
    cancel: &Cancel,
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
        let same = |group: &&mut (
            &Engine,
            &WorkPackage<'_>,
            &std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
            _,
        )| {
            group.0.id() == engine.id()
                && group.1.same(&work.package)
                && std::sync::Arc::ptr_eq(group.2, &work.native_join)
        };
        match groups.iter_mut().find(same) {
            Some(group) => group.3.push((index, work)),
            None => groups.push((
                engine,
                &work.package,
                &work.native_join,
                vec![(index, work)],
            )),
        }
    }
    for (engine, package, native_join, members) in groups {
        if !engine.dispatches_provider() {
            continue;
        }
        let mut routed = Vec::new();
        let mut targets = Vec::new();
        let mut indices = Vec::new();
        let mut selections = Vec::new();
        for (index, work) in &members {
            match (&work.routed, work.selection.target()) {
                (Some(item), Some(target)) => {
                    let mut local = item.at_index(RequestIndex::new(routed.len()));
                    if matches!(&target, ProviderTarget::Value(value) if value.induction().is_some())
                    {
                        local.restrict_to_induction(|id| engines.get(id).map(Engine::descriptor));
                    }
                    routed.push(local);
                    targets.push(target);
                    indices.push(*index);
                    selections.push(&work.selection);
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
        let (bytes, dependencies, source_read, retained_read) = match package {
            WorkPackage::Admitted(admitted) => (
                PackageBytes {
                    bytes: &admitted.bytes,
                    name: &admitted.name,
                },
                Some(admitted.dependencies.clone()),
                None,
                None,
            ),
            WorkPackage::Checked(package) => {
                let (bytes, read, retained) = match first.shared {
                    Some(shared) => (
                        PackageBytes::of(shared.emitted),
                        shared.read.admitted(),
                        shared.admitted_read,
                    ),
                    None => match read_package(package, first.packages, first.emit, first.read) {
                        Ok(read) => {
                            owned = read;
                            (
                                PackageBytes::of(owned.emission().package()),
                                owned.admitted(),
                                &owned,
                            )
                        }
                        Err(_) => {
                            for index in indices {
                                settled.insert(index, Err(Refusal::NotEmitted));
                            }
                            continue;
                        }
                    },
                };
                (
                    bytes,
                    crate::analyze::dependency_packages(package, first.emit),
                    Some(fsl_package::BarePackage::new(read)),
                    Some(retained),
                )
            }
        };
        let Ok(graph) = WireGraph::read_package_bytes(bytes.bytes()) else {
            for index in indices {
                settled.insert(index, Err(Refusal::NotEmitted));
            }
            continue;
        };
        let Some(dependencies) = dependencies else {
            for index in indices {
                settled.insert(index, Err(Refusal::NotEmitted));
            }
            continue;
        };
        let checked = match package {
            WorkPackage::Admitted(admitted) => Some(admitted.checked),
            WorkPackage::Checked(_) => source_read.as_ref().map(fsl_package::BarePackage::package),
        };
        let checked_dependencies = checked.map_or_else(Vec::new, checked_dependency_closure);
        let mut premise_budget = first.read.native_join_budget();
        let mut source_witness_failure = None;
        let source_rows = match retained_read {
            Some(read) => match fsl_package::source_read::identity_rows::identity_rows(
                read.emission(),
                read.admitted(),
                &mut premise_budget,
            ) {
                Ok(rows) => Some(rows),
                Err(error) => {
                    source_witness_failure = Some(SourceWitnessFailure::IdentityRows(error));
                    None
                }
            },
            None => None,
        };
        let source_objects = match source_rows.as_ref().zip(checked) {
            Some((rows, package)) => match rows.selected_source_objects(package) {
                Ok(objects) => Some(objects),
                Err(error) => {
                    source_witness_failure = Some(SourceWitnessFailure::SourceObjects(error));
                    None
                }
            },
            None => None,
        };
        let source_operations = match source_rows
            .as_ref()
            .zip(checked)
            .filter(|_| source_witness_failure.is_none())
        {
            Some((rows, package)) => {
                let selected_work_limit = premise_budget
                    .work_limit()
                    .saturating_sub(premise_budget.consumed().work);
                match rows.selected_source_operations(package, selected_work_limit) {
                    Ok(operations) => Some(operations),
                    Err(error) => {
                        source_witness_failure =
                            Some(SourceWitnessFailure::SourceOperations(error));
                        None
                    }
                }
            }
            None => None,
        };
        let entries = if engine.dispatches_provider() {
            let dependencies = dependencies
                .iter()
                .map(|dependency| {
                    let document = serde_json::from_slice(&dependency.package).ok()?;
                    let graph = WireGraph::read_package_bytes(&dependency.package).ok()?;
                    Some((dependency.identity.as_str(), (document, graph)))
                })
                .collect::<Option<BTreeMap<_, _>>>();
            let Some(dependencies) = dependencies else {
                for index in indices {
                    settled.insert(index, Err(Refusal::NotEmitted));
                }
                continue;
            };
            selections
                .iter()
                .map(|selection| {
                    PreparedEntryValues::read(
                        selection,
                        checked,
                        &graph,
                        &dependencies,
                        first.read.work,
                        &mut premise_budget,
                        cancel,
                        source_objects.as_ref(),
                        source_operations.as_ref(),
                        source_witness_failure.as_ref(),
                    )
                })
                .collect()
        } else {
            Vec::new()
        };
        let bound_items: Option<Vec<Option<Result<BoundItem, ProviderBoundItemRefusal>>>> =
            match package {
                WorkPackage::Checked(source) if checked.is_some() => Some(
                    targets
                        .iter()
                        .map(|target| match target {
                            ProviderTarget::Contract(claim)
                                if matches!(
                                    claim.subject(),
                                    fsl_replay::contract_check::ContractSubject::Invariant { .. }
                                ) =>
                            {
                                None
                            }
                            _ => fsl_package::export_bindings(
                                source,
                                std::slice::from_ref(target.claim()),
                            )
                            .into_iter()
                            .next()
                            .map(|result| result.map_err(ProviderBoundItemRefusal::Export)),
                        })
                        .collect(),
                ),
                WorkPackage::Checked(_) => None,
                WorkPackage::Admitted(_) => Some(targets.iter().map(|_| None).collect()),
            };
        let package_bound_items = match package {
            WorkPackage::Admitted(admitted) => targets
                .iter()
                .map(|target| match target {
                    ProviderTarget::Contract(claim)
                        if claim.bound()
                            && !matches!(
                                claim.subject(),
                                fsl_replay::contract_check::ContractSubject::Invariant { .. }
                            ) =>
                    {
                        Some(
                            fsl_package::admitted_operation_contract(
                                admitted.checked,
                                &graph,
                                claim.claim(),
                            )
                            .map_err(ProviderBoundItemRefusal::Export),
                        )
                    }
                    _ => None,
                })
                .collect(),
            WorkPackage::Checked(_) => targets.iter().map(|_| None).collect(),
        };
        let replay_requests: Vec<_> = members
            .iter()
            .map(|(_, work)| work.prepared_replay.as_ref())
            .collect();
        let model_contexts = selections
            .iter()
            .enumerate()
            .map(|(position, selection)| {
                let ProviderSelection::Contract(Ok(contract), _) = selection else {
                    return None;
                };
                let Some(replay) = replay_requests.get(position).copied().flatten() else {
                    return Some(Err(ProviderModelContextRefusal::StateShape));
                };
                let bound = bound_items
                    .as_ref()
                    .and_then(|items| items.get(position))
                    .and_then(Option::as_ref);
                if matches!(bound, Some(Err(_))) {
                    return None;
                }
                let view = match bound {
                    Some(Ok(item)) => Some(ProviderBoundItemView::Bound(item)),
                    Some(Err(_)) => unreachable!("typed refusals returned above"),
                    None => entries
                        .get(position)
                        .and_then(|entry| entry.values.as_ref())
                        .map(|values| {
                            ProviderBoundItemView::InvariantOperations(
                                ProviderBoundItem::InvariantOperations(values.preservation()),
                            )
                        }),
                };
                match provider_model_context(
                    replay,
                    contract,
                    checked,
                    &graph,
                    view.as_ref(),
                    cancel,
                ) {
                    Ok(Some(context)) => Some(Ok(context)),
                    Ok(None) => None,
                    Err(refusal) => Some(Err(refusal)),
                }
            })
            .collect();
        let claim_loci = targets
            .iter()
            .map(|target| Some(target.claim().clone()))
            .collect();
        let request = ProviderRequest {
            induction: induction::bindings(&targets, &indices, package, source_read.as_ref()),
            dependencies,
            checked_dependencies,
            graph,
            package: bytes,
            admitted_package: checked,
            native_join,
            items: routed,
            targets,
            bound_items: bound_items.unwrap_or_default(),
            package_bound_items,
            manifest: engines.registrations().collect(),
            descriptor: engine.descriptor(),
            limits: engines.options().provider_limits,
            entries,
            replay_requests,
            model_contexts,
            claim_loci,
        };
        let answers = match engine.provider() {
            Some(provider) => provider.settle(&request, cancel, output_admission)?,
            None => {
                let Some(provider) = engine.linked_result_provider() else {
                    continue;
                };
                linked_result_answers(
                    provider.settle(&request, cancel, output_admission),
                    &request,
                    engine.id(),
                    &selections,
                    checked,
                )
            }
        };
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
                                if answer.disposition.is_some() {
                                    AccountingSettlement::Disposition
                                } else {
                                    AccountingSettlement::Result
                                },
                            )
                            .is_err() =>
                    {
                        defect(ToolFailure::UnroutedItem)
                    }
                    Some(answer) if answer.kind != kind => defect(ToolFailure::UnadvertisedKind),
                    Some(answer) if !request.accepts_evidence(local_index, index, &answer) => {
                        defect(ToolFailure::UnroutedItem)
                    }
                    Some(answer) => Ok(answer),
                }
            } else {
                defect(ToolFailure::UnroutedItem)
            };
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
                    | ProviderPluginInput::ScalarSmtInconclusive(_),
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

struct PreparedEntryValues {
    obligation: Option<fsl_package::ObligationIdentity>,
    values: Option<EntryValues>,
    projection_error: Option<ProofInputError>,
    rule_premises: Option<Vec<RulePremise>>,
}

#[derive(Clone, Debug)]
enum SourceWitnessFailure {
    IdentityRows(fsl_package::IdentityFileRefusal),
    SourceObjects(filament_contract_model::SelectedSourceObjectError),
    SourceOperations(filament_contract_model::SelectedOperationMemberError),
}

impl SourceWitnessFailure {
    fn proof_input_error(&self) -> ProofInputError {
        match self {
            Self::IdentityRows(error) => ProofInputError::IdentityRows(error.clone()),
            Self::SourceObjects(error) => ProofInputError::SourceObject(error.clone()),
            Self::SourceOperations(error) => ProofInputError::SourceOperation(error.clone()),
        }
    }
}

impl PreparedEntryValues {
    #[implements("FSpec-FR-331-AC-95")]
    fn read(
        selection: &ProviderSelection<'_>,
        package: Option<&filament_contract_model::CheckedPackageV2>,
        graph: &WireGraph,
        dependencies: &BTreeMap<&str, (JsonValue, WireGraph)>,
        operation_work_limit: u64,
        premise_budget: &mut filament_contract_model::NativeJoinBudget,
        cancel: &Cancel,
        source_objects: Option<&SelectedSourceObjects<'_>>,
        source_operations: Option<&SelectedSourceOperations<'_>>,
        source_witness_failure: Option<&SourceWitnessFailure>,
    ) -> Self {
        let mut identity_error = None;
        let obligation = selection.target().and_then(|target| {
            match fsl_package::ObligationIdentity::from_claim_occurrence(target.claim()) {
                Ok(obligation) => Some(obligation),
                Err(error) => {
                    identity_error = Some(ProofInputError::Identity(error));
                    None
                }
            }
        });
        let mut missing_declaration = None;
        let values = package.and_then(|package| {
            entry_values(
                selection,
                package,
                graph,
                dependencies,
                operation_work_limit,
                premise_budget,
                cancel,
                &mut missing_declaration,
                source_objects,
                source_operations,
            )
        });
        let rule_premises = package.zip(values.as_ref()).and_then(|(package, values)| {
            rule_premises(selection, package, graph, values, premise_budget, cancel)
        });
        let projection_error = identity_error
            .or(missing_declaration)
            .or_else(|| source_witness_failure.map(SourceWitnessFailure::proof_input_error))
            .or_else(|| {
                if values.is_some() && rule_premises.is_some() {
                    return None;
                }
                let target = selection.target()?;
                Some(ProofInputError::ProjectionUnavailable(
                    target.claim().clone(),
                ))
            });
        Self {
            obligation,
            values,
            projection_error,
            rule_premises,
        }
    }
}

#[implements("FSpec-FR-331-AC-95")]
fn linked_proof_scope(
    selection: &ProviderSelection<'_>,
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    values: &EntryValues,
    backend: &BackendId,
) -> Option<Vec<JsonValue>> {
    use filament_checked::model::observation::Observation;
    use fsl_replay::contract_check::ContractSubject;
    use serde_json::json;

    let locus = |node: &NodeKey, role: &str, ordinal: u64| {
        Some(json!({"node": node_wire(graph, node).ok()?,
                    "occurrence": {"role": role, "ordinal": ordinal}}))
    };
    let mut ranges: Vec<_> = values
        .values()
        .iter()
        .chain(
            values
                .preservation()
                .iter()
                .flat_map(PreservationEntryValues::parameters),
        )
        .filter_map(effective_range)
        .collect();
    let mut premises = Vec::new();
    if let ProviderSelection::Contract(Ok(request), _) = selection {
        if backend.as_str() == "kani" {
            let type_node = |context: &filament_exact::EffectiveId| {
                context_node_id(package, graph, &request.subject.input, context)
            };
            let (context, operation) = match request.claim.subject() {
                ContractSubject::Postcondition {
                    context, operation, ..
                } => (
                    Some(type_node(context)?),
                    Some((type_node(&operation.0)?, operation.1.clone())),
                ),
                ContractSubject::Frame => {
                    let anchor = checked_frame_anchor(package, graph, request.claim.claim())?;
                    let bare = fsl_package::BarePackage::new(package);
                    let (context, name) = bare.operation_anchor(&anchor)?;
                    (Some(context.clone()), Some((context.clone(), name)))
                }
                ContractSubject::Invariant { context, .. } if !values.preservation().is_empty() => {
                    (Some(type_node(context)?), None)
                }
                _ => (None, None),
            };
            if let Some(context) = context {
                for clause in &request.subject.input.state_clauses {
                    if clause.observation != Observation::Pre
                        || clause.claim.role().as_str() != "claim"
                        || type_node(&clause.context).as_ref() != Some(&context)
                        || !clause.operation.as_ref().is_some_and(|(owner, member)| {
                            type_node(owner).is_some_and(|owner| {
                                operation.as_ref().is_some_and(|(declaring, name)| {
                                    member == name && &owner == declaring
                                }) || values.preservation().iter().any(|entry| {
                                    member == entry.binding.operation.as_ref()
                                        && owner == entry.binding.context
                                })
                            })
                        })
                    {
                        continue;
                    }
                    premises.push(json!({"kind": "authored-precondition", "locus":
                            locus(&clause.identity, clause.claim.role().as_str(), clause.claim.ordinal())?}));
                }
            }
        }
    }
    // The reader checks the same canonical ordering within each kind.
    let canonical_locus = |entry: &JsonValue| entry["locus"].to_string();
    ranges.sort_by_cached_key(canonical_locus);
    premises.sort_by_cached_key(canonical_locus);
    premises.dedup();
    ranges.extend(premises);
    Some(ranges)
}

fn parameter_domain(
    domain: &fsl_replay::value_check::ParameterDomain,
    checked_type: &CheckedId,
) -> EntryValueDomain {
    use fsl_replay::value_check::ParameterDomain;

    match domain {
        ParameterDomain::Boolean => EntryValueDomain::Boolean,
        ParameterDomain::Integers(bounds) => EntryValueDomain::Integer {
            bounds: bounds.clone(),
        },
        ParameterDomain::Unbounded => EntryValueDomain::Integer { bounds: None },
        ParameterDomain::Values(_) => EntryValueDomain::Other {
            type_name: "finite-values".to_owned(),
            type_node: checked_type.clone(),
        },
        ParameterDomain::Union(_) => EntryValueDomain::Other {
            type_name: "union".to_owned(),
            type_node: checked_type.clone(),
        },
        ParameterDomain::Unsupported(_) => EntryValueDomain::Other {
            type_name: "unsupported".to_owned(),
            type_node: checked_type.clone(),
        },
    }
}

/// Effective bounded-integer fields assumed from an operation's receiver.
/// The locus is owned by the field's declaring object type, so inherited and
/// redefined fields preserve the selected declaration rather than the
/// operation's context type.
fn entry_values(
    selection: &ProviderSelection<'_>,
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    dependencies: &BTreeMap<&str, (JsonValue, WireGraph)>,
    operation_work_limit: u64,
    premise_budget: &mut NativeJoinBudget,
    cancel: &Cancel,
    missing_declaration: &mut Option<ProofInputError>,
    source_objects: Option<&SelectedSourceObjects<'_>>,
    source_operations: Option<&SelectedSourceOperations<'_>>,
) -> Option<EntryValues> {
    use filament_contract_model::{CheckedModelFieldsError, CheckedTerm};
    use fsl_replay::contract_check::ContractSubject;

    if let ProviderSelection::Value(Ok(target)) = selection {
        let claim = graph.wire_id(target.claim().node()).ok()?;
        let mut reads = EntryReads::from_term(package, package.term(&claim)?)?;
        let origin = target.claim().origin();
        let requirement = package.requirement_items().iter().find(|row| {
            row.kind == filament_contract_model::CapabilityKind::ValueValidity
                && row.claim == claim
                && row.occurrence.ordinal == origin.ordinal()
                && row.occurrence.role.as_wire() == origin.role().as_str()
        });
        if let Some(filament_contract_model::RequirementRecord::ValueValidity(record)) =
            requirement.and_then(|row| row.record.as_ref())
        {
            let mut visited = BTreeSet::new();
            for guard in package.path_condition(record).iter() {
                reads.collect(package, package.term(guard.guard)?, &mut visited)?;
            }
        }
        let name = target.function_name().render_dotted();
        let owner = package.resolved_graph().nodes.iter().find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(filament_contract_model::CheckedNodeKind::Function(_))
            ) && node
                .declaration
                .as_ref()
                .is_some_and(|decl| decl.qualified_name.join(".") == name)
        });
        let mut values = Vec::new();
        for (position, parameter) in target.parameters().iter().enumerate() {
            let node = graph.wire_id(&parameter.node()).ok()?;
            if !reads.parameters.contains_key(&node) {
                continue;
            }
            let declaration = package.parameter_declaration(&node).ok()?;
            let locus = owner.and_then(|owner| {
                parameter_locus(package, &node, &owner.node_id, "declaration", 0, true)
            });
            let Some(locus) = locus else {
                *missing_declaration = Some(ProofInputError::MissingDeclaration {
                    owner: owner.map_or_else(|| claim.clone(), |owner| owner.node_id.clone()),
                    members: vec![declaration.name.into()],
                });
                return None;
            };
            let record = checked_entry_type(package, &node)?;
            let domain = parameter_domain(parameter.domain(), record);
            append_parameter_values(
                package,
                &node,
                (
                    EntryValueSlot::Parameter {
                        name: declaration.name.into(),
                        position,
                        anchor: None,
                        declaration: node.clone(),
                    },
                    locus,
                ),
                domain,
                Some(record),
                Some(&reads),
                &mut values,
            )?;
        }
        return Some(EntryValues::new(values, Vec::new()));
    }

    let ProviderSelection::Contract(Ok(request), _) = selection else {
        return Some(EntryValues::default());
    };
    contract_entry_values_for(
        request.claim.claim(),
        request.claim.subject(),
        &request.subject.input,
        package,
        graph,
        dependencies,
        operation_work_limit,
        premise_budget,
        cancel,
        missing_declaration,
        source_objects,
        source_operations,
    )
}

/// The shared FSL-owned contract projection used by prove and generate while
/// the same checked model/package views are available.
#[implements("FR-940-AC-28", "FSpec-FR-331-AC-95")]
pub fn contract_entry_values(
    claim: &OccurrenceKey,
    subject: &fsl_replay::contract_check::ContractSubject,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    dependencies: &[fsl_replay::HybridProcessDependency],
    operation_work_limit: u64,
) -> Option<EntryValues> {
    let dependencies = dependencies
        .iter()
        .map(|dependency| {
            let document = serde_json::from_slice(&dependency.package).ok()?;
            let graph = WireGraph::read_package_bytes(&dependency.package).ok()?;
            Some((dependency.identity.as_str(), (document, graph)))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    let mut missing_declaration = None;
    let mut native_budget = NativeJoinBudget::new(operation_work_limit, 0);
    let cancel = Cancel::new();
    contract_entry_values_for(
        claim,
        subject,
        input,
        package,
        graph,
        &dependencies,
        operation_work_limit,
        &mut native_budget,
        &cancel,
        &mut missing_declaration,
        None,
        None,
    )
}

fn contract_entry_values_for(
    claim: &OccurrenceKey,
    subject: &fsl_replay::contract_check::ContractSubject,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    dependencies: &BTreeMap<&str, (JsonValue, WireGraph)>,
    operation_work_limit: u64,
    native_budget: &mut NativeJoinBudget,
    cancel: &Cancel,
    missing_declaration: &mut Option<ProofInputError>,
    source_objects: Option<&SelectedSourceObjects<'_>>,
    source_operations: Option<&SelectedSourceOperations<'_>>,
) -> Option<EntryValues> {
    use filament_contract_model::{CheckedModelFieldsError, CheckedTerm};
    use fsl_replay::contract_check::ContractSubject;

    let type_node =
        |context: &filament_exact::EffectiveId| context_node_id(package, graph, input, context);
    let selected_clause = input
        .state_clauses
        .iter()
        .find(|entry| &entry.identity == claim.node() && &entry.claim == claim.origin());
    let frame_anchor = if matches!(subject, ContractSubject::Frame) {
        let anchor = checked_frame_anchor(package, graph, claim)?;
        let bare = fsl_package::BarePackage::new(package);
        let (context, name) = bare.operation_anchor(&anchor)?;
        Some((anchor.clone(), context.clone(), name))
    } else {
        None
    };
    let (context_id, effective_context) = match subject {
        ContractSubject::Invariant { context, .. }
        | ContractSubject::Precondition { context, .. }
        | ContractSubject::Postcondition { context, .. } => (type_node(context)?, context.clone()),
        ContractSubject::Frame => {
            let context_id = frame_anchor.as_ref()?.1.clone();
            let context = input
                .types
                .object_types()
                .map(|ty| ty.key())
                .find(|key| type_node(key).as_ref() == Some(&context_id))?;
            (context_id, context)
        }
        _ => return Some(EntryValues::default()),
    };
    let preservation = match subject {
        ContractSubject::Invariant { .. } => invariant_preservation_operations(
            input,
            package,
            graph,
            claim,
            &context_id,
            &effective_context,
            operation_work_limit,
            missing_declaration,
            native_budget,
            cancel,
            source_objects,
            source_operations,
        )?,
        _ => Vec::new(),
    };
    let claim_id = graph.wire_id(claim.node()).ok()?;
    let (reads, parameters) = if matches!(subject, ContractSubject::Frame) {
        (None, None)
    } else {
        let CheckedTerm::Application { arguments, .. } = package.term(&claim_id)? else {
            return None;
        };
        let CheckedTerm::Aggregate { members, .. } = arguments.first()? else {
            return None;
        };
        let reads = match subject {
            ContractSubject::Precondition { .. } | ContractSubject::Invariant { .. }
                if preservation.is_empty() =>
            {
                Some(EntryReads::from_term(package, arguments.get(2)?)?)
            }
            _ => None,
        };
        (reads, Some(members))
    };
    let fields: Vec<_> = match package.model_object_fields(&context_id) {
        Ok(fields) => fields
            .fields()
            .iter()
            .map(|field| {
                Some((
                    field.declaring_node_id().clone(),
                    field.name().to_owned(),
                    checked_member_domain(field.member_type()?)?,
                ))
            })
            .collect::<Option<_>>()?,
        Err(CheckedModelFieldsError::NotModelObjectType) => input
            .types
            .attributes(effective_context.clone())?
            .iter()
            .map(|attribute| {
                let field = attribute.field();
                let declaring = type_node(&attribute.owner())?;
                let checked_type = source_field_type(package, &declaring, field.name());
                Some((
                    declaring,
                    field.name().to_owned(),
                    value_type_domain(field.value_type(), graph, checked_type)?,
                ))
            })
            .collect::<Option<_>>()?,
        Err(_) => return None,
    };
    let mut values = Vec::new();
    for (declaring, name, domain) in fields {
        if reads
            .as_ref()
            .is_some_and(|reads| !reads.fields.contains(&(declaring.clone(), name.clone())))
        {
            continue;
        }
        let Some((declaring_type, occurrence, declaration_owner)) =
            checked_declaration_locus(package, &declaring, dependencies)
        else {
            *missing_declaration = Some(ProofInputError::MissingDeclaration {
                owner: declaring,
                members: vec![name],
            });
            return None;
        };
        values.push(EntryValue::new(
            EntryValueSlot::Field {
                name: name.clone(),
                declaring_type,
            },
            vec![name],
            domain,
            true,
            declaration_owner,
            occurrence,
        ));
    }

    let operation = match subject {
        ContractSubject::Postcondition { operation, .. } => Some(operation),
        ContractSubject::Precondition { .. } => {
            selected_clause.and_then(|clause| clause.operation.as_ref())
        }
        _ => None,
    };
    if let Some((declaring, name)) = operation {
        let anchor = checked_frame_anchor(package, graph, claim)?;
        let view = fsl_package::BarePackage::new(package);
        let (anchor_owner, anchor_name) = view.operation_anchor(&anchor)?;
        if type_node(declaring).as_ref() != Some(anchor_owner) || name != &anchor_name {
            return None;
        }
        let operation = input
            .operations
            .declared_by(declaring.clone())
            .iter()
            .find(|operation| operation.name() == name)?;
        let members = parameters?;
        let offset = 1 + usize::from(selected_clause.is_some_and(|clause| {
            clause.observation == filament_checked::model::observation::Observation::Post
                && operation.result().is_some()
        }));
        for (position, parameter) in operation.parameters().iter().enumerate() {
            let filament_contract_model::CheckedTerm::Reference { target } =
                members.get(offset + position)?
            else {
                return None;
            };
            let declaration = package.parameter_declaration(target).ok()?;
            if declaration.name.as_ref() != parameter.0 {
                return None;
            }
            if reads
                .as_ref()
                .is_some_and(|reads| !reads.parameters.contains_key(target))
            {
                continue;
            }
            let parameter_name = declaration.name.as_ref();
            let domain =
                value_type_domain(&parameter.1, graph, checked_entry_type(package, target))?;
            let record = match &parameter.1 {
                filament_exact::ValueType::Composite(record) => Some(graph.wire_id(record).ok()?),
                _ => None,
            };
            let root_locus = parameter_locus(
                package,
                target,
                &claim_id,
                claim.origin().role().as_str(),
                claim.origin().ordinal(),
                false,
            );
            let Some(locus) = root_locus else {
                *missing_declaration = Some(ProofInputError::MissingDeclaration {
                    owner: anchor.clone(),
                    members: vec![parameter_name.to_owned()],
                });
                return None;
            };
            append_parameter_values(
                package,
                target,
                (
                    EntryValueSlot::Parameter {
                        name: parameter_name.to_owned(),
                        position,
                        anchor: Some(anchor.clone()),
                        declaration: target.clone(),
                    },
                    locus,
                ),
                domain,
                record.as_ref(),
                reads.as_ref(),
                &mut values,
            )?;
        }
    }
    if let Some((anchor, context, name)) = frame_anchor {
        let source_owned =
            match source_owned_context(package, &context, claim, native_budget, cancel) {
                Ok(source_owned) => source_owned,
                Err(error) => {
                    *missing_declaration = Some(error);
                    return None;
                }
            };
        if source_owned {
            let source_objects = source_objects?;
            let source_operations = source_operations?;
            let census = match package.source_operations_with_meter(
                source_objects,
                source_operations,
                &context,
                &mut SourceCensusMeter(native_budget),
            ) {
                Ok(census) => census,
                Err(error) => {
                    *missing_declaration = Some(ProofInputError::SourceOperationCensus(error));
                    return None;
                }
            };
            let member = census
                .operations()
                .iter()
                .find(|member| member.anchor() == &anchor)?;
            if member.identity().rsplit_once("::")?.1 != name {
                return None;
            }
            let parameters = admitted_source_frame_parameters(
                package,
                graph,
                &anchor,
                source_objects,
                source_operations,
                &census,
                native_budget,
                cancel,
            )
            .or_else(|| {
                *missing_declaration = Some(ProofInputError::ProjectionUnavailable(claim.clone()));
                None
            })?;
            values.extend(parameters);
        } else {
            let operation = input
                .operations
                .declared_by(effective_context)
                .iter()
                .find(|operation| operation.name() == name)?;
            values.extend(operation_entry_parameters(
                package,
                graph,
                &context,
                &anchor,
                operation,
                missing_declaration,
            )?);
        }
    }
    Some(EntryValues::new(values, preservation))
}

fn checked_frame_anchor(
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    claim: &OccurrenceKey,
) -> Option<CheckedId> {
    use filament_contract_model::{CapabilityKind, CheckedOccurrenceRole, RequirementRecord};

    let node = graph.wire_id(claim.node()).ok()?;
    if claim.origin().role().as_str() == CheckedOccurrenceRole::Anchor.as_wire() {
        return Some(node);
    }
    let row = package.requirement_items().iter().find(|row| {
        row.kind == CapabilityKind::OperationContract
            && row.claim == node
            && row.occurrence.ordinal == claim.origin().ordinal()
            && row.occurrence.role.as_wire() == claim.origin().role().as_str()
    })?;
    let RequirementRecord::OperationContract(record) = row.record.as_ref()? else {
        return None;
    };
    record.operation.clone()
}

#[implements("FSpec-FR-331-AC-95")]
fn invariant_preservation_operations(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    claim: &OccurrenceKey,
    context: &CheckedId,
    effective_context: &filament_exact::EffectiveId,
    operation_work_limit: u64,
    missing_declaration: &mut Option<ProofInputError>,
    native_budget: &mut NativeJoinBudget,
    cancel: &Cancel,
    source_objects: Option<&SelectedSourceObjects<'_>>,
    source_operations: Option<&SelectedSourceOperations<'_>>,
) -> Option<Vec<PreservationEntryValues>> {
    use filament_contract_model::{CheckedOperationReadErrorCode, CheckedTerm};

    let view = fsl_package::BarePackage::new(package);
    let source_owned = match source_owned_context(package, context, claim, native_budget, cancel) {
        Ok(source_owned) => source_owned,
        Err(error) => {
            *missing_declaration = Some(error);
            return None;
        }
    };
    let mut objects = BTreeMap::new();
    let mut frames = BTreeMap::new();
    for node in &package.resolved_graph().nodes {
        if let Some(CheckedTerm::AbstractionRelation {
            objects: mapped_objects,
            frames: mapped_frames,
            ..
        }) = package.term(&node.node_id)
        {
            for object in mapped_objects {
                if objects.insert(&object.type_id, object).is_some() {
                    return None;
                }
            }
            for frame in mapped_frames {
                if frames
                    .insert((&frame.context, frame.operation.as_ref()), frame)
                    .is_some()
                {
                    return None;
                }
            }
        }
    }
    if frames.is_empty() {
        if !source_owned {
            return Some(Vec::new());
        }
    }
    if source_owned {
        let source_objects = source_objects?;
        let source_operations = source_operations?;
        let census = match package.source_operations_with_meter(
            source_objects,
            source_operations,
            context,
            &mut SourceCensusMeter(native_budget),
        ) {
            Ok(census) => census,
            Err(error) => {
                *missing_declaration = Some(ProofInputError::SourceOperationCensus(error));
                return None;
            }
        };
        let effective = input
            .operations
            .effective(input.types, effective_context.clone());
        let receiver = objects.get(context).copied()?;
        let declaring_object = objects.get(context).copied()?;
        let mut operations = Vec::with_capacity(census.operations().len());
        for member in census.operations() {
            let identity = member.identity();
            let name = identity.rsplit_once("::")?.1;
            let declaration = effective.iter().find_map(|(owner, operation)| {
                (operation.name() == name
                    && context_node_id(package, graph, input, owner).as_ref() == Some(context))
                .then_some(operation)
            })?;
            if declaration.result().is_some() != member.has_result()
                || declaration.parameters().len() != member.parameters().len()
                || !declaration
                    .parameters()
                    .iter()
                    .zip(member.parameters())
                    .all(|((expected, _), selected)| expected == selected.name.as_ref())
            {
                return None;
            }
            let key = (context, name);
            let Some(binding) = frames.get(&key).copied() else {
                *missing_declaration = Some(ProofInputError::Export(
                    fsl_package::ExportRefusal::MissingOperationFrame {
                        item: claim.clone(),
                        operation: identity.to_owned(),
                    },
                ));
                return None;
            };
            let anchor = member.anchor().clone();
            if view.operation_anchor(&anchor).as_ref() != Some(&(context, name.to_owned())) {
                return None;
            }
            let CheckedTerm::OperationAnchorBody(body) = package.term(&anchor)? else {
                return None;
            };
            let CheckedTerm::Binding { value, .. } = &body.members[2] else {
                return None;
            };
            let CheckedTerm::Reference { target: frame } = value.as_ref() else {
                return None;
            };
            let parameters = admitted_source_frame_parameters(
                package,
                graph,
                &anchor,
                source_objects,
                source_operations,
                &census,
                native_budget,
                cancel,
            )
            .or_else(|| {
                *missing_declaration = Some(ProofInputError::ProjectionUnavailable(claim.clone()));
                None
            })?;
            operations.push(PreservationEntryValues {
                identity: identity.into(),
                receiver: (*receiver).clone(),
                declaring: (*declaring_object).clone(),
                binding: binding.clone(),
                anchor,
                operation_node: frame.clone(),
                parameters,
            });
        }
        return Some(operations);
    }
    let census = match package.model_operations(context, operation_work_limit) {
        Ok(census) => census,
        Err(error) if error.code == CheckedOperationReadErrorCode::WrongContextKind => {
            return Some(Vec::new());
        }
        Err(_) => return None,
    };
    let effective = input
        .operations
        .effective(input.types, effective_context.clone());
    let mut operations = Vec::new();
    for member in census.operations() {
        let declaring = member.declaring_node_id();
        let Some(binding) = frames.get(&(declaring, member.name())) else {
            continue;
        };
        let receiver = objects.get(context)?;
        let declaring_object = objects.get(declaring)?;
        let (declaring_type, declaration) = effective.iter().find(|(owner, operation)| {
            operation.name() == member.name()
                && context_node_id(package, graph, input, owner).as_ref() == Some(declaring)
        })?;
        let (anchor, bound) = input
            .contract_operation(declaring_type, member.name())
            .ok()??;
        let anchor = graph.wire_id(&anchor).ok()?;
        if !bound
            || view.operation_anchor(&anchor).as_ref()
                != Some(&(declaring, member.name().to_owned()))
        {
            return None;
        }
        let CheckedTerm::OperationAnchorBody(body) = package.term(&anchor)? else {
            return None;
        };
        let CheckedTerm::Binding { value, .. } = &body.members[2] else {
            return None;
        };
        let CheckedTerm::Reference { target: frame } = value.as_ref() else {
            return None;
        };
        let parameters = operation_entry_parameters(
            package,
            graph,
            declaring,
            &anchor,
            declaration,
            missing_declaration,
        )?;
        operations.push(PreservationEntryValues {
            identity: member.identity().into(),
            receiver: (*receiver).clone(),
            declaring: (*declaring_object).clone(),
            binding: (*binding).clone(),
            anchor,
            operation_node: frame.clone(),
            parameters,
        });
    }
    Some(operations)
}

fn admitted_source_frame_parameters(
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    anchor: &CheckedId,
    source_objects: &SelectedSourceObjects<'_>,
    source_operations: &SelectedSourceOperations<'_>,
    census: &filament_contract_model::CheckedSourceOperations<'_>,
    budget: &mut NativeJoinBudget,
    cancel: &Cancel,
) -> Option<Vec<EntryValue>> {
    use filament_contract_model::{CheckedOccurrenceRole, RequirementRecord};

    let row = package.requirement_items().iter().find(|row| {
        matches!(
            row.record.as_ref(),
            Some(RequirementRecord::OperationContract(record))
                if !record.invariant && record.operation.as_ref() == Some(anchor)
        ) && row.occurrence.role != CheckedOccurrenceRole::Claim
    })?;
    let item = OccurrenceKey::new(
        graph.key(&row.claim).ok()?,
        Origin::new(
            Role::new(row.occurrence.role.as_wire()),
            row.occurrence.ordinal,
        ),
    );
    let values = fsl_package::admitted_entry_values(
        package,
        &item,
        fsl_package::AdmittedEntryEvidence {
            identities: None,
            source_operations: Some(source_operations),
            source_objects: Some(source_objects),
            source_census: Some(census),
        },
        budget,
        cancel,
    )
    .ok()?;
    Some(
        values
            .values()
            .iter()
            .filter(|value| matches!(value.slot(), EntryValueSlot::Parameter { .. }))
            .cloned()
            .collect(),
    )
}

#[implements("FSpec-FR-331-AC-95")]
fn operation_entry_parameters(
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    declaring: &CheckedId,
    anchor: &CheckedId,
    operation: &filament_checked::model::operation::OperationDeclaration,
    missing_declaration: &mut Option<ProofInputError>,
) -> Option<Vec<EntryValue>> {
    use filament_contract_model::{CheckedBindingNameKind, CheckedTerm, OperationBody};

    let name = operation.name();
    let owner = package.operation_body_rows().and_then(|rows| {
        let mut owners = rows
            .iter()
            .filter(|row| &row.declaring == declaring && row.operation.as_ref() == name);
        let row = owners.next()?;
        match (&row.body, owners.next()) {
            (OperationBody::Function { node }, None) => Some(node),
            _ => None,
        }
    });
    let callable = owner.and_then(|owner| {
        let CheckedTerm::Aggregate { members, .. } = package.term(owner)? else {
            return None;
        };
        let parameters = members.iter().find_map(|member| match member {
            CheckedTerm::Binding { name, value, .. }
                if name.kind() == CheckedBindingNameKind::Parameters =>
            {
                match value.as_ref() {
                    CheckedTerm::Aggregate { members, .. } => Some(members.as_slice()),
                    _ => None,
                }
            }
            _ => None,
        })?;
        let body = members.iter().find_map(|member| match member {
            CheckedTerm::Binding { name, value, .. }
                if name.kind() == CheckedBindingNameKind::Body =>
            {
                match value.as_ref() {
                    CheckedTerm::Reference { target } => Some(target),
                    _ => None,
                }
            }
            _ => None,
        })?;
        Some((owner, parameters, body))
    });
    let body_entry =
        callable.and_then(|(owner, _, body)| operation_body_entry(package, owner, body));
    let mut values = Vec::new();
    for (position, (parameter_name, parameter_type)) in operation.parameters().iter().enumerate() {
        let binder = callable
            .and_then(|(_, parameters, _)| parameters.get(position + 1))
            .and_then(|term| {
                let CheckedTerm::Reference { target } = term else {
                    return None;
                };
                package.parameter_declaration(target).ok()?;
                Some(target)
            });
        let root_locus = body_entry.zip(binder).and_then(|((declaration, body_start), binder)| {
            use filament_contract_model::CheckedOccurrenceRole;

            let mut formals = package.source_map().iter().filter(|row| {
                &row.node_id == binder
                    && row.role == CheckedOccurrenceRole::Expression
                    && matches!(row.regions.as_slice(), [region] if region.source == declaration.source
                        && declaration.start <= region.start && region.end <= body_start)
            });
            let formal = formals.next()?;
            if formals.next().is_some() {
                return None;
            }
            Some(CheckedOccurrence {
                role: formal.role.clone(),
                ordinal: formal.ordinal,
            })
        });
        let Some((binder, locus)) = binder.zip(root_locus) else {
            *missing_declaration = Some(ProofInputError::MissingDeclaration {
                owner: anchor.clone(),
                members: vec![parameter_name.clone()],
            });
            return None;
        };
        let record = match parameter_type {
            filament_exact::ValueType::Composite(record) => Some(graph.wire_id(record).ok()?),
            _ => None,
        };
        append_parameter_values(
            package,
            binder,
            (
                EntryValueSlot::Parameter {
                    name: parameter_name.clone(),
                    position,
                    anchor: Some(anchor.clone()),
                    declaration: binder.clone(),
                },
                locus,
            ),
            value_type_domain(parameter_type, graph, checked_entry_type(package, binder))?,
            record.as_ref(),
            None,
            &mut values,
        )?;
    }
    Some(values)
}

/// Find the body expression boundary inside the authored operation-body declaration.
#[implements("FSpec-FR-331-AC-95")]
fn operation_body_entry<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    owner: &CheckedId,
    body: &CheckedId,
) -> Option<(&'a filament_contract_model::CheckedSourceRegion, u64)> {
    use filament_contract_model::{CheckedNodeKind, CheckedOccurrenceRole, ValueForm};

    let mut owners = package
        .source_map()
        .iter()
        .filter(|row| &row.node_id == owner);
    let [declaration] = owners.next()?.regions.as_slice() else {
        return None;
    };
    if owners.next().is_some() {
        return None;
    }
    let body_starts = package
        .source_map()
        .iter()
        .filter(|row| &row.node_id == body && row.role == CheckedOccurrenceRole::Expression)
        .flat_map(|row| &row.regions)
        .filter(|region| {
            region.source == declaration.source
                && declaration.start < region.start
                && region.end <= declaration.end
        })
        .map(|region| region.start);
    let body_start =
        if package.node_kind(body) == Some(CheckedNodeKind::Value(ValueForm::Parameter)) {
            // A bare parameter body shares its node with its formal. Its sole
            // expression read follows the declaration.
            body_starts.max()?
        } else {
            body_starts.min()?
        };
    Some((declaration, body_start))
}

fn parameter_locus(
    package: &filament_contract_model::CheckedPackageV2,
    node: &filament_contract_model::CheckedNodeId,
    owner: &filament_contract_model::CheckedNodeId,
    owner_role: &str,
    owner_ordinal: u64,
    formal_before_body: bool,
) -> Option<CheckedOccurrence> {
    use filament_contract_model::CheckedOccurrenceRole;
    let owner = package.source_map().iter().find(|row| {
        &row.node_id == owner && row.role.as_wire() == owner_role && row.ordinal == owner_ordinal
    })?;
    let matches = |row: &&filament_contract_model::CheckedSourceMapEntry| {
        &row.node_id == node && row.role == CheckedOccurrenceRole::Expression
    };
    let occurrence = if formal_before_body {
        // Function declarations locate their bodies, while their formals
        // carry separate source spans. Bound the search by adjacent function
        // declarations in the same source before joining the shared node.
        let [body] = owner.regions.as_slice() else {
            return None;
        };
        let previous_end = package
            .source_map()
            .iter()
            .filter(|row| {
                row.role == CheckedOccurrenceRole::Declaration
                    && matches!(
                        package.node_kind(&row.node_id),
                        Some(filament_contract_model::CheckedNodeKind::Function(_))
                    )
            })
            .flat_map(|row| &row.regions)
            .filter(|region| region.source == body.source && region.end <= body.start)
            .map(|region| region.end)
            .max()
            .unwrap_or(0);
        let mut formals = package.source_map().iter().filter(matches).filter(|row| {
            matches!(row.regions.as_slice(), [region] if region.source == body.source
                && previous_end <= region.start && region.end <= body.start)
        });
        let formal = formals.next()?;
        formals.next().is_none().then_some(formal)
    } else {
        package
            .source_map()
            .iter()
            .filter(matches)
            .filter(|row| {
                row.regions.iter().all(|region| {
                    owner.regions.iter().any(|declaration| {
                        region.source == declaration.source
                            && region.start >= declaration.start
                            && region.end <= declaration.end
                    })
                })
            })
            .min_by_key(|row| row.ordinal)
    }?;
    Some(CheckedOccurrence {
        role: occurrence.role.clone(),
        ordinal: occurrence.ordinal,
    })
}

fn append_parameter_values(
    package: &filament_contract_model::CheckedPackageV2,
    node: &filament_contract_model::CheckedNodeId,
    entry: (EntryValueSlot, CheckedOccurrence),
    domain: EntryValueDomain,
    record: Option<&filament_contract_model::CheckedNodeId>,
    reads: Option<&EntryReads>,
    values: &mut Vec<EntryValue>,
) -> Option<()> {
    let (slot, locus) = entry;
    let selected_paths = reads.and_then(|reads| reads.parameters.get(node));
    let read = |path: &[String]| {
        selected_paths.is_none_or(|paths| paths.iter().any(|selected| path.starts_with(selected)))
    };
    values.push(EntryValue::new(
        slot.clone(),
        Vec::new(),
        domain,
        read(&[]),
        package.name(),
        locus.clone(),
    ));
    if let Some(record) = record {
        append_record_integer_values(
            package,
            (&slot, &locus),
            record,
            &mut Vec::new(),
            &mut BTreeSet::new(),
            &read,
            values,
        )?;
    }
    Some(())
}

type CheckedId = filament_contract_model::CheckedNodeId;

#[implements("FSpec-FR-331-AC-95")]
fn checked_entry_type<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    node: &CheckedId,
) -> Option<&'a CheckedId> {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|candidate| &candidate.node_id == node)
        .map(|candidate| &candidate.semantic_type)
}

#[derive(Default)]
struct EntryReads {
    parameters: BTreeMap<CheckedId, BTreeSet<Vec<String>>>,
    fields: BTreeSet<(CheckedId, String)>,
}

impl EntryReads {
    fn from_term(
        package: &filament_contract_model::CheckedPackageV2,
        term: &filament_contract_model::CheckedTerm,
    ) -> Option<Self> {
        let mut reads = Self::default();
        reads.collect(package, term, &mut BTreeSet::new())?;
        Some(reads)
    }

    fn collect(
        &mut self,
        package: &filament_contract_model::CheckedPackageV2,
        term: &filament_contract_model::CheckedTerm,
        visited: &mut BTreeSet<CheckedId>,
    ) -> Option<()> {
        use filament_contract_model::{CheckedNodeKind, CheckedTerm};
        match term {
            CheckedTerm::Reference { target } if visited.insert(target.clone()) => {
                if package.parameter_declaration(target).is_ok() {
                    self.parameters
                        .entry(target.clone())
                        .or_default()
                        .insert(Vec::new());
                } else {
                    if matches!(
                        package.node_kind(target),
                        Some(CheckedNodeKind::Expression(_) | CheckedNodeKind::Value(_))
                    ) {
                        self.collect(package, package.term(target)?, visited)?;
                    }
                }
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                if let Some((declaration, name)) = operation.projection_field().ok()? {
                    let mut path = Vec::new();
                    if let Some(root) = projection_parameter(package, arguments.first()?, &mut path)
                    {
                        if package.parameter_declaration(&root).ok()?.name.as_ref() == "self" {
                            self.fields.insert(
                                path.first()
                                    .cloned()
                                    .unwrap_or_else(|| (declaration.clone(), name.to_owned())),
                            );
                        } else {
                            let mut members: Vec<_> =
                                path.into_iter().map(|(_, name)| name).collect();
                            members.push(name.to_owned());
                            self.parameters.entry(root).or_default().insert(members);
                        }
                        return Some(());
                    }
                }
                for argument in arguments {
                    self.collect(package, argument, visited)?;
                }
            }
            CheckedTerm::Aggregate { members, .. } => {
                for member in members {
                    self.collect(package, member, visited)?;
                }
            }
            CheckedTerm::Binding { value, .. } => self.collect(package, value, visited)?,
            _ => {}
        }
        Some(())
    }
}

#[ix_trace_rs::string_edge]
fn projection_parameter<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    mut term: &'a filament_contract_model::CheckedTerm,
    path: &mut Vec<(CheckedId, String)>,
) -> Option<CheckedId> {
    use filament_contract_model::CheckedTerm;

    let mut visited = BTreeSet::new();
    loop {
        match term {
            CheckedTerm::Reference { target } => {
                if package.parameter_declaration(target).is_ok() {
                    path.reverse();
                    return Some(target.clone());
                }
                if !visited.insert(target.clone()) {
                    return None;
                }
                term = package.term(target)?;
            }
            CheckedTerm::Application {
                operation,
                arguments,
                ..
            } => {
                if let Some((declaring, name)) = operation.projection_field().ok()? {
                    path.push((declaring.clone(), name.to_owned()));
                } else if !matches!(
                    operation.read().ok()?.identity,
                    "filament.op.model.deref" | "filament.op.state.pre" | "filament.op.state.post"
                ) {
                    return None;
                }
                term = arguments.first()?;
            }
            _ => return None,
        }
    }
}

fn context_node_id(
    package: &filament_contract_model::CheckedPackageV2,
    graph: &WireGraph,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    context: &filament_exact::EffectiveId,
) -> Option<filament_contract_model::CheckedNodeId> {
    use filament_contract_model::CheckedNodeOwner;
    if let Some(node) = input
        .source_package()
        .and_then(|source| {
            let checked = source.checked();
            checked
                .object_nodes()
                .get(checked.object_type_key(context)?)
        })
        .and_then(|node| graph.wire_id(node).ok())
    {
        return Some(node);
    }
    let declaring = context.owner_chain().last()?;
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| match node.owner.as_ref() {
            Some(CheckedNodeOwner::Model { identity, node }) => {
                identity.as_ref() == declaring.package() && node.as_ref() == declaring.node()
            }
            Some(CheckedNodeOwner::Source { .. }) => input.package_owner().is_some_and(|owner| {
                owner
                    .package()
                    .protocol_role_model(&node.node_id)
                    .ok()
                    .as_ref()
                    == Some(context)
            }),
            _ => false,
        })
        .map(|node| node.node_id.clone())
}

#[implements("FSpec-FR-331-AC-2")]
fn entry_value_needs_bound(domain: &EntryValueDomain) -> bool {
    match domain {
        EntryValueDomain::Integer { bounds } => bounds.is_none(),
        EntryValueDomain::Sequence { upper, element, .. } => {
            upper.is_none() || entry_value_needs_bound(element)
        }
        EntryValueDomain::Boolean | EntryValueDomain::Other { .. } => false,
    }
}

#[implements("FSpec-FR-331-AC-95")]
fn effective_range(value: &EntryValue) -> Option<JsonValue> {
    if !value.read() {
        return None;
    }
    let EntryValueDomain::Integer {
        bounds: Some(bounds),
    } = value.domain()
    else {
        return None;
    };
    let (name, node) = match value.slot() {
        EntryValueSlot::Parameter {
            name, declaration, ..
        } => (name, declaration),
        EntryValueSlot::Field {
            name,
            declaring_type,
        } => (name, declaring_type),
    };
    let mut locus = serde_json::json!({"node": node, "occurrence": value.occurrence()});
    if name.is_empty() {
        return None;
    }
    let members = match value.slot() {
        EntryValueSlot::Field { name, .. } if value.members().is_empty() => {
            std::slice::from_ref(name)
        }
        _ => value.members(),
    };
    if !members.is_empty() {
        locus["members"] = serde_json::json!(members);
    }
    Some(serde_json::json!({"kind":"effective-range","locus":locus,
        "lower":bounds.lower().to_string(),"upper":bounds.upper().to_string()}))
}

fn checked_member_domain(
    member_type: &filament_contract_model::CheckedMemberType,
) -> Option<EntryValueDomain> {
    use filament_contract_model::CheckedMemberType;

    Some(match member_type {
        CheckedMemberType::Boolean => EntryValueDomain::Boolean,
        CheckedMemberType::IntRange { lower, upper } => EntryValueDomain::Integer {
            bounds: Some(
                filament_exact::IntegerInterval::new((*lower).into(), (*upper).into()).ok()?,
            ),
        },
        CheckedMemberType::Integer => EntryValueDomain::Integer { bounds: None },
        CheckedMemberType::Collection {
            bounds, element, ..
        } => EntryValueDomain::Sequence {
            lower: bounds.map(|(lower, _)| lower),
            upper: bounds.map(|(_, upper)| upper),
            element: Box::new(checked_member_domain(element)?),
        },
        CheckedMemberType::Record(node)
        | CheckedMemberType::Tuple(node)
        | CheckedMemberType::Variant(node) => EntryValueDomain::Other {
            type_name: format!("{member_type:?}"),
            type_node: node.clone(),
        },
        CheckedMemberType::Reference(node) => EntryValueDomain::Other {
            type_name: format!("{member_type:?}"),
            type_node: node.clone(),
        },
        CheckedMemberType::Option(inner) => EntryValueDomain::Other {
            type_name: format!("{member_type:?}"),
            type_node: checked_member_type_node(inner)?,
        },
        _ => return None,
    })
}

fn checked_member_type_node(
    member_type: &filament_contract_model::CheckedMemberType,
) -> Option<CheckedId> {
    use filament_contract_model::CheckedMemberType;

    Some(match member_type {
        CheckedMemberType::Reference(node)
        | CheckedMemberType::Record(node)
        | CheckedMemberType::Tuple(node)
        | CheckedMemberType::Variant(node)
        | CheckedMemberType::Quantity(node) => node.clone(),
        CheckedMemberType::Option(inner) => checked_member_type_node(inner)?,
        _ => return None,
    })
}

fn value_type_domain(
    ty: &filament_exact::ValueType,
    graph: &WireGraph,
    checked_type: Option<&CheckedId>,
) -> Option<EntryValueDomain> {
    use filament_exact::ValueType;

    Some(match ty {
        ValueType::Boolean => EntryValueDomain::Boolean,
        ValueType::Int(bounds) => EntryValueDomain::Integer {
            bounds: Some(bounds.clone()),
        },
        ValueType::Integer => EntryValueDomain::Integer { bounds: None },
        ValueType::Collection(collection) => {
            let bound = collection.bound();
            EntryValueDomain::Sequence {
                lower: bound.map(|bound| bound.minimum()),
                upper: bound.map(|bound| bound.maximum()),
                element: Box::new(value_type_domain(collection.element(), graph, None)?),
            }
        }
        ValueType::Composite(node) => EntryValueDomain::Other {
            type_name: "Composite".to_owned(),
            type_node: graph.wire_id(node).ok()?,
        },
        other => EntryValueDomain::Other {
            type_name: format!("{other:?}"),
            type_node: checked_type?.clone(),
        },
    })
}

/// Read the original type reference of a source-owned object's field.
#[implements("FSpec-FR-331-AC-95")]
fn source_field_type<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    owner: &CheckedId,
    field: &str,
) -> Option<&'a CheckedId> {
    use filament_contract_model::CheckedTerm;

    let CheckedTerm::Aggregate { members, .. } = package.term(owner)? else {
        return None;
    };
    let mut bindings = members.iter().filter_map(|member| match member {
        CheckedTerm::Binding { name, value, .. } if name.as_ref() == field => Some(value.as_ref()),
        _ => None,
    });
    let binding = bindings.next()?;
    if bindings.next().is_some() {
        return None;
    }
    match binding {
        CheckedTerm::Reference { target } => Some(target),
        CheckedTerm::Aggregate { members, .. } => match members.as_slice() {
            [CheckedTerm::Binding { name, value, .. }] if name.as_ref() == "optional" => {
                match value.as_ref() {
                    CheckedTerm::Reference { target } => Some(target),
                    _ => None,
                }
            }
            _ => None,
        },
        _ => None,
    }
}

/// Add the integer leaves of a selected nested record parameter. The
/// parameter remains the locus root; each field name is appended in source
/// order, and a visited declaration set stops recursive record types from
/// creating unbounded paths.
fn append_record_integer_values(
    package: &filament_contract_model::CheckedPackageV2,
    entry: (&EntryValueSlot, &CheckedOccurrence),
    record: &filament_contract_model::CheckedNodeId,
    path: &mut Vec<String>,
    visited: &mut BTreeSet<filament_contract_model::CheckedNodeId>,
    read: &impl Fn(&[String]) -> bool,
    values: &mut Vec<EntryValue>,
) -> Option<()> {
    use filament_contract_model::{CheckedMemberType, CheckedModelRecordFieldsError};

    if !visited.insert(record.clone()) {
        return Some(());
    }
    let fields = match package.model_record_fields(record) {
        Ok(fields) => fields
            .fields()
            .iter()
            .filter_map(|field| {
                let member = match field.member_type()? {
                    CheckedMemberType::IntRange { lower, upper } => {
                        RecordEntryMember::Integer(Some(
                            filament_exact::IntegerInterval::new((*lower).into(), (*upper).into())
                                .ok()?,
                        ))
                    }
                    CheckedMemberType::Integer => RecordEntryMember::Integer(None),
                    CheckedMemberType::Record(nested) => RecordEntryMember::Record(nested.clone()),
                    _ => return None,
                };
                Some((field.name().to_owned(), member))
            })
            .collect(),
        Err(CheckedModelRecordFieldsError::NotModelRecordType) => {
            source_record_entry_members(package, record)?
        }
        Err(_) => return None,
    };
    for (name, member) in fields {
        path.push(name);
        match member {
            RecordEntryMember::Integer(bounds) => {
                values.push(EntryValue::new(
                    entry.0.clone(),
                    path.clone(),
                    EntryValueDomain::Integer { bounds },
                    read(path),
                    package.name(),
                    entry.1.clone(),
                ));
            }
            RecordEntryMember::Record(nested) => {
                append_record_integer_values(package, entry, &nested, path, visited, read, values)?;
            }
        }
        path.pop();
    }
    visited.remove(record);
    Some(())
}

enum RecordEntryMember {
    Integer(Option<filament_exact::IntegerInterval>),
    Record(CheckedId),
}

#[ix_trace_rs::string_edge]
fn source_record_entry_members(
    package: &filament_contract_model::CheckedPackageV2,
    record: &CheckedId,
) -> Option<Vec<(String, RecordEntryMember)>> {
    use filament_contract_model::{
        BoundedDomainForm, CheckedLiteralValue, CheckedNodeKind, CheckedTerm, CompositeTypeForm,
        ScalarTypeForm,
    };

    let record_kind = CheckedNodeKind::CompositeType(CompositeTypeForm::Record);
    if package.node_kind(record) != Some(record_kind) {
        return Some(Vec::new());
    }
    let CheckedTerm::Aggregate { members, .. } = package.term(record)? else {
        return None;
    };
    let integer_member = |term: &CheckedTerm, wanted| {
        let CheckedTerm::Aggregate { members, .. } = term else {
            return None;
        };
        members.iter().find_map(|member| match member {
            CheckedTerm::Binding { name, value, .. } if name.as_ref() == wanted => {
                match value.literal_read()?.value {
                    CheckedLiteralValue::Integer(value) => Some(value),
                    _ => None,
                }
            }
            _ => None,
        })
    };
    let mut fields = Vec::new();
    for field in members {
        let CheckedTerm::Binding { name, value, .. } = field else {
            return None;
        };
        let value = match value.as_ref() {
            CheckedTerm::Aggregate { members, .. } => match members.as_slice() {
                [CheckedTerm::Binding { value, .. }] => value.as_ref(),
                _ => return None,
            },
            value => value,
        };
        let CheckedTerm::Reference { target } = value else {
            return None;
        };
        let member = match package.node_kind(target)? {
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange) => {
                let ty = package.term(target)?;
                RecordEntryMember::Integer(Some(
                    filament_exact::IntegerInterval::new(
                        integer_member(ty, "min")?,
                        integer_member(ty, "max")?,
                    )
                    .ok()?,
                ))
            }
            CheckedNodeKind::ScalarType(ScalarTypeForm::Integer) => {
                RecordEntryMember::Integer(None)
            }
            kind if kind == record_kind => RecordEntryMember::Record(target.clone()),
            _ => continue,
        };
        fields.push((name.to_string(), member));
    }
    Some(fields)
}

#[implements("FSpec-FR-322-AC-486", "FSpec-FR-331-AC-95")]
fn checked_declaration_locus<'a>(
    package: &'a filament_contract_model::CheckedPackageV2,
    node: &'a filament_contract_model::CheckedNodeId,
    dependencies: &BTreeMap<&str, (JsonValue, WireGraph)>,
) -> Option<(CheckedId, CheckedOccurrence, &'a str)> {
    use filament_contract_model::{CheckedNodeOwner, CheckedOccurrenceRole};

    let semantic_node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|candidate| &candidate.node_id == node)?;
    let local = |occurrence: &CheckedOccurrence| (node.clone(), occurrence.clone());
    let ((declaring_type, occurrence), owner) = match semantic_node.owner.as_ref()? {
        CheckedNodeOwner::Model { identity, .. } => {
            // FR-322 gives a domain-document declaration exactly one occurrence.
            // A domain identity can differ from the document that selected it.
            if !package
                .selected_model_packages()
                .any(|selected| selected == identity.as_ref())
            {
                let dependency = dependencies.get(node.package.as_ref())?;
                let owner = serde_json::to_value(semantic_node.owner.as_ref()?).ok()?;
                (
                    dependency_declaration_locus(
                        dependency,
                        CheckedOccurrenceRole::Generated,
                        |candidate| candidate["owner"] == owner,
                    )?,
                    node.package.as_ref(),
                )
            } else {
                let [occurrence] = semantic_node.occurrences.as_slice() else {
                    return None;
                };
                if occurrence.role != CheckedOccurrenceRole::Generated || occurrence.ordinal != 0 {
                    return None;
                }
                (local(occurrence), package.name())
            }
        }
        CheckedNodeOwner::Source { .. } => {
            let owner = serde_json::to_value(semantic_node.owner.as_ref()?).ok()?;
            let declaration = serde_json::to_value(semantic_node.declaration.as_ref()?).ok()?;
            if let Some(dependency) = dependencies.get(node.package.as_ref()) {
                (
                    dependency_declaration_locus(
                        dependency,
                        CheckedOccurrenceRole::Declaration,
                        |candidate| {
                            candidate["owner"] == owner && candidate["declaration"] == declaration
                        },
                    )?,
                    node.package.as_ref(),
                )
            } else {
                let mut occurrences = semantic_node
                    .occurrences
                    .iter()
                    .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration);
                let occurrence = occurrences.next()?;
                if occurrences.next().is_some() {
                    return None;
                }
                (local(occurrence), package.name())
            }
        }
        CheckedNodeOwner::ModelRoot { .. } => return None,
    };
    Some((declaring_type, occurrence, owner))
}

#[implements("FSpec-FR-322-AC-486", "FSpec-FR-331-AC-95")]
fn dependency_declaration_locus(
    (document, graph): &(JsonValue, WireGraph),
    role: filament_contract_model::CheckedOccurrenceRole,
    matches_declaration: impl Fn(&JsonValue) -> bool,
) -> Option<(CheckedId, CheckedOccurrence)> {
    use filament_contract_model::CheckedNodeId;

    let candidates = document["semantic_graph"]["nodes"].as_array()?;
    let mut matches = candidates
        .iter()
        .filter(|candidate| matches_declaration(candidate));
    let candidate = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    let occurrences = candidate["occurrences"].as_array()?;
    let occurrence = if role == filament_contract_model::CheckedOccurrenceRole::Generated {
        let [occurrence] = occurrences.as_slice() else {
            return None;
        };
        (occurrence["role"] == role.as_wire() && occurrence["ordinal"] == 0)
            .then_some(occurrence)?
    } else {
        let mut declarations = occurrences
            .iter()
            .filter(|occurrence| occurrence["role"] == role.as_wire());
        let declaration = declarations.next()?;
        declarations.next().is_none().then_some(declaration)?
    };
    let id: CheckedNodeId = serde_json::from_value(candidate["node_id"].clone()).ok()?;
    let key = graph.key(&id).ok()?;
    Some((
        graph.wire_id(&key).ok()?,
        serde_json::from_value(occurrence.clone()).ok()?,
    ))
}

#[implements("FR-621-AC-37")]
fn linked_result_answers(
    stage: Result<JsonValue, ToolFailure>,
    request: &ProviderRequest<'_>,
    backend: &BackendId,
    selections: &[&ProviderSelection<'_>],
    source: Option<&filament_contract_model::CheckedPackageV2>,
) -> Vec<ProviderAnswer> {
    const CONTRACT_VERSION: &str = "filament.backend-provider/v1";
    const CAPABILITY_VOCABULARY: &str = "filament.capability-kind/v1";
    const STAGE_MEMBERS: [&str; 7] = [
        "contract_version",
        "capability_vocabulary",
        "dispositions",
        "artifacts",
        "results",
        "counterexamples",
        "accounting",
    ];
    let failures = |failure| {
        request
            .items()
            .iter()
            .enumerate()
            .map(|(position, item)| {
                ProviderAnswer::new(
                    RequestIndex::new(position),
                    item.kind(),
                    ProviderVerdict::ToolFailed { cause: failure },
                )
                .expect("provider request indices fit accounting")
            })
            .collect()
    };
    let Ok(stage) = stage else {
        return failures(stage.expect_err("the error branch is selected"));
    };
    let Some(members) = stage.as_object() else {
        return failures(ToolFailure::MalformedBody);
    };
    let valid_stage = members.len() == STAGE_MEMBERS.len()
        && STAGE_MEMBERS
            .iter()
            .all(|member| members.contains_key(*member))
        && members.get("contract_version") == Some(&JsonValue::String(CONTRACT_VERSION.to_owned()))
        && members.get("capability_vocabulary")
            == Some(&JsonValue::String(CAPABILITY_VOCABULARY.to_owned()))
        && [
            "dispositions",
            "artifacts",
            "results",
            "counterexamples",
            "accounting",
        ]
        .iter()
        .all(|name| members.get(*name).is_some_and(JsonValue::is_array));
    if !valid_stage {
        return failures(ToolFailure::MalformedBody);
    }
    let counterexamples = members["counterexamples"]
        .as_array()
        .expect("array checked");
    let index = |member: &str| {
        linked_stage_rows(
            members[member].as_array().expect("array checked"),
            request.items().len(),
        )
    };
    let (results, dispositions, accounting) =
        match (index("results"), index("dispositions"), index("accounting")) {
            (Ok(results), Ok(dispositions), Ok(accounting)) => (results, dispositions, accounting),
            (Err(failure), _, _) | (_, Err(failure), _) | (_, _, Err(failure)) => {
                return failures(failure)
            }
        };
    request
        .items()
        .iter()
        .enumerate()
        .map(|(position, item)| {
            let local = RequestIndex::new(position);
            let kind = item.kind();
            let result = results.get(&position);
            let disposition = dispositions.get(&position);
            let entry_refusal = |refusal| {
                let received = result
                    .and_then(|row| row.value.get("result"))
                    .or_else(|| disposition.and_then(|row| row.value.get("disposition")))
                    .and_then(JsonValue::as_str)
                    .unwrap_or("invalid-result")
                    .to_owned();
                ProviderAnswer::new(local, kind, ProviderVerdict::Unknown)
                    .expect("provider request indices fit accounting")
                    .with_plugin_input(ProviderPluginInput::EntryRefusal { refusal, received })
            };
            let defect = |pointer: String, cause| {
                entry_refusal(fsl_replay::planner::ResultEntryRefusal {
                    item_index: position,
                    pointer,
                    cause,
                    original_inconclusive: None,
                })
            };
            use fsl_replay::planner::EntryCause;
            let disposition = match disposition {
                Some(row) if row.value["disposition"] == "supported" => {
                    if row
                        .value
                        .as_object()
                        .is_none_or(|members| members.len() != 2)
                    {
                        return defect(
                            format!("/dispositions/{}", row.offset),
                            EntryCause::UnknownMember,
                        );
                    }
                    None
                }
                other => other,
            };
            let (entry, settlement) = match (result, disposition) {
                (Some(result), None) => (result, AccountingSettlement::Result),
                (None, Some(disposition)) => (disposition, AccountingSettlement::Disposition),
                (Some(_), Some(disposition)) => {
                    return defect(
                        format!("/dispositions/{}/disposition", disposition.offset),
                        EntryCause::InvalidValue,
                    )
                }
                (None, None) => return defect("/results".to_owned(), EntryCause::MissingMember),
            };
            let Some(accounting_row) = accounting.get(&position) else {
                return defect("/accounting".to_owned(), EntryCause::MissingMember);
            };
            let accounting_pointer = || format!("/accounting/{}", accounting_row.offset);
            let Ok(accounting_record) =
                AccountingRecord::read_provider(accounting_row.value.clone())
            else {
                return defect(accounting_pointer(), EntryCause::InvalidValue);
            };
            if accounting_record
                .validate_identity(local, settlement)
                .is_err()
            {
                return defect(
                    format!("{}/settled_by", accounting_pointer()),
                    EntryCause::InvalidValue,
                );
            }
            let tool_unavailable = entry.value["result"] == "unsupported"
                && entry.value["diagnostic"]["code"] == "unsupported_projection"
                && entry.value["diagnostic"]["cause"] == "tool-unavailable";
            if settlement == AccountingSettlement::Result
                && accounting_record.tool().is_none()
                && !tool_unavailable
            {
                return defect(
                    format!("{}/tool", accounting_pointer()),
                    EntryCause::MissingMember,
                );
            }
            let answer = || {
                ProviderAnswer::new(local, kind, ProviderVerdict::Unknown)
                    .expect("provider request indices fit accounting")
                    .with_accounting(accounting_record)
            };
            if settlement == AccountingSettlement::Disposition {
                let parsed =
                    match read_linked_disposition(entry.value, request.entry_values(position)) {
                        Ok(parsed) => parsed,
                        Err((member, cause)) => {
                            return defect(
                                format!("/dispositions/{}{}", entry.offset, member),
                                cause,
                            )
                        }
                    };
                let mut answer = answer();
                answer.disposition = Some(Box::new(parsed));
                return answer;
            }
            let entry = entry.value;
            if let Err(refusal) = validate_routed_proof(entry, position, backend, kind) {
                return entry_refusal(refusal);
            }
            let read = match fsl_replay::planner::read_result_entry(
                entry,
                position,
                ProviderParty::FirstParty,
            ) {
                Ok(read) => read,
                Err(refusal) => return entry_refusal(refusal),
            };
            let failure = |cause| {
                ProviderAnswer::new(local, kind, ProviderVerdict::ToolFailed { cause })
                    .expect("provider request indices fit accounting")
            };
            if read.backend != *backend || usize::try_from(read.request_index) != Ok(position) {
                return failure(ToolFailure::UnroutedItem);
            }
            if read.kind.as_str() != capability_wire(kind) {
                return failure(ToolFailure::UnadvertisedKind);
            }
            if let Some(scope) = read.scope.as_deref().and_then(JsonValue::as_array) {
                let prepared = &request.entries[position];
                let expected = prepared
                    .values
                    .as_ref()
                    .filter(|_| prepared.projection_error.is_none())
                    .zip(source)
                    .and_then(|(values, package)| {
                        linked_proof_scope(
                            selections[position],
                            package,
                            &request.graph,
                            values,
                            backend,
                        )
                    });
                let Some(expected) = expected else {
                    let refusal = fsl_replay::planner::ResultEntryRefusal {
                        item_index: position,
                        pointer: "/scope".to_owned(),
                        cause: fsl_replay::planner::EntryCause::InvalidValue,
                        original_inconclusive: None,
                    };
                    return ProviderAnswer::new(local, kind, ProviderVerdict::Unknown)
                        .expect("provider request indices fit accounting")
                        .with_plugin_input(ProviderPluginInput::EntryRefusal {
                            refusal,
                            received: prepared.projection_error.as_ref().map_or_else(
                                || "unresolved checked entry values".to_owned(),
                                ToString::to_string,
                            ),
                        });
                };
                let common = scope
                    .iter()
                    .zip(&expected)
                    .take_while(|(left, right)| left == right)
                    .count();
                if common != scope.len() || common != expected.len() {
                    return entry_refusal(fsl_replay::planner::ResultEntryRefusal {
                        item_index: position,
                        pointer: format!("/scope/{common}/locus"),
                        cause: fsl_replay::planner::EntryCause::InvalidValue,
                        original_inconclusive: None,
                    });
                }
            }
            let (counterexample, assignments) = if let Some(counterexample_index) =
                read.counterexample
            {
                let Some(row) = usize::try_from(counterexample_index)
                    .ok()
                    .and_then(|index| counterexamples.get(index))
                else {
                    return failure(ToolFailure::UnroutedItem);
                };
                if row.get("request_index").and_then(JsonValue::as_u64) != Some(read.request_index)
                    || row.get("backend").and_then(JsonValue::as_str) != Some(backend.as_str())
                {
                    return failure(ToolFailure::UnroutedItem);
                }
                let Some(body) = row.get("counterexample").filter(|body| body.is_object()) else {
                    return failure(ToolFailure::MalformedBody);
                };
                if kind == Capability::ValueValidity
                    && fsl_replay::read_plugin_assignments(row).is_err()
                {
                    return failure(ToolFailure::MalformedBody);
                }
                let assignments = if kind == Capability::ValueValidity {
                    match fsl_replay::read_plugin_assignments(row) {
                        Ok(assignments) => Some(assignments),
                        Err(_) => return failure(ToolFailure::MalformedBody),
                    }
                } else {
                    None
                };
                (Some(body.clone()), assignments)
            } else {
                (None, None)
            };
            let mut answer = answer();
            answer.linked = Some(Box::new(LinkedResult {
                entry: read,
                counterexample,
                assignments,
            }));
            answer
        })
        .collect()
}

struct LinkedStageRow<'a> {
    offset: usize,
    value: &'a JsonValue,
}

fn linked_stage_rows(
    rows: &[JsonValue],
    item_count: usize,
) -> Result<BTreeMap<usize, LinkedStageRow<'_>>, ToolFailure> {
    let mut indexed = BTreeMap::new();
    for (offset, value) in rows.iter().enumerate() {
        let index = value
            .get("request_index")
            .and_then(JsonValue::as_u64)
            .ok_or(ToolFailure::MalformedBody)?;
        let index = usize::try_from(index).map_err(|_| ToolFailure::UnroutedItem)?;
        if index >= item_count
            || indexed
                .insert(index, LinkedStageRow { offset, value })
                .is_some()
        {
            return Err(ToolFailure::UnroutedItem);
        }
    }
    Ok(indexed)
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-2")]
fn read_linked_disposition(
    entry: &JsonValue,
    values: Option<&EntryValues>,
) -> Result<LinkedDisposition, (&'static str, fsl_replay::planner::EntryCause)> {
    use fsl_replay::planner::EntryCause;

    let members = entry.as_object().ok_or(("", EntryCause::WrongValueKind))?;
    let disposition = members
        .get("disposition")
        .ok_or(("/disposition", EntryCause::MissingMember))?
        .as_str()
        .ok_or(("/disposition", EntryCause::WrongValueKind))?;
    if members.keys().any(|name| {
        !matches!(
            name.as_str(),
            "request_index" | "disposition" | "diagnostic"
        )
    }) {
        return Err(("", EntryCause::UnknownMember));
    }
    if disposition == "requires-bound" {
        if members.contains_key("diagnostic") {
            return Err(("/diagnostic", EntryCause::UnknownMember));
        }
        let name = values.and_then(|values| {
            let mut candidates = values
                .values()
                .iter()
                .chain(
                    values
                        .preservation()
                        .iter()
                        .flat_map(PreservationEntryValues::parameters),
                )
                .filter(|value| value.read() && entry_value_needs_bound(value.domain()))
                .map(|value| match value.slot() {
                    EntryValueSlot::Parameter { name, .. } if !value.members().is_empty() => {
                        format!("{name}.{}", value.members().join("."))
                    }
                    EntryValueSlot::Parameter { name, .. } | EntryValueSlot::Field { name, .. } => {
                        name.clone()
                    }
                });
            let name = candidates.next()?;
            candidates.next().is_none().then_some(name)
        });
        return Ok(LinkedDisposition::RequiresBound { name });
    }
    if !matches!(disposition, "invalid-request" | "unsupported") {
        return Err(("/disposition", EntryCause::InvalidValue));
    }
    let diagnostic = members
        .get("diagnostic")
        .ok_or(("/diagnostic", EntryCause::MissingMember))?
        .as_object()
        .ok_or(("/diagnostic", EntryCause::WrongValueKind))?;
    if diagnostic
        .keys()
        .any(|name| !matches!(name.as_str(), "code" | "cause" | "detail"))
    {
        return Err(("/diagnostic", EntryCause::UnknownMember));
    }
    let text = |name, pointer, separator| {
        let value = diagnostic
            .get(name)
            .ok_or((pointer, EntryCause::MissingMember))?
            .as_str()
            .ok_or((pointer, EntryCause::WrongValueKind))?;
        let valid = value.as_bytes().first().is_some_and(u8::is_ascii_lowercase)
            && value.bytes().all(|byte| {
                byte.is_ascii_lowercase() || byte.is_ascii_digit() || byte == separator
            })
            && (separator != b'-' || value.split('-').all(|segment| !segment.is_empty()));
        if !valid {
            return Err((pointer, EntryCause::InvalidValue));
        }
        Ok(value.to_owned())
    };
    let code = text("code", "/diagnostic/code", b'_')?;
    let cause = text("cause", "/diagnostic/cause", b'-')?;
    let detail = diagnostic
        .get("detail")
        .map(|value| {
            value
                .as_object()
                .cloned()
                .ok_or(("/diagnostic/detail", EntryCause::WrongValueKind))
        })
        .transpose()?
        .unwrap_or_default();
    let diagnostic = fsl_replay::outcome::ItemDiagnostic::from_provider(code, cause, detail);
    Ok(if disposition == "unsupported" {
        LinkedDisposition::Unsupported(diagnostic)
    } else {
        LinkedDisposition::InvalidRequest(diagnostic)
    })
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-331-AC-95")]
fn validate_routed_proof(
    entry: &JsonValue,
    item_index: usize,
    backend: &BackendId,
    kind: Capability,
) -> Result<(), fsl_replay::planner::ResultEntryRefusal> {
    use fsl_replay::planner::{EntryCause, ResultEntryRefusal};

    if entry.get("result").and_then(JsonValue::as_str) != Some("proved") {
        return Ok(());
    }
    let required_basis = match (backend.as_str(), kind) {
        ("kani", Capability::ValueValidity | Capability::OperationContract) => "bounded-proof",
        ("verus", Capability::OperationContract) => "verus",
        _ => return Ok(()),
    };
    let refusal = |pointer: &str, cause| ResultEntryRefusal {
        item_index,
        pointer: pointer.to_owned(),
        cause,
        original_inconclusive: None,
    };
    let basis = entry
        .get("basis")
        .ok_or_else(|| refusal("/basis", EntryCause::MissingMember))?
        .as_object()
        .ok_or_else(|| refusal("/basis", EntryCause::WrongValueKind))?;
    match basis.get("type") {
        None => return Err(refusal("/basis/type", EntryCause::MissingMember)),
        Some(JsonValue::String(value)) if value == required_basis => {}
        Some(JsonValue::String(_)) => return Err(refusal("/basis/type", EntryCause::InvalidValue)),
        Some(_) => return Err(refusal("/basis/type", EntryCause::WrongValueKind)),
    }
    use fsl_replay::Certification;
    let actual = match entry.get("certification") {
        None => return Err(refusal("/certification", EntryCause::MissingMember)),
        Some(JsonValue::String(value)) => match value.as_str() {
            "uncertified" => Certification::Uncertified,
            "certified" => Certification::Certified,
            "trusted" => Certification::Trusted,
            _ => return Err(refusal("/certification", EntryCause::InvalidValue)),
        },
        Some(_) => return Err(refusal("/certification", EntryCause::WrongValueKind)),
    };
    if actual != Certification::Uncertified {
        return Err(refusal(
            "/certification",
            EntryCause::CertificationMismatch {
                expected: Some(Certification::Uncertified),
                actual,
            },
        ));
    }
    if entry.get("scope").is_none() {
        return Err(refusal("/scope", EntryCause::MissingMember));
    }
    Ok(())
}

/// Settle a provider item from its answer: a refusal of its target first,
/// then the refusal its request settled, then the verdict, whose
/// counterexample is replayed before it is anything but a candidate.
#[implements("FR-1044-AC-14", "FR-281-AC-27", "FSpec-FR-485-AC-13")]
pub(crate) fn finish(
    work: ProviderWork<'_>,
    settled: Option<Result<ProviderAnswer, Refusal>>,
    cancel: &Cancel,
    engine: &Engine,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<EngineReport, crate::analyze::AnalyzeRefusal> {
    let composition = matches!(work.selection, ProviderSelection::Composition(_, _));
    let mut contract = None;
    let mut composition_scope = None;
    let mut universe_selectors = &[][..];
    let target = match work.selection {
        ProviderSelection::Value(Ok(target)) => Some(*target),
        ProviderSelection::Value(Err(ValueCheckSelection::NoForm))
        | ProviderSelection::Contract(
            Err(fsl_replay::contract_check::ContractSelection::NoForm),
            _,
        ) => {
            return Ok(EngineReport::Refused(crate::analyze::invalid_input()));
        }
        ProviderSelection::Value(Err(ValueCheckSelection::MissingNode))
        | ProviderSelection::Contract(
            Err(
                fsl_replay::contract_check::ContractSelection::MissingNode
                | fsl_replay::contract_check::ContractSelection::Unbound(_),
            ),
            _,
        ) => return Ok(EngineReport::Refused(crate::analyze::incomplete_input())),
        ProviderSelection::Value(Err(ValueCheckSelection::Fault(fault)))
        | ProviderSelection::Contract(
            Err(fsl_replay::contract_check::ContractSelection::Fault(fault)),
            _,
        ) => return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code()))),
        // A contract and a composition have no value target to replay a
        // counterexample at: a `refuted` verdict is never accepted for them.
        ProviderSelection::Contract(Ok(request), selectors) => {
            contract = Some(*request);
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
    if let Some(disposition) = answer.disposition {
        use fsl_replay_base::proof_result::TerminalRecord as Observation;
        let backend = engine.id().clone();
        let report = match *disposition {
            LinkedDisposition::RequiresBound { name } => {
                EngineReport::Refused(Refusal::OperationContractRequiresBound {
                    finite_bound_available: true,
                    name,
                })
            }
            LinkedDisposition::Unsupported(diagnostic) => {
                let record = Observation::disposition_unsupported_by(
                    index,
                    Some(backend),
                    CatalogCode::new("unsupported_projection", "unsupported-construct"),
                    Default::default(),
                );
                EngineReport::Linked(Box::new(crate::analyze::LinkedObservation::disposition(
                    record, diagnostic,
                )))
            }
            LinkedDisposition::InvalidRequest(diagnostic) => {
                let record = Observation::disposition_invalid_request_by(
                    index,
                    Some(backend),
                    CatalogCode::new("invalid_capability", "invalid-value"),
                    Default::default(),
                );
                EngineReport::Linked(Box::new(crate::analyze::LinkedObservation::disposition(
                    record, diagnostic,
                )))
            }
        };
        return Ok(report.with_accounting(Ok(accounting)));
    }
    if let Some(linked) = answer.linked {
        let LinkedResult {
            entry,
            counterexample,
            assignments,
        } = *linked;
        if let (Some(request), Some(counterexample)) = (contract, counterexample.as_ref()) {
            let Ok(document) = serde_json::from_value(counterexample.clone()) else {
                return Ok(account_report(
                    ProviderReport::Failed(ToolFailure::MalformedBody),
                    accounting,
                ));
            };
            if request.claim.bound()
                || fsl_engine_arms::contract_check::routes_to_implementation_contract(
                    &request.claim,
                    &document,
                )
            {
                return Ok(crate::analyze::read_contract_item(
                    index,
                    engine.id().clone(),
                    request,
                    universe_selectors,
                    &document,
                    true,
                    work.prepared_replay.as_ref(),
                    cancel,
                    output,
                )?
                .with_accounting(Ok(accounting)));
            }
            if document.bound {
                return Ok(account_report(
                    ProviderReport::Failed(ToolFailure::MalformedBody),
                    accounting,
                ));
            }
        }
        if let (Some(target), Some(assignments)) = (target.as_ref(), assignments.as_deref()) {
            let budget = engine
                .max_cases()
                .map_or(manifest::DEFAULT_MAX_CASES.get(), |limit| limit.get());
            match replay_linked_value(target, assignments, cancel, budget) {
                LinkedValueReplay::Candidate(report) => match report {
                    report @ ValueReport::Found(
                        crate::value_check::ValueOutcome::Refuted(_),
                        _,
                        _,
                    ) => {
                        return Ok(account_report(ProviderReport::Replayed(report), accounting));
                    }
                    report => {
                        let (record, _) =
                            crate::analyze::settlement::value(report, index, engine.id().clone());
                        return Ok(EngineReport::Linked(Box::new(
                            crate::analyze::LinkedObservation::with_terminal(
                                entry,
                                index,
                                record,
                                counterexample,
                            ),
                        ))
                        .with_accounting(Ok(accounting)));
                    }
                },
                LinkedValueReplay::Refused(fault) => {
                    return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code())));
                }
                LinkedValueReplay::Unusable(_) => {
                    let record = linked_replay_parity_record(
                        index,
                        engine.id().clone(),
                        fsl_replay::ReplayResultVerdict::from_category(
                            filament_semantic_value::catalog::Category::Violation,
                        ),
                    );
                    return Ok(EngineReport::Linked(Box::new(
                        crate::analyze::LinkedObservation::with_terminal(
                            entry,
                            index,
                            record,
                            counterexample,
                        ),
                    ))
                    .with_accounting(Ok(accounting)));
                }
            }
        }
        return Ok(
            EngineReport::Linked(Box::new(crate::analyze::LinkedObservation::new(
                entry,
                index,
                counterexample,
            )))
            .with_accounting(Ok(accounting)),
        );
    }
    if let Some(plugin) = answer.plugin {
        return Ok(match plugin {
            ProviderPluginInput::Terminal { value, diagnostic } => {
                match settle_plugin_terminal(
                    *value,
                    diagnostic.map(|diagnostic| *diagnostic),
                    index,
                    engine.id().clone(),
                ) {
                    Ok(report) => account_report(report, accounting),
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
                    work.prepared_replay.as_ref(),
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
                let record = scalar_smt_inconclusive_record(index, engine.id().clone(), cause);
                let record = if let Some(run) = cross_check {
                    apply_cross_check(record, run)
                } else {
                    record
                };
                account_report(admitted_owner_result(record, None), accounting)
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
        work.prepared_replay.as_ref(),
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

fn account_engine_report(
    report: EngineReport,
    accounting: fsl_replay::outcome::accounting::AccountingRecord<fsl_replay::RecordedWarning>,
) -> EngineReport {
    match report {
        EngineReport::Provider(report) => {
            EngineReport::Provider(Box::new(ProviderReport::Accounted { report, accounting }))
        }
        refusal => refusal,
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
fn apply_cross_check(record: TerminalRecord, run: fsl_replay::CrossCheckRun) -> TerminalRecord {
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
    match cause {
        ScalarQueryInconclusiveCause::Cancelled(source) => {
            TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source })
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::MissingTool) => {
            TerminalRecord::unsupported(
                index,
                backend,
                fsl_replay::UnavailabilityCause::SolverAbsent,
            )
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::ProcessFailed) => {
            TerminalRecord::tool_failed(index, backend, fsl_replay::ToolFailure::Crash)
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::StoppedAtWallClockLimit) => {
            TerminalRecord::incomplete(index, backend, IncompleteCause::TimedOut)
        }
        ScalarQueryInconclusiveCause::Solver(
            SolverStatus::StoppedAtInputLimit | SolverStatus::StoppedAtOutputLimit,
        ) => TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted),
        ScalarQueryInconclusiveCause::Solver(SolverStatus::Cancelled) => {
            TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::Cancelled {
                    source: filament_exact::CancelCause::Requested,
                },
            )
        }
        ScalarQueryInconclusiveCause::Solver(SolverStatus::Sat | SolverStatus::Unsat) => {
            TerminalRecord::failed(index, backend)
        }
        ScalarQueryInconclusiveCause::Model(
            ScalarSmtModelFailure::TooManyBytes
            | ScalarSmtModelFailure::TooComplex
            | ScalarSmtModelFailure::TooManyDigits,
        ) => TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted),
        ScalarQueryInconclusiveCause::ReplayParity => replay_parity_record(index, backend),
        ScalarQueryInconclusiveCause::ReplayFault => TerminalRecord::failed(index, backend),
        ScalarQueryInconclusiveCause::Association
        | ScalarQueryInconclusiveCause::CrossCheckDisagreement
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
        | ProviderPluginInput::ScalarSmtInconclusive(_) => {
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
    target: Option<ValueTarget>,
    contract: Option<crate::contract_check::ContractRequest<'_>>,
    composition_scope: Option<CompositionScope<'_>>,
    composition: bool,
    index: RequestIndex,
    universe_selectors: &[fsl_semantics::model::observation::DocumentRef],
    prepared_replay: Option<&fsl_replay::contract_check::ContractReplayRequest<'_>>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<EngineReport, crate::analyze::AnalyzeRefusal> {
    let (verdict, evidence) = answer;
    let budget = engine
        .max_cases()
        .unwrap_or(manifest::DEFAULT_MAX_CASES)
        .get();
    Ok(match target {
        Some(target) => value::report(&target, verdict, evidence, cancel, budget),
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
                        settle_package_interface_mismatch, settle_source_interface_mismatch,
                        MismatchSettlementRefusal,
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
                                output,
                            )
                        }
                        CompositionScope::Admitted(scope, claim) => {
                            let mut ledger = scope.budget.lock().map_err(|_| {
                                crate::analyze::AnalyzeRefusal::InterfaceMismatchLedger
                            })?;
                            let result = settle_package_interface_mismatch(
                                index,
                                engine.id().clone(),
                                scope.package,
                                &claim,
                                &claimed,
                                &mut ledger,
                                output,
                            );
                            if result.is_err() {
                                native_denial =
                                    fsl_package_base::NativeRowError::from_budget(&ledger);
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
                Some(request) => match crate::analyze::read_contract_item(
                    index,
                    engine.id().clone(),
                    request,
                    universe_selectors,
                    &counterexample,
                    false,
                    prepared_replay,
                    cancel,
                    output,
                )? {
                    EngineReport::Contract(report) => {
                        EngineReport::Provider(Box::new(ProviderReport::Contract(report)))
                    }
                    report => report,
                },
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

fn linked_replay_parity_record(
    index: RequestIndex,
    backend: BackendId,
    replayed: fsl_replay::ReplayResultVerdict,
) -> TerminalRecord {
    TerminalRecord::inconclusive(
        index,
        backend,
        InconclusiveCause::ReplayParity(fsl_replay::DisagreementCause::Verdicts {
            proved: fsl_replay::ReplayResultVerdict::from_category(
                filament_semantic_value::catalog::Category::Violation,
            ),
            replayed,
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
) -> Result<Vec<serde_json::Value>, serde_json::Error> {
    use fsl_package_base::wire_id::{component_key_held, key_subject_package};
    use serde::ser::Error as _;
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
                .ok_or_else(|| {
                    serde_json::Error::custom("a component-guarantee key names no dependency")
                })?;
            let expected = assumed.next().ok_or_else(|| {
                serde_json::Error::custom("a component guarantee has no derived assumption vector")
            })?;
            premise["key"] =
                component_key_held(graph, &key, expected).map_err(serde_json::Error::custom)?;
            Ok(premise)
        })
        .collect()
}

#[cfg(test)]
mod item_projection_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay::{Certification, ItemLabel, OutcomeItemError, ProofBasis};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-286-AC-14")]
    fn provider_item_spends_one_request_owner_and_preserves_denial() {
        let results = |bytes| ProviderResults {
            records: vec![TerminalRecord::proved(
                RequestIndex::new(0),
                BackendId::new("provider-fixture"),
                1,
            )],
            counterexamples: vec![],
            diagnostics: vec![],
            output_admission: std::cell::RefCell::new(OutputAdmission::new(
                OutputAdmissionLimits {
                    work_units: 100_000,
                    output_bytes: bytes,
                },
            )),
        };
        let mut probe = results(100_000);
        let item = probe.item(RequestIndex::new(0)).unwrap().unwrap();
        assert_eq!(item.request_index(), RequestIndex::new(0));
        assert_eq!(item.result(), ItemLabel::Proved);
        assert_eq!(item.certification(), Some(Certification::Certified));
        let cost = probe.output_admission.borrow().output_bytes();
        assert!(cost > 0);

        let mut exact = results(cost);
        assert!(exact.item(RequestIndex::new(99)).unwrap().is_none());
        assert_eq!(exact.output_admission.borrow().output_bytes(), 0);
        let first = exact.item(RequestIndex::new(0)).unwrap().unwrap();
        assert_eq!(first.result(), ItemLabel::Proved);
        assert_eq!(exact.output_admission.borrow().output_bytes(), cost);
        for _ in 0..2 {
            let failure = exact.item(RequestIndex::new(0)).unwrap_err();
            assert!(matches!(failure,
                OutcomeItemError::CauseProjection(fsl_replay::CauseCodecError::OutputAdmission(
                    OutputAdmissionFailure::OutputBytes { limit, consumed, requested }
                )) if limit == cost && consumed == cost && requested > 0
            ));
            assert_eq!(exact.output_admission.borrow().output_bytes(), cost);
            assert_eq!(exact.records[0].request_index(), RequestIndex::new(0));
            assert!(matches!(
                exact.records[0].value().proof_basis(),
                Some(ProofBasis::Checks { success_checks: 1 })
            ));
            assert_eq!(
                exact.records[0].value().certification(),
                Some(Certification::Certified)
            );
        }
    }
}
