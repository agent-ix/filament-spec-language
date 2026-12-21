// SPDX-License-Identifier: AGPL-3.0-or-later
//! Running a case through FSL's library operation (FR-565).

use filament_checked::key::DeclarationKey;
use filament_checked::model::capability::Capability;
use filament_eval::{CallFailure, Evaluation, ExecutionBackendChoice};
use filament_exact::{Bounds, Cancel, Integer, StorageBudget, StorageClass, Value};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeRequest, ClaimItem, DeadlineSupply, DispositionDiagnostic,
    Engines, ItemCounterexample, ItemForm, ItemOptions, NegotiatedItem, Payload, ProbabilisticItem,
    ProbabilisticLimits, SourceProvision, SubjectBinding, TemporalItem,
};
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use fsl_analyze::monitor::{monitor, MonitorClause, MonitorLimits, MonitorRequest, MonitorTrace};
use fsl_analyze::provider;
use fsl_eval::execution::{
    execute, ExecuteLimits, ExecuteRequest, ExecuteSelection, PrepareLimits, SuppliedBackends,
};
use fsl_eval::simulation::model::PopulationUniverse;
use fsl_foundation::diagnostic::{StageFailure, Staged};
use fsl_foundation::QualifiedName;
use fsl_foundation::{BackendId, RequestIndex, SourceIdentity};
use fsl_replay::spine::{
    check, package, parse, run, select, AdmittedModels, Call, CallArgument, CheckedUnit,
    DependencyInput, FrontEndFailure, OverObject, PackageEmissionLimits, ParseRequest,
    ParsedUnitSource, SpineLimits,
};
use fsl_replay::{
    IncompleteCause, ObjectEnvironment, Operation, OutcomeDocument, OutcomeItem, OutcomeItemError,
    TerminalRecord,
};
use fsl_route::request::ExtentClassification;
use fsl_route::routing::RouteDisposition;
use fsl_route::{Candidate, EvidenceKind, Registry};
use fsl_semantics::check::NegotiationOutcome;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{document_reference, DocumentProvision, DocumentRef};
use ix_trace_rs::implements;

use crate::fault_backend::FaultInjectingBackend;
use crate::matrix::{
    AnalyzeInput, ArgumentValue, BackendPlan, Cancellation, CaseInput, EngineItem, ExecuteArgument,
    ExecuteInput, FrontEndInput, FrontEndLimit, Input, MatrixCase, MonitorInput, PluginSettlement,
    ProveInput, RequestParameters, SubjectInput,
};

/// The typed outcome of a case: an FR-286 document, or for a `prove` case
/// the FR-286 item.
#[derive(Debug)]
pub enum Report {
    /// The operation's outcome document.
    Document(Box<OutcomeDocument>),
    /// The one item a `prove` case yields.
    Item(Box<OutcomeItem>),
}

/// What running a case returns: the typed outcome and its FR-285 exit code.
///
/// The comparison surface between the library and the CLI is the typed
/// document, which the driver encodes with its own canonical encoder
/// (FR-565); this crate writes no bytes of its own.
#[derive(Debug)]
pub struct CaseOutcome {
    report: Report,
    records: Vec<TerminalRecord>,
    execution: Option<ExecuteResult>,
    counterexamples: Vec<ItemCounterexample>,
    exit_code: u8,
}

/// The typed library result of an `execute` case (FR-279, FR-564-AC-3): what
/// `fsl_eval::execution::execute` returns for the case's request, before the
/// FR-286 document is written. It has no equality: `Evaluation` and the
/// completed `Value` have none, and a `Debug` rendering is not an equality
/// contract, so a caller compares the `CallFailure` (which has one) or the
/// document.
#[derive(Clone, Debug)]
pub struct ExecuteResult(std::sync::Arc<Result<Evaluation, CallFailure>>);

impl ExecuteResult {
    /// The `Evaluation` the backend returned, or the `CallFailure`.
    pub fn result(&self) -> &Result<Evaluation, CallFailure> {
        &self.0
    }
}

impl CaseOutcome {
    fn of(
        report: Report,
        records: Vec<TerminalRecord>,
        execution: Option<ExecuteResult>,
        counterexamples: Vec<ItemCounterexample>,
    ) -> Self {
        let category = match &report {
            Report::Document(document) => document.category(),
            Report::Item(item) => item.category(),
        };
        Self {
            report,
            records,
            execution,
            counterexamples,
            exit_code: category.exit_code(),
        }
    }

    /// The typed document, or for a `prove` case the item.
    #[must_use]
    pub fn report(&self) -> &Report {
        &self.report
    }

    /// The terminal records an `analyze` or `prove` case's engines settled,
    /// in request order; empty for every other verb and for a stage failure.
    #[must_use]
    pub fn records(&self) -> &[TerminalRecord] {
        &self.records
    }

    /// The typed `execute` result of an `execute` case; `None` for every
    /// other verb.
    #[must_use]
    pub fn execution(&self) -> Option<&ExecuteResult> {
        self.execution.as_ref()
    }

    /// The one counterexample of each `refuted` record, in request order
    /// (FR-281); empty for every other verb and outcome.
    #[must_use]
    pub fn counterexamples(&self) -> &[ItemCounterexample] {
        &self.counterexamples
    }

    /// The O-16 category of the document or item.
    #[must_use]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        match &self.report {
            Report::Document(document) => document.category(),
            Report::Item(item) => item.category(),
        }
    }

    /// The FR-285 exit code of the outcome's category.
    #[must_use]
    pub fn exit_code(&self) -> u8 {
        self.exit_code
    }
}

/// The stage of running a case that failed (FR-565).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaseStage {
    /// Reading the case's inputs: its unit, packages and snapshot documents.
    Read,
    /// Checking the case's unit, or preparing the claim or subject checked
    /// from it.
    Check,
    /// The `package` operation.
    Package,
    /// The `execute` operation.
    Execute,
    /// The `analyze` operation.
    Analyze,
    /// The `monitor` operation.
    Monitor,
    /// The `prove` operation.
    Prove,
    /// Building the typed document or item from the operation's records.
    Document,
}

/// Why a case could not be run to an outcome: the failure of running it as
/// such, not an outcome of its operation, which is never an error whatever
/// its category.
#[derive(Debug)]
pub struct CaseError {
    /// The stage that failed.
    pub stage: CaseStage,
    /// Why a record was no item, when that is what failed.
    pub cause: Option<Box<OutcomeItemError>>,
    /// A bounded kernel stop while constructing the case outcome.
    pub stop: Option<filament_exact::Stop>,
}

impl core::fmt::Display for CaseError {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            formatter,
            "running the case failed at stage {:?}",
            self.stage
        )
    }
}

impl core::error::Error for CaseError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        self.cause
            .as_deref()
            .map(|cause| cause as &(dyn core::error::Error + 'static))
    }
}

impl CaseError {
    const fn at(stage: CaseStage) -> Self {
        Self {
            stage,
            cause: None,
            stop: None,
        }
    }

    /// A record that is no outcome item (FR-286).
    fn item(cause: OutcomeItemError) -> Self {
        Self {
            stage: CaseStage::Document,
            cause: Some(Box::new(cause)),
            stop: None,
        }
    }

    fn stopped(stop: filament_exact::Stop) -> Self {
        Self {
            stage: CaseStage::Document,
            cause: None,
            stop: Some(stop),
        }
    }
}

/// Run `case` through FSL's library operation with an empty registry and
/// `Engines::fsl()`: the first-slice configuration FR-566 compares the
/// others to. The driver passes its own registry to [`run_case_with`].
///
/// # Errors
///
/// [`CaseError`] when the case's data does not reach the operation under
/// test.
pub fn run_case(case: &MatrixCase) -> Result<CaseOutcome, CaseError> {
    let engines = Engines::fsl().map_err(|_| CaseError::at(CaseStage::Analyze))?;
    run_case_with(case, &Registry::new(), &engines)
}

/// Run `case` with the caller's registry and engines. A case whose
/// operation takes neither ignores them.
///
/// # Errors
///
/// As [`run_case`].
pub fn run_case_with(
    case: &MatrixCase,
    registry: &Registry,
    engines: &Engines,
) -> Result<CaseOutcome, CaseError> {
    // The cases here route their items by hand, so layer R's registry has no
    // part in them; FR-566 holds the outcome unchanged whatever it holds.
    let _ = registry;
    let cancel = operation_handle(case.cancellation);
    let parameters = &case.parameters;
    let mut records = Vec::new();
    let mut execution = None;
    let mut counterexamples = Vec::new();
    let report = match &case.input {
        CaseInput::Check(input) => front_end(input, false, parameters, &cancel)?,
        CaseInput::Package(input) => front_end(input, true, parameters, &cancel)?,
        CaseInput::Execute(input) => run_execute(input, parameters, &cancel, &mut execution)?,
        CaseInput::Analyze(input) => run_analyze(
            input,
            parameters,
            engines,
            &cancel,
            &mut records,
            &mut counterexamples,
        )?,
        CaseInput::Monitor(input) => run_monitor(input, parameters, &cancel)?,
        CaseInput::Prove(input) => run_prove(
            input,
            parameters,
            engines,
            &cancel,
            &mut records,
            &mut counterexamples,
        )?,
    };
    Ok(CaseOutcome::of(report, records, execution, counterexamples))
}

/// The handle the operation under test is called with: cancelled before the
/// call when the plan says so (FR-564: no timing is involved).
fn operation_handle(plan: Cancellation) -> Cancel {
    let cancel = Cancel::new();
    if let Cancellation::BeforeCall(cause) = plan {
        cancel.cancel(cause);
    }
    cancel
}

fn prerequisite<E>(stage: CaseStage) -> impl Fn(E) -> CaseError {
    move |_| CaseError::at(stage)
}

/// A unit parsed and its models selected, at default limits and with an
/// uncancelled handle: the stages before the operation under test.
struct Prepared {
    package_name: &'static str,
    parsed: ParsedUnitSource,
    models: AdmittedModels,
    packages: ModelPackageInput,
}

impl Prepared {
    fn new(
        unit: &Input,
        packages: &[Input],
        parameters: &RequestParameters,
    ) -> Result<Self, CaseError> {
        let uncancelled = Cancel::new();
        let defaults = SpineLimits::default();
        let bounds = Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            uncancelled.clone(),
        );
        let storage = StorageBudget::new(StorageClass::Builder, u64::MAX);
        let identity = SourceIdentity::new(parameters.source_authority, parameters.source_identity);
        let parsed = parse(
            &ParseRequest {
                source: &identity,
                path: unit.file_name,
                bytes: unit.bytes,
            },
            defaults.source,
            &uncancelled,
        )
        .map_err(prerequisite(CaseStage::Read))?
        .into_value();
        let packages = fsl_model_intake::package_input(
            packages.iter().map(|package| package.bytes),
            &bounds,
            &storage,
        )
        .map_err(prerequisite(CaseStage::Read))?;
        let models = select(&parsed, &packages, defaults.model, &bounds, &storage)
            .map_err(prerequisite(CaseStage::Check))?
            .into_value();
        Ok(Self {
            package_name: parameters.package_name,
            parsed,
            models,
            packages,
        })
    }

    fn check(
        &self,
        limits: SpineLimits,
        cancel: &Cancel,
    ) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
        let bounds = Bounds::new(
            fsl_replay_base::limits::default_value_limits(),
            cancel.clone(),
        );
        let storage = StorageBudget::new(StorageClass::Builder, u64::MAX);
        check(
            &self.parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                self.package_name.to_owned(),
                &self.models,
                &DependencyInput::default(),
                limits,
                &bounds,
                &storage,
            ),
        )
    }

    /// The unit checked at default limits with an uncancelled handle.
    fn checked(self) -> Result<(CheckedUnit, ModelPackageInput), CaseError> {
        let checked = self
            .check(SpineLimits::default(), &Cancel::new())
            .map_err(prerequisite(CaseStage::Check))?
            .into_value();
        Ok((checked, self.packages))
    }
}

/// `check` or `package` over the case's unit.
#[implements("FR-565-AC-2")]
fn front_end(
    input: &FrontEndInput,
    packaged: bool,
    parameters: &RequestParameters,
    cancel: &Cancel,
) -> Result<Report, CaseError> {
    let defaults = SpineLimits::default();
    let prepared = Prepared::new(&input.unit, input.packages, parameters)?;
    if !packaged {
        let limits = match input.limit {
            FrontEndLimit::S3Nodes(nodes) => SpineLimits {
                checking: CheckingLimits::new(nodes)
                    .with_input_bytes(defaults.checking.input_bytes()),
                ..defaults
            },
            FrontEndLimit::Default
            | FrontEndLimit::OutputBytes(_)
            | FrontEndLimit::OutputBytesOneBelowEmitted => defaults,
        };
        let checked = prepared.check(limits, cancel);
        return Ok(Report::Document(Box::new(OutcomeDocument::from_check(
            &checked,
        ))));
    }
    let checked = match prepared.check(defaults, &Cancel::new()) {
        Ok(checked) => checked.into_value(),
        Err(failure) => {
            return Ok(Report::Document(Box::new(OutcomeDocument::from_package(
                &Err(failure),
            ))));
        }
    };
    let limits = match input.limit {
        FrontEndLimit::OutputBytes(bytes) => {
            PackageEmissionLimits::default().with_output_bytes(bytes)
        }
        FrontEndLimit::OutputBytesOneBelowEmitted => one_below_emitted(&checked),
        FrontEndLimit::Default | FrontEndLimit::S3Nodes(_) => PackageEmissionLimits::default(),
    };
    let emitted = package(&checked, limits, cancel);
    Ok(Report::Document(Box::new(OutcomeDocument::from_package(
        &emitted,
    ))))
}

/// The package limits whose `emit.output_bytes` is one below the canonical size
/// of the package `checked` emits: emitted once without a byte limit, read back
/// and re-encoded by `filament_canonical`, the encoder whose byte meter the limit
/// bounds (FR-255, FR-277-AC-1). When the unlimited emission or the read-back
/// fails the limits stay at their defaults, so the case reports that failure.
#[implements("FR-564-AC-2")]
fn one_below_emitted(checked: &CheckedUnit) -> PackageEmissionLimits {
    let Ok(emitted) = package(checked, PackageEmissionLimits::default(), &Cancel::new()) else {
        return PackageEmissionLimits::default();
    };
    let emitted = emitted.into_value();
    let Ok(document) = filament_canonical::read(emitted.package().bytes(), u64::MAX) else {
        return PackageEmissionLimits::default();
    };
    let Ok(encoded) =
        filament_canonical::to_vec(&document, filament_canonical::Limits::new(u64::MAX))
    else {
        return PackageEmissionLimits::default();
    };
    let canonical = u64::try_from(encoded.len()).unwrap_or(u64::MAX);
    PackageEmissionLimits::default().with_output_bytes(canonical.saturating_sub(1))
}

/// `execute` over the case's unit: the typed result of
/// `fsl_eval::execution::execute` over the checked package (FR-279), and the
/// FR-286 document of the same call through [`run_with_backends`], the
/// function-call path the `fsl` CLI takes (FR-296). The typed call runs over
/// a package checked with an uncancelled handle, so a pre-cancelled handle
/// reaches the seam as `CallFailure::Cancelled`.
#[implements("FR-279-AC-6", "FR-564-AC-3")]
fn run_execute(
    input: &ExecuteInput,
    parameters: &RequestParameters,
    cancel: &Cancel,
    typed: &mut Option<ExecuteResult>,
) -> Result<Report, CaseError> {
    let accounting = parameters.accounting;
    let choice = match input.backend {
        BackendPlan::Interpreter => ExecutionBackendChoice::Interpreter,
        BackendPlan::JitNotSupplied => ExecutionBackendChoice::Jit,
        BackendPlan::FaultInjecting => ExecutionBackendChoice::Jit,
    };
    let fault_injecting = FaultInjectingBackend;
    let backends = match input.backend {
        BackendPlan::FaultInjecting => SuppliedBackends {
            aot: None,
            jit: Some(&fault_injecting),
        },
        BackendPlan::Interpreter | BackendPlan::JitNotSupplied => SuppliedBackends::default(),
    };
    let value = |argument: &ExecuteArgument| match argument.value {
        ArgumentValue::Integer(value) => Value::Integer(Integer::from(value)),
        ArgumentValue::Boolean(value) => Value::Boolean(value),
    };

    let (checked, _) = Prepared::new(&input.unit, &[], parameters)?.checked()?;
    let bounds = fsl_replay_spine::route::route_bounds(parameters.accounting, cancel);
    let storage = StorageBudget::new(StorageClass::Builder, u64::MAX);
    let function = QualifiedName::unqualified(input.function, &bounds, &storage).map_err(
        |error| match error {
            fsl_foundation::QualifiedNameError::Stopped(stop) => CaseError::stopped(stop),
            _ => CaseError::at(CaseStage::Execute),
        },
    )?;
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: function,
            arguments: input.arguments.iter().map(value).collect(),
            environment: ObjectEnvironment::default(),
        },
        backend: choice,
    };
    let limits = ExecuteLimits {
        prepare: PrepareLimits::default(),
        session: Default::default(),
    };
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let evaluated = filament_semantic_value::supplied_stop::SuppliedRun::new(
        Default::default(),
        bounds.clone(),
        storage.clone(),
    )
    .map_err(CallFailure::Supplied)
    .and_then(|mut run| {
        execute(
            checked.package(),
            &request,
            &backends,
            &limits,
            &mut ctx,
            &mut run,
            cancel,
        )
        .map(|executed| executed.evaluation)
    });
    *typed = Some(ExecuteResult(std::sync::Arc::new(evaluated)));

    let call = Call {
        clocks: Default::default(),
        canonical_values: false,
        wire_arguments: Vec::new(),
        snapshot: None,
        function: input.function.to_owned(),
        arguments: input
            .arguments
            .iter()
            .map(|argument| CallArgument {
                parameter: argument.parameter.to_owned(),
                value: value(argument),
            })
            .collect(),
        accounting,
        storage: Default::default(),
        supplied: Default::default(),
        backend: choice,
        live_occurrences: fsl_replay::spine::DEFAULT_LIVE_OCCURRENCES,
    };
    let mut result = run(fsl_replay::RunRequest {
        integer_division: None,
        profile_catalog: None,
        execution: Some(fsl_replay::backends::ExecutionSupply {
            backends: &backends,
            prepare: &PrepareLimits::default(),
        }),
        ..fsl_replay::RunRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new(
                    parameters.source_authority,
                    parameters.source_identity,
                ),
                package_name: parameters.package_name.to_owned(),
                path: input.unit.file_name,
                bytes: input.unit.bytes,
            },
            &ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            cancel,
        )
    })
    .map(|execution| execution.outcome);
    Ok(Report::Document(Box::new(
        OutcomeDocument::from_run(&mut result, None)
            .map_err(|cause| CaseError::item(OutcomeItemError::CauseProjection(cause)))?,
    )))
}

/// The snapshot documents by the reference each names itself with.
fn snapshot_provision(documents: &[Input]) -> Result<DocumentProvision, CaseError> {
    documents
        .iter()
        .map(|document| {
            let reference =
                document_reference(document.bytes).ok_or(CaseError::at(CaseStage::Read))?;
            Ok((reference, document.bytes.to_vec()))
        })
        .collect()
}

/// A checked model subject and the members of its binding.
struct Subject {
    parameters: RequestParameters,
    unit: &'static [u8],
    checked: CheckedUnit,
    packages: ModelPackageInput,
    snapshots: DocumentProvision,
    initial: Vec<DocumentRef>,
    universes: Vec<PopulationUniverse>,
}

impl Subject {
    fn new(input: &SubjectInput, parameters: &RequestParameters) -> Result<Self, CaseError> {
        let (checked, packages) =
            Prepared::new(&input.unit, input.packages, parameters)?.checked()?;
        Ok(Self {
            parameters: *parameters,
            unit: input.unit.bytes,
            checked,
            packages,
            snapshots: snapshot_provision(input.snapshots)?,
            initial: input
                .initial
                .iter()
                .map(|(authority, identity)| DocumentRef {
                    authority: (*authority).to_owned(),
                    identity: (*identity).to_owned(),
                })
                .collect(),
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: input.population.package.to_owned(),
                    node: input.population.node.to_owned(),
                },
                keys: input
                    .population
                    .keys
                    .iter()
                    .map(|key| (*key).to_owned())
                    .collect(),
            }],
        })
    }

    fn binding(&self) -> SubjectBinding<'_> {
        SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.initial.clone(),
            universes: self.universes.clone(),
        }
    }

    /// The source bytes of the package under the labels it names.
    fn provision(&self) -> SourceProvision {
        SourceProvision::single(self.checked.package().checker_record().source(), self.unit)
    }

    /// The item, negotiated by the case: an item for the engine that runs it,
    /// or (FR-281-AC-3) one whose disposition is `unsupported`.
    fn work(&self, item: &EngineItem, cancel: &Cancel) -> Result<NegotiatedItem, CaseError> {
        let graph = self.checked.package().checker_record();
        let bounds = fsl_replay_spine::route::route_bounds(self.parameters.accounting, cancel);
        let storage = StorageBudget::new(StorageClass::Builder, u64::MAX);
        let claim = |name: &str| {
            graph
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .find(|claim| claim.name() == name)
                .and_then(|claim| claim.occurrence().cloned())
                .ok_or(CaseError::at(CaseStage::Check))
        };
        let request_index = RequestIndex::new(0);
        let parameters = &self.parameters;
        let supported = |backend: &str, claim, kind, extent, form| {
            let candidate = Candidate::new(BackendId::new(backend));
            NegotiatedItem {
                item: ClaimItem {
                    request_index,
                    claim,
                    kind,
                    extent,
                    backend: Some(BackendId::new(backend)),
                    candidates: vec![candidate.clone()],
                    options: ItemOptions::default(),
                    form: Some(form),
                },
                disposition: RouteDisposition::Supported(candidate),
                diagnostic: None,
            }
        };
        let unbounded = ExtentClassification::Unbounded {
            finite_bound_available: true,
        };
        let temporal = |max_states: Option<usize>| -> Result<_, CaseError> {
            let [node] = graph.checked().temporal_clauses() else {
                return Err(CaseError::at(CaseStage::Check));
            };
            let mut limits = fsl_replay::ModelCheckLimits::default();
            if let Some(max_states) = max_states {
                limits.limits.max_states = max_states;
            }
            Ok((
                OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
                ItemForm::Temporal(TemporalItem {
                    limits,
                    ..TemporalItem::default()
                }),
            ))
        };
        Ok(match item {
            EngineItem::Statistical { claim: name } => supported(
                "en-4",
                claim(name)?,
                Capability::ProbabilisticSatisfaction,
                unbounded,
                ItemForm::Probabilistic(ProbabilisticItem {
                    evidence: EvidenceKind::Statistical,
                    limits: ProbabilisticLimits::Statistical(
                        fsl_replay::statistical::StatisticalLimits::default(),
                    ),
                    method: Some(fsl_replay::statistical::StatisticalMethod::Okamoto),
                    seed: Some(parameters.statistical_seed),
                    sampler: Some(
                        filament_semantic_value::selection::DefinitionRef::new(
                            parameters.sampler.0,
                            parameters.sampler.1,
                        )
                        .map_err(prerequisite(CaseStage::Check))?,
                    ),
                    max_witnesses: Some(parameters.max_witnesses),
                    workers: None,
                    symmetry: Vec::new(),
                    timed_sampling: None,
                }),
            ),
            EngineItem::Clause => {
                let (key, form) = temporal(parameters.max_states)?;
                supported(
                    "en-1",
                    key,
                    Capability::TemporalSatisfaction,
                    ExtentClassification::Bounded,
                    form,
                )
            }
            EngineItem::UnsupportedClause => {
                let (key, form) = temporal(parameters.max_states)?;
                let mut negotiated = supported(
                    "en-1",
                    key,
                    Capability::TemporalSatisfaction,
                    ExtentClassification::Bounded,
                    form,
                );
                negotiated.item.candidates.clear();
                negotiated.item.backend = None;
                negotiated.disposition = RouteDisposition::Unsupported;
                negotiated.diagnostic = Some(DispositionDiagnostic {
                    code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    payload: Payload::Kind(Capability::TemporalSatisfaction),
                });
                negotiated
            }
            EngineItem::Exact { claim: name } => {
                let mut limits = ExactProbLimits::default();
                if let Some(max_states) = parameters.max_states {
                    limits.model.limits.max_states = max_states;
                }
                supported(
                    "en-5",
                    claim(name)?,
                    Capability::ProbabilisticSatisfaction,
                    unbounded,
                    ItemForm::Probabilistic(ProbabilisticItem {
                        evidence: EvidenceKind::Exact,
                        limits: ProbabilisticLimits::Exact(limits),
                        method: None,
                        seed: None,
                        sampler: None,
                        max_witnesses: None,
                        workers: None,
                        symmetry: Vec::new(),
                        timed_sampling: None,
                    }),
                )
            }
            EngineItem::Schedulability { claim: name } => {
                let selected = graph
                    .checked()
                    .task_sets()
                    .claims()
                    .iter()
                    .find(|claim| claim.name() == *name)
                    .ok_or(CaseError::at(CaseStage::Check))?;
                let claim =
                    fsl_semantics::check::schedule_claim_occurrence(selected, &bounds, &storage)
                        .map_err(CaseError::stopped)?
                        .ok_or(CaseError::at(CaseStage::Check))?;
                let candidate = Candidate::new(BackendId::new("en-7"));
                NegotiatedItem {
                    item: ClaimItem {
                        request_index,
                        claim,
                        kind: Capability::Schedulability,
                        extent: unbounded,
                        backend: Some(BackendId::new("en-7")),
                        candidates: vec![candidate.clone()],
                        options: ItemOptions::default(),
                        form: None,
                    },
                    disposition: RouteDisposition::Supported(candidate),
                    diagnostic: None,
                }
            }
        })
    }
}

/// The document of a stage that stopped without a result.
fn stopped_document<C>(
    operation: Operation,
    failure: StageFailure<C>,
    refused: impl FnOnce(&C) -> OutcomeDocument,
) -> OutcomeDocument {
    match failure.into_refused() {
        Ok(cause) => refused(&cause),
        Err(stopped) => OutcomeDocument::from_stopped(operation, stopped),
    }
}

#[implements("FR-565-AC-2")]
fn run_analyze(
    input: &AnalyzeInput,
    parameters: &RequestParameters,
    engines: &Engines,
    cancel: &Cancel,
    settled: &mut Vec<TerminalRecord>,
    refuted: &mut Vec<ItemCounterexample>,
) -> Result<Report, CaseError> {
    let document = match input {
        AnalyzeInput::Engine {
            subject,
            item,
            deadline,
        } => {
            let subject = Subject::new(subject, parameters)?;
            let request = AnalyzeRequest {
                binding: subject.binding(),
                items: vec![subject.work(item, cancel)?],
                provision: subject.provision(),
                certification: Default::default(),
                invocation: None,
            };
            let mut limits = AnalyzeLimits::published(*deadline);
            match analyze(
                subject.checked.package(),
                &request,
                engines,
                &limits,
                cancel,
            ) {
                Ok(staged) => {
                    let mut outcome = staged.into_value();
                    let document = outcome.document().map_err(CaseError::item)?;
                    settled.extend(outcome.records);
                    refuted.extend(outcome.counterexamples);
                    document
                }
                Err(failure) => {
                    stopped_document(Operation::Analyze, failure, |refusal| refusal.document())
                }
            }
        }
    };
    Ok(Report::Document(Box::new(document)))
}

fn run_monitor(
    input: &MonitorInput,
    parameters: &RequestParameters,
    cancel: &Cancel,
) -> Result<Report, CaseError> {
    let (checked, packages) = Prepared::new(&input.unit, input.packages, parameters)?.checked()?;
    let snapshots = snapshot_provision(input.snapshots)?;
    let request = MonitorRequest {
        clauses: input
            .clauses
            .iter()
            .map(|name| MonitorClause {
                name: (*name).to_owned(),
                over: Some(OverObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        input.population.to_owned(),
                    ),
                    key: input.key.to_owned(),
                }),
            })
            .collect(),
        trace: MonitorTrace::Document(input.trace.bytes),
        snapshots: &snapshots,
        packages: &packages,
        sources: &[],
        temporal_selections: &[],
    };
    let defaults = SpineLimits::default();
    let limits = MonitorLimits {
        clause: fsl_replay::spine::CarriedClauseLimits {
            observation: Default::default(),
            model: defaults.model,
            max_window_values: parameters.max_window_values,
            covered_positions: defaults.progress.covered_positions,
        },
        retained_positions: fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        retained_identities: fsl_analyze::monitor::DEFAULT_RETAINED_IDENTITIES,
    };
    let bounds = fsl_replay_spine::route::route_bounds(parameters.accounting, cancel);
    let mut context =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let document = match monitor(checked.package(), &request, &limits, &mut context) {
        Ok(staged) => staged
            .value()
            .document()
            .map_err(|_| CaseError::at(CaseStage::Document))?,
        Err(failure) => stopped_document(Operation::Monitor, failure, |refusal| refusal.document()),
    };
    Ok(Report::Document(Box::new(document)))
}

#[implements("FR-565-AC-2")]
fn run_prove(
    input: &ProveInput,
    parameters: &RequestParameters,
    engines: &Engines,
    cancel: &Cancel,
    settled: &mut Vec<TerminalRecord>,
    refuted: &mut Vec<ItemCounterexample>,
) -> Result<Report, CaseError> {
    let (record, item) = match input {
        ProveInput::Provider { subject, item } => {
            let subject = Subject::new(subject, parameters)?;
            let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
            let mut records = provider::run(
                subject.checked.package(),
                &subject.binding(),
                &subject.provision(),
                &[subject.work(item, cancel)?],
                engines,
                &limits,
                cancel,
                Default::default(),
            );
            let index = match records.records.as_slice() {
                [record] => record.request_index(),
                _ => return Err(CaseError::at(CaseStage::Document)),
            };
            let item = records
                .item(index)
                .map_err(CaseError::item)?
                .ok_or(CaseError::at(CaseStage::Document))?;
            let [record] = <[TerminalRecord; 1]>::try_from(records.records)
                .map_err(|_| CaseError::at(CaseStage::Document))?;
            refuted.extend(records.counterexamples);
            (record, item)
        }
        ProveInput::Plugin(settlement) => {
            let mut record = plugin_record(*settlement);
            let item = OutcomeItem::from_terminal(&mut record);
            (record, item)
        }
    };
    settled.push(record);
    Ok(Report::Item(Box::new(item)))
}

/// FR-291: the record FSL builds from a plugin run's settlement.
fn plugin_record(settlement: PluginSettlement) -> TerminalRecord {
    let index = RequestIndex::new(0);
    let backend = BackendId::new("fsl.test-plugin");
    match settlement {
        PluginSettlement::TimedOut => {
            TerminalRecord::incomplete(index, backend, IncompleteCause::TimedOut)
        }
        PluginSettlement::Cancelled(source) => {
            TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source })
        }
        PluginSettlement::Failed(failure) => TerminalRecord::tool_failed(index, backend, failure),
    }
}

#[cfg(test)]
mod case_error_source_tests {
    use super::{CaseError, CaseStage};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay::{CauseCodecError, OutcomeItemError};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn case_error_retains_original_output_denials_and_concrete_source() {
        type Deny = fn(&mut OutputAdmission) -> Result<(), OutputAdmissionFailure>;
        type Project = fn(OutputAdmissionFailure) -> CauseCodecError;
        let cases: [(Deny, Project, OutputAdmissionFailure, &str); 2] = [
            (
                |owner| owner.admit_work(5),
                CauseCodecError::OutputAdmission,
                OutputAdmissionFailure::Work {
                    limit: 11,
                    consumed: 7,
                    requested: 5,
                },
                "CaseError { stage: Document, cause: Some(CauseProjection(OutputAdmission(Work { limit: 11, consumed: 7, requested: 5 }))) }",
            ),
            (
                |owner| owner.admit_output_bytes(6),
                CauseCodecError::IncompleteProjectionAdmission,
                OutputAdmissionFailure::OutputBytes {
                    limit: 9,
                    consumed: 4,
                    requested: 6,
                },
                "CaseError { stage: Document, cause: Some(CauseProjection(IncompleteProjectionAdmission(OutputBytes { limit: 9, consumed: 4, requested: 6 }))) }",
            ),
        ];
        for (deny, project, expected, debug) in cases {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: 11,
                output_bytes: 9,
            });
            owner.admit_work(7).expect("initial work is admitted");
            owner
                .admit_output_bytes(4)
                .expect("initial output is admitted");
            let failure = deny(&mut owner).expect_err("the next request exceeds its bound");
            assert_eq!(failure, expected);

            // Use the same production conversion as the document/prove routes.
            // This completed-denial host wrapper may allocate; no zero-allocation
            // assertion is made about it.
            let error = CaseError::item(OutcomeItemError::CauseProjection(project(failure)));
            assert_eq!(error.stage, CaseStage::Document);
            let original = core::error::Error::source(&error)
                .expect("the original item projection is the immediate source")
                .downcast_ref::<OutcomeItemError>()
                .expect("the source retains its concrete item-error identity");
            let OutcomeItemError::CauseProjection(projection) = original else {
                panic!("the original projection error is retained");
            };
            let actual = match projection {
                CauseCodecError::OutputAdmission(failure)
                | CauseCodecError::IncompleteProjectionAdmission(failure) => failure,
                other => panic!("the original admission denial is retained: {other:?}"),
            };
            assert_eq!(*actual, expected);
            assert_eq!((owner.work_units(), owner.output_bytes()), (7, 4));
            assert_eq!((owner.work_limit(), owner.output_limit()), (11, 9));
            assert_eq!(
                error.to_string(),
                "running the case failed at stage Document"
            );
            assert_eq!(format!("{error:?}"), debug);
        }
    }

    #[test]
    #[trace("FR-565-AC-2")]
    fn case_error_without_item_cause_retains_read_stage_and_no_source() {
        let error = CaseError::at(CaseStage::Read);
        assert_eq!(error.stage, CaseStage::Read);
        assert!(error.cause.is_none());
        assert!(core::error::Error::source(&error).is_none());
        assert_eq!(error.to_string(), "running the case failed at stage Read");
        assert_eq!(
            format!("{error:?}"),
            "CaseError { stage: Read, cause: None }"
        );
    }
}
