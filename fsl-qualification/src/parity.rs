// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563: compare every supplied non-interpreter backend with the
//! interpreter over selected corpus vectors and reproducible generated units.

use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use filament_eval::{
    CallFailure, Evaluation, ExecutionBackendChoice, FamilyOutcome, UnsupportedCause,
};
use filament_exact::{
    planned_equality, Bounds, Cancel, Decimal, Integer, Outcome, Stop, StorageBudget, StorageClass,
    Value, ValueLimits,
};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::coverage::entry_within_coverage;
use fsl_eval::execution::{
    BackendCoverage, CallLimits, EntrySelection, Interpreter, PrepareFailure, PrepareLimits,
    PreparedEntries, SuppliedBackend,
};
use fsl_foundation::diagnostic::{Code, LimitExceeded, StageFailure};
use fsl_foundation::QualifiedName;
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_replay::spine::{
    admit_parsed_unit_list, package, parse, preflight_unit_list, select_units, AdmittedModels,
    CheckedUnit, DependencyInput, FrontEndFailure, ParseRequest, SpineLimits,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::AdmittedObservations;

mod native_request;

#[cfg(feature = "test-support")]
pub mod backend_conformance;

use crate::call_input::CallSchemas;
use ix_trace_rs::implements;

/// FR-295's default seed, the ASCII bytes `FSL-JIT1` read as a big-endian
/// integer.
pub const DEFAULT_PARITY_SEED: u64 = 0x5153_4C2D_4A49_5431;

/// Draw the parser's S1 work-unit bound for one generated source, using a
/// stable per-index mix so a draw does not depend on generator consumption.
/// The test-support parity harness uses the six ticket-requested bounds.
#[cfg(any(test, feature = "test-support"))]
pub fn seeded_source_work_budget(seed: u64, generated_index: u64) -> usize {
    let mut value = seed
        .wrapping_add(generated_index.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .wrapping_add(0xd1b5_4a32_d192_ed03);
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    ((value ^ (value >> 31)) % 6) as usize
}

/// Deterministic parser work-unit bounds for generated indices `0..count`.
#[cfg(any(test, feature = "test-support"))]
pub fn seeded_source_work_budgets(seed: u64, count: u64) -> impl Iterator<Item = (u64, usize)> {
    (0..count).map(move |index| (index, seeded_source_work_budget(seed, index)))
}

/// The model used by generated Seq invariant parity units.
const GENERATED_SEQ_MODEL: &[u8] =
    include_bytes!("../../fsl-conformance/cases/counter-package.json");

/// The generator input and the corpus read in place by [`run_parity`].
#[derive(Debug)]
pub struct ParityInputs {
    /// The corpus directory containing `complete-v1.json` and vector inputs.
    pub corpus: PathBuf,
    /// The generated-unit seed (FR-295 default: [`DEFAULT_PARITY_SEED`]).
    pub seed: u64,
    /// The number of admitted generated units (default 10,000).
    pub count: u64,
    /// Test-only admitted state-clause parity cases.
    #[cfg(feature = "test-support")]
    pub clauses: Vec<ParityClauseCase>,
    /// Test-only checked function parity cases.
    #[cfg(feature = "test-support")]
    pub functions: Vec<ParityFunctionCase>,
}

impl ParityInputs {
    /// Inputs for `corpus`, using FR-295's default seed and unit count.
    #[must_use]
    pub fn new(corpus: impl Into<PathBuf>) -> Self {
        Self {
            corpus: corpus.into(),
            seed: DEFAULT_PARITY_SEED,
            count: 10_000,
            #[cfg(feature = "test-support")]
            clauses: Vec::new(),
            #[cfg(feature = "test-support")]
            functions: Vec::new(),
        }
    }
}

/// One test-only, already checked state-clause parity case.
#[cfg(feature = "test-support")]
#[derive(Debug)]
pub struct ParityClauseCase {
    /// Reproducibility identifier.
    pub id: String,
    /// Exact source bytes used to create the checked package.
    pub source: Vec<u8>,
    /// Every source file forming the package.
    pub source_files: Vec<SourceFile>,
    /// The linked package whose clause was checked.
    pub package: Arc<CheckedPackage>,
    /// The selected clause name.
    pub clause: String,
    /// Admitted observations for the selected clause.
    pub observations: Arc<AdmittedObservations>,
}

/// One test-only, already checked function parity case.
#[cfg(feature = "test-support")]
#[derive(Debug)]
pub struct ParityFunctionCase {
    /// Reproducibility identifier.
    pub id: String,
    /// Exact source bytes used to create the checked package.
    pub source: Vec<u8>,
    /// Every source file forming the package.
    pub source_files: Vec<SourceFile>,
    /// The linked package whose function was checked.
    pub package: Arc<CheckedPackage>,
    /// The selected function name.
    pub function: String,
    /// Argument tuples compared for the selected function.
    pub arguments: Vec<Arc<[Value]>>,
}

/// The value limits parity calls run under by default, and under which
/// generated values are admitted: every value the generator builds fits.
const PARITY_VALUES: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 10,
    value_occurrences: 1 << 20,
};

/// Bounds for parity calls, unit generation and report retention.
#[derive(Clone, Copy, Debug)]
pub struct ParityLimits {
    /// Maximum number of retained findings per backend (default 100).
    pub max_reported: usize,
    /// Maximum number of generated draws checking may refuse (default 10,000).
    /// The next refused draw ends generation with a
    /// [`FindingKind::GeneratorExhausted`] finding.
    pub max_discarded: u64,
    /// Backend preparation bounds.
    pub prepare: PrepareLimits,
    /// Value limits every parity call and comparison fits.
    pub value_limits: ValueLimits,
}

impl Default for ParityLimits {
    fn default() -> Self {
        Self {
            max_reported: 100,
            max_discarded: 10_000,
            prepare: PrepareLimits::default(),
            value_limits: PARITY_VALUES,
        }
    }
}

/// The comparison member in which a backend differs from the interpreter.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParityMember {
    /// The backend returned `Ok` where the interpreter returned `Err`, or vice versa.
    OkAgainstErr,
    /// The outcome kind.
    OutcomeKind,
    /// The completed value.
    CompletedValue,
    /// The typed outcome cause.
    TypedCause,
    /// The source location.
    Location,
    /// The operation loss records.
    Losses,
    /// A stop that differs: its limit, bound and size, or its cause.
    StopCause,
    /// A `CallFailure` variant or payload.
    CallFailurePayload,
}

/// A parity finding kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FindingKind {
    /// A result member differs from the interpreter.
    Difference(ParityMember),
    /// Repeated calls to the backend returned different results.
    Nondeterministic,
    /// An unsupported entry's constructs all lie in the declared coverage.
    CoverageGap,
    /// Backend preparation failed for a unit prepared by the reference.
    PrepareFailed,
    /// The backend compared no entry.
    EmptyComparison,
    /// The interpreter returned an internal `Fault`, from a call or from
    /// preparing a unit, or FSL's checking or packaging of a generated unit
    /// did. The last has no entry: its unit and source are the drawn one's.
    ReferenceFault,
    /// Checking refused more generated draws than
    /// [`ParityLimits::max_discarded`], so the generated units were not all
    /// run. The finding's unit and source are the last refused draw's.
    GeneratorExhausted,
    /// The interpreter's `prepare` of a unit reached the named bound: one
    /// finding for each entry of the unit.
    ReferencePrepareLimit(LimitExceeded),
    /// A selected corpus vector could not be built into a parity case, and
    /// its expected disposition does not excuse that.
    UnbuildableCase(UnbuildableCause),
}

/// One finding with the reproducibility fields FR-295 requires.
#[derive(Debug)]
pub struct Finding {
    /// The finding kind.
    pub kind: FindingKind,
    /// The non-interpreter backend.
    pub backend: ExecutionBackendChoice,
    /// Seed used for the generated corpus.
    pub seed: u64,
    /// Generated unit index or corpus vector identifier.
    pub unit: String,
    /// Exact unit source bytes.
    pub source: Vec<u8>,
    /// Every source file of a multi-file unit, including its corpus path.
    pub source_files: Vec<SourceFile>,
    /// Function entry.
    pub entry: String,
    /// The argument tuple.
    pub arguments: Vec<Value>,
    /// Typed reference result, absent only for findings that occur before a call.
    pub reference: Option<Result<Evaluation, CallFailure>>,
    /// Typed backend result, absent only for findings that occur before a call.
    pub result: Option<Result<Evaluation, CallFailure>>,
    /// Typed backend preparation failure when `kind` is `PrepareFailed`.
    pub prepare_failure: Option<PrepareFailure>,
}

/// One exact source file that forms a parity unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceFile {
    /// The relative path named by the corpus, or generated-unit path.
    pub path: String,
    /// Exact source bytes.
    pub bytes: Vec<u8>,
}

/// One entry the backend listed unsupported.
#[derive(Debug)]
pub struct UnsupportedRecord {
    /// Corpus vector identifier or generated-unit index.
    pub unit: String,
    /// Function entry.
    pub entry: String,
    /// The backend's typed unsupported reason.
    pub reason: filament_eval::UnsupportedEntry,
}

/// One backend's parity totals and retained details.
#[derive(Debug)]
pub struct BackendReport {
    /// The non-interpreter backend.
    pub backend: ExecutionBackendChoice,
    /// Calls compared with the interpreter.
    pub compared: u64,
    /// Unsupported entries, including their typed reasons.
    pub unsupported: Vec<UnsupportedRecord>,
    /// Findings retained up to `max_reported`.
    pub findings: Vec<Finding>,
    /// All findings, including findings beyond the retained limit.
    pub total_findings: u64,
}

/// Why a selected corpus vector could not be built into a parity case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnbuildableCause {
    /// A named file could not be read.
    UnreadableFile(String),
    /// A named file's path is absolute or has a parent component.
    UnsafePath(String),
    /// The vector or its call file lacks the named member or file kind, or the
    /// member is not of its declared shape.
    MissingMember(&'static str),
    /// The vector names more than one call file, or names more than one source
    /// file and a later step of its build fails.
    DuplicateFile,
    /// The named call file is not a JSON document, is not an FR-336
    /// `CallInput` in a way no other cause names, or holds a refused
    /// value limit.
    InvalidCall(String),
    /// An object context or population file is not an identified state
    /// snapshot.
    InvalidObservations,
    /// The input adapters cannot decode the argument at this position.
    UndecodableArgument(usize),
    /// The call supplies an argument at this position, the first for which
    /// the function declares no parameter.
    ExtraArgument(usize),
    /// A step of the build ended in an internal fault.
    Fault,
    /// Compiling the sources with the models ended in a typed refusal or a
    /// reached limit.
    Uncompilable,
    /// Admission of the object environment ended in a typed refusal or a
    /// reached limit.
    RefusedObservations,
    /// The sources declare no function of the called name.
    UnknownFunction(String),
    /// The owner's admission of the argument at this position ended in a typed
    /// refusal or a reached limit.
    RefusedArgument(usize),
    /// A bounded conversion or admission stopped with this kernel cause.
    Stopped(std::sync::Arc<Stop>),
    /// An admitted observation carries its canonical bounded stop record.
    StoppedRecord(std::sync::Arc<fsl_foundation::stop_record::StopRecord>),
    /// The request names an accounting limit the native call API cannot
    /// enforce without changing the call's evaluation semantics.
    UnrepresentedAccountingLimit(String),
}

impl UnbuildableCause {
    /// Whether a vector that expects a refusal may be unbuildable for this
    /// cause without a finding: only for a typed refusal FSL itself gives.
    /// Every other cause is a defect of the vector's input or of its
    /// decoding, or an internal fault, and is a finding whatever the vector
    /// expects.
    #[must_use]
    pub const fn excused_by_expected_refusal(&self) -> bool {
        match self {
            Self::Uncompilable
            | Self::RefusedObservations
            | Self::UnknownFunction(_)
            | Self::RefusedArgument(_) => true,
            Self::UnreadableFile(_)
            | Self::UnsafePath(_)
            | Self::MissingMember(_)
            | Self::DuplicateFile
            | Self::InvalidCall(_)
            | Self::InvalidObservations
            | Self::UndecodableArgument(_)
            | Self::ExtraArgument(_)
            | Self::Stopped(_)
            | Self::StoppedRecord(_)
            | Self::UnrepresentedAccountingLimit(_)
            | Self::Fault => false,
        }
    }
}

/// A selected corpus vector that is no parity case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnbuildableCase {
    /// The vector's identifier.
    pub id: String,
    /// Why no case could be built.
    pub cause: UnbuildableCause,
    /// Whether the vector's own expected disposition is `refusal`. Such a
    /// vector is listed without a finding when its cause allows it
    /// ([`UnbuildableCause::excused_by_expected_refusal`]).
    pub expected_refusal: bool,
}

/// A selected native request outcome checked against its corpus oracle before
/// backend execution because the native runtime cannot prepare a call case.
#[derive(Clone, Debug)]
pub struct NativeOutcomeReport {
    /// Corpus vector identifier.
    pub id: String,
    /// Whether the typed native outcome matches the expected category,
    /// diagnostic code/cause/details and source locus.
    pub matched: bool,
    /// Expected native outcome value from the corpus.
    pub expected: serde_json::Value,
    /// Typed native outcome projected into those corpus members.
    pub actual: serde_json::Value,
}

/// The report of [`run_parity`].
#[derive(Debug)]
pub struct ParityReport {
    /// The generated-unit seed.
    pub seed: u64,
    /// Generated units admitted plus corpus vectors built into parity cases.
    pub units: u64,
    /// Corpus vectors not selected as parity cases.
    pub not_selected: u64,
    /// Generated draws that checking refused.
    pub discarded: u64,
    /// Every selected corpus vector that could not be built into a parity
    /// case, in corpus order.
    pub unbuildable: Vec<UnbuildableCase>,
    /// Native outcomes oracle-checked before backend execution.
    pub native_outcomes: Vec<NativeOutcomeReport>,
    /// One report per supplied backend, preserving caller order.
    pub backends: Vec<BackendReport>,
}

impl ParityReport {
    /// 0 when all backends have no finding, 1 when any finding exists.
    #[must_use]
    pub fn exit_code(&self) -> u8 {
        u8::from(
            self.backends
                .iter()
                .any(|backend| backend.total_findings != 0)
                || self.native_outcomes.iter().any(|outcome| !outcome.matched),
        )
    }
}

/// Why parity stopped without a verdict.
#[derive(Debug, thiserror::Error)]
pub enum ParityRefusal {
    /// The caller supplied no non-interpreter backend.
    #[error("empty-scope: no non-interpreter backend was supplied")]
    EmptyScope,
    /// The corpus document was absent, unreadable, not JSON or without a
    /// `vectors` array, or a vector had no id or another vector's id. A
    /// problem confined to one vector's own members and files never refuses
    /// the run.
    #[error("unreadable-corpus: {0}")]
    UnreadableCorpus(PathBuf),
    /// The caller cancelled the run before it finished.
    #[error("cancelled")]
    Cancelled,
    /// Bounded equality stopped without caller cancellation, so the parity
    /// result has no equality verdict.
    #[error("bounded completed-value comparison stopped: {0:?}")]
    Stopped(Stop),
}

impl ParityRefusal {
    /// A refusal exits 2 under FR-353.
    #[must_use]
    pub const fn exit_code(&self) -> u8 {
        2
    }
}

/// A supplied backend and its optional FR-560 construct coverage.
pub type BackendEntry<'a> = (
    ExecutionBackendChoice,
    &'a dyn SuppliedBackend,
    Option<&'a BackendCoverage>,
);

/// Run every backend against the interpreter over corpus and generated cases.
///
/// # Errors
/// Returns [`ParityRefusal`] when the backend set is empty, the corpus
/// document is refused as [`ParityRefusal::UnreadableCorpus`] describes, or
/// `cancel` requests cancellation before completion. A unit or vector that
/// cannot be built or prepared never refuses the run.
pub fn run_parity(
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    limits: &ParityLimits,
    cancel: &Cancel,
) -> Result<ParityReport, ParityRefusal> {
    let interpreter = Interpreter;
    run_with_reference(&interpreter, backends, inputs, limits, cancel, None)
}

/// Test-only parity entry point that substitutes the reference evaluator.
#[cfg(feature = "test-support")]
pub fn run_parity_with_reference(
    reference: &dyn SuppliedBackend,
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    limits: &ParityLimits,
    cancel: &Cancel,
) -> Result<ParityReport, ParityRefusal> {
    run_with_reference(reference, backends, inputs, limits, cancel, None)
}

#[implements("FR-563-AC-21")]
pub(crate) fn run_selected(
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    limits: &ParityLimits,
    cancel: &Cancel,
    selection: &crate::qualification::ResolvedSelection,
) -> Result<ParityReport, ParityRefusal> {
    run_with_reference(
        &Interpreter,
        backends,
        inputs,
        limits,
        cancel,
        Some(selection),
    )
}

#[cfg(feature = "test-support")]
#[implements("FR-563-AC-21")]
pub(crate) fn run_selected_with_reference(
    reference: &dyn SuppliedBackend,
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    limits: &ParityLimits,
    cancel: &Cancel,
    selection: &crate::qualification::ResolvedSelection,
) -> Result<ParityReport, ParityRefusal> {
    run_with_reference(reference, backends, inputs, limits, cancel, Some(selection))
}

struct ParityFunction {
    name: String,
    arguments: Vec<ParityArgumentTuple>,
}

#[derive(Debug)]
enum ParityArgumentTuple {
    Owned(Vec<Value>),
    Shared(Arc<[Value]>),
}

impl ParityArgumentTuple {
    fn as_slice(&self) -> &[Value] {
        match self {
            Self::Owned(values) => values,
            Self::Shared(values) => values,
        }
    }

    fn as_mut_slice(&mut self) -> Option<&mut [Value]> {
        match self {
            Self::Owned(values) => Some(values),
            Self::Shared(_) => None,
        }
    }
}

struct ParityClause {
    name: String,
    observations: Arc<AdmittedObservations>,
}

enum UnitPackage {
    Checked(Box<CheckedUnit>),
    #[cfg(feature = "test-support")]
    Direct(Arc<CheckedPackage>),
}

impl UnitPackage {
    fn package(&self) -> &CheckedPackage {
        match self {
            Self::Checked(checked) => checked.package(),
            #[cfg(feature = "test-support")]
            Self::Direct(package) => package,
        }
    }
}

struct ParityUnit {
    id: String,
    source: Vec<u8>,
    source_files: Vec<SourceFile>,
    package: UnitPackage,
    environment: ObjectEnvironment,
    functions: Vec<ParityFunction>,
    clauses: Vec<ParityClause>,
}

impl ParityUnit {
    fn finding_unit(&self) -> FindingUnit {
        FindingUnit {
            id: self.id.clone(),
            source: self.source.clone(),
            source_files: self.source_files.clone(),
        }
    }
}

struct CompiledSources {
    checked: CheckedUnit,
    models: AdmittedModels,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    wire_graph: fsl_replay::WireGraph,
}

#[implements("FR-563-AC-21")]
fn run_with_reference(
    reference: &dyn SuppliedBackend,
    backends: &[BackendEntry<'_>],
    inputs: &ParityInputs,
    limits: &ParityLimits,
    cancel: &Cancel,
    selection: Option<&crate::qualification::ResolvedSelection>,
) -> Result<ParityReport, ParityRefusal> {
    if backends.is_empty() {
        return Err(ParityRefusal::EmptyScope);
    }
    if cancel.cause().is_some() {
        return Err(ParityRefusal::Cancelled);
    }

    let corpus = corpus_units(&inputs.corpus, cancel, selection)?;
    let not_selected = corpus.not_selected;
    #[allow(unused_mut)]
    let mut units = corpus.units;
    let native_outcomes = corpus
        .native_outcomes
        .into_iter()
        .map(native_outcome_report)
        .collect::<Vec<_>>();
    #[cfg(feature = "test-support")]
    units.extend(inputs.clauses.iter().map(|clause| ParityUnit {
        id: clause.id.clone(),
        source: clause.source.clone(),
        source_files: clause.source_files.clone(),
        package: UnitPackage::Direct(Arc::clone(&clause.package)),
        environment: ObjectEnvironment::default(),
        functions: Vec::new(),
        clauses: vec![ParityClause {
            name: clause.clause.clone(),
            observations: Arc::clone(&clause.observations),
        }],
    }));
    #[cfg(feature = "test-support")]
    units.extend(inputs.functions.iter().map(|function| ParityUnit {
        id: function.id.clone(),
        source: function.source.clone(),
        source_files: function.source_files.clone(),
        package: UnitPackage::Direct(Arc::clone(&function.package)),
        environment: ObjectEnvironment::default(),
        functions: vec![ParityFunction {
            name: function.function.clone(),
            arguments: function
                .arguments
                .iter()
                .cloned()
                .map(ParityArgumentTuple::Shared)
                .collect(),
        }],
        clauses: Vec::new(),
    }));
    let mut reports = backends
        .iter()
        .map(|(choice, _, _)| BackendReport {
            backend: *choice,
            compared: 0,
            unsupported: Vec::new(),
            findings: Vec::new(),
            total_findings: 0,
        })
        .collect::<Vec<_>>();
    let mut unbuildable = Vec::new();
    for (case, read) in corpus.unbuildable {
        if !(case.expected_refusal && case.cause.excused_by_expected_refusal()) {
            let source = read.source();
            let entry = read.entry.clone();
            let source_files = read.source_files();
            for report in &mut reports {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::UnbuildableCase(case.cause.clone()),
                        report.backend,
                        inputs.seed,
                        FindingUnit {
                            id: case.id.clone(),
                            source: source.clone(),
                            source_files: source_files.clone(),
                        },
                        FindingCall {
                            entry: entry.clone(),
                            ..FindingCall::default()
                        },
                    ),
                );
            }
        }
        unbuildable.push(case);
    }
    let mut unit_count = native_outcomes.len() as u64;
    for unit in units {
        check_cancel(cancel)?;
        unit_count = unit_count.saturating_add(1);
        compare_unit(
            reference,
            backends,
            &unit,
            inputs.seed,
            limits,
            cancel,
            &mut reports,
        )?;
    }

    let mut generator = ProgramGenerator::new(inputs.seed);
    let mut generated_index = 0_u64;
    let mut admitted = 0_u64;
    let mut discarded = 0_u64;
    while admitted < inputs.count {
        check_cancel(cancel)?;
        let index = generated_index;
        generated_index = generated_index.saturating_add(1);
        let generated_bounds = fsl_replay_spine::route::route_bounds(limits.value_limits, cancel);
        let generated_ctx = fsl_replay_spine::route::route_ctx(
            &generated_bounds,
            filament_eval::StorageLimits::default(),
        );
        let (source, mut functions) = generator
            .unit(index, generated_ctx.bounds(), generated_ctx.builder())
            .map_err(ParityRefusal::Stopped)?;
        let checked = match compile_unit(&source, &format!("generated-{index}"), cancel) {
            Ok(checked) => checked,
            // The checker is part of the oracle, so its fault is no refused
            // draw. The draw takes one of the requested places, which ends a
            // run whose every draw faults.
            Err(CompileStop::Fault) => {
                check_cancel(cancel)?;
                record_draw_finding(
                    &mut reports,
                    limits.max_reported,
                    &FindingKind::ReferenceFault,
                    inputs.seed,
                    index,
                    &source,
                );
                admitted = admitted.saturating_add(1);
                continue;
            }
            Err(CompileStop::Refused) => {
                check_cancel(cancel)?;
                discarded = discarded.saturating_add(1);
                if discarded <= limits.max_discarded {
                    continue;
                }
                record_draw_finding(
                    &mut reports,
                    limits.max_reported,
                    &FindingKind::GeneratorExhausted,
                    inputs.seed,
                    index,
                    &source,
                );
                break;
            }
            Err(CompileStop::Stopped(stop)) => return Err(ParityRefusal::Stopped(stop)),
        };
        materialize_composite_arguments(
            checked.package(),
            &mut functions,
            generated_ctx.bounds(),
            generated_ctx.builder(),
        )
        .map_err(ParityRefusal::Stopped)?;
        let clause_name = generated_seq_clause_name(index);
        let sequence_observations = generated_sequence_observations(
            checked.package(),
            &clause_name,
            generated_ctx.bounds(),
            generated_ctx.builder(),
        );
        let unit = ParityUnit {
            id: index.to_string(),
            source_files: vec![
                generated_source_file(index, &source),
                SourceFile {
                    path: "models/counter-package.json".to_owned(),
                    bytes: GENERATED_SEQ_MODEL.to_vec(),
                },
            ],
            source,
            package: UnitPackage::Checked(Box::new(checked)),
            environment: ObjectEnvironment::default(),
            functions,
            clauses: vec![ParityClause {
                name: clause_name,
                observations: Arc::new(sequence_observations),
            }],
        };
        unit_count = unit_count.saturating_add(1);
        compare_unit(
            reference,
            backends,
            &unit,
            inputs.seed,
            limits,
            cancel,
            &mut reports,
        )?;
        admitted = admitted.saturating_add(1);
    }

    for report in &mut reports {
        if report.compared == 0 {
            record_finding(
                report,
                limits.max_reported,
                make_finding(
                    FindingKind::EmptyComparison,
                    report.backend,
                    inputs.seed,
                    FindingUnit::default(),
                    FindingCall::default(),
                ),
            );
        }
    }
    Ok(ParityReport {
        seed: inputs.seed,
        units: unit_count,
        not_selected,
        discarded,
        unbuildable,
        native_outcomes,
        backends: reports,
    })
}

fn check_cancel(cancel: &Cancel) -> Result<(), ParityRefusal> {
    if cancel.cause().is_some() {
        Err(ParityRefusal::Cancelled)
    } else {
        Ok(())
    }
}

#[implements("FR-563-AC-17")]
fn native_outcome_report(case: native_request::NativeOutcome) -> NativeOutcomeReport {
    let mut expected = case
        .expected
        .get("value")
        .cloned()
        .unwrap_or(serde_json::Value::Null);
    if let Some(value) = expected.pointer_mut("/result/value") {
        if value.get("type").is_some() {
            if let Some(run_value) = native_request::native_run_value(value) {
                *value = run_value;
            }
        }
    }
    let actual = match case.outcome {
        Ok(mut outcome) => match fsl_replay::OutcomeDocument::from_call(&mut outcome, None) {
            Ok(document) => fsl_command::outcome_format::outcome_document_bytes(&document)
                .ok()
                .and_then(|bytes| serde_json::from_slice(&bytes).ok())
                .unwrap_or_else(|| serde_json::json!({"outcome_projection": "unavailable"})),
            Err(_) => serde_json::json!({"outcome_projection": "unavailable"}),
        },
        Err(refusal) => serde_json::json!({
            "run_refusal": format!("{}:{}", refusal.code().as_str(), refusal.stage().unwrap_or("call")),
            "category": refusal.category().as_str(),
            "details": refusal.details(),
        }),
    };
    NativeOutcomeReport {
        id: case.id,
        matched: expected == actual,
        expected,
        actual,
    }
}

fn generated_source_file(index: u64, source: &[u8]) -> SourceFile {
    SourceFile {
        path: format!("generated-{index}.native"),
        bytes: source.to_vec(),
    }
}

/// A finding on every backend about a generated draw that gave no unit, so it
/// names no entry.
fn record_draw_finding(
    reports: &mut [BackendReport],
    max_reported: usize,
    kind: &FindingKind,
    seed: u64,
    index: u64,
    source: &[u8],
) {
    for report in reports {
        record_finding(
            report,
            max_reported,
            make_finding(
                kind.clone(),
                report.backend,
                seed,
                FindingUnit {
                    id: index.to_string(),
                    source: source.to_vec(),
                    source_files: vec![generated_source_file(index, source)],
                },
                FindingCall::default(),
            ),
        );
    }
}

/// The reference could not prepare `unit`, so none of its entries has an
/// oracle: each is a finding of `kind`, with the entry's first argument tuple,
/// for every backend, and none is compared.
fn record_unprepared_unit(
    reports: &mut [BackendReport],
    unit: &ParityUnit,
    seed: u64,
    max_reported: usize,
    kind: &FindingKind,
    reference: Option<&filament_semantic_value::catalog::InternalFault>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), ParityRefusal> {
    for function in &unit.functions {
        let source_arguments = function
            .arguments
            .first()
            .map_or(&[][..], ParityArgumentTuple::as_slice);
        for report in reports.iter_mut() {
            record_finding(
                report,
                max_reported,
                make_finding(
                    kind.clone(),
                    report.backend,
                    seed,
                    unit.finding_unit(),
                    FindingCall {
                        entry: function.name.clone(),
                        arguments: copy_values(source_arguments, bounds, storage)
                            .map_err(ParityRefusal::Stopped)?,
                        reference: reference.map(|fault| Err(CallFailure::Fault(fault.clone()))),
                        ..FindingCall::default()
                    },
                ),
            );
        }
    }
    for clause in &unit.clauses {
        let source_arguments = clause_arguments(&clause.observations, bounds, storage)
            .map_err(ParityRefusal::Stopped)?;
        for report in reports.iter_mut() {
            record_finding(
                report,
                max_reported,
                make_finding(
                    kind.clone(),
                    report.backend,
                    seed,
                    unit.finding_unit(),
                    FindingCall {
                        entry: clause.name.clone(),
                        arguments: copy_values(&source_arguments, bounds, storage)
                            .map_err(ParityRefusal::Stopped)?,
                        reference: reference.map(|fault| Err(CallFailure::Fault(fault.clone()))),
                        ..FindingCall::default()
                    },
                ),
            );
        }
    }
    Ok(())
}

#[implements(
    "FR-295-AC-1",
    "FR-295-AC-2",
    "FR-295-AC-3",
    "FR-295-AC-4",
    "FR-295-AC-5",
    "FR-295-AC-6",
    "FR-295-AC-7"
)]
fn compare_unit(
    reference: &dyn SuppliedBackend,
    backends: &[BackendEntry<'_>],
    unit: &ParityUnit,
    seed: u64,
    limits: &ParityLimits,
    cancel: &Cancel,
    reports: &mut [BackendReport],
) -> Result<(), ParityRefusal> {
    let package = unit.package.package();
    let coverage_bounds = fsl_replay_spine::route::route_bounds(limits.value_limits, cancel);
    let coverage_ctx = fsl_replay_spine::route::route_ctx(
        &coverage_bounds,
        filament_eval::StorageLimits::default(),
    );
    let selections = selected_entries(unit, coverage_ctx.bounds(), coverage_ctx.builder())
        .map_err(ParityRefusal::Stopped)?;
    let reference_prepared =
        match reference.prepare_entries(package, &selections, &limits.prepare, cancel) {
            Ok(prepared) => prepared,
            Err(PrepareFailure::Cancelled(_)) => {
                return Err(ParityRefusal::Cancelled);
            }
            Err(PrepareFailure::Stopped(stop)) => {
                return Err(ParityRefusal::Stopped(stop));
            }
            Err(PrepareFailure::Limit(limit)) => {
                check_cancel(cancel)?;
                record_unprepared_unit(
                    reports,
                    unit,
                    seed,
                    limits.max_reported,
                    &FindingKind::ReferencePrepareLimit(limit),
                    None,
                    coverage_ctx.bounds(),
                    coverage_ctx.builder(),
                )?;
                return Ok(());
            }
            Err(PrepareFailure::Fault(fault)) => {
                check_cancel(cancel)?;
                record_unprepared_unit(
                    reports,
                    unit,
                    seed,
                    limits.max_reported,
                    &FindingKind::ReferenceFault,
                    Some(&fault),
                    coverage_ctx.bounds(),
                    coverage_ctx.builder(),
                )?;
                return Ok(());
            }
        };
    let call_limits = CallLimits {
        session: Default::default(),
    };
    let environment = &unit.environment;

    // Find oracle faults before considering any backend's unsupported list.
    // A reference fault invalidates that entry for every backend, including
    // one which would otherwise skip it as unsupported.
    let mut reference_faults = std::collections::BTreeMap::new();
    for (function_index, function) in unit.functions.iter().enumerate() {
        let Some(name) = qualified_name(
            &function.name,
            coverage_ctx.bounds(),
            coverage_ctx.builder(),
        )
        .map_err(ParityRefusal::Stopped)?
        else {
            continue;
        };
        for (argument_index, arguments) in function.arguments.iter().enumerate() {
            check_cancel(cancel)?;
            let expected = call(
                reference_prepared.as_ref(),
                &name,
                arguments.as_slice(),
                environment,
                &call_limits,
                limits.value_limits,
                cancel,
            );
            if matches!(expected, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            if let Err(CallFailure::Fault(fault)) = expected {
                reference_faults
                    .entry(function_index)
                    .or_insert((fault, argument_index));
                break;
            }
        }
    }
    let mut reference_clause_faults = std::collections::BTreeMap::new();
    for (clause_index, clause) in unit.clauses.iter().enumerate() {
        let Some(name) =
            qualified_name(&clause.name, coverage_ctx.bounds(), coverage_ctx.builder())
                .map_err(ParityRefusal::Stopped)?
        else {
            continue;
        };
        check_cancel(cancel)?;
        let expected = evaluate_clause(
            reference_prepared.as_ref(),
            &name,
            &clause.observations,
            limits.value_limits,
            cancel,
        );
        if matches!(expected, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
            return Err(ParityRefusal::Cancelled);
        }
        if let Err(CallFailure::Fault(fault)) = expected {
            reference_clause_faults.insert(clause_index, fault);
        }
    }

    for (slot, (choice, backend, coverage)) in backends.iter().enumerate() {
        check_cancel(cancel)?;
        let report = &mut reports[slot];
        let prepared = match backend.prepare_entries(package, &selections, &limits.prepare, cancel)
        {
            Ok(prepared) => prepared,
            Err(PrepareFailure::Cancelled(_)) => {
                return Err(ParityRefusal::Cancelled);
            }
            Err(PrepareFailure::Stopped(stop)) => {
                return Err(ParityRefusal::Stopped(stop));
            }
            Err(failure) => {
                if cancel.cause().is_some() {
                    return Err(ParityRefusal::Cancelled);
                }
                let first = unit.functions.first();
                let first_clause = unit.clauses.first();
                let arguments = match first.and_then(|function| function.arguments.first()) {
                    Some(arguments) => copy_values(
                        arguments.as_slice(),
                        coverage_ctx.bounds(),
                        coverage_ctx.builder(),
                    )
                    .map_err(ParityRefusal::Stopped)?,
                    None => match first_clause {
                        Some(clause) => clause_arguments(
                            &clause.observations,
                            coverage_ctx.bounds(),
                            coverage_ctx.builder(),
                        )
                        .map_err(ParityRefusal::Stopped)?,
                        None => Vec::new(),
                    },
                };
                let mut finding = make_finding(
                    FindingKind::PrepareFailed,
                    *choice,
                    seed,
                    unit.finding_unit(),
                    FindingCall {
                        entry: first.map_or_else(
                            || first_clause.map_or_else(String::new, |clause| clause.name.clone()),
                            |function| function.name.clone(),
                        ),
                        arguments,
                        ..FindingCall::default()
                    },
                );
                finding.prepare_failure = Some(failure);
                record_finding(report, limits.max_reported, finding);
                continue;
            }
        };
        if cancel.cause().is_some() {
            return Err(ParityRefusal::Cancelled);
        }
        for (selection, reason) in prepared.unsupported() {
            let entry = unsupported_entry_label(selection);
            report.unsupported.push(UnsupportedRecord {
                unit: unit.id.clone(),
                entry: entry.clone(),
                reason: reason
                    .checked_copy(coverage_ctx.bounds(), coverage_ctx.builder())
                    .map_err(ParityRefusal::Stopped)?,
            });
            if let (Some(coverage), UnsupportedCause::Untranslatable { .. }) =
                (coverage, &reason.cause)
            {
                // The gap is decided on every construct of the entry, whichever
                // construct the backend names. An entry whose constructs cannot
                // be read is not shown to be outside the coverage, so it fails.
                let gap = match entry_within_coverage(
                    package,
                    selection,
                    coverage,
                    coverage_ctx.bounds(),
                    coverage_ctx.builder(),
                ) {
                    Ok(within) => within,
                    Err(PrepareFailure::Stopped(stop)) => {
                        return Err(ParityRefusal::Stopped(stop));
                    }
                    Err(PrepareFailure::Cancelled(_)) => return Err(ParityRefusal::Cancelled),
                    Err(PrepareFailure::Limit(_) | PrepareFailure::Fault(_)) => true,
                };
                if gap {
                    record_finding(
                        report,
                        limits.max_reported,
                        make_finding(
                            FindingKind::CoverageGap,
                            *choice,
                            seed,
                            unit.finding_unit(),
                            FindingCall {
                                entry,
                                ..FindingCall::default()
                            },
                        ),
                    );
                }
            }
        }

        compare_functions(FunctionComparison {
            reference_prepared: reference_prepared.as_ref(),
            prepared: prepared.as_ref(),
            choice,
            unit,
            seed,
            limits,
            cancel,
            report,
            reference_faults: &reference_faults,
            call_limits: &call_limits,
            environment,
            bounds: coverage_ctx.bounds(),
            storage: coverage_ctx.builder(),
        })?;
        for (clause_index, clause) in unit.clauses.iter().enumerate() {
            let Some(name) =
                qualified_name(&clause.name, coverage_ctx.bounds(), coverage_ctx.builder())
                    .map_err(ParityRefusal::Stopped)?
            else {
                continue;
            };
            let clause_arguments = clause_arguments(
                &clause.observations,
                coverage_ctx.bounds(),
                coverage_ctx.builder(),
            )
            .map_err(ParityRefusal::Stopped)?;
            if let Some(fault) = reference_clause_faults.get(&clause_index) {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::ReferenceFault,
                        *choice,
                        seed,
                        unit.finding_unit(),
                        FindingCall {
                            entry: clause.name.clone(),
                            arguments: clause_arguments,
                            reference: Some(Err(CallFailure::Fault(fault.clone()))),
                            ..FindingCall::default()
                        },
                    ),
                );
                continue;
            }
            let unsupported = prepared.unsupported().iter().any(|(selection, _)| {
                selection.kind() == fsl_eval::execution::EntryKind::Clause
                    && selection.name() == Some(&name)
            });
            if unsupported {
                continue;
            }
            check_cancel(cancel)?;
            let expected = evaluate_clause(
                reference_prepared.as_ref(),
                &name,
                &clause.observations,
                limits.value_limits,
                cancel,
            );
            if matches!(expected, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            let first = evaluate_clause(
                prepared.as_ref(),
                &name,
                &clause.observations,
                limits.value_limits,
                cancel,
            );
            if matches!(first, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            let second = evaluate_clause(
                prepared.as_ref(),
                &name,
                &clause.observations,
                limits.value_limits,
                cancel,
            );
            if matches!(second, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            report.compared = report.compared.saturating_add(1);
            if difference(&first, &second, limits.value_limits, cancel)?.is_some() {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::Nondeterministic,
                        *choice,
                        seed,
                        unit.finding_unit(),
                        FindingCall {
                            entry: clause.name.clone(),
                            arguments: copy_values(
                                &clause_arguments,
                                coverage_ctx.bounds(),
                                coverage_ctx.builder(),
                            )
                            .map_err(ParityRefusal::Stopped)?,
                            reference: Some(first),
                            result: Some(second),
                        },
                    ),
                );
                continue;
            }
            if let Some(member) = difference(&expected, &first, limits.value_limits, cancel)? {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::Difference(member),
                        *choice,
                        seed,
                        unit.finding_unit(),
                        FindingCall {
                            entry: clause.name.clone(),
                            arguments: clause_arguments,
                            reference: Some(expected),
                            result: Some(first),
                        },
                    ),
                );
            }
        }
    }
    Ok(())
}

#[implements("FR-295-AC-1", "FR-295-AC-2", "FR-295-AC-3", "FR-295-AC-4")]
fn qualified_name(
    spelling: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<QualifiedName>, Stop> {
    match QualifiedName::unqualified(spelling, bounds, storage) {
        Ok(name) => Ok(Some(name)),
        Err(fsl_foundation::qualified_name::QualifiedNameError::Invalid(_)) => Ok(None),
        Err(fsl_foundation::qualified_name::QualifiedNameError::Stopped(stop)) => Err(stop),
    }
}

fn selected_entries(
    unit: &ParityUnit,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<EntrySelection>, Stop> {
    let capacity = unit.functions.len().saturating_add(unit.clauses.len());
    let requested_bytes = capacity.saturating_mul(std::mem::size_of::<EntrySelection>());
    let mut selections = Vec::new();
    selections.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes })
    })?;
    for function in &unit.functions {
        if let Some(name) = qualified_name(&function.name, bounds, storage)? {
            selections.push(EntrySelection::function(name));
        }
    }
    for clause in &unit.clauses {
        if let Some(name) = qualified_name(&clause.name, bounds, storage)? {
            selections.push(EntrySelection::clause(name));
        }
    }
    Ok(selections)
}

struct FunctionComparison<'a> {
    reference_prepared: &'a dyn PreparedEntries,
    prepared: &'a dyn PreparedEntries,
    choice: &'a ExecutionBackendChoice,
    unit: &'a ParityUnit,
    seed: u64,
    limits: &'a ParityLimits,
    cancel: &'a Cancel,
    report: &'a mut BackendReport,
    reference_faults: &'a std::collections::BTreeMap<
        usize,
        (filament_semantic_value::catalog::InternalFault, usize),
    >,
    call_limits: &'a CallLimits,
    environment: &'a ObjectEnvironment,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

#[implements(
    "FR-295-AC-1",
    "FR-295-AC-2",
    "FR-295-AC-3",
    "FR-295-AC-4",
    "FR-295-AC-6"
)]
fn compare_functions(request: FunctionComparison<'_>) -> Result<(), ParityRefusal> {
    let FunctionComparison {
        reference_prepared,
        prepared,
        choice,
        unit,
        seed,
        limits,
        cancel,
        report,
        reference_faults,
        call_limits,
        environment,
        bounds,
        storage,
    } = request;
    for (function_index, function) in unit.functions.iter().enumerate() {
        let Some(name) =
            qualified_name(&function.name, bounds, storage).map_err(ParityRefusal::Stopped)?
        else {
            continue;
        };
        let unsupported = prepared.unsupported().iter().any(|(selection, _)| {
            selection.kind() == fsl_eval::execution::EntryKind::Function
                && selection.name() == Some(&name)
        });
        if let Some((fault, fault_argument_index)) = reference_faults.get(&function_index) {
            let fault_arguments = function
                .arguments
                .get(*fault_argument_index)
                .map_or(&[][..], ParityArgumentTuple::as_slice);
            record_finding(
                report,
                limits.max_reported,
                make_finding(
                    FindingKind::ReferenceFault,
                    *choice,
                    seed,
                    unit.finding_unit(),
                    FindingCall {
                        entry: function.name.clone(),
                        arguments: copy_values(fault_arguments, bounds, storage)
                            .map_err(ParityRefusal::Stopped)?,
                        reference: Some(Err(CallFailure::Fault(fault.clone()))),
                        ..FindingCall::default()
                    },
                ),
            );
            continue;
        }
        for arguments in &function.arguments {
            let arguments = arguments.as_slice();
            check_cancel(cancel)?;
            if unsupported {
                continue;
            }
            let expected = call(
                reference_prepared,
                &name,
                arguments,
                environment,
                call_limits,
                limits.value_limits,
                cancel,
            );
            if matches!(expected, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            let first = call(
                prepared,
                &name,
                arguments,
                environment,
                call_limits,
                limits.value_limits,
                cancel,
            );
            if matches!(first, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            let second = call(
                prepared,
                &name,
                arguments,
                environment,
                call_limits,
                limits.value_limits,
                cancel,
            );
            if matches!(second, Err(CallFailure::Cancelled(_))) || cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            report.compared = report.compared.saturating_add(1);
            if difference(&first, &second, limits.value_limits, cancel)?.is_some() {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::Nondeterministic,
                        *choice,
                        seed,
                        unit.finding_unit(),
                        FindingCall {
                            entry: function.name.clone(),
                            arguments: copy_values(arguments, bounds, storage)
                                .map_err(ParityRefusal::Stopped)?,
                            reference: Some(first),
                            result: Some(second),
                        },
                    ),
                );
                continue;
            }
            if let Some(member) = difference(&expected, &first, limits.value_limits, cancel)? {
                record_finding(
                    report,
                    limits.max_reported,
                    make_finding(
                        FindingKind::Difference(member),
                        *choice,
                        seed,
                        unit.finding_unit(),
                        FindingCall {
                            entry: function.name.clone(),
                            arguments: copy_values(arguments, bounds, storage)
                                .map_err(ParityRefusal::Stopped)?,
                            reference: Some(expected),
                            result: Some(first),
                        },
                    ),
                );
            }
        }
    }
    Ok(())
}

#[implements("FR-563-AC-5")]
fn unsupported_entry_label(selection: &EntrySelection) -> String {
    selection.name().map_or_else(
        || "<expression>".to_owned(),
        |name| name.render_double_colon(),
    )
}

fn call(
    prepared: &dyn PreparedEntries,
    entry: &QualifiedName,
    arguments: &[Value],
    environment: &ObjectEnvironment,
    limits: &CallLimits,
    value_limits: ValueLimits,
    cancel: &Cancel,
) -> Result<Evaluation, CallFailure> {
    let bounds = fsl_replay_spine::route::route_bounds(value_limits, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        bounds.clone(),
        ctx.builder().clone(),
    )
    .map_err(CallFailure::Supplied)?;
    prepared.call(fsl_eval::execution::PreparedCall {
        entry,
        arguments,
        environment,
        limits,
        ctx: &mut ctx,
        run: &mut run,
        cancel,
    })
}

fn evaluate_clause(
    prepared: &dyn PreparedEntries,
    clause: &QualifiedName,
    observations: &AdmittedObservations,
    value_limits: ValueLimits,
    cancel: &Cancel,
) -> Result<Evaluation, CallFailure> {
    let bounds = fsl_replay_spine::route::route_bounds(value_limits, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    prepared.evaluate(
        clause,
        observations,
        &CallLimits {
            session: Default::default(),
        },
        &mut ctx,
        cancel,
    )
}

fn copy_values(
    values: &[Value],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    let requested_bytes = values.len().saturating_mul(std::mem::size_of::<Value>());
    let mut copied = Vec::new();
    copied.try_reserve_exact(values.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes })
    })?;
    for value in values {
        copied.push(value.checked_copy(bounds, storage)?);
    }
    Ok(copied)
}

fn clause_arguments(
    observations: &AdmittedObservations,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    let capacity = observations.parameters.len().saturating_add(2);
    let requested_bytes = capacity.saturating_mul(std::mem::size_of::<Value>());
    let mut arguments = Vec::new();
    arguments.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes })
    })?;
    let self_object = &observations.self_object;
    let universe = filament_exact::UniverseId::construct(
        fsl_foundation::node_wire::node_key_from_view(
            self_object.universe().root_type().view(),
            bounds,
            storage,
        )?,
        bounds,
        storage,
    )?;
    let object_type = self_object.object_type().checked_copy(bounds, storage)?;
    let object = filament_exact::ObjectId::construct(
        self_object.object().as_str().to_owned(),
        bounds,
        storage,
    )?;
    arguments.push(Value::Reference(
        filament_exact::ObjectReference::construct(universe, object_type, object, bounds, storage)?,
    ));
    for (_, value) in &observations.parameters {
        arguments.push(value.checked_copy(bounds, storage)?);
    }
    if let Some(result) = &observations.result {
        arguments.push(result.checked_copy(bounds, storage)?);
    }
    Ok(arguments)
}

fn difference(
    expected: &Result<Evaluation, CallFailure>,
    actual: &Result<Evaluation, CallFailure>,
    value_limits: ValueLimits,
    cancel: &Cancel,
) -> Result<Option<ParityMember>, ParityRefusal> {
    match (expected, actual) {
        (Err(_), Ok(_)) | (Ok(_), Err(_)) => Ok(Some(ParityMember::OkAgainstErr)),
        (Err(expected), Err(actual)) => {
            Ok((expected != actual).then_some(ParityMember::CallFailurePayload))
        }
        (Ok(expected), Ok(actual)) => compare_evaluations(expected, actual, value_limits, cancel),
    }
}

/// Whether a stop is a typed semantic outcome (undefined or refused) rather
/// than a limit, a cancellation or a physical failure.
fn semantic(stop: &Stop) -> bool {
    matches!(stop, Stop::Semantic(_))
}

fn compare_evaluations(
    expected: &Evaluation,
    actual: &Evaluation,
    value_limits: ValueLimits,
    cancel: &Cancel,
) -> Result<Option<ParityMember>, ParityRefusal> {
    match (&expected.outcome, &actual.outcome) {
        (
            FamilyOutcome::Evaluated(Outcome::Completed(_)),
            FamilyOutcome::Evaluated(Outcome::Completed(_)),
        )
        | (
            FamilyOutcome::Evaluated(Outcome::Stopped(_)),
            FamilyOutcome::Evaluated(Outcome::Stopped(_)),
        )
        | (FamilyOutcome::FamilyEvaluated(_), FamilyOutcome::FamilyEvaluated(_)) => {}
        _ => return Ok(Some(ParityMember::OutcomeKind)),
    }
    match (&expected.outcome, &actual.outcome) {
        (
            FamilyOutcome::Evaluated(Outcome::Completed(a)),
            FamilyOutcome::Evaluated(Outcome::Completed(b)),
        ) => {
            if cancel.cause().is_some() {
                return Err(ParityRefusal::Cancelled);
            }
            let equal = completed_values_equal(a, b, value_limits, cancel)?;
            if !equal {
                return Ok(Some(ParityMember::CompletedValue));
            }
        }
        (
            FamilyOutcome::Evaluated(Outcome::Stopped(a)),
            FamilyOutcome::Evaluated(Outcome::Stopped(b)),
        ) if a != b => {
            return Ok(Some(if semantic(a) && semantic(b) {
                ParityMember::TypedCause
            } else {
                ParityMember::StopCause
            }));
        }
        (FamilyOutcome::FamilyEvaluated(a), FamilyOutcome::FamilyEvaluated(b)) => {
            let equal = match (a, b) {
                (
                    filament_eval::FamilyResult::Refused(a),
                    filament_eval::FamilyResult::Refused(b),
                ) => {
                    a.catalog_code() == b.catalog_code() && a.catalog_fields() == b.catalog_fields()
                }
                (
                    filament_eval::FamilyResult::Undefined(a),
                    filament_eval::FamilyResult::Undefined(b),
                ) => {
                    a.catalog_code() == b.catalog_code()
                        && a.undefined_record() == b.undefined_record()
                }
                _ => false,
            };
            if !equal {
                return Ok(Some(ParityMember::TypedCause));
            }
        }
        _ => {}
    }
    if expected.location != actual.location {
        return Ok(Some(ParityMember::Location));
    }
    if expected.losses != actual.losses {
        return Ok(Some(ParityMember::Losses));
    }
    Ok(None)
}

fn completed_values_equal(
    left: &Value,
    right: &Value,
    value_limits: ValueLimits,
    cancel: &Cancel,
) -> Result<bool, ParityRefusal> {
    check_cancel(cancel)?;
    let bounds = Bounds::new(value_limits, cancel.clone());
    let storage = StorageBudget::new(
        StorageClass::Builder,
        fsl_replay_spine::route::DEFAULT_BUILDER_BYTES,
    );
    let outcome = planned_equality(left, right, &bounds, &storage);
    match outcome {
        Outcome::Completed(equal) => Ok(equal),
        Outcome::Stopped(stop) => Err(ParityRefusal::Stopped(stop)),
    }
}

/// The unit a finding is about; empty for a finding about no unit.
#[derive(Default)]
struct FindingUnit {
    id: String,
    source: Vec<u8>,
    source_files: Vec<SourceFile>,
}

/// The entry call a finding is about, as far as one was made.
#[derive(Default)]
struct FindingCall {
    entry: String,
    arguments: Vec<Value>,
    reference: Option<Result<Evaluation, CallFailure>>,
    result: Option<Result<Evaluation, CallFailure>>,
}

fn make_finding(
    kind: FindingKind,
    backend: ExecutionBackendChoice,
    seed: u64,
    unit: FindingUnit,
    call: FindingCall,
) -> Finding {
    Finding {
        kind,
        backend,
        seed,
        unit: unit.id,
        source: unit.source,
        source_files: unit.source_files,
        entry: call.entry,
        arguments: call.arguments,
        reference: call.reference,
        result: call.result,
        prepare_failure: None,
    }
}

fn record_finding(report: &mut BackendReport, limit: usize, finding: Finding) {
    report.total_findings = report.total_findings.saturating_add(1);
    if report.findings.len() < limit {
        report.findings.push(finding);
    }
}

struct CorpusUnits {
    units: Vec<ParityUnit>,
    native_outcomes: Vec<native_request::NativeOutcome>,
    unbuildable: Vec<(UnbuildableCase, CaseInputs)>,
    not_selected: u64,
}

/// What was read of a selected vector, kept for the report whether or not the
/// vector builds into a case.
#[derive(Default)]
struct CaseInputs {
    native_request: bool,
    sources: Vec<(String, Vec<u8>)>,
    entry: String,
}

impl CaseInputs {
    fn source(&self) -> Vec<u8> {
        let mut joined = Vec::new();
        for (index, (_, bytes)) in self.sources.iter().enumerate() {
            if index != 0 {
                joined.push(b'\n');
            }
            joined.extend_from_slice(bytes);
        }
        joined
    }

    fn source_files(self) -> Vec<SourceFile> {
        self.sources
            .into_iter()
            .map(|(path, bytes)| SourceFile { path, bytes })
            .collect()
    }
}

struct BuiltCase {
    checked: Box<CheckedUnit>,
    environment: ObjectEnvironment,
    arguments: Vec<Value>,
}

enum CorpusCase {
    Backend(BuiltCase),
    NativeOutcome(native_request::NativeOutcome),
}

/// The parity cases of the corpus at `path`. Only the corpus document itself
/// refuses the run, its vector ids included: a selected vector that cannot be
/// built is listed.
#[implements("FR-563-AC-12", "FR-563-AC-18")]
#[implements("FR-563-AC-21")]
fn corpus_units(
    path: &Path,
    cancel: &Cancel,
    selection: Option<&crate::qualification::ResolvedSelection>,
) -> Result<CorpusUnits, ParityRefusal> {
    let corpus_path = path.join("complete-v1.json");
    let corpus_bytes = std::fs::read(&corpus_path)
        .map_err(|_| ParityRefusal::UnreadableCorpus(corpus_path.clone()))?;
    let document = crate::deep_json::DeepJson::read(&corpus_bytes)
        .map_err(|_| ParityRefusal::UnreadableCorpus(corpus_path.clone()))?;
    let vectors = document
        .get("vectors")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| ParityRefusal::UnreadableCorpus(corpus_path.clone()))?;
    // Every report row names its vector by id, so every vector has its own.
    let mut identified = Vec::new();
    let mut ids = std::collections::BTreeSet::new();
    for vector in vectors {
        let id = vector
            .get("id")
            .and_then(serde_json::Value::as_str)
            .filter(|id| ids.insert(*id))
            .ok_or_else(|| ParityRefusal::UnreadableCorpus(corpus_path.clone()))?;
        identified.push((id, vector));
    }
    let mut units = Vec::new();
    let mut native_outcomes = Vec::new();
    let mut unbuildable = Vec::new();
    let mut not_selected = 0_u64;
    let schemas = CallSchemas::published();
    for (id, vector) in identified {
        check_cancel(cancel)?;
        if selection.is_some_and(|selection| !selection.contains(id)) {
            continue;
        }
        let selected = vector
            .pointer("/subject/consumer_type")
            .and_then(|value| value.as_str())
            == Some("runtime")
            && vector
                .pointer("/subject/operation")
                .and_then(|value| value.as_str())
                == Some("run")
            && vector
                .pointer("/applicability/consumer_types")
                .and_then(serde_json::Value::as_array)
                .is_some_and(|types| types.iter().any(|kind| kind.as_str() == Some("runtime")));
        if !selected {
            not_selected = not_selected.saturating_add(1);
            continue;
        }
        let id = id.to_owned();
        let mut inputs = CaseInputs::default();
        match build_corpus_case(path, schemas.as_ref(), vector, &mut inputs, cancel) {
            Ok(Some(CorpusCase::Backend(case))) => units.push(ParityUnit {
                id,
                source: inputs.source(),
                functions: vec![ParityFunction {
                    name: inputs.entry.clone(),
                    arguments: vec![ParityArgumentTuple::Owned(case.arguments)],
                }],
                source_files: inputs.source_files(),
                package: UnitPackage::Checked(case.checked),
                environment: case.environment,
                clauses: Vec::new(),
            }),
            Ok(Some(CorpusCase::NativeOutcome(outcome))) => native_outcomes.push(outcome),
            Ok(None) => not_selected = not_selected.saturating_add(1),
            Err(cause) => {
                // A build the caller cancelled says nothing about the vector.
                check_cancel(cancel)?;
                let expected_refusal = expects_refusal(vector, &inputs);
                unbuildable.push((
                    UnbuildableCase {
                        id,
                        cause,
                        expected_refusal,
                    },
                    inputs,
                ));
            }
        }
    }
    check_cancel(cancel)?;
    Ok(CorpusUnits {
        units,
        native_outcomes,
        unbuildable,
        not_selected,
    })
}

#[implements("FR-563-AC-18")]
#[ix_trace_rs::string_edge]
fn expects_refusal(vector: &serde_json::Value, inputs: &CaseInputs) -> bool {
    match vector
        .pointer("/expected/disposition")
        .and_then(serde_json::Value::as_str)
    {
        Some("refusal") => true,
        Some("value") if inputs.native_request => {
            vector
                .pointer("/expected/value/format")
                .and_then(serde_json::Value::as_str)
                == Some(fsl_foundation::wire_format::WireFormat::Outcome.as_str())
                && vector
                    .pointer("/expected/value/category")
                    .and_then(serde_json::Value::as_str)
                    == Some("refusal")
        }
        _ => false,
    }
}

/// The bytes of the file a vector names `relative` to the corpus at `root`.
/// An absolute or parent-traversing path is refused unread.
#[implements("FR-563-AC-11", "FR-563-AC-17")]
fn named_file(root: &Path, relative: &str) -> Result<Vec<u8>, UnbuildableCause> {
    let relative_path = Path::new(relative);
    if relative_path
        .components()
        .any(|component| !matches!(component, Component::Normal(_) | Component::CurDir))
    {
        return Err(UnbuildableCause::UnsafePath(relative.to_owned()));
    }
    let root = std::fs::canonicalize(root)
        .map_err(|_| UnbuildableCause::UnreadableFile(relative.to_owned()))?;
    let resolved = std::fs::canonicalize(root.join(relative_path))
        .map_err(|_| UnbuildableCause::UnreadableFile(relative.to_owned()))?;
    if !resolved.starts_with(&root) {
        return Err(UnbuildableCause::UnsafePath(relative.to_owned()));
    }
    std::fs::read(resolved).map_err(|_| UnbuildableCause::UnreadableFile(relative.to_owned()))
}

/// Whether the vector's call file can be read and names a clause. Such a
/// vector is no parity case, whatever else it names.
fn names_a_clause(root: &Path, files: &[serde_json::Value]) -> bool {
    files
        .iter()
        .find(|file| file.get("kind").and_then(serde_json::Value::as_str) == Some("call"))
        .and_then(|file| file.get("path").and_then(serde_json::Value::as_str))
        .and_then(|relative| named_file(root, relative).ok())
        .and_then(|bytes| crate::deep_json::DeepJson::read(&bytes).ok())
        .is_some_and(|call| {
            call.get("kind").and_then(serde_json::Value::as_str) == Some("clause")
                || call
                    .get("entry")
                    .and_then(|entry| entry.get("kind"))
                    .and_then(serde_json::Value::as_str)
                    == Some("clause")
        })
}

/// Build one selected vector's call, or `None` for a clause call. A vector
/// with several defects has the cause of the first met here.
#[ix_trace_rs::string_edge]
#[implements("FR-563-AC-9", "FR-563-AC-11", "FR-563-AC-17")]
fn build_corpus_case(
    root: &Path,
    schemas: Option<&CallSchemas>,
    vector: &serde_json::Value,
    inputs: &mut CaseInputs,
    cancel: &Cancel,
) -> Result<Option<CorpusCase>, UnbuildableCause> {
    use UnbuildableCause::{DuplicateFile, MissingMember};
    let files = vector
        .pointer("/input/files")
        .and_then(serde_json::Value::as_array)
        .ok_or(MissingMember("/input/files"))?;
    let id = vector
        .get("id")
        .and_then(serde_json::Value::as_str)
        .ok_or(MissingMember("/id"))?;
    let expected = vector.get("expected").ok_or(MissingMember("/expected"))?;
    match native_request::build(root, files, id, expected, inputs, cancel)? {
        native_request::NativeCase::Absent => {}
        native_request::NativeCase::Clause | native_request::NativeCase::NotSelected => {
            return Ok(None)
        }
        native_request::NativeCase::Function(case) => return Ok(Some(CorpusCase::Backend(*case))),
        native_request::NativeCase::Outcome(outcome) => {
            return Ok(Some(CorpusCase::NativeOutcome(*outcome)))
        }
    }
    if names_a_clause(root, files) {
        return Ok(None);
    }
    let mut calls = Vec::new();
    let mut models = Vec::new();
    let mut observations = Vec::new();
    for file in files {
        let kind = file
            .get("kind")
            .and_then(serde_json::Value::as_str)
            .ok_or(MissingMember("/input/files/*/kind"))?;
        let relative = file
            .get("path")
            .and_then(serde_json::Value::as_str)
            .ok_or(MissingMember("/input/files/*/path"))?;
        let bytes = named_file(root, relative)?;
        match kind {
            "source" => inputs.sources.push((relative.to_owned(), bytes)),
            "model" => models.push(bytes),
            "object-context" | "population" => observations.push(bytes),
            "call" => calls.push((relative, bytes)),
            "input" => {
                crate::deep_json::DeepJson::read(&bytes)
                    .map_err(|_| UnbuildableCause::InvalidCall(relative.to_owned()))?;
            }
            _ => {}
        }
    }
    if calls.len() > 1 {
        return Err(DuplicateFile);
    }
    let call = calls.pop().ok_or(MissingMember("call file"))?;
    if inputs.sources.is_empty() {
        return Err(MissingMember("source file"));
    }
    let several_sources = inputs.sources.len() > 1;
    build_call(schemas, call, &models, &observations, inputs, cancel)
        .map(CorpusCase::Backend)
        .map(Some)
        .map_err(|cause| {
            if several_sources {
                DuplicateFile
            } else {
                cause
            }
        })
}

/// Read the call document, compile the sources, admit the observations and
/// adapt each argument, in that order.
#[implements("FR-563-AC-9", "FR-563-AC-11", "FR-563-AC-12", "FR-563-AC-15")]
fn build_call(
    schemas: Option<&CallSchemas>,
    (call_path, call_bytes): (&str, Vec<u8>),
    models: &[Vec<u8>],
    observations: &[Vec<u8>],
    inputs: &mut CaseInputs,
    cancel: &Cancel,
) -> Result<BuiltCase, UnbuildableCause> {
    use UnbuildableCause::MissingMember;
    let invalid_call = || UnbuildableCause::InvalidCall(call_path.to_owned());
    let call = crate::deep_json::DeepJson::read(&call_bytes).map_err(|_| invalid_call())?;
    let function = call
        .get("function")
        .and_then(serde_json::Value::as_str)
        .ok_or(MissingMember("/function"))?;
    inputs.entry = function.to_owned();
    let argument_values = call
        .get("arguments")
        .and_then(serde_json::Value::as_array)
        .ok_or(MissingMember("/arguments"))?
        .iter()
        .collect::<Vec<_>>();
    let schemas = schemas.ok_or(UnbuildableCause::Fault)?;
    if !schemas.admits_call(&call) {
        return Err(argument_values
            .iter()
            .position(|argument| !schemas.admits_argument(argument))
            .map_or_else(invalid_call, UnbuildableCause::UndecodableArgument));
    }
    // The schema bounds a value limit's digits, not its size.
    let value_limit_refused = call
        .get("value_limits")
        .and_then(serde_json::Value::as_object)
        .is_some_and(|bounds| {
            bounds.values().any(|value| {
                value
                    .as_str()
                    .and_then(|spelling| spelling.parse::<u64>().ok())
                    .is_none()
            })
        });
    if value_limit_refused {
        return Err(invalid_call());
    }
    let compiled = compile_sources_with_models(&inputs.sources, models, cancel).map_err(
        |stop| match stop {
            CompileStop::Refused => UnbuildableCause::Uncompilable,
            CompileStop::Fault => UnbuildableCause::Fault,
            CompileStop::Stopped(stop) => UnbuildableCause::Stopped(std::sync::Arc::new(stop)),
        },
    )?;
    finish_call(compiled, function, &argument_values, observations, cancel)
}

#[implements(
    "FR-563-AC-9",
    "FR-563-AC-11",
    "FR-563-AC-12",
    "FR-563-AC-15",
    "FR-563-AC-17",
    "FR-563-AC-20"
)]
fn finish_call(
    compiled: CompiledSources,
    function: &str,
    argument_values: &[&serde_json::Value],
    observations: &[Vec<u8>],
    cancel: &Cancel,
) -> Result<BuiltCase, UnbuildableCause> {
    let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut environment = admit_corpus_object_environment(
        &compiled,
        observations,
        argument_values,
        route_ctx.bounds(),
        route_ctx.builder(),
    )?;
    let signature = compiled
        .checked
        .package()
        .checked()
        .functions()
        .callable(function)
        .ok_or_else(|| UnbuildableCause::UnknownFunction(function.to_owned()))?;
    let population_limits =
        fsl_semantics_model::model::population::PopulationAdmissionLimits::default();
    // A call may supply a leading part of the parameters: both sides are then
    // called with that prefix.
    let arguments = argument_values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let (_, value_type) = signature
                .parameters()
                .get(index)
                .ok_or(UnbuildableCause::ExtraArgument(index))?;
            corpus_input_value(
                value,
                value_type,
                &compiled,
                observations,
                &mut environment,
                &population_limits,
                route_ctx.bounds(),
                route_ctx.builder(),
            )
            .map_err(|stop| stop.at(index))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(BuiltCase {
        checked: Box::new(compiled.checked),
        environment,
        arguments,
    })
}

fn materialize_composite_arguments(
    package: &CheckedPackage,
    functions: &mut [ParityFunction],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    for function in functions {
        let Some(signature) = package.checked().functions().callable(&function.name) else {
            continue;
        };
        for (tuple_index, tuple) in function.arguments.iter_mut().enumerate() {
            let Some(tuple) = tuple.as_mut_slice() else {
                continue;
            };
            for (position, argument) in tuple.iter_mut().enumerate() {
                let Some((_, value_type)) = signature.parameters().get(position) else {
                    continue;
                };
                let element = Value::Integer(Integer::from((tuple_index % 2) as i64));
                *argument = match value_type {
                    filament_exact::ValueType::Composite(declaration) => {
                        let Some(checked_declaration) = package
                            .checker_record()
                            .scope()
                            .types()
                            .composite(declaration, bounds, storage)?
                        else {
                            continue;
                        };
                        match checked_declaration.shape() {
                            filament_semantic_value::declaration::CompositeShape::Union(
                                members,
                            ) => {
                                let member_name = if tuple_index % 2 == 0 {
                                    "Number"
                                } else {
                                    "Flag"
                                };
                                let Some(member) = members
                                    .iter()
                                    .find(|member| member.identifier() == member_name)
                                    .and_then(|member| member.member())
                                    .cloned()
                                else {
                                    continue;
                                };
                                let payload = match member_name {
                                    "Number" => vec![element],
                                    _ => vec![Value::Boolean(tuple_index % 4 == 1)],
                                };
                                fsl_eval::value::stop::into_stop(
                                    filament_exact::UnionValue::construct_admitted(
                                        member,
                                        payload,
                                        bounds,
                                        storage,
                                    ),
                                )?
                            }
                            _ => fsl_eval::value::stop::into_stop(
                                filament_exact::from_admitted_slots(
                                    fsl_foundation::node_wire::node_key_from_view(
                                        declaration.view(),
                                        bounds,
                                        storage,
                                    )?,
                                    vec![filament_exact::FieldValue::Present(element)]
                                        .into_boxed_slice(),
                                    bounds,
                                    storage,
                                ),
                            )?,
                        }
                    }
                    filament_exact::ValueType::Collection(collection) => {
                        let owner = fsl_foundation::exec::StorageOwner::new(
                            storage.clone(),
                            "storage.builder",
                        );
                        let mut builder =
                            fsl_foundation::eval_storage::CollectionBuilder::new(&owner)?;
                        builder.push(element, bounds)?;
                        fsl_eval::value::stop::into_stop(builder.form(collection, bounds))?
                    }
                    _ => continue,
                };
            }
        }
    }
    Ok(())
}

/// Why compiling sources gave no unit.
#[derive(Debug)]
enum CompileStop {
    /// A typed refusal, a reached limit or a cancellation.
    Refused,
    /// An internal fault.
    Fault,
    /// A caller-owned bound or storage owner stopped a bounded operation.
    Stopped(Stop),
}

impl CompileStop {
    fn of_code(code: Code) -> Self {
        if code.category() == Category::InternalFailure {
            Self::Fault
        } else {
            Self::Refused
        }
    }

    fn of_stage(failure: FrontEndFailure) -> Self {
        match failure {
            StageFailure::Refused(refusal) => Self::of_code(refusal.code()),
            StageFailure::RefusedWithPayload(refusal, _) => Self::of_code(refusal.code()),
            StageFailure::Limit(_) | StageFailure::LimitWithPayload(..) => Self::Refused,
            StageFailure::Cancelled(cause) => Self::Stopped(Stop::Cancelled { cause }),
            StageFailure::Stopped(stop) => Self::Stopped(stop),
            StageFailure::Fault(_) => Self::Fault,
        }
    }
}

fn compile_unit(source: &[u8], path: &str, cancel: &Cancel) -> Result<CheckedUnit, CompileStop> {
    compile_sources_with_models(
        &[(path.to_owned(), source.to_vec())],
        &[GENERATED_SEQ_MODEL.to_vec()],
        cancel,
    )
    .map(|compiled| compiled.checked)
}

fn generated_seq_clause_name(index: u64) -> String {
    format!("parity_{index}_seq")
}

fn generated_sequence_observations(
    package: &CheckedPackage,
    clause_name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> AdmittedObservations {
    use filament_exact::{FieldValue, NodeKey, ObjectId, ObjectReference, PathSegment, UniverseId};
    use filament_semantic_value::object_closure::ObjectClosure;
    use fsl_semantics::model::observation::{DocumentRef, Observation, SelfKind};

    let clause = package
        .checked()
        .state_clause(clause_name)
        .expect("generated Seq invariant is checked");
    let root = NodeKey::construct(
        "generated-parity".to_owned(),
        vec![PathSegment::Text("counter".to_owned())],
        1,
        bounds,
        storage,
    )
    .expect("generated universe key is admitted");
    let universe =
        UniverseId::construct(root, bounds, storage).expect("generated universe is admitted");
    let object = ObjectId::construct("counter".to_owned(), bounds, storage)
        .expect("generated object identity is admitted");
    let reference = ObjectReference::construct(
        universe,
        clause
            .context()
            .checked_copy(bounds, storage)
            .expect("generated clause object type is admitted"),
        object,
        bounds,
        storage,
    )
    .expect("generated object reference is admitted");
    let closure_reference = ObjectReference::construct(
        UniverseId::construct(
            fsl_foundation::node_wire::node_key_from_view(
                reference.universe().root_type().view(),
                bounds,
                storage,
            )
            .expect("generated closure universe key is admitted"),
            bounds,
            storage,
        )
        .expect("generated closure universe is admitted"),
        reference
            .object_type()
            .checked_copy(bounds, storage)
            .expect("generated closure object type is admitted"),
        ObjectId::construct(reference.object().as_str().to_owned(), bounds, storage)
            .expect("generated closure identity is admitted"),
        bounds,
        storage,
    )
    .expect("generated closure reference is admitted");
    let objects = ObjectClosure::new(
        package.checker_record().scope().types(),
        [(
            closure_reference,
            vec![(
                "value",
                FieldValue::Present(Value::Integer(Integer::from(1_i64))),
            )],
        )],
        &[],
        bounds,
        storage,
    )
    .expect("generated counter observation admits");
    AdmittedObservations {
        usage: Default::default(),
        clause: fsl_foundation::node_wire::node_key_from_view(
            clause.identity().view(),
            bounds,
            storage,
        )
        .expect("generated clause identity is admitted"),
        current: Some(Observation {
            identity: DocumentRef {
                authority: "generated-parity".into(),
                identity: "current".into(),
            },
            environment: ObjectEnvironment::new(objects),
            populations: Default::default(),
            out_of_range: vec![],
        }),
        pre: None,
        post: None,
        self_object: reference,
        self_population: None,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters: vec![],
        value_origins: Default::default(),
        result: None,
        created: vec![],
        deleted: vec![],
    }
}

fn compile_sources_with_models(
    sources: &[(String, Vec<u8>)],
    model_bytes: &[Vec<u8>],
    cancel: &Cancel,
) -> Result<CompiledSources, CompileStop> {
    compile_sources_with_mode(sources, model_bytes, None, cancel)
}

fn compile_sources_with_mode(
    sources: &[(String, Vec<u8>)],
    model_bytes: &[Vec<u8>],
    check_mode: Option<CheckMode>,
    cancel: &Cancel,
) -> Result<CompiledSources, CompileStop> {
    let limits = SpineLimits::default();
    let identities = sources
        .iter()
        .map(|(path, _)| SourceIdentity::new("fsl-conformance", path))
        .collect::<Vec<_>>();
    let requests = sources
        .iter()
        .zip(&identities)
        .map(|((path, bytes), identity)| ParseRequest {
            source: identity,
            path,
            bytes,
        })
        .collect::<Vec<_>>();
    let dependencies = DependencyInput::default();
    preflight_unit_list(&requests, &dependencies)
        .map_err(|refusal| CompileStop::of_code(refusal.code()))?;
    let parsed = requests
        .iter()
        .map(|request| {
            parse(request, limits.source, cancel)
                .map_err(CompileStop::of_stage)
                .map(|staged| staged.into_value())
        })
        .collect::<Result<Vec<_>, _>>()?;
    let admitted = admit_parsed_unit_list(parsed, &dependencies)
        .map_err(|refusal| CompileStop::of_code(refusal.code()))?;
    let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let packages = fsl_model_intake::package_input(
        model_bytes.iter().map(Vec::as_slice),
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|failure| match failure {
        fsl_model_intake::ReadFailure::Refused(refusal) => CompileStop::of_code(refusal.code),
        fsl_model_intake::ReadFailure::Stopped(stop) => CompileStop::Stopped(stop),
    })?;
    let admitted_models: AdmittedModels = select_units(
        &admitted,
        &packages,
        limits.model,
        limits.source,
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(CompileStop::of_stage)?
    .into_value();
    let checked = fsl_replay::spine::check_units(
        &admitted,
        fsl_replay::spine::UnitCheckOptions {
            check_mode,
            ..fsl_replay::spine::UnitCheckOptions::new(
                "parity".to_owned(),
                &admitted_models,
                &dependencies,
                limits,
                route_ctx.bounds(),
                route_ctx.builder(),
            )
        },
    )
    .map_err(CompileStop::of_stage)?
    .into_value();
    let checked = checked.into_iter().next().ok_or(CompileStop::Fault)?;
    let emitted = package(&checked, limits.package, cancel)
        .map_err(CompileStop::of_stage)?
        .into_value();
    let wire_graph = fsl_replay::WireGraph::read_package_bytes_bounded(
        emitted.package().bytes(),
        route_ctx.bounds(),
        route_ctx.builder(),
    )
    .map_err(|error| match error {
        fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => CompileStop::Stopped(stop),
        fsl_package_base::wire_id::BoundedWireGraphError::Graph(_) => CompileStop::Fault,
    })?;
    Ok(CompiledSources {
        checked,
        models: admitted_models,
        packages,
        wire_graph,
    })
}

fn admit_corpus_object_environment(
    compiled: &CompiledSources,
    observations: &[Vec<u8>],
    arguments: &[&serde_json::Value],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ObjectEnvironment, UnbuildableCause> {
    if observations.is_empty() {
        return Ok(ObjectEnvironment::default());
    }
    let identified = observations
        .iter()
        .map(|bytes| {
            fsl_semantics::model::observation::document_reference(bytes)
                .map(|reference| (reference, bytes.clone()))
                .ok_or(UnbuildableCause::InvalidObservations)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let selected = identified
        .first()
        .map(|(reference, _)| reference.clone())
        .ok_or(UnbuildableCause::InvalidObservations)?;
    let provision = identified
        .into_iter()
        .collect::<std::collections::BTreeMap<_, _>>();
    let models = compiled
        .models
        .models()
        .iter()
        .map(|model| model.view.model_selection().clone())
        .collect::<Vec<_>>();
    let required = arguments
        .iter()
        .filter(|argument| {
            argument.get("kind").and_then(serde_json::Value::as_str) == Some("population")
        })
        .filter_map(|argument| argument.get("name").and_then(serde_json::Value::as_str))
        .map(str::to_owned)
        .collect::<Vec<_>>();
    fsl_semantics::model::observation::admit_trace_snapshot(
        &models,
        compiled.checked.package().checked().scope().types(),
        &compiled.packages,
        SpineLimits::default().model,
        &provision,
        &selected,
        fsl_semantics::model::observation::ObservationLimits::default(),
        &required,
        bounds,
        storage,
    )
    .map(|(environment, _)| environment)
    .map_err(|failure| match ArgumentStop::of_admission(failure) {
        ArgumentStop::Refused => UnbuildableCause::RefusedObservations,
        ArgumentStop::Undecodable | ArgumentStop::Fault => UnbuildableCause::Fault,
        ArgumentStop::Stopped(stop) => UnbuildableCause::Stopped(stop),
        ArgumentStop::StoppedRecord(stop) => UnbuildableCause::StoppedRecord(stop),
    })
}

/// Why an argument gave no value.
#[derive(Clone, Debug)]
enum ArgumentStop {
    /// The input adapters cannot decode it.
    Undecodable,
    /// The owner's admission refused it or reached a limit.
    Refused,
    /// An internal fault.
    Fault,
    /// A bounded kernel operation stopped.
    Stopped(std::sync::Arc<Stop>),
    /// A direct admission returned its canonical stop record.
    StoppedRecord(std::sync::Arc<fsl_foundation::stop_record::StopRecord>),
}

impl ArgumentStop {
    fn of_admission(failure: fsl_semantics::model::observation::AdmissionFailure) -> Self {
        use fsl_semantics::model::observation::AdmissionFailure;
        match failure {
            AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_) => Self::Refused,
            AdmissionFailure::Fault(_) => Self::Fault,
            AdmissionFailure::Stopped(stop) => Self::Stopped(std::sync::Arc::new(stop)),
            AdmissionFailure::Recorded(stop) => Self::StoppedRecord(std::sync::Arc::new(stop)),
        }
    }

    fn at(self, position: usize) -> UnbuildableCause {
        match self {
            Self::Undecodable => UnbuildableCause::UndecodableArgument(position),
            Self::Refused => UnbuildableCause::RefusedArgument(position),
            Self::Fault => UnbuildableCause::Fault,
            Self::Stopped(stop) => UnbuildableCause::Stopped(stop),
            Self::StoppedRecord(stop) => UnbuildableCause::StoppedRecord(stop),
        }
    }
}

/// Decode one corpus `CallInput` argument by its tag, as the FR-350 adapter
/// does. A value of another type than the parameter's is left to call
/// admission.
#[implements("FR-563-AC-20")]
fn corpus_input_value(
    value: &serde_json::Value,
    value_type: &filament_exact::ValueType,
    compiled: &CompiledSources,
    observations: &[Vec<u8>],
    environment: &mut ObjectEnvironment,
    population_limits: &fsl_semantics_model::model::population::PopulationAdmissionLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, ArgumentStop> {
    use ArgumentStop::Undecodable;
    match value.get("kind").and_then(serde_json::Value::as_str) {
        Some("boolean") => value
            .get("value")
            .and_then(serde_json::Value::as_bool)
            .map(Value::Boolean)
            .ok_or(Undecodable),
        Some("integer") => value
            .get("decimal")
            .and_then(serde_json::Value::as_str)
            .ok_or(Undecodable)
            .and_then(|spelling| {
                Integer::parse_canonical(spelling, bounds, storage)
                    .map(Value::Integer)
                    .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))
            }),
        Some("rational") => {
            if !matches!(value_type, filament_exact::ValueType::Rational(_)) {
                return Err(Undecodable);
            }
            let numerator = value
                .get("numerator")
                .and_then(serde_json::Value::as_str)
                .ok_or(Undecodable)?;
            let denominator = value
                .get("denominator")
                .and_then(serde_json::Value::as_str)
                .ok_or(Undecodable)?;
            let numerator = Integer::parse_canonical(numerator, bounds, storage)
                .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))?;
            let denominator = Integer::parse_canonical(denominator, bounds, storage)
                .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))?;
            filament_exact::Rational::from_parts(&numerator, &denominator, bounds, storage)
                .map(Value::Rational)
                .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))
        }
        Some("sequence") => {
            let filament_exact::ValueType::Collection(collection) = value_type else {
                return Err(Undecodable);
            };
            if collection.kind() != filament_exact::CollectionKind::Sequence {
                return Err(Undecodable);
            }
            let elements = value
                .get("elements")
                .and_then(serde_json::Value::as_array)
                .ok_or(Undecodable)?
                .iter()
                .map(|element| {
                    corpus_input_value(
                        element,
                        collection.element(),
                        compiled,
                        observations,
                        environment,
                        population_limits,
                        bounds,
                        storage,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            match filament_exact::form_collection(collection, elements, bounds, storage) {
                Outcome::Completed(value) => Ok(value),
                Outcome::Stopped(stop) => Err(ArgumentStop::Stopped(std::sync::Arc::new(stop))),
            }
        }
        Some("population") => {
            let name = value
                .get("name")
                .and_then(serde_json::Value::as_str)
                .ok_or(Undecodable)?;
            if let filament_exact::ValueType::Population(maximum) = value_type {
                if environment
                    .population_binding(&fsl_semantics::model::key::PopulationKey::decode(
                        name.to_owned(),
                    ))
                    .is_none()
                {
                    admit_population(
                        name,
                        *maximum,
                        compiled,
                        observations,
                        environment,
                        population_limits,
                        bounds,
                        storage,
                    )?;
                }
            }
            environment
                .population_binding(&fsl_semantics::model::key::PopulationKey::decode(
                    name.to_owned(),
                ))
                .map(|binding| Value::Population(binding.population_id()))
                .ok_or(Undecodable)
        }
        Some("reference") => {
            let universe = compiled
                .wire_graph
                .key_of_value(value.get("universe").ok_or(Undecodable)?, bounds, storage)
                .map_err(wire_argument_stop)?;
            let object_type = compiled
                .wire_graph
                .key_of_value(value.get("type").ok_or(Undecodable)?, bounds, storage)
                .map_err(wire_argument_stop)?;
            let identity = value
                .get("object_identity")
                .and_then(serde_json::Value::as_str)
                .ok_or(Undecodable)?;
            for reference in environment.references() {
                if reference.universe().root_type() != &universe
                    || fsl_semantics::model::key::hex(reference.object().as_str().as_bytes())
                        != identity
                {
                    continue;
                }
                let original = reference.object_type().original();
                let admitted_type = fsl_semantics::model::key::model_node_key(
                    original.package(),
                    "model",
                    "object_type",
                    original.node(),
                    bounds,
                    storage,
                )
                .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))?;
                if admitted_type == object_type {
                    return Ok(Value::Reference(reference.clone()));
                }
            }
            Err(Undecodable)
        }
        _ => Err(Undecodable),
    }
}

fn wire_argument_stop(error: fsl_package_base::wire_id::WireGraphError) -> ArgumentStop {
    use fsl_package_base::wire_id::{
        StructuralKeyMaterializationError, WireGraphError, WireGraphPreparationError, WireIdError,
    };
    match error {
        WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
            stop,
            ..
        })
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Wire(
            WireIdError::Stopped(stop),
        ))
        | WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
        | WireGraphError::Id(WireIdError::Stopped(stop)) => {
            ArgumentStop::Stopped(std::sync::Arc::new(stop))
        }
        WireGraphError::Cancelled(cause) => {
            ArgumentStop::Stopped(std::sync::Arc::new(Stop::Cancelled { cause }))
        }
        _ => ArgumentStop::Undecodable,
    }
}

/// Bind the admitted population `name` as the argument of a parameter with
/// the member bound `maximum`.
#[implements("FR-563-AC-20")]
fn admit_population(
    name: &str,
    maximum: Option<u64>,
    compiled: &CompiledSources,
    observations: &[Vec<u8>],
    environment: &mut ObjectEnvironment,
    population_limits: &fsl_semantics_model::model::population::PopulationAdmissionLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), ArgumentStop> {
    use fsl_semantics_model::model::population::{admit_binding_bounded, BoundedAdmissionOutcome};
    use ArgumentStop::Undecodable;
    let population_key = fsl_semantics::model::key::PopulationKey::decode(name.to_owned());
    let node = environment
        .population_node(&population_key)
        .ok_or(Undecodable)?;
    let provenance = environment.population_provenance(node).ok_or(Undecodable)?;
    let declaration = provenance.declaration();
    let model = compiled
        .models
        .models()
        .iter()
        .find(|model| model.view.population(declaration).is_some())
        .ok_or(Undecodable)?;
    let snapshot = crate::deep_json::DeepJson::read(observations.first().ok_or(Undecodable)?)
        .map_err(|_| Undecodable)?;
    let row = snapshot
        .get("populations")
        .and_then(serde_json::Value::as_array)
        .and_then(|rows| {
            rows.iter()
                .find(|row| row.get("population").and_then(serde_json::Value::as_str) == Some(name))
        })
        .ok_or(Undecodable)?;
    let member_order = row
        .get("objects")
        .and_then(serde_json::Value::as_array)
        .ok_or(Undecodable)?
        .iter()
        .map(|member| {
            member
                .get("key")
                .and_then(serde_json::Value::as_str)
                .ok_or(Undecodable)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let document = fsl_semantics::model::observation::admitted_population_document(
        &model.view,
        compiled.checked.package().checked().scope().types(),
        environment,
        &population_key,
        &member_order,
        bounds,
        storage,
    )
    .map_err(ArgumentStop::of_admission)?;
    let binding = match admit_binding_bounded(
        &model.view,
        &document,
        declaration,
        fsl_semantics::model::dispatch::GeneralizationClosure::Closed,
        maximum,
        population_limits,
        bounds,
        storage,
    )
    .map_err(|stop| ArgumentStop::Stopped(std::sync::Arc::new(stop)))?
    {
        BoundedAdmissionOutcome::Admitted(binding) => binding,
        BoundedAdmissionOutcome::Fault(_) => return Err(ArgumentStop::Fault),
        BoundedAdmissionOutcome::Refused(_)
        | BoundedAdmissionOutcome::UnknownClosure(_)
        | BoundedAdmissionOutcome::Incomplete(_) => return Err(ArgumentStop::Refused),
    };
    *environment = std::mem::take(environment)
        .with_population(binding)
        .map_err(|_| Undecodable)?;
    Ok(())
}

struct ProgramGenerator {
    state: u64,
}

/// Generate the deterministic source bytes used by the parity corpus.
#[cfg(any(test, feature = "test-support"))]
pub(super) fn generated_sources(seed: u64, count: u64) -> impl Iterator<Item = (u64, Vec<u8>)> {
    let mut generator = ProgramGenerator::new(seed);
    let cancel = Cancel::new();
    (0..count).map(move |index| {
        let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, &cancel);
        let route_ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let (source, _) = generator
            .unit(index, route_ctx.bounds(), route_ctx.builder())
            .expect("generated values fit parity bounds");
        (index, source)
    })
}

impl ProgramGenerator {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut value = self.state;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn unit(
        &mut self,
        index: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Vec<u8>, Vec<ParityFunction>), Stop> {
        let function_count = self.next() % 7;
        let mut source = String::from(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel M = \"test/counter\";\nrecord Pair { x: Int[-9, 9]; }\nunion Choice { Number(Int[-9, 9]), Flag(Boolean) }\n",
        );
        let seq_clause = generated_seq_clause_name(index);
        source.push_str(&format!(
            "invariant {seq_clause} using v on M::Counter at current {{ size(seq(i in 0 .. 2: i)) = 3 }}\n"
        ));
        let helper = format!("parity_{index}_base");
        source.push_str(&format!(
            "function {helper} using v(): Int[-9, 9] pure {{ 1 }}\n"
        ));
        let typed_name = format!("parity_{index}_0");
        let (typed_declaration, typed_arguments) = match index % 7 {
            0 => (
                format!(
                    "function {typed_name} using v(x: Decimal[-100, 100; 0, 2; nearest-even]): Decimal[-100, 100; 0, 2; nearest-even] pure {{ x }}\n"
                ),
                [-9_i64, 9, -1, 1]
                    .into_iter()
                    .map(|coefficient| {
                        Ok(vec![Value::Decimal(Decimal::from_coefficient(
                            Integer::from(coefficient),
                            0,
                            bounds,
                            storage,
                        )?)])
                    })
                    .collect::<Result<Vec<_>, Stop>>()?,
            ),
            1 => (
                format!(
                    "function {typed_name} using v(x: Boolean): Boolean pure {{ if x then false else true }}\n"
                ),
                [true, false, false, true]
                    .into_iter()
                    .map(|value| vec![Value::Boolean(value)])
                    .collect(),
            ),
            2 => (
                format!("function {typed_name} using v(x: Int[-9, 9]): Int[-9, 9] pure {{ x }}\n"),
                [-9_i64, 9, -1, 1]
                    .into_iter()
                    .map(|value| vec![Value::Integer(Integer::from(value))])
                    .collect(),
            ),
            3 => (
                format!(
                    "function {typed_name} using v(x: Rational[-9, 9; 1, 9]): Rational[-9, 9; 1, 9] pure {{ x }}\n"
                ),
                [(-1_i64, 1_i64), (1, 1), (-1, 2), (1, 2)]
                    .into_iter()
                    .map(|(numerator, denominator)| {
                        Ok(vec![Value::Rational(filament_exact::Rational::from_parts(
                            &Integer::from(numerator),
                            &Integer::from(denominator),
                            bounds,
                            storage,
                        )?)])
                    })
                    .collect::<Result<Vec<_>, Stop>>()?,
            ),
            4 => (
                format!(
                    "function {typed_name} using v(x: Text[0, 8; nfc]): Text[0, 8; nfc] pure {{ x }}\n"
                ),
                ["", "a", "é", "hi"]
                    .into_iter()
                    .map(|value| Ok(vec![generated_text(value, bounds, storage)?]))
                    .collect::<Result<Vec<_>, Stop>>()?,
            ),
            5 => (
                format!("function {typed_name} using v(): Pair pure {{ Pair{{x: 1}} }}\n"),
                (0..4).map(|_| Vec::new()).collect(),
            ),
            _ => (
                format!(
                    "function {typed_name} using v(): Sequence<Int[0, 1]>[0, 2] pure {{ sequence[0, 1] }}\n"
                ),
                (0..4).map(|_| Vec::new()).collect(),
            ),
        };
        source.push_str(&typed_declaration);
        let mut functions = vec![
            ParityFunction {
                name: helper.clone(),
                arguments: (0..4)
                    .map(|_| ParityArgumentTuple::Owned(Vec::new()))
                    .collect(),
            },
            ParityFunction {
                name: typed_name,
                arguments: typed_arguments
                    .into_iter()
                    .map(ParityArgumentTuple::Owned)
                    .collect(),
            },
        ];
        let union_echo = format!("parity_{index}_union_echo");
        let union_case = format!("parity_{index}_union_case");
        source.push_str(&format!(
            "function {union_echo} using v(item: Choice): Choice pure {{ item }}\n\
             function {union_case} using v(item: Choice): Int[-9, 9] pure {{ case item {{ Choice::Number(n): n; Choice::Flag(flag): if flag then 1 else 0; }} }}\n"
        ));
        let union_arguments = (0..4)
            .map(|_| ParityArgumentTuple::Owned(vec![Value::Integer(Integer::from(0_i64))]))
            .collect();
        functions.push(ParityFunction {
            name: union_echo,
            arguments: union_arguments,
        });
        let union_arguments = (0..4)
            .map(|_| ParityArgumentTuple::Owned(vec![Value::Integer(Integer::from(0_i64))]))
            .collect();
        functions.push(ParityFunction {
            name: union_case,
            arguments: union_arguments,
        });
        for function_index in 0..function_count {
            let name = format!("parity_{index}_{}", function_index + 1);
            let arity = (self.next() % 5) as usize;
            let parameters = (0..arity)
                .map(|parameter| format!("x{parameter}: Int[-9, 9]"))
                .collect::<Vec<_>>();
            let left = if arity == 0 { "1" } else { "x0" };
            let right = if arity < 2 { "2" } else { "x1" };
            let constant = (self.next() % 4) as i64;
            let expression = match self.next() % 5 {
                0 => format!("{left} + {right}"),
                1 => format!("let local = {left} in local - {right}"),
                2 => format!("if {left} <= 0 then {right} else {left}"),
                3 => format!("{}() + {left}", helper),
                _ => format!("{left} + {constant}"),
            };
            source.push_str(&format!(
                "function {name} using v({}): Int[-30, 30] pure {{ {expression} }}\n",
                parameters.join(", ")
            ));
            let arguments: Vec<Vec<Value>> = (0..4)
                .map(|tuple| {
                    (0..arity)
                        .map(|parameter| {
                            let value = match tuple {
                                0 => -9,
                                1 => 9,
                                2 if parameter % 2 == 0 => -9,
                                2 => 9,
                                _ => (self.next() % 19) as i64 - 9,
                            };
                            Value::Integer(Integer::from(value))
                        })
                        .collect()
                })
                .collect();
            functions.push(ParityFunction {
                name,
                arguments: arguments
                    .into_iter()
                    .map(ParityArgumentTuple::Owned)
                    .collect(),
            });
        }
        Ok((source.into_bytes(), functions))
    }
}

fn generated_text(text: &str, bounds: &Bounds, storage: &StorageBudget) -> Result<Value, Stop> {
    use filament_exact::{admit_text, TextPayload, TextProfile, TextType};
    let payload = TextPayload::construct(text, None, bounds, storage)?;
    let text_type = TextType::new(0, 8, TextProfile::Nfc).expect("bounded NFC text type");
    fsl_eval::value::stop::into_stop(admit_text(&payload, &text_type, bounds, storage))
        .map(Value::Text)
}

#[cfg(test)]
mod generator_tests {
    use super::*;
    use fsl_eval::execution::{
        ExecutionBackend, InterpreterPrepared, PrepareLimits, PreparedCall, PreparedEntries,
    };
    use fsl_semantics::model::observation::AdmittedObservations;
    use ix_trace_rs::trace;

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum SourceBudgetObservation {
        Parsed,
        Limited {
            setting: fsl_foundation::Setting,
            bound: u64,
            actual: u128,
        },
    }

    fn parse_with_source_work_budget(
        source: &[u8],
        path: &str,
        steps: usize,
    ) -> SourceBudgetObservation {
        let identity = SourceIdentity::new("seeded-work-budget", path);
        let mut limits = SpineLimits::default();
        limits.source = limits.source.with_steps(steps);
        match parse(
            &ParseRequest {
                source: &identity,
                path,
                bytes: source,
            },
            limits.source,
            &Cancel::new(),
        ) {
            Ok(_) => SourceBudgetObservation::Parsed,
            Err(FrontEndFailure::Limit(limit) | FrontEndFailure::LimitWithPayload(limit, _)) => {
                SourceBudgetObservation::Limited {
                    setting: limit.setting(),
                    bound: limit.configured_bound(),
                    actual: limit.actual(),
                }
            }
            Err(failure) => panic!("unexpected parser-budget result: {failure:?}"),
        }
    }

    /// TC-780: `seven` is parsed under each requested S1 work-unit bound and
    /// repeated parses retain the same outcome and exact denied charge.
    #[trace("TC-780")]
    #[test]
    fn seven_source_work_unit_sweep_repeats_the_same_charge_point() {
        let source = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction seven using v(): Int[0, 7] pure { 7 }\n";
        for steps in 0..=5 {
            let first = parse_with_source_work_budget(source, "seven.native", steps);
            let repeated = parse_with_source_work_budget(source, "seven.native", steps);
            assert_eq!(first, repeated, "work_units={steps}");
            if let SourceBudgetObservation::Limited {
                setting,
                bound,
                actual,
            } = first
            {
                assert_eq!(setting, fsl_foundation::Setting::S1WorkUnits);
                assert_eq!(actual, u128::from(bound) + 1);
            }
        }
    }

    /// TC-780: the first 1,000 generated sources receive reproducible parser
    /// work-unit draws, and repeated S1 runs agree on outcomes and charges.
    #[trace("TC-780")]
    #[test]
    fn first_thousand_generated_sources_have_reproducible_work_budget_charges() {
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, &cancel);
        let route_ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let mut generator = ProgramGenerator::new(DEFAULT_PARITY_SEED);
        let mut repeated_generator = ProgramGenerator::new(DEFAULT_PARITY_SEED);
        for (index, steps) in seeded_source_work_budgets(DEFAULT_PARITY_SEED, 1_000) {
            let (source, _) = generator
                .unit(index, route_ctx.bounds(), route_ctx.builder())
                .expect("generated values fit parity bounds");
            let (repeated_source, _) = repeated_generator
                .unit(index, route_ctx.bounds(), route_ctx.builder())
                .expect("repeated generated values fit parity bounds");
            assert_eq!(source, repeated_source, "generated source {index}");
            let first =
                parse_with_source_work_budget(&source, &format!("generated-{index}.native"), steps);
            let repeated = parse_with_source_work_budget(
                &repeated_source,
                &format!("generated-{index}.native"),
                steps,
            );
            assert_eq!(
                first, repeated,
                "generated source {index}, work_units={steps}"
            );
        }
    }

    #[derive(Clone, Copy)]
    enum KernelMutation {
        TypedCause,
        Location,
    }

    /// TC-1387 FR-563-AC-5: unsupported report entries keep the source `::` spelling.
    #[trace("TC-1387", "FR-563-AC-5")]
    #[test]
    fn unsupported_entry_labels_keep_double_colon_spelling() {
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, &cancel);
        let route_ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let selection = EntrySelection::function(
            QualifiedName::parse("Domain::entry", route_ctx.bounds(), route_ctx.builder())
                .expect("qualified entry name"),
        );

        assert_eq!(unsupported_entry_label(&selection), "Domain::entry");
    }

    #[derive(Clone, Copy)]
    struct KernelMutationBackend(KernelMutation);

    struct KernelMutationPrepared<'p> {
        inner: InterpreterPrepared<'p>,
        mutation: KernelMutation,
    }

    impl ExecutionBackend for KernelMutationBackend {
        fn backend_kind(&self) -> filament_eval::ExecutionBackendChoice {
            filament_eval::ExecutionBackendChoice::Jit
        }

        type Prepared<'p> = KernelMutationPrepared<'p>;

        fn prepare<'p>(
            &self,
            package: &'p CheckedPackage,
            entries: &[EntrySelection],
            limits: &PrepareLimits,
            cancel: &Cancel,
        ) -> Result<Self::Prepared<'p>, fsl_eval::execution::PrepareFailure> {
            Ok(KernelMutationPrepared {
                inner: Interpreter.prepare(package, entries, limits, cancel)?,
                mutation: self.0,
            })
        }
    }

    impl PreparedEntries for KernelMutationPrepared<'_> {
        fn unsupported(&self) -> &[(EntrySelection, filament_eval::UnsupportedEntry)] {
            self.inner.unsupported()
        }

        fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
            let mut evaluation = self.inner.call(request)?;
            match self.mutation {
                KernelMutation::TypedCause => {
                    if matches!(
                        evaluation.outcome,
                        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                            filament_exact::SemanticStop::Undefined(_)
                        )))
                    ) {
                        evaluation.outcome = FamilyOutcome::Evaluated(Outcome::Stopped(
                            Stop::Semantic(filament_exact::SemanticStop::Undefined(
                                filament_exact::Undefined::IeeeNotFinite,
                            )),
                        ));
                    }
                }
                KernelMutation::Location => evaluation.location = None,
            }
            Ok(evaluation)
        }

        fn evaluate_clause(
            &self,
            clause: &QualifiedName,
            input: &AdmittedObservations,
            limits: &CallLimits,
            ctx: &mut fsl_eval::context::EvalContext<'_>,
            cancel: &Cancel,
        ) -> Result<fsl_eval::value::ClauseEvaluation, CallFailure> {
            self.inner
                .evaluate_clause(clause, input, limits, ctx, cancel)
        }

        fn evaluate_expression(
            &self,
            expression: &filament_checked::model::expression::ExpressionRecord,
            arguments: &[Value],
            environment: &ObjectEnvironment,
            limits: &CallLimits,
            ctx: &mut fsl_eval::context::EvalContext<'_>,
            cancel: &Cancel,
        ) -> Result<Evaluation, CallFailure> {
            self.inner
                .evaluate_expression(expression, arguments, environment, limits, ctx, cancel)
        }
    }

    /// TC-1386 FR-563-AC-2: a Kernel-checked Rational zero divisor reaches
    /// the real interpreter as Undefined; backend mutations are reported as
    /// typed-cause and location differences on the parity comparison path.
    #[trace("TC-1386", "FR-563-AC-2")]
    #[test]
    fn kernel_undefined_differences_are_compared_against_the_interpreter() {
        let source = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction missing using v(a: Rational[-9, 9; 1, 9], b: Rational[-9, 9; 1, 9]): Rational[-10, 10; 1, 10] pure { a / b }\n";
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, &cancel);
        let route_ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let compiled = compile_sources_with_mode(
            &[("undefined.native".to_owned(), source.to_vec())],
            &[],
            Some(CheckMode::Kernel),
            &cancel,
        )
        .expect("Kernel-mode Rational divisor source checks");
        let arguments = vec![
            Value::Rational(
                filament_exact::Rational::from_parts(
                    &Integer::one(),
                    &Integer::one(),
                    route_ctx.bounds(),
                    route_ctx.builder(),
                )
                .expect("one is a rational"),
            ),
            Value::Rational(
                filament_exact::Rational::from_parts(
                    &Integer::zero(),
                    &Integer::one(),
                    route_ctx.bounds(),
                    route_ctx.builder(),
                )
                .expect("zero is a rational"),
            ),
        ];
        let unit = ParityUnit {
            id: "kernel-rational-zero-divisor".to_owned(),
            source: source.to_vec(),
            source_files: vec![SourceFile {
                path: "undefined.native".to_owned(),
                bytes: source.to_vec(),
            }],
            package: UnitPackage::Checked(Box::new(compiled.checked)),
            environment: ObjectEnvironment::default(),
            functions: vec![ParityFunction {
                name: "missing".to_owned(),
                arguments: vec![ParityArgumentTuple::Owned(arguments)],
            }],
            clauses: Vec::new(),
        };

        for (mutation, expected_member) in [
            (KernelMutation::TypedCause, ParityMember::TypedCause),
            (KernelMutation::Location, ParityMember::Location),
        ] {
            let backend = KernelMutationBackend(mutation);
            let backends: [BackendEntry<'_>; 1] = [(ExecutionBackendChoice::Jit, &backend, None)];
            let mut reports = [BackendReport {
                backend: ExecutionBackendChoice::Jit,
                compared: 0,
                unsupported: Vec::new(),
                findings: Vec::new(),
                total_findings: 0,
            }];
            compare_unit(
                &Interpreter,
                &backends,
                &unit,
                DEFAULT_PARITY_SEED,
                &ParityLimits::default(),
                &Cancel::new(),
                &mut reports,
            )
            .expect("parity comparison completes");
            assert_eq!(reports[0].compared, 1);
            assert_eq!(reports[0].findings.len(), 1);
            let finding = &reports[0].findings[0];
            assert_eq!(finding.kind, FindingKind::Difference(expected_member));
            assert!(matches!(
                finding.arguments.as_slice(),
                [Value::Rational(numerator), Value::Rational(denominator)]
                    if numerator.numerator() == &Integer::one()
                        && numerator.denominator() == &Integer::one()
                        && denominator.numerator() == &Integer::zero()
                        && denominator.denominator() == &Integer::one()
            ));
            assert_eq!(finding.entry, "missing");
            assert_eq!(finding.unit, "kernel-rational-zero-divisor");
        }
    }

    /// TC-779 FR-295-AC-5: the seeded generator is deterministic, has bounded
    /// unit/function shape, reaches each required form/type, and includes
    /// both bounds in every generated Int parameter's tuple set.
    #[trace("TC-779", "FR-295-AC-5")]
    #[test]
    fn ten_thousand_units_cover_the_generator_contract() {
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(PARITY_VALUES, &cancel);
        let route_ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        for index in 0..100 {
            let (source, functions) = ProgramGenerator::new(DEFAULT_PARITY_SEED)
                .unit(index, route_ctx.bounds(), route_ctx.builder())
                .expect("generated values fit parity bounds");
            let checked =
                compile_unit(&source, &format!("generator-probe-{index}"), &Cancel::new())
                    .unwrap_or_else(|_| {
                        panic!(
                            "generated unit {index} must be admitted: {}",
                            String::from_utf8_lossy(&source)
                        )
                    });
            let graph = checked.package().checker_record();
            for function in functions {
                let callable = graph
                    .checked()
                    .functions()
                    .callable(&function.name)
                    .expect("generated signature is checked");
                let checked_function = graph
                    .checked()
                    .functions()
                    .function_by_identity(&callable.identity().clone())
                    .expect("generated body is checked");
                let mut pending = vec![checked_function.body()];
                let mut nodes = 0;
                while let Some(node) = pending.pop() {
                    nodes += 1;
                    pending.extend(node.children());
                }
                assert!(
                    nodes <= 64,
                    "generated body {} has {nodes} expression nodes",
                    function.name
                );
            }
        }
        let mut generator = ProgramGenerator::new(DEFAULT_PARITY_SEED);
        let mut repeated = ProgramGenerator::new(DEFAULT_PARITY_SEED);
        let mut forms = [0_u64; 8];
        let mut types = [0_u64; 7];
        for index in 0..10_000 {
            let (source, functions) = generator
                .unit(index, route_ctx.bounds(), route_ctx.builder())
                .expect("generated values fit parity bounds");
            let (same_source, same_functions) = repeated
                .unit(index, route_ctx.bounds(), route_ctx.builder())
                .expect("generated values fit parity bounds");
            assert_eq!(source, same_source, "unit {index} source reproducibility");
            assert_eq!(
                format!(
                    "{:?}",
                    functions.iter().map(|f| &f.arguments).collect::<Vec<_>>()
                ),
                format!(
                    "{:?}",
                    same_functions
                        .iter()
                        .map(|f| &f.arguments)
                        .collect::<Vec<_>>()
                ),
                "unit {index} tuple reproducibility"
            );
            let source = String::from_utf8(source).expect("generator emits UTF-8");
            assert!((1..=8).contains(&functions.len()));
            for function in &functions {
                assert_eq!(
                    function.arguments.len(),
                    4,
                    "four tuples for {}",
                    function.name
                );
                let arity = function.arguments[0].as_slice().len();
                assert!(arity <= 4, "at most four parameters for {}", function.name);
                assert!(function
                    .arguments
                    .iter()
                    .all(|tuple| tuple.as_slice().len() == arity));
            }
            assert!(source.matches("function ").count() <= 8);
            for (index, function) in functions.iter().enumerate() {
                let line = source
                    .lines()
                    .find(|line| line.starts_with(&format!("function {} ", function.name)))
                    .expect("every generated function has a declaration");
                for later in &functions[index + 1..] {
                    assert!(
                        !line.contains(&format!("{}(", later.name)),
                        "{} must not call later function {}",
                        function.name,
                        later.name
                    );
                }
            }
            assert!(source.lines().all(|line| line.len() <= 1024));
            if source.contains("{ 1 }") || source.contains("{ 1 ") {
                forms[0] += 1;
            }
            if source.contains(" + ") || source.contains(" / ") {
                forms[1] += 1;
            }
            if source.contains("let ") {
                forms[2] += 1;
            }
            if source.contains("if ") {
                forms[3] += 1;
            }
            if source.contains("() +") {
                forms[4] += 1;
            }
            if source.contains("Pair{") {
                forms[5] += 1;
            }
            if source.contains("sequence[") || source.contains("seq(") {
                forms[6] += 1;
            }
            if source.contains("function ") {
                forms[7] += 1;
            }
            let signatures = source
                .lines()
                .filter(|line| line.starts_with("function "))
                .collect::<Vec<_>>();
            if signatures.iter().any(|line| line.contains("Boolean")) {
                types[0] += 1;
            }
            if signatures.iter().any(|line| line.contains("Int[")) {
                types[1] += 1;
            }
            if signatures.iter().any(|line| line.contains("Rational[")) {
                types[2] += 1;
            }
            if signatures.iter().any(|line| line.contains("Decimal[")) {
                types[3] += 1;
            }
            if signatures.iter().any(|line| line.contains("Text[")) {
                types[4] += 1;
            }
            if signatures.iter().any(|line| line.contains(": Pair ")) {
                types[5] += 1;
            }
            if signatures.iter().any(|line| line.contains("Sequence<")) {
                types[6] += 1;
            }
            for function in &functions {
                for (position, first) in function
                    .arguments
                    .first()
                    .into_iter()
                    .flat_map(|tuple| tuple.as_slice().iter())
                    .enumerate()
                {
                    if let Value::Integer(first) = first {
                        let Some(Value::Integer(last)) = function
                            .arguments
                            .get(1)
                            .and_then(|tuple| tuple.as_slice().get(position))
                        else {
                            continue;
                        };
                        let first = first
                            .to_decimal_text(route_ctx.bounds(), route_ctx.builder())
                            .expect("generated integer renders within bounds");
                        let last = last
                            .to_decimal_text(route_ctx.bounds(), route_ctx.builder())
                            .expect("generated integer renders within bounds");
                        assert!(matches!(first.as_str(), "-9" | "0" | "1"));
                        assert!(matches!(last.as_str(), "1" | "9"));
                    }
                }
            }
        }
        assert!(
            forms.into_iter().all(|count| count >= 100),
            "forms: {forms:?}"
        );
        assert!(
            types.into_iter().all(|count| count >= 100),
            "types: {types:?}"
        );

        let mut other_seed = ProgramGenerator::new(DEFAULT_PARITY_SEED.wrapping_add(1));
        let mut default_seed = ProgramGenerator::new(DEFAULT_PARITY_SEED);
        let other = other_seed
            .unit(0, route_ctx.bounds(), route_ctx.builder())
            .expect("other seed generation stays within bounds");
        let default = default_seed
            .unit(0, route_ctx.bounds(), route_ctx.builder())
            .expect("default seed generation stays within bounds");
        assert_ne!(other.0, default.0);
    }
}
