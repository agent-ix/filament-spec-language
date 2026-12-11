// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-341 and FR-342: the refinement class of a spine compile result and of a
//! clause-run disposition (ADR-017 RF-2), and [`CompileRefusal::causes`], the
//! all-causes accessor FR-341 reads.
//!
//! Both classifications are one exhaustive `match` with no wildcard arm, so a
//! new refusal or disposition variant does not compile until it is
//! classified. They read typed codes, causes and limits, never message text
//! (ADR-011 FB-02).

use std::borrow::Borrow;

use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_foundation::{Code, Setting, SyntaxLimit};
use fsl_package::ImportViewRefusal;
use fsl_semantics::check::{AssemblyCause, CheckCause, RefinementCause};
use fsl_semantics::model::intake::UnitIntakeCause;
use fsl_semantics::model::observation::AdmissionFailure;

use super::{
    CallIncomplete, CallOutcome, CallRefusal, CallValue, ClauseDisposition, ClauseRunReport,
    ClauseRunStage, CompileRefusal, ImportRefusal,
};

/// The refinement class of one gate observation (ADR-017 RF-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefinementClass {
    /// The input compiled, or the clause held.
    Admitted,
    /// A typed refusal or a violated clause: the specification is wrong.
    Refused,
    /// The selected profile prohibits the form (FSpec AD-003).
    Prohibited,
    /// An FSL implementation gap.
    Unsupported,
    /// A limit or budget stopped the run.
    Incomplete,
    /// The case's own setup is broken.
    ToolFailure,
    /// The selected clause is not declared. Only a clause run gives it.
    Absent,
}

/// The limit a `stage_limit_exceeded` or budget cause names and its configured
/// value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReachedLimit {
    /// The limit's FR-255 setting name, such as `s1.nodes`, or an accounting
    /// setting, such as `accounting.work_units`.
    pub name: &'static str,
    /// The limit's configured value.
    pub bound: u64,
}

impl ReachedLimit {
    fn of(limit: &LimitExceeded) -> Self {
        Self {
            name: limit.setting().name(),
            bound: limit.configured_bound(),
        }
    }

    fn of_setting(setting: Setting, bound: u64) -> Self {
        Self {
            name: setting.name(),
            bound,
        }
    }
}

/// One cause of a refusal: its catalog code and cause, and the limit it
/// names when it is a reached limit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefusalCause {
    /// The catalog code.
    pub code: Code,
    /// The catalog cause under `code`, where the cause names one.
    pub cause: Option<&'static str>,
    /// The limit this cause reached, where the cause carries one.
    pub limit: Option<ReachedLimit>,
}

impl RefusalCause {
    const fn new(code: Code, cause: Option<&'static str>) -> Self {
        Self {
            code,
            cause,
            limit: None,
        }
    }

    const fn reaching(mut self, limit: Option<ReachedLimit>) -> Self {
        self.limit = limit;
        self
    }

    /// The cause of a broken invariant.
    const INVARIANT: Self = Self::new(Code::RuntimeInvariant, None);
}

/// `causes`, or the one `runtime_invariant` cause when a stage that must hold
/// at least one holds none.
fn or_invariant(causes: Vec<RefusalCause>) -> Vec<RefusalCause> {
    if causes.is_empty() {
        vec![RefusalCause::INVARIANT]
    } else {
        causes
    }
}

impl CompileRefusal {
    /// Every cause of this refusal, in order: each entry of an `Assembly`,
    /// `Check` or `Profile` refusal's vector, the causes of a `Dependency`
    /// refusal's inner refusal, and the one cause of every other variant. A
    /// vector that is empty against its invariant yields one
    /// `runtime_invariant` cause, as [`Self::code`] does.
    pub fn causes(&self) -> Vec<RefusalCause> {
        match self {
            Self::CheckerRefusalCustody { .. } => vec![RefusalCause::new(self.code(), None)],
            Self::UnitList(refusal) => vec![RefusalCause::new(refusal.code(), refusal.cause())],
            Self::Source(diagnostic) => {
                vec![
                    RefusalCause::new(diagnostic.code, None).reaching(diagnostic.limit().map(
                        |limit| match limit {
                            SyntaxLimit::Tokens { bound } => {
                                ReachedLimit::of_setting(Setting::S1Tokens, widen(bound))
                            }
                            SyntaxLimit::Nodes { bound } => {
                                ReachedLimit::of_setting(Setting::S1Nodes, widen(bound))
                            }
                            SyntaxLimit::Work { bound } => {
                                ReachedLimit::of_setting(Setting::S1WorkUnits, widen(bound))
                            }
                            SyntaxLimit::SourceBytes { bound } => {
                                ReachedLimit::of_setting(Setting::S1InputBytes, widen(bound))
                            }
                        },
                    )),
                ]
            }
            Self::SourceDiagnostics { diagnostics } => or_invariant(
                diagnostics
                    .iter()
                    .map(|diagnostic| RefusalCause::new(diagnostic.code, None))
                    .collect(),
            ),
            Self::Forms { failure, .. } => {
                vec![RefusalCause::new(failure.catalog_code(), None)]
            }
            Self::Intake { refusal, .. } => {
                vec![
                    RefusalCause::new(refusal.cause.code(), refusal.cause.cause()).reaching(
                        refusal.cause.denial().map(|denial| {
                            ReachedLimit::of_setting(denial.setting(), denial.limit())
                        }),
                    ),
                ]
            }
            Self::OperationClause { .. } | Self::TypeInvariant { .. } => {
                vec![RefusalCause::new(self.code(), None)]
            }
            Self::Profile { refusals, .. } => or_invariant(
                refusals
                    .iter()
                    .map(|refusal| RefusalCause::new(refusal.code(), Some(refusal.cause())))
                    .collect(),
            ),
            Self::Assembly { refusal, .. } => or_invariant(
                refusal
                    .errors()
                    .map(|error| {
                        RefusalCause::new(
                            error.cause.code(),
                            Some(error.cause.catalog_code().cause()),
                        )
                        .reaching(assembly_limit(&error.cause))
                    })
                    .collect(),
            ),
            Self::Check { refusals } => or_invariant(
                refusals
                    .iter()
                    .map(|refusal| {
                        RefusalCause::new(refusal.cause.code(), refusal.cause.cause())
                            .reaching(check_limit(&refusal.cause))
                    })
                    .collect(),
            ),
            Self::DependencyInput(refusal) => {
                vec![RefusalCause::new(refusal.code(), refusal.cause())]
            }
            Self::Import { refusal, .. } => {
                vec![
                    RefusalCause::new(refusal.code(), refusal.cause()).reaching(match refusal {
                        ImportRefusal::Limit(limit) => Some(ReachedLimit::of(limit)),
                        ImportRefusal::View { refusal, .. } => match refusal.as_ref() {
                            ImportViewRefusal::Read { refusal, .. } => match refusal.as_ref() {
                                StageFailure::Limit(limit) => Some(ReachedLimit::of(limit)),
                                _ => None,
                            },
                            _ => None,
                        },
                        ImportRefusal::Cycle { .. }
                        | ImportRefusal::MissingSelection { .. }
                        | ImportRefusal::UnnamedImport => None,
                    }),
                ]
            }
            Self::Dependency { refusal, .. } => refusal.causes(),
            Self::Link(refusal) => vec![RefusalCause::new(refusal.code(), refusal.cause())],
            Self::Emit(refusal, _) => vec![RefusalCause::new(refusal.code(), refusal.cause())],
            Self::CanonicalIdentity(_) => vec![RefusalCause::new(
                Code::RuntimeInvariant,
                Some("canonical-identity-encoding-failed"),
            )],
            Self::Limit(limit) => vec![RefusalCause::new(
                Code::StageLimitExceeded,
                Some(limit.kind().catalog_cause()),
            )
            .reaching(Some(ReachedLimit::of(limit)))],
            Self::Omitted(_) => vec![RefusalCause::new(Code::UnsupportedProjection, None)],
            Self::Extension(refusal) => vec![RefusalCause::new(
                refusal.code(),
                Some(refusal.cause().as_str()),
            )],
        }
    }
}

fn widen(bound: usize) -> u64 {
    u64::try_from(bound).unwrap_or(u64::MAX)
}

/// The limit an assembly cause reached, where it carries one.
fn assembly_limit(cause: &AssemblyCause) -> Option<ReachedLimit> {
    match cause {
        AssemblyCause::EmptyUnitList | AssemblyCause::Profile(_) => None,
        AssemblyCause::TypeLimit(limit)
        | AssemblyCause::IdentityLimit(limit)
        | AssemblyCause::DecimalScaleLimit(limit) => Some(ReachedLimit::of(limit)),
        AssemblyCause::UnresolvedTypeName { .. }
        | AssemblyCause::UnresolvedUnitName { .. }
        | AssemblyCause::ImportedTypeName { .. }
        | AssemblyCause::AmbiguousTypeName { .. }
        | AssemblyCause::IllFormedBounds(_)
        | AssemblyCause::AliasCycle { .. }
        | AssemblyCause::UndeclaredAlias { .. }
        | AssemblyCause::DuplicateAlias { .. }
        | AssemblyCause::InvalidTypeDeclaration(_)
        | AssemblyCause::IdentityAllocation { .. }
        | AssemblyCause::StorageAllocation { .. }
        | AssemblyCause::StorageCapacity { .. }
        | AssemblyCause::Handle(_)
        | AssemblyCause::DuplicateEnumMember { .. }
        | AssemblyCause::DuplicateQuantityName { .. }
        | AssemblyCause::UnresolvedQuantityName { .. }
        | AssemblyCause::UnresolvedDimensionTerm { .. }
        | AssemblyCause::UnanchoredBaseDimension { .. }
        | AssemblyCause::UnresolvedModelQuantityType { .. }
        | AssemblyCause::QuantityCycle { .. }
        | AssemblyCause::ZeroDenominator
        | AssemblyCause::UnitGraphTopology { .. }
        | AssemblyCause::DimensionEquivalence { .. }
        | AssemblyCause::NominalAdmission(_)
        | AssemblyCause::DimensionClassProjection(_)
        | AssemblyCause::UnsuppliedImport { .. }
        | AssemblyCause::UnadmittedModel { .. }
        | AssemblyCause::UnsupportedModelMember { .. }
        | AssemblyCause::SourceObject(_)
        | AssemblyCause::ModelType { .. }
        | AssemblyCause::UnresolvedOperation { .. }
        | AssemblyCause::AmbiguousOperation { .. }
        | AssemblyCause::DuplicateOperationBody { .. }
        | AssemblyCause::DuplicateStateGraphClaim { .. }
        | AssemblyCause::OverNotObjectType { .. }
        | AssemblyCause::UnresolvedPopulationBound { .. }
        | AssemblyCause::AmbiguousPopulationBound { .. }
        | AssemblyCause::UnresolvedTerminalModel { .. }
        | AssemblyCause::UnresolvedTerminalState { .. }
        | AssemblyCause::AmbiguousTerminal { .. }
        | AssemblyCause::AmbiguousTerminalState { .. }
        | AssemblyCause::AmbiguousPopulation { .. }
        | AssemblyCause::UnsupportedLayerForm { .. }
        | AssemblyCause::UnselectedModelConstruct(_)
        | AssemblyCause::TimedNotChecked(_) => None,
    }
}

/// The limit a check cause reached, where it carries one.
fn check_limit(cause: &CheckCause) -> Option<ReachedLimit> {
    let mut cause = cause;
    loop {
        let next: &CheckCause = match cause {
            // A type invariant's wrapper classifies as the cause it wraps.
            CheckCause::TypeInvariant(refusal) => &refusal.cause,
            CheckCause::Terminal(refusal) => &refusal.cause,
            CheckCause::Refinement(refusal) => match &refusal.cause {
                RefinementCause::Check(inner) => inner,
                _ => return None,
            },
            _ => return check_limit_of(cause),
        };
        cause = next;
    }
}

fn check_limit_of(cause: &CheckCause) -> Option<ReachedLimit> {
    match cause {
        CheckCause::ResourceExhausted(exhausted) => Some(ReachedLimit::of_setting(
            exhausted.kind.setting(),
            exhausted.limit,
        )),
        CheckCause::Identity(IdentityRefusal::InputBytes { bound, .. }) => Some(
            ReachedLimit::of_setting(Setting::IdentityInputBytes, *bound),
        ),
        CheckCause::ModelIncomplete(incomplete) => {
            let denial = incomplete.denial();
            Some(ReachedLimit::of_setting(denial.setting(), denial.limit()))
        }
        CheckCause::TypeAdmission { limit, .. } => limit.as_deref().map(ReachedLimit::of),
        CheckCause::EmptyPackage { .. } => None,
        CheckCause::DuplicateClockDeclaration(_) => None,
        CheckCause::DuplicateMapKey => None,
        CheckCause::StepReadTargetKind { .. } => None,
        CheckCause::AmbiguousClockDeclaration(_) => None,
        // `check_limit` unwraps these before it calls this.
        CheckCause::TypeInvariant(_) | CheckCause::Terminal(_) | CheckCause::Refinement(_) => None,
        CheckCause::DispatchLink(link) => link
            .denial
            .as_ref()
            .map(|denial| ReachedLimit::of_setting(denial.setting(), denial.limit())),
        CheckCause::Identity(
            IdentityRefusal::Allocation { .. } | IdentityRefusal::NonCanonical,
        )
        | CheckCause::TypeCheckAllocation(_)
        | CheckCause::TypeCheckCapacity(_)
        | CheckCause::ProfileProhibitedOperator(_)
        | CheckCause::LayerEquality { .. }
        | CheckCause::StateModel(_)
        | CheckCause::ObjectReadInValueInvariant
        | CheckCause::PopulationFormOutsideRefinement
        | CheckCause::PopulationFormNotChecked { .. }
        | CheckCause::ModelConformance(_)
        | CheckCause::IllTyped(_)
        | CheckCause::UndeclaredVariantCase { .. }
        | CheckCause::OperandTypeMismatch { .. }
        | CheckCause::ReferenceLiteralTypeMismatch { .. }
        | CheckCause::UnitBound { .. }
        | CheckCause::EmptyReferenceLiteralKey { .. }
        | CheckCause::IdentityObservingForm(_)
        | CheckCause::WrongSnapshot(_)
        | CheckCause::MissingName(_)
        | CheckCause::UnknownField { .. }
        | CheckCause::PlanUnknownField { .. }
        | CheckCause::PlanUnsupported { .. }
        | CheckCause::ExecutionPointBinding(_)
        | CheckCause::MissingQualifiedName(_)
        | CheckCause::UnresolvedUnitName { .. }
        | CheckCause::MissingSegment { .. }
        | CheckCause::MissingSelf
        | CheckCause::ClockReadingCall(_)
        | CheckCause::AmbiguousName { .. }
        | CheckCause::AmbiguousMember(_)
        | CheckCause::ReservedSlotName(_)
        | CheckCause::AmbiguousQualified(_)
        | CheckCause::UnsupportedNavigation(_)
        | CheckCause::NullExpression
        | CheckCause::NonBooleanRoot
        | CheckCause::UnitMismatch
        | CheckCause::IntegerOutsideI128(_)
        | CheckCause::TextLiteralOutsideBounds { .. }
        | CheckCause::MalformedUuidLiteral { .. }
        | CheckCause::MalformedBytesLiteral { .. }
        | CheckCause::MalformedJsonObjectLiteral { .. }
        | CheckCause::UnanchoredResult { .. }
        | CheckCause::Unproved(_)
        | CheckCause::SumCase(_)
        | CheckCause::UnprovedDecrease { .. }
        | CheckCause::IeeeProfileNotAdmitted
        | CheckCause::ReservedIntrinsicConflict(_)
        | CheckCause::UnrepresentableBound
        | CheckCause::DefinitionCycle { .. }
        | CheckCause::DuplicateVerificationStep { .. }
        | CheckCause::VerificationPlanBoundZero { .. }
        | CheckCause::VerificationPlanInapplicableMethod { .. }
        | CheckCause::InvalidDispatchDeclaration(_)
        | CheckCause::MissingSelection { .. }
        | CheckCause::UnsupportedFeature { .. }
        | CheckCause::InternalFault(_)
        | CheckCause::NodePreimage(_)
        | CheckCause::ProtocolAnchor(_)
        | CheckCause::ProtocolReference(_)
        | CheckCause::ProtocolObligation(_)
        | CheckCause::TerminalWithoutObjectType { .. }
        | CheckCause::SynthesisUnboundedDomain { .. }
        | CheckCause::PlanUnboundedParameter { .. }
        | CheckCause::UntypedMember(_)
        | CheckCause::Abstraction(_)
        | CheckCause::Extension(_)
        | CheckCause::RefinementNotEmitted { .. }
        | CheckCause::Probabilistic(_)
        | CheckCause::RewardEvaluation(_)
        | CheckCause::TimedNotChecked { .. }
        | CheckCause::Temporal(_)
        | CheckCause::Hyper(_)
        | CheckCause::StateGraph(_)
        | CheckCause::Hybrid(_) => None,
        #[cfg(seam_probe)]
        CheckCause::__SeamProbe => None,
    }
}

/// A classification: the class, and the codes and causes of every cause the
/// refusal or disposition holds, in order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Classification {
    /// The class.
    pub class: RefinementClass,
    /// Every cause, in the refusal's order. Empty for a disposition that
    /// holds none (a clause that held, a clause that evaluated `false`).
    pub causes: Vec<RefusalCause>,
}

impl Classification {
    fn new(class: RefinementClass, causes: Vec<RefusalCause>) -> Self {
        Self { class, causes }
    }

    /// For an `incomplete` class, the limit each limit cause names and that
    /// limit's value, in cause order; empty for every other class.
    pub fn limits(&self) -> Vec<ReachedLimit> {
        if self.class != RefinementClass::Incomplete {
            return Vec::new();
        }
        self.causes.iter().filter_map(|cause| cause.limit).collect()
    }
}

/// What the refusal variant says before its causes are read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Group {
    /// `Source`, `Forms`, `OperationClause`, `TypeInvariant`, `Assembly` or `Check`: the
    /// unit's own content was refused, so a typed code is a defect of it.
    Content,
    /// The case's setup or the toolchain failed, not the unit's content.
    Setup,
    /// `Link` or `Emit`: setup, unless the emitter reports a projection it
    /// has no form for.
    Projection,
    /// I1's caller-budget ceiling on a `model` declaration.
    IntakeBudget,
    /// A stage limit raised outside the content stages: `Limit` and an
    /// `Import` that reached its own or its I2 read's ceiling.
    Limit,
    /// The emitter would omit nodes.
    Omitted,
}

fn group(refusal: &CompileRefusal) -> Group {
    match refusal {
        CompileRefusal::Source(_)
        | CompileRefusal::SourceDiagnostics { .. }
        | CompileRefusal::Forms { .. }
        | CompileRefusal::OperationClause { .. }
        | CompileRefusal::TypeInvariant { .. }
        | CompileRefusal::Assembly { .. }
        | CompileRefusal::Check { .. } => Group::Content,
        CompileRefusal::Intake { refusal, .. } => match refusal.cause {
            UnitIntakeCause::Limit(_) => Group::IntakeBudget,
            UnitIntakeCause::Refused(_) | UnitIntakeCause::Invariant => Group::Setup,
        },
        CompileRefusal::CheckerRefusalCustody { .. }
        | CompileRefusal::Profile { .. }
        | CompileRefusal::Extension(_)
        | CompileRefusal::UnitList(_)
        | CompileRefusal::DependencyInput(_)
        | CompileRefusal::Dependency { .. }
        | CompileRefusal::CanonicalIdentity(_) => Group::Setup,
        CompileRefusal::Import { refusal, .. } => match refusal {
            ImportRefusal::Limit(_) => Group::Limit,
            ImportRefusal::View { refusal, .. } => match refusal.as_ref() {
                ImportViewRefusal::Read { refusal, .. }
                    if matches!(refusal.as_ref(), StageFailure::Limit(_)) =>
                {
                    Group::Limit
                }
                ImportViewRefusal::Read { .. }
                | ImportViewRefusal::RootEmission { .. }
                | ImportViewRefusal::Emission { .. }
                | ImportViewRefusal::ArtifactIdentity { .. }
                | ImportViewRefusal::UnheldDependency { .. }
                | ImportViewRefusal::Evidence { .. } => Group::Setup,
            },
            ImportRefusal::Cycle { .. }
            | ImportRefusal::MissingSelection { .. }
            | ImportRefusal::UnnamedImport => Group::Setup,
        },
        CompileRefusal::Link(_) | CompileRefusal::Emit(..) => Group::Projection,
        CompileRefusal::Limit(_) => Group::Limit,
        CompileRefusal::Omitted(_) => Group::Omitted,
    }
}

/// Whether `code` records a reached stage limit or the caller's exhausted
/// budget (`resource_exhausted`, at I1 or S3): incomplete work, not a defect.
fn is_limit_code(code: Code) -> bool {
    matches!(code, Code::StageLimitExceeded | Code::ResourceExhausted)
}

/// Whether `code` is a typed refusal code of the unit's content: neither a
/// reached limit or budget nor a construct or projection the build or profile
/// does not admit.
fn is_typed_refusal(code: Code) -> bool {
    !is_limit_code(code)
        && !matches!(
            code,
            Code::UnsupportedConstruct | Code::UnsupportedProjection
        )
}

/// FR-341: classify a spine compile result into one refinement class.
pub fn classify_compile<T, E: Borrow<CompileRefusal>>(result: &Result<T, E>) -> Classification {
    match result {
        Ok(_) => Classification::new(RefinementClass::Admitted, Vec::new()),
        Err(refusal) => classify_refusal(refusal.borrow()),
    }
}

/// FR-341: classify one compile refusal. The rules apply in the table's
/// order and the first match gives the class.
pub fn classify_refusal(refusal: &CompileRefusal) -> Classification {
    let causes = refusal.causes();
    let group = group(refusal);
    let holds = |code: Code| causes.iter().any(|cause| cause.code == code);
    let unsupported_emit_or_link = group == Group::Projection
        && (holds(Code::UnsupportedProjection)
            || (holds(Code::UnsupportedConstruct)
                && causes.iter().any(|cause| {
                    cause.code == Code::UnsupportedConstruct
                        && cause.cause == Some("not-yet-implemented")
                })));
    let class = if holds(Code::RuntimeInvariant)
        || group == Group::Setup
        || (group == Group::Projection && !unsupported_emit_or_link)
    {
        RefinementClass::ToolFailure
    } else if group == Group::Content && causes.iter().any(|cause| is_typed_refusal(cause.code)) {
        RefinementClass::Refused
    } else if group == Group::IntakeBudget || causes.iter().any(|cause| is_limit_code(cause.code)) {
        RefinementClass::Incomplete
    } else if group == Group::Omitted
        || holds(Code::UnsupportedProjection)
        || causes.iter().any(|cause| {
            cause.code == Code::UnsupportedConstruct && cause.cause == Some("not-yet-implemented")
        })
    {
        RefinementClass::Unsupported
    } else {
        RefinementClass::Prohibited
    };
    Classification::new(class, causes)
}

/// FR-342: a clause run's classification and the stage it settled at.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunClassification {
    /// The FR-109 stage of the disposition.
    pub stage: ClauseRunStage,
    /// The class and its causes.
    pub classification: Classification,
}

/// FR-342: classify a clause-run report's disposition once, keeping its
/// stage beside the class.
pub fn classify_clause_run(report: &ClauseRunReport) -> RunClassification {
    RunClassification {
        stage: report.disposition.stage(),
        classification: classify_disposition(&report.disposition),
    }
}

fn classify_disposition(disposition: &ClauseDisposition) -> Classification {
    use RefinementClass::{Absent, Incomplete, Refused, ToolFailure};
    let one = |class, code, cause| Classification::new(class, vec![RefusalCause::new(code, cause)]);
    match disposition {
        ClauseDisposition::Compile(refusal) => classify_refusal(refusal),
        ClauseDisposition::UnknownLanguage { .. } => one(ToolFailure, Code::UnknownLanguage, None),
        ClauseDisposition::ExtractionClauseCount { .. } => {
            one(ToolFailure, Code::ExtractionClauseCount, None)
        }
        ClauseDisposition::MissingName { .. } => {
            one(Absent, Code::MissingDeclaration, Some("missing-name"))
        }
        ClauseDisposition::NotAPredicate { .. } => {
            one(Refused, Code::IllTyped, Some("type-mismatch"))
        }
        ClauseDisposition::PackageAdmission(failure) => {
            let (class, admission) = match failure.as_ref() {
                filament_eval::CallAdmissionFailure::Refused(record) => (Refused, record),
                filament_eval::CallAdmissionFailure::Incomplete(record) => (Incomplete, record),
            };
            one(
                class,
                Code::from_code(admission.record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(admission.record.catalog.cause()),
            )
        }
        ClauseDisposition::Admit(failure) => match failure {
            AdmissionFailure::Refused(record) => one(
                Refused,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Incomplete(record) => one(
                Incomplete,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Fault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
        },
        ClauseDisposition::SnapshotAdmission { failure, .. } => match failure {
            AdmissionFailure::Refused(record) => one(
                Refused,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Incomplete(record) => one(
                Incomplete,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Fault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
        },
        ClauseDisposition::ArgumentRefusal(refusal) => one(Refused, refusal.code(), None),
        ClauseDisposition::Evaluate(outcome) => classify_outcome(outcome),
        ClauseDisposition::FrameViolation(witness) => {
            one(Refused, witness.code, Some(witness.cause))
        }
        ClauseDisposition::OperationContractViolation(_) => {
            Classification::new(Refused, Vec::new())
        }
        ClauseDisposition::EvaluateFault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
        // A refinement check runs state clauses and functions; it selects no
        // temporal clause, so a temporal disposition is a broken invariant.
        ClauseDisposition::UseSource { .. }
        | ClauseDisposition::ConsumingSlot { .. }
        | ClauseDisposition::Temporal(_)
        | ClauseDisposition::TemporalRefusal(_)
        | ClauseDisposition::TraceRefused(_)
        | ClauseDisposition::ProgressContradiction(_)
        | ClauseDisposition::TemporalValuation(_) => one(ToolFailure, Code::RuntimeInvariant, None),
    }
}

fn classify_outcome(outcome: &CallOutcome) -> Classification {
    use RefinementClass::{Admitted, Incomplete, Refused, ToolFailure};
    match outcome {
        CallOutcome::Completed(CallValue::Boolean(true)) => {
            Classification::new(Admitted, Vec::new())
        }
        CallOutcome::Completed(CallValue::Boolean(false)) => {
            Classification::new(Refused, Vec::new())
        }
        // FR-109 selects only `Boolean` functions, so neither completes.
        CallOutcome::Completed(
            CallValue::Integer(_) | CallValue::Reference(_) | CallValue::Written(_),
        ) => Classification::new(ToolFailure, vec![RefusalCause::INVARIANT]),
        CallOutcome::Refused(refusal) => {
            let (CallRefusal::Record { code, .. } | CallRefusal::Family { code, .. }) = refusal;
            let causes = Code::from_code(code.code())
                .map(|known| RefusalCause::new(known, Some(code.cause())))
                .into_iter()
                .collect();
            Classification::new(Refused, causes)
        }
        // An undefined evaluation settles refuted.
        CallOutcome::Undefined { reason, .. } => Classification::new(
            Refused,
            vec![RefusalCause::new(Code::UndefinedExpression, Some(reason))],
        ),
        CallOutcome::Incomplete(incomplete) => Classification::new(
            Incomplete,
            vec![RefusalCause::new(Code::ResourceExhausted, None)
                .reaching(Some(accounting_limit(incomplete)))],
        ),
        CallOutcome::FamilyIncomplete(_) => Classification::new(Incomplete, Vec::new()),
        CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_) => {
            Classification::new(Incomplete, Vec::new())
        }
    }
}

fn accounting_limit(incomplete: &CallIncomplete) -> ReachedLimit {
    ReachedLimit {
        name: incomplete.setting_name(),
        bound: incomplete.record.limit,
    }
}

#[cfg(test)]
mod deep_cause_tests {
    use super::check_limit;
    use fsl_foundation::Setting;
    use fsl_semantics::check::Edge;
    use fsl_semantics::check::{
        CheckCause, CheckingLimitKind, CheckingStage, StageLimitCause, TerminalRefusal,
    };
    use ix_trace_rs::trace;

    /// FR-356-AC-5: `check_limit` unwraps a 100,000-deep chain of terminal
    /// wrappers to its limit leaf on a 512 KiB stack. The chain is leaked:
    /// dropping the boxed `CheckCause` chain is `fsl-semantics`' derived
    /// recursion.
    #[trace("FR-356-AC-5")]
    #[test]
    fn check_limit_unwraps_a_deep_wrapper_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut cause = CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                    stage: CheckingStage::Typing,
                    kind: CheckingLimitKind::Nodes,
                    limit: 10,
                    actual: 11,
                    region: None,
                }));
                for _ in 0..100_000 {
                    cause = CheckCause::Terminal(Edge::new(TerminalRefusal {
                        declaration: 0,
                        cause,
                    }));
                }
                let reached = check_limit(&cause).expect("the leaf limit is reported");
                assert_eq!((reached.name, reached.bound), (Setting::S3Nodes.name(), 10));
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}
