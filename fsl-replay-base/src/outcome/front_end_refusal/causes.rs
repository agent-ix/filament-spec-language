// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`CompileRefusal::causes`], the all-causes accessor FR-341 reads, with the
//! reached limit each limit cause names.

use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_foundation::{Code, Setting, SyntaxLimit};
use fsl_package_read::ImportViewRefusal;
use fsl_semantics::check::{AssemblyCause, CheckCause, RefinementCause};
use ix_trace_rs::implements;

use super::{CompileRefusal, ImportRefusal};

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

/// Internal operations on [`RefusalCause`] used by higher replay layers.
#[doc(hidden)]
pub trait RefusalCauseExt: Sized {
    fn new(code: Code, cause: Option<&'static str>) -> Self;
    fn reaching(self, limit: Option<ReachedLimit>) -> Self;
    /// The cause of a broken invariant.
    const INVARIANT: Self;
}

impl RefusalCauseExt for RefusalCause {
    fn new(code: Code, cause: Option<&'static str>) -> Self {
        Self {
            code,
            cause,
            limit: None,
        }
    }
    fn reaching(mut self, limit: Option<ReachedLimit>) -> Self {
        self.limit = limit;
        self
    }
    const INVARIANT: Self = Self {
        code: Code::RuntimeInvariant,
        cause: None,
        limit: None,
    };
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
    #[implements("FR-255-AC-1")]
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
            Self::Link(_) | Self::Emit(..) => vec![RefusalCause::new(self.code(), self.cause())
                .reaching(self.limit().map(ReachedLimit::of))],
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
