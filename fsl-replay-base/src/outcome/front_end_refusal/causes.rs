// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`CompileRefusal::causes`], the all-causes accessor FR-341 reads, with the
//! reached limit each limit cause names.

use filament_exact::Needed;
use filament_semantic_value::semantic_node::IdentityRefusal;
use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::diagnostic::{LimitExceeded, StageFailure};
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::{Code, Setting, SyntaxLimit};
use fsl_package_read::ImportViewRefusal;
use fsl_semantics::check::{AssemblyCause, CheckCause, RefinementCause};
use ix_trace_rs::implements;

use super::{CompileRefusal, ImportRefusal};

fn stop_from_limit(limit: &LimitExceeded) -> StopRecord {
    stop_from_setting_with_actual(limit.setting(), limit.configured_bound(), limit.actual())
}

fn stop_from_setting_with_actual(setting: Setting, bound: u64, actual: u128) -> StopRecord {
    let unit = unit_for(setting.kind());
    let amount = if actual <= u128::from(u64::MAX) {
        Needed::Exact(actual as u64)
    } else {
        Needed::AtLeast(u64::MAX)
    };
    build_stop_record(
        setting.name(),
        setting.kind(),
        bound,
        Some(StopNeeded { amount, unit }),
    )
}

fn unit_for(kind: LimitKind) -> StopUnit {
    match kind {
        LimitKind::InputBytes | LimitKind::LogicalStorage => StopUnit::Bytes,
        LimitKind::TokenCount
        | LimitKind::NodeCount
        | LimitKind::DiagnosticCount
        | LimitKind::StepBudget => StopUnit::Count,
        LimitKind::EdgeCount => StopUnit::Edges,
        LimitKind::OccurrenceCount => StopUnit::Occurrences,
        LimitKind::RationalBits => StopUnit::Bits,
        LimitKind::LineCount => StopUnit::Count,
        LimitKind::TickCount => StopUnit::Count,
        LimitKind::ElapsedTime => StopUnit::Count,
    }
}

fn build_stop_record(
    name: &'static str,
    kind: LimitKind,
    bound: u64,
    needed: Option<StopNeeded>,
) -> StopRecord {
    let (cause, _) = match kind {
        LimitKind::InputBytes => (StopCause::InputLimit, StopUnit::Bytes),
        LimitKind::LogicalStorage => (StopCause::StorageLimit, StopUnit::Bytes),
        LimitKind::RationalBits => (StopCause::ValueLimit, StopUnit::Bits),
        LimitKind::LineCount => (StopCause::InputLimit, StopUnit::Count),
        LimitKind::ElapsedTime => (StopCause::Deadline, StopUnit::Count),
        _ => (StopCause::SearchLimit, unit_for(kind)),
    };
    StopRecord {
        cause,
        setting: Some(name),
        bound: Some(bound),
        // Several refusal producers retain only the configured ceiling. Keep
        // that absence explicit instead of guessing the refused value.
        needed,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

/// One cause of a refusal: its catalog code and cause, and the limit it
/// names when it is a reached limit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefusalCause {
    /// The catalog code.
    pub code: Code,
    /// The catalog cause under `code`, where the cause names one.
    pub cause: Option<&'static str>,
    /// The common stop record, when this cause stopped at a bound or by
    /// cancellation/deadline.
    pub stop: Option<StopRecord>,
}

/// Internal operations on [`RefusalCause`] used by higher replay layers.
#[doc(hidden)]
pub trait RefusalCauseExt: Sized {
    fn new(code: Code, cause: Option<&'static str>) -> Self;
    fn stopped(self, stop: Option<StopRecord>) -> Self;
    /// The cause of a broken invariant.
    const INVARIANT: Self;
}

impl RefusalCauseExt for RefusalCause {
    fn new(code: Code, cause: Option<&'static str>) -> Self {
        Self {
            code,
            cause,
            stop: None,
        }
    }
    fn stopped(mut self, stop: Option<StopRecord>) -> Self {
        self.stop = stop;
        self
    }
    const INVARIANT: Self = Self {
        code: Code::RuntimeInvariant,
        cause: None,
        stop: None,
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
                    RefusalCause::new(diagnostic.code, None).stopped(diagnostic.limit().map(
                        |limit| {
                            let (setting, bound) = match limit {
                                SyntaxLimit::Tokens { bound } => (Setting::S1Tokens, bound),
                                SyntaxLimit::Nodes { bound } => (Setting::S1Nodes, bound),
                                SyntaxLimit::Steps { bound } => (Setting::S1WorkUnits, bound),
                                SyntaxLimit::SourceBytes { bound } => {
                                    (Setting::S1InputBytes, bound)
                                }
                            };
                            build_stop_record(
                                setting.name(),
                                setting.kind(),
                                u64::try_from(bound).unwrap_or(u64::MAX),
                                None,
                            )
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
                    RefusalCause::new(refusal.cause.code(), refusal.cause.cause())
                        .stopped(refusal.cause.stop_record()),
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
                        .stopped(assembly_limit(&error.cause))
                    })
                    .collect(),
            ),
            Self::Check { refusals } => or_invariant(
                refusals
                    .iter()
                    .map(|refusal| {
                        RefusalCause::new(refusal.cause.code(), refusal.cause.cause())
                            .stopped(check_limit(&refusal.cause))
                    })
                    .collect(),
            ),
            Self::DependencyInput(refusal) => {
                vec![RefusalCause::new(refusal.code(), refusal.cause())]
            }
            Self::Import { refusal, .. } => {
                vec![
                    RefusalCause::new(refusal.code(), refusal.cause()).stopped(match refusal {
                        ImportRefusal::Limit(limit) => Some(stop_from_limit(limit)),
                        ImportRefusal::View { refusal, .. } => match refusal.as_ref() {
                            ImportViewRefusal::Read { refusal, .. } => match refusal.as_ref() {
                                StageFailure::Limit(limit) => Some(stop_from_limit(limit)),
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
                .stopped(self.limit().map(stop_from_limit))],
            Self::CanonicalIdentity(_) => vec![RefusalCause::new(
                Code::RuntimeInvariant,
                Some("canonical-identity-encoding-failed"),
            )],
            Self::Limit(limit) => vec![RefusalCause::new(
                Code::StageLimitExceeded,
                Some(limit.kind().catalog_cause()),
            )
            .stopped(Some(stop_from_limit(limit)))],
            Self::Omitted(_) => vec![RefusalCause::new(Code::UnsupportedProjection, None)],
            Self::Extension(refusal) => vec![RefusalCause::new(
                refusal.code(),
                Some(refusal.cause().as_str()),
            )],
        }
    }
}

/// The limit an assembly cause reached, where it carries one.
fn assembly_limit(cause: &AssemblyCause) -> Option<StopRecord> {
    match cause {
        AssemblyCause::EmptyUnitList | AssemblyCause::Profile(_) => None,
        AssemblyCause::TypeLimit(limit) | AssemblyCause::DecimalScaleLimit(limit) => Some(stop_from_limit(limit)),
        AssemblyCause::UnresolvedTypeName { .. }
        | AssemblyCause::UnresolvedUnitName { .. }
        | AssemblyCause::ImportedTypeName { .. }
        | AssemblyCause::AmbiguousTypeName { .. }
        | AssemblyCause::IllFormedBounds(_)
        | AssemblyCause::AliasCycle { .. }
        | AssemblyCause::UndeclaredAlias { .. }
        | AssemblyCause::DuplicateAlias { .. }
        | AssemblyCause::InvalidTypeDeclaration(_)
        // A kernel stop names no configured setting; it is reported as the
        // stop it is, never as a reached limit.
        | AssemblyCause::Stopped(_)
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
fn check_limit(cause: &CheckCause) -> Option<StopRecord> {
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

fn check_limit_of(cause: &CheckCause) -> Option<StopRecord> {
    match cause {
        CheckCause::ResourceExhausted(exhausted) => Some(stop_from_limit(&LimitExceeded::new(
            exhausted.kind.setting(),
            exhausted.limit,
            u128::from(exhausted.actual),
        ))),
        CheckCause::Identity(IdentityRefusal::InputBytes { bound, required }) => {
            Some(stop_from_setting_with_actual(
                Setting::IdentityInputBytes,
                *bound,
                u128::from(*required),
            ))
        }
        CheckCause::ModelIncomplete(incomplete) => Some(incomplete.as_ref().clone()),
        CheckCause::TypeAdmission { limit, .. } => limit.as_deref().map(stop_from_limit),
        CheckCause::EmptyPackage { .. } => None,
        CheckCause::DuplicateClockDeclaration(_) => None,
        CheckCause::DuplicateMapKey => None,
        CheckCause::StepReadTargetKind { .. } => None,
        CheckCause::AmbiguousClockDeclaration(_) => None,
        // `check_limit` unwraps these before it calls this.
        CheckCause::TypeInvariant(_) | CheckCause::Terminal(_) | CheckCause::Refinement(_) => None,
        CheckCause::DispatchLink(link) => link.stop.clone(),
        CheckCause::Identity(
            IdentityRefusal::Allocation { .. } | IdentityRefusal::NonCanonical,
        )
        | CheckCause::TypeCheckStorage(_)
        | CheckCause::Stopped(_)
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
        | CheckCause::UnaliasedDomainCase { .. }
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
                assert_eq!(reached.setting, Some(Setting::S3Nodes.name()));
                assert_eq!(reached.bound, Some(10));
                assert_eq!(
                    reached.needed.map(|needed| needed.amount),
                    Some(filament_exact::Needed::Exact(11))
                );
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}
