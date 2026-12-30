// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330: the temporal verdict vocabulary: the verdict, why a trace could
//! not be read, the progress refusal and the replay-owned view of a carried
//! window, as the clause runner fills them and the native result reads and
//! writes them. The evaluator's outcome and refusal are converted here.

use crate::spine::native_failure::NativeConstructionFailureExt as _;
use std::collections::BTreeMap;

use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use fsl_eval::temporal::{
    PositionRefusal, TemporalOutcome, TemporalRefusal, UndefinedCause, UndefinedEvaluation,
    WindowRefusal,
};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionRecord;
use ix_trace_rs::implements;

use super::native_failure::{IdentityEncodingRefusal, NativeConstructionFailure};
use super::progress::ProgressLimitReached;
use crate::proof_result::SettlementBasis;
use fsl_foundation::progress::{
    ContradictedDimension, ProgressClosure, ProgressCompleteness, ProgressContradiction,
    ProgressValue,
};

/// The settlement of a temporal clause on one trace (FR-327 "Outputs"), as
/// the spine reports it (FR-100-AC-8: the spine's public surface owns its
/// types). Positions are zero-based trace indices.
#[derive(Debug)]
pub enum TemporalVerdict {
    /// A closed, complete trigger scope admitted no activation; no truth.
    Inactive,
    /// `Completed(true)`: every activation evaluated true. Evidence for this
    /// trace only (`tested`), never `proved` (ADR-014 section 8).
    Holds,
    /// `Completed(false)`: the first activation, in position order, that
    /// evaluated false.
    Violated {
        /// The position of that activation.
        at: u64,
    },
    /// The claim is not defined on the trace (ADR-018 UE-2); it does not
    /// hold on it.
    Undefined {
        /// The first position at which an atom the clause reads is
        /// undefined.
        at: u64,
        /// The first undefined atom at `at`, in clause-node order.
        cause: TemporalUndefinedCause,
    },
    /// A finite prefix that neither shows a bad prefix nor can show more
    /// (FR-328): O-16 inconclusive.
    Pending,
    /// A finite-window activation whose inclusive deadline is still ahead.
    PendingWindow {
        /// The activation position.
        at: u64,
        /// The first watermark tick that can establish the activation.
        deadline: u64,
    },
    /// An event-position activation that only a further observation can
    /// resolve (FR-504): its deadline is `NextEvent`, because event position
    /// does not advance in silence.
    PendingNextEvent {
        /// The activation position.
        at: u64,
    },
    /// A closed finite window whose evidence leaves the truth unresolved.
    Indeterminate {
        /// The activation position.
        at: u64,
        /// The unresolved evidence reason.
        reason: TemporalIndeterminateReason,
    },
    /// The clause has a fairness set and the trace carries no enabledness
    /// to check it against (FR-328, FR-329): O-16 unsupported.
    MissingFairnessPremise {
        /// The first constraint of the checked fairness set.
        constraint: filament_semantic_value::fairness::FairnessConstraint,
    },
    /// A bound, the deadline or a cancellation stopped the evaluation; no
    /// truth value (ADR-014 TR-5).
    Incomplete(Box<fsl_foundation::stop_record::StopRecord>),
    /// A family semantic-incomplete cause, distinct from a bound stop.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original semantic cause retained by a carried stream.
    SharedFamilyIncomplete(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    /// The replay-owned view of the semantic incomplete cause retained by a
    /// carried window.
    SharedWindowFamilyIncomplete(std::sync::Arc<SharedWindowEvaluation>),
    /// The replay-owned view of the undefined cause retained by a carried
    /// window.
    SharedWindowUndefined(std::sync::Arc<SharedWindowEvaluation>),
    /// FR-853: the caller cancelled a stepping monitor while the clause was
    /// still open, with the handle's FR-276 cause; no truth value.
    Cancelled(filament_exact::CancelCause),
    /// An `on each` activation guard could not be established, so no
    /// temporal instance was evaluated (FR-044-AC-7); no truth value.
    ActivationIncomplete {
        /// The trace position whose activation guard was unresolved.
        at: u64,
        /// The checked source identity of the guard that could not be
        /// established.
        guard: filament_semantic_value::location::ExpressionLocation,
    },
    /// A window aggregate outgrew `max_window_values` (FR-194; ADR-018
    /// V-7); no truth value.
    WindowLimitReached {
        /// The limit's name, `max_window_values`.
        limit: &'static str,
        /// The limit's value in this run.
        value: u64,
        /// The setting that raises it, `monitor.max_window_values`.
        setting: &'static str,
    },
    /// The progress ledger's covered positions outgrew `progress.
    /// covered_positions` (FR-502); no truth value, ledger unchanged.
    ProgressLimitReached(ProgressLimitReached),
    /// A model-arm run's expansion stopped at a bound its request does not
    /// carry or at an `accounting.*` counter (FR-203, FR-255): the limit it
    /// reached and the value it ran under; no truth value.
    ExpansionLimitReached(fsl_foundation::stop_record::StopRecord),
}

impl TemporalVerdict {
    /// The catalog category of this verdict (FR-285): `pending` and
    /// `indeterminate` are the catalog's own. The label and exit are the
    /// category's, and FSL keeps no table of them.
    #[implements("FR-356-AC-14")]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self {
            Self::Holds | Self::Inactive => Category::Success,
            Self::Undefined {
                cause: TemporalUndefinedCause::InsufficientData { .. },
                ..
            } => Category::Undefined,
            Self::Violated { .. } | Self::Undefined { .. } | Self::SharedWindowUndefined(_) => {
                Category::Violation
            }
            Self::Pending | Self::PendingWindow { .. } | Self::PendingNextEvent { .. } => {
                Category::Pending
            }
            Self::Indeterminate { .. } => Category::Indeterminate,
            Self::MissingFairnessPremise { .. } => Category::Unsupported,
            Self::Incomplete(_)
            | Self::FamilyIncomplete(_)
            | Self::SharedFamilyIncomplete(_)
            | Self::SharedWindowFamilyIncomplete(_)
            | Self::Cancelled(_)
            | Self::ActivationIncomplete { .. }
            | Self::WindowLimitReached { .. }
            | Self::ProgressLimitReached(_)
            | Self::ExpansionLimitReached(_) => Category::Incomplete,
        }
    }

    /// FR-266's Temporal row: `closed-scope` for `Completed(true)`,
    /// `Completed(false)` and an `Undefined` that is a violation, `unsettled`
    /// for a pending result and a cancelled one (FR-853: the trace may still
    /// decide it), and `unavailable` for every other verdict.
    pub fn basis(&self) -> SettlementBasis {
        use filament_semantic_value::catalog::Category;
        if let Self::Cancelled(_) = self {
            return SettlementBasis::Unsettled;
        }
        match self.category() {
            Category::Success | Category::Violation => SettlementBasis::ClosedScope,
            Category::Pending => SettlementBasis::Unsettled,
            Category::Undefined
            | Category::Refusal
            | Category::Unsupported
            | Category::Incomplete
            | Category::Indeterminate
            | Category::Inconclusive
            | Category::InternalFailure => SettlementBasis::Unavailable,
        }
    }
}

impl TemporalUndefinedCause {
    /// The native diagnostic scalar index when the kernel cause carries it.
    pub const fn malformed_number_detail(
        &self,
    ) -> Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail> {
        match self {
            Self::Kernel(undefined) => {
                fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail::from_kernel(
                    undefined,
                )
            }
            _ => None,
        }
    }

    /// The undefined value's FR-100 reason: the kernel's own spelling, a
    /// family record's reason, or `insufficient-data` for a window.
    pub fn reason(&self) -> &'static str {
        match self {
            Self::Kernel(undefined) => crate::spine::kernel_undefined_reason(undefined.clone()),
            Self::Family(record) => record.reason.as_str(),
            Self::InsufficientData { .. } => "insufficient-data",
        }
    }
}

/// Why closed finite-window evidence cannot determine a Boolean result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalIndeterminateReason {
    /// A required atom valuation is absent.
    MissingValuation {
        /// Position containing the absent valuation.
        position: u64,
        /// Atom whose valuation is absent.
        atom: String,
        /// The assessed instance, set only for an instance-bound atom of an
        /// evidence call (FR-524); `None` otherwise.
        instance: Option<String>,
        /// The other instances that hold a valuation of the atom at the
        /// position; empty unless `instance` is set.
        also_held_by: Vec<String>,
    },
    /// Conflicting atom valuations were admitted at one position.
    ConflictingValuation {
        /// Position containing conflicting values.
        position: u64,
        /// Atom with conflicting values.
        atom: String,
    },
    /// The completeness assertion does not cover the established window.
    IncompleteInput,
    /// A past operator reaches before a non-authoritative history cutoff.
    MissingHistory,
    /// A counter cover straddles an interval boundary.
    StraddlesBound,
}

/// Why an atom has no value at a position (ADR-018 UE-2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalUndefinedCause {
    /// The kernel `Outcome::Undefined`, for example division by zero.
    Kernel(filament_exact::Undefined),
    /// A family's `FamilyResult::Undefined` record.
    Family(filament_semantic_value::catalog::UndefinedRecord),
    /// A window aggregate held fewer values than its `min_count` (ADR-024
    /// WA-4).
    InsufficientData {
        /// The aggregate atom's zero-based formula occurrence.
        atom: usize,
        /// The values the window held.
        count: u64,
        /// The term's `min_count`.
        min_count: u64,
    },
}

/// Why the temporal evaluator could not read the supplied trace at all.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalTraceRefusal {
    /// An authored bound was exceeded at a live position.
    #[error("a live population exceeded its bound at position {position}: {refusal:?}")]
    PopulationRefused {
        /// The first affected position.
        position: u64,
        /// The original cardinality refusal.
        refusal: filament_exact::Refusal,
    },
    /// The original physical allocation failure, with its available expression point.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(NativeConstructionFailure),
    /// Canonical identity encoding preserved the selected caller allowance.
    #[error(transparent)]
    Encoding(IdentityEncodingRefusal),
    /// A finite trace holds no observation (FR-327 "Inputs").
    #[error("a finite trace holds at least one observation")]
    EmptyTrace,
    /// A tuple whose component count differs from the hyper clause's trace
    /// variables (FR-175 "Inputs").
    #[error("the tuple holds {found} traces for {expected} trace variables")]
    TupleArity {
        /// The clause's trace variables.
        expected: usize,
        /// The components supplied.
        found: usize,
    },
    /// A hyper clause with `align skip` (HP-6, FR-178) handed to the lockstep
    /// evaluator: such a clause is read over projected prefixes, never in
    /// lockstep.
    #[error("a clause with `align skip` is read over projected prefixes, not in lockstep")]
    AlignSkipNotLockstep,
    /// A clause that is not projection-aligned (HP-6) handed to the projected
    /// prefix evaluator: a projected prefix is read for an `align skip`
    /// clause only.
    #[error("a projected prefix is read for a projection-aligned (HP-6) clause only")]
    NotProjectionAligned,
    /// A lasso with an empty loop (FR-329 "Lasso shape").
    #[error("a lasso holds at least one loop position")]
    EmptyLoop,
    /// Two equal-stamp positions used by an order-sensitive operator lack
    /// comparable keys from one authority.
    #[error("timestamped position {position} has no comparable same-stamp order key")]
    SameStampOrderUnavailable {
        /// Later admitted position where ordering became ambiguous.
        position: u64,
    },
    /// A lasso's prefix and loop together exceed `u64` positions.
    #[error("a lasso's prefix and loop exceed u64 positions")]
    TraceTooLong,
    /// A lasso under a bounded profile: only the infinite-trace profile
    /// reads one (FR-329), but for a lasso whose loop has no counted step
    /// (ADR-027 PB-3, FR-338), which never leaves a bounded horizon. Remaining
    /// work: STD-254 settles that exception against FR-329.
    #[error("a lasso is read under the infinite-trace profile only, not {profile:?}")]
    LassoUnderBoundedProfile {
        /// The clause's profile.
        profile: filament_checked::model::temporal::TemporalProfile,
    },
    /// The profile reads timestamped instants, which a position trace does
    /// not carry.
    #[error("{profile:?} reads timestamped instants, which this trace does not carry")]
    ProfileNotEvaluated {
        /// The clause's profile.
        profile: filament_checked::model::temporal::TemporalProfile,
    },
    /// A position is outside the represented trace (FR-327 "Positions").
    #[error(transparent)]
    Position(TemporalPositionRefusal),
    /// A window aggregate cannot be read on the trace.
    #[error(transparent)]
    Window(TemporalWindowRefusal),
    /// An invariant of the checked clause or the evaluator broke.
    #[error("temporal evaluation broke invariant {0:?}")]
    Fault(InternalFault),
    /// The caller's bound, cancel or storage stopped the evaluation; the
    /// stop record is carried, never a refusal of the trace.
    #[error("the temporal evaluation stopped")]
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
}

impl TemporalTraceRefusal {
    /// The catalog code of this refusal: `invalid_runtime_input`/`invalid-value`
    /// for a malformed trace or position (FR-327, FR-329),
    /// `unsupported_construct`/`expression-form` for a profile or trace shape
    /// the evaluator does not read, and
    /// `runtime_invariant`/`established-invariant-broken` for a fault.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        use filament_semantic_value::catalog::CatalogCode;
        match self {
            Self::NativeConstruction(_) => fsl_foundation::diagnostic::ALLOCATION_FAILED,
            Self::PopulationRefused { .. } => {
                CatalogCode::new("cardinality_out_of_bound", "above-maximum")
            }
            Self::EmptyTrace
            | Self::EmptyLoop
            | Self::SameStampOrderUnavailable { .. }
            | Self::TraceTooLong
            | Self::TupleArity { .. }
            | Self::Position(_)
            | Self::Window(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Self::AlignSkipNotLockstep
            | Self::NotProjectionAligned
            | Self::LassoUnderBoundedProfile { .. }
            | Self::ProfileNotEvaluated { .. } => {
                CatalogCode::new("unsupported_construct", "expression-form")
            }
            Self::Encoding(error) => error.catalog_code(),
            Self::Fault(fault) => fault.catalog_code(),
            Self::Stopped(_) => fsl_foundation::diagnostic::ALLOCATION_FAILED,
        }
    }
}

/// Why a trace position descriptor is refused (FR-327 "Positions").
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalPositionRefusal {
    /// The descriptor is empty or holds a byte that is not an ASCII digit.
    #[error("a trace position is decimal ASCII digits")]
    NotDecimal,
    /// The descriptor has a leading zero.
    #[error("a trace position has no leading zero")]
    LeadingZero,
    /// The descriptor exceeds `u64`.
    #[error("a trace position exceeds u64")]
    Overflow,
    /// The decoded position lies outside the represented trace.
    #[error("trace position TemporalPosition({position}) lies outside the represented trace")]
    OutsideTrace {
        /// The refused position.
        position: u64,
    },
}

/// Why a window aggregate cannot be read on the trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalWindowRefusal {
    /// The position is not on the trace.
    #[error("position {position} is outside the trace")]
    OutsideTrace {
        /// The refused position.
        position: u64,
    },
    /// A position window on a timestamped trace, or a duration window on a
    /// trace without time stamps.
    #[error("the window's kind does not match the trace's profile")]
    WindowKindMismatch,
    /// Time stamps are not in non-decreasing order.
    #[error("time stamps do not decrease along a trace")]
    TimestampsDecrease,
}

/// Whether the evaluator produced an outcome (FR-501 "Result report").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteWindowAssessment {
    /// The evaluator produced an outcome.
    Completed,
    /// The evaluator returned `Incomplete` or a refusal.
    Failed,
}

/// Private evaluator storage kept behind the replay-owned public view.
#[derive(Debug)]
struct SharedWindowEvaluationStorage(std::sync::Arc<fsl_eval::temporal::WindowEvaluation>);

/// A replay-owned view of a carried finite-window evaluation.
///
/// The evaluator result remains retained internally, while its public API
/// exposes only replay-owned values and primitive support identities.
#[derive(Clone, Debug)]
pub struct SharedWindowEvaluation {
    inner: std::sync::Arc<SharedWindowEvaluationStorage>,
}

impl SharedWindowEvaluation {
    /// The retained content identity.
    #[implements("FR-100-AC-8")]
    pub fn identity(&self) -> &str {
        &self.inner.0.identity.0
    }

    /// The finite-window settlement basis.
    #[implements("FR-100-AC-8")]
    pub fn basis(&self) -> SettlementBasis {
        window_basis(self.inner.0.basis)
    }

    /// The retained premise assessment.
    #[implements("FR-100-AC-8")]
    pub fn assessment(&self) -> FiniteWindowAssessment {
        match self.inner.0.premises.assessment {
            fsl_eval::temporal::Assessment::Completed => FiniteWindowAssessment::Completed,
            fsl_eval::temporal::Assessment::Failed => FiniteWindowAssessment::Failed,
        }
    }

    /// Support position and producer atom indices, in evaluator order.
    #[implements("FR-100-AC-8")]
    pub fn support_positions(&self) -> impl ExactSizeIterator<Item = (u64, usize)> + '_ {
        self.inner
            .0
            .support
            .iter()
            .map(|pair| (pair.position.index(), pair.atom.index()))
    }

    /// The carried undefined position, when this is an undefined terminal.
    #[implements("FR-100-AC-8")]
    pub fn undefined_position(&self) -> Option<u64> {
        match &self.inner.0.verdict {
            fsl_eval::temporal::WindowVerdict::Undefined(undefined) => Some(undefined.at.index()),
            _ => None,
        }
    }

    /// Whether the carried terminal is family-incomplete.
    #[implements("FR-100-AC-8")]
    pub fn is_family_incomplete(&self) -> bool {
        matches!(
            &self.inner.0.verdict,
            fsl_eval::temporal::WindowVerdict::FamilyIncomplete(_)
        )
    }
}

/// Internal operations on [`SharedWindowEvaluation`] used by higher replay layers.
#[doc(hidden)]
pub trait SharedWindowEvaluationExt: Sized {
    fn from_arc(inner: std::sync::Arc<crate::spine_eval_api::WindowEvaluation>) -> Self;
    fn as_inner(&self) -> &crate::spine_eval_api::WindowEvaluation;
}

impl SharedWindowEvaluationExt for SharedWindowEvaluation {
    fn from_arc(inner: std::sync::Arc<fsl_eval::temporal::WindowEvaluation>) -> Self {
        Self {
            inner: std::sync::Arc::new(SharedWindowEvaluationStorage(inner)),
        }
    }
    fn as_inner(&self) -> &fsl_eval::temporal::WindowEvaluation {
        &self.inner.0
    }
}

pub(super) fn window_basis(basis: fsl_eval::temporal::Basis) -> SettlementBasis {
    match basis {
        fsl_eval::temporal::Basis::ClosedScope => SettlementBasis::ClosedScope,
        fsl_eval::temporal::Basis::DecisiveWitness => SettlementBasis::DecisiveWitness,
        fsl_eval::temporal::Basis::DecisiveCounterexample => {
            SettlementBasis::DecisiveCounterexample
        }
        fsl_eval::temporal::Basis::Unsettled => SettlementBasis::Unsettled,
        fsl_eval::temporal::Basis::Unavailable => SettlementBasis::Unavailable,
    }
}

/// The spine's own form of the evaluator's outcome (FR-100-AC-8).
#[implements("FR-100-AC-8", "FSpec-FR-331-AC-87")]
#[doc(hidden)]
pub fn verdict(outcome: crate::spine_eval_api::SpineEvalTemporalOutcome) -> TemporalVerdict {
    match outcome {
        TemporalOutcome::Holds => TemporalVerdict::Holds,
        TemporalOutcome::Violated { at } => TemporalVerdict::Violated { at: at.index() },
        TemporalOutcome::Undefined(UndefinedEvaluation { at, cause }) => {
            TemporalVerdict::Undefined {
                at: at.index(),
                cause: match cause {
                    UndefinedCause::Kernel(undefined) => TemporalUndefinedCause::Kernel(undefined),
                    UndefinedCause::Family(record) => TemporalUndefinedCause::Family(record),
                    UndefinedCause::InsufficientData(data) => {
                        TemporalUndefinedCause::InsufficientData {
                            atom: 0,
                            count: data.count,
                            min_count: data.min_count,
                        }
                    }
                },
            }
        }
        TemporalOutcome::InsufficientData(insufficient) => TemporalVerdict::Undefined {
            at: insufficient.at.index(),
            cause: TemporalUndefinedCause::InsufficientData {
                atom: insufficient.atom.index(),
                count: insufficient.data.count,
                min_count: insufficient.data.min_count,
            },
        },
        TemporalOutcome::Pending => TemporalVerdict::Pending,
        TemporalOutcome::MissingFairnessPremise { constraint } => {
            TemporalVerdict::MissingFairnessPremise { constraint }
        }
        TemporalOutcome::Incomplete(incomplete) => TemporalVerdict::Incomplete(incomplete),
        TemporalOutcome::FamilyIncomplete(cause) => {
            TemporalVerdict::FamilyIncomplete(Box::new(*cause))
        }
        TemporalOutcome::FamilyIncompleteShared(cause) => {
            TemporalVerdict::SharedFamilyIncomplete(cause)
        }
        TemporalOutcome::WindowLimitReached(reached) => TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: reached.limit,
            setting: reached.setting,
        },
    }
}

/// The spine's own form of the evaluator's trace refusal (FR-100-AC-8).
#[implements("FR-259-AC-6", "FR-259-AC-7")]
#[doc(hidden)]
pub fn trace_refusal(
    refusal: crate::spine_eval_api::SpineEvalTemporalRefusal,
) -> TemporalTraceRefusal {
    match refusal {
        TemporalRefusal::NativeConstruction(outcome) => TemporalTraceRefusal::NativeConstruction(
            NativeConstructionFailure::from_outcome(*outcome),
        ),
        TemporalRefusal::PopulationRefused { at, refusal } => {
            TemporalTraceRefusal::PopulationRefused {
                position: at.index(),
                refusal,
            }
        }
        TemporalRefusal::Encoding(error) => {
            TemporalTraceRefusal::Encoding(IdentityEncodingRefusal::from_refusal(error))
        }
        TemporalRefusal::EmptyTrace => TemporalTraceRefusal::EmptyTrace,
        TemporalRefusal::TupleArity { expected, found } => {
            TemporalTraceRefusal::TupleArity { expected, found }
        }
        TemporalRefusal::AlignSkipNotLockstep => TemporalTraceRefusal::AlignSkipNotLockstep,
        TemporalRefusal::NotProjectionAligned => TemporalTraceRefusal::NotProjectionAligned,
        TemporalRefusal::EmptyLoop => TemporalTraceRefusal::EmptyLoop,
        TemporalRefusal::TraceTooLong => TemporalTraceRefusal::TraceTooLong,
        TemporalRefusal::LassoUnderBoundedProfile { profile } => {
            TemporalTraceRefusal::LassoUnderBoundedProfile { profile }
        }
        TemporalRefusal::ProfileNotEvaluated { profile } => {
            TemporalTraceRefusal::ProfileNotEvaluated { profile }
        }
        TemporalRefusal::Position(position) => TemporalTraceRefusal::Position(match position {
            PositionRefusal::NotDecimal => TemporalPositionRefusal::NotDecimal,
            PositionRefusal::LeadingZero => TemporalPositionRefusal::LeadingZero,
            PositionRefusal::Overflow => TemporalPositionRefusal::Overflow,
            PositionRefusal::OutsideTrace { position } => TemporalPositionRefusal::OutsideTrace {
                position: position.index(),
            },
        }),
        TemporalRefusal::Window(window) => TemporalTraceRefusal::Window(match window {
            WindowRefusal::OutsideTrace { position } => {
                TemporalWindowRefusal::OutsideTrace { position }
            }
            WindowRefusal::WindowKindMismatch => TemporalWindowRefusal::WindowKindMismatch,
            WindowRefusal::TimestampsDecrease => TemporalWindowRefusal::TimestampsDecrease,
        }),
        TemporalRefusal::UnorderedTie { position } => {
            TemporalTraceRefusal::SameStampOrderUnavailable {
                position: position.index(),
            }
        }
        TemporalRefusal::Fault(fault) => TemporalTraceRefusal::Fault(fault),
        TemporalRefusal::PackageInstanceMismatch => {
            TemporalTraceRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "package-instance-mismatch",
            ))
        }
        TemporalRefusal::Stopped(record) => TemporalTraceRefusal::Stopped(record),
        // The observed letters keep every refused condition whole, and the
        // caller reports that stop before it reads this refusal.
        TemporalRefusal::ConditionRefused { .. } => {
            TemporalTraceRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "refused-condition-keeps-its-evaluation",
            ))
        }
        // The timed evaluator's refusals: the spine reads a clause through
        // the step evaluator only, which never returns them.
        TemporalRefusal::NotTimedProfile { .. }
        | TemporalRefusal::NotFiniteWindowProfile { .. }
        | TemporalRefusal::TraceCarriesNoStamps { .. }
        | TemporalRefusal::NegativeStamp { .. }
        | TemporalRefusal::DecreasingStamp { .. }
        | TemporalRefusal::ThroughBeforeLastStamp
        | TemporalRefusal::LockBeforeLastStamp
        | TemporalRefusal::LockedLasso
        | TemporalRefusal::NonPositiveLoopDelay
        | TemporalRefusal::LoopReentersBeforeLastStamp => {
            TemporalTraceRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "step-evaluator-refusal",
            ))
        }
    }
}

/// A progress contradiction as the spine reports it (FR-330, FR-502 Outputs):
/// the typed contradiction and the `invalid_runtime_input`/`invalid-value`
/// record that carries `contradicted_dimension`, `clock`, `retained` and
/// `asserted` as fields.
#[derive(Clone, Debug)]
pub struct ProgressRefusal {
    /// The contradiction.
    pub contradiction: ProgressContradiction,
    /// Its record.
    pub record: AdmissionRecord,
}

/// One value of a contradiction as a record field.
fn progress_field(value: &ProgressValue) -> String {
    let closure = |closure: &ProgressClosure| match closure {
        ProgressClosure::Closed => "Closed",
        ProgressClosure::Open => "Open",
    };
    match value {
        ProgressValue::Watermark(watermark) => watermark.to_string(),
        ProgressValue::Completeness(ProgressCompleteness::Complete { through }) => {
            format!("Complete{{through: {through}}}")
        }
        ProgressValue::Completeness(ProgressCompleteness::Incomplete) => "Incomplete".to_owned(),
        ProgressValue::DecisionScope(value) => {
            format!("scope {}", closure(value))
        }
        ProgressValue::SurroundingExecution(value) => {
            format!("execution {}", closure(value))
        }
        ProgressValue::Position(position) => {
            format!("position {} stamped {}", position.identity, position.stamp)
        }
        ProgressValue::MonitorBoundary {
            package,
            occurrence,
            profile,
            first_position,
        } => {
            format!("package {package}, occurrence {occurrence}, profile {profile}, retained from position {first_position}")
        }
    }
}

impl From<ProgressContradiction> for ProgressRefusal {
    fn from(contradiction: ProgressContradiction) -> Self {
        let dimension = match contradiction.dimension {
            ContradictedDimension::Watermark => "Watermark",
            ContradictedDimension::Completeness => "Completeness",
            ContradictedDimension::Closure => "Closure",
        };
        let fields = BTreeMap::from([
            ("contradicted_dimension", dimension.to_owned()),
            ("clock", contradiction.clock.clone()),
            ("retained", progress_field(&contradiction.retained)),
            ("asserted", progress_field(&contradiction.asserted)),
        ]);
        let record = AdmissionRecord {
            catalog: CatalogCode::new(Code::InvalidRuntimeInput.as_str(), "invalid-value"),
            fields: fields.into(),
            path: Vec::new(),
            kernel: None,
        };
        Self {
            contradiction,
            record,
        }
    }
}
