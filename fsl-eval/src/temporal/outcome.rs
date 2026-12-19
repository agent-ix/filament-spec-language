// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the temporal evaluator returns: an outcome that settles the clause
//! on the trace, and the typed refusals of a trace it cannot read.

use std::sync::Arc;

use filament_checked::model::temporal::{FormulaNodeId, TemporalProfile};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::letters::UndefinedCause;
use super::position::{PositionRefusal, TemporalPosition};
use super::window::{InsufficientData, WindowLimitReached, WindowRefusal};

/// A claim that is not defined on the trace (ADR-018 UE-2): where it first
/// reads an undefined atom, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedEvaluation {
    /// The first position at which an atom the clause reads is undefined.
    pub at: TemporalPosition,
    /// The first undefined atom at `at`, in clause-node order.
    pub cause: UndefinedCause,
}

/// A window aggregate activation that lacks its required data (FR-327).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InsufficientDataEvaluation {
    /// The first position whose activation lacked data.
    pub at: TemporalPosition,
    /// The first short window atom at `at`, in clause-node order.
    pub atom: FormulaNodeId,
    /// The window's available and required counts.
    pub data: InsufficientData,
}

/// The settlement of a clause on one trace (FR-327 "Outputs").
#[derive(Debug)]
pub enum TemporalOutcome {
    /// `Completed(true)`: every activation evaluated true. Evidence for this
    /// trace only (`tested`), never `proved` (ADR-014 section 8).
    Holds,
    /// `Completed(false)`: the first activation, in position order, that
    /// evaluated false.
    Violated {
        /// The position of that activation.
        at: TemporalPosition,
    },
    /// The claim is not defined on the trace; it does not hold on it.
    Undefined(UndefinedEvaluation),
    /// No activation decides the clause because a window has too little data.
    InsufficientData(InsufficientDataEvaluation),
    /// A finite prefix that neither shows a bad prefix nor can show more
    /// (FR-328): O-16 inconclusive.
    Pending,
    /// The clause has a fairness set and the trace carries no enabledness
    /// to check it against (FR-328, FR-329): O-16 unsupported, wire cause
    /// `unsupported_projection`/`missing-fairness-premise`.
    MissingFairnessPremise {
        /// The first constraint of the checked fairness set.
        constraint: FairnessConstraint,
    },
    /// The evaluation stopped on a bound or an interruption (a cancellation or
    /// a deadline, which is never a verdict); no truth value (ADR-014 TR-5).
    Incomplete(Box<StopRecord>),
    /// A semantic family result was incomplete independently of any stop.
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    /// The same original family cause retained under the request's output owner.
    /// This storage form has the native meaning of [`Self::FamilyIncomplete`].
    FamilyIncompleteShared(Arc<crate::semantic_incomplete::SemanticIncomplete>),
    /// A window aggregate outgrew `max_window_values` (FR-194; ADR-018
    /// V-7); no truth value.
    WindowLimitReached(WindowLimitReached),
}

/// A repeatable stream read. Ordinary readings are owned; a semantic
/// incomplete terminal is borrowed from the stream's retained terminal cause.
#[derive(Debug)]
pub enum TemporalOutcomeView {
    /// An ordinary reading produced by this call.
    Owned(TemporalOutcome),
    /// The terminal semantic cause retained by the stream.
    FamilyIncomplete(std::sync::Arc<crate::semantic_incomplete::SemanticIncomplete>),
}

impl TemporalOutcomeView {
    /// The ADR-013 category of the represented outcome.
    pub fn category(&self) -> Category {
        match self {
            Self::Owned(outcome) => outcome.category(),
            Self::FamilyIncomplete(_) => Category::Incomplete,
        }
    }
}

impl TemporalOutcome {
    /// Retain an original family cause for repeated views under this request's owner.
    /// Ordinary outcomes and already retained causes move unchanged without admission.
    ///
    /// # Errors
    /// Returns the original owned outcome and exact admission refusal before allocation.
    #[implements("FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial returns the original native outcome without allocation"
    )]
    pub fn try_share_family(
        self,
        owner: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        let Self::FamilyIncomplete(cause) = self else {
            return Ok(self);
        };
        if let Err(failure) = owner.admit_output_materialization(Self::shared_family_bytes()) {
            return Err((Self::FamilyIncomplete(cause), failure));
        }
        Ok(Self::FamilyIncompleteShared(Arc::from(cause)))
    }

    fn shared_family_bytes() -> usize {
        std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>()
        .extend(std::alloc::Layout::new::<
            crate::semantic_incomplete::SemanticIncomplete,
        >())
        .expect("Arc header and original semantic incomplete storage fit address space")
        .0
        .pad_to_align()
        .size()
    }

    /// The ADR-013 O-16 category of this outcome (FR-327 "Results").
    pub fn category(&self) -> Category {
        match self {
            Self::Holds => Category::Success,
            Self::Violated { .. } | Self::Undefined(_) => Category::Violation,
            Self::InsufficientData(_) => Category::Undefined,
            Self::Pending => Category::Inconclusive,
            Self::MissingFairnessPremise { .. } => Category::Unsupported,
            Self::Incomplete(_)
            | Self::FamilyIncomplete(_)
            | Self::FamilyIncompleteShared(_)
            | Self::WindowLimitReached(_) => Category::Incomplete,
        }
    }
}

/// Why a trace cannot be read at all.
#[derive(Debug, thiserror::Error)]
pub enum TemporalRefusal {
    /// Native construction failed before the requested reading completed.
    #[error("native construction failed: {0:?} ")]
    NativeConstruction(Box<crate::simulation::model::ClauseOutcome>),
    /// A source identity read stopped with its original canonical cause.
    #[error(transparent)]
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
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
        profile: TemporalProfile,
    },
    /// The profile reads timestamped instants, which a position trace does
    /// not carry.
    #[error("{profile:?} reads timestamped instants, which this trace does not carry")]
    ProfileNotEvaluated {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A `Finite` or `Lasso` trace handed to a clause under the finite-window
    /// profile, which reads the stamps of a timestamped trace (FR-501 "Entry
    /// through the spine").
    #[error(
        "{profile:?} reads the stamps of a timestamped trace, which this trace does not carry"
    )]
    TraceCarriesNoStamps {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A clause handed to the finite-window evaluator that was not checked
    /// under the timestamped-event finite-window profile (FR-501).
    #[error("the finite-window evaluator reads a clause under the timestamped-event finite-window profile, not {profile:?}")]
    NotFiniteWindowProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// Two positions of equal stamp that take part in an order-sensitive
    /// operator lack comparable order keys; the later position (FSpec
    /// FR-090-AC-4).
    #[error("the positions of equal stamp at {position:?} have no comparable order key")]
    UnorderedTie {
        /// The later of the two positions.
        position: TemporalPosition,
    },
    /// A clause handed to the timed evaluator that was not checked under the
    /// timed profile (FR-234).
    #[error("the timed evaluator reads a clause under the timed profile, not {profile:?}")]
    NotTimedProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
    /// A timed lasso whose loop has no positive total delay: the behaviour
    /// would not be time-divergent (ADR-026 CT-2).
    #[error("a timed lasso's loop has no positive total delay")]
    NonPositiveLoopDelay,
    /// A timed lasso whose loop re-enters its start before the last
    /// represented position's stamp.
    #[error("a timed lasso's loop re-enters its start before the last represented stamp")]
    LoopReentersBeforeLastStamp,
    /// A timed trace whose stamp is negative (FR-231: a stamp is a
    /// non-negative exact rational).
    #[error("the time stamp at {position:?} is negative")]
    NegativeStamp {
        /// The first position with a negative stamp.
        position: TemporalPosition,
    },
    /// A timed trace whose stamp is below its predecessor's (FR-231: stamps
    /// are non-decreasing).
    #[error("the time stamp at {position:?} is below its predecessor's")]
    DecreasingStamp {
        /// The first position whose stamp decreases.
        position: TemporalPosition,
    },
    /// A finite recording whose completeness boundary precedes its last stamp.
    #[error("the timed trace's through stamp precedes its last position")]
    ThroughBeforeLastStamp,
    /// A time-lock stamp before the trace's last position.
    #[error("the time-lock stamp precedes the timed trace's last position")]
    LockBeforeLastStamp,
    /// A time-lock on a lasso, whose time diverges.
    #[error("a timed lasso diverges in time and has no time-lock")]
    LockedLasso,
    /// A position is outside the represented trace (FR-327 "Positions").
    #[error(transparent)]
    Position(#[from] PositionRefusal),
    /// A window aggregate cannot be read on the trace.
    #[error(transparent)]
    Window(#[from] WindowRefusal),
    /// A `holds` condition the clause reads was refused at `at` by its S6a
    /// evaluation (FR-327 "Refused condition"). The refusal itself, which may
    /// be the kernel's `CheckedInvariant`, is kept by the letter that read
    /// the condition; no activation before `at` evaluated false and no atom
    /// before it was undefined.
    #[error("a holds condition was refused at {at:?}")]
    ConditionRefused {
        /// The position of the refused condition.
        at: TemporalPosition,
    },
    /// An authored bound was exceeded at a live position before letter evaluation.
    #[error("a live population exceeded its bound at {at:?}: {refusal:?}")]
    PopulationRefused {
        /// The first affected position.
        at: TemporalPosition,
        /// The original cardinality refusal.
        refusal: filament_exact::Refusal,
    },
    /// A bound or an interruption stopped the construction of a trace, as it
    /// stops an evaluation ([`TemporalOutcome::Incomplete`]): no trace was
    /// built, and the stop is never a verdict.
    #[error("trace construction stopped: {0:?}")]
    Stopped(Box<StopRecord>),
    /// An invariant of the checked clause or the evaluator broke.
    #[error("temporal evaluation broke invariant {0:?}")]
    Fault(InternalFault),
}

impl TemporalRefusal {
    /// The catalog code of this refusal: `invalid_runtime_input`/`invalid-value`
    /// for a malformed trace or position (FR-327, FR-329),
    /// `unsupported_construct`/`expression-form` for a profile or trace shape
    /// the evaluator does not read, and
    /// `runtime_invariant`/`established-invariant-broken` for a fault.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::NativeConstruction(_) => fsl_foundation::diagnostic::ALLOCATION_FAILED,
            // A stop has its own record; this code is only the evaluator's,
            // for a caller that holds no such record.
            Self::Stopped(_) => CatalogCode::new("resource_exhausted", "allocation-failed"),
            Self::EmptyTrace
            | Self::EmptyLoop
            | Self::TraceTooLong
            | Self::TupleArity { .. }
            | Self::NegativeStamp { .. }
            | Self::DecreasingStamp { .. }
            | Self::ThroughBeforeLastStamp
            | Self::LockBeforeLastStamp
            | Self::LockedLasso
            | Self::NonPositiveLoopDelay
            | Self::LoopReentersBeforeLastStamp
            | Self::NotFiniteWindowProfile { .. }
            | Self::TraceCarriesNoStamps { .. }
            | Self::UnorderedTie { .. }
            | Self::Window(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Self::AlignSkipNotLockstep
            | Self::NotProjectionAligned
            | Self::LassoUnderBoundedProfile { .. }
            | Self::ProfileNotEvaluated { .. }
            | Self::NotTimedProfile { .. } => {
                CatalogCode::new("unsupported_construct", "expression-form")
            }
            Self::Position(refusal) => refusal.catalog_code(),
            // The refusal's own record is the letter's; this code is only
            // the evaluator's, for a caller that holds no such record.
            Self::ConditionRefused { .. } => {
                CatalogCode::new("runtime_invariant", "established-invariant-broken")
            }
            Self::PopulationRefused { .. } => {
                CatalogCode::new("cardinality_out_of_bound", "above-maximum")
            }
            Self::Encoding(error) => match error {
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => {
                    filament_semantic_value::catalog::CatalogCoded::catalog_code(limit)
                }
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                    CatalogCode::new("resource_exhausted", "allocation-failed")
                }
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                    CatalogCode::new("invalid_runtime_input", "invalid-value")
                }
            },
            Self::Fault(fault) => fault.catalog_code(),
        }
    }
}

#[cfg(test)]
mod retained_family_tests {
    use super::*;
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_foundation::semantic_incomplete::IncompleteFields;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct OriginalCause(u8);

    impl IncompleteCoded for OriginalCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn occurrence_index(&self) -> Option<usize> {
            Some(usize::from(self.0))
        }
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn shared_family_retains_the_original_source_and_admits_once() {
        let original: Box<dyn IncompleteCoded> = Box::new(OriginalCause(7));
        let original_pointer = std::ptr::from_ref(original.as_ref());
        let cause = crate::semantic_incomplete::snapshot(original);
        let code_pointer = cause.code.as_ptr();
        let bytes = TemporalOutcome::shared_family_bytes();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::try_from(bytes).expect("the fixed initialized allocation fits u64"),
        });
        let outcome = TemporalOutcome::FamilyIncomplete(Box::new(cause))
            .try_share_family(&mut owner)
            .expect("the actual initialized allocation is funded");
        assert_eq!(outcome.category(), Category::Incomplete);
        let TemporalOutcome::FamilyIncompleteShared(cause) = &outcome else {
            panic!("the admitted original cause is retained");
        };
        assert_eq!(cause.code.as_ptr(), code_pointer);
        assert_eq!(cause.code, "incomplete_population");
        assert_eq!(cause.cause, "unclosed-subtypes");
        assert_eq!(cause.occurrence_index, Some(7));
        assert!(matches!(cause.fields, IncompleteFields::Unprojected));
        assert!(cause.value_path.is_none());
        assert!(std::ptr::eq(
            cause
                .source
                .as_deref()
                .expect("the original typed cause remains"),
            original_pointer,
        ));
        let held = Arc::clone(cause);
        let outcome = outcome
            .try_share_family(&mut owner)
            .expect("an existing handle needs no further admission");
        let TemporalOutcome::FamilyIncompleteShared(cause) = outcome else {
            panic!("the existing shared representation is preserved");
        };
        assert!(Arc::ptr_eq(&held, &cause));
        assert_eq!(
            owner.output_bytes(),
            u64::try_from(bytes).expect("small fixed allocation")
        );
        assert_eq!(owner.work_units(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn family_retention_denial_returns_the_original_owned_outcome() {
        let original: Box<dyn IncompleteCoded> = Box::new(OriginalCause(7));
        let original_pointer = std::ptr::from_ref(original.as_ref());
        let cause = crate::semantic_incomplete::snapshot(original);
        let code_pointer = cause.code.as_ptr();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let (outcome, failure) = TemporalOutcome::FamilyIncomplete(Box::new(cause))
            .try_share_family(&mut owner)
            .expect_err("no initialized allocation is admitted");
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested: u64::try_from(TemporalOutcome::shared_family_bytes())
                    .expect("small fixed allocation"),
            }
        );
        let TemporalOutcome::FamilyIncomplete(cause) = outcome else {
            panic!("denial returns the original owned representation");
        };
        assert_eq!(cause.code.as_ptr(), code_pointer);
        assert_eq!(cause.code, "incomplete_population");
        assert_eq!(cause.cause, "unclosed-subtypes");
        assert_eq!(cause.occurrence_index, Some(7));
        assert!(matches!(cause.fields, IncompleteFields::Unprojected));
        assert!(cause.value_path.is_none());
        assert!(std::ptr::eq(
            cause.source.as_deref().expect("original source"),
            original_pointer
        ));
        assert_eq!(owner.work_units(), 0);
        assert_eq!(owner.output_bytes(), 0);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn ordinary_outcomes_move_without_retention_admission() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let holds = TemporalOutcome::Holds
            .try_share_family(&mut owner)
            .expect("an ordinary value needs no shared source");
        assert!(matches!(holds, TemporalOutcome::Holds));
        let pending = TemporalOutcome::Pending
            .try_share_family(&mut owner)
            .expect("the same empty owner still admits an ordinary move");
        assert!(matches!(pending, TemporalOutcome::Pending));
        assert_eq!(owner.work_units(), 0);
        assert_eq!(owner.output_bytes(), 0);
    }
}
