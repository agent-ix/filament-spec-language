// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 "Counterexamples" and FR-128 Inputs (ADR-018 CX-1, CX-2, DL-4,
//! UE-2): a model counterexample, the payload of a
//! `WitnessEnvelope<TemporalCounterexample>`.
//!
//! This is FSpec FR-364's model arm: the finite-prefix safety, deadlock and
//! undefined-evaluation refutations that EN-1's first phase returns, and the
//! lasso a liveness refutation returns from its second phase ([`Lasso`]). A
//! bounded clause's `interval` is not carried yet: no engine in this crate's
//! callers builds one.

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::Rational;
use filament_semantic_value::bound::TemporalInterval;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::{ModelInstance, TimedLetterLocus};
use fsl_eval::simulation::model::{guard_stop, GuardSite, GuardStop, ModelFinding};
use fsl_eval::simulation::protocol::{BlockedThread, ThreadPath, WaitCause};
use fsl_eval::simulation::Location;
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::SubjectTransition;
use fsl_eval::temporal::TemporalPosition;
use fsl_eval::temporal::UndefinedCause;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use crate::witness_payload::FamilyPayload;

pub mod refinement;

/// Concrete selection requested from the owning discovery history. Its
/// identifiers must be checked against that history before issuing an end.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessSelection<State, Edge> {
    /// A concrete root or reached state.
    State(State),
    /// A particular transition occurrence, including duplicate edges.
    Transition(Edge),
    /// The prefix endpoint and the closing edge of a temporal loop.
    Loop {
        /// First state of the repeating segment.
        entry: State,
        /// Last transition, which returns to the entry state.
        closing: Edge,
    },
}

/// A validated endpoint borrowed from a particular live history. The
/// history implementation keeps the local selection type opaque.
pub struct WitnessEnd<'h, H: DiscoveryHistory<T> + ?Sized, T: SubjectTransition = ModelTransition> {
    history: &'h H,
    selection: WitnessSelection<H::State, H::Edge>,
}

impl<'h, H: DiscoveryHistory<T> + ?Sized, T: SubjectTransition> WitnessEnd<'h, H, T> {
    /// The reconstruction implementation receives the validated selection
    /// and its original history together, with no independent receiver.
    pub fn into_parts(self) -> (&'h H, WitnessSelection<H::State, H::Edge>) {
        (self.history, self.selection)
    }

    /// Reconstruct only through the history that validated the selection.
    #[implements("FR-127-AC-22")]
    pub fn reconstruct(self) -> Result<TemporalCounterexample<T>, H::Error> {
        H::reconstruct(self)
    }
}

/// Borrow the selected predecessor history before the discovery owner
/// releases it. The engine supplies its own end identifier so replay base
/// does not depend on a particular graph implementation.
pub trait DiscoveryHistory<T: SubjectTransition = ModelTransition> {
    /// Store-issued state identity.
    type State;
    /// Store-issued transition occurrence.
    type Edge;
    /// Typed history, witness construction or cancellation failure.
    type Error: std::error::Error + Send + Sync + 'static;

    /// Check membership, connectivity and the loop boundary in this history.
    fn validate_end(
        &self,
        selection: &WitnessSelection<Self::State, Self::Edge>,
    ) -> Result<(), Self::Error>;

    /// Pin a validated selection to its issuing history.
    #[implements("FR-127-AC-22")]
    fn select(
        &self,
        selection: WitnessSelection<Self::State, Self::Edge>,
    ) -> Result<WitnessEnd<'_, Self, T>, Self::Error> {
        self.validate_end(&selection)?;
        Ok(WitnessEnd { history: self, selection })
    }

    /// Lift the original root, concrete occurrences, choices, exact keys
    /// and loop boundary into the existing witness representation.
    ///
    /// # Errors
    /// Reject a foreign end, broken chain or unavailable retained row.
    #[implements("FR-127-AC-22")]
    fn reconstruct(end: WitnessEnd<'_, Self, T>) -> Result<TemporalCounterexample<T>, Self::Error>;
}
pub use refinement::{MappingRowRef, ObjectKey, RefinementFailure, StepArgument, StepRejection};

/// One step of a behaviour: the transition identity it took (FR-120's for a
/// model subject, ADR-027 TS-2's for a protocol subject) and its
/// post-state's complete canonical state key, which selects the successor
/// among the post-states of that identity.
#[derive(Debug, Eq, PartialEq)]
pub struct ModelStep<T = ModelTransition> {
    /// The step's transition identity.
    pub transition: T,
    /// The post-state's canonical state key.
    pub post_state: StateKey,
    /// FSpec FR-181's `delay` (FR-236): over a timed subject the exact time
    /// that elapses before the step, 0 under a tick source; `None` over an
    /// untimed subject.
    pub delay: Option<Rational>,
}

/// The expression an undefined evaluation names (FSpec FR-364 `where.locus`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UndefinedLocus {
    /// The quotient of the claim's tentative completed fraction.
    FractionValue,
    /// A `holds` atom of the authored clause.
    Atom(FormulaNodeId),
    /// The `when` condition of the authored clause's guarded `on each`
    /// activation.
    Activation,
    /// The initializer of a capture of the authored clause (FR-337 "Capture
    /// observation"), by the capture's name.
    Capture(String),
    /// A `pre` or `post` clause of an application's contract conjunction,
    /// by its name.
    Contract(String),
    /// The `terminal when` predicate declared for the model, compared by its
    /// selection identity.
    Terminal(fsl_eval::simulation::model::TerminalModel),
    /// The request's state constraint (ADR-021 SC-2), by its clause name.
    Constraint(String),
    /// An invariant item's letter (FR-951): its `invariant` state clause,
    /// by its declared name.
    Invariant(String),
    /// A protocol step's constraint (ADR-027 TS-4), by its node's static
    /// declaration path.
    Protocol(String),
    /// A refinement's mapping row or step-row argument (ADR-020 RE-5).
    Mapping(Box<MappingSite>),
    /// A state predicate of a probabilistic claim's bounded measure,
    /// fraction or long-run fraction (ADR-024 PF-2, PF-6), by its role;
    /// a `holds` atom of a claim's temporal event is an [`Self::Atom`].
    ClaimPredicate(ClaimPredicate),
}

impl From<TimedLetterLocus> for UndefinedLocus {
    fn from(locus: TimedLetterLocus) -> Self {
        match locus {
            TimedLetterLocus::Activation => Self::Activation,
            TimedLetterLocus::Capture(name) => Self::Capture(name),
            TimedLetterLocus::Atom(atom) => Self::Atom(atom),
        }
    }
}

/// Which state predicate of a probabilistic claim's measure an undefined
/// evaluation names (ADR-024 PF-2, PF-6).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ClaimPredicate {
    /// `A`: an `accumulate` or `steps` measure's activation.
    From,
    /// `B`: an `accumulate` or `steps` measure's end.
    Until,
    /// `P`: a fraction's or a long-run fraction's predicate.
    Target,
}

/// The row and object a refinement's undefined mapping names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappingSite {
    /// The row.
    pub row: MappingRowRef,
    /// The concrete object the row was evaluated for, when it is evaluated
    /// for one.
    pub object: Option<ObjectKey>,
}

/// FSpec FR-364's `where` of an undefined evaluation.
#[derive(Debug, Eq, PartialEq)]
pub struct UndefinedSite {
    /// The trace position: the prefix's last position.
    pub position: u64,
    /// The canonical state key of the state at `position`.
    pub state_key: StateKey,
    /// The expression that has no value.
    pub locus: UndefinedLocus,
    /// For an undefined guard only: the transition identity it guards.
    pub transition: Option<ModelTransition>,
    /// Over a timed subject, the position's time stamp and exact clock
    /// valuation (ADR-026 TV-1); `None` over an untimed subject.
    pub time: Option<Box<TimedPoint>>,
}

/// A position's time over a timed subject: its time stamp and the exact
/// value of each present clock place, in the subject's place order.
#[derive(Debug, Eq, PartialEq)]
pub struct TimedPoint {
    /// The time stamp.
    pub stamp: Rational,
    /// The clock valuation.
    pub clocks: Vec<Rational>,
}

/// ADR-018 UE-2: where an evaluation was undefined, and why.
#[derive(Debug, Eq, PartialEq)]
pub struct UndefinedEvaluation {
    /// Where.
    pub site: UndefinedSite,
    /// The undefined value's cause.
    pub cause: UndefinedCause,
}

impl UndefinedEvaluation {
    /// The evaluation of a contract conjunction with no value at the state
    /// `state_key` of `position` (ADR-018 UE-6): its locus is the clause and,
    /// for a precondition, the transition it guards. Every engine builds it
    /// here.
    #[must_use]
    pub fn of_contract(
        position: u64,
        state_key: StateKey,
        contract: fsl_eval::simulation::model::UndefinedContract,
    ) -> Self {
        Self {
            site: UndefinedSite {
                position,
                state_key,
                locus: UndefinedLocus::Contract(contract.clause),
                transition: contract.guard_of,
                time: None,
            },
            cause: contract.cause,
        }
    }
}

/// ADR-025 DR-5: the data race a race-freedom counterexample reports.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Race {
    /// The shared location both accesses touch.
    pub location: Location,
    /// The position of the earlier conflicting access: the position the
    /// trace reaches by the step that made it.
    pub earlier: u64,
    /// The position of the step that completes the race: the prefix's last.
    pub later: u64,
}

/// Which loop-proof obligation the witness refutes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoopProofObligation {
    /// The invariant was false or undefined at a decision.
    Invariant,
    /// The variant failed its decrease or floor check on a back edge.
    Termination,
}

/// Why the loop-proof obligation failed at the witness's final state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoopProofFailure {
    /// The invariant evaluated to false.
    InvariantFalse,
    /// The invariant or variant was undefined.
    Undefined,
    /// The variant was not strictly smaller.
    VariantDidNotDecrease,
    /// The first value of the back edge was below zero.
    VariantBelowFloor,
}

/// The repeat node and failure named by a loop-proof counterexample.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoopProofCounterexample {
    /// The repeat node's checked graph ordinal.
    pub repeat: usize,
    /// The failed obligation.
    pub obligation: LoopProofObligation,
    /// The failure at the final state.
    pub failure: LoopProofFailure,
}

/// What a counterexample refutes (ADR-018 DL-4).
#[derive(Debug, Eq, PartialEq)]
pub enum CounterexampleKind {
    /// An authored clause on which the evaluator returns false.
    Formula,
    /// The deadlock-freedom item: the prefix ends at a deadlocked state.
    Deadlock,
    /// The race-freedom item (FR-224): the prefix ends at the step that
    /// completes a data race.
    Race(Race),
    /// An expression undefined at the prefix's last position.
    UndefinedEvaluation(UndefinedEvaluation),
    /// The time-lock-freedom item (FR-232, ADR-026 TD-1): after the prefix
    /// and [`TemporalCounterexample::final_delay`], the state admits no
    /// time-divergent continuation.
    TimeLock,
    /// FR-730's repeat invariant or termination obligation.
    LoopProof(LoopProofCounterexample),
}

/// The loop of a liveness refutation (ADR-018 CX-1): where the behaviour
/// re-enters, and whether the loop is the terminal stutter step.
///
/// The steps of the lasso are [`TemporalCounterexample::prefix`]: the stem,
/// then the loop. The loop re-enters at the position `entry`, so its steps
/// are the prefix's steps from `entry` on and the last post-state of the
/// prefix is the state at position `entry`. A loop that is the terminal
/// stutter step (ADR-018 SM-4) has no model step: `entry` is the prefix's
/// length, the position of the terminal state, and the marker is set.
///
/// A loop that is the one closure stutter (FSpec FR-364 "Closure stutter")
/// likewise has no model step: `entry` is the prefix's length and
/// [`TemporalCounterexample::closure_stutters`] lists the step.
#[derive(Debug, Eq, PartialEq)]
pub struct Lasso {
    /// The position the loop re-enters, in `0..=prefix.len()`.
    pub entry: usize,
    /// Whether the loop is the one terminal stutter step.
    pub terminal_stutter: bool,
    /// The positive delay of a terminal-stutter loop, when present. A
    /// non-terminal loop leaves this absent.
    pub terminal_stutter_delay: Option<Rational>,
}

/// Where a closure-stutter step stands on FSpec FR-364's wire: the index
/// among the steps of the `prefix` or of the `loop`, closure steps counted.
/// The index is the step's JSON pointer segment, so a refusal names it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepSite {
    /// `/prefix/<index>`.
    Prefix(usize),
    /// `/loop/<index>`.
    Loop(usize),
}

impl StepSite {
    /// The step's JSON pointer.
    pub fn pointer(self) -> String {
        match self {
            Self::Prefix(index) => format!("/prefix/{index}"),
            Self::Loop(index) => format!("/loop/{index}"),
        }
    }
}

/// FSpec FR-364's `closure-stutter` step: the stutter step the stutter
/// closure adds at a state with model successors. It is a synthetic step of
/// the product, not a model operation, so it is not a
/// [`ModelStep`] and a counterexample lists it apart from
/// [`TemporalCounterexample::prefix`], which holds the model steps only.
///
/// The one form a replay executes is the sole loop step of a formula lasso,
/// [`TemporalCounterexample::closure_loop`]: its lasso's `entry` is the
/// prefix's length, so the loop's state is the prefix's last state. Any other
/// listed step is refused before replay, by its site.
#[derive(Debug, Eq, PartialEq)]
pub struct ClosureStutter {
    /// Where the step stands on the wire.
    pub site: StepSite,
    /// The step's recorded post-state key, which replay compares with the
    /// loop entry's.
    pub post_state: StateKey,
    /// A `delay` member the step carries. The step has none, so replay
    /// refuses its presence, zero included.
    pub delay: Option<Rational>,
}

/// A counterexample over a model subject, or over a protocol subject with
/// protocol transition identities (ADR-027 PX-1): a finite prefix, or with
/// a [`Lasso`] the stem and loop of a liveness refutation.
#[derive(Debug, Eq, PartialEq)]
pub struct TemporalCounterexample<T: SubjectTransition = ModelTransition> {
    /// The index of the behaviour's initial state in the subject's ordered
    /// list of initial states.
    pub initial_state: usize,
    /// The prefix's steps, in order.
    pub prefix: Vec<ModelStep<T>>,
    /// The instance the clause's `over` parameter is bound to, named by
    /// population and key (FR-125 Instancing); `None` for the
    /// deadlock-freedom item.
    pub over_binding: Option<ModelInstance>,
    /// The item's fairness set; empty for the deadlock-freedom item. Over a
    /// protocol subject each member carries its target and origin (FR-212).
    pub fairness: Vec<T::Fairness>,
    /// What the counterexample refutes.
    pub kind: CounterexampleKind,
    /// The loop of a liveness refutation; `None` for a finite prefix.
    pub lasso: Option<Lasso>,
    /// For a deadlock over a protocol subject, the waiting threads of the
    /// last state (ADR-027 PD-4); empty otherwise.
    pub blocked: Vec<BlockedThread>,
    /// The failure of a refinement item (ADR-020 RC-1); `None` for every
    /// other item.
    pub refinement: Option<RefinementFailure>,
    /// FSpec FR-417's `final_delay` of a time-lock counterexample (FR-236):
    /// the delay after the last step that reaches the time-locked state;
    /// `None` on every other kind.
    pub final_delay: Option<Rational>,
    /// The `closure-stutter` steps of the behaviour, in wire order (FSpec
    /// FR-364 "Closure stutter"); empty unless the item selects
    /// `stutter_closure`.
    pub closure_stutters: Vec<ClosureStutter>,
}

/// ADR-018 UE-6 and ADR-027 TS-4: the first finding of an expansion that
/// evaluated undefined, in the order the expansion records them: a contract
/// conjunction, with the transition its guard was evaluated for, or a
/// protocol step's constraint, by its node.
pub fn undefined_finding(
    findings: &[ModelFinding],
) -> Option<(UndefinedLocus, Option<ModelTransition>, UndefinedCause)> {
    match guard_stop(findings)? {
        GuardStop::Undefined(GuardSite::Contract(contract)) => Some((
            UndefinedLocus::Contract(contract.clause),
            contract.guard_of,
            contract.cause,
        )),
        GuardStop::Undefined(GuardSite::Protocol { node, cause }) => {
            Some((UndefinedLocus::Protocol(node), None, cause))
        }
        GuardStop::Refused => None,
    }
}

impl<T: SubjectTransition> TemporalCounterexample<T> {
    /// The position of the lasso written without its closure stutters that
    /// the engine's product `position` names (FSpec FR-364 "Named limit:
    /// closure edges in mixed loops"): each dropped closure step that
    /// precedes the position is one position fewer. The sole closure loop is
    /// written, so it drops nothing.
    pub fn written_position(&self, position: u64) -> u64 {
        if self.closure_loop().is_some() {
            return position;
        }
        let in_prefix = self
            .closure_stutters
            .iter()
            .filter(|step| matches!(step.site, StepSite::Prefix(_)))
            .count();
        let loop_start = self
            .lasso
            .as_ref()
            .map_or(0, |lasso| lasso.entry)
            .saturating_add(in_prefix);
        let dropped = self
            .closure_stutters
            .iter()
            .filter(|step| {
                let product_step = match step.site {
                    StepSite::Prefix(index) => index,
                    StepSite::Loop(index) => loop_start.saturating_add(index),
                };
                u64::try_from(product_step).is_ok_and(|step| step < position)
            })
            .count();
        position.saturating_sub(u64::try_from(dropped).unwrap_or(u64::MAX))
    }

    /// The closure-stutter loop the counterexample's lasso is: the one
    /// listed closure step is the sole step of its loop, which re-enters at
    /// the prefix's last state.
    pub fn closure_loop(&self) -> Option<&ClosureStutter> {
        match (self.closure_stutters.as_slice(), self.lasso.as_ref()) {
            ([only], Some(lasso))
                if only.site == StepSite::Loop(0)
                    && !lasso.terminal_stutter
                    && lasso.entry == self.prefix.len() =>
            {
                Some(only)
            }
            _ => None,
        }
    }

    /// The counterexample's length: its number of transitions, stem and loop
    /// together (ADR-018 "Length"). A terminal stutter loop is one transition
    /// (ADR-018 SM-4) that [`Self::prefix`] does not list, and so is each
    /// closure stutter.
    pub fn len(&self) -> usize {
        self.prefix
            .len()
            .saturating_add(self.closure_stutters.len())
            .saturating_add(usize::from(
                self.lasso
                    .as_ref()
                    .is_some_and(|lasso| lasso.terminal_stutter),
            ))
    }

    /// Whether the counterexample has no transition: it ends at an initial
    /// state.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// FSpec FR-364's `trace_position`: the prefix's last position for a
    /// formula and an undefined-evaluation counterexample, `None` for a
    /// deadlock and a time-lock. A formula lasso normally uses its origin
    /// (ADR-018 §6); task-product transitions may identify a decisive miss
    /// within the prefix.
    pub fn trace_position(&self) -> Option<u64> {
        match (&self.kind, self.lasso.as_ref()) {
            (CounterexampleKind::Deadlock | CounterexampleKind::TimeLock, _) => None,
            (CounterexampleKind::Formula, Some(_)) => T::formula_lasso_trace_position(
                &self
                    .prefix
                    .iter()
                    .map(|step| step.transition.clone())
                    .collect::<Vec<_>>(),
            ),
            (
                CounterexampleKind::Formula
                | CounterexampleKind::Race(_)
                | CounterexampleKind::UndefinedEvaluation(_)
                | CounterexampleKind::LoopProof(_),
                None,
            )
            | (
                CounterexampleKind::Race(_)
                | CounterexampleKind::UndefinedEvaluation(_)
                | CounterexampleKind::LoopProof(_),
                Some(_),
            ) => u64::try_from(self.prefix.len()).ok(),
        }
    }
}

impl<T: SubjectTransition> FamilyPayload for &TemporalCounterexample<T> {
    /// A borrowed payload retains its native reader measurement.
    #[implements("FR-070-AC-5", "FR-070-AC-7", "FR-128-AC-14")]
    fn measured_bytes(&self) -> usize {
        <TemporalCounterexample<T> as FamilyPayload>::measured_bytes(*self)
    }
}

impl<T: SubjectTransition> FamilyPayload for TemporalCounterexample<T> {
    /// The inline size plus each step's, each constraint's and each blocked
    /// thread's, its paths and names included. A delay counts only where
    /// it is present, so an untimed counterexample measures what it did
    /// before FR-236 gave steps a `delay` (SR-1598001 FND-003).
    fn measured_bytes(&self) -> usize {
        let delay = std::mem::size_of::<Option<Rational>>();
        let present = |value: &Option<Rational>| value.as_ref().map_or(0, |_| delay);
        std::mem::size_of_val(self)
            .saturating_sub(delay)
            .saturating_add(present(&self.final_delay))
            .saturating_add(self.prefix.iter().fold(0_usize, |bytes, step| {
                bytes.saturating_add(
                    std::mem::size_of::<ModelStep<T>>()
                        .saturating_sub(delay)
                        .saturating_add(present(&step.delay)),
                )
            }))
            .saturating_add(self.closure_stutters.iter().fold(0_usize, |bytes, step| {
                bytes.saturating_add(
                    std::mem::size_of::<ClosureStutter>()
                        .saturating_sub(delay)
                        .saturating_add(present(&step.delay)),
                )
            }))
            .saturating_add(
                self.fairness
                    .len()
                    .saturating_mul(std::mem::size_of::<T::Fairness>()),
            )
            .saturating_add(
                self.blocked
                    .iter()
                    .map(blocked_bytes)
                    .fold(0, usize::saturating_add),
            )
    }
}

/// One step in FSpec FR-364's observed temporal counterexample. The
/// `document` is an admitted snapshot named by its labels; its bytes are
/// supplied by the replay request's byte provision.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedTemporalStep {
    /// The observed snapshot at this trace position.
    pub document: DocumentRef,
}

/// The refutation kind carried by an observed temporal counterexample.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObservedTemporalKind {
    /// A formula evaluated false.
    Formula,
    /// An undefined evaluation, naming the first expression read as
    /// undefined: a `holds` atom, the activation guard or a capture.
    UndefinedEvaluation {
        /// The expression that had no value.
        locus: fsl_eval::temporal::ObservedLocus,
        /// Why that expression had no value.
        cause: UndefinedCause,
    },
}

/// FSpec FR-364's observed arm of the typed temporal-counterexample
/// payload (FR-331). It shares the envelope with the model arm while keeping
/// its distinct trace representation: observed document references, never
/// model states or transitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedTemporalCounterexample {
    /// The finite prefix, in trace-position order.
    pub prefix: Vec<ObservedTemporalStep>,
    /// The leading positions an incremental monitor omitted from its prefix.
    pub omitted_prefix: Option<std::num::NonZeroU64>,
    /// The observed document named by an undefined reading outside the prefix.
    /// This source reference belongs to the reading, independently of the suffix.
    pub omitted_undefined_document: Option<DocumentRef>,
    /// The loop's first represented position, or `None` for a finite trace.
    pub loop_start: Option<u64>,
    /// The checked clause's fairness set, in canonical order.
    pub fairness: Vec<FairnessConstraint>,
    /// The failing operator interval for a formula counterexample.
    pub interval: Option<TemporalInterval>,
    /// What the packet claims the evaluator found.
    pub kind: ObservedTemporalKind,
    /// The position whose value the packet reports.
    pub trace_position: TemporalPosition,
}

/// A clause run's refutation, retaining the trace arm it actually evaluated.
#[derive(Debug, Eq, PartialEq)]
pub enum ClauseRunCounterexample {
    /// A supplied snapshot or record-sample trace.
    Observed(ObservedTemporalCounterexample),
    /// A re-executed and validated model behaviour.
    Model(Box<ModelClauseCounterexample>),
}

impl From<ObservedTemporalCounterexample> for ClauseRunCounterexample {
    fn from(value: ObservedTemporalCounterexample) -> Self {
        Self::Observed(value)
    }
}

/// FSpec FR-364's existing model payload beside the native clause report's
/// actual activation position and interval. No reconstructed state becomes
/// an observed document.
#[derive(Debug, Eq, PartialEq)]
pub struct ModelClauseCounterexample {
    /// The model behaviour already re-executed by the owning replay engine.
    pub behaviour: TemporalCounterexample,
    /// The actual reference bound to the authored clause.
    pub over: filament_exact::ObjectReference,
    /// The last replayed state's key, including for an empty prefix.
    pub terminal_state: StateKey,
    /// The failing activation, independently of the decisive atom position.
    pub trace_position: TemporalPosition,
    /// The first step-bounded operator's interval, under the native contract.
    pub interval: Option<TemporalInterval>,
}

impl FamilyPayload for ObservedTemporalCounterexample {
    fn measured_bytes(&self) -> usize {
        std::mem::size_of_val(self)
            .saturating_add(
                self.prefix
                    .len()
                    .saturating_mul(std::mem::size_of::<ObservedTemporalStep>()),
            )
            .saturating_add(
                self.fairness
                    .len()
                    .saturating_mul(std::mem::size_of::<FairnessConstraint>()),
            )
            .saturating_add(self.prefix.iter().fold(0_usize, |bytes, step| {
                bytes
                    .saturating_add(step.document.authority.len())
                    .saturating_add(step.document.identity.len())
            }))
            .saturating_add(self.fairness.iter().fold(0_usize, |bytes, constraint| {
                bytes.saturating_add(constraint.operation().name().len())
            }))
    }
}

/// One blocked thread's measured size: its inline size, its path, its rest
/// point's node and the paths its wait cause names.
fn blocked_bytes(thread: &BlockedThread) -> usize {
    let cause = match &thread.cause {
        WaitCause::JoinWaiting { threads } | WaitCause::FinishWaiting { threads } => threads
            .iter()
            .map(path_bytes)
            .fold(0, usize::saturating_add),
        WaitCause::Precondition { clause } => clause.len(),
        WaitCause::EmptyQueue { channel }
        | WaitCause::HeadBlocked { channel }
        | WaitCause::FullQueue { channel }
        | WaitCause::Displaced { channel } => channel.len(),
        WaitCause::CheckFalse { node } => node.len(),
        WaitCause::CommitClosed { template } => template.len(),
        WaitCause::NoRoleInstance { role } => role.len(),
        WaitCause::NoPostState | WaitCause::Constraint | WaitCause::Gate => 0,
    };
    std::mem::size_of::<BlockedThread>()
        .saturating_add(path_bytes(&thread.path))
        .saturating_add(thread.rest_point.node.as_ref().map_or(0, String::len))
        .saturating_add(cause)
}

/// A thread path's measured size: its inline size and each step's.
fn path_bytes(path: &ThreadPath) -> usize {
    path.steps
        .iter()
        .fold(std::mem::size_of::<ThreadPath>(), |bytes, step| {
            bytes
                .saturating_add(std::mem::size_of_val(step))
                .saturating_add(step.text_len())
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn payload(closure_stutters: Vec<ClosureStutter>) -> TemporalCounterexample<ModelTransition> {
        TemporalCounterexample {
            initial_state: 0,
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            prefix: Vec::new(),
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters,
        }
    }

    fn step(site: StepSite, delay: Option<Rational>) -> ClosureStutter {
        ClosureStutter {
            site,
            post_state: StateKey::from_canonical_bytes(b"{}".to_vec()),
            delay,
        }
    }

    #[test]
    #[trace("FR-070-AC-5", "FR-070-AC-7", "FR-128-AC-14")]
    fn borrowed_counterexample_keeps_native_storage_and_reader_measurement() {
        let original = payload(vec![
            step(StepSite::Prefix(0), None),
            step(StepSite::Loop(0), None),
        ]);
        let borrowed = &original;
        let observed = <&TemporalCounterexample<ModelTransition> as std::borrow::Borrow<
            TemporalCounterexample<ModelTransition>,
        >>::borrow(&borrowed);
        assert!(std::ptr::eq(observed, &original));
        assert_eq!(
            observed.closure_stutters.as_ptr(),
            original.closure_stutters.as_ptr()
        );
        let owned_bytes = FamilyPayload::measured_bytes(&original);
        let borrowed_bytes = FamilyPayload::measured_bytes(&borrowed);
        assert_eq!(borrowed_bytes, owned_bytes);
        assert!(borrowed_bytes > std::mem::size_of::<&TemporalCounterexample<ModelTransition>>());
    }

    /// FR-128-AC-14: the payload bound counts each listed closure step, and
    /// a `delay` it carries counts as it does on a model step, so a payload
    /// of many closure steps cannot measure as an empty one.
    #[trace("TC-523", "FR-128-AC-14")]
    #[test]
    fn the_measured_size_counts_each_closure_step_and_its_delay() {
        let none = payload(Vec::new()).measured_bytes();
        let one = payload(vec![step(StepSite::Loop(0), None)]).measured_bytes();
        let two = payload(vec![
            step(StepSite::Prefix(0), None),
            step(StepSite::Loop(0), None),
        ])
        .measured_bytes();
        assert!(one > none, "{one} > {none}");
        assert_eq!(two - one, one - none);
        let zero = crate::shared_wire::whole_rational(&filament_exact::Integer::from(0_i64))
            .expect("an integer is a rational");
        let delayed = payload(vec![step(StepSite::Loop(0), Some(zero))]).measured_bytes();
        assert!(delayed > one, "{delayed} > {one}");
    }

    /// The rule `undefined_finding` had before `guard_stop` owned it: the
    /// first finding that is a contract conjunction or a protocol expression
    /// with no value.
    fn first_undefined(
        findings: &[ModelFinding],
    ) -> Option<(UndefinedLocus, Option<ModelTransition>, UndefinedCause)> {
        findings.iter().find_map(|finding| {
            if let Some(contract) = finding.undefined_contract() {
                return Some((
                    UndefinedLocus::Contract(contract.clause),
                    contract.guard_of,
                    contract.cause,
                ));
            }
            finding
                .undefined_protocol_expression()
                .map(|(node, cause)| (UndefinedLocus::Protocol(node), None, cause))
        })
    }

    /// Every permutation of `items`.
    fn permutations<T: Clone>(items: &[T]) -> Vec<Vec<T>> {
        if items.len() <= 1 {
            return vec![items.to_vec()];
        }
        let mut all = Vec::new();
        for at in 0..items.len() {
            let mut rest = items.to_vec();
            let head = rest.remove(at);
            for mut tail in permutations(&rest) {
                tail.insert(0, head.clone());
                all.push(tail);
            }
        }
        all
    }

    /// `undefined_finding` over `guard_stop` equals the earlier rule on every
    /// subset of an undefined guard, an undefined postcondition, a refused
    /// contract, an undefined and a refused protocol finding, in every
    /// permutation. The earlier rule is copied above as the oracle; no
    /// acceptance criterion asserts this equivalence, so the test carries no
    /// tag.
    #[test]
    fn undefined_finding_is_unchanged_over_guard_stop() {
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};
        use std::sync::Arc;
        let transition = ModelTransition::new(
            "\"inc\"".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(1 << 16),
        )
        .expect("canonical identity");
        let division = || ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero);
        let contract = |clause: &str, evaluation: ClauseOutcome, post: bool| {
            ModelFinding::ContractUndetermined {
                transition: transition.clone(),
                candidate: post.then(|| StateKey::from_canonical_bytes(b"{}".to_vec())),
                clause: clause.to_owned(),
                evaluation: SharedClauseOutcome::from_shared(
                    clause.to_owned(),
                    Arc::new(evaluation),
                ),
            }
        };
        let protocol =
            |node: &str, evaluation: ClauseOutcome| ModelFinding::ProtocolExpressionUndetermined {
                node: node.to_owned(),
                evaluation: Arc::new(evaluation),
            };
        let pool = [
            contract("UG", division(), false),
            contract("UP", division(), true),
            contract("R", ClauseOutcome::NotBoolean, false),
            protocol("pu", division()),
            protocol("pr", ClauseOutcome::NotBoolean),
        ];
        let mut compared = 0;
        for mask in 0_u32..(1 << pool.len()) {
            let chosen: Vec<ModelFinding> = (0..pool.len())
                .filter(|at| mask & (1 << at) != 0)
                .map(|at| pool[at].clone())
                .collect();
            let orders = permutations(&chosen);
            for findings in orders {
                assert_eq!(
                    undefined_finding(&findings),
                    first_undefined(&findings),
                    "{findings:?}"
                );
                compared += 1;
            }
        }
        assert!(compared >= 32);
    }
}

/// A bounded copy of a counterexample: every exact value is copied under the
/// caller's value limits and storage, and every list is reserved before it
/// grows. The copy is the payload the caller edits (a recomputed kind or a
/// bound instance) while the original stays as written.
pub mod copy {
    use super::{
        ClosureStutter, CounterexampleKind, Lasso, ModelStep, TemporalCounterexample, TimedPoint,
        UndefinedEvaluation, UndefinedSite,
    };
    use filament_exact::{Bounds, Needed, PhysicalStop, Rational, Stop, StorageBudget};
    use fsl_eval::simulation::SubjectTransition;

    fn reserved<T>(len: usize) -> Result<Vec<T>, Stop> {
        let mut list = Vec::new();
        list.try_reserve_exact(len).map_err(|_| {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::from_size(
                    (len as u128).saturating_mul(std::mem::size_of::<T>() as u128),
                ),
            })
        })?;
        Ok(list)
    }

    fn rational(
        value: Option<&Rational>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Rational>, Stop> {
        value
            .map(|value| value.checked_copy(bounds, storage))
            .transpose()
    }

    fn list<T, U>(
        items: &[T],
        bounds: &Bounds,
        mut copy: impl FnMut(&T) -> Result<U, Stop>,
    ) -> Result<Vec<U>, Stop> {
        let mut copied = reserved(items.len())?;
        for item in items {
            bounds.poll()?;
            copied.push(copy(item)?);
        }
        Ok(copied)
    }

    impl UndefinedEvaluation {
        /// A bounded copy of the evaluation and its site.
        ///
        /// # Errors
        ///
        /// The kernel stop of a value copy or a reservation.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            let time = match self.site.time.as_deref() {
                Some(point) => Some(Box::new(TimedPoint {
                    stamp: point.stamp.checked_copy(bounds, storage)?,
                    clocks: list(&point.clocks, bounds, |clock| {
                        clock.checked_copy(bounds, storage)
                    })?,
                })),
                None => None,
            };
            Ok(Self {
                site: UndefinedSite {
                    position: self.site.position,
                    state_key: self.site.state_key.clone(),
                    locus: self.site.locus.clone(),
                    transition: self.site.transition.clone(),
                    time,
                },
                cause: self.cause.clone(),
            })
        }
    }

    impl CounterexampleKind {
        /// A bounded copy of the kind.
        ///
        /// # Errors
        ///
        /// The kernel stop of a value copy or a reservation.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(match self {
                Self::Formula => Self::Formula,
                Self::Deadlock => Self::Deadlock,
                Self::Race(race) => Self::Race(race.clone()),
                Self::UndefinedEvaluation(undefined) => {
                    Self::UndefinedEvaluation(undefined.copy_within(bounds, storage)?)
                }
                Self::TimeLock => Self::TimeLock,
                Self::LoopProof(proof) => Self::LoopProof(*proof),
            })
        }
    }

    impl Lasso {
        /// A bounded copy of the lasso.
        ///
        /// # Errors
        ///
        /// The kernel stop of the stutter delay's copy.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                entry: self.entry,
                terminal_stutter: self.terminal_stutter,
                terminal_stutter_delay: rational(
                    self.terminal_stutter_delay.as_ref(),
                    bounds,
                    storage,
                )?,
            })
        }
    }

    impl<T: Clone> ModelStep<T> {
        /// A bounded copy of the step.
        ///
        /// # Errors
        ///
        /// The kernel stop of the delay's copy.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                transition: self.transition.clone(),
                post_state: self.post_state.clone(),
                delay: rational(self.delay.as_ref(), bounds, storage)?,
            })
        }
    }

    impl crate::model_check::state_graph::ModelPath {
        /// A bounded copy of the path: its steps are reserved before they are
        /// copied, and each step's delay is copied under `bounds`.
        ///
        /// # Errors
        ///
        /// The kernel stop of a reservation or a delay's copy.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                initial: self.initial,
                steps: list(&self.steps, bounds, |step| {
                    step.copy_within(bounds, storage)
                })?,
            })
        }
    }

    impl crate::model_check::state_graph::ModelLasso {
        /// A bounded copy of the lasso and its path.
        ///
        /// # Errors
        ///
        /// The kernel stop of the path's copy.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                path: self.path.copy_within(bounds, storage)?,
                loop_entry: self.loop_entry,
            })
        }
    }

    impl ClosureStutter {
        /// A bounded copy of the closure stutter.
        ///
        /// # Errors
        ///
        /// The kernel stop of the delay's copy.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                site: self.site,
                post_state: self.post_state.clone(),
                delay: rational(self.delay.as_ref(), bounds, storage)?,
            })
        }
    }

    impl<T: SubjectTransition> TemporalCounterexample<T> {
        /// A bounded copy of the counterexample.
        ///
        /// # Errors
        ///
        /// The kernel stop of a value copy or a reservation.
        pub fn copy_within(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
            Ok(Self {
                initial_state: self.initial_state,
                prefix: list(&self.prefix, bounds, |step| {
                    step.copy_within(bounds, storage)
                })?,
                over_binding: self.over_binding.clone(),
                fairness: list(&self.fairness, bounds, |member| Ok(member.clone()))?,
                kind: self.kind.copy_within(bounds, storage)?,
                lasso: self
                    .lasso
                    .as_ref()
                    .map(|lasso| lasso.copy_within(bounds, storage))
                    .transpose()?,
                blocked: list(&self.blocked, bounds, |thread| Ok(thread.clone()))?,
                refinement: self.refinement.clone(),
                final_delay: rational(self.final_delay.as_ref(), bounds, storage)?,
                closure_stutters: list(&self.closure_stutters, bounds, |step| {
                    step.copy_within(bounds, storage)
                })?,
            })
        }
    }
}
