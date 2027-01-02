// SPDX-License-Identifier: AGPL-3.0-or-later
//! The property-automaton translation (ADR-018 SM-6, IV-3): a checked
//! temporal clause becomes a lazy automaton over the letter of its atoms.
//!
//! A state of the automaton is a [`Config`]: the formulas the next position
//! must satisfy, one counter per interval-operator occurrence (IV-3), the
//! pending shifts of operators with a lower bound, and the memory of every
//! past operator. Reading a letter expands the formulas the next position
//! must satisfy into guarded successors, in the manner of a tableau:
//!
//! - an unbounded `eventually` or `until` either holds its witness now or
//!   promises itself to the next position, and each has an acceptance set of
//!   the states that promise nothing;
//! - an interval operator keeps its counter instead of a promise per pending
//!   next-position step. A counter whose operand is claimed at a position
//!   asserts the operand there, so an operand that holds a temporal operator
//!   is a promise of its own;
//! - a past operator is tracked as memory, never as a promise, which is why a
//!   past operator over a future operator is refused.
//!
//! A bounded formula and an infinite-trace safety formula translate to the
//! automaton of the formula itself, with no acceptance set; its bad-prefix
//! [`Monitor`](crate::certificate::automaton::Monitor) is the deterministic monitor
//! (SM-6). A liveness formula translates to the automaton of its negation.
//!
//! The automaton is lazy (ADR-018 IV-6, FSpec FR-338): a state is numbered
//! when the caller first reaches it through [`PropertyAutomaton::initial`] or
//! [`PropertyAutomaton::successors`], and `max_states` counts the states
//! reached, so an interval of any length costs only the counter values the
//! product visits.

mod boundary;
mod history;

use super::letter::CheckerGuard;
use fsl_eval::automaton::HistoryBuchiState;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::{
    Activation, CheckedFormula, CheckedTemporalClause, FormulaNodeId, TemporalProfile,
};

use crate::certificate::automaton::counters::{
    CountedStep, DeadlineCounter, Expired, ExtentCounter, Violated,
};
use crate::certificate::automaton::dnf::Dnf;
use crate::certificate::automaton::error::AutomatonError;
use crate::certificate::automaton::formula::{
    invariant, lower, AutomatonNodeId, FutureKind, HistoryOperandPlan, Ir, Lowered, Node,
    SourceOccurrence, Window,
};
use crate::certificate::automaton::gba::Transition;
use crate::certificate::automaton::key::SubjectKind;
use crate::certificate::automaton::key_buchi::{BuchiPhase, BuchiState};
use crate::certificate::automaton::key_state::{Configuration, Obligation, Window as KeyWindow};
use crate::certificate::automaton::letter::{Atom, Guard, Letter};
use crate::certificate::automaton::numbering::Numbering;
use crate::certificate::automaton::past::{Memory, Outcome, Past, VirtualRun};
use crate::certificate::automaton::state::StateId;
use filament_exact::{StorageBudget, StorageClass};
use fsl_foundation::eval_storage::LeasedVec;

fn scratch_error(stop: filament_exact::Stop) -> AutomatonError {
    match stop {
        filament_exact::Stop::Physical(stop) => stop.into(),
        _ => invariant("tableau-storage-stop"),
    }
}

/// How the steps of a behaviour count for interval distance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Counting {
    /// Every step counts: a model subject, ADR-018's reading.
    Every,
    /// The steps of a protocol subject count by kind (ADR-027 PB-3): the
    /// letter carries an atom that holds when the step into its position
    /// does not count.
    ByKind,
}

/// Which representation ADR-018 SM-6 gives a property.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AutomatonKind {
    /// A bounded-profile clause (TP-2): the automaton of the clause, whose
    /// bad-prefix monitor is deterministic and finite.
    Bounded,
    /// An infinite-trace safety formula (TP-1, TP-3): the automaton of the
    /// formula, with no acceptance set.
    Safety,
    /// Any other infinite-trace formula (TP-4): the automaton of its
    /// negation, which accepts exactly the behaviours that violate it.
    Liveness,
}

/// A clause translated to a property automaton, and the letter it reads.
///
/// The letter has one atom for each `holds` atom of the clause, in clause-node
/// order; then one for the `when` condition of an `on each` activation, if it
/// has one; then, for a bounded `on each` clause, one that is true at every
/// represented position and false at the positions the profile's false
/// extension adds (its activations stop at the end of the trace).
///
/// The automaton is materialized as the caller reaches states (ADR-018 IV-6):
/// [`initial`](Self::initial) is always state 0, and every other state is
/// numbered by the first [`successors`](Self::successors) call that reaches
/// it. A state number is storage local to this automaton, never a state's
/// identity (ADR-018 section 12).
#[derive(Debug)]
pub(crate) struct PropertyAutomaton {
    kind: AutomatonKind,
    translator: Translator,
    initial: Config,
    /// The unbounded `eventually` and `until` cores, one acceptance set each.
    eventualities: Vec<AutomatonNodeId>,
    reached: Numbering<Config>,
    /// For each reached state, once expanded, its guarded successors.
    expanded: Vec<Option<Vec<(Guard, Config)>>>,
    atoms: Vec<FormulaNodeId>,
    when: Option<Atom>,
    live: Option<Atom>,
    uncounted: Option<Atom>,
}

impl PropertyAutomaton {
    pub(crate) fn bind_resources(
        &mut self,
        cancel: filament_exact::Cancel,
        storage: StorageBudget,
    ) {
        self.translator.cancel = Some(cancel);
        self.translator.scratch = storage;
    }

    /// Export independently reached facts for comparison with an imported
    /// mixed-history product key.
    pub(crate) fn history_state(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<HistoryBuchiState, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        self.translator
            .history_projection
            .as_ref()
            .ok_or_else(|| invariant("mixed-history-state-has-checked-paths"))?
            .reached(&self.translator, config, max_key_bytes)
    }

    /// Every generated state of this exact shape has a satisfying suffix:
    /// an eventuality can discharge its deadline on the next observation,
    /// and an always obligation can keep its atom true through its extent.
    /// No horizon-sized cycle search is needed.
    pub(super) fn bounded_atom_viability(
        &self,
        state: StateId,
    ) -> Result<Option<bool>, AutomatonError> {
        if self.origin_bounded_kind()?.is_none() {
            return Ok(None);
        }
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        if config != &self.initial && !self.is_settled(state)? {
            return Ok(Some(self.bounded_deadline(state)? > 0));
        }
        Ok(Some(true))
    }

    /// Whether the actual lowered root is an origin-activated, step-counted
    /// bounded eventuality or always over one letter atom.
    pub(super) fn origin_bounded_kind(&self) -> Result<Option<super::BoundedKind>, AutomatonError> {
        if self.kind != AutomatonKind::Bounded
            || self.when.is_some()
            || self.live.is_some()
            || self.uncounted.is_some()
            || self.initial.selected.must.len() != 1
        {
            return Ok(None);
        }
        let Some(root) = self.initial.selected.must.first() else {
            return Ok(None);
        };
        Ok(match self.translator.ir.node(*root)? {
            Node::Future {
                kind,
                window: Window::Closed { lower: 0, .. },
                left: None,
                right,
            } if matches!(self.translator.ir.node(right)?, Node::Atom(_)) => match kind {
                FutureKind::Eventually => Some(super::BoundedKind::Eventually),
                FutureKind::Always => Some(super::BoundedKind::Always),
                FutureKind::Until | FutureKind::Release => None,
            },
            _ => None,
        })
    }

    /// The actual pending horizon of a single-interval eventually or always after
    /// reading a position. Only the qualified monitor's checked constructor
    /// calls this projection.
    pub(super) fn bounded_deadline(&self, state: StateId) -> Result<u64, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        if !config.selected.must.is_empty()
            || !config.selected.shifts.is_empty()
            || !config.memory.is_empty()
            || config.selected.counters.len() != 1
        {
            return Err(invariant("qualified-bounded-single-deadline"));
        }
        match config.selected.counters.values().next() {
            Some(Counter::Deadline(counter)) if counter.is_pending() => Ok(counter.remaining()),
            Some(Counter::Extent(counter)) if counter.is_pending() => Ok(counter.remaining()),
            _ => Err(invariant("qualified-bounded-pending-deadline")),
        }
    }
    /// Which representation the property got.
    pub(crate) fn kind(&self) -> AutomatonKind {
        self.kind
    }

    /// Resolve a reached TP-4 engine state to FR-338's structural state.
    /// The returned value is independent of this automaton's run-local
    /// `StateId` and can be encoded under the clause's checked context.
    /// Its obligation and acceptance vectors are in engine order, so only the
    /// key octets are canonical (not equality with `admit`'s decoded state).
    pub(crate) fn buchi_state(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<BuchiState, AutomatonError> {
        if self.kind != AutomatonKind::Liveness {
            return Err(invariant("buchi-key-requires-liveness-automaton"));
        }
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        self.translator
            .buchi_state(config, &self.eventualities, max_key_bytes)
    }

    /// The FR-338 elementary configuration of a reached state: its
    /// obligations, past memory, interval windows and acceptance membership,
    /// independent of this automaton's run-local [`StateId`]. A safety
    /// monitor state is the set of these over its viable members.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `state` was not reached,
    /// [`AutomatonError::KeyEncodingLimit`] when a past memory exceeds
    /// `max_key_bytes`, or [`AutomatonError::Invariant`] when a member has
    /// no source occurrence in the checked formula.
    #[implements("FR-338-AC-7")]
    pub(crate) fn configuration(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<Configuration, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        self.translator
            .configuration(config, &self.eventualities, max_key_bytes)
    }

    /// The `holds` atoms of the clause: atom `i` of the letter is
    /// `atoms()[i]`.
    pub(crate) fn atoms(&self) -> &[FormulaNodeId] {
        &self.atoms
    }

    /// The atom that holds where the activation's `when` condition holds.
    pub(crate) fn when(&self) -> Option<Atom> {
        self.when
    }

    /// The atom that holds at the represented positions of a bounded
    /// `on each` clause.
    pub(crate) fn live(&self) -> Option<Atom> {
        self.live
    }

    /// The atom that holds where the step into the position read does not
    /// count for interval distance (ADR-027 PB-3). Only an automaton from
    /// [`translate_counted`] has it, and only for a clause with an interval
    /// operator; elsewhere every step counts.
    pub(crate) fn uncounted(&self) -> Option<Atom> {
        self.uncounted
    }

    /// The initial state, read before position 0's letter. It is state 0.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::StateLimit`] when the limit admits no state.
    pub(crate) fn initial(&mut self) -> Result<StateId, AutomatonError> {
        Ok(self.reached.intern(self.initial.clone())?.state)
    }

    /// Whether `state` has nothing left to check: no formula the next
    /// position must satisfy, no running counter and no pending shift. No
    /// letter sequence read from a settled state is a bad prefix, so a
    /// bounded formula's monitor accepts for good there.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `state` has not been reached.
    pub(crate) fn is_settled(&self, state: StateId) -> Result<bool, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        Ok(config.selected.is_empty() && config.history.is_empty())
    }

    /// The states reached from `from` by reading `letter`, ascending and
    /// without repeats. Each one is numbered the first time it is reached.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `from` has not been reached;
    /// [`AutomatonError::StateLimit`] when reaching a state would exceed the
    /// limit, which counts the states reached so far.
    pub(crate) fn successors(
        &mut self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<StateId>, AutomatonError> {
        self.expand(from)?;
        let targets: Vec<Config> = self
            .expanded
            .get(from.0)
            .and_then(Option::as_ref)
            .ok_or_else(|| invariant("state-expanded"))?
            .iter()
            .filter(|(guard, _)| guard.checker_admits(letter))
            .map(|(_, config)| config.clone())
            .collect();
        let mut states = Vec::new();
        for target in targets {
            states.push(self.reached.intern(target)?.state);
        }
        states.sort_unstable();
        states.dedup();
        Ok(states)
    }

    /// Lend the checker-derived guards for a concrete live position's demand.
    /// Computing this row never reads producer predicates or imports edges.
    pub(crate) fn demanded_guards(
        &mut self,
        from: StateId,
    ) -> Result<Option<Vec<Guard>>, AutomatonError> {
        if !self.translator.independent_live {
            return Ok(None);
        }
        self.expand(from)?;
        let row = self
            .expanded
            .get(from.0)
            .and_then(Option::as_ref)
            .ok_or_else(|| invariant("state-expanded"))?;
        Ok(Some(row.iter().map(|(guard, _)| *guard).collect()))
    }

    /// Every guarded transition out of `from`, each target numbered the first
    /// time it is reached: the row a caller that reasons over all letters at
    /// once reads, such as the bad-prefix [`Monitor`](crate::certificate::automaton::Monitor)
    /// deciding which states have an infinite run.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `from` has not been reached;
    /// [`AutomatonError::StateLimit`] when reaching a target would exceed the
    /// limit.
    pub(crate) fn transitions(&mut self, from: StateId) -> Result<Vec<Transition>, AutomatonError> {
        self.expand(from)?;
        let row = self
            .expanded
            .get(from.0)
            .and_then(Option::as_ref)
            .ok_or_else(|| invariant("state-expanded"))?
            .clone();
        row.into_iter()
            .map(|(guard, config)| {
                Ok(Transition {
                    guard,
                    target: self.reached.intern(config)?.state,
                })
            })
            .collect()
    }

    /// Whether the reached `state` owes an interval eventuality that only a
    /// counted step can close (ADR-027 PB-3): a pending `eventually` or
    /// `until` deadline, or one still waiting out its lower bound. A state
    /// that owes one and repeats on uncounted steps never discharges it.
    pub(crate) fn owes_eventuality(&self, state: StateId) -> bool {
        let Some(config) = self.reached.key(state) else {
            return false;
        };
        if self.translator.independent_live {
            return std::iter::once(&config.selected)
                .chain(config.history.values())
                .flat_map(|debt| &debt.intervals)
                .any(|interval| {
                    (interval.upper.is_some() || interval.lower != 0)
                        && matches!(
                            self.translator.ir.node(interval.node),
                            Ok(Node::Future { kind, .. }) if kind.is_eventuality()
                        )
                });
        }
        let deadline =
            config.selected.counters.values().any(
                |counter| matches!(counter, Counter::Deadline(counter) if counter.is_pending()),
            );
        deadline
            || config.selected.shifts.keys().any(|core| {
                matches!(
                    self.translator.ir.node(*core),
                    Ok(Node::Future { kind, .. }) if kind.is_eventuality()
                )
            })
    }

    /// The number of acceptance sets: one for each unbounded `eventually`
    /// or `until` of the translated formula. A run accepts when it visits
    /// every set infinitely often; with none it is a safety automaton.
    pub(crate) fn acceptance_set_count(&self) -> usize {
        self.eventualities.len()
    }

    /// Whether the reached `state` belongs to acceptance set `set`: it does
    /// not carry that eventuality's promise.
    pub(crate) fn is_accepting_in(&self, set: usize, state: StateId) -> bool {
        match (self.eventualities.get(set), self.reached.key(state)) {
            (Some(core), Some(config)) if self.translator.independent_live => {
                config.selected.member(*core)
            }
            (Some(core), Some(config)) => !config.selected.must.contains(core),
            _ => false,
        }
    }

    /// Compute the guarded successors of `state` once.
    fn expand(&mut self, state: StateId) -> Result<(), AutomatonError> {
        if self.expanded.get(state.0).is_some_and(Option::is_some) {
            return Ok(());
        }
        let config = self
            .reached
            .key(state)
            .cloned()
            .ok_or(AutomatonError::UnknownState { state })?;
        let row = self.translator.expand(&config)?;
        self.expanded.resize_with(self.reached.len(), || None);
        if let Some(slot) = self.expanded.get_mut(state.0) {
            *slot = Some(row);
        }
        Ok(())
    }
}

#[implements("FR-338-AC-6")]
pub(crate) fn translate(
    clause: &CheckedTemporalClause,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        clause.formula(),
        clause.profile(),
        clause.activation(),
        Selection::Clause,
        Counting::Every,
        max_states,
    )
}

/// Translate `clause` for a protocol subject, whose steps count for interval
/// distance by kind (ADR-027 PB-3) rather than all counting: a clause with an
/// interval operator reads one more atom of the letter,
/// [`PropertyAutomaton::uncounted`], which the caller sets for a step that
/// does not count. A step the automaton reads with that atom false counts,
/// so the terminal stutter step does.
///
/// # Errors
///
/// As [`translate`].
#[implements("FR-338-AC-6")]
pub(crate) fn translate_counted(
    clause: &CheckedTemporalClause,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        clause.formula(),
        clause.profile(),
        clause.activation(),
        Selection::Clause,
        Counting::ByKind,
        max_states,
    )
}

/// Rebuild one activation, without an unguarded `on each` closure.
#[implements("FR-338-AC-27")]
pub(crate) fn translate_per_activation(
    clause: &CheckedTemporalClause,
    by_kind: bool,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        clause.formula(),
        clause.profile(),
        Activation::Origin,
        Selection::Clause,
        if by_kind {
            Counting::ByKind
        } else {
            Counting::Every
        },
        max_states,
    )
}

/// Translate the negation of a hyper clause's `body` to a generalized Büchi
/// automaton, whatever the body's fragment (ADR-023 HC-4): a safety body's
/// violation is a fair accepting cycle through the automaton's rejecting
/// state, so EN-1 decides every body by the one SCC phase. The body is read
/// from the origin of the joint behaviour, which is a lasso, so past
/// operators remember the stationary history before it as `translate` does.
///
/// # Errors
///
/// As [`translate`].
pub(crate) fn translate_negation(
    body: &CheckedFormula,
    profile: TemporalProfile,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        body,
        profile,
        Activation::Origin,
        Selection::Negation,
        Counting::Every,
        max_states,
    )
}

/// Translate a hyper clause's safety `body` to the automaton of the body
/// itself (ADR-023 HC-2): for a body in the safety fragment an infinite word
/// has a run in it exactly when it satisfies the body, so a witness set can
/// follow its states. A body outside the fragment translates to the automaton
/// of its negation, which carries acceptance sets, and
/// [`Monitor::bad_prefix`](crate::certificate::automaton::Monitor::bad_prefix) refuses it.
///
/// # Errors
///
/// As [`translate`].
#[implements("FR-315-AC-5")]
pub(crate) fn translate_body(
    body: &CheckedFormula,
    profile: TemporalProfile,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        body,
        profile,
        Activation::Origin,
        Selection::Clause,
        Counting::Every,
        max_states,
    )
}

/// Which automaton [`translate_formula`] builds.
#[derive(Clone, Copy)]
enum Selection {
    /// The representation ADR-018 SM-6 gives the formula's fragment.
    Clause,
    /// The automaton of the negation, whatever the fragment.
    Negation,
}

fn translate_formula(
    formula: &CheckedFormula,
    profile: TemporalProfile,
    activation: Activation,
    selection: Selection,
    counting: Counting,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    // The timed profile's intervals count time, which a step automaton
    // does not read (FR-234; its claim automata are FR-242's).
    if matches!(
        profile,
        TemporalProfile::TimestampedEventFiniteWindow | TemporalProfile::Timed
    ) {
        return Err(AutomatonError::ProfileNotTranslated { profile });
    }
    build_translation(
        lower(formula, false)?,
        None,
        profile,
        activation,
        selection,
        counting,
        max_states,
    )
}

pub(crate) fn translate_live(
    clause: &CheckedTemporalClause,
    max_states: u64,
    subject: SubjectKind,
) -> Result<PropertyAutomaton, AutomatonError> {
    let history = super::formula::lower_history(clause.formula())?;
    build_translation(
        history.formula,
        Some(history.samples),
        clause.profile(),
        clause.activation(),
        Selection::Negation,
        match subject {
            SubjectKind::Ordinary => Counting::Every,
            SubjectKind::Protocol => Counting::ByKind,
        },
        max_states,
    )
}

fn build_translation(
    lowered: Lowered,
    history_samples: Option<Vec<HistoryOperandPlan>>,
    profile: TemporalProfile,
    activation: Activation,
    selection: Selection,
    counting: Counting,
    max_states: u64,
) -> Result<PropertyAutomaton, AutomatonError> {
    let independent_live = history_samples.is_some();
    let history_samples = history_samples.unwrap_or_default();
    let bounded = profile.is_bounded();
    let Lowered {
        mut ir,
        atoms,
        positive,
        negative,
        positive_occurrences,
        negative_occurrences,
        positive_past_occurrences,
        negative_past_occurrences,
        positive_nested_intervals,
        negative_nested_intervals,
    } = lowered;
    let mut next_atom = atoms.len();
    let mut take_atom = || {
        let atom = Atom::new(next_atom);
        next_atom += 1;
        atom
    };
    let (property, negation, when, live) = match activation {
        Activation::Origin => (positive, negative, None, None),
        Activation::Each { guarded } => {
            let when = if guarded { Some(take_atom()?) } else { None };
            let live = if bounded { Some(take_atom()?) } else { None };
            let mut guard = ir.constant(true);
            for atom in when.into_iter().chain(live) {
                let node = ir.atom(atom);
                guard = ir.and(guard, node)?;
            }
            let outside = ir.not(guard)?;
            let body = ir.or(outside, positive)?;
            let violation = ir.and(guard, negative)?;
            (
                ir.future(FutureKind::Always, Window::From { lower: 0 }, None, body),
                ir.future(
                    FutureKind::Eventually,
                    Window::From { lower: 0 },
                    None,
                    violation,
                ),
                when,
                live,
            )
        }
    };
    let (kind, target) = if matches!(selection, Selection::Negation) {
        (AutomatonKind::Liveness, negation)
    } else if bounded {
        (AutomatonKind::Bounded, property)
    } else if is_safety(&mut ir, property)? {
        (AutomatonKind::Safety, property)
    } else {
        (AutomatonKind::Liveness, negation)
    };
    let target_is_negative = matches!(selection, Selection::Negation)
        || (matches!(selection, Selection::Clause) && !bounded && kind == AutomatonKind::Liveness);
    let activation_root = (kind == AutomatonKind::Liveness
        && matches!(activation, Activation::Each { .. }))
    .then_some(target);
    let mut order = ir.reachable(target)?;
    for sample in &history_samples {
        for signed in [sample.truth.0, sample.truth.1] {
            order.extend(ir.reachable(signed)?);
        }
    }
    if !history_samples.is_empty() {
        order.sort_unstable();
        order.dedup();
    }
    let mut intervals = false;
    for id in &order {
        match ir.node(*id)? {
            Node::Future { window, .. } | Node::Past { window, .. }
                if window != Window::From { lower: 0 } =>
            {
                intervals = true;
            }
            _ => {}
        }
    }
    let uncounted = match counting {
        Counting::ByKind if intervals => Some(Atom::new(next_atom)?),
        Counting::ByKind | Counting::Every => None,
    };
    let (occurrences, dual) = if target_is_negative {
        (negative_occurrences, positive_occurrences)
    } else {
        (positive_occurrences, negative_occurrences)
    };
    let past_occurrences = if target_is_negative {
        negative_past_occurrences
    } else {
        positive_past_occurrences
    };
    let history_projection = independent_live
        .then(|| history::HistoryProjection::prepare(&occurrences, &dual, &past_occurrences))
        .transpose()?;
    let nested_intervals = if independent_live {
        positive_nested_intervals
            .into_iter()
            .chain(negative_nested_intervals)
            .collect()
    } else if target_is_negative {
        negative_nested_intervals
    } else {
        positive_nested_intervals
    };
    let common_intervals = if independent_live {
        let mut boolean = vec![false; ir.len()];
        for &id in &order {
            boolean[id.index()] = match ir.node(id)? {
                Node::Constant(_) | Node::Atom(_) => true,
                Node::Not(operand) => boolean[operand.index()],
                Node::And(left, right) | Node::Or(left, right) => {
                    boolean[left.index()] && boolean[right.index()]
                }
                Node::Past { .. } | Node::Future { .. } => false,
            };
        }
        occurrences
            .iter()
            .chain(&dual)
            .filter_map(|(&id, paths)| {
                let node = ir.node(id).ok()?;
                (ir.core(id) == id
                    && Ir::operands(node)
                        .into_iter()
                        .flatten()
                        .all(|operand| boolean[operand.index()])
                    && paths.iter().any(|source| {
                        matches!(source.window, Some(Window::Closed { lower: 0, .. }))
                    }))
                .then_some(id)
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    let constants = if independent_live {
        live_constants(&ir, &order, matches!(counting, Counting::ByKind))?
    } else {
        Vec::new()
    };
    let translator = Translator {
        ir,
        order,
        uncounted,
        occurrences,
        past_occurrences,
        nested_intervals,
        subject: match counting {
            Counting::Every => SubjectKind::Ordinary,
            Counting::ByKind => SubjectKind::Protocol,
        },
        accept_counted_intervals: kind == AutomatonKind::Liveness && uncounted.is_some(),
        protocol_safety_debts: kind == AutomatonKind::Safety
            && matches!(counting, Counting::ByKind),
        activation_root,
        synthetic_root: (kind == AutomatonKind::Safety
            && matches!(activation, Activation::Each { .. }))
        .then_some(target),
        activation_guarded: match activation {
            Activation::Origin => None,
            Activation::Each { guarded } => Some(guarded),
        },
        history_samples,
        history_projection,
        independent_live,
        common_intervals,
        constants,
        scratch: StorageBudget::new(StorageClass::Builder, u64::MAX),
        cancel: None,
    };
    let eventualities: Vec<AutomatonNodeId> = translator.eventualities()?.into_iter().collect();
    let initial = translator.initial(target)?;
    Ok(PropertyAutomaton {
        kind,
        translator,
        initial,
        eventualities,
        reached: Numbering::new(max_states),
        expanded: Vec::new(),
        atoms,
        when,
        live,
        uncounted,
    })
}

/// Whether the negation normal form of `root` has no unbounded `eventually`
/// or `until` (ADR-014 A-4 as amended by ADR-018 IV-4: `eventually[a,*]` and
/// `until[a,*]` are outside the safety fragment).
fn is_safety(ir: &mut Ir, root: AutomatonNodeId) -> Result<bool, AutomatonError> {
    for id in ir.reachable(root)? {
        if let Node::Future {
            kind,
            window: Window::From { .. },
            ..
        } = ir.node(id)?
        {
            if kind.is_eventuality() {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// One counter of a closed interval operator with lower bound 0 (IV-3).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Counter {
    /// `eventually[0,b]` and `until[0,b]`: the earliest open deadline.
    Deadline(DeadlineCounter),
    /// `always[0,b]` and `release[0,b]`: the furthest required position.
    Extent(ExtentCounter),
}

impl Counter {
    fn is_pending(self) -> bool {
        match self {
            Self::Deadline(counter) => counter.is_pending(),
            Self::Extent(counter) => counter.is_pending(),
        }
    }
}

/// An automaton state.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Config {
    /// Obligations of the selected checked assertion.
    selected: Next,
    /// The memory of every past operator.
    memory: BTreeMap<AutomatonNodeId, Memory>,
    /// Signed debt retained for each recurrence operand, independent of the
    /// selected assertion's activation phase.
    history: BTreeMap<(AutomatonNodeId, u64), Next>,
    before_origin: bool,
}

/// What the next position inherits from the branch that read this one.
#[derive(Clone, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
struct Next {
    must: BTreeSet<AutomatonNodeId>,
    counters: BTreeMap<AutomatonNodeId, Counter>,
    shifts: BTreeMap<AutomatonNodeId, BTreeSet<u64>>,
    intervals: BTreeSet<PendingInterval>,
    discharged: BTreeSet<AutomatonNodeId>,
}

impl Next {
    fn carries(&self, id: AutomatonNodeId) -> bool {
        self.must.contains(&id)
            || self.counters.contains_key(&id)
            || self.shifts.contains_key(&id)
            || self.intervals.iter().any(|window| window.node == id)
    }

    fn member(&self, id: AutomatonNodeId) -> bool {
        !self.carries(id) || self.discharged.contains(&id)
    }

    fn is_empty(&self) -> bool {
        self.must.is_empty()
            && self.counters.is_empty()
            && self.shifts.is_empty()
            && self.intervals.is_empty()
    }
}

/// Inclusive future window measured from the most recently read position.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct PendingInterval {
    node: AutomatonNodeId,
    lower: u64,
    upper: Option<u64>,
}

#[derive(Clone, Copy, Debug)]
enum Task {
    /// The node must hold at this position.
    Assert(AutomatonNodeId),
    /// The lower-bound-0 operator starts at this position.
    Activate(AutomatonNodeId),
    /// One independent remaining window whose current position is known.
    Interval(PendingInterval),
}

/// One way of satisfying what this position must satisfy.
#[derive(Clone, Debug)]
struct Branch {
    /// Whether the step into the position read counts for interval
    /// distance.
    counted: bool,
    /// The letters of this branch.
    cube: Guard,
    todo: Vec<Task>,
    asserted: BTreeSet<AutomatonNodeId>,
    activated: BTreeSet<AutomatonNodeId>,
    /// The interval operators that start here.
    opens: BTreeSet<AutomatonNodeId>,
    /// The counters already stepped.
    handled: BTreeSet<AutomatonNodeId>,
    visited_intervals: BTreeSet<PendingInterval>,
    next: Next,
}

enum Progress {
    /// Everything this position must satisfy is decided.
    Finished(Branch),
    /// The branches that replace this one; none when it contradicts itself.
    Continue(Vec<Branch>),
}

/// The truth of every state formula at one position, given the memory.
struct Truths {
    conditions: Vec<Dnf>,
    outcomes: Vec<(AutomatonNodeId, Vec<Outcome>)>,
}

/// The signed obligation that justifies a sampled operand at this position.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct SampleAssertion {
    recurrence: AutomatonNodeId,
    operand: u64,
    signed: AutomatonNodeId,
}

#[derive(Default)]
struct SampleChoice {
    truths: BTreeMap<AutomatonNodeId, bool>,
    assertions: BTreeSet<SampleAssertion>,
}

impl SampleChoice {
    /// Evaluate both completions, making repeated requests for the same
    /// signed subtree agree within a position. Keep each owning assertion.
    fn enumerate<'a>(samples: &'a [&'a HistoryOperandPlan]) -> impl Iterator<Item = Self> + 'a {
        let mut pending = vec![(0, Self::default())];
        std::iter::from_fn(move || {
            while let Some((index, choice)) = pending.pop() {
                let Some(sample) = samples.get(index) else {
                    return Some(choice);
                };
                let (positive, negative) = sample.truth;
                // A stack visits false before true.
                for holds in [true, false] {
                    if choice
                        .truths
                        .get(&positive)
                        .is_some_and(|&truth| truth != holds)
                        || choice
                            .truths
                            .get(&negative)
                            .is_some_and(|&truth| truth == holds)
                    {
                        continue;
                    }
                    let mut truths = choice.truths.clone();
                    truths.insert(positive, holds);
                    truths.insert(negative, !holds);
                    let mut assertions = choice.assertions.clone();
                    assertions.insert(SampleAssertion {
                        recurrence: sample.recurrence,
                        operand: sample.operand,
                        signed: if holds { positive } else { negative },
                    });
                    pending.push((index + 1, Self { truths, assertions }));
                }
            }
            None
        })
    }
}

impl Truths {
    fn of(&self, id: AutomatonNodeId) -> Result<&Dnf, AutomatonError> {
        self.conditions
            .get(id.index())
            .ok_or_else(|| invariant("truth-in-arena"))
    }
}

#[derive(Debug)]
struct Translator {
    ir: Ir,
    /// The nodes the target reaches, in ascending order.
    order: Vec<AutomatonNodeId>,
    /// The letter atom that holds where the step into the position read
    /// does not count; none when every step counts or no interval operator
    /// measures distance.
    uncounted: Option<Atom>,
    /// Checked-formula occurrence paths for selected NNF nodes.
    occurrences: BTreeMap<AutomatonNodeId, Vec<SourceOccurrence>>,
    past_occurrences: BTreeMap<
        AutomatonNodeId,
        Vec<(
            Vec<u64>,
            crate::certificate::automaton::key_state::PastOperator,
        )>,
    >,
    nested_intervals: BTreeSet<AutomatonNodeId>,
    subject: SubjectKind,
    /// FR-338's protocol non-progress acceptance applies to liveness
    /// translations; safety monitors keep finite interval debt in counters.
    accept_counted_intervals: bool,
    /// A safety monitor over a protocol subject: its key carries the finite
    /// `F`/`U` acceptance membership FR-338 gives that subject.
    protocol_safety_debts: bool,
    /// The synthetic outer eventuality selecting an `on each` TP-4
    /// activation, if present.
    activation_root: Option<AutomatonNodeId>,
    activation_guarded: Option<bool>,
    /// The synthetic outer `always` an `on each` safety clause is wrapped in
    /// (guard-or-body at every position). It stands for no source
    /// occurrence, so a configuration key projects it away: the obligations
    /// that remain are the clause body's own.
    synthetic_root: Option<AutomatonNodeId>,
    history_samples: Vec<HistoryOperandPlan>,
    history_projection: Option<history::HistoryProjection>,
    independent_live: bool,
    common_intervals: BTreeSet<AutomatonNodeId>,
    constants: Vec<Option<bool>>,
    scratch: StorageBudget,
    cancel: Option<filament_exact::Cancel>,
}

/// Checked constants that do not depend on a model letter or a time step.
fn live_constants(
    ir: &Ir,
    order: &[AutomatonNodeId],
    counted: bool,
) -> Result<Vec<Option<bool>>, AutomatonError> {
    let mut constants = vec![None; ir.len()];
    for &id in order {
        let value = |child: AutomatonNodeId| constants[child.index()];
        constants[id.index()] = match ir.node(id)? {
            Node::Constant(value) => Some(value),
            Node::Atom(_) | Node::Past { .. } => None,
            Node::Not(inner) => value(inner).map(|value: bool| !value),
            Node::And(left, right) => value(left)
                .zip(value(right))
                .map(|(left, right)| left && right),
            Node::Or(left, right) => value(left)
                .zip(value(right))
                .map(|(left, right)| left || right),
            Node::Future {
                kind,
                window,
                left,
                right,
            } => value(right).filter(|&witness| match kind {
                FutureKind::Eventually => !witness || window.lower() == 0 || !counted,
                FutureKind::Always => witness || window.lower() == 0 || !counted,
                FutureKind::Until | FutureKind::Release => {
                    left.and_then(value).is_some()
                        && (window.lower() == 0 || witness != kind.is_eventuality())
                }
            }),
        };
    }
    Ok(constants)
}

impl Translator {
    fn poll_live(&self) -> Result<(), AutomatonError> {
        if let Some(cancel) = &self.cancel {
            cancel.poll();
            if let Some(cause) = cancel.cause() {
                return Err(AutomatonError::Cancelled(cause));
            }
        }
        Ok(())
    }

    fn live_rows<T>(&self) -> Result<LeasedVec<T>, AutomatonError> {
        LeasedVec::on_budget(&self.scratch).map_err(scratch_error)
    }

    fn past(&self, kind: super::formula::PastKind, window: Window) -> Past {
        let past = Past::new(kind, window, self.subject);
        if self.independent_live {
            past.elementary()
        } else {
            past
        }
    }

    /// Project a reached engine configuration to FR-338's TP-4 branch.
    fn buchi_state(
        &self,
        config: &Config,
        eventualities: &[AutomatonNodeId],
        max_key_bytes: u64,
    ) -> Result<BuchiState, AutomatonError> {
        let branch = self.configuration(config, eventualities, max_key_bytes)?;
        let waiting = self
            .activation_root
            .is_some_and(|root| config.selected.carries(root));
        match self.activation_root {
            Some(_) => {
                let phase = if waiting {
                    BuchiPhase::Waiting
                } else {
                    BuchiPhase::Active
                };
                // The guarded/unguarded form is the clause's own activation,
                // recorded in `activation_guarded` when the translator is built.
                if self.activation_guarded == Some(true) {
                    Ok(BuchiState::Guarded(phase, branch))
                } else {
                    Ok(BuchiState::Each(phase, branch))
                }
            }
            None => Ok(BuchiState::Elementary(branch)),
        }
    }

    /// Project a reached engine configuration to FR-338's elementary
    /// configuration `[obligations, past, windows, acceptance]`.
    #[implements("FR-338-AC-7")]
    fn configuration(
        &self,
        config: &Config,
        eventualities: &[AutomatonNodeId],
        max_key_bytes: u64,
    ) -> Result<Configuration, AutomatonError> {
        let mut branch = Configuration::default();
        self.project_debts(&config.selected, &self.occurrences, &mut branch)?;
        self.project_memory(&config.memory, max_key_bytes, &mut branch)?;

        for eventuality in eventualities {
            if Some(*eventuality) == self.activation_root || !config.selected.member(*eventuality) {
                continue;
            }
            let occurrences = self
                .occurrences
                .get(eventuality)
                .ok_or_else(|| invariant("state-acceptance-has-source-occurrence"))?;
            branch
                .acceptance
                .extend(occurrences.iter().map(|source| source.key.clone()));
        }

        // The protocol safety monitor keeps its finite F/U debt in counters
        // and records membership even though it owns no Büchi set.
        if self.protocol_safety_debts {
            let mut finite = BTreeSet::new();
            for id in &self.order {
                if let Node::Future { kind, window, .. } = self.ir.node(*id)? {
                    if kind.is_eventuality() && !matches!(window, Window::From { .. }) {
                        finite.insert(self.ir.core(*id));
                    }
                }
            }
            for core in finite {
                if config.selected.carries(core) {
                    continue;
                }
                let occurrences = self
                    .occurrences
                    .get(&core)
                    .ok_or_else(|| invariant("state-acceptance-has-source-occurrence"))?;
                branch
                    .acceptance
                    .extend(occurrences.iter().map(|source| source.key.clone()));
            }
        }
        Ok(branch)
    }

    fn project_debts(
        &self,
        debts: &Next,
        aliases: &BTreeMap<AutomatonNodeId, Vec<SourceOccurrence>>,
        branch: &mut Configuration,
    ) -> Result<(), AutomatonError> {
        for node in &debts.must {
            if Some(*node) == self.activation_root || Some(*node) == self.synthetic_root {
                continue;
            }
            let occurrences = aliases
                .get(node)
                .ok_or_else(|| invariant("state-obligation-has-source-occurrence"))?;
            branch.obligations.extend(
                occurrences
                    .iter()
                    .map(|source| Obligation::Current(source.key.clone())),
            );
        }

        for (node, counter) in &debts.counters {
            let occurrences = aliases
                .get(node)
                .ok_or_else(|| invariant("state-window-has-source-occurrence"))?;
            match counter {
                Counter::Deadline(counter) if counter.is_pending() => {
                    branch
                        .windows
                        .extend(occurrences.iter().cloned().map(|occurrence| {
                            if self.nested_intervals.contains(node)
                                || occurrence.window.is_some_and(|window| window.lower() > 0)
                            {
                                KeyWindow::Offsets(occurrence.key, vec![(0, counter.remaining())])
                            } else {
                                KeyWindow::Deadline(occurrence.key, counter.remaining())
                            }
                        }));
                }
                Counter::Extent(counter) if counter.is_pending() => {
                    branch
                        .windows
                        .extend(occurrences.iter().cloned().map(|occurrence| {
                            if self.nested_intervals.contains(node)
                                || occurrence.window.is_some_and(|window| window.lower() > 0)
                            {
                                KeyWindow::Offsets(occurrence.key, vec![(0, counter.remaining())])
                            } else {
                                KeyWindow::Extent(occurrence.key, counter.remaining())
                            }
                        }));
                }
                Counter::Deadline(_) | Counter::Extent(_) => {}
            }
        }

        for (node, remaining) in &debts.shifts {
            let occurrences = aliases
                .get(node)
                .ok_or_else(|| invariant("state-shift-has-source-occurrence"))?;
            for offset in remaining {
                for occurrence in occurrences {
                    let window = match occurrence.window {
                        Some(Window::Closed { lower: 0, .. }) => continue,
                        Some(Window::Closed { lower, upper }) => {
                            // Engine shifts count positions before the next letter;
                            // certificate offsets are measured from the last one.
                            let remaining_lower = offset
                                .checked_add(1)
                                .ok_or_else(|| invariant("finite-shift-fits-authored-window"))?;
                            let remaining_upper = upper
                                .checked_sub(lower)
                                .and_then(|width| remaining_lower.checked_add(width))
                                .ok_or_else(|| invariant("finite-shift-fits-authored-window"))?;
                            KeyWindow::Offsets(
                                occurrence.key.clone(),
                                vec![(remaining_lower, remaining_upper)],
                            )
                        }
                        Some(Window::From { .. }) | None => {
                            KeyWindow::Shift(occurrence.key.clone(), *offset)
                        }
                    };
                    branch.windows.push(window);
                }
            }
        }
        for interval in &debts.intervals {
            if Some(interval.node) == self.activation_root {
                continue;
            }
            let occurrences = aliases
                .get(&interval.node)
                .ok_or_else(|| invariant("state-interval-has-source-occurrence"))?;
            let Node::Future { kind, .. } = self.ir.node(interval.node)? else {
                return Err(invariant("state-interval-names-future-operator"));
            };
            for source in occurrences {
                let occurrence = source.key.clone();
                let window = match interval.upper {
                    None if interval.lower == 0 => {
                        branch.obligations.push(Obligation::Current(occurrence));
                        continue;
                    }
                    None => KeyWindow::Shift(occurrence, interval.lower),
                    Some(upper) if self.common_intervals.contains(&interval.node) => {
                        if kind.is_eventuality() {
                            KeyWindow::Deadline(occurrence, upper)
                        } else {
                            KeyWindow::Extent(occurrence, upper)
                        }
                    }
                    Some(upper) => KeyWindow::Offsets(occurrence, vec![(interval.lower, upper)]),
                };
                branch.windows.push(window);
            }
        }
        Ok(())
    }

    fn project_memory(
        &self,
        memory: &BTreeMap<AutomatonNodeId, Memory>,
        max_key_bytes: u64,
        branch: &mut Configuration,
    ) -> Result<(), AutomatonError> {
        for (node, memory) in memory {
            let occurrences = self
                .past_occurrences
                .get(node)
                .ok_or_else(|| invariant("state-past-has-source-occurrence"))?;
            let Node::Past { kind, window, .. } = self.ir.node(*node)? else {
                return Err(invariant("state-past-node"));
            };
            let past = self.past(kind, window);
            branch.past.extend(
                occurrences
                    .iter()
                    .map(|(path, operator)| {
                        past.key_memory(memory, path, *operator, self.subject, max_key_bytes)
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }

        Ok(())
    }

    /// The unbounded `eventually` and `until` cores: what a state may carry
    /// forever without the run being accepted.
    fn eventualities(&self) -> Result<BTreeSet<AutomatonNodeId>, AutomatonError> {
        let mut cores = BTreeSet::new();
        for id in &self.order {
            if let Node::Future { kind, window, .. } = self.ir.node(*id)? {
                if kind.is_eventuality()
                    && (matches!(window, Window::From { .. })
                        || (self.accept_counted_intervals && self.uncounted.is_some()))
                {
                    cores.insert(self.ir.core(*id));
                }
            }
        }
        Ok(cores)
    }

    /// The state before position 0: `root` must hold there. Closed past
    /// intervals remember the stationary false extension (FSpec FR-092),
    /// while an unbounded past operator starts with the empty trace history.
    fn initial(&self, root: AutomatonNodeId) -> Result<Config, AutomatonError> {
        let mut values = vec![false; self.ir.len()];
        let mut memory = BTreeMap::new();
        for id in &self.order {
            if self.ir.has_future(*id) {
                continue;
            }
            let value_of =
                |operand: AutomatonNodeId| values.get(operand.index()).copied().unwrap_or(false);
            let value = match self.ir.node(*id)? {
                Node::Constant(value) => value,
                Node::Atom(_) => false,
                Node::Not(operand) => !value_of(operand),
                Node::And(left, right) => value_of(left) && value_of(right),
                Node::Or(left, right) => value_of(left) || value_of(right),
                Node::Past {
                    kind,
                    window,
                    left,
                    right,
                    ..
                } => {
                    let witness = value_of(right);
                    let guard = left.is_some_and(value_of);
                    let past = self.past(kind, window);
                    match window {
                        Window::From { .. } => {
                            memory.insert(*id, past.empty());
                            false
                        }
                        Window::Closed { upper, .. } => {
                            let seeded = if self.independent_live {
                                let run = VirtualRun {
                                    youngest: 1,
                                    oldest: upper,
                                    guard,
                                    witness,
                                };
                                let runs = if upper == 0 {
                                    &[][..]
                                } else {
                                    std::slice::from_ref(&run)
                                };
                                past.seed_closed(runs)
                            } else {
                                past.stationary(guard, witness)
                            };
                            memory.insert(*id, seeded);
                            witness
                        }
                    }
                }
                Node::Future { .. } => return Err(invariant("state-formula-has-no-future")),
            };
            if let Some(slot) = values.get_mut(id.index()) {
                *slot = value;
            }
        }
        Ok(Config {
            selected: Next {
                must: BTreeSet::from([root]),
                ..Next::default()
            },
            memory,
            history: BTreeMap::new(),
            before_origin: self.independent_live,
        })
    }

    /// Every transition out of `config`: the guard on the letter read at the
    /// next position and the state it leads to. A clause whose interval
    /// operators measure counted distance (ADR-027 PB-3) reads the step into
    /// the position as well, and keeps one transition for both readings
    /// where they agree.
    fn expand(&self, config: &Config) -> Result<Vec<(Guard, Config)>, AutomatonError> {
        let counted = self.transitions(config, true)?;
        let Some(uncounted) = self.uncounted else {
            return Ok(counted);
        };
        let held = self.transitions(config, false)?;
        if held == counted {
            return Ok(counted);
        }
        Ok(counted
            .into_iter()
            .map(|(guard, next)| (guard.checker_forbidding(uncounted), next))
            .chain(
                held.into_iter()
                    .map(|(guard, next)| (guard.checker_requiring(uncounted), next)),
            )
            .filter(|(guard, _)| guard.checker_is_satisfiable())
            .collect())
    }

    /// The transitions out of `config` when the step into the position read
    /// `counted` or not.
    fn transitions(
        &self,
        config: &Config,
        counted: bool,
    ) -> Result<Vec<(Guard, Config)>, AutomatonError> {
        if !self.independent_live {
            return self
                .expand_sample(config, counted, SampleChoice::default())
                .map(LeasedVec::into_vec);
        }
        let samples: Vec<_> = self
            .history_samples
            .iter()
            .filter(|plan| self.ir.has_future(plan.truth.0))
            .collect();
        let mut seeds = if config.before_origin {
            boundary::virtual_seeds(self, config)?
        } else {
            let mut seeds = self.live_rows()?;
            seeds.push(config.clone()).map_err(scratch_error)?;
            seeds
        };
        let mut transitions = self.live_rows()?;
        for seed in seeds.drain() {
            for sample in SampleChoice::enumerate(&samples) {
                self.poll_live()?;
                let mut row = self.expand_sample(&seed, counted, sample)?;
                for transition in row.drain() {
                    transitions.push(transition).map_err(scratch_error)?;
                }
            }
        }
        Ok(transitions.into_vec())
    }

    /// Reconstruct a completed historical reading and check each of its
    /// signed obligations at the same anchor. Retain the resulting debts by
    /// owner independently of which history samples the memory still holds.
    fn expand_sample(
        &self,
        config: &Config,
        counted: bool,
        sample: SampleChoice,
    ) -> Result<LeasedVec<(Guard, Config)>, AutomatonError> {
        let truths = self.truths(&config.memory, counted, &sample.truths)?;
        let memories = Self::memories(&truths);
        let mut inherited = config.history.clone();
        for assertion in sample.assertions {
            inherited
                .entry((assertion.recurrence, assertion.operand))
                .or_default()
                .must
                .insert(assertion.signed);
        }
        let mut histories = self.live_rows()?;
        histories
            .push((Guard::checker_always(), BTreeMap::new()))
            .map_err(scratch_error)?;
        for (owner, debt) in inherited {
            let successors = self.branches(&debt, &truths, counted)?;
            let mut extended = self.live_rows()?;
            for (guard, history) in histories.drain() {
                for (successor_guard, successor) in &successors {
                    self.poll_live()?;
                    let joined = guard.checker_conjoined(*successor_guard);
                    if !joined.checker_is_satisfiable() {
                        continue;
                    }
                    let mut history = history.clone();
                    if !successor.is_empty() {
                        history.insert(owner, successor.clone());
                    }
                    extended.push((joined, history)).map_err(scratch_error)?;
                }
            }
            histories = extended;
        }
        let mut transitions = self.live_rows()?;
        for (cube, next) in self.branches(&config.selected, &truths, counted)? {
            for (memory_cube, memory) in &memories {
                let guard = cube.checker_conjoined(*memory_cube);
                if !guard.checker_is_satisfiable() {
                    continue;
                }
                for (sample_guard, history) in histories.as_slice() {
                    self.poll_live()?;
                    let guard = guard.checker_conjoined(*sample_guard);
                    if guard.checker_is_satisfiable() {
                        transitions
                            .push((
                                guard,
                                Config {
                                    selected: next.clone(),
                                    memory: memory.clone(),
                                    history: history.clone(),
                                    before_origin: false,
                                },
                            ))
                            .map_err(scratch_error)?;
                    }
                }
            }
        }
        Ok(transitions)
    }

    /// The condition under which each state formula holds at the position
    /// read, from the memory of the positions before it, when the step into
    /// it `counted` or not.
    fn truths(
        &self,
        memory: &BTreeMap<AutomatonNodeId, Memory>,
        counted: bool,
        samples: &BTreeMap<AutomatonNodeId, bool>,
    ) -> Result<Truths, AutomatonError> {
        let mut truths = Truths {
            conditions: vec![Dnf::never(); self.ir.len()],
            outcomes: Vec::new(),
        };
        for id in &self.order {
            if self.ir.has_future(*id) {
                if let Some(&value) = samples.get(id) {
                    truths.conditions[id.index()] =
                        if value { Dnf::always() } else { Dnf::never() };
                }
                continue;
            }
            let value = match self.ir.node(*id)? {
                Node::Constant(true) => Dnf::always(),
                Node::Constant(false) => Dnf::never(),
                Node::Atom(atom) => Dnf::atom(atom),
                Node::Not(operand) => truths.of(operand)?.negate(),
                Node::And(left, right) => truths.of(left)?.and(truths.of(right)?),
                Node::Or(left, right) => truths.of(left)?.or(truths.of(right)?),
                Node::Past {
                    kind,
                    window,
                    left,
                    right,
                } => {
                    let remembered = memory
                        .get(id)
                        .ok_or_else(|| invariant("past-operator-remembered"))?;
                    let guard = left.map(|left| truths.of(left)).transpose()?;
                    let cases = self.past(kind, window).outcomes(
                        remembered,
                        guard,
                        truths.of(right)?,
                        counted,
                    );
                    let holding = cases
                        .iter()
                        .filter(|case| case.holds)
                        .fold(Dnf::never(), |holding, case| holding.or(&case.condition));
                    truths.outcomes.push((*id, cases));
                    holding
                }
                Node::Future { .. } => return Err(invariant("state-formula-has-no-future")),
            };
            if let Some(slot) = truths.conditions.get_mut(id.index()) {
                *slot = value;
            }
        }
        Ok(truths)
    }

    /// The memory every past operator has after the position read, with the
    /// letters that lead to it: each operator's cases, combined.
    fn memories(truths: &Truths) -> Vec<(Guard, BTreeMap<AutomatonNodeId, Memory>)> {
        let mut combined = vec![(Guard::checker_always(), BTreeMap::new())];
        for (id, cases) in &truths.outcomes {
            let mut extended = Vec::new();
            for (cube, memory) in &combined {
                for case in cases {
                    for guard in case.condition.guards() {
                        let joined = cube.checker_conjoined(*guard);
                        if joined.checker_is_satisfiable() {
                            let mut memory = memory.clone();
                            memory.insert(*id, case.next.clone());
                            extended.push((joined, memory));
                        }
                    }
                }
            }
            combined = extended;
        }
        combined
    }

    /// Every way the next position's obligations can be met at the position
    /// read, with what the position after it inherits.
    fn branches(
        &self,
        config: &Next,
        truths: &Truths,
        counted: bool,
    ) -> Result<Vec<(Guard, Next)>, AutomatonError> {
        let mut start = Branch {
            counted,
            cube: Guard::checker_always(),
            todo: config.must.iter().map(|id| Task::Assert(*id)).collect(),
            asserted: BTreeSet::new(),
            activated: BTreeSet::new(),
            opens: BTreeSet::new(),
            handled: BTreeSet::new(),
            visited_intervals: BTreeSet::new(),
            next: Next::default(),
        };
        for stored in &config.intervals {
            let mut interval = *stored;
            if counted {
                if interval.upper == Some(0) {
                    let Node::Future { kind, .. } = self.ir.node(interval.node)? else {
                        return Err(invariant("expired-interval-names-future-operator"));
                    };
                    if kind.is_eventuality() {
                        return Ok(Vec::new());
                    }
                    continue;
                }
                interval.lower = interval.lower.saturating_sub(1);
                interval.upper = interval.upper.map(|upper| upper - 1);
            }
            start.todo.push(Task::Interval(interval));
        }
        for (core, delays) in &config.shifts {
            for delay in delays {
                // A step that does not count leaves every delay where it
                // was.
                match (counted, delay.checked_sub(1)) {
                    (false, _) => self.add_shift(&mut start.next, *core, *delay)?,
                    (true, None) => start.todo.push(Task::Activate(*core)),
                    (true, Some(remaining)) => {
                        self.add_shift(&mut start.next, *core, remaining)?;
                    }
                }
            }
        }
        let mut finished = Vec::new();
        let mut frontier = vec![start];
        while let Some(branch) = frontier.pop() {
            match self.advance(branch, config, truths)? {
                Progress::Finished(mut branch) => {
                    self.normalize_intervals(&mut branch.next)?;
                    let mut discharged = std::mem::take(&mut branch.next.discharged);
                    discharged.retain(|&id| branch.next.carries(id));
                    branch.next.discharged = discharged;
                    finished.push((branch.cube, branch.next));
                }
                Progress::Continue(branches) => frontier.extend(branches),
            }
        }
        Ok(finished)
    }

    fn normalize_intervals(&self, next: &mut Next) -> Result<(), AutomatonError> {
        if next.intervals.len() < 2 {
            return Ok(());
        }
        let mut normalized = BTreeSet::<PendingInterval>::new();
        for interval in std::mem::take(&mut next.intervals) {
            if normalized
                .last()
                .is_some_and(|previous| previous.node == interval.node)
                && self.common_intervals.contains(&interval.node)
            {
                let Node::Future { kind, .. } = self.ir.node(interval.node)? else {
                    return Err(invariant("state-interval-names-future-operator"));
                };
                // The sorted last entry already has the earliest deadline.
                if !kind.is_eventuality() {
                    normalized.pop_last();
                    normalized.insert(interval);
                }
            } else {
                normalized.insert(interval);
            }
        }
        next.intervals = normalized;
        Ok(())
    }

    /// Decide one more thing about `branch`: its next task, or, with none
    /// left, its next counter. The counters run from the largest node to the
    /// smallest, because an operator only ever starts the operators of its
    /// own operands, which are smaller.
    fn advance(
        &self,
        mut branch: Branch,
        config: &Next,
        truths: &Truths,
    ) -> Result<Progress, AutomatonError> {
        match branch.todo.pop() {
            Some(Task::Assert(id)) => self.assert(branch, id, truths),
            Some(Task::Activate(id)) => self.activate(branch, id),
            Some(Task::Interval(interval)) => self.read_interval(branch, interval),
            None => {
                let counting = branch
                    .opens
                    .iter()
                    .chain(config.counters.keys())
                    .filter(|id| !branch.handled.contains(*id))
                    .max()
                    .copied();
                match counting {
                    None => Ok(Progress::Finished(branch)),
                    Some(id) => {
                        branch.handled.insert(id);
                        self.count(branch, config, id)
                    }
                }
            }
        }
    }

    fn assert(
        &self,
        mut branch: Branch,
        id: AutomatonNodeId,
        truths: &Truths,
    ) -> Result<Progress, AutomatonError> {
        if !self.independent_live && !branch.asserted.insert(id) {
            return Ok(Progress::Continue(vec![branch]));
        }
        if let Some(constant) = self.constants.get(id.index()).copied().flatten() {
            return Ok(Progress::Continue(if constant {
                vec![branch]
            } else {
                Vec::new()
            }));
        }
        if !self.ir.has_future(id) {
            let branches = truths
                .of(id)?
                .guards()
                .iter()
                .filter_map(|guard| {
                    let cube = branch.cube.checker_conjoined(*guard);
                    cube.checker_is_satisfiable().then(|| Branch {
                        cube,
                        ..branch.clone()
                    })
                })
                .collect();
            return Ok(Progress::Continue(branches));
        }
        match self.ir.node(id)? {
            Node::And(left, right) => {
                branch
                    .todo
                    .extend([Task::Assert(left), Task::Assert(right)]);
                Ok(Progress::Continue(vec![branch]))
            }
            Node::Or(left, right) => {
                let mut other = branch.clone();
                other.todo.push(Task::Assert(right));
                branch.todo.push(Task::Assert(left));
                // `l or r` is `l or (not l and r)`: a state-formula operand
                // that holds settles the disjunction, so the other branch is
                // only for the letters that make it false. Without this,
                // `p implies eventually[0,b] q` would open its counter at a
                // position where `p` is false.
                if !self.independent_live {
                    self.exclude(&mut other, left)?;
                    if self.ir.has_future(left) {
                        self.exclude(&mut branch, right)?;
                    }
                }
                Ok(Progress::Continue(vec![branch, other]))
            }
            Node::Future { window, .. } => {
                if self.independent_live {
                    let upper = match window {
                        Window::From { .. } => None,
                        Window::Closed { upper, .. } => Some(upper),
                    };
                    branch.todo.push(Task::Interval(PendingInterval {
                        node: self.ir.core(id),
                        lower: window.lower(),
                        upper,
                    }));
                    return Ok(Progress::Continue(vec![branch]));
                }
                match window.lower().checked_sub(1) {
                    None => branch.todo.push(Task::Activate(id)),
                    Some(remaining) => {
                        self.add_shift(&mut branch.next, self.ir.core(id), remaining)?;
                    }
                }
                Ok(Progress::Continue(vec![branch]))
            }
            Node::Constant(_) | Node::Atom(_) | Node::Not(_) | Node::Past { .. } => {
                Err(invariant("skeleton-node-is-a-connective-or-future"))
            }
        }
    }

    /// Check a single independent interval conjunct at the current letter.
    /// Lesser and greater obligations differ when the last admissible letter
    /// has been read. Protocol positions may still revisit that distance.
    fn read_interval(
        &self,
        mut branch: Branch,
        interval: PendingInterval,
    ) -> Result<Progress, AutomatonError> {
        let Node::Future {
            kind, left, right, ..
        } = self.ir.node(interval.node)?
        else {
            return Err(invariant("state-interval-names-future-operator"));
        };
        // An inherited eventuality and a new instance can each choose at
        // this position, even when their remaining intervals coincide.
        if !self.independent_live && !branch.visited_intervals.insert(interval) {
            return Ok(Progress::Continue(vec![branch]));
        }
        let may_carry = interval.upper != Some(0) || self.subject == SubjectKind::Protocol;
        if interval.lower > 0 {
            branch.next.intervals.insert(interval);
            return Ok(Progress::Continue(vec![branch]));
        }
        let mut successors = Vec::new();
        if kind.is_eventuality() {
            let mut discharged = branch.clone();
            discharged.todo.push(Task::Assert(right));
            discharged.next.discharged.insert(interval.node);
            successors.push(discharged);
            if may_carry {
                if let Some(guard) = left {
                    branch.todo.push(Task::Assert(guard));
                }
                branch.next.intervals.insert(interval);
                successors.push(branch);
            }
        } else {
            branch.todo.push(Task::Assert(right));
            if may_carry {
                if let Some(guard) = left {
                    let mut discharged = branch.clone();
                    discharged.todo.push(Task::Assert(guard));
                    successors.push(discharged);
                }
                branch.next.intervals.insert(interval);
            }
            successors.push(branch);
        }
        Ok(Progress::Continue(successors))
    }

    /// Start the lower-bound-0 operator `id` at this position.
    fn activate(
        &self,
        mut branch: Branch,
        id: AutomatonNodeId,
    ) -> Result<Progress, AutomatonError> {
        if !branch.activated.insert(id) {
            return Ok(Progress::Continue(vec![branch]));
        }
        let Node::Future {
            kind,
            window,
            left,
            right,
        } = self.ir.node(id)?
        else {
            return Err(invariant("activated-node-is-a-future-operator"));
        };
        if matches!(window, Window::Closed { .. }) {
            branch.opens.insert(id);
            return Ok(Progress::Continue(vec![branch]));
        }
        let guard = || left.ok_or_else(|| invariant("binary-operator-has-a-left-operand"));
        // An unbounded operator: its witness now, or, for the others, its
        // own promise to the next position.
        let branches = match kind {
            FutureKind::Eventually => {
                let mut postponed = branch.clone();
                postponed.next.must.insert(id);
                self.exclude(&mut postponed, right)?;
                branch.todo.push(Task::Assert(right));
                if !self.history_samples.is_empty() {
                    branch.next.discharged.insert(id);
                }
                vec![branch, postponed]
            }
            FutureKind::Until => {
                let mut postponed = branch.clone();
                postponed.next.must.insert(id);
                postponed.todo.push(Task::Assert(guard()?));
                self.exclude(&mut postponed, right)?;
                branch.todo.push(Task::Assert(right));
                if !self.history_samples.is_empty() {
                    branch.next.discharged.insert(id);
                }
                vec![branch, postponed]
            }
            FutureKind::Always => {
                branch.next.must.insert(id);
                branch.todo.push(Task::Assert(right));
                vec![branch]
            }
            FutureKind::Release => {
                branch.todo.push(Task::Assert(right));
                let mut released = branch.clone();
                released.todo.push(Task::Assert(guard()?));
                branch.next.must.insert(id);
                self.exclude(&mut branch, guard()?)?;
                vec![released, branch]
            }
        };
        Ok(Progress::Continue(branches))
    }

    /// Step the counter of the interval operator `id` over this position
    /// (ADR-018 IV-3).
    fn count(
        &self,
        mut branch: Branch,
        config: &Next,
        id: AutomatonNodeId,
    ) -> Result<Progress, AutomatonError> {
        let Node::Future {
            kind,
            window: Window::Closed { upper, .. },
            left,
            right,
        } = self.ir.node(id)?
        else {
            return Err(invariant("counted-node-is-an-interval-operator"));
        };
        let opens = branch.opens.contains(&id);
        let stored = config.counters.get(&id).copied();
        let counted = branch.counted;
        // Where a step may not count (ADR-027 PB-3) a counter that ends
        // with its window is closed by the next counted step, so a
        // branch the counter refuses is one that has no run.
        let exact = self.uncounted.is_some();
        match kind {
            FutureKind::Eventually | FutureKind::Until => {
                let counter = match stored {
                    None => DeadlineCounter::new(upper),
                    Some(Counter::Deadline(counter)) => counter,
                    Some(Counter::Extent(_)) => return Err(invariant("counter-matches-kind")),
                };
                let step = |holds: bool| {
                    if exact {
                        counter.step_counted(CountedStep {
                            opens,
                            operand_holds: holds,
                            counted,
                        })
                    } else {
                        counter.step(opens, holds)
                    }
                };
                let waiting = opens || counter.is_pending();
                let mut branches = Vec::new();
                // The operand holds here: the obligations are discharged.
                let mut claimed = branch.clone();
                claimed.todo.push(Task::Assert(right));
                match step(true) {
                    Ok(held) => {
                        Self::set(&mut claimed, id, Counter::Deadline(held));
                        if exact && !self.history_samples.is_empty() {
                            claimed.next.discharged.insert(id);
                        }
                        branches.push(claimed);
                    }
                    Err(Expired) if exact => {}
                    Err(Expired) => return Err(invariant("a-held-operand-fails-no-obligation")),
                }
                // It does not, and an obligation waits for a later position.
                if let Ok(aged) = step(false) {
                    if kind == FutureKind::Until && waiting {
                        let guard = left.ok_or_else(|| invariant("until-has-a-left-operand"))?;
                        branch.todo.push(Task::Assert(guard));
                    }
                    self.exclude(&mut branch, right)?;
                    Self::set(&mut branch, id, Counter::Deadline(aged));
                    branches.push(branch);
                }
                Ok(Progress::Continue(branches))
            }
            FutureKind::Always | FutureKind::Release => {
                let counter = match stored {
                    None => ExtentCounter::new(upper),
                    Some(Counter::Extent(counter)) => counter,
                    Some(Counter::Deadline(_)) => return Err(invariant("counter-matches-kind")),
                };
                if !opens && !counter.is_pending() {
                    return Ok(Progress::Continue(vec![branch]));
                }
                let stepped = if exact {
                    counter.step_counted(CountedStep {
                        opens,
                        operand_holds: true,
                        counted,
                    })
                } else {
                    counter.step(opens, true)
                }
                .map_err(|Violated| invariant("a-held-operand-fails-no-obligation"))?;
                // A window that ended on the last counted step needs the
                // operand at no later position that counts.
                if !counter.requires(opens, counted) {
                    Self::set(&mut branch, id, Counter::Extent(stepped));
                    return Ok(Progress::Continue(vec![branch]));
                }
                branch.todo.push(Task::Assert(right));
                let mut released = None;
                if kind == FutureKind::Release {
                    let guard = left.ok_or_else(|| invariant("release-has-a-left-operand"))?;
                    // The left operand holds here: the later positions are
                    // released, and the counter goes idle.
                    let mut cleared = branch.clone();
                    cleared.todo.push(Task::Assert(guard));
                    released = Some(cleared);
                    self.exclude(&mut branch, guard)?;
                }
                Self::set(&mut branch, id, Counter::Extent(stepped));
                Ok(Progress::Continue(
                    released.into_iter().chain([branch]).collect(),
                ))
            }
        }
    }

    fn set(branch: &mut Branch, id: AutomatonNodeId, counter: Counter) {
        if counter.is_pending() {
            branch.next.counters.insert(id, counter);
        } else {
            branch.next.counters.remove(&id);
        }
    }

    /// When `operand` is a state formula, require it false in this branch:
    /// the branch that does not discharge on it is only the one for the
    /// letters that make it false, which keeps the automaton deterministic
    /// there and leaves every behaviour accepted by some run.
    fn exclude(&self, branch: &mut Branch, operand: AutomatonNodeId) -> Result<(), AutomatonError> {
        if !self.ir.has_future(operand) {
            branch.todo.push(Task::Assert(self.ir.negation(operand)?));
        }
        Ok(())
    }

    /// Record that the operator whose lower-bound-0 core is `core` starts
    /// `delay` positions after the next one (ADR-018 IV-3). An open `always`
    /// keeps only its earliest start, because it subsumes the others (the
    /// `[a,*]` shift counter). Every other operator keeps each delay: a later
    /// `eventually` start does not replace an earlier one, since a start that
    /// arrives every position would otherwise reset the delay before it ever
    /// reached 0 and the eventuality would never be promised.
    fn add_shift(
        &self,
        next: &mut Next,
        core: AutomatonNodeId,
        delay: u64,
    ) -> Result<(), AutomatonError> {
        let Node::Future { kind, window, .. } = self.ir.node(core)? else {
            return Err(invariant("shifted-node-is-a-future-operator"));
        };
        let delays = next.shifts.entry(core).or_default();
        if matches!((window, kind), (Window::From { .. }, FutureKind::Always)) {
            let earliest = delays
                .first()
                .copied()
                .map_or(delay, |first| first.min(delay));
            *delays = BTreeSet::from([earliest]);
        } else {
            delays.insert(delay);
        }
        Ok(())
    }
}
