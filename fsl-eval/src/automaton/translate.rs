// SPDX-License-Identifier: AGPL-3.0-or-later
//! The property-automaton translation (ADR-018 SM-6, IV-3): a checked
//! temporal clause becomes a [`Gba`] over the letter of its atoms.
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
//! [`Monitor`](crate::automaton::Monitor) is the deterministic monitor
//! (SM-6). A liveness formula translates to the automaton of its negation.
//!
//! The automaton is lazy (ADR-018 IV-6, FSpec FR-338): a state is numbered
//! when the caller first reaches it through [`PropertyAutomaton::initial`] or
//! [`PropertyAutomaton::successors`], and `max_states` counts the states
//! reached, so an interval of any length costs only the counter values the
//! product visits. [`PropertyAutomaton::explore`] builds the explicit [`Gba`]
//! of everything reachable, for a caller that needs the whole graph.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::{
    Activation, CheckedFormula, CheckedTemporalClause, FormulaNode, FormulaNodeId, TemporalProfile,
};

use crate::automaton::counters::{CountedStep, DeadlineCounter, Expired, ExtentCounter, Violated};
use crate::automaton::dnf::Dnf;
use crate::automaton::error::AutomatonError;
use crate::automaton::formula::{
    invariant, lower, FutureKind, Ir, Lowered, Node, NodeId, SourceOccurrence, Window,
};
use crate::automaton::gba::{Gba, GbaBuilder, Transition};
use crate::automaton::key::{
    canonical_key_value, canonical_state_key_value, AutomatonStateKey, SubjectKind,
};
use crate::automaton::key_buchi::{BuchiPhase, BuchiState};
use crate::automaton::key_state::{Configuration, Obligation, Window as KeyWindow};
use crate::automaton::letter::{Atom, Guard, Letter};
use crate::automaton::numbering::Numbering;
use crate::automaton::past::{Memory, Outcome, Past};
use crate::automaton::state::StateId;
use crate::simulation::model::encode::Enc;
use filament_exact::{Cancel, Charge, ChargePoint, Meter};
use ix_trace_rs::implements;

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
pub enum AutomatonKind {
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
pub struct PropertyAutomaton {
    kind: AutomatonKind,
    translator: Translator,
    initial: Config,
    /// The unbounded `eventually` and `until` cores, one acceptance set each.
    eventualities: Vec<NodeId>,
    reached: Numbering<Config>,
    /// For each reached state, once expanded, its guarded successors.
    expanded: Vec<Option<Vec<(Guard, Config)>>>,
    atoms: Vec<FormulaNodeId>,
    when: Option<Atom>,
    live: Option<Atom>,
    uncounted: Option<Atom>,
    /// For each generator of the body's atom symmetry, where it takes each
    /// node the translation uses.
    exchanges: Vec<BTreeMap<NodeId, NodeId>>,
    /// The caller's meter, charged one `GraphExpand` work unit at the build and
    /// one for each state expanded (see [`charge_configuration`]) and polling the
    /// caller's cancellation handle at each.
    meter: Meter,
}

/// A symmetry of the body's atoms (ADR-023 CS-2), by which the automaton is
/// built in normal form and its states are permuted.
pub struct AtomSymmetry<'a> {
    /// The generators: for each, the atom each atom becomes, in the order of
    /// [`PropertyAutomaton::atoms`], an involution.
    pub generators: &'a [Vec<usize>],
}

impl PropertyAutomaton {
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
            || self.initial.must.len() != 1
        {
            return Ok(None);
        }
        let Some(root) = self.initial.must.first() else {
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
        if !config.must.is_empty()
            || !config.shifts.is_empty()
            || !config.memory.is_empty()
            || config.counters.len() != 1
        {
            return Err(invariant("qualified-bounded-single-deadline"));
        }
        match config.counters.values().next() {
            Some(Counter::Deadline(counter)) if counter.is_pending() => Ok(counter.remaining()),
            Some(Counter::Extent(counter)) if counter.is_pending() => Ok(counter.remaining()),
            _ => Err(invariant("qualified-bounded-pending-deadline")),
        }
    }
    /// Which representation the property got.
    pub fn kind(&self) -> AutomatonKind {
        self.kind
    }

    /// Resolve a reached TP-4 engine state to FR-338's structural state.
    /// The returned value is independent of this automaton's run-local
    /// `StateId` and can be encoded under the clause's checked context.
    /// Its obligation and acceptance vectors are in engine order, so only the
    /// key octets are canonical (not equality with `admit`'s decoded state).
    pub fn buchi_state(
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
    pub fn configuration(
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

    /// The canonical key of a reached property state, independent of its
    /// run-local [`StateId`]. The same scheme covers bounded, safety and
    /// liveness translations. Its context binds the key to this automaton's
    /// kind, subject algebra and lowered formula.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `state` was not reached, or
    /// [`AutomatonError::KeyEncodingLimit`] when its canonical encoding is
    /// larger than `max_key_bytes`.
    pub fn state_key(
        &self,
        state: StateId,
        max_key_bytes: u64,
    ) -> Result<AutomatonStateKey, AutomatonError> {
        let key = self.state_key_value(state)?;
        canonical_key_value(&key, max_key_bytes)
            .map_err(|error| state_key_encoding_error(error, max_key_bytes))
    }

    /// The canonical value underlying a reached property-state key. Hyper
    /// product identities encode this value in their own bounded writer,
    /// avoiding an intermediate allocation outside that writer's limit.
    pub(crate) fn state_key_value(&self, state: StateId) -> Result<Enc, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        let kind = Enc::text(match self.kind {
            AutomatonKind::Bounded => "bounded",
            AutomatonKind::Safety => "safety",
            AutomatonKind::Liveness => "liveness",
        });
        let subject = Enc::text(match self.translator.subject {
            SubjectKind::Ordinary => "ordinary",
            SubjectKind::Protocol => "protocol",
        });
        let atom =
            |atom: Option<Atom>| atom.map_or(Enc::Null, |atom| Enc::text(atom.index().to_string()));
        let context = Enc::Array(vec![
            Enc::text("property-automaton-context/v1"),
            kind,
            subject,
            Enc::Array(
                self.atoms
                    .iter()
                    .map(|node| Enc::text(node.index().to_string()))
                    .collect(),
            ),
            self.translator.ir.key_context(),
            self.initial.key_value(),
            Enc::Array(vec![
                atom(self.when),
                atom(self.live),
                atom(self.uncounted),
                self.translator
                    .activation_root
                    .map_or(Enc::Null, |root| Enc::text(root.index().to_string())),
                self.translator
                    .activation_guarded
                    .map_or(Enc::Null, Enc::Bool),
            ]),
        ]);
        Ok(canonical_state_key_value(&context, config.key_value()))
    }

    /// The `holds` atoms of the clause: atom `i` of the letter is
    /// `atoms()[i]`.
    pub fn atoms(&self) -> &[FormulaNodeId] {
        &self.atoms
    }

    /// The atom that holds where the activation's `when` condition holds.
    pub fn when(&self) -> Option<Atom> {
        self.when
    }

    /// The atom that holds at the represented positions of a bounded
    /// `on each` clause.
    pub fn live(&self) -> Option<Atom> {
        self.live
    }

    /// The atom that holds where the step into the position read does not
    /// count for interval distance (ADR-027 PB-3). Only an automaton from
    /// [`translate_counted`] has it, and only for a clause with an interval
    /// operator; elsewhere every step counts.
    pub fn uncounted(&self) -> Option<Atom> {
        self.uncounted
    }

    /// The initial state, read before position 0's letter. It is state 0.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::StateLimit`] when the limit admits no state.
    pub fn initial(&mut self) -> Result<StateId, AutomatonError> {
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
    pub fn is_settled(&self, state: StateId) -> Result<bool, AutomatonError> {
        let config = self
            .reached
            .key(state)
            .ok_or(AutomatonError::UnknownState { state })?;
        Ok(config.must.is_empty()
            && config.shifts.is_empty()
            && config
                .counters
                .values()
                .all(|counter| !counter.is_pending()))
    }

    /// The states reached from `from` by reading `letter`, ascending and
    /// without repeats. Each one is numbered the first time it is reached.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `from` has not been reached;
    /// [`AutomatonError::StateLimit`] when reaching a state would exceed the
    /// limit, which counts the states reached so far.
    pub fn successors(
        &mut self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<StateId>, AutomatonError> {
        self.expand(from)?;
        let targets: Vec<Config> = self
            .expanded
            .get(from.index())
            .and_then(Option::as_ref)
            .ok_or_else(|| invariant("state-expanded"))?
            .iter()
            .filter(|(guard, _)| guard.admits(letter))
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

    /// Whether the automaton offers the generators of the atom symmetry it was
    /// translated with: it has one, and each generator maps the automaton onto
    /// itself, fixing the initial state and every acceptance set.
    pub fn is_symmetric(&self) -> bool {
        !self.exchanges.is_empty()
    }

    /// The state `from` becomes under generator `generator` of the atom
    /// symmetry the automaton was translated with: the state that obliges the
    /// word read with the generator's atoms exchanged. It is numbered when it
    /// is new.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `from` has not been reached;
    /// [`AutomatonError::StateLimit`] when numbering the state would exceed
    /// the limit.
    pub fn exchange(&mut self, from: StateId, generator: usize) -> Result<StateId, AutomatonError> {
        let config = self
            .reached
            .key(from)
            .ok_or(AutomatonError::UnknownState { state: from })?;
        let map = self
            .exchanges
            .get(generator)
            .ok_or_else(|| invariant("generator-exists"))?;
        let exchanged = config.exchanged(map)?;
        Ok(self.reached.intern(exchanged)?.state)
    }

    /// Every guarded transition out of `from`, each target numbered the first
    /// time it is reached: the row a caller that reasons over all letters at
    /// once reads, such as the bad-prefix [`Monitor`](crate::automaton::Monitor)
    /// deciding which states have an infinite run.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] when `from` has not been reached;
    /// [`AutomatonError::StateLimit`] when reaching a target would exceed the
    /// limit.
    pub fn transitions(&mut self, from: StateId) -> Result<Vec<Transition>, AutomatonError> {
        self.expand(from)?;
        let row = self
            .expanded
            .get(from.index())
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
    pub fn owes_eventuality(&self, state: StateId) -> bool {
        let Some(config) = self.reached.key(state) else {
            return false;
        };
        let deadline = config
            .counters
            .values()
            .any(|counter| matches!(counter, Counter::Deadline(counter) if counter.is_pending()));
        deadline
            || config.shifts.keys().any(|core| {
                matches!(
                    self.translator.ir.node(*core),
                    Ok(Node::Future { kind, .. }) if kind.is_eventuality()
                )
            })
    }

    /// The number of acceptance sets: one for each unbounded `eventually`
    /// or `until` of the translated formula. A run accepts when it visits
    /// every set infinitely often; with none it is a safety automaton.
    pub fn acceptance_set_count(&self) -> usize {
        self.eventualities.len()
    }

    /// Whether the reached `state` belongs to acceptance set `set`: it does
    /// not carry that eventuality's promise.
    pub fn is_accepting_in(&self, set: usize, state: StateId) -> bool {
        match (self.eventualities.get(set), self.reached.key(state)) {
            (Some(core), Some(config)) => !config.must.contains(core),
            _ => false,
        }
    }

    /// The number of states reached so far.
    pub fn reached_states(&self) -> usize {
        self.reached.len()
    }

    /// The reached state numbered `index`; `None` when no state has that
    /// number yet.
    pub fn reached_state(&self, index: usize) -> Option<StateId> {
        (index < self.reached.len()).then(|| StateId::new(index))
    }

    /// The explicit automaton of every state reachable on some letter, built
    /// by reaching them all. This is for a caller that needs the whole graph,
    /// such as a test comparing it with the evaluator; a product reaches
    /// states through [`successors`](Self::successors) or a lazy
    /// [`Monitor`](crate::automaton::Monitor) instead.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::StateLimit`] when the reachable states exceed the
    /// limit.
    pub fn explore(&mut self) -> Result<Gba, AutomatonError> {
        self.initial()?;
        let mut builder = GbaBuilder::new();
        let mut added = 1;
        let mut index = 0;
        while index < self.reached.len() {
            let state = StateId::new(index);
            for transition in self.transitions(state)? {
                while added <= transition.target.index() {
                    builder.add_state();
                    added += 1;
                }
                builder.add_transition(state, transition.guard, transition.target)?;
            }
            index += 1;
        }
        while added < self.reached.len() {
            builder.add_state();
            added += 1;
        }
        for set in 0..self.eventualities.len() {
            let quiet: Vec<StateId> = (0..self.reached.len())
                .map(StateId::new)
                .filter(|state| self.is_accepting_in(set, *state))
                .collect();
            if quiet.len() < self.reached.len() {
                builder.add_acceptance_set(quiet)?;
            }
        }
        Ok(builder.build())
    }

    /// Compute the guarded successors of `state` once.
    fn expand(&mut self, state: StateId) -> Result<(), AutomatonError> {
        if self
            .expanded
            .get(state.index())
            .is_some_and(Option::is_some)
        {
            return Ok(());
        }
        let config = self
            .reached
            .key(state)
            .cloned()
            .ok_or(AutomatonError::UnknownState { state })?;
        charge_configuration(&mut self.meter)?;
        let row = self.translator.expand(&config)?;
        self.expanded.resize_with(self.reached.len(), || None);
        if let Some(slot) = self.expanded.get_mut(state.index()) {
            *slot = Some(row);
        }
        Ok(())
    }
}

fn state_key_encoding_error(
    error: filament_canonical::Error,
    max_key_bytes: u64,
) -> AutomatonError {
    match error {
        filament_canonical::Error::Limit(limit)
            if limit.kind == filament_canonical::LimitKind::CanonicalBytes =>
        {
            AutomatonError::KeyEncodingLimit {
                limit: max_key_bytes,
            }
        }
        _ => invariant("property-automaton-key-canonical-encoding"),
    }
}

#[cfg(test)]
mod state_key_encoding_tests {
    use super::state_key_encoding_error;
    use crate::automaton::AutomatonError;
    use filament_canonical::{Error, LimitExceeded, LimitKind};

    #[test]
    fn only_the_canonical_byte_limit_is_reported_as_key_encoding_limit() {
        let limit = LimitExceeded {
            kind: LimitKind::CanonicalBytes,
            bound: 12,
            required: 13,
        };
        assert_eq!(
            state_key_encoding_error(Error::Limit(limit), 12),
            AutomatonError::KeyEncodingLimit { limit: 12 }
        );
        assert_eq!(
            state_key_encoding_error(
                Error::Internal {
                    invariant: "test-invariant",
                },
                12,
            ),
            AutomatonError::Invariant {
                invariant: "property-automaton-key-canonical-encoding",
            }
        );
    }
}

/// Translate `clause`, to an automaton that numbers at most `max_states`
/// states (`max_automaton_states`, ADR-018 IV-6) as the caller reaches them.
/// Translation itself reaches none, so an interval of any length translates.
///
/// # Errors
///
/// [`AutomatonError::Cancelled`] when `meter`'s handle has fired and
/// [`AutomatonError::Work`] when it cannot cover the initial configuration's
/// `GraphExpand` unit (every configuration the automaton later expands is
/// charged the same way, so its `successors`, `transitions` and `explore`
/// return them too);
/// [`AutomatonError::PastOverFuture`] for a past operator whose operand holds
/// a future operator; [`AutomatonError::ProfileNotTranslated`] for the
/// timestamped profile; [`AutomatonError::AtomOutOfRange`] when the letter
/// needs more atoms than it holds.
pub fn translate(
    clause: &CheckedTemporalClause,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: clause.formula(),
            profile: clause.profile(),
            activation: clause.activation(),
            selection: Selection::Clause,
            counting: Counting::Every,
            max_states,
            symmetry: None,
        },
        meter,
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
pub fn translate_counted(
    clause: &CheckedTemporalClause,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: clause.formula(),
            profile: clause.profile(),
            activation: clause.activation(),
            selection: Selection::Clause,
            counting: Counting::ByKind,
            max_states,
            symmetry: None,
        },
        meter,
    )
}

/// Translate `clause` as ONE activation of it: the formula read from the
/// activation's own position, as an `on origin` clause is, whatever the
/// clause's activation. A run that keeps one obligation lane per activation
/// (QSL-4251) starts each lane from this automaton, so an unguarded `on each`
/// clause's formula is not re-checked at every later position of every lane.
///
/// # Errors
///
/// As [`translate`].
pub fn translate_per_activation(
    clause: &CheckedTemporalClause,
    by_kind: bool,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: clause.formula(),
            profile: clause.profile(),
            activation: Activation::Origin,
            selection: Selection::Clause,
            counting: if by_kind {
                Counting::ByKind
            } else {
                Counting::Every
            },
            max_states,
            symmetry: None,
        },
        meter,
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
pub fn translate_negation(
    body: &CheckedFormula,
    profile: TemporalProfile,
    max_states: u64,
    symmetry: Option<&AtomSymmetry<'_>>,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: body,
            profile,
            activation: Activation::Origin,
            selection: Selection::Negation,
            counting: Counting::Every,
            max_states,
            symmetry,
        },
        meter,
    )
}

/// Translate a hyper clause's `body` to the generalized Büchi automaton of the
/// body itself, whatever the body's fragment (ADR-023 SE-3): an infinite word
/// has an accepting run in it exactly when it satisfies the body, so EN-1
/// searches an HP-5 claim's product for a fair accepting cycle. The kind is
/// [`AutomatonKind::Liveness`], as [`translate_negation`]'s is: the
/// representation with acceptance sets. The body is read from the origin of
/// the behaviour, which is a lasso.
///
/// # Errors
///
/// As [`translate`].
pub fn translate_itself(
    body: &CheckedFormula,
    profile: TemporalProfile,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: body,
            profile,
            activation: Activation::Origin,
            selection: Selection::Itself,
            counting: Counting::Every,
            max_states,
            symmetry: None,
        },
        meter,
    )
}

/// Translate a hyper clause's safety `body` to the automaton of the body
/// itself (ADR-023 HC-2): for a body in the safety fragment an infinite word
/// has a run in it exactly when it satisfies the body, so a witness set can
/// follow its states. A body outside the fragment translates to the automaton
/// of its negation, which carries acceptance sets, and
/// [`Monitor::bad_prefix`](crate::automaton::Monitor::bad_prefix) refuses it.
///
/// # Errors
///
/// As [`translate`].
pub fn translate_body(
    body: &CheckedFormula,
    profile: TemporalProfile,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_formula(
        TranslationRequest {
            formula: body,
            profile,
            activation: Activation::Origin,
            selection: Selection::Clause,
            counting: Counting::Every,
            max_states,
            symmetry: None,
        },
        meter,
    )
}

/// Translate the negation of `clause`, with its activation, to a
/// generalized Büchi automaton read over positions, whatever its fragment:
/// the claim automaton of EN-6's liveness product (FR-240), in which a
/// safety violation too is a fair accepting cycle, through the automaton's
/// rejecting state. A timed-profile clause with no interval reads alike over
/// positions and translates as an infinite-trace one; one with an interval
/// counts time, which FR-242's timed automata read.
///
/// # Errors
///
/// [`AutomatonError::ProfileNotTranslated`] for a timed-profile clause with
/// an interval and for the timestamped profile; otherwise as [`translate`].
pub fn translate_position_negation(
    clause: &CheckedTemporalClause,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_position(clause, Selection::Negation, max_states, meter)
}

/// Translate a timed-profile clause without timed intervals as the property
/// itself, using the same position semantics as EN-6. This is the safety
/// automaton from which a finite bad-prefix monitor can be built.
///
/// # Errors
///
/// As [`translate_position_negation`].
#[implements("FR-243-AC-8")]
pub fn translate_position_clause(
    clause: &CheckedTemporalClause,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    translate_position(clause, Selection::Clause, max_states, meter)
}

fn translate_position(
    clause: &CheckedTemporalClause,
    selection: Selection,
    max_states: u64,
    meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    let profile = position_profile(clause);
    translate_formula(
        TranslationRequest {
            formula: clause.formula(),
            profile,
            activation: clause.activation(),
            selection,
            counting: Counting::Every,
            max_states,
            symmetry: None,
        },
        meter,
    )
}

fn position_profile(clause: &CheckedTemporalClause) -> TemporalProfile {
    match clause.profile() {
        TemporalProfile::Timed
            if clause.formula().nodes().iter().all(|node| {
                !matches!(
                    node,
                    FormulaNode::Unary {
                        interval: Some(_),
                        ..
                    } | FormulaNode::Binary {
                        interval: Some(_),
                        ..
                    }
                )
            }) =>
        {
            TemporalProfile::InfiniteTrace
        }
        profile => profile,
    }
}

/// Which automaton [`translate_formula`] builds.
#[derive(Clone, Copy)]
enum Selection {
    /// The representation ADR-018 SM-6 gives the formula's fragment.
    Clause,
    /// The automaton of the negation, whatever the fragment.
    Negation,
    /// The automaton of the formula itself, whatever the fragment.
    Itself,
}

struct TranslationRequest<'formula, 'symmetry, 'data> {
    formula: &'formula CheckedFormula,
    profile: TemporalProfile,
    activation: Activation,
    selection: Selection,
    counting: Counting,
    max_states: u64,
    symmetry: Option<&'symmetry AtomSymmetry<'data>>,
}

fn translate_formula(
    request: TranslationRequest<'_, '_, '_>,
    mut meter: Meter,
) -> Result<PropertyAutomaton, AutomatonError> {
    let TranslationRequest {
        formula,
        profile,
        activation,
        selection,
        counting,
        max_states,
        symmetry,
    } = request;
    // The timed profile's intervals count time, which a step automaton
    // does not read (FR-234; its claim automata are FR-242's).
    if matches!(
        profile,
        TemporalProfile::TimestampedEventFiniteWindow | TemporalProfile::Timed
    ) {
        return Err(AutomatonError::ProfileNotTranslated { profile });
    }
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
    } = lower(formula, symmetry.is_some())?;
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
    } else if matches!(selection, Selection::Itself) {
        (AutomatonKind::Liveness, property)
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
    let order = ir.reachable(target)?;
    let exchanges = symmetry
        .map(|symmetry| {
            symmetry
                .generators
                .iter()
                .map(|exchange| ir.exchanged(&order, exchange))
                .collect::<Result<Vec<_>, _>>()
        })
        .transpose()?
        .unwrap_or_default();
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
    let translator = Translator {
        ir,
        order,
        uncounted,
        occurrences: if target_is_negative {
            negative_occurrences
        } else {
            positive_occurrences
        },
        past_occurrences: if target_is_negative {
            negative_past_occurrences
        } else {
            positive_past_occurrences
        },
        nested_intervals: if target_is_negative {
            negative_nested_intervals
        } else {
            positive_nested_intervals
        },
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
    };
    charge_configuration(&mut meter)?;
    let eventualities: Vec<NodeId> = translator.eventualities()?.into_iter().collect();
    let initial = translator.initial(target)?;
    // The exchanges are offered only when each is an automorphism: it fixes
    // the initial state and each acceptance set, so a cycle that is accepting
    // stays so. An exchange that moves one acceptance set to another is not
    // an automorphism of the acceptance condition, and the automaton then
    // offers none.
    let mut automorphic = true;
    for map in &exchanges {
        automorphic &= initial.exchanged(map)? == initial
            && eventualities.iter().all(|core| map.get(core) == Some(core));
    }
    let exchanges = if automorphic { exchanges } else { Vec::new() };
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
        exchanges,
        meter,
    })
}

/// Scalar limits that bound nothing, for a translation whose route carries no
/// meter (the qualified bounded monitor, which the independent checker tool
/// also builds). A meter over these limits charges and polls no handle.
pub(crate) const UNMETERED: filament_exact::ScalarLimits = filament_exact::ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

/// The Work charge point of the translation: one `ChargePoint::GraphExpand`
/// work unit at the build of the initial configuration (`translate_formula`,
/// before the automaton is returned) and one each time
/// `PropertyAutomaton::expand` computes a state's successors, once per state
/// however many guarded targets it has. The initial state's successors are
/// such an expansion too, so the initial configuration pays twice: a run that
/// expands `n` states charges `1 + n` units. A charge
/// polls the meter's cancellation handle, so a fired handle stops the
/// translation at its next configuration.
///
/// # Errors
///
/// [`AutomatonError::Cancelled`] when the meter's handle has fired;
/// [`AutomatonError::Work`] when a counter cannot cover the charge.
fn charge_configuration(meter: &mut Meter) -> Result<(), AutomatonError> {
    meter
        .charge(Charge::new(ChargePoint::GraphExpand))
        .map_err(|incomplete| match meter.cancel().and_then(Cancel::cause) {
            Some(cause) => AutomatonError::Cancelled(cause),
            None => AutomatonError::Work {
                limit_kind: incomplete.limit_kind,
                limit: incomplete.limit,
            },
        })
}

/// Whether the negation normal form of `root` has no unbounded `eventually`
/// or `until` (ADR-014 A-4 as amended by ADR-018 IV-4: `eventually[a,*]` and
/// `until[a,*]` are outside the safety fragment).
fn is_safety(ir: &mut Ir, root: NodeId) -> Result<bool, AutomatonError> {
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
    /// The formulas the next position must satisfy.
    must: BTreeSet<NodeId>,
    /// The counters that are not idle, by the occurrence they count.
    counters: BTreeMap<NodeId, Counter>,
    /// For an operator with a lower bound, keyed by its lower-bound-0 core,
    /// the positions after the next one at which it starts.
    shifts: BTreeMap<NodeId, BTreeSet<u64>>,
    /// The memory of every past operator.
    memory: BTreeMap<NodeId, Memory>,
}

impl Config {
    fn key_value(&self) -> Enc {
        let id = |node: NodeId| Enc::text(node.index().to_string());
        let must = Enc::Array(self.must.iter().copied().map(id).collect());
        let counters = Enc::Array(
            self.counters
                .iter()
                .map(|(node, counter)| {
                    let (kind, pending, remaining) = match counter {
                        Counter::Deadline(counter) => {
                            ("deadline", counter.is_pending(), counter.remaining())
                        }
                        Counter::Extent(counter) => {
                            ("extent", counter.is_pending(), counter.remaining())
                        }
                    };
                    Enc::Array(vec![
                        id(*node),
                        Enc::text(kind),
                        Enc::Bool(pending),
                        Enc::text(remaining.to_string()),
                    ])
                })
                .collect(),
        );
        let shifts = Enc::Array(
            self.shifts
                .iter()
                .map(|(node, values)| {
                    Enc::Array(vec![
                        id(*node),
                        Enc::Array(
                            values
                                .iter()
                                .map(|value| Enc::text(value.to_string()))
                                .collect(),
                        ),
                    ])
                })
                .collect(),
        );
        let memory = Enc::Array(
            self.memory
                .iter()
                .map(|(node, value)| Enc::Array(vec![id(*node), value.key_value()]))
                .collect(),
        );
        Enc::Array(vec![
            Enc::text("property-state/v1"),
            must,
            counters,
            shifts,
            memory,
        ])
    }
}

impl Config {
    /// This state with each node replaced by its image under `map`.
    fn exchanged(&self, map: &BTreeMap<NodeId, NodeId>) -> Result<Self, AutomatonError> {
        let image = |id: &NodeId| {
            map.get(id)
                .copied()
                .ok_or_else(|| invariant("state-nodes-are-in-the-arena"))
        };
        fn rekey<V: Clone>(
            held: &BTreeMap<NodeId, V>,
            image: &impl Fn(&NodeId) -> Result<NodeId, AutomatonError>,
        ) -> Result<BTreeMap<NodeId, V>, AutomatonError> {
            held.iter()
                .map(|(id, value)| Ok((image(id)?, value.clone())))
                .collect()
        }
        Ok(Self {
            must: self.must.iter().map(image).collect::<Result<_, _>>()?,
            counters: rekey(&self.counters, &image)?,
            shifts: rekey(&self.shifts, &image)?,
            memory: rekey(&self.memory, &image)?,
        })
    }
}

/// What the next position inherits from the branch that read this one.
#[derive(Clone, Debug, Default)]
struct Next {
    must: BTreeSet<NodeId>,
    counters: BTreeMap<NodeId, Counter>,
    shifts: BTreeMap<NodeId, BTreeSet<u64>>,
}

#[derive(Clone, Copy, Debug)]
enum Task {
    /// The node must hold at this position.
    Assert(NodeId),
    /// The lower-bound-0 operator starts at this position.
    Activate(NodeId),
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
    asserted: BTreeSet<NodeId>,
    activated: BTreeSet<NodeId>,
    /// The interval operators that start here.
    opens: BTreeSet<NodeId>,
    /// The counters already stepped.
    handled: BTreeSet<NodeId>,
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
    outcomes: Vec<(NodeId, Vec<Outcome>)>,
}

impl Truths {
    fn of(&self, id: NodeId) -> Result<&Dnf, AutomatonError> {
        self.conditions
            .get(id.index())
            .ok_or_else(|| invariant("truth-in-arena"))
    }
}

#[derive(Debug)]
struct Translator {
    ir: Ir,
    /// The nodes the target reaches, in ascending order.
    order: Vec<NodeId>,
    /// The letter atom that holds where the step into the position read
    /// does not count; none when every step counts or no interval operator
    /// measures distance.
    uncounted: Option<Atom>,
    /// Checked-formula occurrence paths for selected NNF nodes.
    occurrences: BTreeMap<NodeId, Vec<SourceOccurrence>>,
    past_occurrences: BTreeMap<NodeId, Vec<(Vec<u64>, crate::automaton::key_state::PastOperator)>>,
    nested_intervals: BTreeSet<NodeId>,
    subject: SubjectKind,
    /// FR-338's protocol non-progress acceptance applies to liveness
    /// translations; safety monitors keep finite interval debt in counters.
    accept_counted_intervals: bool,
    /// A safety monitor over a protocol subject: its key carries the finite
    /// `F`/`U` acceptance membership FR-338 gives that subject.
    protocol_safety_debts: bool,
    /// The synthetic outer eventuality selecting an `on each` TP-4
    /// activation, if present.
    activation_root: Option<NodeId>,
    activation_guarded: Option<bool>,
    /// The synthetic outer `always` an `on each` safety clause is wrapped in
    /// (guard-or-body at every position). It stands for no source
    /// occurrence, so a configuration key projects it away: the obligations
    /// that remain are the clause body's own.
    synthetic_root: Option<NodeId>,
}

impl Translator {
    /// Project a reached engine configuration to FR-338's TP-4 branch.
    fn buchi_state(
        &self,
        config: &Config,
        eventualities: &[NodeId],
        max_key_bytes: u64,
    ) -> Result<BuchiState, AutomatonError> {
        let branch = self.configuration(config, eventualities, max_key_bytes)?;
        let waiting = self
            .activation_root
            .is_some_and(|root| config.must.contains(&root));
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
    fn configuration(
        &self,
        config: &Config,
        eventualities: &[NodeId],
        max_key_bytes: u64,
    ) -> Result<Configuration, AutomatonError> {
        let mut branch = Configuration::default();

        for node in &config.must {
            if Some(*node) == self.activation_root || Some(*node) == self.synthetic_root {
                continue;
            }
            let occurrences = self
                .occurrences
                .get(node)
                .ok_or_else(|| invariant("state-obligation-has-source-occurrence"))?;
            branch.obligations.extend(
                occurrences
                    .iter()
                    .map(|source| Obligation::Current(source.key.clone())),
            );
        }

        for (node, counter) in &config.counters {
            let occurrences = self
                .occurrences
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

        for (node, remaining) in &config.shifts {
            let occurrences = self
                .occurrences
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

        for (node, memory) in &config.memory {
            let occurrences = self
                .past_occurrences
                .get(node)
                .ok_or_else(|| invariant("state-past-has-source-occurrence"))?;
            let Node::Past { kind, window, .. } = self.ir.node(*node)? else {
                return Err(invariant("state-past-node"));
            };
            let past = Past::new(kind, window, self.subject);
            branch.past.extend(
                occurrences
                    .iter()
                    .map(|(path, operator)| {
                        past.key_memory(memory, path, *operator, self.subject, max_key_bytes)
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
        }

        for eventuality in eventualities {
            if Some(*eventuality) == self.activation_root
                || config.shifts.contains_key(eventuality)
                || config.must.contains(eventuality)
                || config.counters.contains_key(eventuality)
            {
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

        // FR-338: on a protocol subject a finite `F`/`U` has an acceptance
        // set in the `["safety", ..]` key too, though the safety monitor
        // keeps its debt in counters and owns no Büchi set. Its membership
        // is the occurrence not being carried: no current obligation, no
        // pending shift and no pending window.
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
                let pending = match config.counters.get(&core) {
                    Some(Counter::Deadline(counter)) => counter.is_pending(),
                    Some(Counter::Extent(counter)) => counter.is_pending(),
                    None => false,
                };
                if pending || config.shifts.contains_key(&core) || config.must.contains(&core) {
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

    /// The unbounded `eventually` and `until` cores: what a state may carry
    /// forever without the run being accepted.
    fn eventualities(&self) -> Result<BTreeSet<NodeId>, AutomatonError> {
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
    fn initial(&self, root: NodeId) -> Result<Config, AutomatonError> {
        let mut values = vec![false; self.ir.len()];
        let mut memory = BTreeMap::new();
        for id in &self.order {
            if self.ir.has_future(*id) {
                continue;
            }
            let value_of = |operand: NodeId| values.get(operand.index()).copied().unwrap_or(false);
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
                    let past = Past::new(kind, window, self.subject);
                    match window {
                        Window::From { .. } => {
                            memory.insert(*id, past.empty());
                            false
                        }
                        Window::Closed { .. } => {
                            memory.insert(*id, past.stationary(guard, witness));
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
            must: BTreeSet::from([root]),
            counters: BTreeMap::new(),
            shifts: BTreeMap::new(),
            memory,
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
            .map(|(guard, next)| (guard.forbidding(uncounted), next))
            .chain(
                held.into_iter()
                    .map(|(guard, next)| (guard.requiring(uncounted), next)),
            )
            .filter(|(guard, _)| guard.is_satisfiable())
            .collect())
    }

    /// The transitions out of `config` when the step into the position read
    /// `counted` or not.
    fn transitions(
        &self,
        config: &Config,
        counted: bool,
    ) -> Result<Vec<(Guard, Config)>, AutomatonError> {
        // The truth of a past operator at the position read depends on
        // whether the step into it counts (ADR-027 PB-3).
        let truths = self.truths(&config.memory, counted)?;
        let memories = Self::memories(&truths);
        let mut transitions = Vec::new();
        for (cube, next) in self.branches(config, &truths, counted)? {
            for (memory_cube, memory) in &memories {
                let guard = cube.conjoined(*memory_cube);
                if guard.is_satisfiable() {
                    transitions.push((
                        guard,
                        Config {
                            must: next.must.clone(),
                            counters: next.counters.clone(),
                            shifts: next.shifts.clone(),
                            memory: memory.clone(),
                        },
                    ));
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
        memory: &BTreeMap<NodeId, Memory>,
        counted: bool,
    ) -> Result<Truths, AutomatonError> {
        let mut truths = Truths {
            conditions: vec![Dnf::never(); self.ir.len()],
            outcomes: Vec::new(),
        };
        for id in &self.order {
            if self.ir.has_future(*id) {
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
                    let cases = Past::new(kind, window, self.subject).outcomes(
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
    fn memories(truths: &Truths) -> Vec<(Guard, BTreeMap<NodeId, Memory>)> {
        let mut combined = vec![(Guard::always(), BTreeMap::new())];
        for (id, cases) in &truths.outcomes {
            let mut extended = Vec::new();
            for (cube, memory) in &combined {
                for case in cases {
                    for guard in case.condition.guards() {
                        let joined = cube.conjoined(*guard);
                        if joined.is_satisfiable() {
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
        config: &Config,
        truths: &Truths,
        counted: bool,
    ) -> Result<Vec<(Guard, Next)>, AutomatonError> {
        let mut start = Branch {
            counted,
            cube: Guard::always(),
            todo: config.must.iter().map(|id| Task::Assert(*id)).collect(),
            asserted: BTreeSet::new(),
            activated: BTreeSet::new(),
            opens: BTreeSet::new(),
            handled: BTreeSet::new(),
            next: Next::default(),
        };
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
                Progress::Finished(branch) => finished.push((branch.cube, branch.next)),
                Progress::Continue(branches) => frontier.extend(branches),
            }
        }
        Ok(finished)
    }

    /// Decide one more thing about `branch`: its next task, or, with none
    /// left, its next counter. The counters run from the largest node to the
    /// smallest, because an operator only ever starts the operators of its
    /// own operands, which are smaller.
    fn advance(
        &self,
        mut branch: Branch,
        config: &Config,
        truths: &Truths,
    ) -> Result<Progress, AutomatonError> {
        match branch.todo.pop() {
            Some(Task::Assert(id)) => self.assert(branch, id, truths),
            Some(Task::Activate(id)) => self.activate(branch, id),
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
        id: NodeId,
        truths: &Truths,
    ) -> Result<Progress, AutomatonError> {
        if !branch.asserted.insert(id) {
            return Ok(Progress::Continue(vec![branch]));
        }
        if !self.ir.has_future(id) {
            let branches = truths
                .of(id)?
                .guards()
                .iter()
                .filter_map(|guard| {
                    let cube = branch.cube.conjoined(*guard);
                    cube.is_satisfiable().then(|| Branch {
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
                self.exclude(&mut other, left)?;
                if self.ir.has_future(left) {
                    self.exclude(&mut branch, right)?;
                }
                Ok(Progress::Continue(vec![branch, other]))
            }
            Node::Future { window, .. } => {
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

    /// Start the lower-bound-0 operator `id` at this position.
    fn activate(&self, mut branch: Branch, id: NodeId) -> Result<Progress, AutomatonError> {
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
                vec![branch, postponed]
            }
            FutureKind::Until => {
                let mut postponed = branch.clone();
                postponed.next.must.insert(id);
                postponed.todo.push(Task::Assert(guard()?));
                self.exclude(&mut postponed, right)?;
                branch.todo.push(Task::Assert(right));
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
        config: &Config,
        id: NodeId,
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

    fn set(branch: &mut Branch, id: NodeId, counter: Counter) {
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
    fn exclude(&self, branch: &mut Branch, operand: NodeId) -> Result<(), AutomatonError> {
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
    fn add_shift(&self, next: &mut Next, core: NodeId, delay: u64) -> Result<(), AutomatonError> {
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
