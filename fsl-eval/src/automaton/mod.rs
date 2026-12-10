// SPDX-License-Identifier: AGPL-3.0-or-later
//! The property-automaton kernels (ADR-018 SM-6, §12; ADR-011 §6.1 layer 5):
//! what `fsl-analyze`'s model checker and the layer-6 certificate checkers
//! both build on, so neither depends on the other.
//!
//! This module owns the automaton data, the algorithms over it and the
//! translation of a checked temporal clause into these automata.
//!
//! - [`Gba`] is a generalized Büchi automaton over [`Letter`]s: state 0 is
//!   the automaton's initial state, a transition carries a [`Guard`], and
//!   each acceptance set is a set of states. With no acceptance set it is a
//!   safety automaton.
//! - [`Monitor`] is the deterministic bad-prefix monitor of a safety
//!   automaton (ADR-018 SM-6), read lazily through [`SafetyAutomaton`]: the
//!   subset construction over the states from which some infinite run
//!   exists, each state's viability decided when a step first meets it, whose
//!   one rejecting state is the empty subset. A deterministic automaton gives
//!   the bounded profile's finite monitor through the same type.
//! - [`Numbering`] numbers states in the order the caller reaches them, under
//!   the `max_automaton_states` bound (ADR-018 IV-6), with checked
//!   arithmetic. The number is storage local to one explored graph and never
//!   a state's identity (ADR-018 §12); [`PropertyAutomaton::state_key`]
//!   encodes a reached configuration independently of that number.
//! - [`translate`] builds a [`PropertyAutomaton`] from a checked temporal
//!   clause (ADR-018 SM-6): a deterministic finite monitor for a bounded
//!   clause, the automaton of an infinite-trace safety formula for the
//!   bad-prefix monitor, and a [`Gba`] of the negation of a liveness formula.
//!   Past operators are tracked as automaton state, and an interval operator
//!   keeps the counters below (IV-3).
//!   [`translate_counted`] reads the steps of a protocol subject by kind
//!   (ADR-027 PB-3): the letter gains an atom for a step that does not count,
//!   and the counters and shifts advance only on counted steps.
//! - The counters ([`DeadlineCounter`], [`ExtentCounter`], [`PastAgeCounter`],
//!   [`ShiftCounter`], [`EventuallyWindows`], [`AlwaysOffsets`]) are ADR-018
//!   IV-3's counter construction for interval operators: one counter per
//!   occurrence for a lower bound of 0, and sets of open windows or offsets
//!   otherwise.
//! - [`WindowClaim`] is FR-242's TT-2 `BoundedWindow` claim automaton over
//!   time stamps, which the zone search and the zone certificate checker
//!   both build.
//! - [`SafetyTranslation`] and [`BoundedTranslation`] are FR-338's canonical
//!   translations of the safety items and the bounded single-interval clauses
//!   EN-1 decides, whose states have the order-independent
//!   [`AutomatonStateKey`] the closure certificate carries.

mod bounded;
mod capture_vector;
mod counters;
mod dnf;
mod error;
mod formula;
mod gba;
mod key;
mod key_buchi;
mod key_state;
mod letter;
mod monitor;
mod numbering;
mod past;
mod policy;
mod qualified_bounded;
mod state;
mod timed_claim;
mod timed_window;

#[cfg(feature = "test-support")]
/// Differential test support for checked timed-claim formulas.
pub use timed_claim::test_support as timed_claim_test_support;
#[cfg(feature = "test-support")]
/// Differential test support for checked timed-window formulas.
pub use timed_window::test_support as timed_window_test_support;
mod translate;

pub use bounded::{
    bounded_shape, closure_shape, BoundedKind, BoundedState, BoundedTranslation, OnEachStep,
};
pub use capture_vector::{capture_value_json, is_step_capture};
pub use counters::{
    AlwaysOffsets, CountedStep, DeadlineCounter, EventuallyWindows, Expired, ExtentCounter,
    PastAgeCounter, ShiftCounter, Violated,
};
pub use error::AutomatonError;
pub use fsl_eval_kernel::automaton::capture_vector::{
    capture_lanes_supported, CaptureBound, CaptureVector, CapturedLane,
};
pub(crate) use fsl_eval_kernel::automaton::key::{canonical_key_value, canonical_state_key_value};
pub use fsl_eval_kernel::automaton::key::{
    invariant_atom, is_safety_translated, is_safety_translated_from_source, AutomatonStateKey,
    ContextActivation, ContextBinding, ContextBindingValue, ContextRoot, KeyRefusal, NotTranslated,
    SafetyItem, SafetyState, SafetyStates, SafetyTranslation, StateContext, SubjectKind,
    TranslationRefusal, AUTOMATON_STATE_KEY_V1,
};
pub use fsl_eval_kernel::automaton::key_state::{
    Configuration, DistanceBucket, HistoryOperand, Obligation, Occurrence, PastMemory,
    PastOperator, Polarity, Window,
};
pub use gba::{Gba, GbaBuilder, Transition};
pub use key_buchi::{BuchiPhase, BuchiState, BuchiStates};
pub use letter::{Atom, Guard, Letter, MAX_ATOMS};
pub use monitor::{Monitor, SafetyAutomaton};
pub use numbering::{Interned, Numbering};
pub use policy::{PolicyContext, PolicyState, PolicyStateCode, PolicyStateError, StepPolicy};
pub use qualified_bounded::{QualifiedBoundedError, QualifiedBoundedMonitor};
pub use state::StateId;
pub use timed_claim::{
    has_timed_interval, position_automaton, ClockedEdge, PositionAutomaton, TimedClaim,
};
pub use timed_window::{
    bounded_formula_verdict, bounded_window_verdict, Atoms, Read, Stamp, Undefined, WindowAtomStop,
    WindowClaim, WindowFault, WindowRefusal, WindowState,
};
pub(crate) use translate::UNMETERED;
pub use translate::{
    translate, translate_body, translate_counted, translate_itself, translate_negation,
    translate_per_activation, translate_position_clause, translate_position_negation, AtomSymmetry,
    AutomatonKind, PropertyAutomaton,
};
