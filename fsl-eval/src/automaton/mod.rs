// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for the source-free property automata in `fsl-eval-kernel`.

mod capture_vector;
mod key;
mod key_state;
mod policy;
mod policy_native;
mod timed_window;

pub use capture_vector::{capture_value_json, is_step_capture};
pub use fsl_eval_kernel::automaton::capture_vector::capture_lanes_supported;
pub use fsl_eval_kernel::automaton::{
    bounded_shape, closure_shape, has_timed_interval, invariant_atom, is_safety_translated,
    is_safety_translated_from_source, position_automaton, translate, translate_body,
    translate_counted, translate_itself, translate_negation, translate_per_activation,
    translate_position_clause, translate_position_negation, AlwaysOffsets, Atom, AtomSymmetry,
    AutomatonError, AutomatonKind, AutomatonStateKey, BoundedKind, BoundedState,
    BoundedTranslation, BuchiPhase, BuchiState, BuchiStates, CaptureBound, CaptureVector,
    CapturedLane, ClockedEdge, Configuration, ContextActivation, ContextBinding,
    ContextBindingValue, ContextRoot, CountedStep, DeadlineCounter, DistanceBucket,
    EventuallyWindows, Expired, ExtentCounter, Gba, GbaBuilder, Guard, HistoryOperand, Interned,
    KeyRefusal, Letter, Monitor, NotTranslated, Numbering, Obligation, Occurrence, OnEachStep,
    PastAgeCounter, PastMemory, PastOperator, Polarity, PositionAutomaton, PropertyAutomaton,
    QualifiedBoundedError, QualifiedBoundedMonitor, SafetyAutomaton, SafetyItem, SafetyState,
    SafetyStates, SafetyTranslation, ShiftCounter, StateContext, StateId, SubjectKind, TimedClaim,
    TimedClaimError, Transition, TranslationRefusal, Violated, Window, AUTOMATON_STATE_KEY_V1,
    MAX_ATOMS,
};
pub use timed_window::{
    bounded_formula_verdict, bounded_window_verdict, Atoms, Read, Stamp, Undefined, WindowAtomStop,
    WindowClaim, WindowFault, WindowRefusal,
};
pub use fsl_eval_kernel::automaton::{
    HistoryAssertion, HistoryAssertionOwner, HistoryBuchiState, HistoryDebt, HistoryMembership,
};

pub use policy::{PolicyContext, PolicyState, PolicyStateCode, PolicyStateError, StepPolicy};
pub(crate) use policy_native::subtract_policy_times;
pub use policy_native::{
    append_policy_stamp, append_policy_state, copy_policy_delay, copy_policy_integer,
    copy_policy_stamps, copy_policy_trace, grow_policy_storage, plan_clock_bound, plan_clock_ratio,
    plan_clock_scale, plan_stamps, policy_plan_quiescence, policy_states_equal,
    policy_tick_duration, policy_tick_trace, policy_timed_initial, retain_complete_plan_actions,
    retain_policy_trace, PolicyTraceIndex,
};
