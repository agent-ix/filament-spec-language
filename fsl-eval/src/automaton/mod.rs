//! Facade for the source-free property automata in `fsl-eval-kernel`.

mod capture_vector;
mod key;
mod key_state;
mod timed_window;

pub use capture_vector::{capture_value_json, is_step_capture};
pub use fsl_eval_kernel::automaton::{
    bounded_shape, closure_shape, has_timed_interval, position_automaton, translate,
    translate_body, translate_counted, translate_itself, translate_negation,
    translate_per_activation, translate_position_clause, translate_position_negation,
    AlwaysOffsets, Atom, AtomSymmetry, AutomatonError, AutomatonKind, BoundedKind, BoundedState,
    BoundedTranslation, BuchiPhase, BuchiState, BuchiStates, ClockedEdge, Configuration,
    CountedStep, DeadlineCounter, DistanceBucket, EventuallyWindows, Expired, ExtentCounter,
    Gba, GbaBuilder, Guard, HistoryOperand, Interned, Letter, Monitor, Numbering, Obligation,
    OnEachStep, Occurrence, PastAgeCounter, PastMemory, PastOperator, Polarity, PolicyContext,
    PolicyState, PolicyStateCode, PolicyStateError, PositionAutomaton, PropertyAutomaton,
    QualifiedBoundedError, QualifiedBoundedMonitor, SafetyAutomaton, SafetyItem, SafetyState,
    SafetyStates, SafetyTranslation, ShiftCounter, StateContext, StateId, StepPolicy, Transition,
    Violated, Window, MAX_ATOMS,
};
pub use timed_window::{
    bounded_formula_verdict, bounded_window_verdict, Atoms, Read, Stamp, Undefined,
    WindowAtomStop, WindowClaim, WindowFault, WindowRefusal, WindowState,
};
pub(crate) use fsl_eval_kernel::automaton::translate::UNMETERED;
#[cfg(feature = "test-support")]
pub use fsl_eval_kernel::automaton::{timed_claim_test_support, timed_window_test_support};
