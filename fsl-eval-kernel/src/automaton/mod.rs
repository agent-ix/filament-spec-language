//! Source-free property automata shared by FSL producer engines.

pub mod bounded;
pub mod capture_vector;
pub mod counters;
pub mod dnf;
pub mod error;
pub mod formula;
pub mod gba;
pub mod key;
pub mod key_buchi;
pub mod key_state;
pub mod letter;
pub mod monitor;
pub mod numbering;
pub mod past;
pub mod policy;
pub mod qualified_bounded;
pub mod state;
pub mod timed_claim;
pub mod timed_window;
pub mod translate;

#[cfg(feature = "test-support")]
/// Differential test support for checked timed-claim formulas.
pub use timed_claim::test_support as timed_claim_test_support;
#[cfg(feature = "test-support")]
/// Differential test support for checked timed-window formulas.
pub use timed_window::test_support as timed_window_test_support;

pub use bounded::{
    bounded_shape, closure_shape, BoundedKind, BoundedState, BoundedTranslation, OnEachStep,
};
pub use capture_vector::{capture_lanes_supported, CaptureBound, CaptureVector, CapturedLane};
pub use counters::{
    AlwaysOffsets, CountedStep, DeadlineCounter, EventuallyWindows, Expired, ExtentCounter,
    PastAgeCounter, ShiftCounter, Violated,
};
pub use error::AutomatonError;
pub use gba::{Gba, GbaBuilder, Transition};
pub use key::{
    invariant_atom, is_safety_translated, is_safety_translated_from_source, AutomatonStateKey,
    ContextActivation, ContextBinding, ContextBindingValue, ContextRoot, KeyRefusal, NotTranslated,
    SafetyItem, SafetyState, SafetyStates, SafetyTranslation, StateContext, TranslationRefusal,
    AUTOMATON_STATE_KEY_V1,
};
pub use key_buchi::{BuchiPhase, BuchiState, BuchiStates};
pub use key_state::{
    Configuration, DistanceBucket, HistoryOperand, Obligation, Occurrence, PastMemory,
    PastOperator, Polarity, Window,
};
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
    translate_per_activation, translate_position_clause, translate_position_negation,
    AtomSymmetry, AutomatonKind, PropertyAutomaton,
};
