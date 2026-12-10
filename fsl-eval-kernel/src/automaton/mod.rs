//! Source-free canonical automaton key data and encoders.

pub mod capture_vector;
pub mod key;
pub mod key_state;

pub use capture_vector::{capture_lanes_supported, CaptureBound, CaptureVector, CapturedLane};
pub use key::{
    invariant_atom, is_safety_translated, is_safety_translated_from_source, AutomatonStateKey,
    ContextActivation, ContextBinding, ContextBindingValue, ContextRoot, KeyRefusal, NotTranslated,
    SafetyItem, SafetyState, SafetyStates, SafetyTranslation, StateContext, SubjectKind,
    TranslationRefusal, AUTOMATON_STATE_KEY_V1,
};
pub use key_state::{
    Configuration, DistanceBucket, HistoryOperand, Obligation, Occurrence, PastMemory,
    PastOperator, Polarity, Window,
};
