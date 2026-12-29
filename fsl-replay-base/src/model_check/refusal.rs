// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refusals of EN-1 and of the kernel code it shares with the other
//! engines (ADR-040 D-6): the retained graph and the fair walk return them,
//! so they sit below every engine.

use super::spill::SpillStorageError;
use crate::model_check::item::ItemRefusal;
use crate::proof_result::SymmetryRefusal;
use filament_checked::model::hyper::HyperForm;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::PropertyForm;
use fsl_eval::automaton::{AutomatonError, KeyRefusal};
use fsl_eval::simulation::model::{ClauseOutcome, ModelKeyError};
use fsl_eval::simulation::protocol::{ProtocolFairnessError, ProtocolRefusal, UnboundCapacity};
use fsl_eval::simulation::{
    ExpansionFailure, NativeExpansionProviderStop, NativeIrUnsupported, NativeSourceLocus,
    RequiresBound,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_semantics::family::ClassifyFailure;
use fsl_semantics::model::observation::AdmissionFailure;

/// Why EN-1 refused a liveness clause, or could not settle one it explored.
#[derive(Debug, thiserror::Error)]
pub enum LivenessRefusal {
    /// The clause has no property automaton.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// A fairness constraint names an operation the subject does not admit.
    #[error("the fairness constraint on `{name}` names an operation the subject does not declare")]
    UnknownOperation {
        /// The operation's resolved name.
        name: String,
    },
}

/// Why [`check_hyper`] explored nothing, or built no counterexample
/// (FR-176, FR-177).
#[derive(Debug, thiserror::Error)]
pub enum HyperRefusal {
    /// The clause is not an HP-2, HP-3 or HP-6 clause.
    #[error(
        "EN-1 decides a universal (HP-2), forall-exists safety (HP-3) or projection-aligned (HP-6) hyperproperty here, not {form:?}"
    )]
    FormNotDecided {
        /// The clause's form.
        form: Option<HyperForm>,
    },
    /// The clause is not an HP-5 clause.
    #[error("EN-1 decides a single-existential (HP-5) hyperproperty here, not {form:?}")]
    NotSingleExistential {
        /// The clause's form.
        form: Option<HyperForm>,
    },
    /// The request does not supply one subject per alias of the clause.
    #[error("the clause names {expected} model aliases and the request supplies {found} subjects")]
    SubjectCount {
        /// The clause's distinct aliases.
        expected: usize,
        /// The subjects supplied.
        found: usize,
    },
    /// The negated body has no property automaton.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// An undefined evaluation of an HP-3 clause's universal side at a state
    /// whose witness set is empty: no existential tuple is left to give the
    /// counterexample a path for the existential variables, and FR-177 states
    /// no verdict for it.
    #[error(
        "an undefined evaluation on the universal side of an HP-3 clause names no existential path"
    )]
    NoPartnerPath,
    /// The selected state constraint has no value at a component state; FR-174
    /// states no verdict for it.
    #[error("the state constraint has no value at a component state: {cause:?}")]
    ConstraintUndefined {
        /// Why it has no value.
        cause: fsl_eval::temporal::UndefinedCause,
    },
    /// A fairness constraint names an operation its variable's subject does
    /// not declare.
    #[error("the fairness constraint on `{name}` names an operation the subject does not declare")]
    UnknownOperation {
        /// The operation's resolved name.
        name: String,
    },
}

/// Why [`check_model`] explored nothing (FR-126).
#[derive(Debug, thiserror::Error)]
pub enum ModelCheckRefusal {
    /// FR-126: the requested worker count is zero.
    #[error("invalid_runtime_input/invalid-value: model-check workers must be nonzero")]
    Workers,
    /// FSpec FR-828-AC-6: a step read cannot be resolved for this subject.
    #[error(
        "invalid_runtime_input/invalid-value: step read `{read}` is unavailable for this subject"
    )]
    StepReadUnavailable {
        /// The checked field and node identity the subject cannot resolve.
        read: String,
    },
    /// FR-126-AC-33/35: zero is not a valid spill-memory ceiling.
    #[error("invalid_runtime_input/invalid-value: spill memory ceiling must be positive")]
    SpillMemoryCeiling,
    /// FR-331: fingerprint and spill options are scoped to temporal and
    /// state-model invariant EN-1 searches.
    #[error("invalid_runtime_input/invalid-value: fingerprint and spill options are unsupported for this EN-1 item")]
    SearchOptionsUnsupported,
    /// Scratch creation, I/O, verification or cleanup failed during spill.
    #[error(transparent)]
    SpillStorage(#[from] SpillStorageError),
    /// FR-106's admission of the subject's `ModelSystem` failed.
    #[error("the subject's model system did not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// FR-336: a root of the subject remains unbounded after EN-1 applies any
    /// matching state-field integer-range proof bounds. The refusal names
    /// each unbounded root's `NodeKey` (as the key of
    /// [`RequiresBound::domains`]) and is returned before any state is
    /// explored.
    #[error("the subject has an unbounded root and requires a bound")]
    RequiresBound(RequiresBound),
    /// FSpec FR-785: the protocol subject's capacity binding leaves these
    /// capacity names unbound; requires-bound, before any state is explored.
    #[error("the protocol subject leaves a symbolic capacity unbound and requires a bound")]
    UnboundCapacity(Vec<UnboundCapacity>),
    /// FR-101's pre-check could not classify the subject's extent.
    #[error("the subject's extent could not be classified: {0:?}")]
    Extent(Box<ClassifyFailure>),
    /// The subject's protocol system does not build (FR-205).
    #[error(transparent)]
    Protocol(ProtocolRefusal),
    /// The refinement's authenticated abstract owner did not open.
    #[error("the refinement subject did not admit: {0:?}")]
    RefinementSubject(Box<crate::refinement::vocabulary::ProtocolSystemsRefusal>),
    /// The race-freedom item (FR-224) over a model subject, which has no
    /// memory model and so no data race.
    #[error("the race-freedom item is decided over a protocol subject only")]
    RaceOverModel,
    /// FR-951's invariant item over a protocol subject: an invariant item
    /// is decided over a model subject.
    #[error("the invariant item is decided over a model subject only")]
    InvariantOverProtocol,
    /// FR-730's loop-proof item over a model subject.
    #[error("a loop-proof item is decided over a protocol subject only")]
    LoopProofOverModel,
    /// The request selected a different protocol from the checked subject.
    #[error("concrete protocol binding differs from the refinement declaration")]
    ConcreteProtocolMismatch,
    /// The clause's property form is not one this engine decides yet: a
    /// liveness clause (TP-4), a refinement-form clause (ADR-020 decides a
    /// refinement as its own item), or a clause with no property form.
    #[error("EN-1 does not decide the property form {form:?} yet")]
    FormNotDecided {
        /// The clause's property form.
        form: Option<PropertyForm>,
    },
    /// A `holds` condition of the clause reads a capture (FR-337 "Capture
    /// observation"): FR-338's automaton-state keys carry no capture vector, so
    /// the engine returns no verdict (the standing decision of QSL-1092) and
    /// explores no state.
    #[error("a `holds` condition of clause `{clause}` reads the capture `{capture}`")]
    CaptureRead {
        /// The clause's name.
        clause: String,
        /// The first capture, in source order, that a `holds` condition reads.
        capture: String,
    },
    /// The clause has no property automaton: a past operator over a future
    /// one, or more atoms than a letter holds.
    #[error("the clause has no property automaton: {0}")]
    Translation(AutomatonError),
    /// A `holds` evaluation was refused, or completed no Boolean with none
    /// undefined, so the position has no letter (QSL-1039): for example an
    /// authored population bound exceeded (FR-380).
    #[error("a `holds` evaluation was refused: {0:?}")]
    AtomRefused(ClauseOutcome),
    /// A `holds` evaluation had a shared semantic incomplete cause; retain it
    /// as an incomplete terminal cause rather than converting it to refusal.
    #[error("a `holds` evaluation has a family semantic incomplete cause")]
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The request refused retaining the original graph stop for its sibling outcomes.
    #[error("graph stop retention refused: {failure:?}")]
    GraphStopRetention {
        /// The original stop, with its untouched native cause and limit.
        original: Box<crate::proof_result::state_graph_record::RunEnd>,
        /// The actual originating request admission refusal.
        failure: filament_exact::Stop,
    },
    /// A state the check reached cannot be observed, so its `holds` atoms
    /// have no reading (QSL-1039).
    #[error("a state cannot be observed: {0:?}")]
    StateUnobservable(ExpansionFailure),
    /// A state or transition identity has no canonical encoding.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
    /// An automaton state key has no canonical encoding within the identity
    /// byte budget.
    #[error(transparent)]
    Key(#[from] KeyRefusal),
    /// A model key operation stopped with its original typed cause.
    #[error(transparent)]
    KeyConstruction(ModelKeyError),
    /// The item has no canonical translation.
    #[error(transparent)]
    Item(ItemRefusal),
    /// A liveness clause this engine does not decide yet, or whose proof it
    /// cannot certify yet.
    #[error(transparent)]
    Liveness(#[from] LivenessRefusal),
    /// A hyper clause EN-1 does not decide, or whose subjects the request
    /// does not supply (FR-176).
    #[error(transparent)]
    Hyper(#[from] HyperRefusal),
    /// FR-151: a symmetry declaration is malformed.
    #[error(transparent)]
    Symmetry(SymmetryRefusal),
    /// FR-158 "Resolution": the request's constraint names no checked `at
    /// current` state clause of the package
    /// (`invalid_runtime_input`/`invalid-value`).
    #[error("invalid_runtime_input/invalid-value: no state constraint {name}")]
    UnknownConstraint {
        /// The request's constraint name.
        name: String,
    },
    /// FR-155: partial-order reduction needs a footprint of an atom or a
    /// state constraint that reads through a form FSpec FR-383 gives no
    /// rule for.
    #[error(transparent)]
    Footprint(#[from] fsl_eval::simulation::model::FootprintError),
    /// A refinement whose abstract side is a protocol clause: the engine
    /// decides no abstract protocol step yet (FR-148)
    /// (`unsupported_construct/not-yet-implemented`).
    #[error(
        "unsupported_construct/not-yet-implemented: EN-1 does not decide a refinement over an abstract protocol subject yet"
    )]
    ProtocolAbstractSide,
    /// An invariant of the engine or the subject broke.
    #[error("model check broke invariant {0:?}")]
    Fault(InternalFault),
    /// A compiled native provider failed operationally. This is not a model
    /// stop or finding; the provider's candidate identity remains available
    /// to the caller for diagnosis and the result is never settled as semantic.
    #[error("compiled native provider failed at candidate {0:?}")]
    NativeProvider(NativeExpansionProviderStop),
    /// A checked model construct is outside the admitted native profile. The
    /// source location and refusal family are retained before search starts.
    #[error("native model profile refuses {kind:?} at {locus:?}")]
    NativeUnsupported {
        /// Typed source-profile refusal.
        kind: NativeIrUnsupported,
        /// Authenticated checked source occurrence.
        locus: NativeSourceLocus,
    },
}

impl From<ProtocolFairnessError> for ModelCheckRefusal {
    fn from(error: ProtocolFairnessError) -> Self {
        match error {
            ProtocolFairnessError::UnknownOperation { name } => {
                LivenessRefusal::UnknownOperation { name }.into()
            }
            ProtocolFairnessError::UnknownProtocolTarget { .. } => {
                ModelCheckRefusal::Fault(InternalFault::new(
                    "model-check",
                    "s3-protocol-fairness-target-remains-resolved",
                ))
            }
            ProtocolFairnessError::Encoding(_) => ModelCheckRefusal::Fault(InternalFault::new(
                "model-check",
                "a-fairness-member-encodes",
            )),
        }
    }
}
