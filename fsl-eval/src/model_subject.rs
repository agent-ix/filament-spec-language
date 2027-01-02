// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-125 (ADR-018 SM-2, SM-3, LA-2): the model subject of a temporal item,
//! and the seam through which a model check reads a clause's letter.
//!
//! A subject is FR-120's simulation request (the S4 package, its domain
//! packages and snapshot provision, the initial states, the universes and
//! the expansion limits and value limits) together with any proof
//! bounds, which qualify the item's identity. EN-1 applies a matching
//! integer range to a state-field root during admission and exploration
//! (FR-281-AC-22); other simulation callers leave roots unbounded.
//!
//! A behaviour's position `i` is the state its `i`-th step reached, observed
//! by FR-120's synthesized state observation. The `holds` atoms of a clause
//! are read at a position through [`ModelLetters`], the seam to the one
//! clause evaluator (FR-107), as the trace evaluator reads them through
//! [`crate::temporal::TemporalLetters`].

use std::{borrow::Cow, collections::BTreeSet, sync::Arc};

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::{CaptureSite, FormulaNodeId};
use filament_exact::{Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::bound::ProofBound;
use fsl_semantics::model::footprint::{FootprintDerivationError, SymbolicLocation};
use ix_trace_rs::implements;

use crate::automaton::{Atom, Letter};
use crate::context::EvalContext;
use crate::simulation::model::{
    BorrowedPredicateError, BoundPredicateReader, ClauseOutcome, ModelSimState,
    ModelSimulationRequest, PreparedClauseLetters,
};
use crate::simulation::protocol::{ResolvedMemory, StepReads};
use crate::simulation::ExpansionFailure;
use crate::temporal::{AtomReading, CaptureReading, LetterStop, UndefinedCause};

/// The current letter demanded by a specialist timed property machine.
#[derive(Clone, Copy)]
pub struct TimedLetterPlan<'a> {
    /// The letter slot for a checked activation guard, if present.
    pub guard: Option<Atom>,
    /// Capture sites admitted by the timed route.
    pub captures: CaptureSite,
    /// Whether the current position is the origin.
    pub initial: bool,
    /// Checked atom occurrences in the timed machine's letter order.
    pub atoms: &'a [FormulaNodeId],
}

/// The original checked location of a timed letter without a Boolean value.
#[derive(Clone, Debug)]
pub enum TimedLetterLocus {
    /// The activation guard.
    Activation,
    /// A capture initializer in declaration order.
    Capture(String),
    /// An original checked holds occurrence.
    Atom(FormulaNodeId),
}

/// One complete position letter or its first undefined reading.
#[derive(Clone, Debug)]
pub enum TimedLetter {
    /// All atoms required by this timed position were defined.
    Defined(Letter),
    /// The first undefined evaluation and its original checked locus.
    Undefined(TimedLetterLocus, UndefinedCause),
}

/// An authenticated materialized visit issued by the model or protocol producer.
pub struct C4MaterializedPosition<'a> {
    pub(crate) issuer: &'a Arc<()>,
    pub(crate) row: Cow<'a, ModelSimState>,
    pub(crate) step: Option<Arc<fsl_semantics::model::object_environment::StepPosition>>,
}

/// The checked clause preparation admitted to read one producing model checkout.
pub struct C4MaterializedRead<'a> {
    pub(crate) issuer: &'a Arc<()>,
    pub(crate) receiver: &'a Arc<()>,
    pub(crate) clause: &'a filament_checked::model::temporal::CheckedTemporalClause,
}

/// Read the single atom demanded by a timed invariant or window position.
pub fn read_timed_atom(
    letters: &dyn ModelLetters,
    atom: FormulaNodeId,
    instance: &ModelInstance,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<AtomReading, AtomStop> {
    let plan = TimedLetterPlan {
        guard: None,
        captures: CaptureSite::Never,
        initial: false,
        atoms: std::slice::from_ref(&atom),
    };
    Ok(
        match letters.read_timed_position(plan, instance, state, ctx)? {
            TimedLetter::Defined(letter) if letter.bits() == 0 => AtomReading::False,
            TimedLetter::Defined(letter) if letter.bits() == 1 => AtomReading::True,
            TimedLetter::Undefined(TimedLetterLocus::Atom(demanded), cause) if demanded == atom => {
                AtomReading::Undefined(cause)
            }
            _ => {
                return Err(
                    InternalFault::new("model-letters", "timed-single-atom-reading").into(),
                );
            }
        },
    )
}

/// FR-125's model subject.
pub struct ModelSubject<'a> {
    /// FR-120's request: package, provisions, initial states, universes,
    /// expansion limits and value limits.
    pub simulation: ModelSimulationRequest<'a>,
    /// The ADR-014 B-4 proof bounds the item is qualified by.
    pub proof_bounds: Vec<ProofBound>,
}

/// FR-205 (ADR-027 PS-1): a protocol subject, a model subject together with
/// one checked protocol clause of its package and the clause's bindings.
#[derive(Clone)]
pub struct ProtocolSubjectData<Model> {
    /// The model subject the protocol's roles act on.
    pub model: Model,
    /// The declared name of one protocol clause of the subject's package.
    pub protocol: String,
    /// The selected object for a reference-typed `over` parameter, by
    /// population and key. For a finite non-reference `over` type, the
    /// stepper ranges over that type's domain and does not use this object.
    pub over: ModelInstance,
    /// A binding for each static role.
    pub roles: Vec<RoleBinding>,
    /// FSpec FR-785: a binding for each `symbolic(<name>)` queue capacity of
    /// the clause, part of the subject like the role bindings.
    pub capacities: Vec<CapacityBinding>,
    /// The resolved memory model of each outermost `parallel` (FR-219,
    /// ADR-027 SE-4): part of the subject, and so of the obligation
    /// identity.
    pub memory: ResolvedMemory,
}

/// FR-205's protocol subject over the producer's model input.
pub type ProtocolSubject<'a> = ProtocolSubjectData<ModelSubject<'a>>;

/// One symbolic capacity's binding (FSpec FR-785): the name a queue's
/// `symbolic(<name>)` capacity uses and its value.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CapacityBinding {
    /// The capacity name.
    pub name: String,
    /// The bound value: the queue holds at most this many entries.
    pub value: u64,
}

/// One static role's binding (ADR-027 PS-1): the role and the identity of
/// the domain package whose model plays it.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct RoleBinding {
    /// The role's declared name.
    pub role: String,
    /// The domain package identity of the model bound to it.
    pub model: String,
}

/// FR-125 Instancing: one instance of a clause's `over` parameter, a key
/// of a population that admits the parameter's type. The key alone identifies
/// the instance: the population is the one the key was first listed by, which
/// reads and reductions use, and is part of no obligation identity, key
/// context or written binding (`ModelSystem::written_reference` writes those).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ModelInstance {
    /// The population's declaration key.
    pub population: DeclarationKey,
    /// The key in the population's universe.
    pub key: String,
}

/// Why [`ModelLetters::atom`] gives no reading: the check reaches no truth
/// value for the position (QSL-1039).
#[derive(Debug)]
pub enum AtomStop {
    /// The operation canonical identity byte allowance or allocator stopped observation.
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// The kernel stopped the state's observation or the evaluation: a value
    /// limit, a storage limit or a cancellation, carried unchanged (ADR-014
    /// TR-5).
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// The clause produced a semantic incomplete result rather than a kernel
    /// stop (FR-090-AC-27).
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    /// The `holds` evaluation was refused, or completed no Boolean, with
    /// none undefined: for example an authored population bound exceeded
    /// (FR-380) or a population a snapshot does not list complete.
    Refused(Box<ClauseOutcome>),
    /// The state cannot be observed.
    Unobservable(ExpansionFailure),
    /// An invariant of the letters broke: the atom is no `holds` atom of the
    /// clause, the instance names no reference, or the evaluator faulted.
    Fault(InternalFault),
}

impl From<Stop> for AtomStop {
    fn from(stop: Stop) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(record) => Self::Stopped(record),
            ExpansionFailure::Allocation { requested_bytes } => {
                Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: requested_bytes,
                })
            }
            ExpansionFailure::Fault(_) | ExpansionFailure::NativePredicateProvider(_) => {
                Self::Fault(InternalFault::new(
                    "model-letters",
                    "stopped-outcome-is-a-stop",
                ))
            }
        }
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for AtomStop {
    fn from(record: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Stopped(record)
    }
}

impl From<crate::simulation::ExpansionFailure> for AtomStop {
    /// A bound, storage or cancellation stop met while a state is read is that
    /// stop. Only another failure leaves the state unobservable.
    fn from(failure: crate::simulation::ExpansionFailure) -> Self {
        match failure {
            ExpansionFailure::Stopped(record) => Self::Stopped(record),
            failure => Self::Unobservable(failure),
        }
    }
}

impl From<InternalFault> for AtomStop {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<filament_eval::CallFailure> for AtomStop {
    fn from(failure: filament_eval::CallFailure) -> Self {
        match failure {
            filament_eval::CallFailure::Storage { stop, .. } => Self::from(stop),
            filament_eval::CallFailure::Fault(fault) => Self::Fault(fault),
            filament_eval::CallFailure::Cancelled(cause) => {
                Self::Stopped(fsl_foundation::stop_record::StopRecord::interruption(cause))
            }
            _ => Self::Fault(InternalFault::new(
                "model-letters",
                "call-failure-is-not-a-canonical-stop",
            )),
        }
    }
}

/// The invariant a refused `holds` atom breaks where the atom may not be
/// refused, named by the kind of outcome so that the diagnostic keeps it.
#[implements("FR-090-AC-27")]
pub fn refused_invariant(outcome: &ClauseOutcome) -> &'static str {
    match outcome {
        ClauseOutcome::Allocation { .. } => "a-native-allocation-is-a-physical-stop",
        ClauseOutcome::KernelRefused(_) => "a-holds-atom-is-not-kernel-refused",
        ClauseOutcome::FamilyRefused(_) => "a-holds-atom-is-not-family-refused",
        ClauseOutcome::NotBoolean => "a-holds-atom-completes-a-boolean",
        ClauseOutcome::Stopped(_) | ClauseOutcome::KernelStopped(_) => {
            "a-holds-atom-evaluation-completes"
        }
        ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
            "a-holds-atom-refusal-is-a-refusal"
        }
        ClauseOutcome::FamilyIncomplete(_) => "a-holds-atom-is-semantically-incomplete",
    }
}

impl From<AtomStop> for LetterStop {
    /// A trace letter has no refusal, so a refused or unobservable atom is a
    /// fault of the letter. A kernel stop keeps its `Stop` inside the native
    /// outcome the letter carries, never a fault.
    #[implements("FR-090-AC-27")]
    fn from(stop: AtomStop) -> Self {
        match stop {
            AtomStop::Encoding(error) => Self::Encoding(error),
            AtomStop::Stopped(stop) => {
                Self::NativeConstruction(Box::new(ClauseOutcome::KernelStopped(stop)))
            }
            AtomStop::FamilyIncomplete(cause) => Self::FamilyIncomplete(cause),
            AtomStop::Fault(fault) => Self::Fault(fault),
            AtomStop::Refused(outcome)
                if matches!(
                    outcome.as_ref(),
                    ClauseOutcome::Allocation { .. } | ClauseOutcome::KernelStopped(_)
                ) =>
            {
                Self::NativeConstruction(outcome)
            }
            AtomStop::Refused(outcome) => Self::Fault(InternalFault::new(
                "model-letters",
                refused_invariant(&outcome),
            )),
            AtomStop::Unobservable(ExpansionFailure::Allocation { requested_bytes }) => {
                Self::NativeConstruction(Box::new(ClauseOutcome::Allocation {
                    requested: requested_bytes,
                    location: None,
                }))
            }
            AtomStop::Unobservable(stop) => Self::Fault(InternalFault::new(
                "model-letters",
                if stop.is_internal_failure() {
                    "a-state-is-observable"
                } else {
                    "a-state-observation-completes"
                },
            )),
        }
    }
}

/// Reads the letter of a clause over a model subject at one state: the
/// value of each `holds` atom for one instance of the clause's `over`
/// parameter (ADR-018 UE-1, FSpec FR-361's `over` binding). The instances
/// are derived from the subject's universes
/// ([`crate::simulation::model::ModelSystem::instances`]), never supplied
/// here.
pub trait ModelLetters {
    /// Borrow the checked clause used by this position reader. Execution
    /// routes can compile predicates only from the preparation that reads them.
    fn prepared_clause(&self) -> Option<&PreparedClauseLetters<'_, '_>> {
        None
    }

    /// Scope C4 to one materialized observation supplied by the model owner.
    fn with_c4_position(
        &self,
        _authority: &C4MaterializedRead<'_>,
        _instance: &ModelInstance,
        _position: C4MaterializedPosition<'_>,
        _ctx: &mut EvalContext<'_>,
        _visit: &mut dyn FnMut(&mut BoundPredicateReader<'_, '_, '_, '_>),
    ) -> Result<(), BorrowedPredicateError> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "materialized-c4-position-reader-disconnected",
        ))
        .into())
    }

    /// Carry an original C4 failure through the subject's typed stop channel.
    fn c4_stop(&self, error: BorrowedPredicateError) -> AtomStop {
        match error {
            BorrowedPredicateError::Atom(stop) => stop,
            BorrowedPredicateError::Expansion(stop) => stop.into(),
            _ => AtomStop::Fault(InternalFault::new("model-letters", "materialized-c4-read")),
        }
    }

    /// Read a timed claim's requested letter under one observation binding.
    ///
    /// The caller owns the timed automaton and its requested atom table.
    fn read_timed_position(
        &self,
        _plan: TimedLetterPlan<'_>,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<TimedLetter, AtomStop> {
        Err(InternalFault::new("model-letters", "timed-position-reader-disconnected").into())
    }

    /// Admit the live state before reading a generated or replayed letter.
    fn begin_position(
        &self,
        _state: &ModelSimState,
        _ctx: &EvalContext<'_>,
    ) -> Result<(), AtomStop> {
        Ok(())
    }

    /// Read a generated position's admission, preserving a bound refusal and its position.
    fn begin_temporal_position(
        &self,
        state: &ModelSimState,
        position: crate::temporal::TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), LetterStop> {
        self.begin_position(state, ctx).map_err(|stop| match stop {
            AtomStop::Refused(outcome) => match *outcome {
                ClauseOutcome::KernelRefused(refusal) => LetterStop::PopulationRefused {
                    at: position,
                    refusal,
                },
                outcome => AtomStop::Refused(Box::new(outcome)).into(),
            },
            stop => stop.into(),
        })
    }

    /// The `holds` atom `atom` for `instance` at `state`, evaluated under `ctx`.
    /// The implementation reads the bound parameter as the state's own
    /// reference to the object held under the instance's key by the first
    /// population that overlaps the parameter's type and holds there an
    /// object conforming to it (FR-125 Instancing: the key identifies the
    /// instance, not its population); where no overlapping population does,
    /// the read is `absent-key` undefined. A kernel stop is
    /// `Err(AtomStop::Stopped)`; a refused evaluation, an unobservable
    /// state and a broken invariant are the other [`AtomStop`]s, never a
    /// reading and never a panic.
    ///
    /// # Errors
    ///
    /// [`AtomStop`], as above.
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop>;

    /// The `when` condition of the clause's guarded `on each` activation for
    /// `instance` at `state`, over `ctx`: true where the position
    /// activates the clause, false where it does not, undefined where the
    /// condition has no value. The engine calls it only for a clause whose
    /// activation has a condition, at each position the clause's monitor
    /// reads. The `over` parameter and the trigger binder are both the
    /// instance's object. The stops are those of [`Self::atom`]: a kernel
    /// stop is `Err(AtomStop::Stopped)`, never a reading. The reading is
    /// as invariant under a symmetry of the subject as a `holds` atom's
    /// (FR-151).
    ///
    /// # Errors
    ///
    /// [`AtomStop`], as for [`Self::atom`].
    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop>;

    /// FR-337 "Capture observation": fix the clause's captures for `instance`
    /// at `state`, an activation position, over `ctx`: each initializer
    /// in source order through the clause evaluator, once, with the `over`
    /// parameter and the trigger binder both the instance's object and each
    /// earlier capture bound to its value. The engine calls it at position 0
    /// of an `on origin` clause and at each position an `on each` clause
    /// activates (its guard, when it has one, read true), and only for a
    /// clause with a capture. The stops are those of [`Self::atom`].
    ///
    /// The default fails closed: letters that do not read captures stop with
    /// a fault rather than treat a capture as defined. The engines ask only
    /// for a clause that declares one.
    ///
    /// # Errors
    ///
    /// [`AtomStop`], as for [`Self::atom`].
    fn captures(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<CaptureReading, AtomStop> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-of-a-captured-clause-read-its-captures",
        )))
    }

    /// FR-337 "Capture observation": the first capture, by its index in source
    /// order, that a `holds` condition of the clause reads. The engine refuses
    /// such a clause (`ModelCheckRefusal::CaptureRead`) before it explores a
    /// state.
    fn captured_read(&self) -> Option<usize> {
        None
    }

    /// FR-337 "Capture observation": every capture, by its index in source
    /// order, that a `holds` condition of the clause reads. The engine keys
    /// the clause's obligations by these captures' values (FR-338 "Capture
    /// vectors and bound instances") when each is keyable, and refuses it
    /// (`ModelCheckRefusal::CaptureRead`) when one is not.
    fn captured_reads(&self) -> Vec<usize> {
        self.captured_read().into_iter().collect()
    }

    /// FR-337 "Capture observation": [`Self::captures`], also returning the
    /// values the captures fixed, in source order, for the obligation the
    /// engine keys by them. The default fails closed.
    ///
    /// # Errors
    ///
    /// [`AtomStop`], as for [`Self::atom`].
    fn capture_values(
        &self,
        _instance: &ModelInstance,
        _state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<(CaptureReading, Vec<Value>), AtomStop> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-of-a-captured-clause-read-their-capture-values",
        )))
    }

    /// FR-338 "Capture vectors and bound instances": [`Self::atom`] read by
    /// an obligation whose captures fixed `captures` (source order, the
    /// values [`Self::capture_values`] returned). The default fails closed.
    ///
    /// # Errors
    ///
    /// [`AtomStop`], as for [`Self::atom`].
    fn atom_under(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        captures: &[Value],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        if captures.is_empty() {
            return self.atom(atom, instance, state, ctx);
        }
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-of-a-captured-clause-read-atoms-under-their-captures",
        )))
    }

    /// The canonical bytes of a captured `value` (a step identity framed by the
    /// letters, any other value by the model's value key), which key
    /// an obligation by the values its captures fixed (FR-338 "Capture
    /// vectors and bound instances"). The default fails closed.
    ///
    /// # Errors
    ///
    /// [`AtomStop::Fault`] when `value` has no canonical encoding.
    fn capture_key(&self, _value: &Value) -> Result<Vec<u8>, AtomStop> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-of-a-captured-clause-key-their-capture-values",
        )))
    }

    /// [`Self::capture_key`] of capture `index` of a lane whose bound instance has been
    /// removed (FR-338-AC-27): a step identity of a removed instance is read
    /// as `none` at every later position (FSpec FR-828), so a captured
    /// identity is kept by its presence only and two lifetimes coalesce.
    ///
    /// # Errors
    ///
    /// [`AtomStop::Fault`] when `value` has no canonical encoding.
    fn capture_dead_key(&self, _index: usize, _value: &Value) -> Result<Vec<u8>, AtomStop> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-of-a-captured-clause-key-their-capture-values",
        )))
    }

    /// Read captures whose step identity becomes irrelevant after removal.
    /// Letters without a source deadness proof conservatively keep all values.
    fn dead_capture_indices(&self) -> Vec<usize> {
        Vec::new()
    }

    /// FR-338's typed values of the captures a condition reads, in source
    /// order. A proven dead value is represented by `None` after removal.
    fn capture_vector_values(
        &self,
        _values: &[Value],
        _removed: bool,
    ) -> Result<Vec<Option<serde_json::Value>>, AtomStop> {
        Err(AtomStop::Fault(InternalFault::new(
            "model-letters",
            "letters-encode-their-read-capture-values",
        )))
    }

    /// FR-205-AC-17: the protocol step identities (FSpec FR-828) the clause
    /// reads, which a protocol check keeps apart in its cycle key. The
    /// default is for letters that read no step identity; letters of a
    /// checked clause report the reads of the clause.
    fn step_reads(&self) -> StepReads {
        StepReads::Unread
    }

    /// FSpec FR-828: fix the protocol position the next readings are taken
    /// at, `None` for a position with no step to read. The engine calls it
    /// before it reads a clause that reports step reads; the default is for
    /// letters that read none.
    fn at_step(&self, _position: Option<fsl_semantics::model::object_environment::StepPosition>) {}

    /// FR-156 "Atom footprints" for the activation: the locations the guarded
    /// activation's condition and the clause's capture initializers read,
    /// with the clause's `over` parameter as the receiver. A model check
    /// under partial-order reduction reads them for a clause whose activation
    /// reads the state alone.
    ///
    /// # Errors
    ///
    /// [`FootprintDerivationError::Refused`] when the condition reads through
    /// a form FSpec FR-383 gives no footprint rule, and
    /// [`FootprintDerivationError::Stopped`] when `ctx` stops the derivation.
    fn activation_reads(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;

    /// FR-156 "Atom footprints": the locations `atom` reads, with the
    /// clause's `over` parameter as the receiver. A model
    /// check under partial-order reduction instantiates them per instance;
    /// no other check reads them.
    ///
    /// # Errors
    ///
    /// [`FootprintDerivationError::Refused`] when the atom reads through a
    /// form FSpec FR-383 gives no footprint rule, and
    /// [`FootprintDerivationError::Stopped`] when `ctx` stops the derivation.
    fn reads(
        &self,
        atom: FormulaNodeId,
        ctx: &EvalContext<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintDerivationError>;
}

/// Builds a simulation atom stop carrying the stable internal-fault identity.
pub(crate) fn atom_stop(stage: &'static str, invariant: &'static str) -> AtomStop {
    AtomStop::Fault(crate::fault::identity(stage, invariant))
}
