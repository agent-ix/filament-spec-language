// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 (ADR-018 PC-3, PC-5, LA-3): the closure certificate EN-1 returns
//! with a safety proof, and [`check_closure`], the core's checker of it.
//!
//! The checker reads nothing from the engine but the certificate. It
//! re-admits the request's subject through `ModelSystem` (FR-120), rebuilds
//! each instance's canonical safety translation with `fsl-eval`'s code, and
//! recomputes every successor itself. It accepts exactly when, for every
//! instance of the item:
//!
//! - every initial product state is in the certificate (`InitialMissing`);
//! - every successor of a reached product state is in it
//!   (`SuccessorMissing`), so the reached set is closed under expansion;
//! - no reached product state is bad (`BadState`): its monitor state rejects,
//!   its letter is undefined, its expansion records `ContractUndetermined`,
//!   or, for the deadlock-freedom item alone, it is deadlocked (ADR-018
//!   DL-6), or, for the race-freedom item alone, a step into it completes a
//!   data race (FR-224).
//!
//! A subject with no initial state is refused: no behaviour is examined, so
//! no certificate of it is accepted. Admission polls the execution context at
//! every certificate entry and reads at most `max_states` entries per
//! instance. Before any key is used for membership, each certificate
//! state's key is admitted against one instance's context; a key no
//! instance admits (malformed, non-canonical, another item's, profile's or
//! activation's) rejects the whole certificate `ShapeMismatch` at the least
//! refused state, by model-state key octets then key octets. The checker
//! expands only model states the certificate holds, so its work is bounded
//! by the certificate. A budget or a cancellation stops it with the typed
//! `Stopped` cause, which is never an acceptance.
//!
//! Over a protocol subject whose memory model runs under a bound (ADR-025
//! MB-2), the checker expands under the request's bound. When a reached
//! state's expansion cut a step at it (MB-3), the reached set is closed
//! only under the bound: a check that otherwise passes returns
//! `MemoryBoundReached` with the distinct bound-limited model states, never
//! an acceptance (MB-4), and a state whose only steps were cut is a
//! boundary state, never a deadlock.
//!
//! Over an `activation on each` protocol the checker expands under the
//! request's `max_live_instances` (ADR-027 AE-4) alike: a reached state that
//! left an `activate` step unexpanded makes the reached set closed only
//! under the instance bound, and a check that otherwise passes returns
//! `InstanceBoundReached` with the distinct instance-limited model states
//! (after `MemoryBoundReached`), never an acceptance.
//!
//! A TP-3 clause, `on origin` or `on each`, guarded or not, over a model or a
//! protocol subject is closed over its bad-prefix monitor's states: the
//! checker rebuilds the monitor from the recompiled clause (counting steps by
//! kind over a protocol subject), keys each reached monitor state by its
//! viable elementary configurations (obligations, past memory, windows,
//! acceptance), and a terminal model state stutters until its product state
//! repeats. Over a protocol subject a clause with a future interval is also
//! searched for a fair cycle of uncounted steps among the product states
//! whose monitor state owes an interval eventuality, as a TP-2 clause is.
//!
//! TP-1 and deadlock freedom have no future interval, so FR-338's
//! non-progress acceptance check does not apply: they keep pure bad-prefix
//! closure. A bounded `eventually[0,u]` clause (TP-2) is closed over its
//! bounded monitor's states and counted distance. Over a protocol subject the
//! steps that do not count are recorded between the product states that hold
//! its debt open, and a component of them with a cycle fair under the
//! subject's scheduler constraints and the clause's own rejects the
//! certificate `WitnessFails` at the least product state of any fair
//! component, since that cycle is a behaviour that never meets the interval.
//! The search reads each state's enabled steps from the expansion the run
//! already charged and adds no state or edge of its own; the fairness
//! kernels poll the execution context. Remaining work: QSL-878 gives that search its own
//! typed auxiliary-exhaustion limit (FR-338-AC-6).

use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use super::automaton::subject_context::{
    instances_for, over_for_run, Bounded as BoundedTranslation, CheckerOnEachStep,
    LivenessTranslation, Safety as SafetyTranslation, SafetyKeys as SafetyStates, Translation,
    TranslationOptions,
};
use super::automaton::{translate, translate_counted, Monitor, PropertyAutomaton};
use filament_checked::model::protocol::CheckedActivation;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::automaton::{
    Atom, AutomatonStateKey, BoundedKind, BoundedState, Letter, SafetyItem, SafetyState, StateId,
    SubjectKind,
};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{
    refused_invariant, AtomStop, CapacityBinding, ModelLetters, ModelSubject, ProtocolSubject,
};
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelFinding, ModelSimState, ModelSystem, ProtocolDefinition, TerminalClass,
};
use fsl_eval::simulation::protocol::{
    check_package_protocol_bounds, check_protocol_bounds, live_instance_bound, Capacities,
    CapacityRefusal, MemoryModel, PackageProtocolProgram, ProtocolFairnessError,
    ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolRefusal, ProtocolSystem,
    ResolvedMemory, Sc, StepReads, SubjectMemory,
};
use fsl_eval::simulation::{
    ConstraintError, ConstraintValue, Cut, Expansion, ExpansionFailure, NotSimulated,
    SubjectSystem, SubjectTransition, TransitionSystem, BOUND_POSITIONS,
};
use fsl_eval::simulation::{IdentityMap, IdentitySet, StateKey, StateKeyMap, StateKeySet};
use fsl_eval::temporal::{AtomReading, CaptureReading};
use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_semantics::model::observation::AdmissionFailure;

use crate::certificate::check::{
    admission_halt, admit, admit_read_identities, expansion_halt, family_incomplete, finish, poll,
    stopped, widen, Budgets, Checker, Halt, Step,
};
use crate::certificate::exact_ops::{growth, LentRoute, Settle as _};
use crate::certificate::protocol_fairness::{ClauseConstraints, FairnessInputs};
use crate::certificate::recording::Recording;
use crate::certificate::scc::{check_partition, Component, ComponentCertificate};
use crate::certificate::subject::{
    own_item, own_item_clause, protocol_subject, OwnClause, SubjectPackage,
};
use crate::certificate::{CertificateLocus, CertificateMember, CertificateRule};
use crate::limits::model_check_limits::ModelCheckLimits;
use fsl_eval::simulation::InitialStream as _;
use fsl_package_base::{PackageProvision, TemporalClockSelection};
use fsl_replay_base::model_check::identity::ClauseRootRefusal;
use fsl_replay_base::model_check::item::{CheckItem, ItemRefusal, ModelCheckItem};
pub(crate) use fsl_replay_base::proof_result::proof_certificate::{
    ClosureCertificate, ProductStateRef,
};
use fsl_replay_base::proof_result::{InstanceBound, MemoryBound, MemoryBoundMember};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::CauseCodecError;
use ix_trace_rs::implements;

mod captures;
use zero_progress::{ZeroGraph, ZeroProgressStop};

mod zero_progress;

pub(crate) use fsl_replay_base::certificate::closure::vocabulary;
pub use vocabulary::{
    CertificateRejection, CertificateRequest, ProtocolCertificateRequest, TemporalCertificateCheck,
};

/// Why [`check_closure`] checked nothing: the request, not the certificate,
/// is at fault.
#[derive(Debug, thiserror::Error)]
pub enum ClosureRefusal {
    /// FR-106's admission of the subject's `ModelSystem` failed.
    #[error("the subject's model system did not admit: {0:?}")]
    Admission(Box<AdmissionFailure>),
    /// A root of the subject is unbounded, or its extent is unclassified.
    #[error(transparent)]
    NotSimulated(Box<NotSimulated>),
    /// The item has no canonical translation.
    #[error(transparent)]
    Item(#[from] ItemRefusal),
    /// Original admitted-package clause reconstruction denial.
    #[error(transparent)]
    NativeClause(Box<fsl_eval::simulation::model::PendingClauseForm>),
    /// The original admitted-package refinement history preparation denial.
    #[error(transparent)]
    RefinementPreparation(Box<fsl_package_read::input_preparation::InputPreparationFailure>),
    /// An owned key operation stopped before certificate acceptance.
    #[error(transparent)]
    KeyConstruction(ModelKeyError),
    /// The item has no instance (FR-125), so there is nothing to certify.
    #[error("the item has no instance")]
    NoInstance,
    /// The supplied-native route requires one ordinary state invariant instance.
    #[error("a supplied native closure requires one ordinary state invariant instance")]
    UnsupportedSuppliedNativeClosure,
    /// A component certificate was offered for an item that is not a TP-4
    /// clause, which has no components (FR-339).
    #[error("the item is not a TP-4 clause, so it has no component certificate")]
    NotLiveness,
    /// A closure certificate alone was offered for a TP-4 clause. A liveness
    /// proof is a component certificate (FR-339): a closure says nothing of
    /// acceptance, so it never proves one.
    #[error("a TP-4 clause is proved by a component certificate, not a closure")]
    LivenessNeedsComponents,
    /// The subject has no initial state (ADR-016 EX-10), so no behaviour is
    /// examined and there is nothing to certify.
    #[error("the subject has no initial state")]
    NoInitialState,
    /// A state identity or an automaton key has no canonical encoding.
    #[error("a state or automaton key has no canonical encoding")]
    Encoding,
    /// A canonical codec stopped with its structured byte or allocation cause.
    #[error(transparent)]
    Canonical(EncodingRefusal),
    /// An automaton key could not be built or admitted.
    #[error(transparent)]
    Key(#[from] fsl_eval::automaton::KeyRefusal),
    /// The subject's protocol system does not build (FR-205).
    #[error(transparent)]
    Protocol(ProtocolRefusal),
    /// A fairness constraint of the item names an operation the subject does
    /// not admit.
    #[error(transparent)]
    Fairness(ProtocolFairnessError),
    /// A refinement whose abstract side is a protocol clause: no abstract
    /// protocol step is decided yet (FR-148)
    /// (`unsupported_construct/not-yet-implemented`).
    #[error(
        "unsupported_construct/not-yet-implemented: a refinement over an abstract protocol subject is not decided yet"
    )]
    ProtocolAbstractSide,
    /// A `holds` condition reads an unkeyable capture, or its liveness
    /// translation has no capture-vector implementation.
    #[error("a `holds` condition of clause `{clause}` reads the capture `{capture}`")]
    CaptureRead {
        /// The clause's name.
        clause: String,
        /// The first capture, in source order, that a `holds` condition reads.
        capture: String,
    },
    /// A clause that reads a protocol step identity runs over an
    /// `activation on each` subject (FSpec FR-828 "Instance scope of an
    /// obligation"), whose per-instance reads the checker does not evaluate.
    #[error("clause `{clause}` reads a step identity over an `activation on each` subject")]
    StepReadInstanceScope {
        /// The clause's name.
        clause: String,
    },
    /// An invariant of the subject broke.
    #[error("the closure check broke invariant {0:?}")]
    Fault(InternalFault),
}

impl ClosureRefusal {
    /// The refusal of a subject that is not simulated. A conflicting identity
    /// is the admission refusal the engine names (FR-125-AC-9), so the checker
    /// and the engine name it identically.
    pub(crate) fn from_not_simulated(refusal: NotSimulated) -> Self {
        match refusal {
            NotSimulated::ConflictingIdentity(conflict) => {
                Self::Admission(Box::new(conflict.admission_failure()))
            }
            other => Self::NotSimulated(Box::new(other)),
        }
    }
}

/// The refusal of a clause's fairness constraints that did not resolve.
fn constraint_refusal(error: ConstraintError) -> ClosureRefusal {
    match error {
        ConstraintError::Encoding(error) => ClosureRefusal::Canonical(error),
        ConstraintError::UnknownOperation { name } => {
            ClosureRefusal::Fairness(ProtocolFairnessError::UnknownOperation { name })
        }
        ConstraintError::Protocol(error) => ClosureRefusal::Fairness(error),
        ConstraintError::Unnumbered => fault("a-constrained-transition-is-numbered"),
    }
}

impl From<EncodingRefusal> for ClosureRefusal {
    fn from(error: EncodingRefusal) -> Self {
        Self::Canonical(error)
    }
}

/// What a check reads of a certificate: the closure of every proof and, for
/// a liveness proof, the components that partition it (FR-339).
#[derive(Clone, Copy)]
struct Proof<'c> {
    closure: &'c ClosureCertificate,
    components: Option<&'c [Component]>,
    strict_native_supplied: bool,
}

impl<'c> Proof<'c> {
    const fn closure(closure: &'c ClosureCertificate) -> Self {
        Self {
            closure,
            components: None,
            strict_native_supplied: false,
        }
    }

    const fn supplied_native_closure(closure: &'c ClosureCertificate) -> Self {
        Self {
            strict_native_supplied: true,
            ..Self::closure(closure)
        }
    }

    const fn components(certificate: &'c ComponentCertificate) -> Self {
        Self {
            closure: &certificate.closure,
            components: Some(certificate.components.as_slice()),
            strict_native_supplied: false,
        }
    }
}

/// FR-338: check `certificate` for `request`'s item, under `limits` and the
/// subject's own candidate bound, polling the execution context at
/// every step.
///
/// # Errors
///
/// [`ClosureRefusal`] when the subject does not admit, a root is unbounded,
/// the item has no translation or no instance, or a state cannot be
/// encoded. A refusal is never an acceptance.
#[implements("FR-338-AC-1")]
pub fn check_closure(
    request: &CertificateRequest<'_>,
    certificate: &ClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    check_model(request, Proof::closure(certificate), limits, exec, false)
}

/// Check a supplied native ordinary state invariant closure. The native
/// closure request boundary admits the source backing and exact provider.
/// Every carried model key is admitted within the caller's execution bounds
/// before it participates in closure membership.
///
/// # Errors
/// Refuses items outside this fragment and propagates the refusals of
/// [`check_closure`].
#[implements("FR-621-AC-54")]
pub fn check_supplied_native_closure(
    request: &CertificateRequest<'_>,
    certificate: &ClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    if !matches!(request.item, CheckItem::Invariant { .. }) {
        return Err(ClosureRefusal::UnsupportedSuppliedNativeClosure);
    }
    check_model(
        request,
        Proof::supplied_native_closure(certificate),
        limits,
        exec,
        false,
    )
}

/// FR-339: check `certificate`, a liveness (TP-4) proof's component
/// certificate, for `request`'s item: FR-338's check of its closure, then
/// the partition of the reached product states into components and each
/// component's witness.
///
/// # Errors
///
/// [`ClosureRefusal`] as [`check_closure`] returns it, and
/// [`ClosureRefusal::NotLiveness`] when the item is not a TP-4 clause. A
/// refusal is never an acceptance.
#[implements("FR-339-AC-1")]
pub fn check_components(
    request: &CertificateRequest<'_>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    check_model(request, Proof::components(certificate), limits, exec, false)
}

/// [`check_components`] over the item's stutter closure (FSpec FR-380): the
/// recomputed product graph carries FR-380's unfair self-loop at every model
/// state with an enabled operation, as the run that produced `certificate`
/// explored it.
///
/// # Errors
///
/// [`ClosureRefusal`] as [`check_components`] returns it.
pub fn check_components_over_stutter_closure(
    request: &CertificateRequest<'_>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    check_model(request, Proof::components(certificate), limits, exec, true)
}

#[implements("FR-338-AC-1", "FR-1051-AC-4")]
fn check_model(
    request: &CertificateRequest<'_>,
    proof: Proof<'_>,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
    stutter_closure: bool,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    // FR-1051 "No producer objects": the subject, the clause, its letters
    // and the item are the checker's own, read from the checked package.
    let subject = match crate::certificate::subject::subject_model(&request.subject, &*exec) {
        Ok(subject) => subject,
        Err(stop) => return finish(Err(Halt::Kernel(stop)), &*exec),
    };
    let simulation = subject.simulation.clone();
    let admitted = if matches!(request.item, CheckItem::DeadlockFreedom) {
        admit_read_identities(simulation, &subject.proof_bounds, exec)
    } else {
        admit(simulation, &subject.proof_bounds, exec)
    };
    let system = match admitted {
        Ok(system) => system.with_identity_limits(limits.identity),
        Err(refusal) => return finish(Err(admission_halt(refusal)), &*exec),
    };
    let clause = match own_clause(&request.subject.package, &request.item, exec) {
        Ok(clause) => clause,
        Err(settled) => return settled,
    };
    let letters = match clause
        .as_ref()
        .map(|clause| clause.letters(&system, limits.identity, exec))
        .transpose()
    {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return finish(Err(record_halt(Box::new(stop))), &*exec);
        }
        Err(_) => return Err(fault("the-checked-clause-has-letters")),
    };
    let item = own_item(
        &request.item,
        clause
            .as_ref()
            .zip(letters.as_ref())
            .map(|(clause, letters)| (clause.clause(), letters as &dyn ModelLetters)),
        &subject.simulation.input,
    )?;
    check_system(
        &system,
        &(),
        &system,
        Bounds::default(),
        SubjectKind::Ordinary,
        &subject,
        &item,
        &request.item,
        &request.subject.package,
        clause.as_ref(),
        &request.package_provision,
        request.temporal_clock_selections,
        proof,
        limits,
        exec,
        stutter_closure,
    )
}

#[implements("FR-1051-AC-4")]
fn package_provision_for_clause(
    provision: &Result<Option<PackageProvision>, fsl_package_read::ImportViewRefusal>,
) -> Result<Option<&PackageProvision>, ClauseRootRefusal> {
    match provision {
        Ok(provision) => Ok(provision.as_ref()),
        Err(_) => Err(ClauseRootRefusal::MissingProvision),
    }
}

/// FR-338 over a protocol subject: [`check_closure`]'s check, with the
/// successors and terminal classes recomputed by the subject's own
/// protocol system under its resolved memory models (FR-219).
///
/// # Errors
///
/// [`ClosureRefusal`] as [`check_closure`] returns it, and
/// [`ClosureRefusal::Protocol`] when the protocol system does not build.
#[implements("FR-338-AC-21", "FR-338-AC-22", "FR-338-AC-26")]
pub fn check_protocol_closure(
    request: &ProtocolCertificateRequest<'_>,
    certificate: &ClosureCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    check_protocol(request, Proof::closure(certificate), limits, exec)
}

/// FR-339 over a protocol subject: [`check_components`]'s check, with the
/// closure checked by [`check_protocol_closure`] and the resolved constraints
/// and enabled sets read from the subject's fairness set and protocol system
/// ("Protocol subjects").
///
/// # Errors
///
/// [`ClosureRefusal`] as [`check_protocol_closure`] and [`check_components`]
/// return it.
#[implements("FR-339-AC-7")]
pub fn check_protocol_components(
    request: &ProtocolCertificateRequest<'_>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    check_protocol(request, Proof::components(certificate), limits, exec)
}

/// A refusal of the one capacity-admission rule, before either route's
/// system is built.
#[derive(Debug)]
pub(crate) enum CapacityAdmissionRefusal {
    /// The bindings or the protocol did not admit.
    Protocol(ProtocolRefusal),
    /// A root or a `requires` bound did not admit.
    NotSimulated(NotSimulated),
}

/// FSpec FR-785-AC-5: a protocol subject binds every capacity its protocol
/// names and satisfies every `requires` bound, whether the protocol was read
/// from source or from package bytes. The one checker-side function of that
/// rule: the replay route and the closure route both call it. It returns
/// whether the protocol activates `on each`, which binds a run by
/// `max_live_instances`.
#[implements("FR-217-AC-10")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
pub(crate) fn admit_capacity_rule(
    model: &ModelSystem<'_>,
    input: &ModelCheckInput<'_>,
    protocol: &str,
    bindings: &[CapacityBinding],
    memory: &ResolvedMemory,
    ctx: &EvalContext<'_>,
) -> Result<bool, CapacityAdmissionRefusal> {
    use CapacityAdmissionRefusal::{NotSimulated as Bound, Protocol};
    let capacities = Capacities::admit_input(input, protocol, bindings).map_err(Protocol)?;
    // A subject without a capacity its clause names lacks `capacities`.
    if let Some(unbound) = capacities.unbound().first() {
        return Err(Protocol(ProtocolRefusal::Capacity(
            CapacityRefusal::Missing {
                name: unbound.name.clone(),
            },
        )));
    }
    let definition = input.protocol_definition(protocol).ok_or_else(|| {
        Protocol(ProtocolRefusal::UnknownProtocol {
            protocol: protocol.to_owned(),
        })
    })?;
    // A source protocol's activation is read from its checked form; a
    // package protocol's from its admitted trigger.
    let on_each = match &definition {
        ProtocolDefinition::Source(source) => on_each_activation(source.obligations().activation()),
        ProtocolDefinition::Package(form) => input
            .admitted_package()
            .and_then(|package| {
                fsl_package_read::protocol_view::clause_activation_trigger(
                    package,
                    form.protocol.clause(),
                )
                .ok()
            })
            .is_some_and(|trigger| trigger.is_some()),
    };
    match definition {
        ProtocolDefinition::Source(source) => {
            check_protocol_bounds(
                model,
                source,
                &capacities,
                input.evaluator,
                BOUND_POSITIONS,
                ctx,
            )
            .map_err(Bound)?;
        }
        ProtocolDefinition::Package(form) => {
            let program = PackageProtocolProgram::with_memory(input, *form, memory.clone(), ctx)
                .map_err(|refusal| Protocol(refusal.into_protocol()))?;
            check_package_protocol_bounds(model, &program, &capacities, BOUND_POSITIONS, ctx)
                .map_err(Bound)?;
        }
    }
    Ok(on_each)
}

#[implements("FR-338-AC-31", "FR-339-AC-7")]
#[implements("FSpec-FR-828-AC-8")]
fn check_protocol(
    request: &ProtocolCertificateRequest<'_>,
    proof: Proof<'_>,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    let subject = match protocol_subject(&request.subject, &*exec) {
        Ok(subject) => subject,
        Err(stop) => return finish(Err(Halt::Kernel(stop)), &*exec),
    };
    let model = match admit(
        subject.model.simulation.clone(),
        &subject.model.proof_bounds,
        exec,
    ) {
        Ok(model) => model,
        Err(refusal) => return finish(Err(admission_halt(refusal)), &*exec),
    };
    let input = &subject.model.simulation.input;
    // One rule, both routes (FR-1051-AC-20/21): the capacity bindings and the
    // `requires` bounds admit as the replay route admits them, and the
    // protocol's activation says whether the run is bound by instances.
    let on_each = match admit_capacity_rule(
        &model,
        input,
        &request.subject.protocol,
        &request.subject.capacities,
        &request.subject.memory,
        exec,
    ) {
        Ok(on_each) => on_each,
        Err(CapacityAdmissionRefusal::Protocol(refusal)) => {
            return Err(ClosureRefusal::Protocol(refusal));
        }
        Err(CapacityAdmissionRefusal::NotSimulated(NotSimulated::Stopped(stop))) => {
            return finish(Err(record_halt(Box::new(stop))), &*exec);
        }
        Err(CapacityAdmissionRefusal::NotSimulated(refusal)) => {
            return Err(ClosureRefusal::from_not_simulated(refusal));
        }
    };
    let package_route = matches!(
        input.protocol_definition(&request.subject.protocol),
        Some(ProtocolDefinition::Package(_))
    );
    let own_clause = match own_clause(&request.subject.model.package, &request.item.as_ref(), exec)
    {
        Ok(clause) => clause,
        Err(settled) => return settled,
    };
    let step_reads = match own_clause
        .as_ref()
        .map(|clause| clause.step_reads(&model, exec))
        .transpose()
    {
        Ok(reads) => reads.unwrap_or(StepReads::Unread),
        Err(stop) => return finish(Err(Halt::Kernel(stop)), &*exec),
    };
    if package_route && on_each && step_reads.reads_any() {
        if let Some(clause) = &own_clause {
            return Err(ClosureRefusal::StepReadInstanceScope {
                clause: clause.clause().name().to_owned(),
            });
        }
    }
    let subject = &subject;
    let live_instances = live_instance_bound(request.max_live_instances);
    let instance = on_each.then_some(InstanceBound {
        value: live_instances,
    });
    match SubjectMemory::of(
        &subject.memory,
        request.max_store_buffer,
        request.max_messages,
    ) {
        SubjectMemory::Sc => {
            let system = new_protocol_system(
                model,
                subject,
                Sc,
                loop_proof_target(&request.item.as_ref()),
                exec,
            )
            .map_err(ClosureRefusal::Protocol)?
            .with_max_live_instances(live_instances)
            .with_step_reads(&step_reads)
            .with_visited_quotient();
            check_protocol_system(
                &system,
                Bounds {
                    memory: None,
                    instance,
                },
                request,
                subject,
                proof,
                limits,
                exec,
            )
        }
        SubjectMemory::Tso(tso) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxStoreBuffer,
                value: tso.max_store_buffer(),
            };
            let system = new_protocol_system(
                model,
                subject,
                tso,
                loop_proof_target(&request.item.as_ref()),
                exec,
            )
            .map_err(ClosureRefusal::Protocol)?
            .with_max_live_instances(live_instances)
            .with_step_reads(&step_reads)
            .with_visited_quotient();
            check_protocol_system(
                &system,
                Bounds {
                    memory: Some(bound),
                    instance,
                },
                request,
                subject,
                proof,
                limits,
                exec,
            )
        }
        SubjectMemory::Ra(ra) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: ra.max_messages(),
            };
            let system = new_protocol_system(
                model,
                subject,
                ra,
                loop_proof_target(&request.item.as_ref()),
                exec,
            )
            .map_err(ClosureRefusal::Protocol)?
            .with_max_live_instances(live_instances)
            .with_step_reads(&step_reads)
            .with_visited_quotient();
            check_protocol_system(
                &system,
                Bounds {
                    memory: Some(bound),
                    instance,
                },
                request,
                subject,
                proof,
                limits,
                exec,
            )
        }
    }
}

/// The checker's system keys states as the search does ([`ProtocolSystem::with_visited_quotient`])
/// with no effect node read, the read set `fsl_analyze`'s `cycle_reads::of_item`
/// derives for every item today; an item that reads an effect must give the
/// checker that set too, or its closure keys differ from the search's.
/// The protocol system of `subject` over its source or package definition.
pub(crate) fn new_protocol_system<'a, M: MemoryModel>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    memory: M,
    loop_proof_target: Option<ProtocolLoopProofTarget>,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolSystem<'a, M>, ProtocolRefusal> {
    match subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
    {
        Some(ProtocolDefinition::Source(_)) => {
            ProtocolSystem::new_with_loop_proof(model, subject, memory, loop_proof_target, ctx)
        }
        Some(ProtocolDefinition::Package(_)) => ProtocolSystem::new_package_with_loop_proof(
            model,
            subject,
            memory,
            loop_proof_target,
            ctx,
        ),
        None => Err(ProtocolRefusal::UnknownProtocol {
            protocol: subject.protocol.clone(),
        }),
    }
}

/// Whether a protocol's checked activation is `on each`, which binds a run by
/// `max_live_instances` (ADR-027 AE-4). The checker reads the checked activation
/// itself rather than naming the evaluator's shared answer.
pub(crate) fn on_each_activation(activation: &CheckedActivation) -> bool {
    match activation {
        CheckedActivation::OnEach { .. } => true,
        CheckedActivation::Origin => false,
    }
}

fn loop_proof_target(item: &CheckItem<'_>) -> Option<ProtocolLoopProofTarget> {
    match item {
        CheckItem::LoopInvariant { repeat } => Some(ProtocolLoopProofTarget {
            repeat: *repeat,
            kind: ProtocolLoopProofKind::Invariant,
        }),
        CheckItem::LoopTermination { repeat } => Some(ProtocolLoopProofTarget {
            repeat: *repeat,
            kind: ProtocolLoopProofKind::Termination,
        }),
        _ => None,
    }
}

/// [`check_system`] over a protocol `system` of `request`: the one place the
/// request's clock selections reach the clause-identity re-emit of a protocol
/// certificate check, whatever the memory model.
#[implements("FR-338-AC-1", "FR-1051-AC-4")]
fn check_protocol_system<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    bounds: Bounds,
    request: &ProtocolCertificateRequest<'_>,
    subject: &ProtocolSubject<'_>,
    proof: Proof<'_>,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    let model = system.model();
    let clause = match own_clause(&request.subject.model.package, &request.item.as_ref(), exec) {
        Ok(clause) => clause,
        Err(settled) => return settled,
    };
    let letters = match clause
        .as_ref()
        .map(|clause| clause.letters(model, limits.identity, exec))
        .transpose()
    {
        Ok(letters) => letters,
        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
            return finish(Err(record_halt(Box::new(stop))), &*exec);
        }
        Err(_) => return Err(fault("the-checked-clause-has-letters")),
    };
    let item = own_item(
        &request.item.as_ref(),
        clause
            .as_ref()
            .zip(letters.as_ref())
            .map(|(clause, letters)| (clause.clause(), letters as &dyn ModelLetters)),
        &subject.model.simulation.input,
    )?;
    check_system(
        system,
        &FairnessInputs::of(subject),
        model,
        bounds,
        SubjectKind::Protocol,
        &subject.model,
        &item,
        &request.item.as_ref(),
        &request.subject.model.package,
        clause.as_ref(),
        &request.package_provision,
        request.temporal_clock_selections,
        proof,
        limits,
        exec,
        false,
    )
}

/// Refuse unkeyable or liveness captures before exploration. Scoped step
/// identities are admitted on the capture-lane route only; other routes
/// retain their explicit instance-scope refusal.
#[implements("FSpec-FR-828-AC-8")]
fn refuse_unscoped_reads(item: &ModelCheckItem<'_>, bounds: Bounds) -> Result<(), ClosureRefusal> {
    let ModelCheckItem::Clause { clause, letters } = item else {
        return Ok(());
    };
    if let Some(index) = letters.captured_reads().into_iter().find(|index| {
        clause
            .captures()
            .get(*index)
            .is_none_or(|(_, ty)| !captures::keyable(ty))
            || clause.property_form()
                == Some(filament_semantic_value::fairness::PropertyForm::Liveness)
    }) {
        let capture = clause
            .captures()
            .get(index)
            .map(|(name, _)| name.to_owned())
            .ok_or_else(|| fault("a-read-capture-is-declared"))?;
        return Err(ClosureRefusal::CaptureRead {
            clause: clause.name().to_owned(),
            capture,
        });
    }
    if bounds.instance.is_some()
        && letters.step_reads().reads_any()
        && letters.captured_reads().is_empty()
    {
        return Err(ClosureRefusal::StepReadInstanceScope {
            clause: clause.name().to_owned(),
        });
    }
    Ok(())
}

/// The method bounds a checked subject runs under (ADR-025 MB-2, ADR-027
/// AE-4); `None` for a bound the subject has none of.
#[derive(Clone, Copy, Default)]
struct Bounds {
    memory: Option<MemoryBound>,
    instance: Option<InstanceBound>,
}

type Instance = (Option<fsl_eval::model_subject::ModelInstance>, Translation);

/// [`check_closure`] over `system`, whose model is `model` and whose memory
/// and instance bounds are `bounds`.
#[allow(clippy::too_many_arguments)]
#[implements("FR-338-AC-1", "FR-338-AC-4", "FR-338-AC-5", "FR-339-AC-6")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn check_system<S: ClauseConstraints>(
    system: &S,
    context: &S::Context,
    model: &ModelSystem<'_>,
    bounds: Bounds,
    subject_kind: SubjectKind,
    subject: &ModelSubject<'_>,
    item: &ModelCheckItem<'_>,
    check_item: &CheckItem<'_>,
    package: &SubjectPackage<'_>,
    clause: Option<&OwnClause<'_>>,
    package_provision: &Result<Option<PackageProvision>, fsl_package_read::ImportViewRefusal>,
    temporal_clock_selections: &[TemporalClockSelection],
    proof: Proof<'_>,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
    stutter_closure: bool,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    refuse_unscoped_reads(item, bounds)?;
    let budgets = Budgets::of(&subject.simulation);
    let prepared = (|| -> Result<_, ItemRefusal> {
        let (over, capture_nodes) = match (check_item, clause) {
            (CheckItem::Clause { claim }, Some(clause)) => {
                let package_provision = package_provision_for_clause(package_provision)
                    .map_err(ItemRefusal::ClauseRoot)?;
                over_for_run(
                    &subject.simulation,
                    package,
                    clause,
                    claim,
                    temporal_clock_selections,
                    exec,
                    package_provision,
                )
                .map_err(ItemRefusal::ClauseRoot)?
            }
            _ => (None, Vec::new()),
        };
        let instances = instances_for(
            check_item,
            clause.map(OwnClause::clause),
            over.as_ref(),
            &subject.simulation.input,
            model,
            TranslationOptions {
                subject_kind,
                max_automaton_states: limits.max_automaton_states,
                identity: limits.identity,
                capture_read: matches!(item, ModelCheckItem::Clause { letters, .. } if !letters.captured_reads().is_empty()),
                each_activate: bounds.instance.is_some()
                    && matches!(item, ModelCheckItem::Clause { clause, letters }
                    if matches!(clause.activation(), filament_checked::model::temporal::Activation::Origin)
                        && letters.step_reads().reads_any()),
            },
            exec,
        )?;
        Ok((instances, capture_nodes))
    })();
    let (mut instances, capture_nodes) = match prepared {
        Ok(instances) => instances,
        Err(ItemRefusal::Stopped(stop)) => {
            return finish(Err(record_halt(Box::new(stop))), &*exec);
        }
        Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Stopped(stop))) => {
            return finish(Err(Halt::Kernel(stop)), &*exec);
        }
        Err(ItemRefusal::Unbounded(refusal)) => {
            return Err(ClosureRefusal::from_not_simulated(refusal));
        }
        Err(refusal) => return Err(refusal.into()),
    };
    // FR-125 Instancing orders the refusals: an unbounded root (above), then
    // no initial state, then no instance.
    let first_initial = match system
        .initial_iter()
        .next_with(exec)
        .map(|initial| initial.map_err(Into::<ProtocolRefusal>::into))
        .transpose()
    {
        Ok(initial) => initial,
        Err(refusal @ ProtocolRefusal::Stopped(_)) => {
            // Initial construction has an ExpansionFailure, which carries more
            // than a kernel Stop. Keep it intact through the refusal/finish
            // boundary instead of reducing it to Halt::Kernel.
            return finish(Err(ClosureRefusal::Protocol(refusal).into()), &*exec);
        }
        Err(error) => return Err(ClosureRefusal::Protocol(error)),
    };
    if first_initial.is_none() {
        return Err(ClosureRefusal::NoInitialState);
    }
    if instances.is_empty() {
        return Err(ClosureRefusal::NoInstance);
    }
    if proof.strict_native_supplied
        && !matches!(instances.as_slice(), [(_, Translation::Safety(_))])
    {
        return Err(ClosureRefusal::UnsupportedSuppliedNativeClosure);
    }
    let liveness = |instance: &Instance| matches!(instance.1, Translation::Liveness(_));
    if proof.components.is_some() && !instances.iter().all(liveness) {
        return Err(ClosureRefusal::NotLiveness);
    }
    if proof.components.is_none() && instances.iter().any(liveness) {
        return Err(ClosureRefusal::LivenessNeedsComponents);
    }

    // Admission reads at most one entry per product state the state budget
    // admits for each instance, and polls the handle at every entry.
    let entries = limits.limits.max_states.saturating_mul(instances.len());
    let mut members = IdentitySet::default();
    let mut models = StateKeySet::default();
    let mut refused: Option<ProductStateRef> = None;
    for (read, state) in proof.closure.states.iter().enumerate() {
        if let Err(halt) = poll(exec) {
            return finish(Err(halt), &*exec);
        }
        if read >= entries {
            return finish(
                Err(stopped(
                    ModelCheckLimit::MaxStates,
                    widen(limits.limits.max_states),
                )),
                &*exec,
            );
        }
        let mut admitted = false;
        for (_, translation) in &instances {
            let admission = if matches!(item, ModelCheckItem::Clause { letters, .. } if !letters.captured_reads().is_empty())
            {
                match translation {
                    Translation::Monitored(keys) => {
                        keys.admit_lanes(state.automaton_state.as_bytes())
                    }
                    _ => Err(fsl_eval::automaton::KeyRefusal::Members),
                }
            } else {
                translation.admit(state.automaton_state.as_bytes())
            };
            match admission {
                Ok(()) => {
                    admitted = true;
                    break;
                }
                Err(fsl_eval::automaton::KeyRefusal::Canonical(error)) => return Err(error.into()),
                Err(_) => {}
            }
        }
        if proof.strict_native_supplied {
            match admit_supplied_model_state(state.model_state.as_bytes(), limits, exec) {
                Ok(model_admitted) => admitted &= model_admitted,
                Err(halt) => return finish(Err(halt), &*exec),
            }
        }
        if !admitted {
            if refused.as_ref().is_none_or(|least| {
                (
                    state.model_state.as_bytes(),
                    state.automaton_state.as_bytes(),
                ) < (
                    least.model_state.as_bytes(),
                    least.automaton_state.as_bytes(),
                )
            }) {
                refused = Some(state.clone());
            }
            continue;
        }
        members.insert(state.clone());
        models.insert(state.model_state.clone());
    }
    // FR-338: one refused key rejects the whole certificate, at the least
    // refused state by model-state key octets then key octets, so the
    // locus does not depend on the order of `states`.
    if let Some(least) = refused {
        return Ok(rejected(CertificateRule::ShapeMismatch, least));
    }

    let mut check = Check {
        subject_kind,
        context,
        package,
        stutter_closure,
        system,
        model,
        item,
        limits,
        budgets,
        exec: LentRoute::new(exec),
        members: &members,
        models: &models,
        reached: 0,
        edges: 0,
        keys: BTreeSet::new(),
        limited: StateKeySet::default(),
        instance_limited: StateKeySet::default(),
        recording: proof.components.map(|_| Recording::new(limits.identity)),
        scoped_captures: bounds.instance.is_some(),
        capture_nodes,
    };
    let run = check.run(&mut instances);
    // ADR-025 MB-4: a reached set closed only because the memory bound cut
    // steps is never accepted, so the item never settles `proved` over it.
    if run.is_ok() && !check.limited.is_empty() {
        return match bounds.memory {
            Some(bound) => Ok(TemporalCertificateCheck::MemoryBoundReached {
                bound,
                states: widen(check.limited.len()),
            }),
            None => Err(fault("memory-bound-cut-without-bound")),
        };
    }
    // ADR-027 AE-4, after the memory bound's: likewise for the instance
    // bound.
    if run.is_ok() && !check.instance_limited.is_empty() {
        return match bounds.instance {
            Some(bound) => Ok(TemporalCertificateCheck::InstanceBoundReached {
                bound,
                states: widen(check.instance_limited.len()),
            }),
            None => Err(fault("instance-bound-cut-without-bound")),
        };
    }
    match (
        finish(run, &check.exec)?,
        proof.components,
        check.recording.take(),
    ) {
        (TemporalCertificateCheck::Accepted, Some(components), Some(recording)) => {
            check.components(recording, components)
        }
        (closure, _, _) => Ok(closure),
    }
}

/// FR-339's partition rule over a product with no reached state: only no
/// component partitions it. A component that lists a state is not a
/// partition (`NotPartition` at that state); one that lists none is a
/// malformed `components` member, the only pair FSpec FR-331 lists at a
/// certificate member.
#[implements("FR-339-AC-2")]
fn partition_of_no_state(components: &[Component]) -> TemporalCertificateCheck {
    let Some(first) = components.first() else {
        return TemporalCertificateCheck::Accepted;
    };
    let (rule, at) = first.states.first().map_or(
        (
            CertificateRule::Malformed,
            CertificateLocus::CertificateMember(CertificateMember::Components),
        ),
        |state| {
            (
                CertificateRule::NotPartition,
                CertificateLocus::ProductState(state.clone()),
            )
        },
    );
    TemporalCertificateCheck::Rejected(CertificateRejection { rule, at })
}

fn admit_supplied_model_state(
    bytes: &[u8],
    limits: &ModelCheckLimits,
    exec: &EvalContext<'_>,
) -> Step<bool> {
    let ceiling = limits.identity.input_bytes;
    let required = u128::from(widen(bytes.len()));
    if required > u128::from(ceiling) {
        return Err(EncodingRefusal::Limit(LimitExceeded::new(
            Setting::IdentityInputBytes,
            ceiling,
            required,
        ))
        .into());
    }
    match crate::state_key::is_ordinary_model_state_key(bytes, exec.bounds(), exec.builder()) {
        Ok(admitted) => Ok(admitted),
        Err(CauseCodecError::Stopped(stop)) => Err(stop.into()),
        Err(CauseCodecError::Read(filament_canonical::ReadError::Allocation { requested }))
        | Err(CauseCodecError::Canonical(filament_canonical::Error::Allocation { requested })) => {
            Err(
                filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: requested,
                })
                .into(),
            )
        }
        Err(_) => Ok(false),
    }
}

fn rejected(rule: CertificateRule, at: ProductStateRef) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: CertificateLocus::ProductState(at),
    })
}

/// A reached product state waiting to be expanded.
struct Pending<S: SubjectSystem> {
    state: S::State,
    at: ProductStateRef,
    expansion: Option<SubjectExpansion<S>>,
}

/// An initial state of the subject: its canonical key bytes, its position in
/// the subject's list, its state key and the state.
type Initial<S> = (Vec<u8>, usize, StateKey, <S as TransitionSystem>::State);

/// A reached product state of a bounded instance waiting to be expanded.
struct BoundedPending<S: SubjectSystem> {
    state: S::State,
    at: ProductStateRef,
    automaton: BoundedState,
    /// The counted distance from position 0, held at one past the horizon
    /// once it is passed.
    distance: u64,
}

/// A reached TP-4 product state waiting to expand its model component.
struct LivenessPending<S: SubjectSystem> {
    state: S::State,
    at: ProductStateRef,
    automaton: StateId,
    /// The state's place in the recording of the product graph.
    index: usize,
}

/// What a TP-3 instance's run keeps: the monitor rebuilt from the clause, its
/// key context, the instance's binding and the product states reached.
struct MonitoredRun<'k> {
    monitor: Monitor<PropertyAutomaton>,
    keys: &'k SafetyStates,
    binding: &'k fsl_eval::model_subject::ModelInstance,
    visited: IdentitySet<(StateKey, StateId)>,
}

/// A product state of a TP-3 instance, as the run tells two apart.
type MonitoredKey = (StateKey, StateId);

/// A reached TP-3 product state waiting to expand its model component.
struct MonitoredPending<S: SubjectSystem> {
    state: S::State,
    at: ProductStateRef,
    monitor: StateId,
}

/// The reached product states of one TP-4 instance, with the recording
/// index each has.
type Reached = IdentityMap<(StateKey, StateId), usize>;

/// A product state of a bounded instance, as the run tells two apart.
type BoundedKey = (StateKey, BoundedState, u64);

/// A successor of an expansion with its state key.
type Keyed<S> = (
    <S as TransitionSystem>::TransitionId,
    StateKey,
    <S as TransitionSystem>::State,
);

/// The steps that do not count between the product states of a bounded
/// instance that hold an `eventually` debt open (FR-338 "Protocol
/// non-progress acceptance"), with the model state of each end.
struct ZeroEdges<S: SubjectSystem, K> {
    /// The transitions each such state enables, from the expansion the run
    /// already charged.
    enabled: BTreeMap<K, Vec<S::TransitionId>>,
    edges: Vec<(K, K, S::TransitionId)>,
}

impl<S: SubjectSystem, K> ZeroEdges<S, K> {
    fn new() -> Self {
        Self {
            enabled: BTreeMap::new(),
            edges: Vec::new(),
        }
    }
}

/// What a bounded instance's run keeps: its translation, its `holds` atom's
/// binding and the product states it has reached.
struct BoundedRun<'i> {
    translation: &'i BoundedTranslation,
    letters: &'i dyn ModelLetters,
    binding: &'i fsl_eval::model_subject::ModelInstance,
    visited: IdentitySet<BoundedKey>,
    /// The atom at each model state read so far; `None` is undefined.
    readings: StateKeyMap<Option<bool>>,
    /// The `on each` activation at each model state read so far; `None` is
    /// undefined.
    guards: StateKeyMap<Option<bool>>,
}

/// One expansion of a subject's state, and what a method bound left of it
/// unexpanded.
type SubjectExpansion<S> = (
    Expansion<<S as TransitionSystem>::TransitionId, <S as TransitionSystem>::State, ModelFinding>,
    Cut,
);

struct Check<'c, 'e, S: ClauseConstraints> {
    /// The subject's kind, which decides whether every step counts.
    subject_kind: SubjectKind,
    /// Whether every model state with an enabled operation also has FSpec
    /// FR-380's unfair stutter edge, as the run being checked explored it.
    stutter_closure: bool,
    system: &'c S,
    /// What the subject's clause constraints are resolved from beside it.
    context: &'c S::Context,
    /// The checker's own package, which its step positions are read from
    /// (FR-921 item on independent reconstruction; FSpec FR-828).
    package: &'c SubjectPackage<'c>,
    /// The subject's model system, which reads an invariant item's letter
    /// over each reached state's model state (FR-951).
    model: &'c ModelSystem<'c>,
    item: &'c ModelCheckItem<'c>,
    limits: &'c ModelCheckLimits,
    budgets: Budgets,
    exec: LentRoute<'c, 'e>,
    members: &'c IdentitySet<ProductStateRef>,
    models: &'c StateKeySet,
    reached: usize,
    edges: usize,
    keys: BTreeSet<AutomatonStateKey>,
    /// The reached model states whose expansion cut a step at the memory
    /// bound (ADR-025 MB-3).
    limited: StateKeySet,
    /// The reached model states whose expansion left an `activate` step
    /// unexpanded at the instance bound (ADR-027 AE-4).
    instance_limited: StateKeySet,
    /// The product graph a component check partitions (FR-339): the reached
    /// states, the edges computed between them and each state's enabled
    /// transitions. Only a component certificate's check records it.
    recording: Option<Recording<S>>,
    scoped_captures: bool,
    capture_nodes: Vec<Option<filament_exact::NodeKey>>,
}

impl<S: ClauseConstraints> Check<'_, '_, S> {
    fn reject(rule: CertificateRule, at: ProductStateRef) -> Halt {
        Halt::Check(Box::new(rejected(rule, at)))
    }

    fn poll(&self) -> Step<()> {
        self.exec.poll_route()?;
        Ok(())
    }

    /// Whether the item is a clause that reads a step identity, whose letter
    /// then depends on the edge into a state and not on the state alone.
    #[implements("FR-205-AC-17")]
    fn reads_steps(&self) -> bool {
        matches!(
            self.item,
            ModelCheckItem::Clause { letters, .. }
                if letters.step_reads().reads_any()
        )
    }

    /// FSpec FR-828-AC-3: fix the protocol position the next
    /// readings of the clause's letters are taken at, derived here from the
    /// transition `step` into the state (`None` for an initial state or a
    /// stutter) and the checker's own package. A clause that reads no step
    /// identity is left as it is.
    fn at_step(&self, step: Option<&S::TransitionId>) {
        let ModelCheckItem::Clause { letters, .. } = self.item else {
            return;
        };
        if !self.reads_steps() {
            return;
        }
        letters.at_step(self.system.read_position(
            self.context,
            self.package,
            step,
            self.limits.identity.input_bytes,
        ));
    }

    /// FR-339: the partition `components` of the closure the run accepted,
    /// checked over the product graph the run recorded and the clause's
    /// resolved constraints. It reads no fact but the recorded ones.
    #[implements("FR-339-AC-1", "FR-339-AC-2")]
    fn components(
        &self,
        recording: Recording<S>,
        components: &[Component],
    ) -> Result<TemporalCertificateCheck, ClosureRefusal> {
        let ModelCheckItem::Clause { clause, .. } = self.item else {
            return Err(fault("tp4-clause-item"));
        };
        let recorded = recording
            .finish()
            .map_err(|_| fault("the-recorded-product-graph-is-well-formed"))?;
        let evaluator_clause = clause;
        let constraints = self
            .system
            .resolve(
                self.context,
                clause.fairness(),
                evaluator_clause.protocol_fairness(),
                &recorded.transitions,
                &|transition| recorded.identity(self.system, transition),
            )
            .map_err(|error| match error {
                ConstraintError::Unnumbered => fault("every-recorded-transition-is-numbered"),
                other => constraint_refusal(other),
            })?;
        // The negated liveness automaton has no successor for any initial
        // letter when the claim already holds at every initial state: no
        // product state is reached, whatever else the closure lists.
        if recorded.graph.is_empty() {
            return Ok(partition_of_no_state(components));
        }
        self.exec
            .read(|ctx| check_partition(&recorded.graph, components, &constraints, ctx))
            .map_err(|_| fault("the-partitioned-product-holds-a-state"))
    }

    #[implements("FR-259-AC-7", "FR-338-AC-32")]
    fn run(&mut self, instances: &mut [Instance]) -> Step<()> {
        self.poll()?;
        let mut initial = Vec::new();
        let mut stream = self.system.initial_iter();
        let mut index = 0;
        while let Some(state) = self.exec.eval(|ctx| stream.next_with(ctx)) {
            self.poll()?;
            let state = state.map_err(|error| ClosureRefusal::Protocol(error.into()))?;
            // The only ClauseConstraints subjects are ModelSystem (whose key
            // memo is encoded in memory) and ProtocolSystem (whose default
            // encoder returns an in-memory key). Keep this owned key directly;
            // the initial sort still needs its original byte snapshot.
            let state_key = self
                .exec
                .read(|ctx| {
                    self.system
                        .encoded_state_key(&state, self.limits.identity, ctx)
                })
                .map_err(key_halt)?;
            let key = state_key.as_bytes().to_vec();
            growth(&mut initial, 1, &self.exec)?;
            initial.push((key, index, state_key, state));
            index += 1;
        }
        initial.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        initial.dedup_by(|later, earlier| later.0 == earlier.0);
        for instance in instances {
            let binding = instance.0.as_ref();
            match &mut instance.1 {
                Translation::Safety(translation) => {
                    self.run_safety(binding, translation, &initial)?;
                }
                Translation::Bounded(translation) => {
                    self.run_bounded(binding, translation, &initial)?;
                }
                Translation::Monitored(keys) => {
                    if matches!(self.item, ModelCheckItem::Clause { letters, .. } if !letters.captured_reads().is_empty())
                    {
                        self.run_capture_lanes(binding, keys, &initial)?;
                    } else {
                        self.run_monitored(binding, keys, &initial)?;
                    }
                }
                Translation::Liveness(translation) => {
                    self.run_liveness(binding, translation, &initial)?;
                }
            }
        }
        Ok(())
    }

    /// The closure of a safety item's instance: every reached model state
    /// stays under the carried root.
    #[implements("FR-338-AC-4", "FR-338-AC-5")]
    fn run_safety(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        translation: &SafetyTranslation,
        initial: &[Initial<S>],
    ) -> Step<()> {
        let mut visited = StateKeySet::default();
        let mut queue = VecDeque::new();
        for (_, _, state_key, state) in initial {
            let before = None;
            self.at_step(None);
            if let Some(pending) = self.reach(
                binding,
                translation,
                state.clone(),
                state_key.clone(),
                before,
                CertificateRule::InitialMissing,
                &mut visited,
            )? {
                queue.push_back(pending);
            }
        }
        while let Some(pending) = queue.pop_front() {
            self.poll()?;
            let (expansion, _) = match pending.expansion {
                Some(expansion) => expansion,
                None => self.expand(&pending.state, &pending.at)?,
            };
            for (transition, state_key, state) in self.ordered(expansion.successors)? {
                self.poll()?;
                self.count_edge()?;
                // FR-224: the race-freedom item is bad at the post-state of a
                // step that completes a data race, whichever state it reaches.
                if translation.item() == SafetyItem::RaceFreedom && transition.race().is_some() {
                    let at = self.product(translation, state_key, SafetyState::Rejected)?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                }
                self.at_step(Some(&transition));
                if let Some(next) = self.reach(
                    binding,
                    translation,
                    state,
                    state_key,
                    Some(SafetyState::Carried),
                    CertificateRule::SuccessorMissing,
                    &mut visited,
                )? {
                    queue.push_back(next);
                }
            }
        }
        Ok(())
    }

    /// The closure of a TP-4 instance's product of model states and the
    /// clause's nondeterministic Büchi states.
    #[implements("FR-338-AC-4", "FR-338-AC-5", "FR-338-AC-7")]
    fn run_liveness(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        translation: &mut LivenessTranslation,
        initial: &[Initial<S>],
    ) -> Step<()> {
        let ModelCheckItem::Clause { letters, clause } = self.item else {
            return Err(fault("tp4-clause-item").into());
        };
        let binding = binding.ok_or_else(|| fault("tp4-clause-binding"))?;
        let start = translation
            .automaton
            .initial()
            .map_err(|error| self.automaton_error(error))?;
        if let Some(recording) = &mut self.recording {
            recording.begin_instance();
        }
        let mut visited = Reached::default();
        let mut queue = VecDeque::new();
        for (_, _, state_key, state) in initial {
            self.poll()?;
            self.at_step(None);
            let Some(letter) = self.property_letter(
                &translation.automaton,
                *letters,
                clause,
                binding,
                state,
                true,
                true,
            )?
            else {
                let at = self.product_liveness(translation, state_key.clone(), start)?;
                return Err(Self::reject(CertificateRule::BadState, at));
            };
            let successors = translation
                .automaton
                .successors(start, letter)
                .map_err(|error| self.automaton_error(error))?;
            for automaton in successors {
                let (_, pending) = self.reach_liveness(
                    translation,
                    state.clone(),
                    state_key.clone(),
                    automaton,
                    CertificateRule::InitialMissing,
                    &mut visited,
                )?;
                queue.extend(pending);
            }
        }
        while let Some(pending) = queue.pop_front() {
            self.poll()?;
            let (expansion, cut) = self.expand(&pending.state, &pending.at)?;
            if expansion.findings.iter().any(ModelFinding::leaves_successors_undecided) {
                return Err(Self::reject(CertificateRule::BadState, pending.at));
            }
            if let Some(recording) = &mut self.recording {
                let enabled: Vec<&S::TransitionId> = expansion
                    .successors
                    .iter()
                    .map(|(transition, _)| transition)
                    .collect();
                recording.enable(self.system, pending.index, &enabled)?;
            }
            // ADR-018 SM-4: a model state with no step continues along its
            // stutter edge, unless a method bound cut its steps (ADR-025
            // MB-3, ADR-027 AE-4): a boundary state is never stuttered.
            let stutters = !(cut.memory || cut.instances);
            if expansion.successors.is_empty() && stutters {
                self.liveness_stutter(
                    translation,
                    *letters,
                    clause,
                    binding,
                    &pending,
                    &mut visited,
                    &mut queue,
                )?;
                continue;
            }
            // FSpec FR-380: the stutter closure adds the same edge at every
            // state that has steps.
            if self.stutter_closure && stutters {
                self.liveness_stutter(
                    translation,
                    *letters,
                    clause,
                    binding,
                    &pending,
                    &mut visited,
                    &mut queue,
                )?;
            }
            for (transition, state_key, state) in self.ordered(expansion.successors)? {
                self.poll()?;
                let counted = self.system.counts_step(&transition);
                self.at_step(Some(&transition));
                let Some(letter) = self.property_letter(
                    &translation.automaton,
                    *letters,
                    clause,
                    binding,
                    &state,
                    counted,
                    false,
                )?
                else {
                    let at = self.product_liveness(translation, state_key, pending.automaton)?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                };
                let successors = translation
                    .automaton
                    .successors(pending.automaton, letter)
                    .map_err(|error| self.automaton_error(error))?;
                for automaton in successors {
                    self.count_edge()?;
                    let (to, next) = self.reach_liveness(
                        translation,
                        state.clone(),
                        state_key.clone(),
                        automaton,
                        CertificateRule::SuccessorMissing,
                        &mut visited,
                    )?;
                    if let Some(recording) = &mut self.recording {
                        recording.edge(self.system, pending.index, to, Some(&transition))?;
                    }
                    queue.extend(next);
                }
            }
        }
        Ok(())
    }

    /// The closure of a TP-3 instance's product of model states and the
    /// clause's bad-prefix monitor states (FR-338 `["safety", branches]`):
    /// the monitor is rebuilt from the recompiled clause, each reached
    /// monitor state is keyed by its viable elementary configurations, and a
    /// terminal model state stutters until its product state repeats.
    #[implements("FR-338-AC-4", "FR-338-AC-5", "FR-338-AC-7")]
    fn run_monitored(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        keys: &SafetyStates,
        initial: &[Initial<S>],
    ) -> Step<()> {
        let ModelCheckItem::Clause { letters, clause } = self.item else {
            return Err(fault("monitored-clause-item").into());
        };
        let binding = binding.ok_or_else(|| fault("monitored-clause-binding"))?;
        let max_states = self.limits.max_automaton_states;
        let evaluator_clause = clause;
        let automaton = match self.subject_kind {
            SubjectKind::Ordinary => translate(evaluator_clause, max_states),
            SubjectKind::Protocol => translate_counted(evaluator_clause, max_states),
        }
        .map_err(|error| self.automaton_error(error))?;
        // Only a clause that reads a protocol subject's step kinds can hold an
        // interval debt open across steps that do not count.
        let reads_uncounted = automaton.uncounted().is_some();
        let mut zero = ZeroEdges::<S, MonitoredKey>::new();
        let mut run = MonitoredRun {
            monitor: Monitor::bad_prefix(automaton, max_states)
                .map_err(|error| self.automaton_error(error))?,
            keys,
            binding,
            visited: IdentitySet::default(),
        };
        let start = run
            .monitor
            .initial()
            .map_err(|error| self.automaton_error(error))?;
        let mut queue = VecDeque::new();
        for (_, _, state_key, state) in initial {
            self.poll()?;
            self.at_step(None);
            let letter = self.property_letter(
                run.monitor.automaton(),
                *letters,
                clause,
                binding,
                state,
                true,
                true,
            )?;
            let after = match letter {
                Some(letter) => run
                    .monitor
                    .step(start, letter)
                    .map_err(|error| self.automaton_error(error))?,
                None => {
                    let at = self.product_rejecting(keys, state_key.clone())?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                }
            };
            queue.extend(
                self.reach_monitored(
                    &mut run,
                    state.clone(),
                    state_key.clone(),
                    after,
                    CertificateRule::InitialMissing,
                )?
                .0,
            );
        }
        while let Some(pending) = queue.pop_front() {
            self.poll()?;
            let (expansion, cut) = self.expand(&pending.state, &pending.at)?;
            let owing = reads_uncounted && Self::owes(&run, pending.monitor)?;
            if owing {
                let enabled = expansion
                    .successors
                    .iter()
                    .map(|(transition, _)| transition.clone())
                    .collect();
                zero.enabled
                    .insert((pending.at.model_state.clone(), pending.monitor), enabled);
            }
            if expansion.successors.is_empty() {
                // A state whose every step the memory or instance bound cut
                // is a boundary state, never stuttered (ADR-025 MB-3,
                // ADR-027 AE-4); any other terminal state stutters for ever,
                // each stutter a counted step re-reading its letter (FR-125).
                if cut.memory || cut.instances {
                    continue;
                }
                self.at_step(None);
                queue.extend(self.monitored_step(&mut run, &pending, None, true)?.0);
                continue;
            }
            for (transition, state_key, state) in self.ordered(expansion.successors)? {
                self.poll()?;
                self.count_edge()?;
                let counted = self.system.counts_step(&transition);
                let edge = Some((&state, &state_key));
                self.at_step(Some(&transition));
                let (next, after) = self.monitored_step(&mut run, &pending, edge, counted)?;
                queue.extend(next);
                if owing && !counted && Self::owes(&run, after)? {
                    let from = (pending.at.model_state.clone(), pending.monitor);
                    zero.edges.push((from, (state_key, after), transition));
                }
            }
        }
        // FR-338: the first fair component by product-state order, which is
        // the least product state of any fair component.
        let mut least: Option<ProductStateRef> = None;
        for (state_key, monitor) in self.fair_zero_states(zero)? {
            let at = self.product_monitored(&run, state_key, monitor)?;
            if least.as_ref().is_none_or(|held| at < *held) {
                least = Some(at);
            }
        }
        match least {
            Some(at) => Err(Self::reject(CertificateRule::WitnessFails, at)),
            None => Ok(()),
        }
    }

    /// Whether monitor state `state` owes an interval eventuality that only a
    /// counted step can close: some automaton state it stands for does.
    fn owes(run: &MonitoredRun<'_>, state: StateId) -> Step<bool> {
        let members = run
            .monitor
            .members(state)
            .ok_or_else(|| fault("a-reached-monitor-state-has-members"))?;
        Ok(members
            .iter()
            .any(|member| run.monitor.automaton().owes_eventuality(*member)))
    }

    /// Read the letter of the model state `edge` reaches from `pending` (its
    /// own model state when `edge` is `None`, the terminal stutter) and
    /// reach the monitor state that results.
    fn monitored_step(
        &mut self,
        run: &mut MonitoredRun<'_>,
        pending: &MonitoredPending<S>,
        edge: Option<(&S::State, &StateKey)>,
        counted: bool,
    ) -> Step<(Option<MonitoredPending<S>>, StateId)> {
        let ModelCheckItem::Clause { letters, clause } = self.item else {
            return Err(fault("monitored-clause-item").into());
        };
        let (state, state_key) = edge.unwrap_or((&pending.state, &pending.at.model_state));
        let letter = self.property_letter(
            run.monitor.automaton(),
            *letters,
            clause,
            run.binding,
            state,
            counted,
            false,
        )?;
        let Some(letter) = letter else {
            let at = self.product_rejecting(run.keys, state_key.clone())?;
            return Err(Self::reject(CertificateRule::BadState, at));
        };
        let after = run
            .monitor
            .step(pending.monitor, letter)
            .map_err(|error| self.automaton_error(error))?;
        self.reach_monitored(
            run,
            state.clone(),
            state_key.clone(),
            after,
            CertificateRule::SuccessorMissing,
        )
    }

    /// Reach `state` in the monitor state `after`: reject a rejecting
    /// monitor state, then require the product state in the certificate
    /// under `missing`. `None` when this instance reached it before.
    fn reach_monitored(
        &mut self,
        run: &mut MonitoredRun<'_>,
        state: S::State,
        state_key: StateKey,
        after: StateId,
        missing: CertificateRule,
    ) -> Step<(Option<MonitoredPending<S>>, StateId)> {
        let at = self.product_monitored(run, state_key.clone(), after)?;
        if run
            .monitor
            .is_rejecting(after)
            .map_err(|error| self.automaton_error(error))?
        {
            return Err(Self::reject(CertificateRule::BadState, at));
        }
        if !run.visited.insert((state_key, after)) {
            return Ok((None, after));
        }
        if self.reached >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.reached += 1;
        if !self.members.contains(&at) {
            return Err(Self::reject(missing, at));
        }
        let pending = MonitoredPending {
            state,
            at,
            monitor: after,
        };
        Ok((Some(pending), after))
    }

    /// The product state of `state_key` and the monitor state `state`, keyed
    /// by its viable elementary configurations.
    fn product_monitored(
        &mut self,
        run: &MonitoredRun<'_>,
        state_key: StateKey,
        state: StateId,
    ) -> Step<ProductStateRef> {
        let configurations = run
            .monitor
            .configurations(state, run.keys.max_key_bytes())
            .map_err(|error| self.automaton_error(error))?;
        let key = run
            .keys
            .key(&configurations)
            .map_err(ClosureRefusal::from)?;
        self.product_of(state_key, key)
    }

    /// The rejecting product state `["safety",[]]` of `state_key`.
    fn product_rejecting(
        &mut self,
        keys: &SafetyStates,
        state_key: StateKey,
    ) -> Step<ProductStateRef> {
        let key = keys.key(&[]).map_err(ClosureRefusal::from)?;
        self.product_of(state_key, key)
    }

    /// The stutter edge of the pending model state: the model state repeats
    /// under the property automaton's successors of its letter.
    #[allow(clippy::too_many_arguments)]
    fn liveness_stutter(
        &mut self,
        translation: &mut LivenessTranslation,
        letters: &dyn ModelLetters,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        binding: &fsl_eval::model_subject::ModelInstance,
        pending: &LivenessPending<S>,
        visited: &mut Reached,
        queue: &mut VecDeque<LivenessPending<S>>,
    ) -> Step<()> {
        self.at_step(None);
        let letter = self.property_letter(
            &translation.automaton,
            letters,
            clause,
            binding,
            &pending.state,
            true,
            false,
        )?;
        let Some(letter) = letter else {
            let at = self.product_liveness(
                translation,
                pending.at.model_state.clone(),
                pending.automaton,
            )?;
            return Err(Self::reject(CertificateRule::BadState, at));
        };
        let successors = translation
            .automaton
            .successors(pending.automaton, letter)
            .map_err(|error| self.automaton_error(error))?;
        for automaton in successors {
            self.poll()?;
            self.count_edge()?;
            let (to, next) = self.reach_liveness(
                translation,
                pending.state.clone(),
                pending.at.model_state.clone(),
                automaton,
                CertificateRule::SuccessorMissing,
                visited,
            )?;
            if let Some(recording) = &mut self.recording {
                recording.edge(self.system, pending.index, to, None)?;
            }
            queue.extend(next);
        }
        Ok(())
    }

    /// Read a clause's letter, activation and captures at one model
    /// state. `counted` describes the step into this position.
    #[implements("FR-090-AC-27")]
    #[allow(clippy::too_many_arguments)]
    fn property_letter(
        &self,
        automaton: &PropertyAutomaton,
        letters: &dyn ModelLetters,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        binding: &fsl_eval::model_subject::ModelInstance,
        state: &S::State,
        counted: bool,
        initial: bool,
    ) -> Step<Option<Letter>> {
        let state = self.system.atom_state(state);
        let state = state.as_ref();
        let mut letter = Letter::default();
        let when = automaton.when();
        let active = if let Some(when) = when {
            self.poll()?;
            match self
                .exec
                .eval(|ctx| letters.activation(binding, state, ctx))
            {
                Ok(AtomReading::True) => {
                    letter = letter.with(when);
                    true
                }
                Ok(AtomReading::False) => false,
                Ok(AtomReading::Undefined(_)) => return Ok(None),
                Err(AtomStop::Stopped(stop)) => return Err(record_halt(Box::new(stop))),
                Err(AtomStop::FamilyIncomplete(cause)) => {
                    return Err(family_incomplete(*cause));
                }
                Err(AtomStop::Encoding(error)) => {
                    return Err(ClosureRefusal::Canonical(error).into())
                }
                Err(AtomStop::Fault(internal)) => {
                    return Err(ClosureRefusal::Fault(internal).into());
                }
                Err(AtomStop::Refused(outcome)) => {
                    return Err(fault(refused_invariant(&outcome)).into());
                }
                Err(AtomStop::Unobservable(stop)) => return Err(self.expansion_stop(stop)),
            }
        } else {
            true
        };
        let captures_at_position = match clause.activation() {
            filament_checked::model::temporal::Activation::Origin => initial,
            filament_checked::model::temporal::Activation::Each { .. } => active,
        };
        if captures_at_position && !clause.captures().is_empty() {
            self.poll()?;
            match self.exec.eval(|ctx| letters.captures(binding, state, ctx)) {
                Ok(CaptureReading::Fixed) => {}
                Ok(CaptureReading::Undefined { .. }) => return Ok(None),
                Err(AtomStop::Stopped(stop)) => return Err(record_halt(Box::new(stop))),
                Err(AtomStop::FamilyIncomplete(cause)) => {
                    return Err(family_incomplete(*cause));
                }
                Err(AtomStop::Encoding(error)) => {
                    return Err(ClosureRefusal::Canonical(error).into())
                }
                Err(AtomStop::Fault(internal)) => {
                    return Err(ClosureRefusal::Fault(internal).into());
                }
                Err(AtomStop::Refused(outcome)) => {
                    return Err(fault(refused_invariant(&outcome)).into());
                }
                Err(AtomStop::Unobservable(stop)) => return Err(self.expansion_stop(stop)),
            }
        }
        for (index, atom) in automaton.atoms().iter().enumerate() {
            let Some(holds) = self.atom(letters, *atom, binding, state)? else {
                return Ok(None);
            };
            if holds {
                let atom = Atom::new(index).map_err(|_| fault("letter-atom-in-range"))?;
                letter = letter.with(atom);
            }
        }
        if !counted {
            if let Some(uncounted) = automaton.uncounted() {
                letter = letter.with(uncounted);
            }
        }
        Ok(Some(letter))
    }

    /// Reach `state` by its state key `state_key` in the automaton state
    /// `automaton`: require it in the certificate under `missing`. The state
    /// is pending unless this instance reached it before; its recording
    /// index comes back either way.
    fn reach_liveness(
        &mut self,
        translation: &LivenessTranslation,
        state: S::State,
        state_key: StateKey,
        automaton: StateId,
        missing: CertificateRule,
        visited: &mut Reached,
    ) -> Step<(usize, Option<LivenessPending<S>>)> {
        if let Some(index) = visited.get(&(state_key.clone(), automaton)) {
            return Ok((*index, None));
        }
        let at = self.product_liveness(translation, state_key.clone(), automaton)?;
        if self.reached >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.reached += 1;
        if !self.members.contains(&at) {
            return Err(Self::reject(missing, at));
        }
        let index = match &mut self.recording {
            Some(recording) => {
                let accepting: Vec<bool> = (0..translation.automaton.acceptance_set_count())
                    .map(|set| translation.automaton.is_accepting_in(set, automaton))
                    .collect();
                recording
                    .reach(&at, &accepting)
                    .ok_or_else(|| fault("tp4-instances-share-acceptance-sets"))?
            }
            None => 0,
        };
        visited.insert((state_key, automaton), index);
        Ok((
            index,
            Some(LivenessPending {
                state,
                at,
                automaton,
                index,
            }),
        ))
    }

    fn product_liveness(
        &mut self,
        translation: &LivenessTranslation,
        state_key: StateKey,
        state: StateId,
    ) -> Step<ProductStateRef> {
        let buchi = match translation
            .automaton
            .buchi_state(state, translation.keys.max_key_bytes())
        {
            Ok(buchi) => buchi,
            Err(fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. }) => {
                return Err(ClosureRefusal::Encoding.into());
            }
            Err(_) => return Err(fault("tp4-state-key-bridge").into()),
        };
        let key = translation.keys.key(&buchi).map_err(ClosureRefusal::from)?;
        self.product_of(state_key, key)
    }

    fn automaton_error(&self, error: fsl_eval::automaton::AutomatonError) -> Halt {
        match error {
            fsl_eval::automaton::AutomatonError::StateLimit { limit } => {
                stopped(ModelCheckLimit::MaxAutomatonStates, limit)
            }
            fsl_eval::automaton::AutomatonError::KeyEncodingLimit { .. } => {
                ClosureRefusal::Encoding.into()
            }
            fsl_eval::automaton::AutomatonError::Cancelled(_) => match self.exec.poll_route() {
                Err(record) => record_halt(record),
                Ok(()) => fault("a-cancelled-run-has-a-cause").into(),
            },
            _ => fault("automaton-transition").into(),
        }
    }

    /// The closure of a bounded instance (TP-2): every product state of a
    /// model state, its bounded monitor state and, up to one past the
    /// horizon, its counted distance, from the initial states.
    #[implements("FR-338-AC-10", "FR-338-AC-28")]
    fn run_bounded(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        translation: &BoundedTranslation,
        initial: &[Initial<S>],
    ) -> Step<()> {
        let ModelCheckItem::Clause { letters, .. } = self.item else {
            return Err(fault("clause-item-translation").into());
        };
        let binding = binding.ok_or_else(|| fault("clause-instance-binding"))?;
        let mut run = BoundedRun {
            translation,
            letters: *letters,
            binding,
            visited: IdentitySet::default(),
            readings: StateKeyMap::default(),
            guards: StateKeyMap::default(),
        };
        let mut queue = VecDeque::new();
        let mut zero = ZeroEdges::<S, BoundedKey>::new();
        for (_, _, state_key, state) in initial {
            self.at_step(None);
            let (pending, _, _) = self.reach_bounded(
                &mut run,
                state.clone(),
                state_key.clone(),
                None,
                CertificateRule::InitialMissing,
            )?;
            queue.extend(pending);
        }
        // Only an `eventually` debt can stay open on a loop of steps that
        // do not count: a surviving `always` obligation discharges at its
        // closed boundary and fails on no letter the loop reads twice.
        let owes = translation.kind() == BoundedKind::Eventually;
        while let Some(pending) = queue.pop_front() {
            self.poll()?;
            let (expansion, cut) = self.expand(&pending.state, &pending.at)?;
            if owes && matches!(pending.automaton, BoundedState::Open { .. }) {
                let key = (
                    pending.at.model_state.clone(),
                    pending.automaton,
                    pending.distance,
                );
                let enabled = expansion
                    .successors
                    .iter()
                    .map(|(transition, _)| transition.clone())
                    .collect();
                zero.enabled.insert(key, enabled);
            }
            if expansion.successors.is_empty() {
                // A state whose every step the memory or instance bound cut
                // is a boundary state, never closed (ADR-025 MB-3, ADR-027
                // AE-4); any other terminal state closes the monitor by the
                // bounded profile's closed-boundary rule (FSpec FR-091).
                if cut.memory || cut.instances {
                    continue;
                }
                if translation.stutters() {
                    // The infinite trace stutters the terminal state for
                    // ever: one counted step back into it (FR-125).
                    let state_key = pending.at.model_state.clone();
                    self.at_step(None);
                    let (next, _, _) = self.reach_bounded(
                        &mut run,
                        pending.state.clone(),
                        state_key,
                        Some((pending.automaton, pending.distance, true)),
                        CertificateRule::SuccessorMissing,
                    )?;
                    queue.extend(next);
                } else if translation.terminal(pending.automaton).is_rejecting() {
                    return Err(Self::reject(CertificateRule::BadState, pending.at));
                }
                continue;
            }
            for (transition, state_key, state) in self.ordered(expansion.successors)? {
                self.poll()?;
                self.count_edge()?;
                let counted = self.system.counts_step(&transition);
                let holds_open =
                    owes && !counted && matches!(pending.automaton, BoundedState::Open { .. });
                self.at_step(Some(&transition));
                let (next, after, distance) = self.reach_bounded(
                    &mut run,
                    state,
                    state_key.clone(),
                    Some((pending.automaton, pending.distance, counted)),
                    CertificateRule::SuccessorMissing,
                )?;
                queue.extend(next);
                if holds_open && matches!(after, BoundedState::Open { .. }) {
                    let from = (
                        pending.at.model_state.clone(),
                        pending.automaton,
                        pending.distance,
                    );
                    zero.edges
                        .push((from, (state_key, after, distance), transition));
                }
            }
        }
        let mut least: Option<ProductStateRef> = None;
        for key in self.fair_zero_states(zero)? {
            let at = self.bounded_ref(&run, &key)?;
            if least.as_ref().is_none_or(|held| at < *held) {
                least = Some(at);
            }
        }
        match least {
            Some(at) => Err(Self::reject(CertificateRule::WitnessFails, at)),
            None => Ok(()),
        }
    }

    /// FR-338 "Protocol non-progress acceptance": a cycle of steps that do
    /// not count among the product states that hold an `eventually` debt
    /// open, fair under the subject's scheduler constraints and the item's
    /// own (ADR-019), is a behaviour that never meets the interval, so the
    /// closure is no proof. The product states of every fair component, which
    /// the caller orders to find where the check fails.
    fn fair_zero_states<K: Ord + Clone>(&mut self, zero: ZeroEdges<S, K>) -> Step<Vec<K>> {
        if zero.edges.is_empty() {
            return Ok(Vec::new());
        }
        let ModelCheckItem::Clause { clause, .. } = self.item else {
            return Err(fault("clause-item-translation").into());
        };
        let mut graph = ZeroGraph::<S>::new();
        let mut vertex_of = BTreeMap::new();
        let mut keys = Vec::with_capacity(zero.enabled.len());
        for (key, enabled) in &zero.enabled {
            vertex_of.insert(key.clone(), graph.vertex(self.system, enabled)?);
            keys.push(key.clone());
        }
        for (from, to, transition) in &zero.edges {
            let (Some(from), Some(to)) = (vertex_of.get(from), vertex_of.get(to)) else {
                return Err(fault("an-edge-joins-two-states").into());
            };
            graph.edge(self.system, *from, *to, transition)?;
        }
        let fair = match self.exec.read(|ctx| {
            graph.fair_states(
                self.system,
                self.context,
                clause.fairness(),
                clause.protocol_fairness(),
                ctx,
            )
        }) {
            Ok(fair) => fair,
            Err(ZeroProgressStop::Cancelled) => {
                self.poll()?;
                return Err(fault("a-cancelled-run-has-a-cause").into());
            }
            Err(ZeroProgressStop::Constraint(error)) => {
                return Err(constraint_refusal(error).into())
            }
            Err(ZeroProgressStop::Graph) => {
                return Err(fault("the-zero-progress-graph-is-built-from-states").into());
            }
        };
        fair.iter()
            .map(|vertex| {
                keys.get(*vertex)
                    .cloned()
                    .ok_or_else(|| fault("a-vertex-is-a-state").into())
            })
            .collect()
    }

    /// Whether the `on each` activation of the clause holds at `state`
    /// (always, when it has no `when` condition); `None` when the condition
    /// reads undefined.
    fn activation_reading(
        &self,
        run: &mut BoundedRun<'_>,
        state: &S::State,
        state_key: &StateKey,
    ) -> Step<Option<bool>> {
        let ModelCheckItem::Clause { clause, .. } = self.item else {
            return Err(fault("clause-item-translation").into());
        };
        if clause.activation()
            != (filament_checked::model::temporal::Activation::Each { guarded: true })
        {
            return Ok(Some(true));
        }
        if !self.reads_steps() {
            if let Some(reading) = run.guards.get(state_key) {
                return Ok(*reading);
            }
        }
        self.poll()?;
        let atom_state = self.system.atom_state(state);
        let (letters, binding) = (run.letters, run.binding);
        let reading = match self
            .exec
            .eval(|ctx| letters.activation(binding, atom_state.as_ref(), ctx))
        {
            Ok(AtomReading::True) => Some(true),
            Ok(AtomReading::False) => Some(false),
            Ok(AtomReading::Undefined(_)) => None,
            Err(AtomStop::Stopped(stop)) => return Err(record_halt(Box::new(stop))),
            Err(AtomStop::FamilyIncomplete(cause)) => return Err(family_incomplete(*cause)),
            Err(AtomStop::Encoding(error)) => return Err(ClosureRefusal::Canonical(error).into()),
            Err(AtomStop::Fault(internal)) => return Err(ClosureRefusal::Fault(internal).into()),
            Err(AtomStop::Refused(outcome)) => {
                return Err(fault(refused_invariant(&outcome)).into());
            }
            Err(AtomStop::Unobservable(stop)) => return Err(self.expansion_stop(stop)),
        };
        run.guards.insert(state_key.clone(), reading);
        Ok(reading)
    }

    /// The certificate's reference to the bounded product state `key`.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn bounded_ref(&mut self, run: &BoundedRun<'_>, key: &BoundedKey) -> Step<ProductStateRef> {
        let automaton = run.translation.key(key.1).map_err(ClosureRefusal::from)?;
        self.product_of(key.0.clone(), automaton)
    }

    /// Reach `state` by its state key `state_key` from the monitor state and
    /// counted distance `before` (`None` at position zero) by a step that
    /// counts or not: read its letter when the claim reads its distance,
    /// reject a bad state, then require it in the certificate under
    /// `missing`. The state is pending unless this instance reached it
    /// before; the monitor state and counted distance it was read to come
    /// back either way.
    fn reach_bounded(
        &mut self,
        run: &mut BoundedRun<'_>,
        state: S::State,
        state_key: StateKey,
        before: Option<(BoundedState, u64, bool)>,
        missing: CertificateRule,
    ) -> Step<(Option<BoundedPending<S>>, BoundedState, u64)> {
        let horizon = run.translation.horizon();
        let each = run.translation.each();
        // An `on each` monitor reads every position, so no distance decides
        // what it reads; it is not part of its product state.
        let distance = match before {
            _ if each => 0,
            None => 0,
            Some((_, distance, counted)) => distance
                .saturating_add(u64::from(counted))
                .min(horizon.saturating_add(1)),
        };
        // UE-1: a guarded activation's condition is read before the
        // captures and the atom.
        let activates = if each {
            match self.activation_reading(run, &state, &state_key)? {
                Some(activates) => activates,
                None => {
                    let key = run
                        .translation
                        .key(BoundedState::Reject)
                        .map_err(ClosureRefusal::from)?;
                    let at = self.product_of(state_key.clone(), key)?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                }
            }
        } else {
            true
        };
        // A position past the horizon is never read (ADR-018 UE-1), and a
        // step that counts out of the window closes it before its letter.
        let holds = if each || distance <= horizon {
            if (!each || activates)
                && !self.captured(
                    run.letters,
                    run.binding,
                    &self.system.atom_state(&state),
                    before.is_none(),
                )?
            {
                let key = run
                    .translation
                    .key(BoundedState::Reject)
                    .map_err(ClosureRefusal::from)?;
                let at = self.product_of(state_key.clone(), key)?;
                return Err(Self::reject(CertificateRule::BadState, at));
            }
            // A reading that depends on the edge into the state is not kept
            // by state (FSpec FR-828-AC-3).
            let cached = if self.reads_steps() {
                None
            } else {
                run.readings.get(&state_key).copied()
            };
            let reading = match cached {
                Some(reading) => reading,
                None => {
                    let reading = self.atom(
                        run.letters,
                        run.translation.atom(),
                        run.binding,
                        &self.system.atom_state(&state),
                    )?;
                    run.readings.insert(state_key.clone(), reading);
                    reading
                }
            };
            match reading {
                Some(holds) => holds,
                None => {
                    let key = run
                        .translation
                        .key(BoundedState::Reject)
                        .map_err(ClosureRefusal::from)?;
                    let at = self.product_of(state_key.clone(), key)?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                }
            }
        } else {
            false
        };
        let after = match (before, each) {
            (None, false) => run.translation.start(holds),
            (None, true) => run.translation.start_each(holds, activates),
            (Some((monitor, _, counted)), false) => run.translation.step(monitor, counted, holds),
            (Some((monitor, _, counted)), true) => run.translation.step_each(
                monitor,
                CheckerOnEachStep {
                    counted,
                    holds,
                    activates,
                },
            ),
        };
        let key = run.translation.key(after).map_err(ClosureRefusal::from)?;
        let at = self.product_of(state_key.clone(), key)?;
        if after.is_rejecting() {
            return Err(Self::reject(CertificateRule::BadState, at));
        }
        if run.visited.contains(&(state_key.clone(), after, distance)) {
            return Ok((None, after, distance));
        }
        if self.reached >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.reached += 1;
        run.visited.insert((state_key.clone(), after, distance));
        if !self.members.contains(&at) {
            return Err(Self::reject(missing, at));
        }
        let pending = BoundedPending {
            state,
            at,
            automaton: after,
            distance,
        };
        Ok((Some(pending), after, distance))
    }

    /// The successors of an expansion in FR-101's canonical order, each
    /// with its state key.
    #[implements("FR-259-AC-7", "FR-338-AC-32")]
    fn ordered(&self, successors: Vec<(S::TransitionId, S::State)>) -> Step<Vec<Keyed<S>>> {
        let mut keyed = Vec::new();
        growth(&mut keyed, successors.len(), &self.exec)?;
        for (transition, state) in successors {
            let order = self
                .system
                .encoded_transition_key(&transition, self.limits.identity)?;
            // ClauseConstraints currently admits only the in-memory key
            // sources documented above; retaining their exact immutable key
            // avoids a byte copy and re-wrapping the same identity.
            let state_key = self
                .exec
                .read(|ctx| {
                    self.system
                        .encoded_state_key(&state, self.limits.identity, ctx)
                })
                .map_err(key_halt)?;
            keyed.push((order, state_key, transition, state));
        }
        keyed.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        Ok(keyed
            .into_iter()
            .map(|(_, state_key, transition, state)| (transition, state_key, state))
            .collect())
    }

    /// Count one newly materialized edge against `max_transitions`.
    fn count_edge(&mut self) -> Step<()> {
        if self.edges >= self.limits.limits.max_transitions {
            return Err(stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            ));
        }
        self.edges += 1;
        Ok(())
    }

    /// Reach `state` by its state key `state_key` from the automaton state
    /// `before` (`None` at position zero): read its letter, reject a bad
    /// state, then require it in the certificate under `missing`. `None`
    /// when this instance reached it before.
    #[allow(clippy::too_many_arguments)]
    fn reach(
        &mut self,
        binding: Option<&fsl_eval::model_subject::ModelInstance>,
        translation: &SafetyTranslation,
        state: S::State,
        state_key: StateKey,
        before: Option<SafetyState>,
        missing: CertificateRule,
        visited: &mut StateKeySet,
    ) -> Step<Option<Pending<S>>> {
        if matches!(
            self.item,
            ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. }
        ) && self.system.loop_proof_violation(&state).is_some()
        {
            let at = self.product(translation, state_key, SafetyState::Rejected)?;
            return Err(Self::reject(CertificateRule::BadState, at));
        }
        // A clause that reads a step identity reads a state at each edge into
        // it (FSpec FR-828-AC-3): a state reached before is read again, so a
        // violation at a later edge is not hidden by the first.
        let seen = visited.contains(&state_key);
        if seen && !self.reads_steps() {
            return Ok(None);
        }
        let (after, expansion) = match translation.item() {
            SafetyItem::ReachableInvariant { atom } => {
                let ModelCheckItem::Clause { letters, .. } = self.item else {
                    return Err(fault("clause-item-translation").into());
                };
                let bound = binding.ok_or_else(|| fault("clause-instance-binding"))?;
                if !self.captured(
                    *letters,
                    bound,
                    &self.system.atom_state(&state),
                    before.is_none(),
                )? {
                    let at = self.product(translation, state_key, SafetyState::Rejected)?;
                    return Err(Self::reject(CertificateRule::BadState, at));
                }
                match self.atom(*letters, atom, bound, &self.system.atom_state(&state))? {
                    Some(holds) => (translation.read(before, holds), None),
                    None => {
                        let at = self.product(translation, state_key, SafetyState::Rejected)?;
                        return Err(Self::reject(CertificateRule::BadState, at));
                    }
                }
            }
            SafetyItem::RaceFreedom => (translation.read(before, true), None),
            // FR-338 and FR-951: `I` is the invariant's body over every
            // object of the state's model state that conforms to its context
            // type; a false or undefined `I` makes the product state bad.
            SafetyItem::StateInvariant => {
                let ModelCheckItem::Invariant { clause } = self.item else {
                    return Err(fault("invariant-item-translation").into());
                };
                let value = self
                    .exec
                    .eval(|ctx| {
                        self.model.constraint_value(
                            &self.system.atom_state(&state),
                            clause.name,
                            ctx,
                        )
                    })
                    .map_err(|stop| self.expansion_stop(stop))?;
                match value {
                    ConstraintValue::Holds => (translation.read(before, true), None),
                    ConstraintValue::Boundary | ConstraintValue::Undefined { .. } => {
                        let at = self.product(translation, state_key, SafetyState::Rejected)?;
                        return Err(Self::reject(CertificateRule::BadState, at));
                    }
                    ConstraintValue::FamilyIncomplete(cause) => {
                        return Err(Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
                            IncompleteCause::FamilySemanticIncomplete(cause),
                        ))));
                    }
                }
            }
            SafetyItem::LoopInvariant | SafetyItem::LoopTermination => {
                (translation.read(before, true), None)
            }
            SafetyItem::DeadlockFreedom => {
                if !self.models.contains(&state_key) {
                    let at = self.product(translation, state_key.clone(), SafetyState::Carried)?;
                    return Err(Self::reject(missing, at));
                }
                let carried = self.product(translation, state_key.clone(), SafetyState::Carried)?;
                let (expansion, cut) = self.expand(&state, &carried)?;
                // ADR-025 MB-3: a state whose only enabled steps were cut at
                // the memory bound is a boundary state, never a deadlock; the
                // check then settles `MemoryBoundReached`.
                let boundary = expansion.successors.is_empty() && self.limited.contains(&state_key);
                let class = if boundary {
                    TerminalClass::NotTerminal
                } else {
                    self.exec
                        .eval(|ctx| {
                            self.system
                                .terminal_class(&state, &expansion, cut.clone(), ctx)
                        })
                        .map_err(|stop| self.expansion_stop(stop))?
                };
                let holds = match class {
                    TerminalClass::NotTerminal | TerminalClass::Intended => true,
                    TerminalClass::Deadlocked => false,
                    TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. } => {
                        let at = self.product(translation, state_key, SafetyState::Rejected)?;
                        return Err(Self::reject(CertificateRule::BadState, at));
                    }
                };
                (translation.read(before, holds), Some((expansion, cut)))
            }
        };
        let at = self.product(translation, state_key.clone(), after)?;
        if after.is_rejecting() {
            return Err(Self::reject(CertificateRule::BadState, at));
        }
        if seen {
            return Ok(None);
        }
        if self.reached >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.reached += 1;
        visited.insert(state_key);
        if !self.members.contains(&at) {
            return Err(Self::reject(missing, at));
        }
        Ok(Some(Pending {
            state,
            at,
            expansion,
        }))
    }

    /// Expand the reached product state `at`: a contract conjunction the
    /// expansion could not determine makes it bad (ADR-018 UE-6, V-6). A
    /// step the memory model cut at its bound records `at`'s model state as
    /// bound-limited (ADR-025 MB-3), and one the instance bound left an
    /// `activate` step of unexpanded as instance-limited (ADR-027 AE-4).
    fn expand(&mut self, state: &S::State, at: &ProductStateRef) -> Step<SubjectExpansion<S>> {
        self.poll()?;
        let (expansion, cut) = self
            .exec
            .eval(|ctx| {
                self.system
                    .successors_bounded_with_identity(state, self.limits.identity, ctx)
            })
            .map_err(|error| self.key_expansion_stop(error))?;
        if cut.memory {
            self.limited.insert(at.model_state.clone());
        }
        if cut.instances {
            self.instance_limited.insert(at.model_state.clone());
        }
        if expansion.findings.iter().any(ModelFinding::leaves_successors_undecided) {
            return Err(Self::reject(CertificateRule::BadState, at.clone()));
        }
        Ok((expansion, cut))
    }

    /// The product state of `state_key` and `state` under `instance`'s
    /// context, charging a newly materialized automaton key.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn product(
        &mut self,
        translation: &SafetyTranslation,
        state_key: StateKey,
        state: SafetyState,
    ) -> Step<ProductStateRef> {
        let key = translation.key(state).map_err(ClosureRefusal::from)?;
        self.product_of(state_key, key)
    }

    /// The product state of `state_key` and the automaton key `key`, charging
    /// a newly materialized key.
    fn product_of(&mut self, state_key: StateKey, key: AutomatonStateKey) -> Step<ProductStateRef> {
        if !self.keys.contains(&key) {
            let count = widen(self.keys.len());
            if count >= self.limits.max_automaton_states {
                return Err(stopped(
                    ModelCheckLimit::MaxAutomatonStates,
                    self.limits.max_automaton_states,
                ));
            }
            self.keys.insert(key.clone());
        }
        Ok(ProductStateRef {
            model_state: state_key,
            automaton_state: key,
        })
    }

    /// The `holds` atom `atom` for the bound `instance` at `state`: `None`
    /// when it is undefined.
    #[implements("FR-090-AC-27")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn atom(
        &self,
        letters: &dyn ModelLetters,
        atom: filament_checked::model::temporal::FormulaNodeId,
        instance: &fsl_eval::model_subject::ModelInstance,
        state: &ModelSimState,
    ) -> Step<Option<bool>> {
        self.poll()?;
        match self
            .exec
            .eval(|ctx| letters.atom(atom, instance, state, ctx))
        {
            Ok(AtomReading::True) => Ok(Some(true)),
            Ok(AtomReading::False) => Ok(Some(false)),
            Ok(AtomReading::Undefined(_)) => Ok(None),
            Err(AtomStop::Stopped(stop)) => Err(record_halt(Box::new(stop))),
            Err(AtomStop::FamilyIncomplete(cause)) => Err(family_incomplete(*cause)),
            Err(AtomStop::Encoding(error)) => Err(ClosureRefusal::Canonical(error).into()),
            Err(AtomStop::Fault(internal)) => Err(ClosureRefusal::Fault(internal).into()),
            Err(AtomStop::Refused(outcome)) => Err(fault(refused_invariant(&outcome)).into()),
            Err(AtomStop::Unobservable(stop)) => Err(self.expansion_stop(stop)),
        }
    }

    /// FR-337 "Capture observation": whether the clause's captures have a
    /// value at `state`, where the clause fixes them: position 0 of an `on
    /// origin` clause (`initial`), each position of an `on each` clause. A
    /// capture with no value is a bad state, as an undefined atom is.
    #[implements("FR-090-AC-27")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn captured(
        &self,
        letters: &dyn ModelLetters,
        instance: &fsl_eval::model_subject::ModelInstance,
        state: &ModelSimState,
        initial: bool,
    ) -> Step<bool> {
        let ModelCheckItem::Clause { clause, .. } = self.item else {
            return Ok(true);
        };
        let fixes = match clause.activation() {
            filament_checked::model::temporal::Activation::Origin => initial,
            filament_checked::model::temporal::Activation::Each { .. } => true,
        };
        if !fixes || clause.captures().is_empty() {
            return Ok(true);
        }
        self.poll()?;
        match self.exec.eval(|ctx| letters.captures(instance, state, ctx)) {
            Ok(CaptureReading::Fixed) => Ok(true),
            Ok(CaptureReading::Undefined { .. }) => Ok(false),
            Err(AtomStop::Stopped(stop)) => Err(record_halt(Box::new(stop))),
            Err(AtomStop::FamilyIncomplete(cause)) => Err(family_incomplete(*cause)),
            Err(AtomStop::Encoding(error)) => Err(ClosureRefusal::Canonical(error).into()),
            Err(AtomStop::Fault(internal)) => Err(ClosureRefusal::Fault(internal).into()),
            Err(AtomStop::Refused(outcome)) => Err(fault(refused_invariant(&outcome)).into()),
            Err(AtomStop::Unobservable(stop)) => Err(self.expansion_stop(stop)),
        }
    }

    fn key_expansion_stop(&self, error: ModelKeyExpansionError) -> Halt {
        match error {
            ModelKeyExpansionError::Expansion(stop) => self.expansion_stop(stop),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(error)) => {
                ClosureRefusal::Canonical(error).into()
            }
            ModelKeyExpansionError::Key(other) => ClosureRefusal::KeyConstruction(other).into(),
        }
    }

    fn expansion_stop(&self, stop: ExpansionFailure) -> Halt {
        expansion_halt(&stop, self.budgets, Checker::Closure)
    }
}

fn fault(invariant: &'static str) -> ClosureRefusal {
    Checker::Closure.fault(invariant)
}

/// The halt of a route stop (cancel, deadline or a bound): the check is
/// stopped with the observed record and settles nothing.
/// The halt of a state key that was not built: an encoding refusal refuses
/// the check, a kernel stop is settled by the route at the end.
/// The clause `item` names in `package`, read under `exec`; a kernel stop of
/// the reading is settled to the check's result, never refused.
fn own_clause<'p>(
    package: &SubjectPackage<'p>,
    item: &CheckItem<'_>,
    exec: &EvalContext<'_>,
) -> Result<Option<OwnClause<'p>>, Result<TemporalCertificateCheck, ClosureRefusal>> {
    match own_item_clause(package, item, exec) {
        Ok(clause) => Ok(clause),
        Err(ItemRefusal::Stopped(stop)) => Err(finish(Err(record_halt(Box::new(stop))), exec)),
        Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Stopped(stop))) => {
            Err(finish(Err(Halt::Kernel(stop)), exec))
        }
        Err(refusal) => Err(Err(refusal.into())),
    }
}

pub(super) fn key_halt(error: fsl_eval::simulation::StateKeyError) -> Halt {
    match error {
        fsl_eval::simulation::StateKeyError::Encoding(refusal) => refusal.into(),
        fsl_eval::simulation::StateKeyError::Stopped(stop) => record_halt(Box::new(stop)),
        fsl_eval::simulation::StateKeyError::NotAStop(failure) => Halt::Kernel(failure.0),
    }
}

pub(super) fn record_halt(record: Box<StopRecord>) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
        crate::certificate::exact_ops::stopped_cause(record),
    )))
}

#[cfg(test)]
mod tests {
    use super::{
        loop_proof_target, on_each_activation, ProtocolLoopProofKind, ProtocolLoopProofTarget,
    };
    use crate::CheckItem;
    use filament_checked::model::protocol::CheckedActivation;
    use filament_checked::model::protocol::ProtocolNodeId;

    /// Hand-derived: `activation on each` binds a run by `max_live_instances`,
    /// `activation on origin` does not; an `on each` activation with no guard
    /// is still `on each`, and a default activation is `on origin`.
    #[test]
    fn the_checker_reads_the_on_each_activation_from_the_checked_activation() {
        let on_each = |guard| CheckedActivation::OnEach {
            binder: "opened".to_owned(),
            record_type: Box::new(filament_exact::ValueType::Boolean),
            guard,
            guard_slot_names: Vec::new(),
        };
        assert!(on_each_activation(&on_each(None)));
        assert!(!on_each_activation(&CheckedActivation::Origin));
        assert!(!on_each_activation(&CheckedActivation::default()));
    }

    #[test]
    fn closure_requests_retain_the_repeat_and_obligation_kind() {
        let repeat = ProtocolNodeId::new(7);
        assert_eq!(
            loop_proof_target(&CheckItem::LoopInvariant { repeat }),
            Some(ProtocolLoopProofTarget {
                repeat,
                kind: ProtocolLoopProofKind::Invariant,
            })
        );
        assert_eq!(
            loop_proof_target(&CheckItem::LoopTermination { repeat }),
            Some(ProtocolLoopProofTarget {
                repeat,
                kind: ProtocolLoopProofKind::Termination,
            })
        );
    }
}
