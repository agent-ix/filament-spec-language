// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-149 (ADR-020 CT-1 to CT-3, ADR-018 PC-2, PC-5, ADR-029 CB-2): the
//! simulation certificate EN-1 returns with a holding refinement safety half,
//! and [`check_simulation_certificate`], the core's checker of it.
//!
//! The checker reads nothing from the engine but the certificate. It
//! re-opens the refinement's two `ModelSystem`s from their own checked bindings, runs
//! [`check_initial`] on every concrete initial state, recomputes the concrete
//! successors of every position and runs `check_step` on every one of them.
//! It applies its rules in this order and rejects at the first failing
//! position in index order:
//!
//! 1. identity: a certificate that names another refinement than the claim's
//!    (the request's `refinement`) is refused `stale_dependency`/`content-mismatch`
//!    ([`SimulationRefusal::Undeclared`]);
//! 2. `Malformed`, before any recomputation: the lists do not match in
//!    length, or a position has no state because no initial state and no
//!    earlier edge reaches it;
//! 3. `InitialMismatch`: an initial state does not pass with the listed
//!    position;
//! 4. per position: `BadState` (a contract of the concrete model is
//!    undecided, so its successors are not known), `SuccessorsDiffer`, then
//!    per edge `StepFails` and `PostDiffers`.
//!
//! The positions count against `max_states` and the edges against
//! `max_transitions`, and a `check_step` that a budget stops ends the check
//! `Stopped`, never `Rejected`.
//!
//! Identity of the packages and the obligation is FR-144's, which refuses a
//! certificate before this checker runs; the checker reads the refinement
//! node only, so the certificate carries the refinement's declared name and
//! no package or obligation identity yet. A position carries the key of its
//! `HistoryValues` (FR-138), so product states that differ only in history
//! are different positions. The `UndefinedEvaluation`
//! verdict writes its `where` and `cause` as kinds only; FR-127's full
//! encoding of them is remaining work on QSL-549.

pub(crate) use fsl_replay_base::certificate::simulation::vocabulary;
use fsl_replay_base::proof_result::failed_step::UndeterminedStepExt as _;
pub use vocabulary::{CertifiedEdge, CertifiedPosition, SimulationCertificate};

use filament_exact::Stop;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::model::{
    check_model_bounds, ClauseOutcome, ModelFinding, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::protocol::ProtocolTransition;
use fsl_eval::simulation::{StateKey, StateKeyError};
use fsl_eval::simulation::{TransitionSystem, BOUND_POSITIONS};
use fsl_package_base::CheckedPackage;
use fsl_package_read::input_preparation::{InputPreparationFailure, InputPreparationStop};
use ix_trace_rs::implements;

use crate::certificate::check::{
    expansion_halt, finish, poll, stopped, widen, Budgets, Checker, Halt, Step,
};
use crate::certificate::closure::{
    admit_capacity_rule, key_halt, CapacityAdmissionRefusal, CertificateRejection, ClosureRefusal,
    TemporalCertificateCheck,
};
use crate::certificate::exact_ops::growth;
use crate::certificate::subject::{CheckedSubject, SubjectPackage};
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::limits::model_check_limits::ModelCheckLimits;
use crate::refinement::failure::{StepVerdict, Undetermined};
use crate::refinement::map::EvalFailure;
use crate::refinement::package::{
    read_package_refinement, PackageRefinement, PackageRefinementRefusal,
};
use crate::refinement::protocol_system::{
    protocol_initial, protocol_model_state, protocol_state_key, protocol_successors,
    protocol_transition_key, vocabulary::AbstractProtocolSystem,
};
use crate::refinement::vocabulary::SubjectRefusal;
use crate::refinement::{
    check_initial, check_step_for_model, ConcreteStep, RefinementPosition, RefinementSystems,
};
use crate::refinement::{ProtocolBindingData, ProtocolSystemsRefusal};
use crate::RefinementFailure;
pub use fsl_replay_base::proof_result::failed_step::{
    EvaluationOutcome, FailedStep, UndeterminedStep,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use vocabulary::ConcreteTransition;

/// Whether the listed position `listed` is `position`: its concrete
/// state's key, its history key and its abstract states' keys, in
/// order (FR-149, and FR-245's refinement form).
#[implements("FR-149-AC-13")]
pub(crate) fn position_matches(
    concrete: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    protocol: Option<&AbstractProtocolSystem<'_>>,
    listed: &CertifiedPosition,
    position: &RefinementPosition,
    ctx: &EvalContext<'_>,
) -> Result<bool, StateKeyError> {
    let (bytes, _) = match (protocol, &position.concrete_protocol) {
        (Some(system), Some(state)) => protocol_state_key(system, state, ctx)?,
        (None, None) => concrete.state_key_of(&position.concrete, ctx)?,
        _ => return Ok(false),
    };
    let state = StateKey::from_canonical_bytes(bytes);
    if listed.concrete != state {
        return Ok(false);
    }
    if listed.history != position.history.key(concrete)? {
        return Ok(false);
    }
    if listed
        .candidate_clock_blocks
        .as_ref()
        .is_some_and(|blocks| blocks != &position.candidate_clock_blocks)
    {
        return Ok(false);
    }
    let mut keys = Vec::new();
    growth(&mut keys, position.abstract_states.len(), ctx)?;
    for candidate in &position.abstract_states {
        let (bytes, _) = abstract_system.state_key_of(candidate, ctx)?;
        keys.push(StateKey::from_canonical_bytes(bytes));
    }
    Ok(listed.abstract_states == keys)
}

/// Match the transition identity and its independently recomputed results.
#[implements("FR-217-AC-12", "FR-149-AC-14")]
pub(crate) fn protocol_step_matches(
    listed: &ProtocolTransition,
    actual: &ProtocolTransition,
) -> bool {
    fsl_replay_base::model_check::replay::vocabulary::same_typed_protocol_step(actual, listed)
        && listed.send_record() == actual.send_record()
        && listed.memory_component() == actual.memory_component()
        && listed.finished_recovery_summary() == actual.finished_recovery_summary()
}

/// The outcome of `cause`: a mapping read's evaluation, or a successor
/// set that could not be decided. An evaluation that a stop ended is no
/// outcome: the check stops with its record ([`stop_of_undetermined`]).
pub(crate) fn evaluation_of_undetermined(_cause: &Undetermined) -> EvaluationOutcome {
    EvaluationOutcome::Refused
}

/// The kernel stop of `cause`, when its evaluation was ended by a cancel,
/// a deadline or a bound rather than by a refusal.
pub(crate) fn stop_of_undetermined(cause: &Undetermined) -> Option<Stop> {
    match cause {
        Undetermined::Mapping(mapping) => match &mapping.cause {
            EvalFailure::Evaluation(outcome) => match &**outcome {
                ClauseOutcome::KernelStopped(stop) => Some(stop.clone()),
                _ => None,
            },
            EvalFailure::UnmappedType(_) | EvalFailure::OutOfType => None,
        },
        Undetermined::UndecidedSuccessor | Undetermined::ProtocolAssumptionNotEstablished(_) => {
            None
        }
    }
}

/// The step of `cause`.
pub(crate) fn undetermined_step(cause: Undetermined) -> UndeterminedStep {
    let evaluation = evaluation_of_undetermined(&cause);
    UndeterminedStep::from_parts(cause, evaluation)
}

/// The rejection verdict of what `check_step` gave an edge over the
/// concrete `transition`, `None` for the stutter step. No verdict is a
/// rejection for `Passes`, `Stopped` or `Fault`, nor for an unmatched step
/// that names no transition.
#[implements("FR-149-AC-3", "FR-245-AC-8")]
pub(crate) fn failed_step_of(
    verdict: StepVerdict,
    transition: Option<&ModelTransition>,
) -> Option<FailedStep> {
    Some(match verdict {
        StepVerdict::Fails(failure) => match *failure {
            RefinementFailure::NoAbstractMatch { position } => FailedStep::NoAbstractMatch {
                position,
                transition: transition?.clone(),
            },
            failure => FailedStep::Fails(failure),
        },
        StepVerdict::Undefined(evaluation) => FailedStep::Undefined(evaluation),
        StepVerdict::Undetermined(undetermined) => {
            FailedStep::Undetermined(undetermined_step(undetermined))
        }
        StepVerdict::ProtocolContractUndetermined { .. } => {
            FailedStep::Undetermined(undetermined_step(Undetermined::UndecidedSuccessor))
        }
        StepVerdict::Passes { .. }
        | StepVerdict::Stopped(_)
        | StepVerdict::Fault(_)
        | StepVerdict::NativeConstruction(_) => {
            return None;
        }
    })
}

/// What [`check_simulation_certificate`] checks: the concrete subject, whose
/// package declares the refinement the certificate names. The checker opens
/// the refinement and both subjects from that package itself, never from
/// objects the producer built (FR-1051 "No producer objects").
pub struct SimulationCertificateRequest<'a> {
    /// The concrete subject, whose evaluation limits the check evaluates each clause
    /// with. Its package (source or admitted) holds the refinement and the
    /// abstract model; the checker reads the subject's model input from
    /// that package itself (FR-1051 "No producer objects").
    pub concrete: CheckedSubject<'a>,
    /// The name of the refinement the claim being settled declares. The
    /// certificate must name it: a valid certificate of another declared
    /// refinement settles nothing for this claim. Checker data, not a
    /// producer object.
    pub refinement: String,
    /// The abstract subject's initial states: its FR-106 snapshots, or the
    /// mapping's image of the concrete initial states.
    pub abstract_initial: crate::refinement::AbstractInitial,
    /// Concrete protocol bindings, present precisely for a protocol subject.
    pub concrete_protocol_binding: Option<ProtocolBindingData>,
    /// Abstract protocol bindings, used by replay, outside simulation proofs.
    pub abstract_protocol_binding: Option<ProtocolBindingData>,
}

/// Why [`check_simulation_certificate`] checked nothing: the request, not
/// the certificate's rules, is at fault.
#[derive(Debug, thiserror::Error)]
pub enum SimulationRefusal {
    /// The certificate names another refinement than the claim's: the
    /// checker settles a claim only by that claim's own refinement.
    #[error(
        "stale_dependency/content-mismatch: the certificate names refinement {certificate}, the claim's is {declared}"
    )]
    Undeclared {
        /// The refinement the certificate names.
        certificate: String,
        /// The refinement the claim declares: one name.
        declared: String,
    },
    /// A subject did not open, the subject has no initial state, a state
    /// has no canonical encoding, or an invariant broke.
    #[error(transparent)]
    Subject(#[from] ClosureRefusal),
}

/// The refinement the checked package declares under `name`, and the world
/// that holds its abstract model.
pub(crate) enum Declared<'a> {
    Source(
        &'a CheckedPackage,
        fsl_semantics::source::SourceRefinement<'a>,
    ),
    Package(&'a PackageModelInput<'a>, Box<PackageRefinement<'a>>),
}

/// The refinement of `package` named `name`, or `None` if it could not be
/// selected. Keep a refusal of the original history preparation owner.
#[implements("FR-149-AC-12", "FR-145-AC-1")]
pub(crate) fn find_declared<'a>(
    package: &SubjectPackage<'a>,
    name: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<Declared<'a>>, Box<InputPreparationFailure>> {
    use filament_contract_model::CheckedTerm;
    use fsl_package_read::analysis_view::AnalysisView;
    let owner = match *package {
        SubjectPackage::Source { package, .. } => {
            let graph = package.checker_record();
            return Ok(graph
                .checked()
                .refinements()
                .iter()
                .zip(graph.refinement_facts())
                .find(|(declared, _)| declared.name() == name)
                .map(|(found, facts)| {
                    Declared::Source(
                        package,
                        fsl_semantics::source::SourceRefinement::new(found, facts),
                    )
                }));
        }
        SubjectPackage::Package(owner) => owner,
    };
    let bare = owner.package();
    let package = bare.package();
    for node in &package.resolved_graph().nodes {
        let Some(CheckedTerm::Refinement { name: row, .. }) = package.term(&node.node_id) else {
            continue;
        };
        let row: &str = row;
        if row != name {
            continue;
        }
        let Ok(view) = AnalysisView::refinement_with_fairness(bare, &node.node_id) else {
            continue;
        };
        match read_package_refinement(
            view,
            bare,
            owner,
            crate::OpenArgumentRows::Refuse,
            exec.route(),
        ) {
            Ok(refinement) => return Ok(Some(Declared::Package(owner, Box::new(refinement)))),
            Err(PackageRefinementRefusal::Preparation(failure)) => return Err(failure),
            Err(_) => {}
        }
    }
    Ok(None)
}

/// Cancellation may reach the preparation with or without a native allowance.
pub(crate) fn preparation_cancellation(
    failure: &InputPreparationFailure,
) -> Option<filament_exact::CancelCause> {
    match failure.stop()? {
        InputPreparationStop::Cancelled { cause } => Some(*cause),
        _ => None,
    }
}

/// FR-149: check `certificate` for `request`'s refinement under `limits` and
/// the concrete subject's own candidate bound, polling the execution
/// context at every position and edge.
///
/// # Errors
///
/// [`SimulationRefusal`] when the checked package does not declare the
/// refinement the certificate names, a subject does not open, a root is
/// unbounded, or the concrete subject has no initial state. A refusal is
/// never an acceptance.
#[implements("FR-149-AC-1", "FR-149-AC-13")]
pub fn check_simulation_certificate(
    request: &SimulationCertificateRequest<'_>,
    certificate: &SimulationCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, SimulationRefusal> {
    if certificate.refinement != request.refinement {
        return Err(SimulationRefusal::Undeclared {
            certificate: certificate.refinement.clone(),
            declared: request.refinement.clone(),
        });
    }
    let found = match find_declared(&request.concrete.package, &request.refinement, exec) {
        Ok(Some(found)) => found,
        Ok(None) => {
            return Err(Checker::Simulation
                .fault("the-claimed-refinement-is-declared")
                .into())
        }
        Err(failure) => {
            // A kernel stop of the preparation is the route's stop, carried
            // unchanged; only a semantic refusal is the preparation's refusal.
            if let Some(record) = failure
                .stop()
                .and_then(|stop| exec.route().stop_record(stop.clone()).ok())
            {
                return Ok(TemporalCertificateCheck::Stopped(
                    crate::certificate::exact_ops::stopped_cause(record),
                ));
            }
            return Err(ClosureRefusal::RefinementPreparation(failure).into());
        }
    };
    let (declared, world): (&dyn crate::RefinementRead, &dyn crate::RefinementWorld) = match &found
    {
        Declared::Source(package, refinement) => (refinement, *package),
        Declared::Package(owner, refinement) => (refinement.as_ref(), *owner),
    };
    let concrete_request = crate::certificate::subject::subject_simulation(&request.concrete);
    let budgets = Budgets::of(&concrete_request);
    if !matches!(
        declared.abstract_side(),
        fsl_semantics::check::AbstractSide::Model
    ) {
        return Err(ClosureRefusal::ProtocolAbstractSide.into());
    }
    let opened = crate::refinement::subject::with_bound_systems(
        declared,
        &concrete_request,
        world,
        request,
        Some(limits.limits.max_states),
        exec,
        |systems, exec| -> Result<TemporalCertificateCheck, SimulationRefusal> {
            if let Some(binding) = &request.concrete_protocol_binding {
                let admitted = admit_capacity_rule(
                    &systems.concrete,
                    systems.concrete.input(),
                    &binding.protocol,
                    &binding.capacities,
                    &binding.memory,
                    exec,
                );
                match admitted {
                    Ok(_) => {}
                    Err(CapacityAdmissionRefusal::Protocol(error)) => {
                        return Err(ClosureRefusal::Protocol(error).into());
                    }
                    Err(CapacityAdmissionRefusal::NotSimulated(
                        fsl_eval::simulation::NotSimulated::Stopped(stop),
                    )) => return Ok(finish(Err(Halt::Kernel(stop)), &*exec)?),
                    Err(CapacityAdmissionRefusal::NotSimulated(error)) => {
                        return Err(ClosureRefusal::from_not_simulated(error).into());
                    }
                }
            }
            check_opened(declared, systems, certificate, limits, exec, budgets)
        },
    );
    // A stop of opening the subjects stops the check; it is no refusal.
    if let Err(ProtocolSystemsRefusal::Subject(SubjectRefusal::Stopped(stop))) = &opened {
        return Ok(finish(
            Err(expansion_halt(stop, budgets, Checker::Simulation)),
            &*exec,
        )?);
    }
    opened.map_err(|refusal| match refusal {
        ProtocolSystemsRefusal::Subject(SubjectRefusal::Admission(failure)) => {
            ClosureRefusal::Admission(failure)
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::InitialEncoding) => {
            ClosureRefusal::Encoding
        }
        ProtocolSystemsRefusal::Protocol(error) => ClosureRefusal::Protocol(error),
        ProtocolSystemsRefusal::Capacity(error) => ClosureRefusal::Protocol(
            fsl_eval::simulation::protocol::ProtocolRefusal::Capacity(error),
        ),
        ProtocolSystemsRefusal::UnboundCapacity(names) => match names.first() {
            Some(first) => {
                ClosureRefusal::Protocol(fsl_eval::simulation::protocol::ProtocolRefusal::Capacity(
                    fsl_eval::simulation::protocol::CapacityRefusal::Missing {
                        name: first.name.clone(),
                    },
                ))
            }
            None => Checker::Simulation.fault("a-missing-capacity-has-a-name"),
        },
        ProtocolSystemsRefusal::Subject(SubjectRefusal::ProtocolSubject) => {
            ClosureRefusal::Protocol(
                fsl_eval::simulation::protocol::ProtocolRefusal::UnknownProtocol {
                    protocol: request
                        .concrete_protocol_binding
                        .as_ref()
                        .map_or_else(String::new, |binding| binding.protocol.clone()),
                },
            )
        }
        ProtocolSystemsRefusal::Subject(SubjectRefusal::ProtocolAbstractSide) => {
            ClosureRefusal::ProtocolAbstractSide
        }
        _ => Checker::Simulation.fault("the-subjects-of-a-refinement-open"),
    })?
}

#[implements("FR-149-AC-13")]
fn check_opened(
    declared: &dyn crate::RefinementRead,
    systems: RefinementSystems<'_>,
    certificate: &SimulationCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
    budgets: Budgets,
) -> Result<TemporalCertificateCheck, SimulationRefusal> {
    let RefinementSystems {
        concrete,
        abstract_system,
        concrete_protocol,
        ..
    } = systems;
    for system in [&concrete, &abstract_system] {
        match check_model_bounds(system, BOUND_POSITIONS, exec) {
            Ok(()) => {}
            Err(fsl_eval::simulation::NotSimulated::Stopped(stop)) => {
                return Ok(finish(Err(Halt::Kernel(stop)), &*exec)?);
            }
            Err(refusal) => return Err(ClosureRefusal::from_not_simulated(refusal).into()),
        }
    }
    if concrete_protocol.is_none() {
        let empty = match concrete.initial_states(exec) {
            Ok(states) => states.is_empty(),
            Err(stop) => {
                return Ok(finish(
                    Err(expansion_halt(&stop, budgets, Checker::Simulation)),
                    &*exec,
                )?);
            }
        };
        if empty {
            return Err(ClosureRefusal::NoInitialState.into());
        }
    }
    let mut known = Vec::new();
    if let Err(stop) = growth(&mut known, certificate.positions.len(), &*exec) {
        return Ok(finish(Err(Halt::Kernel(stop)), &*exec)?);
    }
    known.resize_with(certificate.positions.len(), || None);
    let mut run = Run {
        refinement: declared,
        concrete: &concrete,
        protocol: concrete_protocol.as_ref(),
        abstract_system: &abstract_system,
        certificate,
        limits,
        exec,
        budgets,
        known,
        edges: 0,
    };
    let result = run.run();
    Ok(finish(result, &*run.exec)?)
}

/// A position the check has reached: the concrete state that stands for it,
/// and the position the first passing check gave it.
struct Known {
    state: ModelSimState,
    position: RefinementPosition,
}

impl Known {
    /// A copy of the known position, its history values copied under `ctx`.
    fn copy(&self, ctx: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(Self {
            state: self.state.clone(),
            position: self.position.copy_within(ctx.bounds(), ctx.builder())?,
        })
    }
}

struct Run<'r, 'a, 'e> {
    refinement: &'r dyn crate::refinement::read::vocabulary::RefinementRead,
    concrete: &'r ModelSystem<'a>,
    abstract_system: &'r ModelSystem<'a>,
    protocol: Option<&'r AbstractProtocolSystem<'a>>,
    certificate: &'r SimulationCertificate,
    limits: &'r ModelCheckLimits,
    exec: &'r mut EvalContext<'e>,
    budgets: Budgets,
    /// Each position's state, once an initial state or an edge reaches it.
    known: Vec<Option<Known>>,
    /// The edges checked so far.
    edges: usize,
}

impl Run<'_, '_, '_> {
    fn reject(
        rule: CertificateRule,
        position: u64,
        edge: Option<u64>,
        verdict: Option<Box<FailedStep>>,
    ) -> Halt {
        Halt::Check(Box::new(TemporalCertificateCheck::Rejected(
            CertificateRejection {
                rule,
                at: CertificateLocus::SimulationStep {
                    position,
                    edge,
                    verdict,
                },
            },
        )))
    }

    fn fault(invariant: &'static str) -> Halt {
        Halt::Refusal(Box::new(Checker::Simulation.fault(invariant)))
    }

    fn poll(&self) -> Step<()> {
        poll(self.exec)
    }

    /// Reserve `extra` more of `values` on the route.
    fn reserve<T>(&self, values: &mut Vec<T>, extra: usize) -> Step<()> {
        growth(values, extra, &*self.exec).map_err(Halt::Kernel)
    }

    fn encoding<T>(result: Result<T, fsl_foundation::diagnostic::EncodingRefusal>) -> Step<T> {
        result.map_err(Halt::from)
    }

    /// Whether the certificate's position `listed` is `position`.
    fn matches(&self, listed: &CertifiedPosition, position: &RefinementPosition) -> Step<bool> {
        position_matches(
            self.concrete,
            self.abstract_system,
            self.protocol,
            listed,
            position,
            self.exec,
        )
        .map_err(key_halt)
    }

    fn run(&mut self) -> Step<()> {
        self.poll()?;
        let certificate = self.certificate;
        let positions = widen(certificate.positions.len());
        if certificate.successors.len() != certificate.positions.len() {
            return Err(Self::reject(
                CertificateRule::Malformed,
                widen(
                    certificate
                        .successors
                        .len()
                        .min(certificate.positions.len()),
                ),
                None,
                None,
            ));
        }
        let initial = if let Some(protocol) = self.protocol {
            let mut states = Vec::new();
            let mut stream = protocol_initial(protocol);
            while let Some(state) = stream.next_with(self.exec) {
                self.poll()?;
                if states.len() >= self.limits.limits.max_states {
                    return Err(stopped(
                        ModelCheckLimit::MaxStates,
                        widen(self.limits.limits.max_states),
                    ));
                }
                let candidate = state
                    .map_err(|error| Halt::Refusal(Box::new(ClosureRefusal::Protocol(error))))?;
                let model = protocol_model_state(protocol, &candidate)
                    .ok_or_else(|| Self::fault("protocol-initial-belongs-to-system"))?;
                self.reserve(&mut states, 1)?;
                states.push((model.clone(), Some(candidate)));
            }
            if states.is_empty() {
                return Err(Halt::Refusal(Box::new(ClosureRefusal::NoInitialState)));
            }
            states
        } else {
            let starts = self
                .concrete
                .initial_states(self.exec)
                .map_err(|stop| expansion_halt(&stop, self.budgets, Checker::Simulation))?;
            let mut states = Vec::new();
            self.reserve(&mut states, starts.len())?;
            states.extend(starts.iter().map(|state| (state.clone(), None)));
            states
        };
        if certificate.initial.len() != initial.len() {
            return Err(Self::reject(
                CertificateRule::Malformed,
                widen(certificate.initial.len()),
                None,
                None,
            ));
        }
        self.reached()?;
        if certificate.positions.len() > self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        self.initial(initial)?;
        for at in 0..positions {
            self.poll()?;
            self.position(at)?;
        }
        Ok(())
    }

    /// `Malformed`, at the first position that no initial state reaches and
    /// no edge listed at a lower-indexed position reaches.
    fn reached(&self) -> Step<()> {
        let mut reached = Vec::new();
        self.reserve(&mut reached, self.certificate.positions.len())?;
        reached.resize(self.certificate.positions.len(), false);
        for &position in &self.certificate.initial {
            if let Some(slot) = usize::try_from(position)
                .ok()
                .and_then(|at| reached.get_mut(at))
            {
                *slot = true;
            }
        }
        for (at, edges) in self.certificate.successors.iter().enumerate() {
            if !reached[at] {
                return Err(Self::reject(
                    CertificateRule::Malformed,
                    widen(at),
                    None,
                    None,
                ));
            }
            for edge in edges {
                let later = usize::try_from(edge.post)
                    .ok()
                    .filter(|post| *post > at)
                    .and_then(|post| reached.get_mut(post));
                if let Some(slot) = later {
                    *slot = true;
                }
            }
        }
        Ok(())
    }

    /// `InitialMismatch`: each concrete initial state passes `check_initial`
    /// with the position the certificate lists for it.
    #[implements("FR-149-AC-13")]
    fn initial(
        &mut self,
        initial: Vec<(ModelSimState, Option<vocabulary::ProtocolCandidate>)>,
    ) -> Step<()> {
        for (index, (state, candidate)) in initial.into_iter().enumerate() {
            self.poll()?;
            let Some(&listed) = self.certificate.initial.get(index) else {
                return Err(Self::fault("every-initial-state-lists-a-position"));
            };
            let mismatch = || Self::reject(CertificateRule::InitialMismatch, listed, None, None);
            let verdict = check_initial(
                self.refinement,
                self.concrete,
                self.abstract_system,
                index,
                state.state(),
                self.exec,
            );
            let StepVerdict::Passes { mut post, .. } = verdict else {
                return Err(self.unsound(&verdict, mismatch()));
            };
            let slot = usize::try_from(listed)
                .ok()
                .and_then(|at| self.certificate.positions.get(at).map(|entry| (at, entry)));
            let Some((at, entry)) = slot else {
                return Err(mismatch());
            };
            post.concrete_protocol = candidate;
            if !self.matches(entry, &post)? {
                return Err(mismatch());
            }
            self.known[at].get_or_insert(Known {
                state,
                position: *post,
            });
        }
        Ok(())
    }

    /// The end of a check that did not pass: a stop or a fault
    /// ends the check as itself, any other verdict is `otherwise`.
    fn unsound(&self, verdict: &StepVerdict, otherwise: Halt) -> Halt {
        match verdict {
            StepVerdict::NativeConstruction(stop) => {
                expansion_halt(stop, self.budgets, Checker::Simulation)
            }
            StepVerdict::Stopped(reached) => stopped(reached.limit, reached.value),
            StepVerdict::Fault(_) => Self::fault("refinement-step"),
            StepVerdict::Undetermined(undetermined) => {
                stop_of_undetermined(undetermined).map_or(otherwise, Halt::Kernel)
            }
            _ => otherwise,
        }
    }

    /// The checks of position `at`: its successors, then each edge.
    #[implements("FR-149-AC-13", "FR-149-AC-14")]
    fn position(&mut self, at: u64) -> Step<()> {
        let index = usize::try_from(at).map_err(|_| Self::fault("a-position-indexes"))?;
        let known = match self.known.get(index) {
            Some(Some(known)) => known.copy(self.exec).map_err(Halt::Kernel)?,
            _ => return Err(Self::fault("a-reached-position-has-a-state")),
        };
        let mut computed = Vec::new();
        let stop = |stop| expansion_halt(&stop, self.budgets, Checker::Simulation);
        let findings = match (self.protocol, known.position.concrete_protocol.as_ref()) {
            (Some(protocol), Some(candidate)) => {
                let expansion =
                    protocol_successors(protocol, candidate, self.exec).map_err(stop)?;
                for (step, post) in expansion.successors {
                    let order = Self::encoding(protocol_transition_key(protocol, &step))?;
                    let (key, _) =
                        protocol_state_key(protocol, &post, self.exec).map_err(key_halt)?;
                    let model = protocol_model_state(protocol, &post)
                        .ok_or_else(|| Self::fault("protocol-post-belongs-to-system"))?
                        .clone();
                    self.reserve(&mut computed, 1)?;
                    computed.push((
                        order,
                        key,
                        Some(ConcreteTransition::Protocol(Box::new(step))),
                        model,
                        Some(post),
                    ));
                }
                expansion.findings
            }
            (None, None) => {
                let expansion = self
                    .concrete
                    .successors(&known.state, self.exec)
                    .map_err(stop)?;
                for (step, state) in expansion.successors {
                    let order = Self::encoding(self.concrete.transition_key(&step))?;
                    let (key, _) = self
                        .concrete
                        .state_key(
                            &state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            self.exec,
                        )
                        .map_err(key_halt)?;
                    self.reserve(&mut computed, 1)?;
                    computed.push((
                        order,
                        key,
                        Some(ConcreteTransition::Model(step)),
                        state,
                        None,
                    ));
                }
                expansion.findings
            }
            _ => return Err(Self::fault("concrete-position-belongs-to-system")),
        };
        if findings
            .iter()
            .any(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
        {
            return Err(Self::reject(CertificateRule::BadState, at, None, None));
        }
        computed.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        if computed.is_empty() {
            // ADR-018 SM-4: a terminal state repeats forever, one stutter
            // step that is no model step.
            self.reserve(&mut computed, 1)?;
            computed.push((
                Vec::new(),
                Vec::new(),
                None,
                known.state.clone(),
                known.position.concrete_protocol.clone(),
            ));
        }
        let listed = self
            .certificate
            .successors
            .get(index)
            .ok_or_else(|| Self::fault("every-position-lists-its-edges"))?;
        let same = listed.len() == computed.len()
            && listed
                .iter()
                .zip(&computed)
                .all(|(edge, (_, _, transition, _, _))| {
                    // Step results are evidence outside transition identity.
                    match (&edge.transition, transition) {
                        (
                            Some(ConcreteTransition::Protocol(listed)),
                            Some(ConcreteTransition::Protocol(actual)),
                        ) => protocol_step_matches(listed, actual),
                        _ => edge.transition == *transition,
                    }
                });
        if !same {
            return Err(Self::reject(
                CertificateRule::SuccessorsDiffer,
                at,
                None,
                None,
            ));
        }
        for (number, (edge, (_, _, transition, state, candidate))) in
            listed.iter().zip(&computed).enumerate()
        {
            self.poll()?;
            if self.edges >= self.limits.limits.max_transitions {
                return Err(stopped(
                    ModelCheckLimit::MaxTransitions,
                    widen(self.limits.limits.max_transitions),
                ));
            }
            self.edges = self.edges.saturating_add(1);
            let number = widen(number);
            let verdict = check_step_for_model(
                self.refinement,
                self.concrete,
                self.abstract_system,
                &known.position,
                &ConcreteStep {
                    position: edge.post,
                    transition: transition.as_ref(),
                    post: state,
                },
                self.exec,
            )
            .verdict;
            let failed = |verdict| {
                Self::reject(
                    CertificateRule::StepFails,
                    at,
                    Some(number),
                    Some(Box::new(verdict)),
                )
            };
            let (mut post, taken) = match verdict {
                StepVerdict::Passes { post, taken } => (post, taken),
                StepVerdict::NativeConstruction(stop) => {
                    return Err(expansion_halt(&stop, self.budgets, Checker::Simulation))
                }
                StepVerdict::Stopped(reached) => return Err(stopped(reached.limit, reached.value)),
                StepVerdict::Fault(_) => return Err(Self::fault("refinement-step")),
                failure => {
                    if let StepVerdict::Undetermined(undetermined) = &failure {
                        if let Some(stop) = stop_of_undetermined(undetermined) {
                            return Err(Halt::Kernel(stop));
                        }
                    }
                    let Some(verdict) = (match (&failure, transition) {
                        (StepVerdict::Fails(failed), Some(ConcreteTransition::Protocol(_))) => {
                            Some(FailedStep::Fails(*failed.clone()))
                        }
                        _ => failed_step_of(
                            failure,
                            transition
                                .as_ref()
                                .and_then(ConcreteTransition::application),
                        ),
                    }) else {
                        return Err(Self::fault("an-unmatched-abstract-step-has-a-transition"));
                    };
                    return Err(failed(verdict));
                }
            };
            let differs = || Self::reject(CertificateRule::PostDiffers, at, Some(number), None);
            let slot = usize::try_from(edge.post).ok().and_then(|post_at| {
                self.certificate
                    .positions
                    .get(post_at)
                    .map(|entry| (post_at, entry))
            });
            let Some((post_at, entry)) = slot else {
                return Err(differs());
            };
            post.concrete_protocol = candidate.clone();
            if edge.taken != *taken || !self.matches(entry, &post)? {
                return Err(differs());
            }
            self.known[post_at].get_or_insert(Known {
                state: state.clone(),
                position: *post,
            });
        }
        Ok(())
    }
}
