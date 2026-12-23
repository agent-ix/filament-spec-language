// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `operation-contract` check arm (FSpec FR-483, FR-485): decide a
//! claim over a checked package's model by evaluating every case of the
//! subject's finite universes through the native evaluator.
//!
//! * An `invariant` holds in every initial state and is preserved by every
//!   operation of its context from every pre-state of the declared types
//!   that satisfies the pre-state premises.
//! * A `pre` or `post` clause of an operation with no implementation binding
//!   is defined at every case that satisfies its premises.
//! * A `simulation` item's initial-state rule holds at every initial state,
//!   and its step row's rule at every step from every pre-state of the
//!   declared types, through the refinement check's own step decision.
//! * A bound item, and a `frame` item, are `unsupported`: the arm holds no
//!   implementation engine, and an unbound frame has no contract-level
//!   reading (FR-485 "The oracle", "Frame").
//! * A proof is basis `exhaustive`, `uncertified`; a violation is `refuted`
//!   once the native replay reproduces it, else `inconclusive`
//!   `replay-parity`; a case set no premise admits is `inconclusive`
//!   `kani_vacuous_proof`.
//! * One case is one initial state or pre-state evaluated. The count is
//!   `check.limits.max_cases` or the descriptor default; reaching it before
//!   the cases are exhausted is `incomplete` `limit-reached`.
//!
//! `fsl-analyze::analyze::contract_item` is the only constructor of the arm's work.

mod derive;
mod report;
mod selection;
pub use report::{check_contract_record, read_contract_record, ContractReport};
pub mod manifest;
pub use derive::ContractTarget;
pub use fsl_replay_base::contract_check::vocabulary::ContractRefusal;
pub use selection::select_package_contract;

use std::num::NonZeroU64;

use filament_semantic_value::catalog::InternalFault;
use fsl_engine_kernel::contract_selection::select_contract;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay_base::contract_check::vocabulary::{
    CaseVerdict, ContractCase, ContractClaim, ContractCounterexample,
    ContractCounterexampleDocument, ContractReplayRequest, ContractSelection,
    ContractSimulationData, ContractSubject,
};
use fsl_replay_base::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_replay_base::proof_result::claim_forms::ContractCheckUnsupported;
use fsl_replay_base::refinement::vocabulary::SubjectRefusal;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_certificate_check::contract_check::ContractCheckError;
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

/// The FR-286 wire payload carried only when replay reproduced a contract violation.
pub type ContractWire =
    Result<serde_json::Value, fsl_replay_base::outcome::counterexample::CounterexampleWireError>;

/// The wire spelling of a counterexample of the item, under the caller's
/// route.
pub type WireOf<'w> = dyn Fn(&ContractCounterexample, &EvalContext<'_>) -> ContractWire + 'w;

/// A construction stop of the item is carried; a broken invariant stays a
/// fault.
fn check_refusal(error: ContractCheckError) -> ContractRefusal {
    match error {
        ContractCheckError::Expansion(stop) => ContractRefusal::Expansion(stop),
        ContractCheckError::Fault(fault) => ContractRefusal::Fault(fault),
    }
}

/// The operation-contract producer's specialization of replay's base frame.
pub type ContractOutcome<E> = fsl_replay_base::contract_check::vocabulary::ContractCompletion<E>;

/// The abstract side of a simulation item: the package that holds the
/// abstract model and the abstract subject's initial snapshots.
pub struct AbstractSubject<'a> {
    /// The package that holds the abstract model.
    pub package: &'a CheckedPackage,
    /// The abstract subject's FR-106 initial snapshots.
    pub initial: Vec<DocumentRef>,
}

/// Route-owned input facts for the shared operation-contract checker.
pub enum ContractInput<'a> {
    /// A source-checked package for an authored clause, frame or invariant.
    SourcePackage(&'a CheckedPackage),
    /// A package-owned step relation and its admitted form.
    PackageStepRelation {
        /// The relation descriptor read from package bytes.
        relation: Box<fsl_eval::simulation::model::ModelRelationDescriptor>,
        /// The exact admitted package relation form.
        form: Box<fsl_package::PackageModelRelationForm>,
    },
    /// The route-owned typed input for a refinement simulation.
    Simulation(&'a ContractSimulationData<'a>),
    /// A declaration-owned refusal for an ineligible refinement simulation.
    NotStepSimulatable,
}

/// One operation-contract request item: the claim, its subject and its case
/// budget.
pub struct ContractRequest<'a> {
    /// The checked package the claim is over.
    pub package: Option<&'a CheckedPackage>,
    /// The route-owned contract facts, when the source compatibility fields
    /// below are not sufficient to describe the selected input.
    pub input: Option<ContractInput<'a>>,
    /// The claim's form and target.
    pub claim: ContractClaim,
    /// The concrete subject: the model, its initial states and the
    /// universes that bound its populations.
    pub subject: ModelSimulationRequest<'a>,
    /// The abstract subject of a simulation item; `None` otherwise.
    pub abstract_subject: Option<AbstractSubject<'a>>,
    /// The item's `check.limits.max_cases`; absent takes the descriptor
    /// default ([`fsl_replay_base::contract_check::vocabulary::CONTRACT_DEFAULT_MAX_CASES`]).
    pub max_cases: Option<NonZeroU64>,
}

/// Resolve the per-item case budget against the arm's published default.
#[doc(hidden)]
pub fn case_budget(request: &ContractRequest<'_>) -> u64 {
    request
        .max_cases
        .unwrap_or(fsl_replay_base::contract_check::vocabulary::CONTRACT_DEFAULT_MAX_CASES)
        .get()
}

#[implements("FR-621-AC-37")]
/// Build accounting for one operation-contract request item.
#[doc(hidden)]
pub fn case_accounting(
    index: RequestIndex,
    budget: u64,
) -> Result<ItemAccounting, fsl_replay_base::outcome::accounting::AccountingError> {
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result)?;
    accounting.set_limit(ModelCheckLimit::ContractCheckMaxCases.as_str(), budget)?;
    Ok(accounting)
}

/// Decide `request` (FSpec FR-483, FR-485) under the caller's route `ctx`.
///
/// The higher selection owner supplies replay using the scoped wire projection.
/// Binding the opaque evidence to this request is that operation's contract.
///
/// # Errors
///
/// [`ContractRefusal`] when the item settles without a check.
#[implements("FSpec-FR-485-AC-2", "FSpec-FR-485-AC-3")]
#[implements("FSpec-FR-483-AC-3")]
#[implements("FR-940-AC-28")]
pub fn check_contract<E>(
    request: ContractRequest<'_>,
    ctx: &mut EvalContext<'_>,
    replay_violation: impl FnOnce(
        &ContractReplayRequest<'_>,
        &ContractCounterexample,
        &WireOf<'_>,
        &mut EvalContext<'_>,
    ) -> Result<Option<(E, ContractWire)>, ContractRefusal>,
) -> Result<ContractOutcome<E>, ContractRefusal> {
    authenticate_claim(&request, ctx)?;
    evaluate_contract(&request, ctx, None, replay_violation)
}

/// The one execution body, after either the observational adapter or the
/// native record issuer has selected the actual checked claim.
fn evaluate_contract<E>(
    request: &ContractRequest<'_>,
    ctx: &mut EvalContext<'_>,
    original_replay: Option<&ContractReplayRequest<'_>>,
    replay_violation: impl FnOnce(
        &ContractReplayRequest<'_>,
        &ContractCounterexample,
        &WireOf<'_>,
        &mut EvalContext<'_>,
    ) -> Result<Option<(E, ContractWire)>, ContractRefusal>,
) -> Result<ContractOutcome<E>, ContractRefusal> {
    let form = request.claim.form();
    let meter = *ctx.bounds().limits();
    let max_candidates = request.subject.limits.expansion.max_candidates;
    let budget = case_budget(request);
    if let Some(reason) = refusal(&request.claim) {
        return Err(ContractRefusal::Unsupported(form, reason));
    }
    let package = request_package(request);
    let source_simulation = source_simulation(request, package);
    let source_data = source_simulation.as_ref().map(SourceSimulationInput::data);
    let simulation = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => Some(*simulation),
        _ => source_data.as_ref(),
    };
    if matches!(
        request.input.as_ref(),
        Some(ContractInput::NotStepSimulatable | ContractInput::PackageStepRelation { .. })
    ) {
        return Err(ContractRefusal::Fault(InternalFault::new(
            "contract-check",
            "route-input-refusal-was-not-selected",
        )));
    }
    let (concrete, abstract_system) = open(request, package, simulation, ctx)?;
    let replay_storage;
    let replay = match original_replay {
        Some(original) => original,
        None => {
            replay_storage = replay_request(request)?;
            &replay_storage
        }
    };
    let target = match target(
        request,
        (package, simulation),
        &concrete,
        abstract_system.as_ref(),
        ctx,
    )? {
        Ok(target) => target,
        Err(reason) => return Err(ContractRefusal::Unsupported(form, reason)),
    };
    let mut declared = target.declared_cases(ctx)?;
    let mut initial = target
        .initial_cases(ctx)
        .map_err(ContractRefusal::Expansion)?;
    let stopped = |stop: ExpansionFailure| {
        if stop.allocation_requested().is_some() {
            return Err(ContractRefusal::Expansion(stop));
        }
        Ok(ContractOutcome::Stopped {
            stop,
            meter,
            max_candidates,
        })
    };
    let mut cases = 0_u64;
    let mut checked = false;
    let mut undecided = false;
    loop {
        let case = match initial.next() {
            Some(case) => Ok(case),
            None => match declared.as_mut().and_then(|states| states.next_state(ctx)) {
                Some(state) => state.map(ContractCase::Declared),
                None => break,
            },
        };
        match ctx.bounds().poll() {
            Ok(()) => {}
            Err(filament_exact::Stop::Cancelled { cause }) => {
                return Ok(ContractOutcome::Cancelled(cause))
            }
            Err(stop) => return stopped(stop.into()),
        }
        if cases >= budget {
            return Ok(ContractOutcome::MaxCases(budget));
        }
        cases += 1;
        let case = match case {
            Ok(case) => case,
            Err(stop) if stop.is_internal_failure() => {
                return Err(ContractRefusal::Fault(InternalFault::new(
                    "contract-check",
                    "declared-states-enumerate",
                )));
            }
            Err(stop) => return stopped(stop),
        };
        match target
            .evaluate(&case, ctx)
            .map_err(ContractRefusal::Fault)?
        {
            CaseVerdict::Holds => checked = true,
            CaseVerdict::Inapplicable => {}
            CaseVerdict::Undecided => undecided = true,
            CaseVerdict::Stopped(stop) => return stopped(stop),
            CaseVerdict::Violated(counterexample) => {
                let wire = |counterexample: &ContractCounterexample, ctx: &EvalContext<'_>| {
                    target.wire(counterexample, ctx)
                };
                return Ok(
                    match replay_violation(replay, &counterexample, &wire, ctx)? {
                        Some((reproduced, wire)) => {
                            if let Err(fsl_replay_base::outcome::counterexample::CounterexampleWireError::CrossModelState {
                                models,
                            }) = &wire
                            {
                                return Err(ContractRefusal::CrossModelState(form, models.clone()));
                            }
                            ContractOutcome::Refuted(Box::new(reproduced), Box::new(wire))
                        }
                        None => ContractOutcome::ReplayParity,
                    },
                );
            }
        }
    }
    Ok(if undecided {
        ContractOutcome::Undecided
    } else if checked {
        ContractOutcome::Proved { cases }
    } else {
        ContractOutcome::Vacuous
    })
}

/// The target of the item over its opened systems, or why the arm does not
/// decide it.
fn target<'s, 'a>(
    request: &ContractRequest<'_>,
    (package, simulation): (
        Option<&'s CheckedPackage>,
        Option<&'s ContractSimulationData<'s>>,
    ),
    concrete: &'s ModelSystem<'a>,
    abstract_system: Option<&'s ModelSystem<'a>>,
    ctx: &EvalContext<'_>,
) -> Result<Result<ContractTarget<'s, 'a>, ContractCheckUnsupported>, ContractRefusal> {
    if let Some(simulation) = simulation {
        simulation_target(request.claim.clone(), simulation, concrete, abstract_system)
            .map_err(ContractRefusal::Fault)
    } else if let Some(package) = package {
        ContractTarget::new(
            request.claim.clone(),
            package,
            concrete,
            abstract_system,
            ctx,
        )
        .map_err(check_refusal)
    } else {
        ContractTarget::from_input(request.claim.clone(), concrete, abstract_system, ctx)
            .map_err(check_refusal)
    }
}

/// What reading a received `contract-counterexample` gave (FSpec FR-485
/// "Replay").
#[doc(hidden)]
pub enum ReceivedContract<E> {
    /// The replay reproduced the violation, with its wire spelling.
    Reproduced(Box<E>, Box<ContractWire>),
    /// The replay did not reproduce it.
    NotReproduced,
    /// It is bound, and this reader holds no implementation engine.
    ReplayRefused,
}

/// Read `received`, the `contract-counterexample` document a provider
/// returned for `request`'s claim, by replaying it from its state records
/// over the item's own subject (FSpec FR-485 "Replay"; FR-968 "Verdicts").
///
/// The higher selection owner supplies the native reader and its evidence match;
/// the wire projection remains scoped to this item's target.
///
/// # Errors
///
/// [`ContractRefusal`] when the item settles without a replay.
#[doc(hidden)]
#[implements("FSpec-FR-483-AC-3")]
#[implements("FR-940-AC-28")]
pub fn read_received<E>(
    request: ContractRequest<'_>,
    received: &ContractCounterexampleDocument,
    ctx: &mut EvalContext<'_>,
    read_document: impl FnOnce(
        &ContractReplayRequest<'_>,
        &ContractCounterexampleDocument,
        &WireOf<'_>,
        &mut EvalContext<'_>,
    ) -> Result<ReceivedContract<E>, ContractRefusal>,
) -> Result<ReceivedContract<E>, ContractRefusal> {
    authenticate_claim(&request, ctx)?;
    read_received_inner(&request, received, None, ctx, read_document)
}

fn read_received_inner<E>(
    request: &ContractRequest<'_>,
    received: &ContractCounterexampleDocument,
    original_replay: Option<&ContractReplayRequest<'_>>,
    ctx: &mut EvalContext<'_>,
    read_document: impl FnOnce(
        &ContractReplayRequest<'_>,
        &ContractCounterexampleDocument,
        &WireOf<'_>,
        &mut EvalContext<'_>,
    ) -> Result<ReceivedContract<E>, ContractRefusal>,
) -> Result<ReceivedContract<E>, ContractRefusal> {
    let form = request.claim.form();
    if let Some(reason) = refusal(&request.claim) {
        return Err(ContractRefusal::Unsupported(form, reason));
    }
    let package = request_package(request);
    let source_simulation = source_simulation(request, package);
    let source_data = source_simulation.as_ref().map(SourceSimulationInput::data);
    let simulation = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => Some(*simulation),
        _ => source_data.as_ref(),
    };
    let (concrete, abstract_system) = open(request, package, simulation, ctx)?;
    let replay_storage;
    let replay = match original_replay {
        Some(original) => original,
        None => {
            replay_storage = replay_request(request)?;
            &replay_storage
        }
    };
    let target = match target(
        request,
        (package, simulation),
        &concrete,
        abstract_system.as_ref(),
        ctx,
    )? {
        Ok(target) => target,
        Err(reason) => return Err(ContractRefusal::Unsupported(form, reason)),
    };
    let wire = |counterexample: &ContractCounterexample, ctx: &EvalContext<'_>| {
        target.wire(counterexample, ctx)
    };
    read_document(replay, received, &wire, ctx)
}

/// The model systems one item reads: the subject's, and for a simulation
/// item the refinement's abstract system beside it.
type Systems<'a> = (ModelSystem<'a>, Option<ModelSystem<'a>>);

struct SourceSimulationInput<'a> {
    world: &'a CheckedPackage,
    refinement: fsl_semantics::source::SourceRefinement<'a>,
    operations: Vec<Option<fsl_replay_base::contract_check::vocabulary::ContractOperationIdentity>>,
    abstract_initial: &'a [DocumentRef],
}

impl SourceSimulationInput<'_> {
    #[implements("FR-940-AC-54")]
    fn data(&self) -> ContractSimulationData<'_> {
        ContractSimulationData {
            refinement: &self.refinement,
            proof_eligible: self.refinement.facts().proof_eligible(),
            world: self.world,
            operations: &self.operations,
            abstract_initial: self.abstract_initial,
        }
    }
}

fn request_package<'a>(request: &ContractRequest<'a>) -> Option<&'a CheckedPackage> {
    match request.input.as_ref() {
        Some(ContractInput::SourcePackage(package)) => Some(package),
        _ => request.package,
    }
}

/// Authored selections belong to the subject owner; refinement selections
/// belong to their checked declaration and bridge separately admitted subjects.
#[implements("FR-940-AC-28", "FR-940-AC-33")]
#[implements("FR-940-AC-54")]
fn authenticate_claim(
    request: &ContractRequest<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(), ContractRefusal> {
    if request_package(request).is_some()
        && matches!(request.input, Some(ContractInput::Simulation(_)))
    {
        return Err(ContractRefusal::Admission);
    }
    let selected = if let Some(package) = request_package(request) {
        let refinement = package
            .checker_record()
            .refinement_emitting(request.claim.claim().node());
        if refinement.is_none() {
            let owner = request
                .subject
                .input
                .source_package()
                .ok_or(ContractRefusal::Admission)?;
            if !std::ptr::eq(owner, package) {
                return Err(ContractRefusal::Admission);
            }
        }
        select_contract(package, request.claim.claim(), ctx.bounds(), ctx.builder())
            .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)
    } else if matches!(request.input, Some(ContractInput::Simulation(_))) {
        // Generated simulation rows retain their separately admitted refinement input.
        return Ok(());
    } else {
        let owner = request
            .subject
            .input
            .package_owner()
            .ok_or(ContractRefusal::Admission)?;
        select_package_contract(owner, request.claim.claim(), ctx.bounds(), ctx.builder())
    };
    match selected {
        Ok(Ok(selected)) if selected == request.claim => Ok(()),
        Ok(Err(ContractSelection::Fault(fault))) => Err(ContractRefusal::Fault(fault)),
        Ok(_) => Err(ContractRefusal::Admission),
        Err(failure) => Err(ContractRefusal::Expansion(failure)),
    }
}

#[implements("FR-940-AC-54")]
fn source_simulation<'a>(
    request: &'a ContractRequest<'a>,
    package: Option<&'a CheckedPackage>,
) -> Option<SourceSimulationInput<'a>> {
    if matches!(request.input.as_ref(), Some(ContractInput::Simulation(_))) {
        return None;
    }
    let package = package?;
    let abstract_subject = request.abstract_subject.as_ref()?;
    let (refinement, facts) = package
        .checker_record()
        .refinement_emitting(request.claim.claim().node())?;
    let refinement = fsl_semantics::source::SourceRefinement::new(refinement, facts);
    let operations = (0..refinement.refinement().steps().len())
        .map(|row| {
            let (declaring, name) = refinement.facts().step(row)?.concrete_operation()?;
            let anchor = package
                .checker_record()
                .operation_anchor_of(declaring.clone(), name)?
                .clone();
            Some(
                fsl_replay_base::contract_check::vocabulary::ContractOperationIdentity {
                    declaring,
                    name: name.to_owned(),
                    anchor,
                },
            )
        })
        .collect();
    Some(SourceSimulationInput {
        world: abstract_subject.package,
        refinement,
        operations,
        abstract_initial: &abstract_subject.initial,
    })
}

/// Open the systems of `request`.
#[implements("FR-940-AC-28")]
fn open<'a>(
    request: &ContractRequest<'a>,
    package: Option<&'a CheckedPackage>,
    simulation: Option<&ContractSimulationData<'a>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Systems<'a>, ContractRefusal> {
    if let Some(simulation) = simulation {
        let abstract_initial = simulation.abstract_initial.to_vec();
        return fsl_engine_kernel::model_check::refinement_kernel::subject::open_systems(
            simulation.refinement,
            &request.subject,
            simulation.world,
            abstract_initial,
            ctx,
        )
        .map(|systems| (systems.concrete, Some(systems.abstract_system)))
        .map_err(|refusal| match refusal {
            SubjectRefusal::Admission(failure) => admission(*failure),
            SubjectRefusal::Stopped(stop)
                if stop.allocation_requested().is_some() || !stop.is_internal_failure() =>
            {
                ContractRefusal::Expansion(stop)
            }
            _ => ContractRefusal::Fault(InternalFault::new(
                "contract-check",
                "the-subjects-of-a-refinement-open",
            )),
        });
    }
    if matches!(
        request.input.as_ref(),
        Some(ContractInput::NotStepSimulatable | ContractInput::PackageStepRelation { .. })
    ) {
        return Err(ContractRefusal::Fault(InternalFault::new(
            "contract-check",
            "route-input-refusal-was-not-selected",
        )));
    }
    if package.is_none() && request.subject.input.package_owner().is_none() {
        return Err(ContractRefusal::Fault(InternalFault::new(
            "contract-check",
            "source-package-input-is-admitted",
        )));
    }
    if let Some(package) = package {
        if !request
            .subject
            .input
            .source_package()
            .is_some_and(|original| std::ptr::eq(original, package))
        {
            return Err(ContractRefusal::Fault(InternalFault::new(
                "contract-check",
                "contract-input-owner-is-admitted",
            )));
        }
    }
    ModelSystem::new(request.subject.clone(), ctx)
        .map(|system| (system, None))
        .map_err(admission)
}

/// A subject that does not admit settles `Admission`; a stop of the route
/// while admitting it is carried.
fn admission(failure: AdmissionFailure) -> ContractRefusal {
    match failure {
        AdmissionFailure::Stopped(stop) => ContractRefusal::Expansion(stop.into()),
        AdmissionFailure::Recorded(record) => ContractRefusal::Expansion(record.into()),
        AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_) => ContractRefusal::Admission,
    }
}

/// The target of an executable refinement simulation over its route-owned
/// typed input, or why the arm does not decide it.
#[implements("FR-940-AC-54")]
fn simulation_target<'s, 'a>(
    claim: ContractClaim,
    simulation: &'s ContractSimulationData<'s>,
    concrete: &'s ModelSystem<'a>,
    abstract_system: Option<&'s ModelSystem<'a>>,
) -> Result<Result<ContractTarget<'s, 'a>, ContractCheckUnsupported>, InternalFault> {
    if let Some(reason) = refusal(&claim) {
        return Ok(Err(reason));
    }
    if !matches!(&claim.target, ContractSubject::Simulation { .. }) {
        return Err(InternalFault::new(
            "contract-check",
            "simulation-input-names-simulation-claim",
        ));
    }
    if !simulation.proof_eligible {
        return Ok(Err(ContractCheckUnsupported::NoContractLevelReading));
    }
    if abstract_system.is_none() {
        return Err(InternalFault::new(
            "contract-check",
            "a-simulation-item-has-its-abstract-system",
        ));
    }
    Ok(Ok(ContractTarget(
        fsl_replay_base::contract_check::vocabulary::ContractTargetData {
            claim,
            package: None,
            simulation: Some(simulation),
            concrete,
            abstract_system,
        },
    )))
}

#[implements("FR-940-AC-55")]
/// Return whether this arm declines the selected claim before checking it.
#[doc(hidden)]
pub fn refusal(claim: &ContractClaim) -> Option<ContractCheckUnsupported> {
    if claim.bound {
        return Some(ContractCheckUnsupported::NoImplementationEngine);
    }
    match claim.target {
        ContractSubject::Frame | ContractSubject::NotStepSimulable => {
            Some(ContractCheckUnsupported::NoContractLevelReading)
        }
        _ => None,
    }
}

/// Carry the original package identity and native bindings to replay.
#[implements("FR-1051-AC-4")]
fn replay_request<'a>(
    request: &ContractRequest<'a>,
) -> Result<fsl_replay_base::contract_check::vocabulary::ContractReplayRequest<'a>, ContractRefusal>
{
    let mut subject = fsl_replay_certificate_check::certificate::subject::checked_subject(
        &request.subject,
        Vec::new(),
    )
    .ok_or_else(|| {
        ContractRefusal::Fault(InternalFault::new(
            "contract-check",
            "source-package-input-is-admitted",
        ))
    })?;
    if let Some(package) = request_package(request) {
        subject.package =
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                package,
                read: None,
            };
    }
    let abstract_initial = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => simulation.abstract_initial.to_vec(),
        _ => request
            .abstract_subject
            .as_ref()
            .map(|subject| subject.initial.clone())
            .unwrap_or_default(),
    };
    Ok(
        fsl_replay_base::contract_check::vocabulary::ContractReplayRequest {
            subject,
            claim: request.claim.claim.clone(),
            abstract_initial,
        },
    )
}
