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
//! [`contract_item`] is the only constructor of the arm's work.

mod derive;
pub mod manifest;
mod selection;
pub use derive::ContractTarget;
pub use fsl_replay::contract_check::ContractRefusal;
pub use selection::select_contract;

use std::num::NonZeroU64;

use filament_checked::model::capability::Capability;
use filament_exact::{CancelCause, ScalarLimits};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::contract_check::{
    CaseVerdict, ContractCase, ContractCheckUnsupported, ContractClaim, ContractCounterexample,
    ContractForm, ContractSelection, ContractSimulationInput, ContractSubject,
    ReproducedContractViolation,
};
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_replay::{Cancel, DeclineCode, ModelCheckLimit, ProofRefusalCause, SubjectRefusal};
use fsl_route::request::ItemKind;
use fsl_route::Mode;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use crate::analyze::{AnalyzeItem, EngineReport, Refusal};
use crate::claim_family::claim_family;

/// A reproduced counterexample's FR-286 spelling, written where the item's
/// system is at hand.
pub type ContractWire = Result<serde_json::Value, fsl_replay::CounterexampleWireError>;

/// What the arm found, before settlement.
#[derive(Debug)]
pub enum ContractOutcome {
    /// The goal holds at every check of all `cases`.
    Proved {
        /// The cases evaluated.
        cases: u64,
    },
    /// A violation the native replay reproduced.
    Refuted(Box<ReproducedContractViolation>, Box<ContractWire>),
    /// A candidate violation the native replay did not reproduce.
    ReplayParity,
    /// No case satisfied the premises: zero checks.
    Vacuous,
    /// A premise or the goal decided no Boolean, and no violation was found.
    Undecided,
    /// The case budget was reached before the cases were exhausted.
    MaxCases(u64),
    /// The caller cancelled, or its deadline ended the run.
    Cancelled(CancelCause),
    /// A budget of the evaluation stopped it: the stop, and the meter and
    /// candidate bound it ran under.
    Stopped {
        /// The stop.
        stop: ExpansionStop,
        /// The evaluation meter's limits.
        meter: ScalarLimits,
        /// The per-expansion candidate bound.
        max_candidates: u64,
    },
}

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
    Simulation(&'a dyn ContractSimulationInput),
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
    /// default ([`manifest::DEFAULT_MAX_CASES`]).
    pub max_cases: Option<NonZeroU64>,
}

fn case_budget(request: &ContractRequest<'_>) -> u64 {
    request
        .max_cases
        .unwrap_or(manifest::DEFAULT_MAX_CASES)
        .get()
}

#[implements("FR-621-AC-37")]
fn case_accounting(
    index: RequestIndex,
    budget: u64,
) -> Result<ItemAccounting, fsl_replay::outcome::accounting::AccountingError> {
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result)?;
    accounting.set_limit(ModelCheckLimit::ContractCheckMaxCases.as_str(), budget)?;
    Ok(accounting)
}

/// Decide `request` (FSpec FR-483, FR-485).
///
/// # Errors
///
/// [`ContractRefusal`] when the item settles without a check.
#[implements("FSpec-FR-485-AC-2", "FSpec-FR-485-AC-3")]
pub fn check_contract(
    request: ContractRequest<'_>,
    cancel: &Cancel,
) -> Result<ContractOutcome, ContractRefusal> {
    let form = request.claim.form();
    let meter = request.subject.meter;
    let max_candidates = request.subject.expansion.max_candidates;
    let budget = case_budget(&request);
    if let Some(reason) = refusal(&request.claim) {
        return Err(ContractRefusal::Unsupported(form, reason));
    }
    let package = request_package(&request);
    let source_simulation = source_simulation(&request, package);
    let simulation = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => Some(*simulation),
        _ => source_simulation
            .as_ref()
            .map(|simulation| simulation as &dyn ContractSimulationInput),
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
    let (concrete, abstract_system) = open(&request, package, simulation)?;
    let replay = replay_request(&request)?;
    let target = match if let Some(simulation) = simulation {
        simulation_target(
            request.claim.clone(),
            simulation,
            &concrete,
            abstract_system.as_ref(),
        )
    } else {
        let package = package.ok_or_else(|| {
            ContractRefusal::Fault(InternalFault::new(
                "contract-check",
                "source-package-input-is-admitted",
            ))
        })?;
        ContractTarget::new(
            request.claim.clone(),
            package,
            &concrete,
            abstract_system.as_ref(),
        )
    }
    .map_err(ContractRefusal::Fault)?
    {
        Ok(target) => target,
        Err(reason) => return Err(ContractRefusal::Unsupported(form, reason)),
    };
    let declared = target
        .declared_cases()
        .map_err(|reason| ContractRefusal::Unsupported(form, reason))?;
    let initial = target
        .initial_cases()
        .map_err(ContractRefusal::Expansion)?
        .into_iter()
        .map(Ok);
    let declared = declared
        .into_iter()
        .flatten()
        .map(|state| state.map(ContractCase::Declared));
    let stopped = |stop: ExpansionStop| {
        if stop.allocation_requested.is_some() {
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
    for case in initial.chain(declared) {
        if let Some(cause) = cancel.tripped() {
            return Ok(ContractOutcome::Cancelled(cause));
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
        match target.evaluate(&case).map_err(ContractRefusal::Fault)? {
            CaseVerdict::Holds => checked = true,
            CaseVerdict::Inapplicable => {}
            CaseVerdict::Undecided => undecided = true,
            CaseVerdict::Stopped(stop) => return stopped(stop),
            CaseVerdict::Violated(counterexample) => {
                return Ok(
                    match fsl_replay::contract_check::replay_contract_counterexample(
                        &replay,
                        &counterexample,
                    )? {
                        Some(reproduced) => {
                            let wire = target.wire(reproduced.counterexample());
                            if let Err(fsl_replay::CounterexampleWireError::CrossModelState {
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

/// What reading a received `contract-counterexample` gave (FSpec FR-485
/// "Replay").
pub(crate) enum ReceivedContract {
    /// The replay reproduced the violation, with its wire spelling.
    Reproduced(Box<ReproducedContractViolation>, Box<ContractWire>),
    /// The replay did not reproduce it.
    NotReproduced,
    /// It is bound, and this reader holds no implementation engine.
    ReplayRefused,
}

/// Read `received`, the `contract-counterexample` document a provider
/// returned for `request`'s claim, by replaying it from its state records
/// over the item's own subject (FSpec FR-485 "Replay"; FR-968 "Verdicts").
///
/// # Errors
///
/// [`ContractRefusal`] when the item settles without a replay.
pub(crate) fn read_received(
    request: ContractRequest<'_>,
    received: &fsl_replay::contract_check::ContractCounterexampleDocument,
) -> Result<ReceivedContract, ContractRefusal> {
    let form = request.claim.form();
    if let Some(reason) = refusal(&request.claim) {
        return Err(ContractRefusal::Unsupported(form, reason));
    }
    let package = request_package(&request);
    let source_simulation = source_simulation(&request, package);
    let simulation = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => Some(*simulation),
        _ => source_simulation
            .as_ref()
            .map(|simulation| simulation as &dyn ContractSimulationInput),
    };
    let (concrete, abstract_system) = open(&request, package, simulation)?;
    let replay = replay_request(&request)?;
    let target = match if let Some(simulation) = simulation {
        simulation_target(
            request.claim.clone(),
            simulation,
            &concrete,
            abstract_system.as_ref(),
        )
    } else {
        let package = package.ok_or_else(|| {
            ContractRefusal::Fault(InternalFault::new(
                "contract-check",
                "source-package-input-is-admitted",
            ))
        })?;
        ContractTarget::new(
            request.claim.clone(),
            package,
            &concrete,
            abstract_system.as_ref(),
        )
    }
    .map_err(ContractRefusal::Fault)?
    {
        Ok(target) => target,
        Err(reason) => return Err(ContractRefusal::Unsupported(form, reason)),
    };
    let read =
        fsl_replay::contract_check::read_contract_counterexample_document(&replay, received)?;
    Ok(match read {
        fsl_replay::contract_check::ReadDocument::Reproduced(reproduced) => {
            let wire = target.wire(reproduced.counterexample());
            ReceivedContract::Reproduced(reproduced, Box::new(wire))
        }
        fsl_replay::contract_check::ReadDocument::NotReproduced(_) => {
            ReceivedContract::NotReproduced
        }
        fsl_replay::contract_check::ReadDocument::ReplayRefused => ReceivedContract::ReplayRefused,
    })
}

/// The model systems one item reads: the subject's, and for a simulation
/// item the refinement's abstract system beside it.
type Systems<'a> = (ModelSystem<'a>, Option<ModelSystem<'a>>);

struct SourceSimulationInput<'a> {
    package: &'a CheckedPackage,
    world: &'a CheckedPackage,
    refinement: &'a filament_checked::model::refinement::CheckedRefinement,
    abstract_initial: &'a [DocumentRef],
}

impl ContractSimulationInput for SourceSimulationInput<'_> {
    #[implements("FR-940-AC-54")]
    fn refinement(&self) -> &dyn fsl_replay::RefinementRead {
        &self.refinement
    }

    #[implements("FR-940-AC-54")]
    fn proof_eligible(&self) -> bool {
        self.refinement.facts().proof_eligible()
    }

    #[implements("FR-940-AC-54")]
    fn operation(
        &self,
        row: usize,
    ) -> Option<fsl_replay::contract_check::ContractOperationIdentity> {
        let (declaring, name) = self.refinement.facts().step(row)?.concrete_operation()?;
        let anchor = self
            .package
            .graph()
            .operation_anchor_of(declaring.clone(), name)?
            .clone();
        Some(fsl_replay::contract_check::ContractOperationIdentity {
            declaring,
            name: name.to_owned(),
            anchor,
        })
    }

    #[implements("FR-940-AC-54")]
    fn world(&self) -> &dyn fsl_replay::RefinementWorld {
        self.world
    }

    #[implements("FR-940-AC-54")]
    fn abstract_initial(&self) -> &[DocumentRef] {
        self.abstract_initial
    }

    #[implements("FR-940-AC-54")]
    fn typed_value_json(&self, value: &filament_exact::Value) -> Option<serde_json::Value> {
        let scope = self.world.graph().scope();
        fsl_eval::simulation::model::typed_value_json(
            value,
            scope.types(),
            scope.variant_types(),
            scope.enums(),
        )
    }
}

fn request_package<'a>(request: &ContractRequest<'a>) -> Option<&'a CheckedPackage> {
    match request.input.as_ref() {
        Some(ContractInput::SourcePackage(package)) => Some(package),
        _ => request.package,
    }
}

fn source_simulation<'a>(
    request: &'a ContractRequest<'a>,
    package: Option<&'a CheckedPackage>,
) -> Option<SourceSimulationInput<'a>> {
    if matches!(request.input.as_ref(), Some(ContractInput::Simulation(_))) {
        return None;
    }
    let package = package?;
    let abstract_subject = request.abstract_subject.as_ref()?;
    let (refinement, facts) = crate::source_facts::refinements_with_facts(package.graph())
        .find(|(_, facts)| {
            facts
                .v2_emission()
                .is_ok_and(|emission| emission.identity == *request.claim.claim().node())
        })?;
    let refinement = fsl_replay::SourceRefinement::new(refinement, facts);
    Some(SourceSimulationInput {
        package,
        world: abstract_subject.package,
        refinement,
        abstract_initial: &abstract_subject.initial,
    })
}

/// Open the systems of `request`.
fn open<'a>(
    request: &ContractRequest<'a>,
    package: Option<&'a CheckedPackage>,
    simulation: Option<&'a dyn ContractSimulationInput>,
) -> Result<Systems<'a>, ContractRefusal> {
    if let Some(simulation) = simulation {
        let abstract_initial = simulation.abstract_initial().to_vec();
        return crate::model_check::refinement_kernel::open_systems(
            simulation.refinement(),
            &request.subject,
            simulation.world(),
            abstract_initial,
        )
        .map(|systems| (systems.concrete, Some(systems.abstract_system)))
        .map_err(|refusal| match refusal {
            SubjectRefusal::Admission(_) => ContractRefusal::Admission,
            SubjectRefusal::Stopped(stop) if stop.allocation_requested.is_some() => {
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
    if package.is_none() {
        return Err(ContractRefusal::Fault(InternalFault::new(
            "contract-check",
            "source-package-input-is-admitted",
        )));
    }
    ModelSystem::new(request.subject.clone())
        .map(|system| (system, None))
        .map_err(|_| ContractRefusal::Admission)
}

/// What the arm reports for one item.
pub(crate) enum ContractReport {
    /// The arm's finding.
    Found(ContractOutcome),
    /// An arm `unsupported` outcome.
    Unsupported(ContractForm, ContractCheckUnsupported),
    /// An arm `unsupported` outcome: the item reads other models; the
    /// context model's name, then each other model's.
    CrossModelState(ContractForm, Vec<String>),
}

fn invalid_input() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
    )
}

fn incomplete_input() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::IncompleteInput,
        DeclineCode::Fsl(fsl_foundation::Code::MissingDeclaration),
        CatalogCode::new("missing_declaration", "missing-name"),
    )
}

/// The `operation-contract` item at `claim` of `package` that runs
/// `selection` on the arm, in the family `claim`'s node is in (FR-507): a claim
/// that selects no form is `declined` `invalid-input`; one whose package
/// lacks a required node, or a bound item that reads an element with no
/// abstraction binding, is `declined` `incomplete-input`; none of them runs
/// a check (FSpec FR-483 "The check input", FR-485 "The oracle").
#[implements("FR-286-AC-31")]
pub fn contract_item<'a>(
    index: RequestIndex,
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    selection: Result<ContractRequest<'a>, ContractSelection>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        claim_family(package, ItemKind::Formula, claim),
        Mode::Bounded,
        manifest::BACKEND_ID,
        move |cancel| {
            let request = match selection {
                Ok(request) => request,
                Err(ContractSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ContractSelection::MissingNode | ContractSelection::Unbound(_)) => {
                    return EngineReport::Refused(incomplete_input());
                }
                Err(ContractSelection::Fault(fault)) => {
                    return EngineReport::Refused(Refusal::Failed(fault.catalog_code()));
                }
            };
            check_item(index, request, cancel)
        },
    )
}

/// The generated relation contract claim settled from its package-owned input.
/// The admitted input guarantees a binding, so the existing claim refusal is
/// decided before the source-backed checker opens any model systems.
#[implements("FR-940-AC-53", "FR-621-AC-37")]
pub(crate) fn package_step_relation_item<'a>(
    index: RequestIndex,
    claim: OccurrenceKey,
    selection: Result<ContractClaim, ContractSelection>,
    max_cases: Option<NonZeroU64>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::RelationClaim),
        Mode::Bounded,
        manifest::BACKEND_ID,
        move |_| {
            let selected = match selection {
                Ok(claim) => claim,
                Err(ContractSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ContractSelection::MissingNode | ContractSelection::Unbound(_)) => {
                    return EngineReport::Refused(incomplete_input());
                }
                Err(ContractSelection::Fault(fault)) => {
                    return EngineReport::Refused(Refusal::Failed(fault.catalog_code()));
                }
            };
            let accounting = case_accounting(
                index,
                max_cases.unwrap_or(manifest::DEFAULT_MAX_CASES).get(),
            );
            let report = match refusal(&selected) {
                Some(reason) => EngineReport::Contract(Box::new(ContractReport::Unsupported(
                    selected.form(),
                    reason,
                ))),
                None => EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("analyze", "package-step-relation-is-bound").catalog_code(),
                )),
            };
            report.with_accounting(accounting)
        },
    )
    .claimed(claim)
}

/// A generated package refinement item settled by the shared contract checker.
#[implements("FR-940-AC-54", "FR-286-AC-31")]
pub(crate) fn package_simulation_item<'a>(
    index: RequestIndex,
    claim: OccurrenceKey,
    selection: Result<ContractClaim, ContractSelection>,
    simulation: Box<dyn ContractSimulationInput + 'a>,
    subject: ModelSimulationRequest<'a>,
    max_cases: Option<NonZeroU64>,
) -> AnalyzeItem<'a> {
    let expected_claim = claim.clone();
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::RelationClaim),
        Mode::Bounded,
        manifest::BACKEND_ID,
        move |cancel| {
            let selected = match selection {
                Ok(claim) => claim,
                Err(ContractSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ContractSelection::MissingNode | ContractSelection::Unbound(_)) => {
                    return EngineReport::Refused(incomplete_input());
                }
                Err(ContractSelection::Fault(fault)) => {
                    return EngineReport::Refused(Refusal::Failed(fault.catalog_code()));
                }
            };
            if selected.claim() != &expected_claim {
                return EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("analyze", "package-simulation-claim-is-owned")
                        .catalog_code(),
                ));
            }
            check_item(
                index,
                ContractRequest {
                    package: None,
                    input: Some(ContractInput::Simulation(&*simulation)),
                    claim: selected,
                    subject,
                    abstract_subject: None,
                    max_cases,
                },
                cancel,
            )
        },
    )
    .claimed(claim)
}

/// Capture the case budget at the native check entry and retain its typed stops.
#[implements("FR-286-AC-31")]
#[implements("FR-621-AC-37")]
fn check_item(index: RequestIndex, request: ContractRequest<'_>, cancel: &Cancel) -> EngineReport {
    let accounting = case_accounting(index, case_budget(&request));
    let outcome = check_contract(request, cancel);
    let accounting = accounting.and_then(|mut record| {
        let reached = match &outcome {
            Ok(ContractOutcome::MaxCases(value)) => {
                Some((ModelCheckLimit::ContractCheckMaxCases, *value))
            }
            Ok(ContractOutcome::Stopped {
                stop,
                max_candidates,
                ..
            }) if matches!(stop.limit, Some(ExpansionLimit::MaxCandidates)) => {
                Some((ModelCheckLimit::MaxCandidates, *max_candidates))
            }
            _ => None,
        };
        if let Some((limit, value)) = reached {
            record.set_limit(limit.as_str(), value)?;
            record.mark_reached(limit.as_str())?;
        }
        Ok(record)
    });
    let report = match outcome {
        Ok(outcome) => EngineReport::Contract(Box::new(ContractReport::Found(outcome))),
        Err(ContractRefusal::Unsupported(form, reason)) => {
            EngineReport::Contract(Box::new(ContractReport::Unsupported(form, reason)))
        }
        Err(ContractRefusal::CrossModelState(form, models)) => {
            EngineReport::Contract(Box::new(ContractReport::CrossModelState(form, models)))
        }
        Err(ContractRefusal::Expansion(stop)) => {
            EngineReport::Refused(match stop.allocation_requested {
                Some(requested) => Refusal::Allocation {
                    requested,
                    location: None,
                },
                None => Refusal::Failed(stop.cause),
            })
        }
        Err(ContractRefusal::Admission) => EngineReport::Refused(Refusal::Failed(
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        )),
        Err(ContractRefusal::Fault(fault)) => {
            EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
        }
    };
    report.with_accounting(accounting)
}

/// Settle the arm's report as the item's FR-331 terminal record (FSpec
/// FR-483 "Outcomes and their mapping"), with the counterexample a
/// `refuted` item keeps.
pub(crate) fn settle(
    report: ContractReport,
    index: RequestIndex,
    backend: fsl_foundation::BackendId,
) -> (
    fsl_replay::TerminalRecord,
    Option<(ContractCounterexample, ContractWire)>,
) {
    use fsl_replay::{
        IncompleteCause, InconclusiveCause, ModelCheckLimit, TerminalRecord, UnavailabilityCause,
    };

    let outcome = match report {
        ContractReport::Unsupported(form, reason) => {
            return (
                TerminalRecord::unsupported(
                    index,
                    backend,
                    UnavailabilityCause::ContractCheck { form, reason },
                ),
                None,
            );
        }
        ContractReport::CrossModelState(form, models) => {
            return (
                TerminalRecord::unsupported(
                    index,
                    backend,
                    UnavailabilityCause::ContractCrossModelState { form, models },
                ),
                None,
            );
        }
        ContractReport::Found(outcome) => outcome,
    };
    let incomplete = |cause| {
        (
            TerminalRecord::incomplete(index, backend.clone(), cause),
            None,
        )
    };
    match outcome {
        ContractOutcome::Proved { .. } => (TerminalRecord::exhaustive(index, backend), None),
        ContractOutcome::Refuted(reproduced, wire) => (
            TerminalRecord::refuted_by_contract(index, backend, &reproduced),
            Some((reproduced.counterexample().clone(), *wire)),
        ),
        ContractOutcome::ReplayParity => (
            TerminalRecord::inconclusive(
                index,
                backend,
                fsl_replay::contract_check::ReadDocument::NotReproduced(None)
                    .inconclusive_cause()
                    .unwrap_or(InconclusiveCause::MappingUndetermined),
            ),
            None,
        ),
        // A zero-check proof is the vacuity cause `kani_vacuous_proof`.
        ContractOutcome::Vacuous => (TerminalRecord::proved(index, backend, 0), None),
        ContractOutcome::Undecided => (
            TerminalRecord::inconclusive(
                index,
                backend,
                InconclusiveCause::SolverInconclusive {
                    trace: None,
                    replay: None,
                },
            ),
            None,
        ),
        ContractOutcome::MaxCases(value) => incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::ContractCheckMaxCases,
            value,
            required: None,
        }),
        ContractOutcome::Cancelled(source) => incomplete(IncompleteCause::Cancelled { source }),
        ContractOutcome::Stopped {
            stop,
            meter,
            max_candidates,
        } => incomplete(match stop.limit {
            Some(ExpansionLimit::EvaluationMeter(counter)) => IncompleteCause::LimitReached {
                limit: ModelCheckLimit::EvaluationMeter { counter },
                value: fsl_replay::meter_bound(&meter, counter),
                required: None,
            },
            Some(ExpansionLimit::MaxCandidates) => IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxCandidates,
                value: max_candidates,
                required: None,
            },
            None => IncompleteCause::ResourceExhausted,
        }),
    }
}

/// The target of an executable refinement simulation over its route-owned
/// typed input, or why the arm does not decide it.
#[implements("FR-940-AC-54")]
fn simulation_target<'s, 'a>(
    claim: ContractClaim,
    simulation: &'s dyn ContractSimulationInput,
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
    if !simulation.proof_eligible() {
        return Ok(Err(ContractCheckUnsupported::NoContractLevelReading));
    }
    if abstract_system.is_none() {
        return Err(InternalFault::new(
            "contract-check",
            "a-simulation-item-has-its-abstract-system",
        ));
    }
    Ok(Ok(ContractTarget(
        fsl_replay::contract_check::ContractTargetData {
            claim,
            package: None,
            simulation: Some(simulation),
            concrete,
            abstract_system,
        },
    )))
}

#[implements("FR-940-AC-55")]
pub(crate) fn refusal(claim: &ContractClaim) -> Option<ContractCheckUnsupported> {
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
) -> Result<fsl_replay::contract_check::ContractReplayRequest<'a>, ContractRefusal> {
    let mut subject =
        fsl_replay::checked_subject(&request.subject, Vec::new()).ok_or_else(|| {
            ContractRefusal::Fault(InternalFault::new(
                "contract-check",
                "source-package-input-is-admitted",
            ))
        })?;
    if let Some(package) = request_package(request) {
        subject.package = fsl_replay::SubjectPackage::Source {
            package,
            read: None,
        };
    }
    let abstract_initial = match request.input.as_ref() {
        Some(ContractInput::Simulation(simulation)) => simulation.abstract_initial().to_vec(),
        _ => request
            .abstract_subject
            .as_ref()
            .map(|subject| subject.initial.clone())
            .unwrap_or_default(),
    };
    Ok(fsl_replay::contract_check::ContractReplayRequest {
        subject,
        claim: request.claim.claim.clone(),
        abstract_initial,
    })
}
