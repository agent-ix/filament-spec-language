// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `operation-contract` analysis items over the arm of
//! `crate::contract_check` (ADR-040 D-1): the engine decides, this adapter
//! builds the items.

use std::num::NonZeroU64;

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_eval::simulation::ExpansionLimit;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::contract_check::{ContractClaim, ContractSelection};
use fsl_replay::{DeclineCode, ModelCheckLimit, ProofRefusalCause};
use fsl_route::request::ItemKind;
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::package_input::PackageSimulationInput;
use super::{AnalyzeItem, AnalyzeRefusal, EngineReport, Refusal};
use crate::claim_family::claim_family;
use crate::contract_check::{
    self, case_accounting, case_budget, ContractInput, ContractOutcome, ContractRefusal,
    ContractRequest,
};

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

/// Keep the missing binding's original declaration identity in the item diagnostic.
#[implements("FSpec-FR-485-AC-7", "FR-940-AC-28")]
fn unbound_input(element: fsl_semantics::check::AbstractionKey) -> Refusal {
    use fsl_semantics::check::AbstractionKey;
    let (kind, declaration, operation) = match element {
        AbstractionKey::Object(key) => ("object", key, None),
        AbstractionKey::Population(key) => ("population", key, None),
        AbstractionKey::Relationship(key) => ("relationship", key, None),
        AbstractionKey::Frame(key) => ("operation", key.declaring, Some(key.operation)),
    };
    let mut detail = serde_json::Map::new();
    detail.insert("element".to_owned(), serde_json::json!(kind));
    detail.insert(
        "declaration".to_owned(),
        serde_json::json!({
            "package": declaration.package, "node": declaration.node,
        }),
    );
    if let Some(operation) = operation {
        detail.insert(
            "operation".to_owned(),
            serde_json::json!(operation.as_str()),
        );
    }
    Refusal::declined_with_detail(
        ProofRefusalCause::IncompleteInput,
        DeclineCode::Fsl(fsl_foundation::Code::MissingDeclaration),
        CatalogCode::new("missing_declaration", "missing-name"),
        detail,
    )
}

/// The `operation-contract` item at `claim` of `package` that runs
/// `selection` on the arm, in the family `claim`'s node is in (FR-507): a claim
/// that selects no form is `declined` `invalid-input`; one whose package
/// lacks a required node, or a bound item that reads an element with no
/// abstraction binding, is `declined` `incomplete-input`; none of them runs
/// a check (FSpec FR-483 "The check input", FR-485 "The oracle").
#[implements("FR-286-AC-31", "FSpec-FR-485-AC-7")]
pub fn contract_item<'a>(
    index: RequestIndex,
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    selection: Result<ContractRequest<'a>, ContractSelection>,
    universe_selectors: &'a [fsl_semantics::model::observation::DocumentRef],
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::OperationContract,
        claim_family(package, ItemKind::Formula, claim),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        move |cancel, _, _, _, _| {
            let root = super::RouteRoot::new(value, cancel);
            let mut exec = root.exec();
            let request = match selection {
                Ok(request) => request,
                Err(ContractSelection::NoForm) => {
                    return Ok(EngineReport::Refused(invalid_input()))
                }
                Err(ContractSelection::Unbound(element)) => {
                    return Ok(EngineReport::Refused(unbound_input(element)));
                }
                Err(ContractSelection::MissingNode) => {
                    return Ok(EngineReport::Refused(incomplete_input()));
                }
                Err(ContractSelection::Fault(fault)) => {
                    return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code())));
                }
            };
            check_item(index, request, None, universe_selectors, &mut exec)
        },
    )
}

/// An authored contract selected from its admitted requirement row and original subject.
#[implements("FR-940-AC-28", "FR-940-AC-33", "FSpec-FR-485-AC-7")]
pub(crate) fn package_contract_item<'a>(
    index: RequestIndex,
    claim: OccurrenceKey,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    subject: ModelSimulationRequest<'a>,
    max_cases: Option<NonZeroU64>,
    universe_selectors: &'a [fsl_semantics::model::observation::DocumentRef],
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::StateModel),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        {
            let claim = claim.clone();
            move |cancel, _, _, _, _| {
                let root = super::RouteRoot::new(value, cancel);
                let mut exec = root.exec();
                let selected = match fsl_engine_arms::contract_check::select_package_contract(
                    owner,
                    &claim,
                    exec.bounds(),
                    exec.builder(),
                ) {
                    Ok(Ok(claim)) => claim,
                    Ok(Err(ContractSelection::NoForm)) => {
                        return Ok(EngineReport::Refused(invalid_input()))
                    }
                    Ok(Err(ContractSelection::Unbound(element))) => {
                        return Ok(EngineReport::Refused(unbound_input(element)));
                    }
                    Ok(Err(ContractSelection::MissingNode)) => {
                        return Ok(EngineReport::Refused(incomplete_input()));
                    }
                    Ok(Err(ContractSelection::Fault(fault))) => {
                        return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code())));
                    }
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )))
                    }
                };
                check_item(
                    index,
                    ContractRequest {
                        package: None,
                        input: None,
                        claim: selected,
                        subject,
                        abstract_subject: None,
                        max_cases,
                    },
                    None,
                    universe_selectors,
                    &mut exec,
                )
            }
        },
    )
    .claimed(claim)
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
        contract_check::manifest::BACKEND_ID,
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
                max_cases
                    .unwrap_or(contract_check::manifest::DEFAULT_MAX_CASES)
                    .get(),
            );
            let report = match contract_check::refusal(&selected) {
                Some(reason) => EngineReport::Contract(Box::new((
                    fsl_replay::TerminalRecord::unsupported(
                        index,
                        fsl_foundation::BackendId::new(contract_check::manifest::BACKEND_ID),
                        fsl_replay::UnavailabilityCause::ContractCheck {
                            form: selected.form(),
                            reason,
                        },
                    ),
                    None,
                    None,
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
    simulation: Box<crate::analyze::document::PackageSimulationInput<'a, 'a>>,
    subject: ModelSimulationRequest<'a>,
    max_cases: Option<NonZeroU64>,
    universe_selectors: &'a [fsl_semantics::model::observation::DocumentRef],
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    let expected_claim = claim.clone();
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::RelationClaim),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        move |cancel, _, _, _, _| {
            let root = super::RouteRoot::new(value, cancel);
            let mut exec = root.exec();
            let selected = match selection {
                Ok(claim) => claim,
                Err(ContractSelection::NoForm) => {
                    return Ok(EngineReport::Refused(invalid_input()))
                }
                Err(ContractSelection::MissingNode | ContractSelection::Unbound(_)) => {
                    return Ok(EngineReport::Refused(incomplete_input()));
                }
                Err(ContractSelection::Fault(fault)) => {
                    return Ok(EngineReport::Refused(Refusal::Failed(fault.catalog_code())));
                }
            };
            if selected.claim() != &expected_claim {
                return Ok(EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("analyze", "package-simulation-claim-is-owned")
                        .catalog_code(),
                )));
            }
            let simulation_data = simulation.data();
            check_item(
                index,
                ContractRequest {
                    package: None,
                    input: Some(ContractInput::Simulation(&simulation_data)),
                    claim: selected,
                    subject,
                    abstract_subject: None,
                    max_cases,
                },
                Some(&simulation),
                universe_selectors,
                &mut exec,
            )
        },
    )
    .claimed(claim)
}

/// Capture the case budget at the native check entry and retain its typed stops.
#[implements("FR-286-AC-31")]
#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-483-AC-3")]
fn check_item(
    index: RequestIndex,
    request: ContractRequest<'_>,
    simulation: Option<&PackageSimulationInput<'_, '_>>,
    universe_selectors: &[fsl_semantics::model::observation::DocumentRef],
    exec: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<EngineReport, AnalyzeRefusal> {
    complete_item(
        index,
        request,
        simulation,
        universe_selectors,
        None,
        fsl_foundation::BackendId::new(contract_check::manifest::BACKEND_ID),
        exec,
    )
}

#[implements("FR-262-AC-14", "FR-968-AC-3", "FSpec-FR-483-AC-3")]
pub(crate) fn read_item(
    index: RequestIndex,
    backend: fsl_foundation::BackendId,
    request: ContractRequest<'_>,
    universe_selectors: &[fsl_semantics::model::observation::DocumentRef],
    received: &fsl_replay::contract_check::ContractCounterexampleDocument,
    exec: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<EngineReport, AnalyzeRefusal> {
    complete_item(
        index,
        request,
        None,
        universe_selectors,
        Some(received),
        backend,
        exec,
    )
}

#[implements("FR-289-AC-3", "FR-1030-AC-13", "FSpec-FR-331-AC-87")]
fn complete_item(
    index: RequestIndex,
    request: ContractRequest<'_>,
    simulation: Option<&PackageSimulationInput<'_, '_>>,
    universe_selectors: &[fsl_semantics::model::observation::DocumentRef],
    received: Option<&fsl_replay::contract_check::ContractCounterexampleDocument>,
    backend: fsl_foundation::BackendId,
    exec: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<EngineReport, AnalyzeRefusal> {
    let accounting = received
        .is_none()
        .then(|| case_accounting(index, case_budget(&request)));
    let max_cases = request
        .max_cases
        .unwrap_or(contract_check::manifest::DEFAULT_MAX_CASES);
    let subject = request.subject;
    let simulation_data = match simulation {
        Some(simulation) => {
            let owner_matches = subject
                .input
                .package_owner()
                .is_some_and(|owner| std::ptr::eq(owner, simulation.owner()));
            if !owner_matches
                || simulation.family() != request.claim.claim.node()
                || simulation.ordinal() != request.claim.claim.origin().ordinal()
            {
                return Ok(contract_refused(index, backend, ContractRefusal::Admission));
            }
            Some(simulation.data())
        }
        None => None,
    };
    use fsl_replay_base::certificate::subject::vocabulary::{
        CheckedSubject, SubjectBinding, SubjectPackage,
    };
    let package = match subject.input.source_package() {
        Some(package) => SubjectPackage::Source {
            package: request.package.unwrap_or(package),
            read: subject.input.source_read,
        },
        None => match subject.input.package_owner() {
            Some(owner) => SubjectPackage::Package(owner),
            None => return Ok(EngineReport::Refused(invalid_input())),
        },
    };
    let reference_budget = subject
        .input
        .reference_budget()
        .map(|(budget, identity)| (std::sync::Arc::clone(budget), identity));
    let _universe_storage = reserve_document_copy(universe_selectors, exec)?;
    let (abstract_initial, _abstract_storage) = match request.input {
        Some(ContractInput::Simulation(data)) => {
            let storage = reserve_document_copy(data.abstract_initial, exec)?;
            (data.abstract_initial.to_vec(), Some(storage))
        }
        _ => (
            request
                .abstract_subject
                .map(|subject| subject.initial)
                .unwrap_or_default(),
            None,
        ),
    };
    let replay = fsl_replay_base::contract_check::vocabulary::ContractReplayRequest {
        subject: CheckedSubject {
            package,
            binding: SubjectBinding {
                packages: subject.packages,
                snapshots: subject.snapshots,
                initial: subject.initial,
                universes: subject.universes,
                universe_selectors: universe_selectors.to_vec(),
            },
            limits: subject.limits,
            proof_bounds: Vec::new(),
            reference_budget,
            expansions: Default::default(),
        },
        claim: request.claim.claim,
        abstract_initial,
    };
    let completed = match received {
        Some(received) => fsl_engine_arms::contract_check::read_contract_record(
            &replay,
            simulation_data,
            received,
            max_cases,
            exec,
        ),
        None => fsl_engine_arms::contract_check::check_contract_record(
            &replay,
            simulation_data,
            max_cases,
            exec,
        ),
    };
    let report = match completed {
        Ok(report) => report,
        Err(ContractRefusal::OutputAdmission(failure)) => {
            return Err(AnalyzeRefusal::ContractOutputAdmission(failure))
        }
        Err(refusal) => {
            let report = contract_refused(index, backend, refusal);
            return Ok(match accounting {
                Some(accounting) => report.with_accounting(accounting),
                None => report,
            });
        }
    };
    let outcome = report.outcome();
    let accounting = accounting.map(|accounting| {
        accounting.and_then(|mut record| {
            let reached = match outcome {
                Ok(ContractOutcome::MaxCases(value)) => {
                    Some((ModelCheckLimit::ContractCheckMaxCases, *value))
                }
                Ok(ContractOutcome::Stopped {
                    stop,
                    max_candidates,
                    ..
                }) if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) => {
                    Some((ModelCheckLimit::MaxCandidates, *max_candidates))
                }
                _ => None,
            };
            if let Some((limit, value)) = reached {
                record.set_limit(limit.as_str(), value)?;
                record.mark_reached(limit.as_str())?;
            }
            Ok(record)
        })
    });
    match fsl_replay::settle::settle_contract_report(index, backend, report, exec.route()) {
        Ok(report) => {
            let report = EngineReport::Contract(Box::new(report));
            Ok(match accounting {
                Some(accounting) => report.with_accounting(accounting),
                None => report,
            })
        }
        Err(refused) => {
            let (outcome, _, selected, query) = refused.original.into_parts();
            Err(AnalyzeRefusal::ContractTerminalRetention {
                outcome: Box::new(outcome),
                selected,
                query,
                failure: refused.failure,
            })
        }
    }
}

#[implements("FSpec-FR-331-AC-87")]
fn reserve_document_copy(
    documents: &[fsl_semantics::model::observation::DocumentRef],
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<filament_exact::StorageLease, AnalyzeRefusal> {
    use filament_exact::{length_amount, Needed, PhysicalStop, Stop};
    let mut bytes = 0usize;
    for document in documents {
        exec.bounds()
            .poll()
            .map_err(AnalyzeRefusal::ContractInputStop)?;
        bytes = bytes
            .checked_add(std::mem::size_of_val(document))
            .and_then(|bytes| bytes.checked_add(document.authority.len()))
            .and_then(|bytes| bytes.checked_add(document.identity.len()))
            .ok_or(AnalyzeRefusal::ContractInputStop(Stop::Physical(
                PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                },
            )))?;
    }
    exec.builder()
        .reserve(length_amount(bytes))
        .map_err(AnalyzeRefusal::ContractInputStop)
}

fn contract_refused(
    index: RequestIndex,
    backend: fsl_foundation::BackendId,
    refusal: ContractRefusal,
) -> EngineReport {
    let terminal = match &refusal {
        ContractRefusal::OutputAdmission(failure) => {
            let (code, cause) = fsl_replay::output_admission_catalog(failure);
            fsl_replay::TerminalRecord::failed_with(
                index,
                backend,
                CatalogCode::new(code.as_str(), cause),
            )
        }
        ContractRefusal::Unsupported(form, reason) => fsl_replay::TerminalRecord::unsupported(
            index,
            backend,
            fsl_replay::UnavailabilityCause::ContractCheck {
                form: *form,
                reason: *reason,
            },
        ),
        ContractRefusal::CrossModelState(form, models) => fsl_replay::TerminalRecord::unsupported(
            index,
            backend,
            fsl_replay::UnavailabilityCause::ContractCrossModelState {
                form: *form,
                models: models.clone(),
            },
        ),
        ContractRefusal::Expansion(stop) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                fsl_replay::TerminalRecord::incomplete(
                    index,
                    backend,
                    crate::analyze::stop_cause(&record),
                )
            }
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                fsl_replay::TerminalRecord::allocation_failed_with_location(
                    index,
                    backend,
                    *requested_bytes,
                    None,
                )
            }
            fsl_eval::simulation::ExpansionFailure::Fault(_)
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                fsl_replay::TerminalRecord::failed_with(index, backend, stop.catalog_code())
            }
        },
        ContractRefusal::Admission => fsl_replay::TerminalRecord::failed_with(
            index,
            backend,
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        ),
        ContractRefusal::Fault(fault) => {
            fsl_replay::TerminalRecord::failed_with(index, backend, fault.catalog_code())
        }
    };
    EngineReport::Contract(Box::new((terminal, None, Some(refusal))))
}
