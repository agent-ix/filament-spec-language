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
use fsl_replay::{Cancel, DeclineCode, ModelCheckLimit, ProofRefusalCause};
use fsl_route::request::ItemKind;
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::{AnalyzeItem, EngineReport, Refusal};
use crate::claim_family::claim_family;
use crate::contract_check::{
    self, case_accounting, case_budget, check_contract, ContractInput, ContractOutcome,
    ContractRefusal, ContractReport, ContractRequest,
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
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        claim_family(package, ItemKind::Formula, claim),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        move |cancel| {
            let request = match selection {
                Ok(request) => request,
                Err(ContractSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ContractSelection::Unbound(element)) => {
                    return EngineReport::Refused(unbound_input(element));
                }
                Err(ContractSelection::MissingNode) => {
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

/// An authored contract selected from its admitted requirement row and original subject.
#[implements("FR-940-AC-28", "FR-940-AC-33", "FSpec-FR-485-AC-7")]
pub(crate) fn package_contract_item<'a>(
    index: RequestIndex,
    claim: OccurrenceKey,
    owner: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    subject: ModelSimulationRequest<'a>,
    max_cases: Option<NonZeroU64>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::StateModel),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        {
            let claim = claim.clone();
            move |cancel| {
                let selected =
                    match fsl_engine_arms::contract_check::select_package_contract(owner, &claim) {
                        Ok(claim) => claim,
                        Err(ContractSelection::NoForm) => {
                            return EngineReport::Refused(invalid_input())
                        }
                        Err(ContractSelection::Unbound(element)) => {
                            return EngineReport::Refused(unbound_input(element));
                        }
                        Err(ContractSelection::MissingNode) => {
                            return EngineReport::Refused(incomplete_input());
                        }
                        Err(ContractSelection::Fault(fault)) => {
                            return EngineReport::Refused(Refusal::Failed(fault.catalog_code()));
                        }
                    };
                check_item(
                    index,
                    ContractRequest {
                        subject_builder: fsl_replay::checked_subject,
                        package: None,
                        input: None,
                        claim: selected,
                        subject,
                        abstract_subject: None,
                        max_cases,
                    },
                    cancel,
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
                Err(ContractSelection::Unbound(element)) => {
                    return EngineReport::Refused(unbound_input(element));
                }
                Err(ContractSelection::MissingNode) => {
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
    simulation: Box<crate::analyze::document::PackageSimulationInput<'a, 'a>>,
    subject: ModelSimulationRequest<'a>,
    max_cases: Option<NonZeroU64>,
) -> AnalyzeItem<'a> {
    let expected_claim = claim.clone();
    AnalyzeItem::new(
        index,
        Capability::OperationContract,
        Some(filament_checked::model::capability::DeclarationFamily::RelationClaim),
        Mode::Bounded,
        contract_check::manifest::BACKEND_ID,
        move |cancel| {
            let selected = match selection {
                Ok(claim) => claim,
                Err(ContractSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ContractSelection::Unbound(element)) => {
                    return EngineReport::Refused(unbound_input(element));
                }
                Err(ContractSelection::MissingNode) => {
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
            let simulation_data = simulation.data();
            check_item(
                index,
                ContractRequest {
                    subject_builder: fsl_replay::checked_subject,
                    package: None,
                    input: Some(ContractInput::Simulation(&simulation_data)),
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
#[implements("FSpec-FR-483-AC-3")]
fn check_item(index: RequestIndex, request: ContractRequest<'_>, cancel: &Cancel) -> EngineReport {
    let accounting = case_accounting(index, case_budget(&request));
    let outcome = check_contract(request, cancel, |request, candidate, wire| {
        fsl_replay::contract_check::replay_contract_counterexample(request, candidate).map(
            |reproduced| {
                reproduced.map(|reproduced| {
                    let wire = wire(reproduced.counterexample());
                    (reproduced, wire)
                })
            },
        )
    });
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
