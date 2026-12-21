// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `value-validity` analysis item over the arm of `crate::value_check`
//! (ADR-040 D-1): the engine decides, this adapter builds the item.

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_replay::value_check::ValueCheckSelection;
use fsl_replay::{DeclineCode, ModelCheckLimit, ProofRefusalCause};
use fsl_route::request::ItemKind;
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::{AnalyzeItem, EngineReport, Refusal};
use crate::claim_family::claim_family;
use crate::value_check::{
    self, check_value, NativeValueTarget, ValueOutcome, ValueRefusal, ValueReport, ValueRequest,
};

pub(crate) fn invalid_input() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", "invalid-value"),
    )
}

pub(crate) fn incomplete_input() -> Refusal {
    Refusal::Declined(
        ProofRefusalCause::IncompleteInput,
        DeclineCode::Fsl(fsl_foundation::Code::MissingDeclaration),
        CatalogCode::new("missing_declaration", "missing-name"),
    )
}

/// The `value-validity` item at `claim` of `package` that runs `selection` on
/// the arm, in the family `claim`'s node is in (FR-507): a claim that
/// selects no form is `declined` `invalid-input`, one whose package lacks a
/// required node `incomplete-input`, and neither runs a check (FSpec FR-483
/// "The check input").
#[implements("FSpec-FR-483-AC-5")]
pub fn value_item<'a>(
    index: RequestIndex,
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    selection: Result<ValueRequest<NativeValueTarget<'a>>, ValueCheckSelection>,
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    value_item_in(
        index,
        claim_family(package, ItemKind::Formula, claim),
        selection,
        value,
    )
}

/// [`value_item`] for a claim whose declaration family the caller read: the
/// package route (FR-940) reads it from its own rows, never from a checked
/// graph.
#[implements("FR-286-AC-31")]
#[implements("FR-621-AC-37")]
#[implements("FSpec-FR-483-AC-5")]
pub(crate) fn value_item_in<'a>(
    index: RequestIndex,
    family: Option<filament_checked::model::capability::DeclarationFamily>,
    selection: Result<ValueRequest<NativeValueTarget<'a>>, ValueCheckSelection>,
    value: filament_exact::ValueLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_engine(
        index,
        Capability::ValueValidity,
        family,
        Mode::Bounded,
        value_check::manifest::BACKEND_ID,
        move |cancel, engine| {
            let root = super::RouteRoot::new(value, cancel);
            let mut exec = root.exec();
            let request = match selection {
                Ok(request) => request,
                Err(ValueCheckSelection::NoForm) => return EngineReport::Refused(invalid_input()),
                Err(ValueCheckSelection::MissingNode) => {
                    return EngineReport::Refused(incomplete_input())
                }
                Err(ValueCheckSelection::Fault(fault)) => {
                    return EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
                }
                Err(ValueCheckSelection::Stopped(stop)) => {
                    return EngineReport::Refused(super::items::kernel_stop_refusal(stop))
                }
            };
            let parameters = request
                .target
                .parameters()
                .iter()
                .map(|parameter| parameter.wire())
                .collect();
            let claim = request.target.claim().clone();
            let Some(budget) = request.max_cases.or_else(|| engine.max_cases()) else {
                return EngineReport::Refused(Refusal::Failed(
                    InternalFault::new("value-check", "descriptor-publishes-max-cases")
                        .catalog_code(),
                ));
            };
            let accounting =
                ItemAccounting::new(index, AccountingSettlement::Result).and_then(|mut record| {
                    record.set_limit(ModelCheckLimit::ValueCheckMaxCases.as_str(), budget.get())?;
                    Ok(record)
                });
            let outcome = check_value(&request, budget, &mut exec);
            let accounting = accounting.and_then(|mut record| {
                if let Ok(ValueOutcome::MaxCases(value)) = &outcome {
                    let limit = ModelCheckLimit::ValueCheckMaxCases;
                    record.set_limit(limit.as_str(), *value)?;
                    record.mark_reached(limit.as_str())?;
                }
                Ok(record)
            });
            let report = match outcome {
                Ok(outcome) => {
                    EngineReport::Value(Box::new(ValueReport::Found(outcome, parameters, claim)))
                }
                Err(ValueRefusal::RequiresBound) => EngineReport::Refused(Refusal::RequiresBound),
                Err(ValueRefusal::Unsupported(form, reason)) => {
                    EngineReport::Value(Box::new(ValueReport::Unsupported(form, reason)))
                }
                Err(ValueRefusal::Fault(fault)) => {
                    EngineReport::Refused(Refusal::Failed(fault.catalog_code()))
                }
                Err(ValueRefusal::KernelStop(stop)) => {
                    EngineReport::Refused(Refusal::KernelStop(stop))
                }
            };
            report.with_accounting(accounting)
        },
    )
}
