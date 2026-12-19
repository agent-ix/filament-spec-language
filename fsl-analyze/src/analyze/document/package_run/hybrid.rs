// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package-route selection of a hybrid claim, separate from ordinary worlds.

use fsl_package::{HybridReadError, PackageHybridReader, SelectedHybrid, SelectedHybridReadError};
use fsl_package_base::wire_id::WireGraph;
use ix_trace_rs::implements;

use super::*;
use crate::analyze::{hybrid_item, HybridItem};

pub(super) fn names_hybrid(
    reader: &PackageHybridReader<'_>,
    budget: &mut filament_contract_model::NativeJoinBudget,
    cancel: &Cancel,
    name: &str,
) -> Result<bool, PackageRunError> {
    let native = &mut preparation(budget, cancel);
    match reader.names_hybrid(name, native) {
        Ok(found) => Ok(found),
        Err(SelectedHybridReadError::Preparation(original)) => Err(input_refusal(
            PendingPackageForm::Preparation(Box::new(original)),
        )),
        Err(SelectedHybridReadError::Read(_)) => Ok(false),
    }
}

#[implements("FR-447-AC-20", "FR-447-AC-21")]
pub(super) fn select(
    reader: &PackageHybridReader<'_>,
    budget: &mut filament_contract_model::NativeJoinBudget,
    cancel: &Cancel,
    selection: &ItemSelection,
) -> Result<Option<Result<Box<SelectedHybrid>, HybridReadError>>, PackageRunError> {
    let Some(name) = selection.claim.as_deref() else {
        return Ok(None);
    };
    match reader.select(name, &mut preparation(budget, cancel)) {
        Ok(selected) => Ok(selected.map(|selected| Ok(Box::new(selected)))),
        Err(SelectedHybridReadError::Preparation(original)) => Err(input_refusal(
            PendingPackageForm::Preparation(Box::new(original)),
        )),
        Err(SelectedHybridReadError::Read(HybridReadError::OccurrenceCount(failure))) => {
            Err(PackageRunError::HybridOccurrenceCount(failure))
        }
        Err(SelectedHybridReadError::Read(failure)) => Ok(Some(Err(failure))),
    }
}

fn preparation<'a>(
    budget: &'a mut filament_contract_model::NativeJoinBudget,
    cancel: &'a Cancel,
) -> fsl_package::input_preparation::InputPreparation<'a> {
    fsl_package::input_preparation::InputPreparation::new(
        Some(budget),
        cancel,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "hybrid-claim-selection",
        },
    )
}

pub(super) fn unsupported(
    index: RequestIndex,
    name: &str,
    failure: HybridReadError,
) -> ResolvedItem {
    let (form, node) = match failure {
        HybridReadError::Callable { node } => ("hybrid-call", node),
        HybridReadError::CaptureTypeNotCarried { claim, .. } => ("hybrid-capture-type", claim),
        _ => {
            return ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: false,
                record: Box::new(TerminalRecord::disposition_failed(
                    index,
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                )),
            }
        }
    };
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_unsupported(
            index,
            CatalogCode::new("unsupported_construct", "not-yet-implemented"),
            Map::from_iter([
                ("form".to_owned(), json!(form)),
                (
                    "node".to_owned(),
                    json!(fsl_package_base::wire_id::structural_id(&node)),
                ),
            ]),
        )),
    }
}

pub(super) fn resolve(
    reads: &ClaimReads<'_, '_>,
    index: RequestIndex,
    name: &str,
    selected: &SelectedHybrid,
    selection: &ItemSelection,
) -> Result<Resolution<()>, PackageRunError> {
    let family = DeclarationFamily::TemporalTrace;
    let kind = match selection
        .kind
        .as_deref()
        .map(capability_from_wire)
        .transpose()
    {
        Ok(kind) => kind.unwrap_or(Capability::TemporalSatisfaction),
        Err(_) => {
            return Ok(Resolution::Settled(invalid_kind(
                index,
                Some(name),
                "unknown-kind",
            )))
        }
    };
    if kind != Capability::TemporalSatisfaction {
        return Ok(Resolution::Settled(super::super::inapplicable_kind(
            index,
            Some(name),
            kind,
            Some(family),
        )));
    }
    let named = selection.backend.as_deref().map(BackendId::new);
    let backend_options = selection.options.clone().unwrap_or_default();
    if let Some(refused) = unknown_option(
        index,
        Some(name),
        reads.registry,
        named.as_ref(),
        selection.options.as_ref().unwrap_or(&backend_options),
        selection.prove_pointer_index,
    ) {
        return Ok(Resolution::Settled(refused));
    }
    let limits = match selection
        .hybrid
        .as_ref()
        .map(fsl_replay::SolverBudget::read_hybrid)
        .transpose()
    {
        Ok(limits) => limits.unwrap_or_default(),
        Err(_) => {
            return Ok(Resolution::Settled(super::super::invalid_member_cause(
                index,
                name,
                "hybrid",
                "invalid-value",
            )))
        }
    };
    let own_subject = reads.own_subject(index, selection)?;
    let extent = match selected.claim().horizon {
        Some(_) => ExtentClassification::Bounded,
        None => ExtentClassification::Unbounded {
            finite_bound_available: false,
        },
    };
    let candidates = reads.registry.candidates_for_temporal_dynamics(
        kind,
        named.as_ref(),
        &Default::default(),
        &Default::default(),
        true,
    );
    let candidates =
        reads
            .registry
            .restrict_to_options_and_timing(candidates, &backend_options, false);
    let unrouted = ItemSelection {
        hybrid: None,
        ..selection.clone()
    }
    .unrouted_routing_options(true, false)
        || reads_no_clocks(selection)
        || selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.limits)
            .is_some_and(|limits| limits.sets_protocol_limits())
        || !own_subject.same_model(reads.subject);
    Ok(Resolution::Claim(
        Box::new(ResolvedClaim {
            item: ClaimItem {
                request_index: index,
                claim: selected.occurrence().clone(),
                kind,
                extent,
                backend: named,
                candidates: candidate_list(&candidates),
                options: options(selection, backend_options.clone()),
                form: Some(ItemForm::Hybrid(HybridItem {
                    limits,
                    options: backend_options,
                    proof_bounds: Vec::new(),
                })),
            },
            claim_name: name.to_owned(),
            candidates,
            subject: own_subject,
            unrouted,
        }),
        (),
    ))
}

#[allow(
    clippy::too_many_arguments,
    reason = "The item borrows the original package, graph, and native budget."
)]
pub(super) fn item<'a>(
    selected: &'a SelectedHybrid,
    package_bytes: &'a [u8],
    wire: &'a WireGraph,
    supply: fsl_replay::HandoffSupply<'a>,
    native_budget: &'a std::sync::Mutex<filament_contract_model::NativeJoinBudget>,
    negotiated: &'a NegotiatedItem,
    engines: &Engines,
    limits: AnalyzeLimits,
) -> Result<AnalyzeItem<'a>, PackageRunError> {
    let item = &negotiated.item;
    let Some(ItemForm::Hybrid(form)) = &item.form else {
        return Err(AnalyzeDocumentError::Fault.into());
    };
    let mut built = hybrid_item::package_item(
        selected,
        package_bytes,
        wire,
        supply,
        native_budget,
        item.request_index,
        form,
        limits.engines.hybrid_replay_steps(),
        limits.deadline,
        engines.options().provider_limits,
        engines.manifest_wire(),
        item.candidates
            .iter()
            .map(|candidate| candidate.id().clone())
            .collect(),
    );
    built.claim = Some(item.claim.clone());
    built.mode = match item.extent {
        ExtentClassification::Bounded => fsl_route::Mode::Bounded,
        ExtentClassification::Unbounded { .. } => fsl_route::Mode::Unbounded,
    };
    Ok(built.required(item.options.required).disposed(
        negotiated.disposition.clone(),
        negotiated.diagnostic.clone(),
    ))
}
