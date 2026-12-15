// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-context lookup of an occurrence-local task conversion refusal.
use super::*;
use ix_trace_rs::{implements, string_edge};

#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub(super) fn refusal<'input>(
    input: Option<&'input PackageModelInput<'_>>,
    reference_budget: &std::sync::Mutex<filament_contract_model::NativeJoinBudget>,
    declaration: &CheckedNodeId,
    ordinal: u64,
    cancel: &Cancel,
) -> Result<Option<&'input fsl_package::TaskInputRefusal>, PackageRunError> {
    let Some(input) = input else { return Ok(None) };
    let mut original = reference_budget
        .lock()
        .map_err(|_| PackageRunError::Document(Box::new(AnalyzeDocumentError::Fault)))?;
    let mut context = fsl_package::input_preparation::InputPreparation::new(
        Some(&mut original),
        cancel,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "task-product-local-refusal",
        },
    );
    context
        .work(1)
        .map_err(|stop| input_refusal(PendingPackageForm::Preparation(Box::new(stop.into()))))?;
    let faults = if input
        .task_source_unavailable(declaration, ordinal, &mut context)
        .map_err(input_refusal)?
    {
        &[][..]
    } else {
        input.task_input_refusals()
    };
    for ((node, held_ordinal), failure) in faults {
        context.work(1).map_err(|stop| {
            input_refusal(PendingPackageForm::Preparation(Box::new(stop.into())))
        })?;
        if *held_ordinal == ordinal
            && fsl_package_base::wire_id::compare_node_ids_native(node, declaration, &mut context)
                .map_err(|error| {
                    input_refusal(PendingPackageForm::Preparation(Box::new(error.into())))
                })?
                .is_eq()
        {
            return Ok(Some(failure));
        }
    }
    Ok(None)
}

/// Borrow the already funded original task premises for the selected backend.
#[implements("FR-940-AC-67", "FR-940-AC-76")]
#[string_edge]
pub(super) fn selection<'input>(
    input: Option<&'input PackageModelInput<'_>>,
    reference_budget: &std::sync::Mutex<filament_contract_model::NativeJoinBudget>,
    declaration: &CheckedNodeId,
    ordinal: u64,
    backend: Option<&str>,
    cancel: &Cancel,
) -> Result<Option<fsl_eval::simulation::model::TaskProductSelection<'input>>, PackageRunError> {
    if backend != Some(crate::zone_check::manifest::BACKEND_ID) {
        return Ok(None);
    }
    let Some(input) = input else { return Ok(None) };
    let mut original = reference_budget
        .lock()
        .map_err(|_| PackageRunError::Document(Box::new(AnalyzeDocumentError::Fault)))?;
    input
        .prepare_task_selection(declaration, ordinal, &mut original, cancel)
        .map_err(|failure| input_refusal(PendingPackageForm::Preparation(Box::new(failure))))
}

/// Settle only the selected occurrence's retained conversion refusal.
#[implements("FR-940-AC-76")]
pub(super) fn conversion_refusal(
    index: RequestIndex,
    name: &str,
    failure: &fsl_package::TaskInputRefusal,
) -> ResolvedItem {
    let mut detail = serde_json::Map::new();
    detail.insert("message".to_owned(), json!(failure.to_string()));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
            detail,
        )),
    }
}
