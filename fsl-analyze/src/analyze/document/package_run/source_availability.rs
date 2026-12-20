// SPDX-License-Identifier: AGPL-3.0-or-later
//! Item-local settlements from the original source-model availability read.

use ix_trace_rs::implements;

use super::*;

#[implements("FR-940-AC-77", "FR-940-AC-67")]
fn record(
    input: &PackageModelInput<'_>,
    claim: &super::super::ResolvedClaim,
    exec: &EvalContext<'_>,
) -> Result<Option<TerminalRecord>, fsl_eval::simulation::model::PendingPackageForm> {
    let Some((model, failure)) = input.source_model_refusal_for_occurrence(
        &claim.item.claim,
        exec.bounds(),
        exec.builder(),
    )?
    else {
        return Ok(None);
    };
    Ok(Some(refusal(claim.item.request_index, model, failure)))
}

pub(super) fn refusal(
    index: RequestIndex,
    model: &str,
    failure: &fsl_package::SourceModelFault,
) -> TerminalRecord {
    let detail = serde_json::Map::from_iter([
        ("model".to_owned(), json!(model)),
        ("source_node".to_owned(), json!(failure.node())),
        ("message".to_owned(), json!(failure.to_string())),
    ]);
    match failure.operation_effect_cause() {
        Some(cause) => TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_package", cause),
            detail,
        ),
        None => TerminalRecord::disposition_unsupported(
            index,
            CatalogCode::new("unsupported_construct", "not-yet-implemented"),
            detail,
        ),
    }
}

#[implements("FR-940-AC-77", "FR-940-AC-67")]
pub(super) fn settle(
    resolved: Vec<ResolvedItem>,
    routes: &BTreeMap<RequestIndex, Route<'_>>,
    input: Option<&PackageModelInput<'_>>,
    inputs: &BTreeMap<RequestIndex, &PackageModelInput<'_>>,
    exec: &EvalContext<'_>,
) -> Result<Vec<ResolvedItem>, fsl_eval::simulation::model::PendingPackageForm> {
    let settlement = |claim: &super::super::ResolvedClaim| {
        if matches!(routes.get(&claim.item.request_index), Some(Route::Value(_)))
            || matches!(&claim.item.form, Some(ItemForm::Hybrid(_)))
        {
            return Ok(None);
        }
        let Some(input) = inputs.get(&claim.item.request_index).copied().or(input) else {
            return Ok(None);
        };
        record(input, claim, exec)
    };
    resolved
        .into_iter()
        .map(|item| {
            Ok(match item {
                ResolvedItem::Claim(claim) => match settlement(&claim)? {
                    Some(record) => ResolvedItem::SettledClaim {
                        claim,
                        record: Box::new(record),
                    },
                    None => ResolvedItem::Claim(claim),
                },
                ResolvedItem::Composition(mut composition) => {
                    if composition.settled.is_none() {
                        composition.settled = settlement(&composition.claim)?.map(Box::new);
                    }
                    ResolvedItem::Composition(composition)
                }
                other => other,
            })
        })
        .collect()
}
