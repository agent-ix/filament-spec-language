// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recompile the identity of a certificate's item from its checked subject.

use super::*;
use ix_trace_rs::implements;

#[implements("FR-245-AC-1", "FR-1051-AC-4", "FR-940-AC-76")]
#[implements("FR-245-AC-19")]
pub(super) fn recompiled_item_identity(
    item: &CertifiedItem<'_>,
    owns_clause: bool,
    source: Option<&CheckedPackage>,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
) -> Result<ItemIdentity, CheckerFault> {
    let identity = if let Some(source) = source {
        match item.clone() {
            CertifiedItem::Clause { claim } => {
                if owns_clause {
                    ItemIdentity::Clause(claim)
                } else {
                    ItemIdentity::UnlistedClause
                }
            }
            CertifiedItem::DeadlockFreedom => ItemIdentity::DeadlockFreedom,
            CertifiedItem::TimeLockFreedom => ItemIdentity::TimeLockFreedom,
            CertifiedItem::Refinement {
                refinement,
                abstract_initial,
                ..
            } => refinement.facts().requirement_occurrence().map_or(
                ItemIdentity::Other,
                |occurrence| ItemIdentity::Refinement {
                    occurrence: occurrence.clone(),
                    abstract_initial: abstract_initial.iter().cloned().collect(),
                },
            ),
            CertifiedItem::StateGraph { claim, .. } => source
                .checked()
                .state_graph_claims()
                .iter()
                .find(|own| own.name() == claim.name())
                .filter(|own| own.occurrence() == claim.occurrence())
                .and_then(|own| own.occurrence())
                .map_or(ItemIdentity::Other, |occurrence| {
                    ItemIdentity::StateGraph(occurrence.clone())
                }),
            CertifiedItem::Schedulability { claim } => source
                .checked()
                .task_sets()
                .claims()
                .iter()
                .find(|own| {
                    own.name() == claim.name()
                        && fsl_semantics::source::schedule_claim_occurrence(own)
                            == fsl_semantics::source::schedule_claim_occurrence(claim)
                })
                .and_then(fsl_semantics::source::schedule_claim_occurrence)
                .map_or(ItemIdentity::Other, ItemIdentity::Schedulability),
        }
    } else if let CertifiedItem::DeadlockFreedom = item {
        ItemIdentity::DeadlockFreedom
    } else if let CertifiedItem::TimeLockFreedom = item {
        ItemIdentity::TimeLockFreedom
    } else if let CertifiedItem::Clause { claim } = item {
        if owns_clause {
            ItemIdentity::Clause(claim.clone())
        } else {
            ItemIdentity::UnlistedClause
        }
    } else if let CertifiedItem::StateGraph { claim, .. } = item {
        package_state_graph_identity(input, claim)
    } else if let CertifiedItem::Schedulability { claim } = item {
        input
            .task_sets_for(
                &fsl_semantics::source::schedule_claim_occurrence(claim)
                    .ok_or(CheckerFault::SourceForms)?,
            )
            .into_iter()
            .flat_map(|sets| sets.claims())
            .find(|own| *own == *claim)
            .and_then(fsl_semantics::source::schedule_claim_occurrence)
            .map_or(ItemIdentity::Other, ItemIdentity::Schedulability)
    } else {
        return Err(CheckerFault::SourceForms);
    };
    Ok(identity)
}
