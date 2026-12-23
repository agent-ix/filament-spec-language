// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recompile the identity of a certificate's item from its checked subject.

use super::*;
use ix_trace_rs::implements;

/// The schedulability claim occurrence of `claim`, read under the route.
fn schedule_occurrence(
    claim: &filament_checked::model::task::CheckedScheduleClaim,
    exec: &EvalContext<'_>,
) -> Result<
    Option<filament_semantic_value::provenance::OccurrenceKey>,
    fsl_eval::simulation::ExpansionFailure,
> {
    fsl_semantics::source::schedule_claim_occurrence(claim, exec.bounds(), exec.builder())
        .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)
}

/// The recompiled identity, a checker fault, or the kernel stop that ended
/// the reading.
#[implements("FR-245-AC-1", "FR-1051-AC-4", "FR-940-AC-76")]
#[implements("FR-245-AC-19")]
pub(super) fn recompiled_item_identity(
    item: &CertifiedItem<'_>,
    owns_clause: bool,
    source: Option<&CheckedPackage>,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    exec: &EvalContext<'_>,
) -> Result<Result<ItemIdentity, CheckerFault>, fsl_eval::simulation::ExpansionFailure> {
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
            CertifiedItem::Schedulability { claim } => {
                let wanted = schedule_occurrence(claim, exec)?;
                let mut found = ItemIdentity::Other;
                for own in source.checked().task_sets().claims() {
                    if own.name() != claim.name() {
                        continue;
                    }
                    let occurrence = schedule_occurrence(own, exec)?;
                    if occurrence == wanted {
                        if let Some(occurrence) = occurrence {
                            found = ItemIdentity::Schedulability(occurrence);
                        }
                        break;
                    }
                }
                found
            }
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
        package_state_graph_identity(input, claim, exec)?
    } else if let CertifiedItem::Schedulability { claim } = item {
        let Some(occurrence) = schedule_occurrence(claim, exec)? else {
            return Ok(Err(CheckerFault::SourceForms));
        };
        let own = input
            .task_sets_for(&occurrence)
            .into_iter()
            .flat_map(|sets| sets.claims())
            .find(|own| *own == *claim);
        match own {
            Some(own) => schedule_occurrence(own, exec)?
                .map_or(ItemIdentity::Other, ItemIdentity::Schedulability),
            None => ItemIdentity::Other,
        }
    } else {
        return Ok(Err(CheckerFault::SourceForms));
    };
    Ok(Ok(identity))
}
