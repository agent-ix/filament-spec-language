// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project the declared clauses attached to covered refinement transitions.

use std::cell::RefCell;

use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2,
    CheckedSourceRegion, ClaimNameRow, NativeJoinLocus, StateForm,
};
use filament_exact::NodeKey;
use fsl_semantics::model::state::StateModel;

use super::{BarePackage, BareWalker, ImportedClauseFailure, SlotAdmission};
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::reader_protocol_projection::{
    native_input_room, preparation::caller::with_input, LookupPreparation,
};
use crate::wire_id::WireGraph;

impl BarePackage<'_> {
    #[ix_trace_rs::implements("FR-630-AC-13", "FR-940-AC-67")]
    pub(crate) fn validate_transition_clauses(
        &self,
        rows: &[(&CheckedSemanticNodeV2, &ClaimNameRow)],
        graph: &WireGraph,
        world: &crate::BareWorld,
        model: &StateModel,
        locus: NativeJoinLocus,
        budget: &mut InputPreparation<'_>,
    ) -> Result<(), ImportedClauseFailure> {
        if rows.is_empty() {
            return Ok(());
        }
        budget.work(0)?;
        if !world.belongs_to(self) || !graph.belongs_to(self.package()) {
            return Err(super::fault("transition-clause-preparation-belongs-to-package").into());
        }
        let (_, identities) = self.witness()?;
        let sites = state_claim_sites(self.package(), locus, budget)?;
        let mut ranks = Vec::new();
        for &(node, _) in rows {
            let rank = state_claim_rank(&sites, &node.node_id, budget)?;
            native_input_room(&mut ranks, budget)?;
            ranks.push(rank);
        }
        let context = RefCell::new(budget);
        let lookup = LookupPreparation::new(&context);
        let walker = BareWalker::new_with_retained_graph(
            self.package(),
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            graph,
            &lookup,
        )?
        .with_populations_prepared(self)?
        .with_process_model(model);
        let result = with_input(&context, locus, |caller| {
            let admission = SlotAdmission::Provision(caller);
            for (&(node, row), index) in rows.iter().zip(ranks) {
                caller.work(1).map_err(|_| caller.stopped())?;
                let key = caller
                    .key(graph, &node.node_id)
                    .map_err(|_| caller.stopped())?;
                let result = self.project_state_clause_node_using(
                    node,
                    &key,
                    &row.name,
                    graph,
                    &admission,
                    crate::reader_protocol_projection::ReaderProvision::bounds(caller),
                    crate::reader_protocol_projection::ReaderProvision::storage_budget(caller),
                    Some((&row.occurrence, index)),
                    || {
                        Ok(|root: &NodeKey, keys: &[NodeKey], owner| {
                            admission.map_projection_result(
                                walker.project_term_with(root, keys, 0, owner, caller),
                            )
                        })
                    },
                    |projection, root, _| {
                        if projection.has_unrepresented_types_with(world.types(), caller)? {
                            return Err(admission
                                .missing_type(self.package().name(), admission.key_copy(root)?)?);
                        }
                        Ok(())
                    },
                );
                result.map_err(|error| admission.error(error))?;
            }
            Ok(())
        });
        if let Some(stop) = context.borrow().first_stop() {
            return Err(stop.into());
        }
        if let Some(failure) = lookup.take_failure() {
            return Err(failure.into());
        }
        result.map_err(super::imported::prepared_projection_failure)
    }
}

type StateClaimSite<'a> = (&'a CheckedNodeId, &'a CheckedSourceRegion);

/// Retain the source-map rows that contribute to the existing state-clause
/// declaration rank, once for all the selected attachments.
fn state_claim_sites<'a>(
    admitted: &'a CheckedPackageV2,
    locus: NativeJoinLocus,
    budget: &mut InputPreparation<'_>,
) -> Result<Vec<StateClaimSite<'a>>, ImportedClauseFailure> {
    let mut sites = Vec::new();
    for entry in admitted.source_map() {
        budget.work(1)?;
        if entry.role != CheckedOccurrenceRole::Claim
            || admitted
                .node_kind_with_budget(&entry.node_id, budget, locus)
                .map_err(InputPreparationFailure::from)?
                != Some(CheckedNodeKind::State(StateForm::StateClause))
        {
            continue;
        }
        if let Some(region) = entry.regions.first() {
            native_input_room(&mut sites, budget)?;
            sites.push((&entry.node_id, region));
        }
    }
    Ok(sites)
}

fn state_claim_rank(
    sites: &[StateClaimSite<'_>],
    id: &CheckedNodeId,
    budget: &mut InputPreparation<'_>,
) -> Result<usize, ImportedClauseFailure> {
    // Preserve the ordinary location reader's earliest-region tie rule,
    // followed by the count of earlier claim regions in that same source.
    let mut own: Option<&CheckedSourceRegion> = None;
    for &(candidate, region) in sites {
        budget.work(1)?;
        let order = crate::wire_id::compare_node_ids_native(candidate, id, budget)
            .map_err(InputPreparationFailure::from)?;
        if order.is_eq() && own.is_none_or(|previous| region.start < previous.start) {
            own = Some(region);
        }
    }
    let Some(own) = own else {
        return Err(super::fault("transition-clause-has-a-source-claim").into());
    };
    let mut rank = 0;
    for &(_, region) in sites {
        budget.work(
            1 + region
                .source
                .authority
                .len()
                .min(own.source.authority.len()) as u128
                + region.source.identity.len().min(own.source.identity.len()) as u128,
        )?;
        if region.source == own.source && region.start < own.start {
            rank += 1;
        }
    }
    Ok(rank)
}
