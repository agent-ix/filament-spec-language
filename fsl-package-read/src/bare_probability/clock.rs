// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted probability predicate parts, without source body reconstruction.

use super::*;
use crate::bare_timed::probability::TimedReadContext;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_contract_model::CheckedTerm;
use fsl_semantics::check::package_clocked_probabilistic_predicate;

impl BarePackage<'_> {
    #[implements("FR-940-AC-39")]
    pub(super) fn probability_predicate(
        &self,
        claim: &OccurrenceKey,
        predicate: &NodeKey,
        declaration_index: usize,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<CheckedPredicate, ProbabilityReadFailure> {
        context.work(1)?;
        let (_, read, _) =
            self.probability_claim_read_in(claim, ProbabilityRoute::Timed(context))?;
        let pending = || {
            ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
                fact: "probabilistic-clock-predicate",
                node: read.node.clone(),
            })
        };
        let node = context.node(self, predicate)?.ok_or_else(pending)?;
        if self.package().node_kind(&node.node_id)
            != Some(CheckedNodeKind::Expression(ExpressionForm::ClockPredicate))
        {
            let projected = self.project_probability_predicate_at_in(
                claim,
                predicate,
                declaration_index,
                ProbabilityRoute::Timed(context),
            )?;
            return Ok(package_probabilistic_predicate(
                claim.clone(),
                predicate.clone(),
                projected.projection().frame_slots(),
            ));
        }
        let over = read.over.as_ref().ok_or_else(pending)?;
        let Some(CheckedTerm::Aggregate { members, .. }) = group_member(&node.body, "parts") else {
            return Err(pending());
        };
        let mut parts = Vec::with_capacity(members.len());
        let mut slots = 0;
        for part in members {
            context.work(1)?;
            context.storage::<(
                Option<CheckedPredicate>,
                Vec<fsl_semantics::source::ConstraintEntry>,
            )>()?;
            let CheckedTerm::Aggregate { members, .. } = part else {
                return Err(pending());
            };
            let Some(CheckedTerm::Reference { target }) = group_member(part, "predicate") else {
                return Err(pending());
            };
            let data_node = context.key(target)?;
            let data = self.project_probability_predicate_at_in(
                claim,
                &data_node,
                declaration_index,
                ProbabilityRoute::Timed(context),
            )?;
            let frame_slots = data.projection().frame_slots();
            slots = slots.max(frame_slots);
            let mut constraints = Vec::with_capacity(members.len().saturating_sub(1));
            for term in members.iter().skip(1) {
                context.work(1)?;
                let CheckedTerm::Reference { target } = term else {
                    return Err(pending());
                };
                constraints.push(self.probability_clock_constraint(
                    &read.subject,
                    over,
                    target,
                    context,
                )?);
            }
            parts.push((
                Some(package_probabilistic_predicate(
                    claim.clone(),
                    data_node,
                    frame_slots,
                )),
                constraints,
            ));
        }
        Ok(package_clocked_probabilistic_predicate(slots, parts))
    }
}
