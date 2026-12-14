// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock constraints carried by admitted probability predicate parts.

use super::*;
use crate::ClockPathStep;
use crate::BareClauseRefusal;

impl BarePackage<'_> {
    /// Resolve a claim constraint through the selected model's carried
    /// clock-place table, whose order is the provider's original ClockId order.
    #[implements("FR-940-AC-39")]
    pub(crate) fn probability_clock_constraint(
        &self,
        subject: &CheckedNodeId,
        over: &CheckedNodeId,
        constraint: &CheckedNodeId,
    ) -> Result<fsl_semantics::source::ConstraintEntry, BareClauseRefusal> {
        let pending = || BareClauseRefusal::Pending {
            fact: "probabilistic-clock-predicate",
            node: constraint.clone(),
        };
        let roots = TimedModelNodes::from_admitted(self.package()).map_err(|_| pending())?;
        let mut roots = roots.iter().filter(|root| &root.model == subject);
        let root = roots.next().ok_or_else(pending)?;
        if roots.next().is_some() {
            return Err(pending());
        }
        let checked = root
            .constraints
            .iter()
            .find(|entry| &entry.metadata.node_id == constraint)
            .ok_or_else(pending)?;
        let CheckedConstraintTarget::Place {
            place,
            owner,
            slots,
        } = &checked.target
        else {
            return Err(pending());
        };
        if owner != over || !slots.is_empty() {
            return Err(pending());
        }
        let clock = root
            .clock_places
            .iter()
            .position(|entry| {
                &entry.metadata.node_id == place
                    && &entry.model == subject
                    && !entry
                        .path
                        .iter()
                        .any(|step| matches!(step, ClockPathStep::Slot { .. }))
            })
            .ok_or_else(pending)?;
        let op = match checked.comparison {
            ClockComparison::Lt => ClockOp::Less,
            ClockComparison::Le => ClockOp::LessOrEqual,
            ClockComparison::Eq => ClockOp::Equal,
            ClockComparison::Ge => ClockOp::GreaterOrEqual,
            ClockComparison::Gt => ClockOp::Greater,
        };
        Ok(package_constraint(
            ClockId::from_index(clock),
            Vec::new(),
            Vec::new(),
            None,
            op,
            package_rational(&checked.bound).ok_or_else(pending)?,
            self.node_key(constraint).ok_or_else(pending)?,
            None,
        ))
    }
}
