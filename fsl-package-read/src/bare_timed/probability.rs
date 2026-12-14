// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock constraints carried by admitted probability predicate parts.

use super::*;
use crate::bare_probability::ProbabilityReadFailure;
use crate::input_preparation::InputPreparation;
use crate::{BareClauseRefusal, ClockPathStep};
use std::cell::RefCell;

/// A short read of the retained timed projection on its original context.
pub(crate) struct TimedReadContext<'a, 'b> {
    pub(crate) roots: &'a [TimedModelNodes],
    pub(crate) keys: &'a fsl_package_base::wire_id::WireGraph,
    pub(crate) preparation: RefCell<&'a mut InputPreparation<'b>>,
}

impl TimedReadContext<'_, '_> {
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn node<'p>(
        &self,
        package: &'p BarePackage<'_>,
        key: &filament_exact::NodeKey,
    ) -> Result<Option<&'p filament_contract_model::CheckedSemanticNodeV2>, ProbabilityReadFailure>
    {
        for (index, candidate) in self.keys.keys().iter().enumerate() {
            self.work(1)?;
            let mut preparation = self.preparation.borrow_mut();
            let comparison = fsl_package_base::wire_id::admit_node_key_comparisons_with(
                key,
                1,
                &mut **preparation,
            )
            .and_then(|_| {
                fsl_package_base::wire_id::admit_node_key_comparisons_with(
                    candidate,
                    1,
                    &mut **preparation,
                )
            });
            if let Err(original) = comparison {
                return Err(preparation
                    .first_stop()
                    .map(crate::input_preparation::InputPreparationFailure::Stop)
                    .unwrap_or(crate::input_preparation::InputPreparationFailure::Codec(
                        original,
                    ))
                    .into());
            }
            if candidate == key {
                return Ok(package.package().resolved_graph().nodes.get(index));
            }
        }
        Ok(None)
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn key(
        &self,
        id: &CheckedNodeId,
    ) -> Result<filament_exact::NodeKey, ProbabilityReadFailure> {
        let mut preparation = self.preparation.borrow_mut();
        self.keys
            .try_key_native(id, &mut **preparation)
            .map_err(|original| {
                crate::input_preparation::InputPreparationFailure::Graph(original).into()
            })
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn work(&self, amount: u128) -> Result<(), ProbabilityReadFailure> {
        self.preparation
            .borrow_mut()
            .work(amount)
            .map_err(|original| {
                crate::input_preparation::InputPreparationFailure::Stop(original).into()
            })
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn storage<T>(&self) -> Result<(), ProbabilityReadFailure> {
        let mut preparation = self.preparation.borrow_mut();
        preparation
            .storage(1, std::mem::size_of::<T>() as u128)
            .map_err(|original| {
                crate::input_preparation::InputPreparationFailure::Stop(original).into()
            })
    }
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn equal(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, ProbabilityReadFailure> {
        let mut preparation = self.preparation.borrow_mut();
        fsl_package_base::wire_id::compare_node_ids_native(left, right, &mut **preparation)
            .map(|order| order == std::cmp::Ordering::Equal)
            .map_err(|original| {
                crate::input_preparation::InputPreparationFailure::Graph(original).into()
            })
    }
}

impl BarePackage<'_> {
    /// Resolve through the selected model's original declared ClockId table.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn probability_clock_constraint(
        &self,
        subject: &CheckedNodeId,
        over: &CheckedNodeId,
        constraint: &CheckedNodeId,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<fsl_semantics::source::ConstraintEntry, ProbabilityReadFailure> {
        let pending = || {
            ProbabilityReadFailure::Form(BareClauseRefusal::Pending {
                fact: "probabilistic-clock-predicate",
                node: constraint.clone(),
            })
        };
        let mut selected = None;
        for root in context.roots {
            if context.equal(&root.model, subject)? {
                if selected.replace(root).is_some() {
                    return Err(pending());
                }
            }
        }
        let root = selected.ok_or_else(pending)?;
        let mut selected = None;
        for entry in &root.constraints {
            if context.equal(&entry.metadata.node_id, constraint)? {
                selected = Some(entry);
                break;
            }
        }
        let checked = selected.ok_or_else(pending)?;
        let CheckedConstraintTarget::Place {
            place,
            owner,
            slots,
        } = &checked.target
        else {
            return Err(pending());
        };
        context.work(1)?;
        if !context.equal(owner, over)? || !slots.is_empty() {
            return Err(pending());
        }
        let mut clock = None;
        for (index, entry) in root.clock_places.iter().enumerate() {
            if !context.equal(&entry.metadata.node_id, place)?
                || !context.equal(&entry.model, subject)?
            {
                continue;
            }
            let mut collection = false;
            for step in &entry.path {
                context.work(1)?;
                if matches!(step, ClockPathStep::Slot { .. }) {
                    collection = true;
                    break;
                }
            }
            if !collection {
                clock = Some(index);
                break;
            }
        }
        let clock = clock.ok_or_else(pending)?;
        context.work(checked.bound.len() as u128 + 1)?;
        context.storage::<fsl_semantics::source::ConstraintEntry>()?;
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
            context.key(constraint)?,
            None,
        ))
    }
}
