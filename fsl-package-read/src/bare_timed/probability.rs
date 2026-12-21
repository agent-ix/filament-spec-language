// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock constraints carried by admitted probability predicate parts.

use super::*;
use crate::bare_probability::ProbabilityReadFailure;
use crate::input_preparation::InputPreparation;
use crate::{BareClauseRefusal, ClockPathStep};
use filament_contract_model::{
    CheckedNodeOwner, ModelForm, SelectedExactDeclarationForm, SelectedExactIdentities,
    SelectedExactIdentity,
};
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
        self.node_and_kind(package, key)
            .map(|entry| entry.map(|(node, _)| node))
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn node_and_kind<'p>(
        &self,
        package: &'p BarePackage<'_>,
        key: &filament_exact::NodeKey,
    ) -> Result<
        Option<(
            &'p filament_contract_model::CheckedSemanticNodeV2,
            CheckedNodeKind,
        )>,
        ProbabilityReadFailure,
    > {
        for (index, candidate) in self.keys.keys().iter().enumerate() {
            self.work(1)?;
            let mut preparation = self.preparation.borrow_mut();
            let comparison = fsl_package_base::wire_id::compare_node_keys_native(
                key,
                candidate,
                &mut **preparation,
            )
            .map_err(crate::input_preparation::InputPreparationFailure::Graph)?;
            if comparison.is_eq() {
                return Ok(package
                    .package()
                    .resolved_graph()
                    .nodes
                    .get(index)
                    .zip(package.package().node_kinds().get(index))
                    .map(|(node, kind)| (node, *kind)));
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

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn canonical_equal(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, ProbabilityReadFailure> {
        let left = self.key(left)?;
        let right = self.key(right)?;
        let mut preparation = self.preparation.borrow_mut();
        fsl_package_base::wire_id::compare_node_keys_native(&left, &right, &mut **preparation)
            .map(|order| order.is_eq())
            .map_err(|original| {
                crate::input_preparation::InputPreparationFailure::Graph(original).into()
            })
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn text_equal(&self, left: &str, right: &str) -> Result<bool, ProbabilityReadFailure> {
        let work = (left.len() as u128)
            .checked_add(right.len() as u128)
            .and_then(|length| length.checked_add(1))
            .ok_or(crate::input_preparation::InputPreparationFailure::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::SizeOverflow,
            ))?;
        self.work(work)?;
        let equal = left == right;
        self.work(0)?;
        Ok(equal)
    }
}

impl BarePackage<'_> {
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_model_member(
        &self,
        node: &filament_contract_model::CheckedSemanticNodeV2,
        selected: &str,
        identities: &SelectedExactIdentities,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<bool, ProbabilityReadFailure> {
        let Some(CheckedNodeOwner::Model {
            identity,
            node: original,
        }) = &node.owner
        else {
            return Ok(false);
        };
        if !context.text_equal(identity, selected)? {
            return Ok(false);
        }
        for row in identities.declaration_rows() {
            context.work(1)?;
            if row.form == SelectedExactDeclarationForm::ObjectType
                && matches!(&row.exact_identity, SelectedExactIdentity::Object(_))
                && context.canonical_equal(&row.structural_node, &node.node_id)?
            {
                return Ok(context.text_equal(&row.selected_document, selected)?
                    && context.text_equal(&row.original_identity, original)?);
            }
        }
        Ok(false)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn probability_source_member(
        &self,
        node: &filament_contract_model::CheckedSemanticNodeV2,
        authority: &str,
        identity: &str,
        context: &TimedReadContext<'_, '_>,
    ) -> Result<bool, ProbabilityReadFailure> {
        let Some(CheckedNodeOwner::Source {
            authority: actual_authority,
            identity: actual_identity,
        }) = &node.owner
        else {
            return Ok(false);
        };
        if !context.text_equal(actual_authority, authority)?
            || !context.text_equal(actual_identity, identity)?
        {
            return Ok(false);
        }
        let (supply, _) = self.witness().map_err(BareClauseRefusal::Selection)?;
        for row in supply.identities.source_objects() {
            context.work(1)?;
            if context.canonical_equal(&row.structural_node, &node.node_id)?
                && context.text_equal(&row.source_authority, authority)?
            {
                for source in &self.package().lock().sources {
                    context.work(1)?;
                    if context.text_equal(&source.authority, authority)?
                        && context.text_equal(&source.identity, identity)?
                    {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
        }
        Ok(false)
    }

    /// Select one retained time binding through its admitted object/package owner.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    pub(crate) fn probability_timed_root<'a>(
        &self,
        subject: &CheckedNodeId,
        context: &TimedReadContext<'a, '_>,
    ) -> Result<Option<&'a TimedModelNodes>, ProbabilityReadFailure> {
        let subject_key = context.key(subject)?;
        let Some((node, kind)) = context.node_and_kind(self, &subject_key)? else {
            return Ok(None);
        };
        if kind == CheckedNodeKind::Model(ModelForm::ObjectType) {
            let mut selected = None;
            for root in context.roots {
                context.work(1)?;
                if context.canonical_equal(&root.model, subject)?
                    && selected.replace(root).is_some()
                {
                    return Ok(None);
                }
            }
            if selected.is_some() {
                return Ok(selected);
            }
        }
        context.work(1)?;
        let (_, identities) = self.witness().map_err(BareClauseRefusal::Selection)?;
        let Some(owner) = &node.owner else {
            return Ok(None);
        };
        match owner {
            CheckedNodeOwner::ModelRoot { identity } | CheckedNodeOwner::Model { identity, .. } => {
                let mut admitted = false;
                for selected in self.package().selected_model_packages() {
                    context.work(1)?;
                    if context.text_equal(selected, identity)? {
                        admitted = true;
                        break;
                    }
                }
                if !admitted
                    || (matches!(owner, CheckedNodeOwner::Model { .. })
                        && (kind != CheckedNodeKind::Model(ModelForm::ObjectType)
                            || !self
                                .probability_model_member(node, identity, identities, context)?))
                {
                    return Ok(None);
                }
            }
            CheckedNodeOwner::Source {
                authority,
                identity,
            } => {
                if kind != CheckedNodeKind::Model(ModelForm::ObjectType)
                    || !self.probability_source_member(node, authority, identity, context)?
                {
                    return Ok(None);
                }
            }
        }
        let mut selected = None;
        for root in context.roots {
            context.work(1)?;
            let key = context.key(&root.model)?;
            let Some((anchor, CheckedNodeKind::Model(ModelForm::ObjectType))) =
                context.node_and_kind(self, &key)?
            else {
                continue;
            };
            let matches = match owner {
                CheckedNodeOwner::ModelRoot { identity }
                | CheckedNodeOwner::Model { identity, .. } => {
                    self.probability_model_member(anchor, identity, identities, context)?
                }
                CheckedNodeOwner::Source {
                    authority,
                    identity,
                } => self.probability_source_member(anchor, authority, identity, context)?,
            };
            if matches && selected.replace(root).is_some() {
                return Ok(None);
            }
        }
        Ok(selected)
    }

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
        let root = self
            .probability_timed_root(subject, context)?
            .ok_or_else(pending)?;
        let mut selected = None;
        for entry in &root.constraints {
            context.work(1)?;
            if context.canonical_equal(&entry.metadata.node_id, constraint)? {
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
        if !context.canonical_equal(owner, over)? || !slots.is_empty() {
            return Err(pending());
        }
        let mut clock = None;
        for (index, entry) in root.clock_places.iter().enumerate() {
            context.work(1)?;
            if !context.canonical_equal(&entry.metadata.node_id, place)?
                || !context.canonical_equal(&entry.model, &root.model)?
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
        let (bounds, storage) = {
            let preparation = context.preparation.borrow();
            (preparation.bounds(), preparation.storage_owner())
        };
        let bound = package_rational(&checked.bound, bounds, storage)
            .map_err(crate::bare_probability::preparation_stop)?
            .ok_or_else(pending)?;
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
            bound,
            context.key(constraint)?,
            None,
        ))
    }
}
