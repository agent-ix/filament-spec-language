// SPDX-License-Identifier: AGPL-3.0-or-later
//! S3 model assembly over retained model selections.

use std::collections::BTreeMap;

use filament_exact::{Bounds, NodeKey, Stop, StorageBudget};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use crate::model::observation::{observation_admission, AdmissionFailure};
use fsl_semantics_model::model::state::{ModelDeclarationTable, StateModel, StateTypes};

use super::exact_ops::Exact;
use super::{AssemblyRefusal, ModelTimeSource, TimedModelDraft};

/// Why [`StateModelAssembly::read_state_object_types`] stopped.
#[derive(Debug)]
pub enum StateObjectTypesFailure {
    /// A retained owner's original allowance was exhausted at its first
    /// unpaid charge, or the model retains no owner to charge.
    Admission(AdmissionFailure),
    /// Assembly refused a declaration or a model type is left without
    /// checked attributes.
    Assembly(AssemblyRefusal),
    /// The caller's bounds or storage stopped the read; the stop is the
    /// observed cause, not a finding about the model.
    Stopped(Stop),
}

impl From<Stop> for StateObjectTypesFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<crate::model::accounting::NormalizationVisitFailure> for StateObjectTypesFailure {
    fn from(failure: crate::model::accounting::NormalizationVisitFailure) -> Self {
        use crate::model::accounting::NormalizationVisitFailure;
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::Admission(AdmissionFailure::Refused(
                Box::new(crate::model::observation::normalization_limit_record(&limit)),
            )),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// S3 operations that assemble checked types from an admitted model. Every
/// read runs under the caller's `bounds` (which carry its cancellation) and
/// retains under its `storage`.
pub trait StateModelAssembly {
    /// Number of native object and composite declarations read by the selected
    /// dense passes, counting a repeated source again for its repeated pass.
    fn dense_data_declaration_count(
        &self,
        sources: &[ModelTimeSource],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<usize, StateObjectTypesFailure>;

    /// Restore dense model data declarations from retained admitted views.
    fn read_dense_data_types(
        &mut self,
        sources: &[ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure>;

    /// Supply retained lifecycle types and missing ordinary object data.
    fn read_state_object_types(
        &mut self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure>;

    /// Refuse selected object types that lack checked attributes.
    fn require_object_attributes(&self) -> Result<(), StateObjectTypesFailure>;

    /// Reconstruct the dense timed model selected by an admitted object node.
    ///
    /// # Errors
    ///
    /// The kernel stop of reading the model under `bounds` and `storage`.
    fn direct_dense_model(
        &self,
        node: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<TimedModelDraft>, Stop>;

    /// Assemble the operation table for the retained model selections.
    fn operation_table(
        &self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::operation::OperationTable, AssemblyRefusal>;
}

impl StateModelAssembly for StateModel {
    #[implements("FR-940-AC-67", "FR-940-AC-78")]
    fn dense_data_declaration_count(
        &self,
        sources: &[ModelTimeSource],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<usize, StateObjectTypesFailure> {
        let exact = Exact::new(bounds, storage);
        sources.iter().try_fold(0usize, |total, source| {
            let view = dense_source_view(self, source, exact)?;
            total
                .checked_add(dense_declaration_count(view))
                .ok_or_else(|| {
                    StateObjectTypesFailure::Admission(observation_admission(
                        "dense-data-declaration-count-overflow",
                    ))
                })
        })
    }

    /// Restore the complete data declarations of dense models from this
    /// model's existing admitted views. Each source has already been joined
    /// to its actual selected object node and source declaration region.
    /// Clock places remain outside the data environment. No model is
    /// re-normalized and the admitted views and their allowances are retained.
    #[implements("FR-940-AC-67", "FR-940-AC-78")]
    fn read_dense_data_types(
        &mut self,
        sources: &[crate::check::ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure> {
        use crate::model::accounting::NormalizationStage;
        let exact = Exact::new(bounds, storage);
        let mut read: Option<TypeEnvironment> = None;
        for source in sources {
            let types = read.as_ref().unwrap_or(&*self.types);
            let view = dense_source_view(self, source, exact)?;
            let owner = self
                .normalized_models
                .as_ref()
                .and_then(|owners| {
                    owners
                        .iter()
                        .find(|owner| !owner.source && std::ptr::eq(owner.view(), view))
                })
                .ok_or_else(|| {
                    StateObjectTypesFailure::Admission(observation_admission(
                        "dense-data-types-need-retained-owners",
                    ))
                })?;
            owner
                .charge_reference_work(
                    NormalizationStage::NormalizeDeclaration,
                    u64::try_from(dense_declaration_count(view)).unwrap_or(u64::MAX)
                        .saturating_add(original_union_key_work(types)),
                )?;
            let environment = filament_semantic_value::declaration::TypeEnvironmentLimits {
                ancestor_steps: owner.normalization_limits().ancestor_steps,
            };
            let next = crate::check::dense_model_data_environment(
                view,
                source.span,
                types,
                units,
                environment,
                bounds,
                storage,
            )
            .map_err(StateObjectTypesFailure::Assembly)?;
            read = Some(next);
        }
        if let Some(types) = read {
            self.types = StateTypes::Owned(Box::new(types));
        }
        self.observation_facts.take();
        Ok(&self.types)
    }

    /// Supply lifecycle and missing ordinary object types from this model's
    /// retained normalization owners beside the types it holds, as S3's
    /// assembly declares them. A package world projected from Contract IR
    /// declares object types only, so a snapshot naming a lifecycle or
    /// process would otherwise fault. No model is re-normalized. Each owner
    /// pays one work unit per declaration to its original meter (ceiling,
    /// counter and cancellation), and type admission runs under that owner's
    /// `ancestor_steps` and under `bounds`; no allowance is granted here.
    ///
    /// # Errors
    ///
    /// [`StateObjectTypesFailure::Admission`] when an owner's allowance is
    /// exhausted at its first unpaid charge or the model retains no owners;
    /// [`StateObjectTypesFailure::Assembly`] when assembly cannot type a
    /// member, `bounds` stop it, or a model type is left without attributes.
    #[implements("FR-940-AC-66", "FR-940-AC-67", "FR-940-AC-77")]
    fn read_state_object_types(
        &mut self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure> {
        use crate::model::accounting::NormalizationStage;
        let owners = self.normalized_models.clone().ok_or_else(|| {
            StateObjectTypesFailure::Admission(observation_admission(
                "state-object-types-need-retained-owners",
            ))
        })?;
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut read: Option<TypeEnvironment> = None;
        for owner in owners.iter().filter(|owner| !owner.source) {
            let types = read.as_ref().unwrap_or(&*self.types);
            let selected = self.state_object_declarations(owner.view());
            let declarations = selected.len();
            if declarations == 0 {
                continue;
            }
            owner
                .charge_reference_work(
                    NormalizationStage::NormalizeDeclaration,
                    u64::try_from(declarations).unwrap_or(u64::MAX)
                        .saturating_add(original_union_key_work(types)),
                )?;
            let environment = filament_semantic_value::declaration::TypeEnvironmentLimits {
                ancestor_steps: owner.normalization_limits().ancestor_steps,
            };
            let next = crate::check::state_object_environment(
                owner.view(),
                span,
                types,
                &selected,
                units,
                environment,
                bounds,
                storage,
            )
            .map_err(StateObjectTypesFailure::Assembly)?;
            read = Some(next);
        }
        if let Some(types) = read {
            self.types = StateTypes::Owned(Box::new(types));
        }
        self.observation_facts.take();
        Ok(&self.types)
    }

    /// Refuse, at its original declaration, an object type of a selected
    /// domain package that has no checked attributes: the snapshot admission
    /// of a value-invariant run would otherwise find it and fault. Other
    /// analyses never read such a type's attributes and do not call this.
    ///
    /// # Errors
    ///
    /// [`StateObjectTypesFailure::Assembly`] naming the declaration.
    fn require_object_attributes(&self) -> Result<(), StateObjectTypesFailure> {
        let span = fsl_foundation::Span { start: 0, end: 0 };
        for view in self.views.iter().filter(|view| !view.is_source()) {
            for (key, effective) in view.view.type_identities() {
                if view.view.object_universe_of(key).is_some()
                    && self.types.attributes(effective.clone()).is_none()
                {
                    return Err(StateObjectTypesFailure::Assembly(
                        crate::check::AssemblyRefusal::single(crate::check::AssemblyError {
                            span,
                            cause: crate::check::AssemblyCause::UnsupportedModelMember {
                                alias: view.view.domain_package().model_selection.identity.clone(),
                                node: key.node.clone(),
                            },
                        }),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Reconstruct a dense timed model from the selected domain package whose
    /// actual model node is `node`. Returns no model for an ambiguous selection.
    #[implements("FR-940-AC-29", "FR-940-AC-6")]
    fn direct_dense_model(
        &self,
        node: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<TimedModelDraft>, Stop> {
        let exact = Exact::new(bounds, storage);
        let mut found = None;
        for view in self.views.iter().filter(|view| !view.is_source()) {
            if !selects_only(&view.view, node, exact)? {
                continue;
            }
            if found.is_some() {
                return Ok(None);
            }
            found = Some(view);
        }
        let Some(view) = found else {
            return Ok(None);
        };
        let model = crate::check::lowering::AdmittedModel::from_view(
            &view.view,
            exact.bounds(),
            exact.storage(),
        )?;
        Ok(crate::check::TimedModelDraft::direct_dense(
            &model,
            view.view.domain_package().model_selection.identity.clone(),
            node.clone(),
        ))
    }

    /// FR-940: the operations the selected domain packages declare, typed as
    /// S3's assembly types them ([`crate::check::model_operation_table`]),
    /// each type naming a unit of `units`. The unit's own source package
    /// (FR-569) is not a domain package and contributes none.
    ///
    /// # Errors
    ///
    /// As [`crate::check::model_operation_table`].
    #[implements("FR-940-AC-61", "FR-569-AC-5")]
    fn operation_table(
        &self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::operation::OperationTable, crate::check::AssemblyRefusal>
    {
        crate::check::model_operation_table(
            self.views.iter().map(|view| &view.view),
            units,
            bounds,
            storage,
        )
    }
}

/// Whether `view` declares exactly one object-type model node, `node`.
fn selects_only(
    view: &crate::model::normalize::EffectiveView,
    node: &NodeKey,
    exact: Exact<'_>,
) -> Result<bool, Stop> {
    let keys = ModelDeclarationTable::from_view(view).object_type_model_node_keys(
        None,
        None,
        exact.bounds(),
        exact.storage(),
    )?;
    Ok(matches!(keys.as_slice(), [only] if only == node))
}

fn dense_source_view<'a>(
    model: &'a StateModel,
    source: &ModelTimeSource,
    exact: Exact<'_>,
) -> Result<&'a crate::model::normalize::EffectiveView, StateObjectTypesFailure> {
    for view in model.views.iter().filter(|view| !view.is_source()) {
        if view.view.domain_package().model_selection.identity == source.model
            && selects_only(&view.view, &source.model_node, exact)?
        {
            return Ok(&view.view);
        }
    }
    Err(StateObjectTypesFailure::Assembly(
        crate::check::AssemblyRefusal::single(crate::check::AssemblyError {
            span: source.span,
            cause: crate::check::AssemblyCause::ModelType {
                alias: source.model.clone(),
                node: exact.key_text(&source.model_node)?,
            },
        }),
    ))
}

fn dense_declaration_count(view: &crate::model::normalize::EffectiveView) -> usize {
    use crate::model::domain_package::DomainPackageRecord;
    let records: BTreeMap<_, _> = view
        .domain_package()
        .records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    records
        .values()
        .filter(|record| match record {
            DomainPackageRecord::ObjectType(_)
            | DomainPackageRecord::StateMachine(_)
            | DomainPackageRecord::Process(_)
            | DomainPackageRecord::PersistenceInterface(_)
            | DomainPackageRecord::RecordValueType(_)
            | DomainPackageRecord::EventType(_)
            | DomainPackageRecord::TupleValueType(_) => true,
            DomainPackageRecord::Enum(enumeration) => records.values().any(|record| {
                matches!(record, DomainPackageRecord::Variant(variant)
                if variant.owner == enumeration.key && variant.payload_type.is_some())
            }),
            _ => false,
        })
        .count()
}

#[implements("FR-940-AC-67", "FR-1012-AC-20")]
fn original_union_key_work(types: &TypeEnvironment) -> u64 {
    use filament_semantic_value::declaration::CompositeShape;

    types.composites().fold(0, |mut work, declaration| {
        let CompositeShape::Union(members) = declaration.shape() else {
            return work;
        };
        let Some(first) = members.first().and_then(|member| member.member()) else {
            return work;
        };
        if first.declaration() == &declaration.key() {
            return work;
        }
        work = work.saturating_add(1);
        for member in members {
            work = work.saturating_add(1)
                .saturating_add(u64::try_from(member.positions().len()).unwrap_or(u64::MAX));
        }
        work
    })
}
