// SPDX-License-Identifier: AGPL-3.0-or-later
//! S3 model assembly over retained model selections.

use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::NodeKey;
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use crate::model::domain_package::DomainPackageRecord;
use crate::model::observation::{observation_admission, AdmissionFailure};
use fsl_semantics_model::model::state::{ModelDeclarationTable, StateModel, StateTypes};

use super::{AssemblyRefusal, ModelTimeSource, TimedModelDraft};

/// Why [`StateModelAssembly::read_state_object_types`] stopped.
#[derive(Debug)]
pub enum StateObjectTypesFailure {
    /// A retained owner's original allowance was exhausted at its first
    /// unpaid charge, or the model retains no owner to charge.
    Admission(AdmissionFailure),
    /// Assembly refused a declaration, the request was cancelled, or a model
    /// type is left without checked attributes.
    Assembly(AssemblyRefusal),
}

/// S3 operations that assemble checked types from an admitted model.
pub trait StateModelAssembly {
    /// Restore dense model data declarations from retained admitted views.
    fn read_dense_data_types(
        &mut self,
        sources: &[ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
    ) -> Result<&TypeEnvironment, AssemblyRefusal>;

    /// Declare retained state machine and process object types.
    fn read_state_object_types(
        &mut self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        cancel: &filament_exact::Cancel,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure>;

    /// Refuse selected object types that lack checked attributes.
    fn require_object_attributes(&self) -> Result<(), StateObjectTypesFailure>;

    /// Reconstruct the dense timed model selected by an admitted object node.
    fn direct_dense_model(&self, node: &NodeKey) -> Option<TimedModelDraft>;

    /// Assemble the operation table for the retained model selections.
    fn operation_table(
        &self,
        units: &BTreeMap<String, filament_exact::UnitId>,
    ) -> Result<filament_checked::model::operation::OperationTable, AssemblyRefusal>;
}

impl StateModelAssembly for StateModel {
    /// Restore the complete data declarations of dense models from this
    /// model's existing admitted views. Each source has already been joined
    /// to its actual selected object node and source declaration region.
    /// Clock places remain outside the data environment. No model is
    /// re-normalized and the admitted views and their allowances are retained.
    fn read_dense_data_types(
        &mut self,
        sources: &[crate::check::ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
    ) -> Result<&TypeEnvironment, crate::check::AssemblyRefusal> {
        let mut types = (*self.types).clone();
        for source in sources {
            let view = self.views.iter().find(|view| {
                !view.is_source()
                    && view.view.domain_package().model_selection.identity == source.model
                    && ModelDeclarationTable::from_view(&view.view)
                        .object_type_model_node_keys(None, None)
                        .as_slice()
                        == [source.model_node.clone()]
            });
            let Some(view) = view else {
                return Err(crate::check::AssemblyRefusal::single(
                    crate::check::AssemblyError {
                        span: source.span,
                        cause: crate::check::AssemblyCause::ModelType {
                            alias: source.model.clone(),
                            node: source.model_node.to_string(),
                        },
                    },
                ));
            };
            types =
                crate::check::dense_model_data_environment(&view.view, source.span, &types, units)?;
        }
        self.types = StateTypes::Owned(Box::new(types));
        self.observation_facts.take();
        Ok(&self.types)
    }

    /// Declare the state-machine and process object types of this model's
    /// retained normalization owners beside the types it holds, as S3's
    /// assembly declares them. A package world projected from Contract IR
    /// declares object types only, so a snapshot naming a lifecycle or
    /// process would otherwise fault. No model is re-normalized. Each owner
    /// pays one work unit per declaration to its original meter (ceiling,
    /// counter and cancellation), and type admission runs under that owner's
    /// `ancestor_steps` and the work it has left, and under `cancel`; no
    /// allowance is granted here.
    ///
    /// # Errors
    ///
    /// [`StateObjectTypesFailure::Admission`] when an owner's allowance is
    /// exhausted at its first unpaid charge or the model retains no owners;
    /// [`StateObjectTypesFailure::Assembly`] when assembly cannot type a
    /// member, `cancel` is tripped, or a model type is left without attributes.
    #[implements("FR-940-AC-66", "FR-940-AC-67")]
    fn read_state_object_types(
        &mut self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        cancel: &filament_exact::Cancel,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure> {
        use crate::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
        let owners = self.normalized_models.clone().ok_or_else(|| {
            StateObjectTypesFailure::Admission(observation_admission(
                "state-object-types-need-retained-owners",
            ))
        })?;
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut types = (*self.types).clone();
        for owner in owners.iter().filter(|owner| !owner.source) {
            let declarations = owner
                .view()
                .domain_package()
                .records
                .iter()
                .filter(|record| {
                    matches!(
                        record,
                        DomainPackageRecord::StateMachine(_) | DomainPackageRecord::Process(_)
                    )
                })
                .count();
            if declarations == 0 {
                continue;
            }
            owner
                .charge_reference_work(
                    NormalizationChargePoint::NormalizeDeclaration,
                    u64::try_from(declarations).unwrap_or(u64::MAX),
                )
                .map_err(|incomplete| {
                    StateObjectTypesFailure::Admission(AdmissionFailure::Refused(Box::new(
                        crate::model::observation::normalization_limit_record(&incomplete),
                    )))
                })?;
            let limits = owner.normalization_limits();
            let environment = filament_semantic_value::declaration::TypeEnvironmentLimits {
                ancestor_steps: limits.ancestor_steps,
                work_units: limits
                    .work_units
                    .saturating_sub(owner.consumed(NormalizationLimitKind::WorkUnits)),
            };
            types = crate::check::state_object_environment(
                owner.view(),
                span,
                &types,
                units,
                environment,
                cancel,
            )
            .map_err(StateObjectTypesFailure::Assembly)?;
        }
        self.types = StateTypes::Owned(Box::new(types));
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
    /// actual object node is `node`. Returns no model for an ambiguous
    /// selection or a clock place inside a collection slot.
    #[implements("FR-940-AC-29")]
    fn direct_dense_model(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<crate::check::TimedModelDraft> {
        let mut matches = self
            .views
            .iter()
            .filter(|view| !view.is_source())
            .filter_map(|view| {
                let model = ModelDeclarationTable::from_view(&view.view);
                (model.object_type_model_node_keys(None, None).as_slice() == [node.clone()])
                    .then_some(view)
            });
        let view = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let model = crate::check::lowering::AdmittedModel::from_view(&view.view);
        let package = view.view.domain_package();
        let lookup =
            |key: &DeclarationKey| package.records.iter().find(|record| record.key() == key);
        if package.records.iter().any(|record| match record {
            DomainPackageRecord::OperationMember(operation) => {
                operation.parameters.iter().any(|parameter| {
                    matches!(
                        crate::model::domain_package::unaliased(&parameter.value_type, lookup),
                        Some((crate::model::domain_package::ValueTypeRef::Clock, _))
                    )
                })
            }
            _ => false,
        }) {
            return None;
        }
        crate::check::TimedModelDraft::direct_dense(
            &model,
            view.view.domain_package().model_selection.identity.clone(),
            node.clone(),
        )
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
    ) -> Result<filament_checked::model::operation::OperationTable, crate::check::AssemblyRefusal>
    {
        crate::check::model_operation_table(self.views.iter().map(|view| &view.view), units)
    }
}
