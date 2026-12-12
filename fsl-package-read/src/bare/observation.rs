// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "Observation admission": the bare route's admission of a current
//! snapshot, over the type environment the package's own reads give.

use std::collections::BTreeMap;

use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, Integer, IntegerInterval, ValueType,
};
use filament_semantic_value::admission::{AdmissionRecord, ObservationAdmission};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, ValueTypeRef,
};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_current_snapshot, AdmissionFailure, DocumentRef, Observation, ObservationLimits,
};
use ix_trace_rs::implements;

use super::BarePackage;
use crate::AdmittedProtocolObservation;


/// One native model prepared by this exact bare-package owner from its
/// authenticated original world. Its model and clock authority are retained
/// intact for all observations within the model's current native run.
#[derive(Debug)]
pub struct PreparedProtocolModel {
    owner: std::sync::Arc<()>,
    model: fsl_semantics::model::state::StateModel,
    clock_declarations: ClockDeclarationTable,
}

impl PreparedProtocolModel {
    /// Borrow the original prepared model without admitting or normalizing it.
    #[implements("FR-533-AC-5")]
    pub fn model(&self) -> &fsl_semantics::model::state::StateModel {
        &self.model
    }

    /// Borrow the original table used to prepare this model's native views.
    /// This performs no package read, table reconstruction or reference clone.
    #[implements("FR-226-AC-9", "FR-533-AC-5")]
    pub fn clock_declarations(&self) -> &ClockDeclarationTable {
        &self.clock_declarations
    }
}

fn refused(catalog: CatalogCode, fields: BTreeMap<&'static str, String>) -> AdmissionRecord {
    AdmissionRecord {
        catalog,
        fields,
        path: Vec::new(),
        kernel: None,
    }
}

impl BarePackage<'_> {
    /// Retain the selected model's `Call` declaration so snapshot admission
    /// and later Bare calls use the same narrow model type projection.
    ///
    /// Other model declarations are not projected. Packages without exactly
    /// one selected `Call` keep the package-only environment.
    #[implements("FR-106-AC-72")]
    pub fn with_call_model(
        mut self,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
    ) -> Self {
        self.call_model = self
            .selected_model_call(packages, model_limits)
            .map(|(_, declaration)| declaration);
        self
    }

    /// The atomic original Clock declaration context read from this package.
    ///
    /// Selection failures retain the existing unsupported representation
    /// boundary; competing authenticated origins retain both declarations.
    pub fn clock_declaration_table(
        &self,
    ) -> Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        AdmissionFailure,
    > {
        use fsl_semantics::model::clock_reference::normalization::ClockDeclarationResolutionError;
        let unsupported = || {
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([("reason", "missing-type-representation".to_owned())]),
            )))
        };
        let declarations = self.clock_declarations().map_err(|_| unsupported())?;
        let models =
            crate::TimedModelNodes::from_admitted(self.package()).map_err(|_| unsupported())?;
        declarations.table(&models).map_err(|failure| {
            let (catalog, first, second) = match failure {
                crate::ClockDeclarationTableError::Resolution(
                    ClockDeclarationResolutionError::Fault(fault),
                ) => {
                    return AdmissionFailure::Fault(fault);
                }
                crate::ClockDeclarationTableError::Resolution(
                    ClockDeclarationResolutionError::Ambiguous(origins),
                ) => (
                    CatalogCode::new("ambiguous_declaration", "ambiguous-name"),
                    format!("{:?}", origins.first),
                    format!("{:?}", origins.second),
                ),
                crate::ClockDeclarationTableError::Collision(origins) => (
                    CatalogCode::new("conflicting_declaration", "duplicate-declaration"),
                    format!("{:?}", origins.first),
                    format!("{:?}", origins.second),
                ),
            };
            AdmissionFailure::Refused(Box::new(refused(
                catalog,
                BTreeMap::from([("first", first), ("second", second)]),
            )))
        })
    }
    /// Prepare the native model once, before execution, using the original
    /// authenticated world retained by the package's model input. In particular,
    /// this preserves any dense-model data already restored to that world.
    ///
    /// `selected` is the model input's actual selection, including its source
    /// definitions and clock places. Clock declaration authority is always read
    /// from this package rather than accepted from the supplied selection.
    ///
    /// # Errors
    /// Returns the native model admission failure, or refuses a world or model
    /// selection belonging to another package owner.
    #[implements("FR-533-AC-5", "FR-533-AC-6", "FR-106-AC-72", "FR-226-AC-9")]
    pub fn prepare_protocol_model(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        self.prepare_protocol_model_using(original_world, selected, |selected, table| {
            fsl_semantics::model::state::StateModel::new(
                selected.with_clock_declaration_table(table),
                original_world.types(),
                packages,
                model_limits,
            )
        })
    }

    /// Prepare this exact world's model over the original already-normalized
    /// owners, preserving their native limits, counters and shared fields.
    ///
    /// # Errors
    /// The same owner/selection refusals as the ordinary sibling and the
    /// original retained-model selection or normalization failure.
    pub fn prepare_protocol_model_with_normalized_models(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        owners: &std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        self.prepare_protocol_model_using(original_world, selected, |selected, table| {
            fsl_semantics::model::state::StateModel::from_prepared_models(
                selected.with_clock_declaration_table(table),
                original_world.types(),
                owners,
            )
        })
    }

    /// Prepare over this exact immutable world and the original normalized
    /// model owners. Both broader owners keep their actual fields in place.
    ///
    /// # Errors
    /// The original owner/selection and normalized-model admission failures.
    #[implements("FR-226-AC-13", "FR-533-AC-6", "FR-940-AC-61")]
    pub fn prepare_protocol_model_with_retained_normalized_models(
        &self,
        original_world: &std::sync::Arc<crate::BareWorld>,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        owners: &std::sync::Arc<Vec<fsl_semantics::model::intake::NormalizedModel>>,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        self.prepare_protocol_model_using(original_world, selected, |selected, table| {
            fsl_semantics::model::state::StateModel::from_prepared_models_with_type_environment_owner(
                selected.with_clock_declaration_table(table),
                original_world.clone(),
                owners,
            )
        })
    }

    #[implements("FR-226-AC-13", "FR-533-AC-6", "FR-940-AC-61")]
    fn prepare_protocol_model_using(
        &self,
        original_world: &crate::BareWorld,
        selected: fsl_semantics::model::observation::ModelSelections<'_>,
        build: impl FnOnce(
            fsl_semantics::model::observation::ModelSelections<'_>,
            &ClockDeclarationTable,
        ) -> Result<fsl_semantics::model::state::StateModel, AdmissionFailure>,
    ) -> Result<PreparedProtocolModel, AdmissionFailure> {
        if !original_world.belongs_to(self) {
            return Err(AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ))));
        }
        self.witness().map_err(|failure| {
            let reason = match failure {
                crate::BareSelectionFailure::Identity(refusal) => {
                    crate::reader_protocol_projection::UnsupportedReason::from(refusal).name()
                }
                _ => "missing-type-representation".to_owned(),
            };
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason),
                ]),
            )))
        })?;
        let admitted = self.model_selections();
        let sources = self.source_units().map_err(|_| {
            AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "FR-533",
                "prepared-world-retains-authenticated-source-unit-identities",
            ))
        })?;
        if selected.selections().iter().any(|model| {
            !admitted.contains(model)
                && !sources
                    .iter()
                    .any(|source| source.identity == model.identity)
        }) {
            return Err(AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ))));
        }
        // A package with no serialized Clock type has no clock declaration
        // table. Match PackageModelInput's existing admission: that one
        // missing representation is an empty table; other failures still
        // propagate.
        let table = match self.clock_declaration_table() {
            Ok(table) => table,
            Err(AdmissionFailure::Refused(record))
                if record.catalog.code() == "unknown_required_feature"
                    && record.catalog.cause() == "unsupported-feature"
                    && record.fields.get("reason").map(String::as_str)
                        == Some("missing-type-representation") =>
            {
                fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable::default()
            }
            Err(failure) => return Err(failure),
        };
        let model = super::state_model::with_population_domains(
            build(selected, &table)?,
        );
        Ok(PreparedProtocolModel {
            owner: self.owner(),
            model,
            clock_declarations: table,
        })
    }

    /// Observe the same native model through its original bare-package owner.
    /// The model, types, normalization owners and clock authority are reused;
    /// no model admission, native identity join or fresh allowance occurs here.
    ///
    /// # Preconditions
    /// `state` was produced or admitted within this prepared model's current
    /// run. As with `StateModel::protocol_observation`, raw transport values and
    /// handcrafted Clock references must instead use document admission.
    #[implements("FR-533-AC-5", "FR-533-AC-6", "FR-226-AC-9")]
    pub fn admit_prepared_protocol_state(
        &self,
        prepared: &PreparedProtocolModel,
        model: &DomainPackageRef,
        state: &fsl_semantics::model::state::ModelState,
        identity: DocumentRef,
    ) -> ObservationAdmission<AdmittedProtocolObservation<'static>> {
        if !std::sync::Arc::ptr_eq(&prepared.owner, &self.owner())
            || !prepared.model.selects_model(model)
        {
            return ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ));
        }
        match prepared.model.protocol_observation(state, identity.clone()) {
            Ok(observation) => {
                ObservationAdmission::Admitted(AdmittedProtocolObservation::admitted_by_bare(
                    self.owner(),
                    model.clone(),
                    identity,
                    observation,
                    fsl_semantics::model::observation::AdmissionUsage::default(),
                ))
            }
            Err(AdmissionFailure::Refused(record)) => ObservationAdmission::Refused(*record),
            Err(AdmissionFailure::Incomplete(record)) => ObservationAdmission::Incomplete(*record),
            Err(AdmissionFailure::Fault(fault)) => ObservationAdmission::Fault(fault),
        }
    }

    /// Admit a simulated current state against this package's selected models
    /// and type environment. The resulting authority belongs to this exact
    /// bare package, as an admitted snapshot's authority does.
    pub fn admit_protocol_state(
        &self,
        model: &DomainPackageRef,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        state: &fsl_semantics::model::state::ModelState,
        identity: DocumentRef,
    ) -> ObservationAdmission<AdmittedProtocolObservation<'static>> {
        if !self.model_selections().contains(model) {
            return ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ));
        }
        let unsupported = |reason: &str| {
            ObservationAdmission::Refused(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            ))
        };
        if let Err(failure) = self.witness() {
            return match failure {
                crate::BareSelectionFailure::Identity(refusal) => unsupported(
                    &crate::reader_protocol_projection::UnsupportedReason::from(refusal).name(),
                ),
                _ => unsupported("missing-type-representation"),
            };
        }
        if self.object_declarations().is_err() {
            return unsupported("missing-type-representation");
        }
        let Ok(world) = self.world() else {
            return unsupported("missing-type-representation");
        };
        let table = match self.clock_declaration_table() {
            Ok(table) => table,
            Err(AdmissionFailure::Refused(record)) => {
                return ObservationAdmission::Refused(*record);
            }
            Err(AdmissionFailure::Incomplete(record)) => {
                return ObservationAdmission::Incomplete(*record);
            }
            Err(AdmissionFailure::Fault(fault)) => return ObservationAdmission::Fault(fault),
        };
        let selections = self.model_selections();
        let observed = fsl_semantics::model::state::StateModel::new(
            fsl_semantics::model::observation::ModelSelections::new(selections.as_slice(), &[])
                .with_clock_declaration_table(&table),
            world.types(),
            packages,
            model_limits,
        )
        .and_then(|model| model.protocol_observation(state, identity.clone()));
        match observed {
            Ok(observation) => {
                ObservationAdmission::Admitted(AdmittedProtocolObservation::admitted_by_bare(
                    self.owner(),
                    model.clone(),
                    identity,
                    observation,
                    fsl_semantics::model::observation::AdmissionUsage::default(),
                ))
            }
            Err(AdmissionFailure::Refused(record)) => ObservationAdmission::Refused(*record),
            Err(AdmissionFailure::Incomplete(record)) => ObservationAdmission::Incomplete(*record),
            Err(AdmissionFailure::Fault(fault)) => ObservationAdmission::Fault(fault),
        }
    }

    /// Admit the current snapshot a package function call resolves its
    /// Reference and Population arguments against (FR-650). The model
    /// selections, checked types and witness rows come from this admitted
    /// V2 package and its supplied package rows.
    pub fn admit_call_snapshot(
        &self,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) = self.call_snapshot_world(packages, model_limits)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        let table = self.clock_declaration_table()?;
        fsl_semantics::model::observation::admit_current_snapshot(
            fsl_semantics::model::observation::ModelSelections::new(
                model_selections.as_slice(),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            packages,
            model_limits,
            snapshots,
            selected,
            limits,
        )
    }

    /// [`Self::admit_call_snapshot`] retaining the effective model views
    /// from the same snapshot admission for subsequent population binding.
    /// The returned views are moved from admission without normalization.
    pub fn admit_call_snapshot_with_views(
        &self,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
            Vec<fsl_semantics::model::normalize::EffectiveView>,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) = self.call_snapshot_world(packages, model_limits)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        let table = self.clock_declaration_table()?;
        fsl_semantics::model::observation::admit_current_snapshot_with_views(
            fsl_semantics::model::observation::ModelSelections::new(
                model_selections.as_slice(),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            packages,
            model_limits,
            snapshots,
            selected,
            limits,
        )
    }

    /// Admit the snapshot and retain the genuine per-model normalization
    /// owners for population binding and reference identity work. Each owner
    /// keeps the exact identities and original meter used by this admission.
    pub fn admit_call_snapshot_with_provenance(
        &self,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<
        (
            fsl_semantics::model::object_environment::ObjectEnvironment,
            fsl_semantics::model::observation::AdmissionUsage,
            Vec<fsl_semantics::model::intake::NormalizedModel>,
        ),
        AdmissionFailure,
    > {
        let (world, model_selections) = self.call_snapshot_world(packages, model_limits)?;
        let model_selections = model_selections
            .map(|selection| vec![selection])
            .unwrap_or_else(|| self.model_selections());
        fsl_semantics::model::observation::admit_current_snapshot_with_provenance(
            model_selections.as_slice(),
            world.types(),
            packages,
            model_limits,
            snapshots,
            selected,
            limits,
        )
    }

    #[implements("FR-106-AC-72")]
    fn call_snapshot_world(
        &self,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Result<(crate::BareWorld, Option<DomainPackageRef>), AdmissionFailure> {
        let unsupported = |reason: &str| {
            AdmissionFailure::Refused(Box::new(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            )))
        };
        if let Err(failure) = self.witness() {
            let reason = match failure {
                crate::BareSelectionFailure::Identity(refusal) => {
                    crate::reader_protocol_projection::UnsupportedReason::from(refusal).name()
                }
                _ => "missing-type-representation".to_owned(),
            };
            return Err(unsupported(&reason));
        }
        let mut world = self
            .world()
            .map_err(|_| unsupported("missing-type-representation"))?;
        let selected_call = self.selected_model_call(packages, limits);
        let model_selection = selected_call
            .as_ref()
            .map(|(selection, _)| selection.clone());
        if let Some((_, call)) = selected_call {
            let call_is_unrepresented = !world
                .types()
                .object_types()
                .any(|declaration| declaration == &call);
            if call_is_unrepresented {
                world = world
                    .with_model_object(call)
                    .map_err(|_| unsupported("missing-type-representation"))?;
            }
        } else if self.object_declarations().is_err() {
            return Err(unsupported("missing-type-representation"));
        }
        Ok((world, model_selection))
    }

    /// Reconstruct only the model-owned `Call` in this package's selected
    /// model inputs. Other model declarations remain outside this
    /// raw-v2 snapshot projection.
    #[implements("FR-106-AC-72")]
    fn selected_model_call(
        &self,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Option<(DomainPackageRef, ObjectTypeDeclaration)> {
        let selections = self.model_selections();
        let offered: Vec<_> = selections
            .iter()
            .map(|selection| selection.identity.clone())
            .collect();
        let admitted =
            fsl_semantics::model::intake::admit_selections(&offered, packages, limits.intake)
                .ok()?;
        let mut found = None;
        for (selection, document) in admitted {
            let domain =
                fsl_semantics::model::intake::read_domain_package(selection, &document).ok()?;
            let Some(call) = domain.records.iter().find_map(|record| match record {
                DomainPackageRecord::ObjectType(object)
                    if object.key.package == domain.model_selection.identity
                        && object.key.node.rsplit('/').next() == Some("Call") =>
                {
                    Some(object)
                }
                _ => None,
            }) else {
                continue;
            };
            if found.is_some() {
                return None;
            }
            let fsl_semantics::model::normalize::NormalizeOutcome::Completed(view) =
                fsl_semantics::model::normalize::normalize(&domain, limits)
            else {
                return None;
            };
            let effective_id = view.type_identities().get(&call.key)?.clone();
            found = Some((
                domain.model_selection.clone(),
                call_object_declaration(&domain, effective_id)?,
            ));
        }
        found
    }

    /// Admit one current snapshot for a model this package selects, over the
    /// package's own reads, its supply and the caller's domain package
    /// documents (FR-533 "Observation admission"). The returned authority
    /// belongs to this `BarePackage` value alone.
    #[implements("FR-106-AC-72")]
    pub fn admit_protocol_observation(
        &self,
        model: &DomainPackageRef,
        packages: &ModelPackageInput,
        model_limits: ModelNormalizationLimits,
        snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> ObservationAdmission<AdmittedProtocolObservation<'static>> {
        if !self.model_selections().contains(model) {
            return ObservationAdmission::Refused(refused(
                CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                BTreeMap::new(),
            ));
        }
        let unsupported = |reason: &str| {
            ObservationAdmission::Refused(refused(
                CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                BTreeMap::from([
                    ("package", self.package().name().to_owned()),
                    ("reason", reason.to_owned()),
                ]),
            ))
        };
        if let Err(failure) = self.witness() {
            return match failure {
                crate::BareSelectionFailure::Identity(refusal) => unsupported(
                    &crate::reader_protocol_projection::UnsupportedReason::from(refusal).name(),
                ),
                _ => unsupported("missing-type-representation"),
            };
        }
        let world = if self.call_model.is_some() {
            match self.call_snapshot_world(packages, model_limits) {
                Ok((world, Some(selected))) if &selected == model => world,
                Ok(_) => {
                    return ObservationAdmission::Refused(refused(
                        CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
                        BTreeMap::new(),
                    ));
                }
                Err(AdmissionFailure::Refused(record)) => {
                    return ObservationAdmission::Refused(*record);
                }
                Err(AdmissionFailure::Incomplete(record)) => {
                    return ObservationAdmission::Incomplete(*record);
                }
                Err(AdmissionFailure::Fault(fault)) => {
                    return ObservationAdmission::Fault(fault);
                }
            }
        } else {
            let Ok(world) = self.world() else {
                return unsupported("missing-type-representation");
            };
            world
        };
        if self.call_model.is_none() && self.object_declarations().is_err() {
            return unsupported("missing-type-representation");
        }
        let table = match self.clock_declaration_table() {
            Ok(table) => table,
            Err(AdmissionFailure::Refused(record)) => {
                return ObservationAdmission::Refused(*record);
            }
            Err(AdmissionFailure::Incomplete(record)) => {
                return ObservationAdmission::Incomplete(*record);
            }
            Err(AdmissionFailure::Fault(fault)) => return ObservationAdmission::Fault(fault),
        };
        match admit_current_snapshot(
            fsl_semantics::model::observation::ModelSelections::new(
                core::slice::from_ref(model),
                &[],
            )
            .with_clock_declaration_table(&table),
            world.types(),
            packages,
            model_limits,
            snapshots,
            selected,
            limits,
        ) {
            Ok((environment, usage)) => {
                let populations = environment.population_completeness().clone();
                ObservationAdmission::Admitted(AdmittedProtocolObservation::admitted_by_bare(
                    self.owner(),
                    model.clone(),
                    selected.clone(),
                    Observation {
                        identity: selected.clone(),
                        populations,
                        environment,
                        out_of_range: Vec::new(),
                    },
                    usage,
                ))
            }
            Err(AdmissionFailure::Refused(record)) => ObservationAdmission::Refused(*record),
            Err(AdmissionFailure::Incomplete(record)) => ObservationAdmission::Incomplete(*record),
            Err(AdmissionFailure::Fault(fault)) => ObservationAdmission::Fault(fault),
        }
    }
}

#[implements("FR-106-AC-72")]
fn call_object_declaration(
    domain: &DomainPackage,
    effective_id: filament_exact::EffectiveId,
) -> Option<ObjectTypeDeclaration> {
    let call = domain.records.iter().find_map(|record| match record {
        DomainPackageRecord::ObjectType(object)
            if object.key.package == domain.model_selection.identity
                && object.key.node.rsplit('/').next() == Some("Call") =>
        {
            Some(object)
        }
        _ => None,
    })?;
    if !call.supertypes.is_empty() {
        return None;
    }
    let mut fields: Vec<_> = domain
        .records
        .iter()
        .filter_map(|record| match record {
            DomainPackageRecord::FieldMember(field) if field.owner == call.key => {
                // A raw Clock field is a declared place, not an ordinary
                // snapshot member. Snapshot data can carry a ClockReference
                // through a reference-valued model field, but place fields
                // such as Call.x/y and collections such as Call.q are
                // described by the clock declaration table instead.
                if matches!(&field.value_type, ValueTypeRef::Clock) {
                    return None;
                }
                let name = field.key.node.rsplit('/').next()?;
                let value_type = model_field_type(domain, &field.value_type, field.multiplicity)?;
                Some(FieldDeclaration::new(name, value_type, field.presence))
            }
            _ => None,
        })
        .collect();
    if fields.is_empty() {
        return None;
    }
    fields.sort_by(|left, right| left.name().cmp(right.name()));
    Some(ObjectTypeDeclaration::new(effective_id, "Call", fields))
}

fn native_value_type(
    native: fsl_semantics::model::domain_package::NativeValueType,
) -> Option<ValueType> {
    use fsl_semantics::model::domain_package::NativeValueType;
    Some(match native {
        NativeValueType::Boolean => ValueType::Boolean,
        NativeValueType::Integer => ValueType::Integer,
        NativeValueType::Uuid => ValueType::Uuid,
        NativeValueType::Timestamp => ValueType::Timestamp,
        NativeValueType::String => ValueType::String,
        NativeValueType::Bytes => ValueType::Bytes,
        NativeValueType::JsonObject => ValueType::JsonObject,
        _ => return None,
    })
}

/// The value type `value_type` names with its alias chain followed, without
/// recursion, so a chain of any length uses constant native stack. A chain
/// longer than the package has records revisits a record, which is a cycle
/// and resolves to nothing, as any other unresolved reference does.
fn alias_free_type(domain: &DomainPackage, value_type: &ValueTypeRef) -> Option<ValueType> {
    let mut current = value_type;
    for _ in 0..=domain.records.len() {
        match current {
            ValueTypeRef::Clock => {
                return Some(fsl_semantics::model::clock_reference::reference_type())
            }
            ValueTypeRef::Resolved(resolved) => return Some((**resolved).clone()),
            ValueTypeRef::Native(native) => return native_value_type(*native),
            ValueTypeRef::Package(key) => {
                let record = domain.records.iter().find(|record| record.key() == key)?;
                match record {
                    DomainPackageRecord::AliasType(alias) => current = &alias.target,
                    DomainPackageRecord::ScalarType(scalar) => {
                        return match &scalar.domain {
                            fsl_semantics::model::domain_package::ScalarValueDomain::Integer {
                                lower,
                                upper,
                            } => Some(ValueType::Int(
                                IntegerInterval::new(Integer::from(*lower), Integer::from(*upper))
                                    .ok()?,
                            )),
                            fsl_semantics::model::domain_package::ScalarValueDomain::Text(
                                value,
                            ) => Some(ValueType::Text(*value)),
                            fsl_semantics::model::domain_package::ScalarValueDomain::Decimal(
                                value,
                            ) => Some(ValueType::Decimal(value.clone())),
                            fsl_semantics::model::domain_package::ScalarValueDomain::Native(
                                native,
                            ) => native_value_type(*native),
                            _ => None,
                        };
                    }
                    _ => return None,
                }
            }
            ValueTypeRef::Unit(_) => return None,
        }
    }
    None
}

#[implements("FR-106-AC-72")]
fn model_field_type(
    domain: &DomainPackage,
    value_type: &ValueTypeRef,
    multiplicity: Multiplicity,
) -> Option<ValueType> {
    let value_type = alias_free_type(domain, value_type)?;
    if multiplicity.lower == 1 && multiplicity.upper == Some(1) {
        return Some(value_type);
    }
    let kind = match (multiplicity.ordered, multiplicity.unique) {
        (true, true) => CollectionKind::OrderedSet,
        (true, false) => CollectionKind::Sequence,
        (false, true) => CollectionKind::Set,
        (false, false) => CollectionKind::Bag,
    };
    let bound = match multiplicity.upper {
        Some(upper) => Some(CardinalityBound::new(multiplicity.lower, upper).ok()?),
        None if multiplicity.lower == 0 => None,
        None => return None,
    };
    Some(ValueType::collection(CollectionType::new(
        kind, value_type, bound,
    )))
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::on_small_stack;
    use filament_checked::key::DeclarationKey;
    use fsl_semantics::model::domain_package::{
        AliasTypeRecord, NativeValueType, ScalarTypeRecord, ScalarValueDomain,
    };
    use ix_trace_rs::trace;

    fn key(index: usize) -> DeclarationKey {
        DeclarationKey::fixture(format!("T{index}"))
    }

    fn package(records: Vec<DomainPackageRecord>) -> DomainPackage {
        DomainPackage::new(
            DomainPackageRef {
                identity: "test/orders".to_owned(),
            },
            records,
        )
    }

    /// `length` aliases `T0 -> T1 -> ..`, the last naming `end`.
    fn alias_chain(length: usize, end: ValueTypeRef) -> DomainPackage {
        package(
            (0..length)
                .map(|index| {
                    DomainPackageRecord::AliasType(AliasTypeRecord {
                        key: key(index),
                        target: if index + 1 == length {
                            end.clone()
                        } else {
                            ValueTypeRef::Package(key(index + 1))
                        },
                    })
                })
                .collect(),
        )
    }

    const ONE: Multiplicity = Multiplicity {
        lower: 1,
        upper: Some(1),
        ordered: false,
        unique: true,
    };

    /// The recursive form this module replaced, for ordinary inputs.
    fn recursive_reference(domain: &DomainPackage, value_type: &ValueTypeRef) -> Option<ValueType> {
        let value_type = match value_type {
            ValueTypeRef::Clock => fsl_semantics::model::clock_reference::reference_type(),
            ValueTypeRef::Resolved(value_type) => (**value_type).clone(),
            ValueTypeRef::Native(native) => native_value_type(*native)?,
            ValueTypeRef::Package(key) => {
                let record = domain.records.iter().find(|record| record.key() == key)?;
                match record {
                    DomainPackageRecord::AliasType(alias) => {
                        return recursive_reference(domain, &alias.target);
                    }
                    DomainPackageRecord::ScalarType(scalar) => match &scalar.domain {
                        ScalarValueDomain::Integer { lower, upper } => ValueType::Int(
                            IntegerInterval::new(Integer::from(*lower), Integer::from(*upper))
                                .ok()?,
                        ),
                        ScalarValueDomain::Native(native) => {
                            return recursive_reference(domain, &ValueTypeRef::Native(*native));
                        }
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            ValueTypeRef::Unit(_) => return None,
        };
        Some(value_type)
    }

    /// The loop agrees with the recursive form on each kind of alias end.
    #[test]
    fn alias_free_type_matches_the_recursive_form() {
        let scalar_integer = DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key(10),
            domain: ScalarValueDomain::Integer { lower: 0, upper: 9 },
        });
        let scalar_native = DomainPackageRecord::ScalarType(ScalarTypeRecord {
            key: key(11),
            domain: ScalarValueDomain::Native(NativeValueType::Uuid),
        });
        let mut records = alias_chain(3, ValueTypeRef::Package(key(10))).records;
        records.push(scalar_integer);
        records.push(scalar_native);
        let domain = package(records);
        for start in [
            ValueTypeRef::Package(key(0)),
            ValueTypeRef::Package(key(10)),
            ValueTypeRef::Package(key(11)),
            ValueTypeRef::Package(key(99)),
            ValueTypeRef::Clock,
            ValueTypeRef::Native(NativeValueType::Bytes),
            ValueTypeRef::Unit("u".to_owned()),
        ] {
            assert_eq!(
                model_field_type(&domain, &start, ONE),
                recursive_reference(&domain, &start),
                "{start:?}"
            );
        }
    }

    /// FR-106-AC-72: a 10,000-link alias chain resolves on a 512 KiB stack,
    /// where the recursive form needed one frame per link.
    #[trace("FR-106-AC-72")]
    #[test]
    fn model_field_type_follows_a_deep_alias_chain_on_a_small_stack() {
        on_small_stack(|| {
            let domain = alias_chain(10_000, ValueTypeRef::Native(NativeValueType::Integer));
            assert_eq!(
                model_field_type(&domain, &ValueTypeRef::Package(key(0)), ONE),
                Some(ValueType::Integer)
            );
        });
    }

    /// An alias cycle names no type, where the recursive form never returned.
    #[test]
    fn an_alias_cycle_resolves_to_nothing() {
        let mut records = alias_chain(3, ValueTypeRef::Package(key(0))).records;
        records.truncate(3);
        let domain = package(records);
        assert_eq!(
            model_field_type(&domain, &ValueTypeRef::Package(key(0)), ONE),
            None
        );
    }
}
