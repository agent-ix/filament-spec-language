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
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, Multiplicity, ValueTypeRef,
};
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{
    admit_current_snapshot, AdmissionFailure, DocumentRef, Observation, ObservationLimits,
};
use ix_trace_rs::implements;

use super::BarePackage;
use crate::AdmittedProtocolObservation;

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
        packages: &PackageInput,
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
            crate::CheckedTimedModel::from_admitted(self.package()).map_err(|_| unsupported())?;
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
    /// Admit a simulated current state against this package's selected models
    /// and type environment. The resulting authority belongs to this exact
    /// bare package, as an admitted snapshot's authority does.
    pub fn admit_protocol_state(
        &self,
        model: &DomainPackageRef,
        packages: &PackageInput,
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
        packages: &PackageInput,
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
        packages: &PackageInput,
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
        packages: &PackageInput,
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
        packages: &PackageInput,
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
        packages: &PackageInput,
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
        packages: &PackageInput,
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

#[implements("FR-106-AC-72")]
fn model_field_type(
    domain: &DomainPackage,
    value_type: &ValueTypeRef,
    multiplicity: Multiplicity,
) -> Option<ValueType> {
    let value_type = match value_type {
        ValueTypeRef::Clock => fsl_semantics::model::clock_reference::reference_type(),
        ValueTypeRef::Resolved(value_type) => (**value_type).clone(),
        ValueTypeRef::Native(native) => match native {
            fsl_semantics::model::domain_package::NativeValueType::Boolean => ValueType::Boolean,
            fsl_semantics::model::domain_package::NativeValueType::Integer => ValueType::Integer,
            fsl_semantics::model::domain_package::NativeValueType::Uuid => ValueType::Uuid,
            fsl_semantics::model::domain_package::NativeValueType::Timestamp => {
                ValueType::Timestamp
            }
            fsl_semantics::model::domain_package::NativeValueType::String => ValueType::String,
            fsl_semantics::model::domain_package::NativeValueType::Bytes => ValueType::Bytes,
            fsl_semantics::model::domain_package::NativeValueType::JsonObject => {
                ValueType::JsonObject
            }
            _ => return None,
        },
        ValueTypeRef::Package(key) => {
            let record = domain.records.iter().find(|record| record.key() == key)?;
            match record {
                DomainPackageRecord::AliasType(alias) => {
                    return model_field_type(domain, &alias.target, multiplicity);
                }
                DomainPackageRecord::ScalarType(scalar) => match &scalar.domain {
                    fsl_semantics::model::domain_package::ScalarValueDomain::Integer {
                        lower,
                        upper,
                    } => ValueType::Int(
                        IntegerInterval::new(Integer::from(*lower), Integer::from(*upper)).ok()?,
                    ),
                    fsl_semantics::model::domain_package::ScalarValueDomain::Text(value) => {
                        ValueType::Text(*value)
                    }
                    fsl_semantics::model::domain_package::ScalarValueDomain::Decimal(value) => {
                        ValueType::Decimal(value.clone())
                    }
                    fsl_semantics::model::domain_package::ScalarValueDomain::Native(native) => {
                        return model_field_type(
                            domain,
                            &ValueTypeRef::Native(*native),
                            multiplicity,
                        );
                    }
                    _ => return None,
                },
                _ => return None,
            }
        }
        ValueTypeRef::Unit(_) => return None,
    };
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
