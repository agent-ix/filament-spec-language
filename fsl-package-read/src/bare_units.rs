// SPDX-License-Identifier: AGPL-3.0-or-later
//! Time projections over the original admitted source-unit definitions.

use std::collections::BTreeSet;

use filament_contract_model::CheckedPackageV2;
use filament_exact::{Bounds, NodeKey, Rational, Stop, StorageBox, StorageBudget};
use filament_semantic_value::quantity::UnitTable;
use fsl_package_base::unit_world::{self, AdmittedUnitWorld};
use fsl_semantics::value::NodeOwner;
use ix_trace_rs::implements;

use crate::read::wire_graph;

pub use fsl_package_base::unit_world::{
    admit, owner, rational, UnitDefinitionRefusal, UnitTableReadFailure,
};

/// Admitted nominal definitions retained by this package view.
#[derive(Debug)]
#[doc(hidden)]
pub struct UnitDefinitions<'p>(unit_world::UnitDefinitions<'p>);

impl<'p> UnitDefinitions<'p> {
    pub(crate) fn empty_for_package(package: &'p CheckedPackageV2) -> Self {
        Self(unit_world::UnitDefinitions::empty_for_package(package))
    }
}

impl UnitDefinitions<'_> {
    /// Normalize a probability bound through admitted nominal unit identities.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the caller's `bounds` or `storage` stop the
    /// conversion.
    #[implements("FR-940-AC-39")]
    pub(crate) fn probability_quantity_value(
        &self,
        magnitude: &Rational,
        source: &NodeKey,
        target: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Rational>, Stop> {
        use filament_exact::{evaluate_rational_arithmetic, RationalArithmetic};
        use filament_semantic_value::quantity::QuantityUnit;
        let Some(source) = self
            .0
            .admitted()
            .get(filament_exact::UnitId::Declared(source.clone()))
        else {
            return Ok(None);
        };
        let Some(target) = self
            .0
            .admitted()
            .get(filament_exact::UnitId::Declared(target.clone()))
        else {
            return Ok(None);
        };
        if !source.converts_to(target, bounds, storage)? {
            return Ok(None);
        }
        let (QuantityUnit::Declared(source), QuantityUnit::Declared(target)) = (source, target)
        else {
            return Ok(None);
        };
        if source.is_affine() || target.is_affine() {
            return Ok(None);
        }
        let target_scale = target.canonical().scale();
        if target_scale.numerator().is_zero() {
            return Ok(None);
        }
        let ratio = crate::exact::completed(evaluate_rational_arithmetic(
            RationalArithmetic::Divide(source.canonical().scale(), target_scale),
            None,
            bounds,
            storage,
        ))?;
        crate::exact::completed(evaluate_rational_arithmetic(
            RationalArithmetic::Multiply(magnitude, &ratio),
            None,
            bounds,
            storage,
        ))
        .map(Some)
    }

    /// Read a source-owned base Time dimension and a non-affine unit with its
    /// source-owned conversion chain.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the caller's `bounds` or `storage` stop the
    /// read.
    #[implements("FR-940-AC-29", "FR-940-AC-39")]
    pub(crate) fn direct_time_nodes(
        &self,
        package: &CheckedPackageV2,
        unit: &NodeKey,
        dimension: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(String, Vec<fsl_semantics::check::TimeNominalNode>)>, Stop> {
        use fsl_semantics::check::{TimeNominalForm, TimeNominalNode, TimeNominalOrigin};
        use fsl_semantics::value::nominal_payload::{
            DimensionPayload, NominalPayload, UnitPayload,
        };
        let Some((dimension_definition, _)) =
            self.0.dimensions().iter().find(|(_, key)| key == dimension)
        else {
            return Ok(None);
        };
        if !dimension_definition.is_base()
            || !dimension_definition.terms().is_empty()
            || dimension_definition.qualified_declaration() != ["Time"]
        {
            return Ok(None);
        }
        let Some((unit_definition, unit_key)) = self.0.units().iter().find(|(_, key)| key == unit)
        else {
            return Ok(None);
        };
        let [unit_name] = unit_definition.qualified_declaration() else {
            return Ok(None);
        };
        let graph = match wire_graph(package, bounds, storage) {
            Ok(graph) => graph,
            Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => return Err(stop),
            Err(_) => return Ok(None),
        };
        let origin = |key: &NodeKey,
                      owner: &NodeOwner,
                      qualified: &[String]|
         -> Result<Option<TimeNominalOrigin>, Stop> {
            let NodeOwner::Source(owner) = owner else {
                return Ok(None);
            };
            let mut node = None;
            for candidate in &package.resolved_graph().nodes {
                match graph.key(&candidate.node_id, bounds, storage) {
                    Ok(candidate_key) if candidate_key == *key => {
                        node = Some(candidate);
                        break;
                    }
                    Ok(_) => {}
                    Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => return Err(stop),
                    Err(_) => {}
                }
            }
            let Some(node) = node else {
                return Ok(None);
            };
            let mut regions = package
                .source_map()
                .iter()
                .filter(|entry| {
                    entry.node_id == node.node_id
                        && entry.role == filament_contract_model::CheckedOccurrenceRole::Declaration
                })
                .flat_map(|entry| &entry.regions);
            let Some(region) = regions.next() else {
                return Ok(None);
            };
            if regions.next().is_some() {
                return Ok(None);
            }
            let Ok(region) = crate::read::source_region(region) else {
                return Ok(None);
            };
            let (Ok(start), Ok(end)) = (
                usize::try_from(region.start()),
                usize::try_from(region.end()),
            ) else {
                return Ok(None);
            };
            Ok(Some(TimeNominalOrigin::Source {
                owner: owner.clone(),
                qualified_declaration: qualified.to_vec(),
                name_span: fsl_foundation::Span { start, end },
            }))
        };
        let Some(dimension_origin) = origin(
            dimension,
            dimension_definition.owner(),
            dimension_definition.qualified_declaration(),
        )?
        else {
            return Ok(None);
        };
        let dimension_node = TimeNominalNode {
            key: dimension.clone(),
            form: TimeNominalForm::Dimension,
            origin: dimension_origin,
            dependencies: Vec::new(),
            nominal: Some(StorageBox::admitted(
                NominalPayload::Dimension(DimensionPayload::of(
                    dimension_definition,
                    bounds,
                    storage,
                )?),
                bounds,
                storage,
            )?),
        };
        let mut chain = Vec::new();
        let mut seen = BTreeSet::new();
        let mut current = (unit_definition, unit_key);
        loop {
            let definition = current.0;
            let key = current.1;
            if !seen.insert(key.clone()) || definition.dimension() != dimension {
                return Ok(None);
            }
            let Some(payload) = UnitPayload::of(definition, bounds, storage)? else {
                return Ok(None);
            };
            if !payload.offset().numerator().is_zero() {
                return Ok(None);
            }
            let [_name] = definition.qualified_declaration() else {
                return Ok(None);
            };
            let target = definition.target().cloned();
            chain.push((key.clone(), definition, target.clone()));
            let Some(target) = target else {
                break;
            };
            let Some(next) = self
                .0
                .units()
                .iter()
                .find(|(_, candidate)| candidate == &target)
            else {
                return Ok(None);
            };
            current = (&next.0, &next.1);
        }
        let mut nodes = vec![dimension_node];
        for (key, definition, target) in chain.into_iter().rev() {
            let Some(payload) = UnitPayload::of(definition, bounds, storage)? else {
                return Ok(None);
            };
            let mut dependencies = vec![dimension.clone()];
            if let Some(target) = target {
                dependencies.push(target);
            }
            let Some(origin) =
                origin(&key, definition.owner(), definition.qualified_declaration())?
            else {
                return Ok(None);
            };
            nodes.push(TimeNominalNode {
                key,
                form: TimeNominalForm::Unit,
                origin,
                dependencies,
                nominal: Some(StorageBox::admitted(
                    NominalPayload::Unit(Box::new(payload)),
                    bounds,
                    storage,
                )?),
            });
        }
        Ok(Some((unit_name.clone(), nodes)))
    }

    /// Read clock metadata from the table admitted with these definitions.
    pub(crate) fn time_unit_scale(&self, unit: &str) -> Option<&Rational> {
        use filament_semantic_value::quantity::QuantityUnit;
        use filament_semantic_value::unit::NominalUnitForm;
        let named = |segments: &[String], name: &str| {
            segments.last().is_some_and(|last| last == name) || segments.join("::") == name
        };
        self.0.admitted().ids().find_map(|id| {
            let QuantityUnit::Declared(declared) = self.0.admitted().get(id)? else {
                return None;
            };
            let node = self.0.admitted().nominal_node(&declared.key())?;
            if !matches!(node.form, NominalUnitForm::Unit { .. })
                || !named(&node.declaration.qualified_declaration, unit)
                || declared.is_affine()
            {
                return None;
            }
            let dimension = self.0.admitted().nominal_node(&declared.dimension_node())?;
            named(&dimension.declaration.qualified_declaration, "Time")
                .then(|| declared.canonical().scale())
        })
    }
}

/// Read this package's original checked unit definitions.
///
/// # Errors
///
/// Returns the shared unit projection's refusal or the caller's stop.
#[doc(hidden)]
pub fn read_unit_table<'p>(
    package: &'p CheckedPackageV2,
    rows: &[filament_contract_model::SelectedSourceUnitRow],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitDefinitions<'p>, UnitTableReadFailure> {
    unit_world::read_unit_table(package, rows, bounds, storage).map(UnitDefinitions)
}

/// Build the runtime unit table from the same admitted world used in proof preparation.
///
/// # Errors
///
/// Returns the shared world projection's refusal or the caller's stop.
#[doc(hidden)]
pub fn world_units(
    package: &crate::bare::BarePackage<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitTable, UnitTableReadFailure> {
    package
        .admitted_unit_world(bounds, storage)
        .map(AdmittedUnitWorld::into_table)
}

impl<'p> crate::bare::BarePackage<'p> {
    /// The unit scope tied to the original package and its retained library views.
    ///
    /// # Errors
    ///
    /// Returns the shared world projection's refusal or the caller's stop.
    pub fn admitted_unit_world(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<AdmittedUnitWorld<'p>, UnitTableReadFailure> {
        let views = std::iter::once(self)
            .chain(self.dependency_views())
            .map(|view| (view.package(), &view.units.0));
        unit_world::world_units(self.package(), views, bounds, storage)
    }
}
