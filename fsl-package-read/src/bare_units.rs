// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "What the bare view reads from the package": the definitions of the
//! source-owned units the package's quantities name, read from the package's
//! own unit and dimension nodes through Contract IR's
//! `read_unit_definition` and admitted by the same `admit_unit_graph` the
//! source route admits its units through, so that a bytes-only evaluation
//! resolves a quantity's unit exactly as the source route does.

use std::collections::BTreeSet;

use filament_contract_model::nominal_reads::{
    NominalDeclarationRow, NominalIdentity, NominalReadBoundedError, NominalReadCode,
};
use filament_contract_model::{
    CheckedNodeOwner, CheckedPackageV2, CheckedRational, SelectedSourceUnitRow,
};
use filament_exact::{Bounds, NodeKey, Rational, Stop, StorageBox, StorageBudget};
use filament_semantic_value::quantity::UnitTable;
use fsl_semantics::value::{
    admit_unit_graph, DimensionPreimage, NodeOwner, NominalRefusal, OwnerSelection, OwnerSubject,
    UnitPreimage,
};
use ix_trace_rs::implements;

use crate::read::wire_graph;

/// Admitted nominal definitions retained for the complete runtime world.
#[derive(Debug, Default)]
#[doc(hidden)]
pub struct UnitDefinitions {
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: Vec<NodeOwner>,
    admitted: UnitTable,
}

impl UnitDefinitions {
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
            .admitted
            .get(filament_exact::UnitId::Declared(source.clone()))
        else {
            return Ok(None);
        };
        let Some(target) = self
            .admitted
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
            self.dimensions.iter().find(|(_, key)| key == dimension)
        else {
            return Ok(None);
        };
        if !dimension_definition.is_base()
            || !dimension_definition.terms().is_empty()
            || dimension_definition.qualified_declaration() != ["Time"]
        {
            return Ok(None);
        }
        let Some((unit_definition, unit_key)) = self.units.iter().find(|(_, key)| key == unit)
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
                .units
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
        self.admitted.ids().find_map(|id| {
            let QuantityUnit::Declared(declared) = self.admitted.get(id)? else {
                return None;
            };
            let node = self.admitted.nominal_node(&declared.key())?;
            if !matches!(node.form, NominalUnitForm::Unit { .. })
                || !named(&node.declaration.qualified_declaration, unit)
                || declared.is_affine()
            {
                return None;
            }
            let dimension = self.admitted.nominal_node(&declared.dimension_node())?;
            named(&dimension.declaration.qualified_declaration, "Time")
                .then(|| declared.canonical().scale())
        })
    }
}

/// Why the selected source-unit rows are no unit table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum UnitDefinitionRefusal {
    /// IR's nominal read refused with its own code; `LimitReached` is the
    /// caller's native allowance running out.
    Read(NominalReadCode),
    /// The read definitions are not an admitted unit graph.
    Graph,
    /// A selected row names no node of the package.
    Unjoined,
    /// Two views define one dimension, unit or dimension-equivalence node key
    /// differently.
    Disagreement,
}

/// Why no unit table was read: a refusal of the rows, or the caller's stop.
#[derive(Clone, Debug, Eq, PartialEq)]
#[doc(hidden)]
pub enum UnitTableReadFailure {
    /// The rows are no unit table.
    Refused(UnitDefinitionRefusal),
    /// The caller's bounds or storage owner stopped the read.
    Stopped(Stop),
}

impl From<UnitDefinitionRefusal> for UnitTableReadFailure {
    fn from(refusal: UnitDefinitionRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<Stop> for UnitTableReadFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A preimage or graph refusal is no unit graph; a stop stays a stop.
fn nominal(refusal: NominalRefusal) -> UnitTableReadFailure {
    match refusal {
        NominalRefusal::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
        NominalRefusal::Graph(_) => UnitDefinitionRefusal::Graph.into(),
    }
}

/// A structural-key refusal is no unit graph; a stop stays a stop.
fn wire(error: fsl_package_base::wire_id::WireIdError) -> UnitTableReadFailure {
    match error {
        fsl_package_base::wire_id::WireIdError::Stopped(stop) => {
            UnitTableReadFailure::Stopped(stop)
        }
        _ => UnitDefinitionRefusal::Graph.into(),
    }
}

/// A checked rational as `Rational`, only when its spelling is the reduced one:
/// a preimage carries canonical spellings, so an unreduced spelling is refused
/// rather than silently normalised.
///
/// # Errors
///
/// The kernel [`Stop`] when the caller's `bounds` or `storage` stop the read.
#[doc(hidden)]
pub fn rational(
    value: &CheckedRational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    let Some(numerator) = crate::exact::integer(&value.numerator, bounds, storage)? else {
        return Ok(None);
    };
    let Some(denominator) = crate::exact::integer(&value.denominator, bounds, storage)? else {
        return Ok(None);
    };
    let Some(parsed) = crate::exact::ratio(&numerator, &denominator, bounds, storage)? else {
        return Ok(None);
    };
    Ok(
        (*parsed.numerator() == numerator && *parsed.denominator() == denominator)
            .then_some(parsed),
    )
}

/// The preimage owner of a source-owned node; only a source owns a unit or
/// dimension the bare route reads.
#[doc(hidden)]
pub fn owner(package_name: &str, owner: Option<&CheckedNodeOwner>) -> Option<NodeOwner> {
    match owner? {
        CheckedNodeOwner::Source {
            authority,
            identity,
        } => Some(NodeOwner::Source(OwnerSubject::new(
            &**authority,
            &**identity,
            package_name,
        ))),
        CheckedNodeOwner::ModelRoot { .. } | CheckedNodeOwner::Model { .. } => None,
    }
}

fn name(declaration: Option<&filament_contract_model::CheckedDeclaration>) -> Option<Vec<String>> {
    Some(
        declaration?
            .qualified_name
            .iter()
            .map(ToString::to_string)
            .collect(),
    )
}

/// The unit table of the source-owned units `rows` select. A selected row
/// that IR already joined to the package's nodes is
/// read; the read and the graph's admission are IR's and the source route's,
/// not a second implementation.
///
/// # Errors
///
/// [`UnitTableReadFailure::Refused`] when the rows are no unit table, and
/// [`UnitTableReadFailure::Stopped`] when `bounds` or the storage owner
/// stop the read.
#[doc(hidden)]
pub fn read_unit_table(
    package: &CheckedPackageV2,
    rows: &[SelectedSourceUnitRow],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitDefinitions, UnitTableReadFailure> {
    use UnitDefinitionRefusal::{Graph, Read, Unjoined};
    bounds.poll()?;
    if rows.is_empty() {
        return Ok(UnitDefinitions::default());
    }
    let mut preparation = crate::native_row::NativeLedger::new(bounds, storage)?;
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "unit_definition_rows",
    };
    preparation.reserve_bytes(
        rows.len() as u128 * std::mem::size_of::<NominalDeclarationRow<'_>>() as u128,
    )?;
    preparation.reserve_bytes(
        rows.len() as u128 * std::mem::size_of::<filament_contract_model::CheckedNodeId>() as u128,
    )?;
    let mut declared = Vec::with_capacity(rows.len());
    let mut requested = Vec::with_capacity(rows.len());
    for row in rows {
        let mut selected = None;
        for node in &package.resolved_graph().nodes {
            bounds.poll()?;
            if node.node_id == row.structural_node {
                selected = Some(node);
                break;
            }
        }
        let node = selected.ok_or(Unjoined)?;
        let (Some(owner), Some(declaration)) = (node.owner.as_ref(), node.declaration.as_ref())
        else {
            return Err(Unjoined.into());
        };
        declared.push(NominalDeclarationRow {
            node: &row.structural_node,
            owner,
            declaration,
            identity: NominalIdentity::Unit(&row.unit_id),
        });
        crate::native_row::node(&mut preparation, locus, &row.structural_node).map_err(
            |failure| match failure.into_stop() {
                Ok(stop) => UnitTableReadFailure::Stopped(stop),
                Err(_) => Unjoined.into(),
            },
        )?;
        requested.push(row.structural_node.clone());
    }
    let read = package
        .read_unit_definition_bounded(&requested, &declared, bounds, storage)
        .map_err(|failure| match failure {
            NominalReadBoundedError::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
            NominalReadBoundedError::Refused(refusal) => Read(refusal.code).into(),
        })?;
    let graph = wire_graph(package, bounds, storage).map_err(wire)?;
    let key =
        |id: &filament_contract_model::CheckedNodeId| graph.key(id, bounds, storage).map_err(wire);
    let mut dimensions = Vec::new();
    for dimension in &read.dimensions {
        let mut terms = Vec::new();
        for term in dimension.terms {
            let exponent = crate::exact::integer(&term.exponent, bounds, storage)?.ok_or(Graph)?;
            terms.push((key(&term.dimension_node_id)?, exponent));
        }
        terms.sort_by(|left, right| left.0.cmp(&right.0));
        // A dimension no selected source owns is not in the owner selection.
        let owner = owner(package.name(), dimension.node.owner.as_ref()).ok_or(Graph)?;
        let qualified = name(dimension.node.declaration.as_ref()).ok_or(Graph)?;
        let preimage = if dimension.base {
            DimensionPreimage::new(owner, qualified, terms, bounds, storage)
        } else {
            DimensionPreimage::new_derived(owner, qualified, terms, bounds, storage)
        }
        .map_err(nominal)?;
        dimensions.push((preimage, key(&dimension.node.node_id)?));
    }
    let mut units = Vec::new();
    for unit in &read.units {
        let owner = owner(package.name(), unit.node.owner.as_ref()).ok_or(Graph)?;
        let target = unit.target.map(|target| key(&target.node_id)).transpose()?;
        let scale = rational(unit.scale, bounds, storage)?.ok_or(Graph)?;
        let offset = rational(unit.offset, bounds, storage)?.ok_or(Graph)?;
        let preimage = UnitPreimage::new(
            owner,
            name(unit.node.declaration.as_ref()).ok_or(Graph)?,
            key(&unit.dimension.node_id)?,
            target,
            (&scale, &offset),
            bounds,
            storage,
        )
        .map_err(nominal)?;
        // The row's identity is a claim of the producer: it must be the key
        // the table holds the unit by, or a quantity naming it would not
        // resolve.
        let unit_key = key(&unit.node.node_id)?;
        if *unit.identity != filament_exact::UnitId::Declared(unit_key.clone()) {
            return Err(Graph.into());
        }
        units.push((preimage, unit_key));
    }
    // The owners the package selected: its locked raw sources.
    let owners: Vec<_> = package
        .lock()
        .sources
        .iter()
        .map(|source| {
            NodeOwner::Source(OwnerSubject::new(
                &*source.authority,
                &*source.identity,
                package.name(),
            ))
        })
        .collect();
    let mut admitted_dimensions = Vec::new();
    for (definition, key) in &dimensions {
        admitted_dimensions.push((definition.checked_copy(bounds, storage)?, key.clone()));
    }
    let mut admitted_units = Vec::new();
    for (definition, key) in &units {
        admitted_units.push((definition.checked_copy(bounds, storage)?, key.clone()));
    }
    let admitted = admit(
        admitted_dimensions,
        admitted_units,
        &OwnerSelection::new(owners.clone()),
        bounds,
        storage,
    )?;
    Ok(UnitDefinitions {
        dimensions,
        units,
        owners,
        admitted,
    })
}

/// Rebuild the world's graph from its admitted package definitions, then apply
/// the same equivalence classes and runtime projection as the source route.
///
/// # Errors
///
/// [`UnitDefinitionRefusal::Disagreement`] when two views hold unequal unit,
/// dimension or dimension-equivalence definitions under one node key: neither
/// replaces the other. [`UnitTableReadFailure::Stopped`] when the caller's
/// `bounds` or `storage` stop the rebuild.
#[implements("FR-531-AC-62")]
#[doc(hidden)]
pub fn world_units(
    package: &crate::bare::BarePackage<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitTable, UnitTableReadFailure> {
    use filament_contract_model::{CheckedDimensionOperand, CheckedNodeKind, CheckedTerm};
    use filament_semantic_value::unit::DimensionEquivalenceError;
    use fsl_semantics::check::EquivalenceClasses;
    use UnitDefinitionRefusal::{Disagreement, Graph};

    let mut dimensions = std::collections::BTreeMap::new();
    let mut units = std::collections::BTreeMap::new();
    let mut owners = Vec::new();
    let mut equivalences = std::collections::BTreeMap::new();
    let mut pairs = Vec::new();
    for view in std::iter::once(package).chain(package.dependency_views()) {
        for (definition, key) in &view.units.dimensions {
            match dimensions.get(key) {
                Some(held) if held != definition => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    dimensions.insert(key.clone(), definition.checked_copy(bounds, storage)?);
                }
            }
        }
        for (definition, key) in &view.units.units {
            match units.get(key) {
                Some(held) if held != definition => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    units.insert(key.clone(), definition.checked_copy(bounds, storage)?);
                }
            }
        }
        owners.extend(view.units.owners.iter().cloned());
        let admitted = view.package();
        let mut view_keys = None;
        for node in &admitted.resolved_graph().nodes {
            let Some(CheckedTerm::NominalBody(body)) = admitted.term(&node.node_id) else {
                continue;
            };
            let Some(([first, second], ratio)) = body.dimension_equivalence_details() else {
                continue;
            };
            let resolve = |operand: &CheckedDimensionOperand| {
                let (owner, id) = match operand {
                    CheckedDimensionOperand::Local(id) => (admitted, id),
                    CheckedDimensionOperand::Package(reference) => (
                        admitted
                            .direct_dependencies()
                            .find(|dependency| dependency.name() == reference.package.as_ref())
                            .ok_or(Graph)?,
                        reference.node.node_id(),
                    ),
                };
                // Resolve in the exact owning package, never the importer's
                // node table or a guessed transitive edge.
                if owner.term(id).is_none()
                    || !matches!(
                        owner.node_kind(id),
                        Some(CheckedNodeKind::ScalarType(
                            filament_contract_model::ScalarTypeForm::Dimension
                        ))
                    )
                {
                    return Err(Graph.into());
                }
                wire_graph(owner, bounds, storage)
                    .map_err(wire)?
                    .key(id, bounds, storage)
                    .map_err(wire)
            };
            let ratio = rational(ratio, bounds, storage)?.ok_or(Graph)?;
            let pair = (
                resolve(first)?,
                resolve(second)?,
                StorageBox::admitted(ratio, bounds, storage)?,
            );
            if view_keys.is_none() {
                view_keys = Some(wire_graph(admitted, bounds, storage).map_err(wire)?);
            }
            let key = view_keys
                .as_ref()
                .ok_or(Graph)?
                .key(&node.node_id, bounds, storage)
                .map_err(wire)?;
            match equivalences.get(&key) {
                Some(held) if *held != pair => return Err(Disagreement.into()),
                Some(_) => {}
                None => {
                    equivalences.insert(key, pair.clone());
                }
            }
            pairs.push(pair);
        }
    }
    let graph = admit_unit_graph(
        dimensions
            .into_iter()
            .map(|(key, definition)| (definition, key)),
        units.into_iter().map(|(key, definition)| (definition, key)),
        &OwnerSelection::new(owners),
        bounds,
        storage,
    )
    .map_err(nominal)?;
    let classes = EquivalenceClasses::from_pairs(&pairs, bounds, storage)?;
    let graph = graph
        .with_dimension_equivalences(&classes.memberships(bounds, storage)?, bounds, storage)
        .map_err(|error| match error {
            DimensionEquivalenceError::Stopped(stop) => UnitTableReadFailure::Stopped(stop),
            DimensionEquivalenceError::Refused(_) => Graph.into(),
        })?;
    Ok(UnitTable::declared(&graph, bounds, storage)?)
}

/// The unit table of the dimension and unit nodes, admitted as the source
/// route admits its units.
///
/// # Errors
///
/// [`UnitDefinitionRefusal::Graph`] when the nodes are no unit graph, and
/// [`UnitTableReadFailure::Stopped`] when `bounds` or `storage` stop the
/// admission.
#[doc(hidden)]
pub fn admit(
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: &OwnerSelection,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitTable, UnitTableReadFailure> {
    let graph = admit_unit_graph(dimensions, units, owners, bounds, storage).map_err(nominal)?;
    Ok(UnitTable::declared(&graph, bounds, storage)?)
}
