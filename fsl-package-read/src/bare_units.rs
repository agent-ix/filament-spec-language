// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 "What the bare view reads from the package": the definitions of the
//! source-owned units the package's quantities name, read from the package's
//! own unit and dimension nodes through Contract IR's
//! `read_unit_definition` and admitted by the same `admit_unit_graph` the
//! source route admits its units through, so that a bytes-only evaluation
//! resolves a quantity's unit exactly as the source route does.

use std::collections::BTreeSet;

use filament_contract_model::nominal_reads::{
    NominalDeclarationRow, NominalIdentity, NominalReadCode,
};
use filament_contract_model::{
    CheckedNodeOwner, CheckedPackageV2, CheckedRational, NativeJoinBudget, SelectedSourceUnitRow,
};
use filament_exact::{Integer, NodeKey, Rational};
use filament_semantic_value::quantity::UnitTable;
use fsl_semantics::value::{
    admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, OwnerSubject, UnitPreimage,
};
use ix_trace_rs::implements;

use crate::read::wire_graph;

/// Admitted nominal definitions retained for the complete runtime world.
#[derive(Clone, Debug, Default)]
#[doc(hidden)]
pub struct UnitDefinitions {
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: Vec<NodeOwner>,
    admitted: UnitTable,
}

impl UnitDefinitions {
    /// Normalize a probability bound through admitted nominal unit identities.
    #[implements("FR-940-AC-39")]
    pub(crate) fn probability_quantity_value(
        &self,
        magnitude: &Rational,
        source: &NodeKey,
        target: &NodeKey,
    ) -> Option<Rational> {
        use filament_semantic_value::quantity::QuantityUnit;
        let source = self
            .admitted
            .get(filament_exact::UnitId::Declared(source.clone()))?;
        let target = self
            .admitted
            .get(filament_exact::UnitId::Declared(target.clone()))?;
        if !source.converts_to(target) {
            return None;
        }
        let (QuantityUnit::Declared(source), QuantityUnit::Declared(target)) = (source, target)
        else {
            return None;
        };
        if source.is_affine() || target.is_affine() {
            return None;
        }
        Some(magnitude.mul(&source.canonical().scale().div(target.canonical().scale())?))
    }

    /// Read a source-owned base Time dimension and a non-affine unit with its
    /// source-owned conversion chain.
    #[implements("FR-940-AC-29", "FR-940-AC-39")]
    pub(crate) fn direct_time_nodes(
        &self,
        package: &CheckedPackageV2,
        unit: &NodeKey,
        dimension: &NodeKey,
    ) -> Option<(String, Vec<fsl_semantics::check::TimeNominalNode>)> {
        use fsl_semantics::check::{TimeNominalForm, TimeNominalNode, TimeNominalOrigin};
        use fsl_semantics::value::nominal_payload::{
            DimensionPayload, NominalPayload, UnitPayload,
        };
        let (dimension_definition, _) = self.dimensions.iter().find(|(_, key)| key == dimension)?;
        if !dimension_definition.is_base()
            || !dimension_definition.terms().is_empty()
            || dimension_definition.qualified_declaration() != ["Time"]
        {
            return None;
        }
        let (unit_definition, unit_key) = self.units.iter().find(|(_, key)| key == unit)?;
        let [unit_name] = unit_definition.qualified_declaration() else {
            return None;
        };
        let graph = wire_graph(package).ok()?;
        let origin = |key: &NodeKey, owner: &NodeOwner, qualified: &[String]| {
            let NodeOwner::Source(owner) = owner else {
                return None;
            };
            let node = package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| graph.key(&node.node_id).ok().as_ref() == Some(key))?;
            let mut regions = package
                .source_map()
                .iter()
                .filter(|entry| {
                    entry.node_id == node.node_id
                        && entry.role == filament_contract_model::CheckedOccurrenceRole::Declaration
                })
                .flat_map(|entry| &entry.regions);
            let region = regions.next()?;
            if regions.next().is_some() {
                return None;
            }
            let region = crate::read::source_region(region).ok()?;
            Some(TimeNominalOrigin::Source {
                owner: owner.clone(),
                qualified_declaration: qualified.to_vec(),
                name_span: fsl_foundation::Span {
                    start: usize::try_from(region.start()).ok()?,
                    end: usize::try_from(region.end()).ok()?,
                },
            })
        };
        let dimension_node = TimeNominalNode {
            key: dimension.clone(),
            form: TimeNominalForm::Dimension,
            origin: origin(
                dimension,
                dimension_definition.owner(),
                dimension_definition.qualified_declaration(),
            )?,
            dependencies: Vec::new(),
            nominal: Some(NominalPayload::Dimension(DimensionPayload::of(
                dimension_definition,
            ))),
        };
        let mut chain = Vec::new();
        let mut seen = BTreeSet::new();
        let mut current = (unit_definition, unit_key);
        loop {
            let definition = current.0;
            let key = current.1;
            if !seen.insert(key.clone()) || definition.dimension() != dimension {
                return None;
            }
            let payload = UnitPayload::of(definition)?;
            if payload.offset().numerator() != &Integer::from(0_i64) {
                return None;
            }
            let [_name] = definition.qualified_declaration() else {
                return None;
            };
            let target = definition.target().cloned();
            chain.push((key.clone(), definition, target.clone()));
            let Some(target) = target else {
                break;
            };
            current = self
                .units
                .iter()
                .find(|(_, candidate)| candidate == &target)
                .map(|(definition, key)| (definition, key))?;
        }
        let mut nodes = vec![dimension_node];
        for (key, definition, target) in chain.into_iter().rev() {
            let payload = UnitPayload::of(definition)?;
            let mut dependencies = vec![dimension.clone()];
            if let Some(target) = target {
                dependencies.push(target);
            }
            nodes.push(TimeNominalNode {
                key: key.clone(),
                form: TimeNominalForm::Unit,
                origin: origin(&key, definition.owner(), definition.qualified_declaration())?,
                dependencies,
                nominal: Some(NominalPayload::Unit(payload)),
            });
        }
        Some((unit_name.clone(), nodes))
    }

    /// Read clock metadata from the table admitted with these definitions.
    pub(crate) fn time_unit_scale(&self, unit: &str) -> Option<Rational> {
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
                .then(|| declared.canonical().scale().clone())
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
    Stopped(filament_exact::Stop),
}

impl From<UnitDefinitionRefusal> for UnitTableReadFailure {
    fn from(refusal: UnitDefinitionRefusal) -> Self {
        Self::Refused(refusal)
    }
}

/// A checked rational as `Rational`, only when its spelling is the reduced one:
/// a preimage carries canonical spellings, so an unreduced spelling is refused
/// rather than silently normalised.
#[doc(hidden)]
pub fn rational(value: &CheckedRational) -> Option<Rational> {
    let parsed = Rational::new(
        value.numerator.parse::<Integer>().ok()?,
        value.denominator.parse::<Integer>().ok()?,
    )
    .ok()?;
    (parsed.numerator().to_string() == *value.numerator
        && parsed.denominator().to_string() == *value.denominator)
        .then_some(parsed)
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

/// The unit table of the source-owned units `rows` select, charged to
/// `budget`. A selected row that IR already joined to the package's nodes is
/// read; the read and the graph's admission are IR's and the source route's,
/// not a second implementation.
#[doc(hidden)]
pub fn read_unit_table(
    package: &CheckedPackageV2,
    rows: &[SelectedSourceUnitRow],
    budget: &mut NativeJoinBudget,
) -> Result<UnitDefinitions, UnitTableReadFailure> {
    use UnitDefinitionRefusal::{Graph, Read, Unjoined};
    if rows.is_empty() {
        return Ok(UnitDefinitions::default());
    }
    let wire = wire_graph(package).map_err(|_| Graph)?;
    let key = |id: &filament_contract_model::CheckedNodeId| -> Result<NodeKey, _> {
        wire.key(id).map_err(|_| Graph)
    };
    let mut declared = Vec::new();
    for row in rows {
        let node = package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == row.structural_node)
            .ok_or(Unjoined)?;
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
    }
    let requested: Vec<_> = rows.iter().map(|row| row.structural_node.clone()).collect();
    let read = package
        .read_unit_definition(&requested, &declared, budget)
        .map_err(|refusal| match refusal.stop {
            Some(stop) => UnitTableReadFailure::Stopped(stop),
            None => Read(refusal.code).into(),
        })?;
    let mut dimensions = Vec::new();
    for dimension in &read.dimensions {
        let mut terms = Vec::new();
        for term in dimension.terms {
            terms.push((
                key(&term.dimension_node_id)?,
                term.exponent.parse::<Integer>().map_err(|_| Graph)?,
            ));
        }
        terms.sort_by(|left, right| left.0.cmp(&right.0));
        // A dimension no selected source owns is not in the owner selection.
        let owner = owner(package.name(), dimension.node.owner.as_ref()).ok_or(Graph)?;
        let qualified = name(dimension.node.declaration.as_ref()).ok_or(Graph)?;
        let preimage = if dimension.base {
            DimensionPreimage::new(owner, qualified, terms)
        } else {
            DimensionPreimage::new_derived(owner, qualified, terms)
        }
        .map_err(|_| Graph)?;
        dimensions.push((preimage, key(&dimension.node.node_id)?));
    }
    let mut units = Vec::new();
    for unit in &read.units {
        let owner = owner(package.name(), unit.node.owner.as_ref()).ok_or(Graph)?;
        let target = unit.target.map(|target| key(&target.node_id)).transpose()?;
        let preimage = UnitPreimage::new(
            owner,
            name(unit.node.declaration.as_ref()).ok_or(Graph)?,
            key(&unit.dimension.node_id)?,
            target,
            &rational(unit.scale).ok_or(Graph)?,
            &rational(unit.offset).ok_or(Graph)?,
        )
        .map_err(|_| Graph)?;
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
    let admitted = admit(
        dimensions.clone(),
        units.clone(),
        &OwnerSelection::new(owners.clone()),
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
/// replaces the other.
#[implements("FR-531-AC-62")]
#[doc(hidden)]
pub fn world_units(
    package: &crate::bare::BarePackage<'_>,
) -> Result<UnitTable, UnitDefinitionRefusal> {
    use filament_contract_model::{CheckedDimensionOperand, CheckedNodeKind, CheckedTerm};
    use fsl_semantics::check::EquivalenceClasses;
    use UnitDefinitionRefusal::{Disagreement, Graph};

    let mut dimensions = std::collections::BTreeMap::new();
    let mut units = std::collections::BTreeMap::new();
    let mut owners = Vec::new();
    let mut equivalences = std::collections::BTreeMap::new();
    let mut pairs = Vec::new();
    for view in std::iter::once(package).chain(package.dependency_views()) {
        for (definition, key) in &view.units.dimensions {
            if dimensions
                .insert(key.clone(), definition.clone())
                .is_some_and(|held| held != *definition)
            {
                return Err(Disagreement);
            }
        }
        for (definition, key) in &view.units.units {
            if units
                .insert(key.clone(), definition.clone())
                .is_some_and(|held| held != *definition)
            {
                return Err(Disagreement);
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
                    return Err(Graph);
                }
                wire_graph(owner)
                    .map_err(|_| Graph)?
                    .key(id)
                    .map_err(|_| Graph)
            };
            let pair = (
                resolve(first)?,
                resolve(second)?,
                rational(ratio).ok_or(Graph)?,
            );
            if view_keys.is_none() {
                view_keys = Some(wire_graph(admitted).map_err(|_| Graph)?);
            }
            let key = view_keys
                .as_ref()
                .ok_or(Graph)?
                .key(&node.node_id)
                .map_err(|_| Graph)?;
            if equivalences
                .insert(key, pair.clone())
                .is_some_and(|held| held != pair)
            {
                return Err(Disagreement);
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
    )
    .map_err(|_| Graph)?;
    let classes = EquivalenceClasses::from_pairs(&pairs);
    let graph = graph
        .with_dimension_equivalences(&classes.memberships())
        .map_err(|_| Graph)?;
    Ok(UnitTable::declared(&graph))
}

/// The unit table of the dimension and unit nodes, admitted as the source
/// route admits its units.
#[doc(hidden)]
pub fn admit(
    dimensions: Vec<(DimensionPreimage, NodeKey)>,
    units: Vec<(UnitPreimage, NodeKey)>,
    owners: &OwnerSelection,
) -> Result<UnitTable, UnitDefinitionRefusal> {
    let graph =
        admit_unit_graph(dimensions, units, owners).map_err(|_| UnitDefinitionRefusal::Graph)?;
    Ok(UnitTable::declared(&graph))
}
