// SPDX-License-Identifier: AGPL-3.0-or-later
//! The assembler's dimension and unit declarations (FR-091 "Dimension and
//! unit declarations"): every source error is reported, the unit-graph
//! topology checks run only when no other check found an error, and each
//! dimension and unit is then keyed with `nominal_key` and admitted through
//! `UnitGraph::admit`. The assembler stops at the admitted graph, which
//! keeps each node's preimage bytes; lowering builds the unit and dimension
//! nodes from them (FR-094).

use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Integer, NodeKey, Rational, Stop, StorageBox};
use fsl_forms::{DimensionForm, ExactNumberForm, ExactNumberKind, TermOperator, UnitForm};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_foundation::{Setting, Span};

use super::{AssemblyCause, AssemblyError, AssemblyLimits, TopologyFault, TopologyRetained};
use crate::check::exact_ops::Exact;
use crate::check::lowering::AdmittedModel;
use crate::check::lowering::{quantity_origin, strongly_connected, QuantityKind};
use crate::check::node_key::SourceOwner;
use crate::check::time_units::{package_unit_scale, rational, scalar_type_key};
use crate::model::domain_package::{PackageDimensionRecord, PackageUnitRecord};
use crate::value::semantic_node::{ModelSubject, NodeOwner, NominalRefusal, OwnerSelection};
use crate::value::unit::{admit_unit_graph, DimensionPreimage, UnitPreimage};
use filament_checked::key::DeclarationKey;
use filament_semantic_value::semantic_node::{InvalidSemanticGraph, SemanticGraphCause};
use filament_semantic_value::unit::UnitGraph;

/// The admitted graph and the span of each declared name by its key.
pub(super) struct Assembled {
    pub(super) graph: UnitGraph,
    pub(super) spans: BTreeMap<NodeKey, Span>,
    /// Each dimension's key and normalized base map (base-dimension key to
    /// exponent), by its declared name.
    pub(super) dimensions: BTreeMap<String, (NodeKey, BTreeMap<NodeKey, StorageBox<Integer>>)>,
    /// Each unit's dimension key, composed scale and composed offset to its
    /// canonical root, by its declared name.
    pub(super) units: BTreeMap<String, ComposedUnit>,
}

/// The source document owners and their encounter order for one assembly.
pub(super) struct SourceDocuments<'a> {
    pub(super) owners: &'a BTreeMap<String, SourceOwner>,
    pub(super) order: &'a [SourceOwner],
}

/// What the dimension and unit declarations fix before the unit-graph
/// topology is decided: each base dimension's key, each derived dimension's
/// name, and each unit's dimension with its composed edge when its target
/// chain is sound (FR-091 "Unit-graph topology": the base equivalence pairs
/// are decided before the first dimension turn).
#[derive(Debug, Default)]
pub(super) struct Provisional {
    /// Each base dimension's key, by its declared name.
    pub(super) bases: BTreeMap<String, NodeKey>,
    /// The declared name of each derived dimension.
    pub(super) derived: BTreeSet<String>,
    /// Each unit's dimension name and, when no row 1, 2, 3 or 6 defect
    /// breaks its target chain, its composed scale and offset to the root.
    pub(super) units: BTreeMap<String, (UnitDimension, Option<Composed>)>,
}

/// Why the declarations admit no unit graph.
pub(super) struct Refused {
    /// Every error found.
    pub(super) errors: Vec<AssemblyError>,
    /// Whether the errors are unit-graph topology defects, found only once
    /// every name and number resolved.
    pub(super) topology: bool,
    /// What the declarations fix regardless.
    pub(super) provisional: Provisional,
}

/// What a unit's `:` names: a dimension of this source or of an admitted
/// package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum UnitDimension {
    Source(String),
    Package(DeclarationKey),
}

/// A composed `(scale, offset)` edge to a canonical root.
pub(super) type Composed = (StorageBox<Rational>, StorageBox<Rational>);

/// A unit's dimension node and its composed edge to the canonical root of
/// that dimension: `root = scale × value + offset`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ComposedUnit {
    /// What the unit's dimension name denotes.
    pub(super) named: UnitDimension,
    /// The unit's dimension node.
    pub(crate) dimension: NodeKey,
    /// The composed scale to the root.
    pub(crate) scale: StorageBox<Rational>,
    /// The composed offset to the root.
    pub(crate) offset: StorageBox<Rational>,
}

fn error(cause: AssemblyCause, span: Span) -> AssemblyError {
    AssemblyError { cause, span }
}

/// The admission a nominal refusal is: a graph refusal is no admission, a
/// kernel stop propagates.
fn admitted<T>(result: Result<T, NominalRefusal>) -> Result<Option<T>, Stop> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(NominalRefusal::Graph(_)) => Ok(None),
        Err(NominalRefusal::Stopped(stop)) => Err(stop),
    }
}

/// Whether `value` is `1/1`.
pub(super) fn is_one(value: &Rational) -> bool {
    value.is_integer() && *value.numerator() == Integer::one()
}

/// The first declaration each name binds, and every duplicate refused.
fn index_names<'a>(
    names: impl Iterator<Item = (&'a str, Span)>,
    errors: &mut Vec<AssemblyError>,
) -> BTreeMap<&'a str, usize> {
    let mut spans: BTreeMap<&str, Vec<Span>> = BTreeMap::new();
    let mut first = BTreeMap::new();
    for (index, (name, span)) in names.enumerate() {
        first.entry(name).or_insert(index);
        spans.entry(name).or_default().push(span);
    }
    for (name, spans) in spans {
        if let [_, second, ..] = spans.as_slice() {
            errors.push(error(
                AssemblyCause::DuplicateQuantityName {
                    name: name.to_owned(),
                    spans: spans.clone(),
                },
                *second,
            ));
        }
    }
    first
}

/// The reduced value `number` writes (ADR-013 R-07), or the error it is:
/// a zero denominator, or a decimal scale above the bound.
fn reduce(
    number: &ExactNumberForm,
    limits: AssemblyLimits,
    exact: Exact<'_>,
) -> Result<StorageBox<Rational>, AssemblyError> {
    let stopped = |stop| error(AssemblyCause::Stopped(stop), number.span);
    let denominator = match number.kind {
        ExactNumberKind::Rational => number
            .second
            .to_integer(exact.bounds(), exact.storage())
            .map_err(stopped)?,
        ExactNumberKind::Decimal => {
            let scale = number
                .second
                .to_u64()
                .filter(|scale| *scale <= limits.decimal_scale);
            match scale {
                Some(scale) => Integer::power_of_ten(scale, exact.bounds(), exact.storage())
                    .map_err(stopped)?,
                None => {
                    let actual = number.second.to_u64().map_or(u128::MAX, u128::from);
                    return Err(error(
                        AssemblyCause::DecimalScaleLimit(LimitExceeded::new(
                            Setting::S3DecimalScale,
                            limits.decimal_scale,
                            actual,
                        )),
                        number.span,
                    ));
                }
            }
        }
    };
    if denominator.is_zero() {
        return Err(error(AssemblyCause::ZeroDenominator, number.span));
    }
    let numerator = number
        .first
        .to_integer(exact.bounds(), exact.storage())
        .map_err(stopped)?;
    exact
        .ratio(&numerator, &denominator)
        .and_then(|value| exact.retain(value))
        .map_err(stopped)
}

/// A base dimension a normalized map names: a base dimension of the unit,
/// by its index, or an imported one, by its key.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum BaseRef {
    Source(usize),
    Imported(NodeKey),
}

/// A unit's dimension, whether declared in this source or imported by alias.
#[derive(Clone, Debug, Eq, PartialEq)]
enum DimensionRef {
    Local(usize),
    Imported(NodeKey),
}

/// The base-dimension exponents of every dimension, indexed as `dimensions`,
/// once no cycle remains: a base dimension is itself with exponent one, a
/// derived dimension is its terms' maps, multiplied by their exponents
/// (negated after `/`) and added, with zero exponents dropped. A term naming
/// an imported dimension uses that dimension's admitted normalized map.
fn normalized(
    dimensions: &[DimensionForm],
    by_name: &BTreeMap<&str, usize>,
    imported: &Imported,
    edges: &[Vec<usize>],
    exact: Exact<'_>,
) -> Result<Vec<BTreeMap<BaseRef, StorageBox<Integer>>>, Stop> {
    let mut maps: Vec<BTreeMap<BaseRef, StorageBox<Integer>>> =
        (0..dimensions.len()).map(|_| BTreeMap::new()).collect();
    for component in strongly_connected(edges) {
        for index in component {
            let form = &dimensions[index];
            if form.terms.is_empty() {
                maps[index].insert(BaseRef::Source(index), exact.retain(Integer::one())?);
                continue;
            }
            let mut sum: BTreeMap<BaseRef, StorageBox<Integer>> = BTreeMap::new();
            for term in &form.terms {
                let named: Vec<(BaseRef, StorageBox<Integer>)> = match by_name
                    .get(term.name.name.as_str())
                {
                    Some(&named) => maps[named]
                        .iter()
                        .map(|(base, power)| (base.clone(), power.clone()))
                        .collect(),
                    None => match imported.dimensions.get(term.name.name.as_str()) {
                        Some(dimension) => dimension
                            .map
                            .iter()
                            .map(|(base, power)| (BaseRef::Imported(base.clone()), power.clone()))
                            .collect(),
                        None => continue,
                    },
                };
                let exponent = match &term.exponent {
                    Some((exponent, _)) => exponent.to_integer(exact.bounds(), exact.storage())?,
                    None => Integer::one(),
                };
                let exponent = match term.operator {
                    Some(TermOperator::Divide) => exact.neg(&exponent)?,
                    Some(TermOperator::Multiply) | None => exponent,
                };
                for (base, power) in named {
                    let added = exact.mul(&power, &exponent)?;
                    let total = match sum.get(&base) {
                        Some(entry) => exact.add(entry, &added)?,
                        None => added,
                    };
                    sum.insert(base, exact.retain(total)?);
                }
            }
            sum.retain(|_, exponent| !exponent.is_zero());
            maps[index] = sum;
        }
    }
    Ok(maps)
}

/// A dimension of an admitted domain package, which a dimension term of
/// the unit names as `Alias::Name` (FR-142: an imported node, whose
/// definition and units count as admitted).
#[derive(Clone, Debug)]
pub(super) struct ImportedDimension {
    /// Its node key.
    pub(super) key: NodeKey,
    /// Its FCD identity.
    pub(super) identity: String,
    /// Its declaration in its package.
    pub(super) declaration: DeclarationKey,
    /// Its normalized base map over imported base keys.
    pub(super) map: BTreeMap<NodeKey, StorageBox<Integer>>,
    /// Whether its package declares a unit of it.
    pub(super) has_unit: bool,
    /// Root units admitted with this dimension, in package declaration order.
    pub(super) roots: Vec<ImportedUnit>,
    /// Its model selection's span, where a refusal of it is located.
    pub(super) selection: Span,
    /// The package dimensions its terms name, by `Alias::Name`.
    pub(super) terms: Vec<String>,
    /// Its place in the selections' order, then in its package's order.
    pub(super) order: usize,
}

/// A unit node admitted with a selected domain package.
#[derive(Clone, Debug)]
pub(super) struct ImportedUnit {
    /// The structural node key.
    pub(super) key: NodeKey,
    /// The unit's FCD identity.
    pub(super) identity: String,
    /// The dimension node this unit belongs to.
    pub(super) dimension: NodeKey,
    /// The composed scale to the canonical root.
    pub(super) root_scale: StorageBox<Rational>,
    /// The composed offset to the canonical root.
    pub(super) root_offset: StorageBox<Rational>,
}

/// The dimensions of the unit's admitted domain packages, by `Alias::Name`,
/// and each package base dimension's preimage by its key.
#[derive(Default)]
pub(super) struct Imported {
    pub(super) dimensions: BTreeMap<String, ImportedDimension>,
    /// Imported unit nodes, by `Alias::name`.
    pub(super) units: BTreeMap<String, ImportedUnit>,
    dimensions_by_key: BTreeMap<NodeKey, DimensionPreimage>,
    unit_nodes: Vec<(UnitPreimage, NodeKey)>,
    owners: Vec<NodeOwner>,
}

impl Imported {
    /// The dimensions of `models`, each selected at the matching span of
    /// `selections`, admitted under `exact`'s bounds.
    pub(super) fn new(models: &[(AdmittedModel, Span)], exact: Exact<'_>) -> Result<Self, Stop> {
        let mut imported = Self::default();
        for (model, selection) in models {
            let Some(alias) = model.alias() else { continue };
            let mut dimension_keys = BTreeMap::new();
            for dimension in &model.dimensions {
                let Some((key, map, preimage)) =
                    package_dimension(model, dimension, &mut Vec::new(), exact)?
                else {
                    continue;
                };
                imported.owners.push(preimage.owner().clone());
                imported.dimensions_by_key.insert(key.clone(), preimage);
                dimension_keys.insert(dimension.key.clone(), key.clone());
                imported.dimensions.insert(
                    format!("{alias}::{}", dimension.name),
                    ImportedDimension {
                        key,
                        identity: dimension.key.node.clone(),
                        declaration: dimension.key.clone(),
                        map,
                        has_unit: model
                            .units
                            .iter()
                            .any(|unit| unit.dimension == dimension.key),
                        roots: Vec::new(),
                        selection: *selection,
                        terms: dimension
                            .terms
                            .iter()
                            .filter_map(|(term, _)| {
                                let named = model.dimensions.iter().find(|d| &d.key == term)?;
                                Some(format!("{alias}::{}", named.name))
                            })
                            .collect(),
                        order: imported.dimensions.len(),
                    },
                );
            }
            for unit in &model.units {
                let Some(dimension) = dimension_keys.get(&unit.dimension).cloned() else {
                    continue;
                };
                let Some((preimage, key)) = package_unit_preimage(model, unit, &dimension, exact)?
                else {
                    continue;
                };
                let node_owner = preimage.owner().clone();
                let Some((root_scale, root_offset)) =
                    package_unit_scale(unit, &model.units, exact)?
                else {
                    continue;
                };
                let (root_scale, root_offset) =
                    (exact.retain(root_scale)?, exact.retain(root_offset)?);
                if unit.target.is_none() {
                    for imported_dimension in imported
                        .dimensions
                        .values_mut()
                        .filter(|d| d.identity == unit.dimension.node)
                    {
                        if !imported_dimension.roots.iter().any(|root| root.key == key) {
                            imported_dimension.roots.push(ImportedUnit {
                                key: key.clone(),
                                identity: unit.key.node.clone(),
                                dimension: dimension.clone(),
                                root_scale: root_scale.clone(),
                                root_offset: root_offset.clone(),
                            });
                        }
                    }
                }
                imported.owners.push(node_owner);
                if !imported
                    .unit_nodes
                    .iter()
                    .any(|(_, existing)| existing == &key)
                {
                    imported.unit_nodes.push((preimage, key.clone()));
                }
                imported.units.insert(
                    format!("{alias}::{}", unit.name),
                    ImportedUnit {
                        key,
                        identity: unit.key.node.clone(),
                        dimension,
                        root_scale,
                        root_offset,
                    },
                );
            }
        }
        Ok(imported)
    }
}

/// A package unit's preimage and node key over its dimension's node key.
/// `None` for a unit whose numbers or identity intake refuses.
fn package_unit_preimage(
    model: &AdmittedModel,
    unit: &PackageUnitRecord,
    dimension: &NodeKey,
    exact: Exact<'_>,
) -> Result<Option<(UnitPreimage, NodeKey)>, Stop> {
    let (Some(scale), Some(offset)) = (
        rational(&unit.scale, exact)?,
        rational(&unit.offset, exact)?,
    ) else {
        return Ok(None);
    };
    let target = match &unit.target {
        Some(target) => Some(scalar_type_key(target, "unit", exact)?),
        None => None,
    };
    let node_owner = NodeOwner::Model(ModelSubject {
        identity: model.selection().identity.clone(),
        node: unit.key.node.clone(),
    });
    let Some(preimage) = admitted(UnitPreimage::new(
        node_owner,
        vec![unit.name.clone()],
        dimension.clone(),
        target,
        (&scale, &offset),
        exact.bounds(),
        exact.storage(),
    ))?
    else {
        return Ok(None);
    };
    let key = preimage.key(exact.bounds(), exact.storage())?;
    Ok(Some((preimage, key)))
}

/// The node key of the unit `unit` an admitted domain package declares,
/// computed under `exact`'s bounds.
pub(crate) fn package_unit_key(
    model: &AdmittedModel,
    unit: &PackageUnitRecord,
    exact: Exact<'_>,
) -> Result<Option<NodeKey>, Stop> {
    let Some(dimension) = model
        .dimensions
        .iter()
        .find(|dimension| dimension.key == unit.dimension)
    else {
        return Ok(None);
    };
    let Some((dimension_key, _, _)) = package_dimension(model, dimension, &mut Vec::new(), exact)?
    else {
        return Ok(None);
    };
    Ok(package_unit_preimage(model, unit, &dimension_key, exact)?.map(|(_, key)| key))
}

/// A package dimension's key, normalized base map and preimage: a base
/// dimension is keyed over its name, a derived one over its normalized
/// terms, each term's map multiplied by its exponent. `None` for a term
/// naming no dimension of the package, or a cycle, which intake refuses.
pub(crate) fn package_dimension(
    model: &AdmittedModel,
    dimension: &PackageDimensionRecord,
    visiting: &mut Vec<DeclarationKey>,
    exact: Exact<'_>,
) -> Result<Option<PackageDimension>, Stop> {
    match fold(
        &mut DimensionWalk {
            model,
            visiting,
            exact,
        },
        DimensionNode::Declared(dimension),
    ) {
        Ok(dimension) => Ok(Some(dimension)),
        Err(None) => Ok(None),
        Err(Some(stop)) => Err(stop),
    }
}

/// A package dimension's key, normalized base map and preimage.
pub(crate) type PackageDimension = (
    NodeKey,
    BTreeMap<NodeKey, StorageBox<Integer>>,
    DimensionPreimage,
);

/// A dimension the walk of [`package_dimension`] enters: the one asked for,
/// or a term's declaration key, found among the package's dimensions when
/// the walk enters it.
#[derive(Clone, Copy)]
enum DimensionNode<'a> {
    Declared(&'a PackageDimensionRecord),
    Term(&'a DeclarationKey),
}

/// What [`package_dimension`] computes, on the heap stack of [`fold`]: a
/// term naming no dimension, or a cycle, ends the walk (`Err(None)`), with
/// `visiting` left as the recursive body left it; a kernel stop ends it as
/// `Err(Some(stop))`.
struct DimensionWalk<'a, 'e> {
    model: &'a AdmittedModel,
    visiting: &'a mut Vec<DeclarationKey>,
    exact: Exact<'e>,
}

impl<'a> Fold for DimensionWalk<'a, '_> {
    type Node = DimensionNode<'a>;
    /// The dimension the node is, kept to combine its terms at its exit.
    type Frame = &'a PackageDimensionRecord;
    type Out = PackageDimension;
    type Err = Option<Stop>;

    fn enter(
        &mut self,
        node: DimensionNode<'a>,
        kids: &mut Kids<'_, '_, DimensionNode<'a>>,
    ) -> Result<Entered<&'a PackageDimensionRecord, Self::Out>, Option<Stop>> {
        let dimension = match node {
            DimensionNode::Declared(dimension) => dimension,
            DimensionNode::Term(term) => {
                let model = self.model;
                model
                    .dimensions
                    .iter()
                    .find(|d| &d.key == term)
                    .ok_or(None)?
            }
        };
        if self.visiting.contains(&dimension.key) {
            return Err(None);
        }
        self.visiting.push(dimension.key.clone());
        kids.extend(
            dimension
                .terms
                .iter()
                .map(|(term, _)| DimensionNode::Term(term)),
        );
        Ok(Entered::Open(dimension))
    }

    fn exit(
        &mut self,
        dimension: &'a PackageDimensionRecord,
        kids: &mut [Self::Out],
    ) -> Result<Self::Out, Option<Stop>> {
        let exact = self.exact;
        let owner = NodeOwner::Model(ModelSubject {
            identity: self.model.selection().identity.clone(),
            node: dimension.key.node.clone(),
        });
        let mut map: BTreeMap<NodeKey, StorageBox<Integer>> = BTreeMap::new();
        for ((_, exponent), (_, term_map, _)) in dimension.terms.iter().zip(kids.iter_mut()) {
            for (base, power) in std::mem::take(term_map) {
                let added = exact.mul(&power, exponent)?;
                let total = match map.get(&base) {
                    Some(entry) => exact.add(entry, &added)?,
                    None => added,
                };
                map.insert(base, exact.retain(total)?);
            }
        }
        self.visiting.pop();
        map.retain(|_, exponent| !exponent.is_zero());
        let terms = exponent_terms(&map, exact)?;
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let preimage = admitted(if dimension.base {
            DimensionPreimage::new(owner, vec![dimension.name.clone()], terms, bounds, storage)
        } else {
            DimensionPreimage::new_derived(
                owner,
                vec![dimension.name.clone()],
                terms,
                bounds,
                storage,
            )
        })?
        .ok_or(None)?;
        let key = preimage.key(bounds, storage)?;
        if dimension.base {
            map.insert(key.clone(), exact.retain(Integer::one())?);
        }
        Ok((key, map, preimage))
    }
}

/// The `(base, exponent)` terms of `map`, each exponent copied.
fn exponent_terms(
    map: &BTreeMap<NodeKey, StorageBox<Integer>>,
    exact: Exact<'_>,
) -> Result<Vec<(NodeKey, Integer)>, Stop> {
    map.iter()
        .map(|(key, exponent)| Ok((key.clone(), exact.copy(exponent)?)))
        .collect()
}

/// What `dimensions` and `units` fix before the topology is decided.
#[allow(clippy::too_many_arguments)] // the declarations as resolved so far
fn provisional(
    dimensions: &[DimensionForm],
    units: &[UnitForm],
    unit_dimension: &[Option<usize>],
    unit_edges: &[Vec<usize>],
    unknown_target: &[bool],
    scales: &[Option<StorageBox<Rational>>],
    offsets: &[Option<StorageBox<Rational>>],
    owner: &SourceOwner,
    owners: &BTreeMap<String, SourceOwner>,
    imported: &Imported,
    package_name: &str,
    exact: Exact<'_>,
) -> Result<Provisional, Stop> {
    let mut fixed = Provisional::default();
    for form in dimensions {
        let name = form.name.name.clone();
        if !form.terms.is_empty() {
            fixed.derived.insert(name);
            continue;
        }
        let preimage = admitted(DimensionPreimage::new(
            owners.get(&name).unwrap_or(owner).node_owner(package_name),
            vec![name.clone()],
            Vec::new(),
            exact.bounds(),
            exact.storage(),
        ))?;
        if let Some(preimage) = preimage {
            let key = preimage.key(exact.bounds(), exact.storage())?;
            fixed.bases.entry(name).or_insert(key);
        }
    }
    for (index, form) in units.iter().enumerate() {
        let composed = compose(
            index,
            unit_dimension,
            unit_edges,
            unknown_target,
            scales,
            offsets,
            exact,
        )?;
        fixed.units.entry(form.name.name.clone()).or_insert((
            match imported.dimensions.get(&form.dimension.name) {
                Some(dimension) => UnitDimension::Package(dimension.declaration.clone()),
                None => UnitDimension::Source(form.dimension.name.clone()),
            },
            composed,
        ));
    }
    Ok(fixed)
}

/// Unit `index`'s composed edge to its root along its target chain, or
/// `None` when a zero or unreduced scale, an unresolved target, a target of
/// another dimension or a cycle breaks the chain.
fn compose(
    index: usize,
    unit_dimension: &[Option<usize>],
    unit_edges: &[Vec<usize>],
    unknown_target: &[bool],
    scales: &[Option<StorageBox<Rational>>],
    offsets: &[Option<StorageBox<Rational>>],
    exact: Exact<'_>,
) -> Result<Option<Composed>, Stop> {
    let Some(&Some(dimension)) = unit_dimension.get(index) else {
        return Ok(None);
    };
    let mut chain = vec![index];
    let mut at = index;
    while let Some(&target) = unit_edges.get(at).and_then(|edges| edges.first()) {
        if chain.contains(&target) || unit_dimension.get(target) != Some(&Some(dimension)) {
            return Ok(None);
        }
        chain.push(target);
        at = target;
    }
    if unknown_target.get(at) != Some(&false) {
        return Ok(None);
    }
    // Fold from the root: `root = s_t × (s × v + o) + o_t`.
    let mut scale = exact.rational_one()?;
    let mut offset = exact.of_integer(&Integer::zero())?;
    for unit in chain.iter().rev() {
        let (Some(Some(unit_scale)), Some(Some(unit_offset))) =
            (scales.get(*unit), offsets.get(*unit))
        else {
            return Ok(None);
        };
        if unit_scale.is_zero() {
            return Ok(None);
        }
        offset = exact.rational_add(&exact.rational_mul(&scale, unit_offset)?, &offset)?;
        scale = exact.rational_mul(&scale, unit_scale)?;
    }
    Ok(Some((exact.retain(scale)?, exact.retain(offset)?)))
}

/// A node of FR-142's turn list: a local dimension, or a dimension of an
/// admitted domain package by `Alias::Name`.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Turn {
    Local(usize),
    Imported(String),
}

/// What the unit-graph topology check reads, once every name that types a
/// unit and every number resolved.
struct Walk<'a> {
    dimensions: &'a [DimensionForm],
    units: &'a [UnitForm],
    dimension_names: &'a [&'a str],
    dimension_spans: &'a [Span],
    /// The rank of each dimension's source document in request order.
    dimension_documents: &'a [usize],
    /// The rank of each unit's source document in request order.
    unit_documents: &'a [usize],
    unit_names: &'a [&'a str],
    unit_spans: &'a [Span],
    dimension_index: &'a BTreeMap<&'a str, usize>,
    /// Each dimension's local term edges, in term order.
    dimension_edges: &'a [Vec<usize>],
    /// Whether a dimension has a term naming no dimension.
    unknown_term: &'a [bool],
    unit_dimension: &'a [DimensionRef],
    unit_edges: &'a [Vec<usize>],
    package_targets: &'a [Option<ImportedUnit>],
    /// Whether a unit's target names no unit.
    unknown_target: &'a [bool],
    scales: &'a [StorageBox<Rational>],
    offsets: &'a [StorageBox<Rational>],
    imported: &'a Imported,
    maps: &'a [BTreeMap<BaseRef, StorageBox<Integer>>],
    exact: Exact<'a>,
}

impl Walk<'_> {
    fn topology(
        &self,
        fault: TopologyFault,
        retained: Vec<TopologyRetained>,
        span: Span,
    ) -> AssemblyError {
        error(AssemblyCause::UnitGraphTopology { fault, retained }, span)
    }

    /// FR-142's turn list: a local dimension takes its turn at its own
    /// declaration; a dimension of an admitted package takes its turn the
    /// first time a declaration reaches it, before that declaration and
    /// before the nodes reached through its terms; the package dimensions
    /// no declaration reached follow, in the order of their selections.
    fn turns(&self) -> Vec<Turn> {
        enum Declaration {
            Dimension(usize),
            Unit(usize),
        }
        let mut declarations: Vec<((usize, usize), Declaration)> = self
            .dimension_spans
            .iter()
            .enumerate()
            .map(|(index, span)| {
                (
                    (self.dimension_documents[index], span.start),
                    Declaration::Dimension(index),
                )
            })
            .chain(self.unit_spans.iter().enumerate().map(|(index, span)| {
                (
                    (self.unit_documents[index], span.start),
                    Declaration::Unit(index),
                )
            }))
            .collect();
        // Source order: the documents as the request lists them, then the
        // byte offset within a document.
        declarations.sort_by_key(|(position, _)| *position);

        let mut turns = Vec::new();
        let mut reached: BTreeSet<Turn> = BTreeSet::new();
        // The nodes a declaration mentions, in mention order, expanded once
        // depth-first through their own terms.
        let mut mention = |roots: Vec<Turn>, turns: &mut Vec<Turn>| {
            let mut stack: Vec<Turn> = roots.into_iter().rev().collect();
            while let Some(node) = stack.pop() {
                if !reached.insert(node.clone()) {
                    continue;
                }
                let children: Vec<Turn> = match &node {
                    Turn::Local(index) => self.dimensions[*index]
                        .terms
                        .iter()
                        .filter_map(|term| self.named(&term.name.name))
                        .collect(),
                    Turn::Imported(name) => {
                        let Some(dimension) = self.imported.dimensions.get(name.as_str()) else {
                            continue;
                        };
                        turns.push(node.clone());
                        dimension
                            .terms
                            .iter()
                            .map(|term| Turn::Imported(term.clone()))
                            .collect()
                    }
                };
                stack.extend(children.into_iter().rev());
            }
        };
        for (_, declaration) in &declarations {
            match declaration {
                Declaration::Dimension(index) => {
                    let terms = self.dimensions[*index]
                        .terms
                        .iter()
                        .filter_map(|term| self.named(&term.name.name))
                        .collect();
                    mention(terms, &mut turns);
                    turns.push(Turn::Local(*index));
                }
                Declaration::Unit(index) => {
                    let mut roots = self.dimension_turns(&self.unit_dimension[*index]);
                    if let Some(&target) = self.unit_edges[*index].first() {
                        roots.extend(self.dimension_turns(&self.unit_dimension[target]));
                    } else if let Some(target) = &self.package_targets[*index] {
                        roots.extend(
                            self.dimension_turns(&DimensionRef::Imported(target.dimension.clone())),
                        );
                    }
                    mention(roots, &mut turns);
                }
            }
        }
        let mut rest: Vec<(&String, usize)> = self
            .imported
            .dimensions
            .iter()
            .map(|(name, dimension)| (name, dimension.order))
            .collect();
        rest.sort_by_key(|(_, order)| *order);
        for (name, _) in rest {
            let node = Turn::Imported(name.clone());
            if reached.insert(node.clone()) {
                turns.push(node);
            }
        }
        turns
    }

    /// The node a dimension name denotes, when it names one.
    fn named(&self, name: &str) -> Option<Turn> {
        match self.dimension_index.get(name) {
            Some(&index) => Some(Turn::Local(index)),
            None => self
                .imported
                .dimensions
                .contains_key(name)
                .then(|| Turn::Imported(name.to_owned())),
        }
    }

    fn dimension_turns(&self, dimension: &DimensionRef) -> Vec<Turn> {
        match dimension {
            DimensionRef::Local(index) => vec![Turn::Local(*index)],
            DimensionRef::Imported(key) => self
                .imported
                .dimensions
                .iter()
                .find(|(_, dimension)| &dimension.key == key)
                .map(|(name, _)| vec![Turn::Imported(name.clone())])
                .unwrap_or_default(),
        }
    }

    fn retained_dimension(&self, dimension: &DimensionRef) -> Result<TopologyRetained, Stop> {
        Ok(match dimension {
            DimensionRef::Local(index) => TopologyRetained::Dimension {
                name: self.dimension_names[*index].to_owned(),
                key: None,
            },
            DimensionRef::Imported(key) => {
                match self
                    .imported
                    .dimensions
                    .values()
                    .find(|dimension| &dimension.key == key)
                {
                    Some(dimension) => TopologyRetained::Dimension {
                        name: dimension.identity.clone(),
                        key: Some(key.clone()),
                    },
                    None => TopologyRetained::Dimension {
                        name: self.exact.key_text(key)?,
                        key: Some(key.clone()),
                    },
                }
            }
        })
    }

    /// The topology error retaining `retained`, or the stop met while
    /// retaining it.
    fn topology_retaining(
        &self,
        fault: TopologyFault,
        retained: Vec<Result<TopologyRetained, Stop>>,
        span: Span,
    ) -> AssemblyError {
        match retained.into_iter().collect() {
            Ok(retained) => self.topology(fault, retained, span),
            Err(stop) => error(AssemblyCause::Stopped(stop), span),
        }
    }

    /// The first defect of the first node in turn-list order that has one.
    fn first_defect(&self) -> Option<AssemblyError> {
        let components = strongly_connected(self.dimension_edges);
        let mut component_of = vec![0; self.dimensions.len()];
        let mut cyclic = vec![false; self.dimensions.len()];
        for (number, component) in components.iter().enumerate() {
            let loops = component.len() > 1
                || component
                    .first()
                    .is_some_and(|member| self.dimension_edges[*member].contains(member));
            for &member in component {
                component_of[member] = number;
                cyclic[member] = loops;
            }
        }
        // A dimension that has a cycle, an unknown term, or a term that
        // reaches one has no normalized map.
        let mut mapless = vec![false; self.dimensions.len()];
        for component in &components {
            let broken = component.iter().any(|&member| {
                cyclic[member]
                    || self.unknown_term[member]
                    || self.dimension_edges[member]
                        .iter()
                        .any(|&term| mapless[term])
            });
            for &member in component {
                mapless[member] = broken;
            }
        }
        let unit_components = strongly_connected(self.unit_edges);
        let mut unit_cyclic = vec![false; self.units.len()];
        for component in &unit_components {
            let loops = component.len() > 1
                || component
                    .first()
                    .is_some_and(|member| self.unit_edges[*member].contains(member));
            if loops {
                for &member in component {
                    unit_cyclic[member] = true;
                }
            }
        }
        let context = Context {
            components: &components,
            component_of: &component_of,
            cyclic: &cyclic,
            mapless: &mapless,
            unit_cyclic: &unit_cyclic,
        };
        self.turns().into_iter().find_map(|turn| match turn {
            Turn::Local(index) => self.local_turn(index, &context),
            Turn::Imported(name) => self.imported_turn(&name, &context),
        })
    }

    /// The first local unit, in source order, whose dimension has a normalized
    /// map carrying `base`.
    fn carrier(&self, base: &BaseRef, context: &Context<'_>) -> Option<usize> {
        (0..self.units.len()).find(|&unit| match &self.unit_dimension[unit] {
            DimensionRef::Local(dimension) => {
                !context.mapless[*dimension] && self.maps[*dimension].contains_key(base)
            }
            DimensionRef::Imported(key) => self
                .imported
                .dimensions
                .values()
                .find(|dimension| &dimension.key == key)
                .is_some_and(|dimension| match base {
                    BaseRef::Imported(base) => dimension.map.contains_key(base),
                    BaseRef::Source(_) => false,
                }),
        })
    }

    fn imported_turn(&self, name: &str, context: &Context<'_>) -> Option<AssemblyError> {
        let dimension = self.imported.dimensions.get(name)?;
        let local: Vec<usize> = (0..self.units.len())
            .filter(|&unit| {
                self.unit_dimension[unit] == DimensionRef::Imported(dimension.key.clone())
            })
            .collect();
        let base = dimension.map.len() == 1 && dimension.map.contains_key(&dimension.key);
        if base && !dimension.has_unit && local.is_empty() {
            let unit = self.carrier(&BaseRef::Imported(dimension.key.clone()), context)?;
            return Some(error(
                AssemblyCause::UnanchoredBaseDimension {
                    dimension: dimension.identity.clone(),
                    unit: self.unit_names[unit].to_owned(),
                },
                dimension.selection,
            ));
        }
        for &unit in &local {
            if self.scales[unit].is_zero() {
                return Some(self.topology(
                    TopologyFault::ZeroScale,
                    vec![
                        TopologyRetained::Unit {
                            name: self.unit_names[unit].to_owned(),
                            key: None,
                        },
                        TopologyRetained::Scale(self.scales[unit].clone()),
                    ],
                    self.unit_spans[unit],
                ));
            }
            if self.unknown_target[unit] {
                let target = self.units[unit].target.as_ref()?;
                return Some(self.topology(
                    TopologyFault::UnknownTarget,
                    vec![
                        TopologyRetained::Unit {
                            name: self.unit_names[unit].to_owned(),
                            key: None,
                        },
                        TopologyRetained::TargetName(target.name.clone()),
                    ],
                    target.span,
                ));
            }
            let target_dimension = self.unit_edges[unit]
                .first()
                .map(|target| self.unit_dimension[*target].clone())
                .or_else(|| {
                    self.package_targets[unit]
                        .as_ref()
                        .map(|target| DimensionRef::Imported(target.dimension.clone()))
                });
            if let Some(target_dimension) = target_dimension {
                if target_dimension != DimensionRef::Imported(dimension.key.clone()) {
                    let target_name = self.units[unit].target.as_ref().map_or_else(
                        || self.unit_names[unit].to_owned(),
                        |target| target.name.clone(),
                    );
                    return Some(self.topology_retaining(
                        TopologyFault::CrossDimensionTarget,
                        vec![
                            Ok(TopologyRetained::Unit {
                                name: self.unit_names[unit].to_owned(),
                                key: None,
                            }),
                            Ok(TopologyRetained::TargetName(target_name)),
                            Ok(TopologyRetained::Dimension {
                                name: dimension.identity.clone(),
                                key: Some(dimension.key.clone()),
                            }),
                            self.retained_dimension(&target_dimension),
                        ],
                        self.unit_spans[unit],
                    ));
                }
            }
        }
        let mut roots: Vec<TopologyRetained> = dimension
            .roots
            .iter()
            .map(|root| TopologyRetained::Unit {
                name: root.identity.clone(),
                key: Some(root.key.clone()),
            })
            .collect();
        let local_roots: Vec<usize> = local
            .iter()
            .copied()
            .filter(|&unit| {
                self.units[unit].target.is_none() && self.package_targets[unit].is_none()
            })
            .collect();
        roots.extend(local_roots.iter().map(|root| TopologyRetained::Unit {
            name: self.unit_names[*root].to_owned(),
            key: None,
        }));
        if roots.len() > 1 {
            let mut retained = vec![TopologyRetained::Dimension {
                name: dimension.identity.clone(),
                key: Some(dimension.key.clone()),
            }];
            retained.extend(roots);
            return Some(self.topology(TopologyFault::TwoRoots, retained, dimension.selection));
        }
        if dimension.roots.is_empty() {
            if let Some(&root) = local_roots.first() {
                if !is_one(&self.scales[root]) || !self.offsets[root].is_zero() {
                    return Some(self.topology(
                        TopologyFault::NonIdentityRoot,
                        vec![
                            TopologyRetained::Unit {
                                name: self.unit_names[root].to_owned(),
                                key: None,
                            },
                            TopologyRetained::Scale(self.scales[root].clone()),
                            TopologyRetained::Offset(self.offsets[root].clone()),
                        ],
                        self.unit_spans[root],
                    ));
                }
            }
        }
        let least = local
            .iter()
            .copied()
            .find(|&unit| context.unit_cyclic[unit])?;
        let mut retained = Vec::new();
        let mut at = least;
        while let Some(&target) = self.unit_edges[at].first() {
            retained.push(TopologyRetained::Edge {
                from: self.unit_names[at].to_owned(),
                to: self.unit_names[target].to_owned(),
            });
            at = target;
            if at == least {
                break;
            }
        }
        Some(self.topology(TopologyFault::TargetCycle, retained, dimension.selection))
    }

    fn local_turn(&self, index: usize, context: &Context<'_>) -> Option<AssemblyError> {
        let form = &self.dimensions[index];
        // Step (-1): the dimension's own terms.
        for term in &form.terms {
            if self.named(&term.name.name).is_none() {
                return Some(error(
                    AssemblyCause::UnresolvedDimensionTerm {
                        dimension: self.dimension_names[index].to_owned(),
                        term: term.name.name.clone(),
                    },
                    term.name.span,
                ));
            }
        }
        if context.cyclic[index] {
            return Some(error(
                AssemblyCause::QuantityCycle {
                    edges: self.dimension_cycle(index, context),
                },
                self.dimension_spans[index],
            ));
        }
        let local: Vec<usize> = (0..self.units.len())
            .filter(|&unit| self.unit_dimension[unit] == DimensionRef::Local(index))
            .collect();
        // Step (0): a base dimension no unit anchors.
        if form.terms.is_empty() && local.is_empty() {
            let unit = self.carrier(&BaseRef::Source(index), context)?;
            return Some(error(
                AssemblyCause::UnanchoredBaseDimension {
                    dimension: self.dimension_names[index].to_owned(),
                    unit: self.unit_names[unit].to_owned(),
                },
                self.dimension_spans[index],
            ));
        }
        // Rows 1 to 3, unit by unit in source order.
        for &unit in &local {
            if self.scales[unit].is_zero() {
                return Some(self.topology(
                    TopologyFault::ZeroScale,
                    vec![
                        TopologyRetained::Unit {
                            name: self.unit_names[unit].to_owned(),
                            key: None,
                        },
                        TopologyRetained::Scale(self.scales[unit].clone()),
                    ],
                    self.unit_spans[unit],
                ));
            }
            if self.unknown_target[unit] {
                let target = self.units[unit].target.as_ref()?;
                return Some(self.topology(
                    TopologyFault::UnknownTarget,
                    vec![
                        TopologyRetained::Unit {
                            name: self.unit_names[unit].to_owned(),
                            key: None,
                        },
                        TopologyRetained::TargetName(target.name.clone()),
                    ],
                    target.span,
                ));
            }
            if let Some(&target) = self.unit_edges[unit].first() {
                if self.unit_dimension[target] != DimensionRef::Local(index) {
                    return Some(self.topology_retaining(
                        TopologyFault::CrossDimensionTarget,
                        vec![
                            Ok(TopologyRetained::Unit {
                                name: self.unit_names[unit].to_owned(),
                                key: None,
                            }),
                            Ok(TopologyRetained::TargetName(
                                self.unit_names[target].to_owned(),
                            )),
                            self.retained_dimension(&self.unit_dimension[unit]),
                            self.retained_dimension(&self.unit_dimension[target]),
                        ],
                        self.unit_spans[unit],
                    ));
                }
            } else if let Some(target) = &self.package_targets[unit] {
                let target_dimension = DimensionRef::Imported(target.dimension.clone());
                if self.unit_dimension[unit] != target_dimension {
                    return Some(self.topology_retaining(
                        TopologyFault::CrossDimensionTarget,
                        vec![
                            Ok(TopologyRetained::Unit {
                                name: self.unit_names[unit].to_owned(),
                                key: None,
                            }),
                            Ok(TopologyRetained::TargetName(
                                self.units[unit].target.as_ref().map_or_else(
                                    || target.identity.clone(),
                                    |name| name.name.clone(),
                                ),
                            )),
                            self.retained_dimension(&self.unit_dimension[unit]),
                            self.retained_dimension(&target_dimension),
                        ],
                        self.unit_spans[unit],
                    ));
                }
            }
        }
        // Rows 4 and 5: the targetless units.
        let roots: Vec<usize> = local
            .iter()
            .copied()
            .filter(|&unit| {
                self.units[unit].target.is_none() && self.package_targets[unit].is_none()
            })
            .collect();
        match roots.as_slice() {
            [] => {}
            [root] => {
                if !is_one(&self.scales[*root]) || !self.offsets[*root].is_zero() {
                    return Some(self.topology(
                        TopologyFault::NonIdentityRoot,
                        vec![
                            TopologyRetained::Unit {
                                name: self.unit_names[*root].to_owned(),
                                key: None,
                            },
                            TopologyRetained::Scale(self.scales[*root].clone()),
                            TopologyRetained::Offset(self.offsets[*root].clone()),
                        ],
                        self.unit_spans[*root],
                    ));
                }
            }
            [_, second, ..] => {
                let mut retained = vec![TopologyRetained::Dimension {
                    name: self.dimension_names[index].to_owned(),
                    key: None,
                }];
                retained.extend(roots.iter().map(|root| TopologyRetained::Unit {
                    name: self.unit_names[*root].to_owned(),
                    key: None,
                }));
                return Some(self.topology(
                    TopologyFault::TwoRoots,
                    retained,
                    self.unit_spans[*second],
                ));
            }
        }
        // Row 6: the cycle that holds the least cyclic unit.
        let least = local
            .iter()
            .copied()
            .find(|&unit| context.unit_cyclic[unit])?;
        let mut edges = Vec::new();
        let mut at = least;
        while let Some(&target) = self.unit_edges[at].first() {
            edges.push(TopologyRetained::Edge {
                from: self.unit_names[at].to_owned(),
                to: self.unit_names[target].to_owned(),
            });
            at = target;
            if at == least {
                break;
            }
        }
        Some(error(
            AssemblyCause::UnitGraphTopology {
                fault: TopologyFault::TargetCycle,
                retained: edges,
            },
            self.unit_spans[least],
        ))
    }

    /// The term edges of the cycle `member` belongs to, in order from the
    /// cycle's dimension declared first.
    fn dimension_cycle(&self, member: usize, context: &Context<'_>) -> Vec<(String, String)> {
        let component = &context.components[context.component_of[member]];
        let Some(&first) = component.iter().min() else {
            return Vec::new();
        };
        let mut edges = Vec::new();
        let mut seen: BTreeSet<(usize, usize)> = BTreeSet::new();
        let mut visited = BTreeSet::from([first]);
        let mut stack = vec![(first, 0_usize)];
        while let Some((node, next)) = stack.pop() {
            let Some(&target) = self.dimension_edges[node].get(next) else {
                continue;
            };
            stack.push((node, next + 1));
            if context.component_of[target] != context.component_of[member] {
                continue;
            }
            if seen.insert((node, target)) {
                edges.push((
                    self.dimension_names[node].to_owned(),
                    self.dimension_names[target].to_owned(),
                ));
            }
            if visited.insert(target) {
                stack.push((target, 0));
            }
        }
        edges
    }
}

/// What the dimension graph and the unit graph decide before the walk.
struct Context<'a> {
    components: &'a [Vec<usize>],
    component_of: &'a [usize],
    cyclic: &'a [bool],
    mapless: &'a [bool],
    unit_cyclic: &'a [bool],
}

/// The dimensions and units of one unit, admitted (FR-091 "Dimension and
/// unit declarations"), or every error found.
#[allow(clippy::too_many_arguments)]
pub(super) fn assemble(
    dimensions: &[DimensionForm],
    units: &[UnitForm],
    imported: &Imported,
    owner: &SourceOwner,
    sources: &SourceDocuments<'_>,
    package_name: &str,
    limits: AssemblyLimits,
    exact: Exact<'_>,
) -> Result<Assembled, Refused> {
    let owners = sources.owners;
    let source_order = sources.order;
    // A unit that declares nothing still holds the units its selected
    // packages declare, which a type of the package names (FR-505-AC-7).
    if dimensions.is_empty() && units.is_empty() && imported.units.is_empty() {
        return Ok(Assembled {
            graph: UnitGraph::default(),
            spans: BTreeMap::new(),
            dimensions: BTreeMap::new(),
            units: BTreeMap::new(),
        });
    }
    let stopped = |stop: Stop| {
        let span = dimensions
            .iter()
            .map(|dimension| dimension.name.span)
            .chain(units.iter().map(|unit| unit.name.span))
            .min_by_key(|span| span.start)
            .unwrap_or(Span { start: 0, end: 0 });
        Refused {
            errors: vec![error(AssemblyCause::Stopped(stop), span)],
            topology: false,
            provisional: Provisional::default(),
        }
    };
    let mut errors = Vec::new();
    let dimension_names: Vec<&str> = dimensions.iter().map(|d| d.name.name.as_str()).collect();
    let dimension_spans: Vec<Span> = dimensions.iter().map(|d| d.name.span).collect();
    let unit_names: Vec<&str> = units.iter().map(|u| u.name.name.as_str()).collect();
    let unit_spans: Vec<Span> = units.iter().map(|u| u.name.span).collect();
    let dimension_index = index_names(
        dimension_names
            .iter()
            .copied()
            .zip(dimension_spans.iter().copied()),
        &mut errors,
    );
    let unit_index = index_names(
        unit_names.iter().copied().zip(unit_spans.iter().copied()),
        &mut errors,
    );

    // The errors that come before the unit-graph topology (FR-091-AC-34):
    // a duplicate name, a unit typed by no dimension, and an exact number
    // that is not a value. A dimension term or a unit target that names
    // nothing is a topology defect, found at its node's turn.
    let unresolved = |name: &str, span: Span| {
        error(
            AssemblyCause::UnresolvedQuantityName {
                name: name.to_owned(),
            },
            span,
        )
    };
    let mut dimension_edges = vec![Vec::new(); dimensions.len()];
    let mut unknown_term = vec![false; dimensions.len()];
    for (index, form) in dimensions.iter().enumerate() {
        for term in &form.terms {
            match dimension_index.get(term.name.name.as_str()) {
                Some(&named) => dimension_edges[index].push(named),
                None if imported.dimensions.contains_key(term.name.name.as_str()) => {}
                None => unknown_term[index] = true,
            }
        }
    }
    let mut unit_dimension = Vec::with_capacity(units.len());
    let mut unit_dimension_indices = Vec::with_capacity(units.len());
    let mut unit_edges = vec![Vec::new(); units.len()];
    let mut package_targets = vec![None; units.len()];
    let mut unknown_target = vec![false; units.len()];
    for (index, form) in units.iter().enumerate() {
        let dimension = match dimension_index.get(form.dimension.name.as_str()).copied() {
            Some(index) => Some(DimensionRef::Local(index)),
            None => imported
                .dimensions
                .get(&form.dimension.name)
                .map(|dimension| DimensionRef::Imported(dimension.key.clone())),
        };
        if dimension.is_none() {
            errors.push(unresolved(&form.dimension.name, form.dimension.span));
        }
        unit_dimension_indices.push(match &dimension {
            Some(DimensionRef::Local(index)) => Some(*index),
            Some(DimensionRef::Imported(_)) | None => None,
        });
        unit_dimension.push(dimension.unwrap_or(DimensionRef::Local(0)));
        if let Some(target) = &form.target {
            match unit_index.get(target.name.as_str()) {
                Some(&named) => unit_edges[index].push(named),
                None => match imported.units.get(&target.name) {
                    Some(package_unit) => package_targets[index] = Some(package_unit.clone()),
                    None => unknown_target[index] = true,
                },
            }
        }
    }

    let mut scales = Vec::with_capacity(units.len());
    let mut offsets = Vec::with_capacity(units.len());
    for form in units {
        let mut kept = |value: Result<StorageBox<Rational>, AssemblyError>| match value {
            Ok(value) => Some(value),
            Err(refusal) => {
                errors.push(refusal);
                None
            }
        };
        scales.push(kept(reduce(&form.scale, limits, exact)));
        offsets.push(match &form.offset {
            Some(offset) => kept(reduce(offset, limits, exact)),
            None => Some(
                exact
                    .of_integer(&Integer::zero())
                    .and_then(|zero| exact.retain(zero))
                    .map_err(stopped)?,
            ),
        });
    }
    let fixed = provisional(
        dimensions,
        units,
        &unit_dimension_indices,
        &unit_edges,
        &unknown_target,
        &scales,
        &offsets,
        owner,
        owners,
        imported,
        package_name,
        exact,
    )
    .map_err(stopped)?;
    if !errors.is_empty() {
        return Err(Refused {
            errors,
            topology: false,
            provisional: fixed,
        });
    }
    let scales: Vec<StorageBox<Rational>> = scales.into_iter().flatten().collect();
    let offsets: Vec<StorageBox<Rational>> = offsets.into_iter().flatten().collect();
    let unit_dimension: Vec<DimensionRef> = unit_dimension;

    // Unit-graph topology (FR-091-AC-35): FR-142's turn list, the first
    // defect of the first node that has one, and no other.
    let maps = normalized(
        dimensions,
        &dimension_index,
        imported,
        &dimension_edges,
        exact,
    )
    .map_err(stopped)?;
    let document = |kind: QuantityKind, name: &str| {
        owners
            .get(&quantity_origin(kind, name))
            .unwrap_or(owner)
            .clone()
    };
    let dimension_owners: Vec<SourceOwner> = dimension_names
        .iter()
        .map(|name| document(QuantityKind::Dimension, name))
        .collect();
    let unit_owners: Vec<SourceOwner> = unit_names
        .iter()
        .map(|name| document(QuantityKind::Unit, name))
        .collect();
    let rank = |found: &SourceOwner| {
        source_order
            .iter()
            .position(|source| source == found)
            .unwrap_or(0)
    };
    let dimension_documents: Vec<usize> = dimension_owners.iter().map(rank).collect();
    let unit_documents: Vec<usize> = unit_owners.iter().map(rank).collect();
    let walk = Walk {
        dimensions,
        units,
        dimension_names: &dimension_names,
        dimension_spans: &dimension_spans,
        dimension_documents: &dimension_documents,
        unit_documents: &unit_documents,
        unit_names: &unit_names,
        unit_spans: &unit_spans,
        dimension_index: &dimension_index,
        dimension_edges: &dimension_edges,
        unknown_term: &unknown_term,
        unit_dimension: &unit_dimension,
        unit_edges: &unit_edges,
        package_targets: &package_targets,
        unknown_target: &unknown_target,
        scales: &scales,
        offsets: &offsets,
        imported,
        maps: &maps,
        exact,
    };
    if let Some(defect) = walk.first_defect() {
        return Err(Refused {
            errors: vec![defect],
            topology: true,
            provisional: fixed,
        });
    }
    // Keys: each base dimension, then each derived one, then each unit
    // after its target.
    let first_span = dimension_spans
        .iter()
        .chain(&unit_spans)
        .min_by_key(|span| span.start)
        .copied()
        .unwrap_or(Span { start: 0, end: 0 });
    let fault = |refusal: NominalRefusal| Refused {
        errors: vec![error(AssemblyCause::nominal(refusal), first_span)],
        topology: false,
        provisional: Provisional::default(),
    };
    let node_owners: BTreeSet<_> = owners
        .values()
        .map(|owner| owner.node_owner(package_name))
        .chain(std::iter::once(owner.node_owner(package_name)))
        .collect();
    let mut dimension_keys: Vec<Option<NodeKey>> = vec![None; dimensions.len()];
    let mut dimension_nodes = Vec::with_capacity(dimensions.len());
    for derived in [false, true] {
        for (index, form) in dimensions.iter().enumerate() {
            if form.terms.is_empty() == derived {
                continue;
            }
            let mut terms = Vec::with_capacity(maps[index].len());
            if derived {
                for (base, exponent) in &maps[index] {
                    let key = match base {
                        BaseRef::Source(base) => dimension_keys[*base].clone(),
                        BaseRef::Imported(key) => Some(key.clone()),
                    };
                    if let Some(key) = key {
                        terms.push((key, exact.copy(exponent).map_err(stopped)?));
                    }
                }
                terms.sort();
            }
            let node_owner = owners
                .get(&form.name.name)
                .unwrap_or(owner)
                .node_owner(package_name);
            let (bounds, storage) = (exact.bounds(), exact.storage());
            let declaration = vec![form.name.name.clone()];
            let preimage = if derived {
                DimensionPreimage::new_derived(node_owner, declaration, terms, bounds, storage)
            } else {
                DimensionPreimage::new(node_owner, declaration, terms, bounds, storage)
            }
            .map_err(fault)?;
            let key = preimage.key(bounds, storage).map_err(stopped)?;
            dimension_keys[index] = Some(key.clone());
            dimension_nodes.push((preimage, key));
        }
    }
    let mut unit_keys: Vec<Option<NodeKey>> = vec![None; units.len()];
    let mut composed: Vec<Option<ComposedUnit>> = vec![None; units.len()];
    let mut unit_nodes = Vec::with_capacity(units.len());
    for component in strongly_connected(&unit_edges) {
        for index in component {
            let named = match &unit_dimension[index] {
                DimensionRef::Local(dimension) => {
                    UnitDimension::Source(dimension_names[*dimension].to_owned())
                }
                DimensionRef::Imported(key) => {
                    match imported.dimensions.values().find(|d| &d.key == key) {
                        Some(dimension) => UnitDimension::Package(dimension.declaration.clone()),
                        None => UnitDimension::Source(units[index].dimension.name.clone()),
                    }
                }
            };
            let dimension = match &unit_dimension[index] {
                DimensionRef::Local(dimension) => dimension_keys[*dimension].clone(),
                DimensionRef::Imported(dimension) => Some(dimension.clone()),
            }
            .ok_or_else(|| {
                fault(
                    InvalidSemanticGraph {
                        cause: SemanticGraphCause::UnknownDimension,
                    }
                    .into(),
                )
            })?;
            let target = unit_edges[index]
                .first()
                .and_then(|target| unit_keys[*target].clone())
                .or_else(|| {
                    package_targets[index]
                        .as_ref()
                        .map(|target| target.key.clone())
                });
            let node_owner = owners
                .get(&units[index].name.name)
                .unwrap_or(owner)
                .node_owner(package_name);
            let preimage = UnitPreimage::new(
                node_owner,
                vec![units[index].name.name.clone()],
                dimension.clone(),
                target,
                (&scales[index], &offsets[index]),
                exact.bounds(),
                exact.storage(),
            )
            .map_err(fault)?;
            let key = preimage
                .key(exact.bounds(), exact.storage())
                .map_err(stopped)?;
            unit_keys[index] = Some(key.clone());
            // `to_scale × value + to_offset` after this unit's own edge.
            let compose = |to_scale: &Rational, to_offset: &Rational| {
                let scale = exact.rational_mul(to_scale, &scales[index])?;
                let offset = exact
                    .rational_add(&exact.rational_mul(to_scale, &offsets[index])?, to_offset)?;
                Ok::<_, Stop>((exact.retain(scale)?, exact.retain(offset)?))
            };
            // `root = s_t × (s × v + o) + o_t` along the target's edge.
            composed[index] = Some(match unit_edges[index].first() {
                Some(target) => {
                    let to = composed[*target].clone().ok_or_else(|| {
                        fault(
                            InvalidSemanticGraph {
                                cause: SemanticGraphCause::UnknownDimension,
                            }
                            .into(),
                        )
                    })?;
                    let (scale, offset) = compose(&to.scale, &to.offset).map_err(stopped)?;
                    ComposedUnit {
                        named: named.clone(),
                        dimension: dimension.clone(),
                        scale,
                        offset,
                    }
                }
                None => match &package_targets[index] {
                    Some(to) => {
                        let (scale, offset) =
                            compose(&to.root_scale, &to.root_offset).map_err(stopped)?;
                        ComposedUnit {
                            named: named.clone(),
                            dimension: dimension.clone(),
                            scale,
                            offset,
                        }
                    }
                    None => ComposedUnit {
                        named: named.clone(),
                        dimension: dimension.clone(),
                        scale: scales[index].clone(),
                        offset: offsets[index].clone(),
                    },
                },
            });
            unit_nodes.push((preimage, key));
        }
    }
    // The imported base dimensions a derived dimension names join the graph
    // as admitted nodes.
    let named_dimensions: BTreeSet<NodeKey> = maps
        .iter()
        .flat_map(BTreeMap::keys)
        .filter_map(|base| match base {
            BaseRef::Imported(key) => Some(key.clone()),
            BaseRef::Source(_) => None,
        })
        .chain(
            unit_dimension
                .iter()
                .filter_map(|dimension| match dimension {
                    DimensionRef::Imported(key) => Some(key.clone()),
                    DimensionRef::Local(_) => None,
                }),
        )
        .chain(imported.dimensions_by_key.keys().cloned())
        .collect();
    for key in named_dimensions {
        if let Some(preimage) = imported.dimensions_by_key.get(&key) {
            let preimage = preimage
                .checked_copy(exact.bounds(), exact.storage())
                .map_err(stopped)?;
            dimension_nodes.push((preimage, key));
        }
    }
    for (preimage, key) in &imported.unit_nodes {
        let preimage = preimage
            .checked_copy(exact.bounds(), exact.storage())
            .map_err(stopped)?;
        unit_nodes.push((preimage, key.clone()));
    }
    let owners = OwnerSelection::new(
        node_owners
            .into_iter()
            .chain(imported.owners.iter().cloned()),
    );
    let graph = admit_unit_graph(
        dimension_nodes,
        unit_nodes,
        &owners,
        exact.bounds(),
        exact.storage(),
    )
    .map_err(fault)?;
    let mut spans = BTreeMap::new();
    for (key, span) in dimension_keys.iter().zip(&dimension_spans) {
        if let Some(key) = key {
            spans.insert(key.clone(), *span);
        }
    }
    for (key, span) in unit_keys.iter().zip(&unit_spans) {
        if let Some(key) = key {
            spans.insert(key.clone(), *span);
        }
    }
    let mut named_dimensions = BTreeMap::new();
    for (index, key) in dimension_keys.iter().enumerate() {
        let Some(key) = key else { continue };
        let map = maps[index]
            .iter()
            .filter_map(|(base, exponent)| {
                let key = match base {
                    BaseRef::Source(base) => dimension_keys[*base].clone()?,
                    BaseRef::Imported(key) => key.clone(),
                };
                Some((key, exponent.clone()))
            })
            .collect();
        named_dimensions
            .entry(dimension_names[index].to_owned())
            .or_insert((key.clone(), map));
    }
    let mut named_units = BTreeMap::new();
    for (index, unit) in composed.into_iter().enumerate() {
        if let Some(unit) = unit {
            named_units
                .entry(unit_names[index].to_owned())
                .or_insert(unit);
        }
    }
    Ok(Assembled {
        graph,
        spans,
        dimensions: named_dimensions,
        units: named_units,
    })
}

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::check::lowering::AdmittedModel;
    use crate::check::stage_exec::StageExec;
    use crate::model::accounting::ModelNormalizationLimits;
    use crate::model::domain_package::DomainPackage;
    use crate::model::normalize::{normalize, NormalizeOutcome};
    use crate::small_stack::on_small_stack;
    use filament_checked::model::domain_package::DomainPackageRef;
    use ix_trace_rs::trace;

    /// The admitted model of an empty package, with `dimensions` as its
    /// package dimensions.
    fn model_with(dimensions: Vec<PackageDimensionRecord>, exact: Exact<'_>) -> AdmittedModel {
        let package = DomainPackage::new(
            DomainPackageRef {
                identity: "test/orders".to_owned(),
            },
            vec![],
        );
        let NormalizeOutcome::Completed(view) = normalize(
            &package,
            ModelNormalizationLimits::UNLIMITED,
            exact.bounds(),
            exact.storage(),
        ) else {
            panic!("the empty package normalizes");
        };
        let mut model = AdmittedModel::new(&package, &view, exact.bounds(), exact.storage())
            .expect("the view is the package's own");
        model.dimensions = dimensions;
        model
    }

    fn key(index: usize) -> DeclarationKey {
        DeclarationKey::fixture(format!("dimension/D{index}"))
    }

    fn record(index: usize, terms: &[(usize, i64)], exact: Exact<'_>) -> PackageDimensionRecord {
        PackageDimensionRecord {
            key: key(index),
            name: format!("D{index}"),
            base: terms.is_empty(),
            terms: terms
                .iter()
                .map(|&(term, exponent)| {
                    let exponent = exact
                        .retain(Integer::from(exponent))
                        .expect("within the fixture limits");
                    (key(term), exponent)
                })
                .collect(),
        }
    }

    /// The recursive body [`package_dimension`]'s walk replaced.
    fn package_dimension_recursive(
        model: &AdmittedModel,
        dimension: &PackageDimensionRecord,
        visiting: &mut Vec<DeclarationKey>,
        exact: Exact<'_>,
    ) -> Result<Option<PackageDimension>, Stop> {
        if visiting.contains(&dimension.key) {
            return Ok(None);
        }
        visiting.push(dimension.key.clone());
        let owner = NodeOwner::Model(ModelSubject {
            identity: model.selection().identity.clone(),
            node: dimension.key.node.clone(),
        });
        let mut map: BTreeMap<NodeKey, StorageBox<Integer>> = BTreeMap::new();
        for (term, exponent) in &dimension.terms {
            let Some(named) = model.dimensions.iter().find(|d| &d.key == term) else {
                return Ok(None);
            };
            let Some((_, term_map, _)) =
                package_dimension_recursive(model, named, visiting, exact)?
            else {
                return Ok(None);
            };
            for (base, power) in term_map {
                let added = exact.mul(&power, exponent)?;
                let total = match map.get(&base) {
                    Some(entry) => exact.add(entry, &added)?,
                    None => added,
                };
                map.insert(base, exact.retain(total)?);
            }
        }
        visiting.pop();
        map.retain(|_, exponent| !exponent.is_zero());
        let terms = exponent_terms(&map, exact)?;
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let Some(preimage) = admitted(if dimension.base {
            DimensionPreimage::new(owner, vec![dimension.name.clone()], terms, bounds, storage)
        } else {
            DimensionPreimage::new_derived(
                owner,
                vec![dimension.name.clone()],
                terms,
                bounds,
                storage,
            )
        })?
        else {
            return Ok(None);
        };
        let key = preimage.key(bounds, storage)?;
        if dimension.base {
            map.insert(key.clone(), exact.retain(Integer::one())?);
        }
        Ok(Some((key, map, preimage)))
    }

    /// Every choice of terms for one dimension among `D0..D2` and one name
    /// no dimension declares (`D3`): a base, one term with either exponent,
    /// two terms.
    fn term_choices() -> Vec<Vec<(usize, i64)>> {
        let mut choices = vec![vec![]];
        for term in 0..4 {
            for exponent in [1, -1] {
                choices.push(vec![(term, exponent)]);
            }
            for other in 0..4 {
                choices.push(vec![(term, 1), (other, 2)]);
            }
        }
        choices
    }

    /// FR-356-AC-11: the walk of `package_dimension` returns what the
    /// recursive body returned, and leaves `visiting` as it left it, on
    /// every dimension graph of three dimensions over the term choices,
    /// including a cycle and a term naming no dimension.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_package_dimension_matches_recursive() {
        let exec = StageExec::roomy();
        let exact = Exact::new(exec.bounds(), exec.storage());
        let choices = term_choices();
        let mut compared = 0_usize;
        let mut absent = 0_usize;
        for a in &choices {
            for b in &choices {
                for c in &choices {
                    let model = model_with(
                        vec![
                            record(0, a, exact),
                            record(1, b, exact),
                            record(2, c, exact),
                        ],
                        exact,
                    );
                    for dimension in &model.dimensions {
                        let (mut left, mut right) = (vec![], vec![]);
                        let walked = package_dimension(&model, dimension, &mut left, exact)
                            .expect("within the fixture limits");
                        let recursed =
                            package_dimension_recursive(&model, dimension, &mut right, exact)
                                .expect("within the fixture limits");
                        assert_eq!(walked, recursed, "{a:?} {b:?} {c:?} at {}", dimension.name);
                        assert_eq!(left, right, "{a:?} {b:?} {c:?} at {}", dimension.name);
                        compared += 1;
                        absent += usize::from(walked.is_none());
                    }
                }
            }
        }
        assert!(compared > 40_000 && absent > 0 && absent < compared);
    }

    /// FR-356-AC-11: a dimension chain 10,000 terms long (each a derived
    /// dimension of the next, the last a base) is read on a 512 KiB stack.
    /// The depth is 10,000, not 100,000: each level scans the package's
    /// dimensions for its term and `visiting` for a cycle, so the cost is
    /// quadratic in the chain, which the walk keeps (no memo: the visiting
    /// path is part of the answer).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_package_dimension_deep() {
        const DEPTH: usize = 10_000;
        on_small_stack(|| {
            let exec = StageExec::roomy();
            let exact = Exact::new(exec.bounds(), exec.storage());
            let mut records: Vec<_> = (0..DEPTH)
                .map(|i| record(i, &[(i + 1, 1)], exact))
                .collect();
            records.push(record(DEPTH, &[], exact));
            let model = model_with(records, exact);
            let mut visiting = Vec::new();
            let (_, map, _) = package_dimension(&model, &model.dimensions[0], &mut visiting, exact)
                .expect("within the fixture limits")
                .expect("the chain reaches its base");
            assert_eq!(map.len(), 1);
            assert!(map.values().all(|exponent| **exponent == Integer::one()));
            assert!(visiting.is_empty());
        });
    }
}
