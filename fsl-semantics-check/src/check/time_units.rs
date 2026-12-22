// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "The time dimension and its units": which units of the checked
//! package's unit graph (FR-091) are time units, and the exact scale of each
//! to its root, so a time quantity converts exactly to another time unit
//! (FSpec FR-142).
//!
//! The time dimension is the base dimension node declared with the name
//! `Time`, and nothing else; the time units are the units typed by that
//! node. A unit name is read in FR-230's order: the graph has a time base,
//! then the unit is found by name, then it is typed by the time dimension,
//! then its composed offset is zero. FR-233 reads an interval bound through
//! it; the `time` member's own reading waits on FR-230's facet gate.

use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeValueMap, ValueMap, With,
};
use std::collections::{BTreeMap, BTreeSet};

use fsl_foundation::walk::{fold, Entered, Fold, Kids};

use filament_exact::{Integer, NodeKey, Rational, Stop, StorageBox};
use filament_semantic_value::quantity::UnitTable;
use filament_semantic_value::unit::{NominalUnitForm, NominalUnitNode, UnitGraph};
use ix_trace_rs::implements;

use crate::check::assemble::{DimensionEquivalence, EquivalenceClasses};
use crate::check::lowering::AdmittedModel;
use crate::check::temporal_clause::{TimeNominalForm, TimeNominalNode, TimeNominalOrigin};
use crate::model::domain_package::PackageUnitRecord;
use crate::value::nominal_payload::{DimensionPayload, NominalPayload, UnitPayload};
use crate::value::semantic_node::{ModelSubject, OwnerSubject};

use super::exact_ops::Exact;
use super::refusal::{ClockSelectionFault, TimeUnitCause};

/// Why a timestamped-event clause's clock names no clock unit node (FR-965).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ClockUnitRefusal {
    /// FR-933's `unknown-clock-unit` or `clock-unit-dimension`.
    Fault(ClockSelectionFault),
    /// The unit is a time unit the clock cannot count in (an affine one).
    Unit(Box<TimeUnitCause>),
    /// Reading the clock unit stopped under the check's bounds or storage.
    Stopped(Stop),
}

/// The name FR-230 fixes for the time dimension's base node.
const TIME_DIMENSION: &str = "Time";

/// The shared nominal test for the base dimension named Time.
#[implements("FR-091-AC-79", "FR-230-AC-5")]
pub(crate) fn is_base_time_dimension(node: &NominalUnitNode) -> bool {
    matches!(node.form, NominalUnitForm::Dimension { base: true, .. })
        && matches!(node.declaration.qualified_declaration.as_slice(), [name] if name == TIME_DIMENSION)
}

/// One declared unit, as FR-230 reads it.
#[derive(Clone, Eq, PartialEq)]
struct DeclaredUnit {
    node: Option<NodeKey>,
    dimension: Option<NodeKey>,
    scale: StorageBox<Rational>,
    offset: StorageBox<Rational>,
}

impl DebugWith for DeclaredUnit {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            node,
            dimension,
            scale,
            offset,
        } = self;
        f.debug_struct("DeclaredUnit")
            .field("node", &node.as_ref().map(|key| NodeKeyDebug(key, table)))
            .field(
                "dimension",
                &dimension.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("scale", &scale)
            .field("offset", &offset)
            .finish()
    }
}

impl std::fmt::Debug for DeclaredUnit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The time units of one checked package's unit graph.
#[derive(Clone, Default, Eq, PartialEq)]
pub(crate) struct TimeUnits {
    /// The base dimension node named `Time`, if the graph declares one.
    time: Option<NodeKey>,
    /// Base `Time` node of each selected package, keyed by its FSL owner name.
    time_dimensions: BTreeMap<String, NodeKey>,
    /// Every declared unit by its declared name.
    units: BTreeMap<String, DeclaredUnit>,
    /// Every locally admitted nominal dimension/unit node by key.
    nominal_nodes: BTreeMap<NodeKey, TimeNominalNode>,
    /// The dimension equivalence classes (FSpec FR-142 "Effect"), through
    /// which a quantity of one `Time` converts to an equivalent `Time`.
    classes: EquivalenceClasses,
}

impl DebugWith for TimeUnits {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            time,
            time_dimensions,
            units,
            nominal_nodes,
            classes,
        } = self;
        f.debug_struct("TimeUnits")
            .field("time", &time.as_ref().map(|key| NodeKeyDebug(key, table)))
            .field(
                "time_dimensions",
                &time_dimensions
                    .iter()
                    .map(|(key, value)| (key, NodeKeyDebug(value, table)))
                    .collect::<Vec<_>>(),
            )
            .field("units", &ValueMap(units.iter(), table))
            .field("nominal_nodes", &NodeValueMap(nominal_nodes.iter(), table))
            .field("classes", &With(classes, table))
            .finish()
    }
}

impl std::fmt::Debug for TimeUnits {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl TimeUnits {
    /// These units with each source-owned dimension and unit owned by the unit of
    /// `owners` that declares it, where a package has several units.
    #[must_use]
    pub(crate) fn owned_by(
        mut self,
        owners: &BTreeMap<String, fsl_foundation::source::provenance::RawSourceRef>,
        package_name: &str,
    ) -> Self {
        for node in self.nominal_nodes.values_mut() {
            let TimeNominalOrigin::Source {
                owner,
                qualified_declaration,
                ..
            } = &mut node.origin
            else {
                continue;
            };
            if let Some(declaring) = qualified_declaration
                .last()
                .and_then(|name| owners.get(name))
            {
                *owner =
                    OwnerSubject::new(declaring.authority(), declaring.identity(), package_name);
            }
        }
        self
    }

    /// The source-owned declared units retained by this checked unit.
    pub(crate) fn source_units(&self) -> impl Iterator<Item = &TimeNominalNode> {
        self.nominal_nodes.values().filter(|node| {
            node.form == TimeNominalForm::Unit
                && matches!(&node.origin, TimeNominalOrigin::Source { .. })
        })
    }

    /// Every source-owned nominal node retained for time-unit conversion.
    pub(crate) fn source_nominal_nodes(&self) -> impl Iterator<Item = &TimeNominalNode> {
        self.nominal_nodes
            .values()
            .filter(|node| matches!(&node.origin, TimeNominalOrigin::Source { .. }))
    }

    /// The time units of `graph`, whose dimension and unit node keys are
    /// those of `spans` (the assembler's `nominal_spans`, each node's own
    /// declaration span). The one place a
    /// declared dimension's spelling is read for FR-230's `Time` base.
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-5")]
    pub(crate) fn new(
        graph: &UnitGraph,
        spans: &BTreeMap<NodeKey, fsl_foundation::Span>,
        models: &[AdmittedModel],
        equivalences: &[DimensionEquivalence],
        source: &fsl_foundation::source::provenance::RawSourceRef,
        package_name: &str,
        exact: Exact<'_>,
    ) -> Result<Self, Stop> {
        let source_owner = OwnerSubject::new(source.authority(), source.identity(), package_name);
        let table = UnitTable::declared(graph, exact.bounds(), exact.storage())?;
        let mut time = None;
        let mut time_dimensions = BTreeMap::new();
        let mut units = BTreeMap::new();
        let mut nominal_nodes = BTreeMap::new();
        for (key, span) in spans {
            let key = key.clone();
            let Some(node) = table.nominal_node(&key) else {
                continue;
            };
            let dependencies = match &node.form {
                NominalUnitForm::Dimension { terms, .. } => {
                    terms.iter().map(|(key, _)| key.clone()).collect()
                }
                NominalUnitForm::Unit {
                    dimension, target, ..
                } => std::iter::once(dimension.clone())
                    .chain(target.iter().cloned())
                    .collect(),
            };
            nominal_nodes.insert(
                key.clone(),
                TimeNominalNode {
                    key: key.clone(),
                    form: match &node.form {
                        NominalUnitForm::Dimension { .. } => TimeNominalForm::Dimension,
                        NominalUnitForm::Unit { .. } => TimeNominalForm::Unit,
                    },
                    origin: TimeNominalOrigin::Source {
                        owner: source_owner.clone(),
                        qualified_declaration: node.declaration.qualified_declaration.clone(),
                        name_span: *span,
                    },
                    nominal: Some(exact.retain(match &node.form {
                        NominalUnitForm::Dimension { base, terms } => {
                            let terms = copy_terms(terms, exact)?;
                            let payload = if *base {
                                DimensionPayload::new(terms)
                            } else {
                                DimensionPayload::new_derived(terms)
                            };
                            NominalPayload::Dimension(payload)
                        }
                        NominalUnitForm::Unit {
                            dimension,
                            target,
                            scale,
                            offset,
                        } => NominalPayload::Unit(Box::new(UnitPayload::new(
                            dimension.clone(),
                            target.clone(),
                            exact.copy_rational(scale)?,
                            exact.copy_rational(offset)?,
                        ))),
                    })?),
                    dependencies,
                },
            );
            let [name] = node.declaration.qualified_declaration.as_slice() else {
                continue;
            };
            match &node.form {
                NominalUnitForm::Dimension { .. } => {
                    if is_base_time_dimension(node) {
                        time = Some(key.clone());
                    }
                }
                NominalUnitForm::Unit { .. } => {
                    if let Some(unit) = graph.unit(key.clone()) {
                        units.insert(
                            name.clone(),
                            DeclaredUnit {
                                node: Some(key.clone()),
                                dimension: Some(unit.dimension_node()),
                                scale: exact
                                    .retain(exact.copy_rational(unit.canonical().scale())?)?,
                                offset: exact
                                    .retain(exact.copy_rational(unit.canonical().offset())?)?,
                            },
                        );
                    }
                }
            }
        }
        for model in models {
            let package = model.selection();
            let dimension = model
                .dimensions
                .iter()
                .find(|dimension| dimension.base && dimension.name == TIME_DIMENSION);
            let time_node = match dimension {
                Some(dimension) => Some(scalar_type_key(&dimension.key, "dimension", exact)?),
                None => None,
            };
            let time_key = time_node.clone();
            if let Some(time_key) = time_node {
                nominal_nodes.insert(
                    time_key.clone(),
                    TimeNominalNode {
                        key: time_key,
                        form: TimeNominalForm::Dimension,
                        origin: TimeNominalOrigin::Model(ModelSubject {
                            identity: package.identity.clone(),
                            node: dimension
                                .map(|dimension| dimension.key.node.clone())
                                .unwrap_or_default(),
                        }),
                        dependencies: Vec::new(),
                        nominal: Some(exact.retain(NominalPayload::Dimension(
                            DimensionPayload::new(Vec::new()),
                        ))?),
                    },
                );
            }
            let prefix = model.alias().unwrap_or(&package.identity);
            if let Some(time_key) = time_key.clone() {
                time_dimensions.insert(prefix.to_owned(), time_key);
            }
            for unit in &model.units {
                let Some((scale, offset)) = package_unit_scale(unit, &model.units, exact)? else {
                    continue;
                };
                let package_nodes = match (dimension, time_key.clone()) {
                    (Some(dimension), Some(time_key)) if unit.dimension == dimension.key => {
                        package_unit_nominal_nodes(
                            unit,
                            &model.units,
                            time_key,
                            &package.identity,
                            exact,
                        )?
                    }
                    _ => None,
                };
                if let Some(package_nodes) = &package_nodes {
                    for node in package_nodes {
                        nominal_nodes.insert(node.key.clone(), node.clone());
                    }
                }
                let node = package_nodes
                    .as_ref()
                    .and_then(|nodes| nodes.last().map(|node| node.key.clone()));
                let dimension_key = dimension
                    .zip(time_key.clone())
                    .filter(|(dimension, _)| unit.dimension == dimension.key)
                    .map(|(_, key)| key);
                units.insert(
                    format!("{prefix}::{}", unit.name),
                    DeclaredUnit {
                        node,
                        dimension: dimension_key,
                        scale: exact.retain(scale)?,
                        offset: exact.retain(offset)?,
                    },
                );
            }
        }
        Ok(Self {
            time,
            time_dimensions,
            units,
            nominal_nodes,
            classes: EquivalenceClasses::new(equivalences, exact.bounds(), exact.storage())?,
        })
    }

    /// The resolved table evaluation reads: each declared unit's
    /// [`Self::scale`], with whether a name can resolve a `Time` dimension.
    ///
    /// # Errors
    ///
    /// The stop that ends copying a scale under `exact`.
    #[implements("FR-230-AC-5", "FR-400-AC-76")]
    pub(crate) fn publish(
        &self,
        exact: Exact<'_>,
    ) -> Result<filament_checked::model::time_unit::TimeUnitTable, Stop> {
        let mut scales = BTreeMap::new();
        for name in self.units.keys() {
            let scale = match self.scale(name, exact) {
                Ok(scale) => Some(exact.copy_rational(scale)?),
                Err(TimeUnitCause::Stopped(stop)) => return Err(stop),
                Err(_) => None,
            };
            scales.insert(name.clone(), scale);
        }
        Ok(filament_checked::construct::time_unit_table(
            self.time.is_some(),
            self.time_dimensions.keys().cloned().collect(),
            scales,
        ))
    }

    /// The exact scale from the time unit `name` to its root
    /// (`root = scale × name`), or why `name` is not a time unit, in
    /// FR-230's order. An affine unit's offset is rendered under `exact`.
    pub(crate) fn scale(&self, name: &str, exact: Exact<'_>) -> Result<&Rational, TimeUnitCause> {
        let owner_time = name
            .split_once("::")
            .and_then(|(owner, _)| self.time_dimensions.get(owner).cloned());
        let time = owner_time
            .or(self.time.clone())
            .ok_or(TimeUnitCause::NoTimeDimension {
                name: TIME_DIMENSION,
            })?;
        let unit = self
            .units
            .get(name)
            .ok_or_else(|| TimeUnitCause::UnknownUnit {
                name: name.to_owned(),
            })?;
        if unit.dimension != Some(time) {
            return Err(TimeUnitCause::NotTimeDimension {
                name: name.to_owned(),
            });
        }
        if !unit.offset.is_zero() {
            return Err(TimeUnitCause::AffineUnit {
                name: name.to_owned(),
                offset: exact
                    .rational_text(&unit.offset)
                    .map_err(TimeUnitCause::Stopped)?,
            });
        }
        Ok(&unit.scale)
    }

    /// The exact nominal dimension node for a successfully resolved time
    /// unit, used by the checked timed-model root.
    pub(crate) fn dimension(&self, name: &str, exact: Exact<'_>) -> Result<NodeKey, TimeUnitCause> {
        self.scale(name, exact)?;
        let unit = self
            .units
            .get(name)
            .ok_or_else(|| TimeUnitCause::UnknownUnit {
                name: name.to_owned(),
            })?;
        unit.dimension
            .clone()
            .ok_or(TimeUnitCause::NotTimeDimension {
                name: name.to_owned(),
            })
    }

    /// The time unit `name` as a conversion target: the reciprocal of its
    /// root scale. `Ok(None)` only if the scale is zero, which the unit
    /// graph refuses at admission (an invariant, not a refusal).
    pub(crate) fn target(
        &self,
        name: &str,
        exact: Exact<'_>,
    ) -> Result<Option<TimeScale>, TimeUnitCause> {
        let scale = self.scale(name, exact)?;
        let dimension = self.dimension(name, exact)?;
        let unit = self
            .units
            .get(name)
            .and_then(|unit| unit.node.clone())
            .ok_or_else(|| TimeUnitCause::NotTimeDimension {
                name: name.to_owned(),
            })?;
        let nominal_nodes = self.nominal_dependency_closure([dimension.clone(), unit.clone()]);
        if scale.is_zero() {
            return Ok(None);
        }
        let reciprocal = exact
            .rational_one()
            .and_then(|one| exact.rational_div(&one, scale))
            .and_then(|reciprocal| exact.retain(reciprocal))
            .map_err(TimeUnitCause::Stopped)?;
        Ok(Some(TimeScale {
            reciprocal,
            dimension,
            unit,
            nominal_nodes,
        }))
    }

    /// The time unit whose node is the clock unit node a timestamped-event
    /// clock's `timestamp_unit` names (FSpec FR-370), as a conversion
    /// target; `None` when no time unit of the graph has that node.
    ///
    /// # Errors
    ///
    /// The stop that ends reading the unit under `exact`.
    pub(crate) fn clock_target(
        &self,
        timestamp_unit: &str,
        exact: Exact<'_>,
    ) -> Result<Option<TimeScale>, Stop> {
        let mut found = None;
        for (name, unit) in &self.units {
            if let Some(node) = &unit.node {
                if is_clock_unit_node(node, timestamp_unit, exact.bounds(), exact.storage())? {
                    found = Some(name);
                    break;
                }
            }
        }
        let Some(name) = found else {
            return Ok(None);
        };
        match self.target(name, exact) {
            Ok(target) => Ok(target),
            Err(TimeUnitCause::Stopped(stop)) => Err(stop),
            Err(_) => Ok(None),
        }
    }

    /// FR-965: the clock unit node of a timestamped-event clause whose clock's
    /// `timestamp_unit` is `timestamp_unit`, as a conversion target. An FCD
    /// identity selects the model-owned node `["scalar_type", "unit", T]`
    /// ([`Self::clock_target`]); otherwise `T` is the name of a unit the
    /// clause's own source declares, whose source-owned node is the clock
    /// unit. The two never coincide: a declared name is an identifier and an
    /// FCD identity an `ix://` URI.
    ///
    /// # Errors
    ///
    /// [`ClockSelectionFault::UnknownClockUnit`] when `T` names no unit,
    /// [`ClockSelectionFault::ClockUnitDimension`] when it names a unit of
    /// another dimension than `Time` (FR-933's causes), and the unit's
    /// [`TimeUnitCause::AffineUnit`] for an affine time unit, which refuses
    /// `ill_typed`/`type-mismatch` (FR-337).
    pub(crate) fn clock_unit(
        &self,
        timestamp_unit: &str,
        exact: Exact<'_>,
    ) -> Result<TimeScale, ClockUnitRefusal> {
        if let Some(target) = self
            .clock_target(timestamp_unit, exact)
            .map_err(ClockUnitRefusal::Stopped)?
        {
            return Ok(target);
        }
        let unit = || timestamp_unit.to_owned();
        match self.target(timestamp_unit, exact) {
            Ok(Some(target)) => Ok(target),
            Ok(None) => Err(ClockUnitRefusal::Fault(
                ClockSelectionFault::ClockUnitDimension { unit: unit() },
            )),
            Err(TimeUnitCause::UnknownUnit { .. } | TimeUnitCause::NoTimeDimension { .. }) => Err(
                ClockUnitRefusal::Fault(ClockSelectionFault::UnknownClockUnit { unit: unit() }),
            ),
            Err(cause @ TimeUnitCause::AffineUnit { .. }) => {
                Err(ClockUnitRefusal::Unit(Box::new(cause)))
            }
            Err(
                TimeUnitCause::NotTimeDimension { .. } | TimeUnitCause::OtherTimeDimension { .. },
            ) => Err(ClockUnitRefusal::Fault(
                ClockSelectionFault::ClockUnitDimension { unit: unit() },
            )),
            Err(TimeUnitCause::Stopped(stop)) => Err(ClockUnitRefusal::Stopped(stop)),
        }
    }

    fn nominal_dependency_closure(
        &self,
        roots: impl IntoIterator<Item = NodeKey>,
    ) -> Vec<TimeNominalNode> {
        nominal_closure(roots, &self.nominal_nodes)
    }

    /// `magnitude` of the time unit `from` converted exactly to `to`
    /// (FSpec FR-142). `from` must be a unit of `to`'s own time dimension or
    /// of one a dimension equivalence relates to it: a unit of another
    /// owner's `Time` is another dimension (FSpec FR-142 "Dimensions of
    /// different owners"). Across an equivalence the value passes through
    /// the class root: `from`'s roots, times the size of its dimension's
    /// root in class roots, divided by the size of `to`'s.
    pub(crate) fn convert(
        &self,
        magnitude: &Rational,
        from: &str,
        to: &TimeScale,
        exact: Exact<'_>,
    ) -> Result<Rational, TimeUnitCause> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let scale = self.scale(from, exact)?;
        let (from_class, from_size) = self
            .classes
            .class(self.dimension(from, exact)?, bounds, storage)
            .map_err(TimeUnitCause::Stopped)?;
        let (to_class, to_size) = self
            .classes
            .class(to.dimension.clone(), bounds, storage)
            .map_err(TimeUnitCause::Stopped)?;
        let other = || TimeUnitCause::OtherTimeDimension {
            name: from.to_owned(),
        };
        if from_class != to_class || to_size.is_zero() {
            return Err(other());
        }
        let roots = exact
            .rational_mul(magnitude, scale)
            .and_then(|roots| exact.rational_mul(&roots, &from_size))
            .and_then(|roots| exact.rational_div(&roots, &to_size))
            .and_then(|roots| exact.rational_mul(&roots, &to.reciprocal))
            .map_err(TimeUnitCause::Stopped)?;
        Ok(roots)
    }
}

/// Whether `unit` is the clock unit node a timestamped-event clock's
/// `timestamp_unit` names (FSpec FR-370, FR-778; FSL FR-965): the model-owned
/// node whose path is `["scalar_type", "unit", timestamp_unit]` for an FCD
/// identity, or the source-owned unit node whose declaration path is
/// `[timestamp_unit]` for a unit the clause's own source declares. A declared
/// name is an identifier and an FCD identity an `ix://` URI, so the two
/// paths never name one clock unit.
///
/// # Errors
///
/// The stop that ends reading `timestamp_unit` under `bounds`.
pub fn is_clock_unit_node(
    unit: &NodeKey,
    timestamp_unit: &str,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<bool, Stop> {
    use filament_exact::PathSegmentView as Segment;
    let mut path = unit.view().path();
    match (path.next(), path.next(), path.next(), path.next()) {
        (
            Some(Segment::Text("scalar_type")),
            Some(Segment::Text("unit")),
            Some(Segment::Text(last)),
            None,
        ) => Ok(last == timestamp_unit),
        (Some(Segment::Text(declared)), None, None, None) => Ok(declared == timestamp_unit
            && filament_exact::is_identifier(timestamp_unit, bounds, storage)?),
        _ => Ok(false),
    }
}

/// The exact scale and composed offset of an FCD unit along its target chain.
pub(crate) fn package_unit_scale(
    start: &PackageUnitRecord,
    units: &[PackageUnitRecord],
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Option<(Rational, Rational)>, filament_exact::Stop> {
    let mut current = start;
    let mut scale = exact.rational_one()?;
    let mut offset = exact.of_integer(&Integer::zero())?;
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert(current.key.clone()) {
            return Ok(None);
        }
        let (Some(edge_scale), Some(edge_offset)) = (
            rational(&current.scale, exact)?,
            rational(&current.offset, exact)?,
        ) else {
            return Ok(None);
        };
        offset = exact.rational_add(&exact.rational_mul(&edge_scale, &offset)?, &edge_offset)?;
        scale = exact.rational_mul(&edge_scale, &scale)?;
        let Some(target) = &current.target else {
            return Ok(Some((scale, offset)));
        };
        let Some(next) = units.iter().find(|unit| unit.key == *target) else {
            return Ok(None);
        };
        current = next;
    }
}

/// The key of a model package's dimension or unit node: package the
/// declaring model package, path `["scalar_type", form, <FCD identity>]` (the
/// identity opaque, never split) and ordinal 0.
///
/// # Errors
///
/// The stop that ends forming the key under `exact`.
pub(crate) fn scalar_type_key(
    key: &filament_checked::key::DeclarationKey,
    form: &str,
    exact: Exact<'_>,
) -> Result<NodeKey, Stop> {
    crate::check::declared_node_key(
        &key.package,
        &["scalar_type".to_owned(), form.to_owned(), key.node.clone()],
        0,
        exact.bounds(),
        exact.storage(),
    )
}

/// The nominal nodes `roots` depend on, each after the nodes it depends on
/// and once (FR-356-AC-9: a fold, so a long dependency chain keeps the native
/// stack constant).
fn nominal_closure(
    roots: impl IntoIterator<Item = NodeKey>,
    nodes: &BTreeMap<NodeKey, TimeNominalNode>,
) -> Vec<TimeNominalNode> {
    struct Closure<'n> {
        nodes: &'n BTreeMap<NodeKey, TimeNominalNode>,
        seen: BTreeSet<NodeKey>,
        ordered: Vec<TimeNominalNode>,
    }
    impl<'n> Fold for Closure<'n> {
        type Node = NodeKey;
        type Frame = &'n TimeNominalNode;
        type Out = ();
        type Err = std::convert::Infallible;

        fn enter(
            &mut self,
            key: NodeKey,
            kids: &mut Kids<'_, '_, NodeKey>,
        ) -> Result<Entered<&'n TimeNominalNode, ()>, Self::Err> {
            if !self.seen.insert(key.clone()) {
                return Ok(Entered::Done(()));
            }
            let Some(node) = self.nodes.get(&key) else {
                return Ok(Entered::Done(()));
            };
            kids.extend(node.dependencies.iter().cloned());
            Ok(Entered::Open(node))
        }

        fn exit(&mut self, node: &'n TimeNominalNode, _kids: &mut [()]) -> Result<(), Self::Err> {
            self.ordered.push(node.clone());
            Ok(())
        }
    }
    let mut site = Closure {
        nodes,
        seen: BTreeSet::new(),
        ordered: Vec::new(),
    };
    for key in roots {
        if let Err(never) = fold(&mut site, key) {
            match never {}
        }
    }
    site.ordered
}

/// The nominal nodes of an admitted package unit and its target chain.
fn package_unit_nominal_nodes(
    start: &PackageUnitRecord,
    units: &[PackageUnitRecord],
    dimension: NodeKey,
    identity: &str,
    exact: Exact<'_>,
) -> Result<Option<Vec<TimeNominalNode>>, Stop> {
    // The target chain from `start`, each unit checked for a repeat before
    // its target is looked up, then the nodes built from the end of the chain
    // back to `start`: the same order of refusals as the recursive walk.
    let mut seen = BTreeSet::new();
    let mut chain = Vec::new();
    let mut unit = start;
    loop {
        if !seen.insert(unit.key.clone()) {
            return Ok(None);
        }
        chain.push(unit);
        match &unit.target {
            Some(key) => match units.iter().find(|candidate| candidate.key == *key) {
                Some(next) => unit = next,
                None => return Ok(None),
            },
            None => break,
        }
    }
    let mut nodes: Vec<TimeNominalNode> = Vec::new();
    for unit in chain.into_iter().rev() {
        let target = nodes.last().map(|node| node.key.clone());
        let (Some(factor), Some(offset)) = (
            rational(&unit.scale, exact)?,
            rational(&unit.offset, exact)?,
        ) else {
            return Ok(None);
        };
        // The reader pins a model-owned unit's path to its wire tag and form:
        // `[scalar_type, unit, <declaration>]`, like the `Time` dimension.
        let key = scalar_type_key(&unit.key, "unit", exact)?;
        nodes.push(TimeNominalNode {
            key,
            form: TimeNominalForm::Unit,
            origin: TimeNominalOrigin::Model(ModelSubject {
                identity: identity.to_owned(),
                node: unit.key.node.clone(),
            }),
            nominal: Some(exact.retain(NominalPayload::Unit(Box::new(UnitPayload::new(
                dimension.clone(),
                target.clone(),
                factor,
                offset,
            ))))?),
            dependencies: std::iter::once(dimension.clone()).chain(target).collect(),
        });
    }
    Ok(Some(nodes))
}

/// A copy of a derived dimension's `(base dimension, exponent)` terms.
fn copy_terms(
    terms: &[(NodeKey, Integer)],
    exact: Exact<'_>,
) -> Result<Vec<(NodeKey, Integer)>, Stop> {
    terms
        .iter()
        .map(|(key, exponent)| Ok((key.clone(), exact.copy(exponent)?)))
        .collect()
}

/// A canonical FCD integer or `n/d` coefficient as an exact rational.
pub(crate) fn rational(
    spelling: &str,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Result<Option<Rational>, filament_exact::Stop> {
    let (numerator, denominator) = spelling.split_once('/').unwrap_or((spelling, "1"));
    // Only the canonical spelling `^(0|-?[1-9][0-9]*)$` is a number.
    let canonical = |text: &str| {
        fsl_forms::IntegerLiteral::parse(text).filter(|literal| literal.as_str() == text)
    };
    let (Some(numerator), Some(denominator)) = (canonical(numerator), canonical(denominator))
    else {
        return Ok(None);
    };
    let denominator = denominator.to_integer(exact.bounds(), exact.storage())?;
    if denominator.is_zero() {
        return Ok(None);
    }
    let numerator = numerator.to_integer(exact.bounds(), exact.storage())?;
    exact.ratio(&numerator, &denominator).map(Some)
}

/// A time unit as a conversion target ([`TimeUnits::target`]).
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct TimeScale {
    /// `1 / scale` of the unit to its root.
    reciprocal: StorageBox<Rational>,
    /// The exact nominal dimension node of this unit.
    dimension: NodeKey,
    /// The exact nominal node key of the selected time unit.
    unit: NodeKey,
    /// Nominal unit-graph closure required by the timed root.
    nominal_nodes: Vec<TimeNominalNode>,
}

filament_semantic_value::debug_with_struct!(TimeScale, "TimeScale" { reciprocal: plain, dimension: plain, unit: plain, nominal_nodes: with });

impl TimeScale {
    /// The unit's nominal dimension node.
    pub(crate) fn dimension(&self) -> NodeKey {
        self.dimension.clone()
    }

    /// The unit's nominal node key.
    pub(crate) fn unit(&self) -> NodeKey {
        self.unit.clone()
    }

    /// Nominal dimension/unit nodes needed by this conversion target.
    pub(crate) fn nominal_nodes(&self) -> &[TimeNominalNode] {
        &self.nominal_nodes
    }
}

/// FR-356-AC-9, FR-356-AC-11, TC-902: the unit-graph walks keep the native
/// stack constant. The old recursive bodies stay here as the oracles.
#[cfg(test)]
mod stack_safe {
    use super::*;
    use crate::small_stack::on_small_stack;
    use filament_checked::key::DeclarationKey;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn key(name: &str) -> NodeKey {
        crate::check::test_exact::node_key_of("t", vec![PathSegment::Text(name.to_owned())], 0)
            .expect("a key")
    }

    fn nominal(name: &str, dependencies: &[&str]) -> TimeNominalNode {
        TimeNominalNode {
            key: key(name),
            form: TimeNominalForm::Unit,
            origin: TimeNominalOrigin::Model(ModelSubject {
                identity: "id".to_owned(),
                node: name.to_owned(),
            }),
            nominal: None,
            dependencies: dependencies.iter().map(|name| key(name)).collect(),
        }
    }

    /// The old recursive `visit` of `nominal_dependency_closure`.
    fn nominal_closure_recursive(
        roots: impl IntoIterator<Item = NodeKey>,
        nodes: &BTreeMap<NodeKey, TimeNominalNode>,
    ) -> Vec<TimeNominalNode> {
        fn visit(
            key: NodeKey,
            nodes: &BTreeMap<NodeKey, TimeNominalNode>,
            seen: &mut BTreeSet<NodeKey>,
            ordered: &mut Vec<TimeNominalNode>,
        ) {
            if !seen.insert(key.clone()) {
                return;
            }
            let Some(node) = nodes.get(&key) else {
                return;
            };
            for dependency in &node.dependencies {
                visit(dependency.clone(), nodes, seen, ordered);
            }
            ordered.push(node.clone());
        }
        let mut seen = BTreeSet::new();
        let mut ordered = Vec::new();
        for key in roots {
            visit(key, nodes, &mut seen, &mut ordered);
        }
        ordered
    }

    /// Every graph of three nodes `a`, `b`, `c` whose dependencies are any
    /// subset of `a`, `b`, `c` and one absent node `z` (cycles, diamonds and
    /// dangling edges included), from every root list of one or two roots.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_time_units_visit_matches_recursive() {
        let names = ["a", "b", "c", "z"];
        let subsets: Vec<Vec<&str>> = (0..16)
            .map(|mask| {
                names
                    .iter()
                    .enumerate()
                    .filter(|(at, _)| mask & (1 << at) != 0)
                    .map(|(_, name)| *name)
                    .collect()
            })
            .collect();
        let mut graphs = 0;
        for code in 0..16_usize.pow(3) {
            let nodes: BTreeMap<NodeKey, TimeNominalNode> = ["a", "b", "c"]
                .iter()
                .enumerate()
                .map(|(at, name)| {
                    let dependencies = &subsets[(code >> (4 * at)) & 15];
                    (key(name), nominal(name, dependencies))
                })
                .collect();
            for roots in [vec!["a"], vec!["b", "a"], vec!["z", "c"]] {
                let roots = || roots.iter().map(|name| key(name));
                assert!(
                    nominal_closure(roots(), &nodes) == nominal_closure_recursive(roots(), &nodes),
                    "graph {code}"
                );
            }
            graphs += 1;
        }
        assert_eq!(graphs, 4096);
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_time_units_visit_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let name = |at: usize| format!("n{at}");
            let nodes: BTreeMap<NodeKey, TimeNominalNode> = (0..DEPTH)
                .map(|at| {
                    let next = name(at + 1);
                    let dependencies: Vec<&str> = if at + 1 < DEPTH {
                        vec![next.as_str()]
                    } else {
                        Vec::new()
                    };
                    (key(&name(at)), nominal(&name(at), &dependencies))
                })
                .collect();
            let ordered = nominal_closure([key("n0")], &nodes);
            assert_eq!(ordered.len(), DEPTH);
            assert_eq!(ordered[0].key, key(&name(DEPTH - 1)));
            assert_eq!(ordered[DEPTH - 1].key, key("n0"));
        });
    }

    fn unit_key(at: usize) -> DeclarationKey {
        DeclarationKey {
            package: "t".to_owned(),
            node: format!("u{at}"),
        }
    }

    fn unit(at: usize, target: Option<usize>, scale: &str, offset: &str) -> PackageUnitRecord {
        PackageUnitRecord {
            key: unit_key(at),
            name: format!("u{at}"),
            dimension: unit_key(900),
            target: target.map(unit_key),
            scale: scale.to_owned(),
            offset: offset.to_owned(),
        }
    }

    /// The old recursive `resolve` of `package_unit_nominal_nodes`.
    fn package_unit_nominal_nodes_recursive(
        start: &PackageUnitRecord,
        units: &[PackageUnitRecord],
        dimension: NodeKey,
        identity: &str,
    ) -> Option<Vec<TimeNominalNode>> {
        let exact = crate::check::test_exact::exact();
        fn resolve(
            unit: &PackageUnitRecord,
            units: &[PackageUnitRecord],
            dimension: NodeKey,
            identity: &str,
            exact: Exact<'_>,
            seen: &mut BTreeSet<filament_checked::key::DeclarationKey>,
        ) -> Option<Vec<TimeNominalNode>> {
            if !seen.insert(unit.key.clone()) {
                return None;
            }
            let target_nodes = match &unit.target {
                Some(key) => {
                    let target = units.iter().find(|candidate| candidate.key == *key)?;
                    resolve(target, units, dimension.clone(), identity, exact, seen)?
                }
                None => Vec::new(),
            };
            let target = target_nodes.last().map(|node| node.key.clone());
            let factor = rational(&unit.scale, exact).expect("within the fixture limits")?;
            let offset = rational(&unit.offset, exact).expect("within the fixture limits")?;
            let key = scalar_type_key(&unit.key, "unit", exact).expect("within the fixture limits");
            let mut nodes = target_nodes;
            nodes.push(TimeNominalNode {
                key,
                form: TimeNominalForm::Unit,
                origin: TimeNominalOrigin::Model(ModelSubject {
                    identity: identity.to_owned(),
                    node: unit.key.node.clone(),
                }),
                nominal: Some(
                    exact
                        .retain(NominalPayload::Unit(Box::new(UnitPayload::new(
                            dimension.clone(),
                            target.clone(),
                            factor,
                            offset,
                        ))))
                        .expect("within the fixture limits"),
                ),
                dependencies: std::iter::once(dimension).chain(target).collect(),
            });
            Some(nodes)
        }
        resolve(
            start,
            units,
            dimension,
            identity,
            exact,
            &mut BTreeSet::new(),
        )
    }

    /// Chains of up to four units over every combination of a good or bad
    /// scale and offset per unit, a dangling target, and a target cycle.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_time_units_resolve_matches_recursive() {
        let dimension = key("Time");
        let spellings = [("2", "0"), ("1/3", "1/2"), ("x", "0"), ("2", "y")];
        let mut cases = 0;
        for length in 1..=4_usize {
            // The last unit's target: none, a missing unit, or back to the start.
            for end in 0..3 {
                for code in 0..4_usize.pow(length as u32) {
                    let units: Vec<PackageUnitRecord> = (0..length)
                        .map(|at| {
                            let (scale, offset) = spellings[(code >> (2 * at)) & 3];
                            let target = if at + 1 < length {
                                Some(at + 1)
                            } else {
                                match end {
                                    0 => None,
                                    1 => Some(77),
                                    _ => Some(0),
                                }
                            };
                            unit(at, target, scale, offset)
                        })
                        .collect();
                    let new = package_unit_nominal_nodes(
                        &units[0],
                        &units,
                        dimension.clone(),
                        "id",
                        crate::check::test_exact::exact(),
                    )
                    .expect("within the fixture limits");
                    let old = package_unit_nominal_nodes_recursive(
                        &units[0],
                        &units,
                        dimension.clone(),
                        "id",
                    );
                    assert!(new == old, "length {length}, end {end}, code {code}");
                    cases += 1;
                }
            }
        }
        assert_eq!(cases, 3 * (4 + 16 + 64 + 256));
    }

    /// A 20,000-unit target chain: the per-link `find` keeps the walk
    /// quadratic in the chain, which is why the depth is not 100,000; the
    /// recursion overflows 512 KiB long before 20,000 links.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_time_units_resolve_deep() {
        const DEPTH: usize = 20_000;
        on_small_stack(|| {
            let units: Vec<PackageUnitRecord> = (0..DEPTH)
                .map(|at| unit(at, (at + 1 < DEPTH).then_some(at + 1), "2", "0"))
                .collect();
            let nodes = package_unit_nominal_nodes(
                &units[0],
                &units,
                key("Time"),
                "id",
                crate::check::test_exact::exact(),
            )
            .expect("within the fixture limits")
            .expect("the chain resolves");
            assert_eq!(nodes.len(), DEPTH);
            assert_eq!(nodes[DEPTH - 1].dependencies.len(), 2);
        });
    }
}
