// SPDX-License-Identifier: AGPL-3.0-or-later
//! The assembler's dimension equivalences (FR-091 "Unit-graph topology",
//! FSpec FR-142 "Dimension equivalence"): each `dimension A ~ B by x U =
//! y V;` is decided by FR-142's steps 1 to 7, the first match winning, base
//! pairs (steps 1 to 5, then step 7) before every other pair (steps 1 to
//! 6), and the admitted ones have structural node keys. [`EquivalenceClasses`]
//! derives the classes and each member's root ratio to its class root, which
//! the checker converts time quantities through (FR-230).

use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{
    Bounds, Integer, NodeKey, PathSegment, Rational, Stop, StorageBox, StorageBudget,
};
use fsl_forms::{DimensionEquivalenceForm, NameForm, RatioNumberForm, RatioNumberKind};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::{Setting, Span};
use ix_trace_rs::implements;

use super::units::{Assembled, Composed, Provisional, UnitDimension};
use super::{AssemblyCause, AssemblyError, AssemblyLimits};
use crate::check::exact_ops::Exact;
use crate::check::lowering::AdmittedModel;
use crate::check::model_spelling::ModelSpellings;
use crate::check::node_key::{NodeTag, SourceOwner};
use crate::check::time_units::{package_unit_scale, scalar_type_key};
use crate::value::unit::DimensionEquivalencePreimage;
use filament_checked::key::DeclarationKey;
use fsl_foundation::source::provenance::RawSourceRef;

/// Why a dimension equivalence was refused past name resolution (FSpec
/// FR-142 "Dimension equivalence" steps 3 to 7).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EquivalenceFault {
    /// Step 3, a pair another declaration already names, or step 7, a
    /// cycle of base pairs whose ratios do not multiply to one:
    /// `invalid_package`/`conflicting-definition`.
    Conflicting,
    /// Step 4, a unit not of the dimension it is named for, or step 6, two
    /// derived dimensions whose maps or root ratio disagree:
    /// `invalid_package`/`incompatible-definition`.
    Incompatible,
    /// Step 5, an affine unit or a ratio number that is not positive:
    /// `invalid_package`/`invalid-value`.
    InvalidValue,
}

/// What a dimension-equivalence refusal retains (FSpec FR-142 "Dimension
/// equivalence"): the declarations, dimensions, units and values its step
/// names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EquivalenceRetained {
    /// An equivalence declaration: its two dimension names as written and
    /// its span.
    Declaration {
        /// The two dimension names, in written order.
        dimensions: [String; 2],
        /// The declaration's span.
        span: Span,
    },
    /// A dimension: its name as written and its node key, when fixed.
    Dimension {
        /// The name as written.
        name: String,
        /// The dimension node's key.
        key: Option<NodeKey>,
    },
    /// A unit, by its name as written.
    Unit {
        /// The name as written.
        name: String,
    },
    /// A value: a unit's composed offset or a ratio number.
    Value(StorageBox<Rational>),
}

/// One admitted dimension equivalence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DimensionEquivalence {
    /// The structural node key.
    pub key: NodeKey,
    /// The two related dimension nodes, in ascending structural key order.
    pub dimensions: [NodeKey; 2],
    /// One canonical root of `dimensions[0]` in canonical roots of
    /// `dimensions[1]`.
    pub root_scale: StorageBox<Rational>,
    /// The declaration's span.
    pub span: Span,
    /// The source unit that declared this equivalence.
    pub owner: SourceOwner,
}

/// The equivalence classes of the admitted pairs (FSpec FR-142 "Effect"):
/// each member's class root (the least dimension key of its class) and the
/// size of one of its canonical roots in canonical roots of the class root.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct EquivalenceClasses {
    members: BTreeMap<NodeKey, (NodeKey, StorageBox<Rational>)>,
}

impl DebugWith for EquivalenceClasses {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { members } = self;
        f.debug_struct("EquivalenceClasses")
            .field(
                "members",
                &members
                    .iter()
                    .map(|(key, value)| {
                        (
                            NodeKeyDebug(key, table),
                            (NodeKeyDebug(&value.0, table), &value.1),
                        )
                    })
                    .collect::<Vec<_>>(),
            )
            .finish()
    }
}

impl std::fmt::Debug for EquivalenceClasses {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl EquivalenceClasses {
    /// The classes `equivalences` derive, computed under `bounds` and
    /// `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of the bounds or storage.
    pub fn new(
        equivalences: &[DimensionEquivalence],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let pairs: Vec<_> = equivalences
            .iter()
            .map(|equivalence| {
                let [first, second] = equivalence.dimensions.clone();
                (first, second, equivalence.root_scale.clone())
            })
            .collect();
        Self::from_pairs(&pairs, bounds, storage)
    }

    /// The classes of admitted dimension pairs and their ordered root ratios.
    /// Package readers use the same class construction as source assembly.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of the bounds or storage.
    pub fn from_pairs(
        pairs: &[(NodeKey, NodeKey, StorageBox<Rational>)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            members: sizes(pairs, Exact::new(bounds, storage))?,
        })
    }

    /// `dimension`'s class root and the size of its canonical root in
    /// canonical roots of the class root; a dimension in no pair is its own
    /// class with size one, retained under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of the bounds or storage.
    pub fn class(
        &self,
        dimension: NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(NodeKey, StorageBox<Rational>), Stop> {
        match self.members.get(&dimension) {
            Some(class) => Ok(class.clone()),
            None => {
                let exact = Exact::new(bounds, storage);
                Ok((dimension, exact.retain(exact.rational_one()?)?))
            }
        }
    }

    /// Every admitted class member, its least-key representative and the
    /// size of its canonical root in that representative's canonical roots.
    /// These are the runtime unit graph's membership rows (FSV FR-134),
    /// each size copied under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of the bounds or storage.
    pub fn memberships(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<(NodeKey, NodeKey, Rational)>, Stop> {
        self.members
            .iter()
            .map(|(member, (representative, size))| {
                Ok((
                    member.clone(),
                    representative.clone(),
                    size.checked_copy(bounds, storage)?,
                ))
            })
            .collect()
    }
}

/// Each node of `pairs` (`root(a) = r × root(b)`) with its component's least
/// key and its root's size in roots of that key.
fn sizes(
    pairs: &[(NodeKey, NodeKey, StorageBox<Rational>)],
    exact: Exact<'_>,
) -> Result<BTreeMap<NodeKey, (NodeKey, StorageBox<Rational>)>, Stop> {
    let one = exact.retain(exact.rational_one()?)?;
    let mut adjacent: BTreeMap<NodeKey, Vec<(NodeKey, StorageBox<Rational>)>> = BTreeMap::new();
    for (first, second, ratio) in pairs {
        adjacent
            .entry(first.clone())
            .or_default()
            .push((second.clone(), ratio.clone()));
        if !ratio.is_zero() {
            let inverse = exact.retain(exact.rational_div(&one, ratio)?)?;
            adjacent
                .entry(second.clone())
                .or_default()
                .push((first.clone(), inverse));
        }
    }
    let mut members = BTreeMap::new();
    // Ascending keys: the first unvisited node is its component's least key.
    for root in adjacent.keys() {
        if members.contains_key(root) {
            continue;
        }
        members.insert(root.clone(), (root.clone(), one.clone()));
        let mut pending = VecDeque::from([root.clone()]);
        while let Some(node) = pending.pop_front() {
            let Some((_, size)) = members.get(&node).cloned() else {
                continue;
            };
            for (next, ratio) in adjacent.get(&node).into_iter().flatten() {
                if members.contains_key(next) {
                    continue;
                }
                // root(node) = ratio × root(next), so root(next) is
                // size / ratio class roots.
                if !ratio.is_zero() {
                    let next_size = exact.retain(exact.rational_div(&size, ratio)?)?;
                    members.insert(next.clone(), (root.clone(), next_size));
                    pending.push_back(next.clone());
                }
            }
        }
    }
    Ok(members)
}

/// What a dimension name names: a dimension form of the unit, by its name,
/// or a dimension of an admitted domain package, by its FCD identity.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum DimensionRef {
    Source(String),
    Package(DeclarationKey),
}

/// A resolved dimension: what it names, its label as written, its key and
/// normalized base map when they are fixed (a base dimension's map is
/// itself with exponent one), and whether it is a base dimension.
#[derive(Clone)]
struct Dimension {
    id: DimensionRef,
    label: String,
    key: Option<NodeKey>,
    map: Option<BTreeMap<NodeKey, StorageBox<Integer>>>,
    base: bool,
}

impl Dimension {
    /// The key the equivalence relates this dimension by: a model's base
    /// dimension is the `scalar_type` node its time units name, keyed by its
    /// declaration; any other dimension is keyed as resolved.
    fn node_key(&self, exact: Exact<'_>) -> Result<Option<NodeKey>, Stop> {
        match &self.id {
            DimensionRef::Package(declaration) if self.base => {
                scalar_type_key(declaration, "dimension", exact).map(Some)
            }
            _ => Ok(self.key.clone()),
        }
    }

    fn retained(&self) -> EquivalenceRetained {
        EquivalenceRetained::Dimension {
            name: self.label.clone(),
            key: self.key.clone(),
        }
    }
}

/// A resolved unit: the dimension it belongs to and, when its target chain
/// fixes one, its composed scale and offset to that dimension's root.
#[derive(Clone)]
struct Unit {
    name: String,
    dimension: DimensionRef,
    composed: Option<Composed>,
    /// Whether the unit is a package's: a package unit's chain was admitted
    /// at intake, so one that fixes no scale is refused here rather than at
    /// a dimension's turn.
    package: bool,
}

/// What the unit's own dimension and unit declarations fix: provisionally,
/// before the topology is decided, or as the admitted graph holds them.
pub(super) enum SourceView<'a> {
    /// Before the first dimension turn: the base dimensions' keys and each
    /// unit's chain as far as it is sound.
    Provisional(&'a Provisional),
    /// After the last turn: the admitted graph's keys, maps and units.
    Admitted(&'a Assembled),
}

impl SourceView<'_> {
    fn dimension(&self, name: &str, exact: Exact<'_>) -> Result<Option<Dimension>, Stop> {
        let id = DimensionRef::Source(name.to_owned());
        Ok(match self {
            Self::Provisional(fixed) => {
                if let Some(key) = fixed.bases.get(name) {
                    return Ok(Some(Dimension {
                        id,
                        label: name.to_owned(),
                        key: Some(key.clone()),
                        map: Some(BTreeMap::from([(
                            key.clone(),
                            exact.retain(Integer::one())?,
                        )])),
                        base: true,
                    }));
                }
                fixed.derived.contains(name).then(|| Dimension {
                    id,
                    label: name.to_owned(),
                    key: None,
                    map: None,
                    base: false,
                })
            }
            Self::Admitted(assembled) => {
                let Some((key, map)) = assembled.dimensions.get(name) else {
                    return Ok(None);
                };
                let base = map.len() == 1
                    && map
                        .get(key)
                        .is_some_and(|exponent| **exponent == Integer::one());
                Some(Dimension {
                    id,
                    label: name.to_owned(),
                    key: Some(key.clone()),
                    map: Some(map.clone()),
                    base,
                })
            }
        })
    }

    fn unit(&self, name: &str) -> Option<Unit> {
        match self {
            Self::Provisional(fixed) => {
                let (dimension, composed) = fixed.units.get(name)?;
                Some(Unit {
                    name: name.to_owned(),
                    dimension: dimension_ref(dimension),
                    composed: composed.clone(),
                    package: false,
                })
            }
            Self::Admitted(assembled) => {
                let unit = assembled.units.get(name)?;
                Some(Unit {
                    name: name.to_owned(),
                    dimension: dimension_ref(&unit.named),
                    composed: Some((unit.scale.clone(), unit.offset.clone())),
                    package: false,
                })
            }
        }
    }
}

/// What a source unit's `:` name denotes, as an equivalence names it.
fn dimension_ref(named: &UnitDimension) -> DimensionRef {
    match named {
        UnitDimension::Source(name) => DimensionRef::Source(name.clone()),
        UnitDimension::Package(declaration) => DimensionRef::Package(declaration.clone()),
    }
}

/// The names one unit of compilation sees: its own dimensions and units
/// and those of each selected package by its model alias.
struct Scope<'a> {
    source: SourceView<'a>,
    models: &'a [AdmittedModel],
    /// Each unit's model aliases bound to their packages.
    spellings: &'a ModelSpellings,
    /// The source unit of each declaration admitted from another unit.
    units: &'a BTreeMap<String, RawSourceRef>,
    exact: Exact<'a>,
}

impl Scope<'_> {
    /// The model the unit declaring `form` binds `alias` to (FR-480
    /// "Selections and imports").
    fn model(&self, at: usize, alias: &str) -> Option<&AdmittedModel> {
        self.spellings
            .model(self.models, self.units.get(&source_owner_key(at)), alias)
    }

    #[ix_trace_rs::string_edge]
    fn dimension(&self, at: usize, name: &NameForm) -> Result<Option<Dimension>, Stop> {
        let Some((alias, rest)) = name.name.split_once("::") else {
            return self.source.dimension(&name.name, self.exact);
        };
        let Some(model) = self.model(at, alias) else {
            return Ok(None);
        };
        let Some(dimension) = model.dimensions.iter().find(|d| d.name == rest) else {
            return Ok(None);
        };
        let Some((key, map, _)) =
            super::units::package_dimension(model, dimension, &mut Vec::new(), self.exact)?
        else {
            return Ok(None);
        };
        Ok(Some(Dimension {
            id: DimensionRef::Package(dimension.key.clone()),
            label: name.name.clone(),
            key: Some(key),
            map: Some(map),
            base: dimension.base,
        }))
    }

    #[ix_trace_rs::string_edge]
    fn unit(&self, at: usize, name: &str) -> Result<Option<Unit>, Stop> {
        let Some((alias, rest)) = name.split_once("::") else {
            return Ok(self.source.unit(name));
        };
        let Some(model) = self.model(at, alias) else {
            return Ok(None);
        };
        let Some(unit) = model.units.iter().find(|unit| unit.name == rest) else {
            return Ok(None);
        };
        let composed = match package_unit_scale(unit, &model.units, self.exact)? {
            Some((scale, offset)) => Some((self.exact.retain(scale)?, self.exact.retain(offset)?)),
            None => None,
        };
        Ok(Some(Unit {
            name: name.to_owned(),
            dimension: DimensionRef::Package(unit.dimension.clone()),
            composed,
            package: true,
        }))
    }
}

/// A declaration past steps 1 and 2.
struct Resolved<'f> {
    /// The declaration's position among the package's equivalences.
    at: usize,
    form: &'f DimensionEquivalenceForm,
    dimensions: [Dimension; 2],
    units: [Unit; 2],
}

impl Resolved<'_> {
    fn retained(&self) -> EquivalenceRetained {
        EquivalenceRetained::Declaration {
            dimensions: [
                self.dimensions[0].label.clone(),
                self.dimensions[1].label.clone(),
            ],
            span: self.form.span,
        }
    }

    fn pair(&self) -> BTreeSet<DimensionRef> {
        BTreeSet::from([self.dimensions[0].id.clone(), self.dimensions[1].id.clone()])
    }

    /// The two dimensions' keys, both fixed for a base pair and after the
    /// last turn.
    fn keys(&self) -> Option<[NodeKey; 2]> {
        Some([
            self.dimensions[0].key.clone()?,
            self.dimensions[1].key.clone()?,
        ])
    }

    /// The two dimensions' keys as the emitted node relates them.
    fn emitted_keys(&self, exact: Exact<'_>) -> Result<Option<[NodeKey; 2]>, Stop> {
        let [first, second] = &self.dimensions;
        Ok(first
            .node_key(exact)?
            .zip(second.node_key(exact)?)
            .map(|(first, second)| [first, second]))
    }
}

fn error(cause: AssemblyCause, span: Span) -> AssemblyError {
    AssemblyError { cause, span }
}

fn refused(
    fault: EquivalenceFault,
    retained: Vec<EquivalenceRetained>,
    span: Span,
) -> AssemblyError {
    error(
        AssemblyCause::DimensionEquivalence { fault, retained },
        span,
    )
}

/// A ratio number's exact value, or the error it is.
fn ratio_number(
    number: &RatioNumberForm,
    limits: AssemblyLimits,
    exact: Exact<'_>,
) -> Result<Rational, AssemblyError> {
    let stopped = |stop| error(AssemblyCause::Stopped(stop), number.span);
    let denominator = match number.kind {
        RatioNumberKind::Integer | RatioNumberKind::Rational => number
            .second
            .to_integer(exact.bounds(), exact.storage())
            .map_err(stopped)?,
        RatioNumberKind::Decimal => {
            match number
                .second
                .to_u64()
                .filter(|scale| *scale <= limits.decimal_scale)
            {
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
    exact.ratio(&numerator, &denominator).map_err(stopped)
}

fn positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// Which declarations FR-091's assembler decides in one call.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Phase {
    /// Before the first dimension turn: every declaration's steps 1 and 2,
    /// and the base pairs' steps 3 to 5 and 7. Admits nothing.
    Base,
    /// After the last turn: every declaration, admitted with its key.
    All,
}

/// Stable declaration key used to retain the source owner of an
/// equivalence form while admitted units are combined.
pub(super) fn source_owner_key(at: usize) -> String {
    format!("dimension_equivalence:{at}")
}

/// Who owns the equivalences being decided: the unit's own owner, the
/// owner of each declaration admitted from another source unit, and the
/// package every node key names.
#[derive(Clone, Copy)]
pub(super) struct Ownership<'a> {
    pub(super) owner: &'a SourceOwner,
    pub(super) source_owners: &'a BTreeMap<String, SourceOwner>,
    /// The source unit of each declaration admitted from another unit,
    /// which reads its model aliases through `spellings`.
    pub(super) units: &'a BTreeMap<String, RawSourceRef>,
    pub(super) spellings: &'a ModelSpellings,
    pub(super) package_name: &'a str,
}

/// The unit's dimension equivalences decided in `phase`: in
/// [`Phase::Base`] no equivalence and every error of that phase, in
/// [`Phase::All`] the admitted equivalences or every error found.
#[implements("FR-091-AC-60", "FR-091-AC-68")]
pub(super) fn assemble(
    forms: &[DimensionEquivalenceForm],
    source: SourceView<'_>,
    models: &[AdmittedModel],
    ownership: Ownership<'_>,
    limits: AssemblyLimits,
    phase: Phase,
    exact: Exact<'_>,
) -> Result<Vec<DimensionEquivalence>, Vec<AssemblyError>> {
    let whole = forms
        .first()
        .map_or(Span { start: 0, end: 0 }, |form| form.span);
    decide(forms, source, models, ownership, limits, phase, exact)
        .unwrap_or_else(|stop| Err(vec![error(AssemblyCause::Stopped(stop), whole)]))
}

/// [`assemble`], a kernel stop ending the decision.
fn decide(
    forms: &[DimensionEquivalenceForm],
    source: SourceView<'_>,
    models: &[AdmittedModel],
    ownership: Ownership<'_>,
    limits: AssemblyLimits,
    phase: Phase,
    exact: Exact<'_>,
) -> Result<Result<Vec<DimensionEquivalence>, Vec<AssemblyError>>, Stop> {
    let Ownership {
        owner,
        source_owners,
        units,
        spellings,
        package_name,
    } = ownership;
    let scope = Scope {
        source,
        models,
        spellings,
        units,
        exact,
    };
    let mut errors = Vec::new();
    // Steps 1 and 2, in source order.
    let mut base = Vec::new();
    let mut derived = Vec::new();
    'forms: for (at, form) in forms.iter().enumerate() {
        let mut dimensions = Vec::with_capacity(2);
        for name in &form.dimensions {
            match scope.dimension(at, name)? {
                Some(dimension) => dimensions.push(dimension),
                None => {
                    errors.push(error(
                        AssemblyCause::UnresolvedQuantityName {
                            name: name.name.clone(),
                        },
                        name.span,
                    ));
                    continue 'forms;
                }
            }
        }
        let mut units = Vec::with_capacity(2);
        for term in &form.ratio {
            match scope.unit(at, &term.unit.name)? {
                Some(unit) => units.push(unit),
                None => {
                    let name = term.unit.name.clone();
                    let cause = if term.unit.is_qualified() {
                        AssemblyCause::UnresolvedQuantityName { name }
                    } else {
                        AssemblyCause::UnresolvedUnitName {
                            packages: scope
                                .spellings
                                .declaring_packages(scope.units.get(&source_owner_key(at)), &name),
                            name,
                        }
                    };
                    errors.push(error(cause, term.unit.span));
                    continue 'forms;
                }
            }
        }
        let (Ok(dimensions), Ok(units)) = (
            <[Dimension; 2]>::try_from(dimensions),
            <[Unit; 2]>::try_from(units),
        ) else {
            continue;
        };
        if dimensions[0].id == dimensions[1].id {
            let label = dimensions[0].label.clone();
            errors.push(error(
                AssemblyCause::QuantityCycle {
                    edges: vec![(label.clone(), label)],
                },
                form.span,
            ));
            continue;
        }
        let resolved = Resolved {
            at,
            form,
            dimensions,
            units,
        };
        if resolved.dimensions.iter().all(|dimension| dimension.base) {
            base.push(resolved);
        } else {
            derived.push(resolved);
        }
    }

    // Phase one: base pairs, steps 3 to 5 in source order, then step 7.
    let mut admitted: Vec<(&Resolved<'_>, StorageBox<Rational>)> = Vec::new();
    let mut named: Vec<&Resolved<'_>> = Vec::new();
    for resolved in &base {
        if let Some(ratio) = steps_three_to_five(resolved, &named, limits, &mut errors, exact)? {
            admitted.push((resolved, ratio));
        }
        named.push(resolved);
    }
    let mut consistent: Vec<(&Resolved<'_>, StorageBox<Rational>)> = Vec::new();
    for (resolved, ratio) in admitted {
        let Some([first, second]) = resolved.keys() else {
            continue;
        };
        match path(&consistent, first, second, exact)? {
            Some((implied, cycle)) if *implied != *ratio => {
                let mut retained: Vec<_> = cycle
                    .into_iter()
                    .filter_map(|index| consistent.get(index).map(|(declaration, _)| *declaration))
                    .chain([resolved])
                    .collect();
                retained.sort_by_key(|declaration| declaration.form.span.start);
                errors.push(refused(
                    EquivalenceFault::Conflicting,
                    retained
                        .iter()
                        .map(|declaration| declaration.retained())
                        .collect(),
                    resolved.form.span,
                ));
            }
            Some(_) | None => consistent.push((resolved, ratio)),
        }
    }
    if phase == Phase::Base {
        return Ok(if errors.is_empty() {
            Ok(Vec::new())
        } else {
            Err(errors)
        });
    }

    // The base classes: each base dimension's representative and root size.
    let classes = sizes(
        &consistent
            .iter()
            .filter_map(|(resolved, ratio)| {
                let [first, second] = resolved.keys()?;
                Some((first, second, ratio.clone()))
            })
            .collect::<Vec<_>>(),
        exact,
    )?;
    let one = exact.retain(exact.rational_one()?)?;
    let class_of = |base: NodeKey| {
        classes
            .get(&base)
            .cloned()
            .unwrap_or_else(|| (base, one.clone()))
    };
    // A dimension's map over the class representatives, and the size its
    // root has against the product of those representatives' roots; `None`
    // for a dimension whose map is not fixed.
    #[allow(clippy::type_complexity)]
    let over_classes =
        |dimension: &Dimension| -> Result<Option<(BTreeMap<NodeKey, Integer>, Rational)>, Stop> {
            let Some(dimension_map) = dimension.map.as_ref() else {
                return Ok(None);
            };
            let mut map: BTreeMap<NodeKey, Integer> = BTreeMap::new();
            let mut size = exact.rational_one()?;
            for (base, exponent) in dimension_map {
                let (representative, ratio) = class_of(base.clone());
                let total = match map.get(&representative) {
                    Some(entry) => exact.add(entry, exponent)?,
                    None => exact.copy(exponent)?,
                };
                map.insert(representative, total);
                let power = ratio.pow(exponent, exact.bounds(), exact.storage())?;
                size = exact.rational_mul(&size, &power)?;
            }
            map.retain(|_, exponent| !exponent.is_zero());
            Ok(Some((map, size)))
        };

    // Phase two: every other pair, steps 3 to 6 in source order.
    let mut kept: Vec<(&Resolved<'_>, StorageBox<Rational>)> = consistent;
    for resolved in &derived {
        let Some(ratio) = steps_three_to_five(resolved, &named, limits, &mut errors, exact)? else {
            named.push(resolved);
            continue;
        };
        named.push(resolved);
        let incompatible = |errors: &mut Vec<AssemblyError>| {
            errors.push(refused(
                EquivalenceFault::Incompatible,
                vec![
                    resolved.dimensions[0].retained(),
                    resolved.dimensions[1].retained(),
                ],
                resolved.form.span,
            ));
        };
        let (Some((first_map, first_size)), Some((second_map, second_size))) = (
            over_classes(&resolved.dimensions[0])?,
            over_classes(&resolved.dimensions[1])?,
        ) else {
            incompatible(&mut errors);
            continue;
        };
        let fixed = if second_size.is_zero() {
            None
        } else {
            Some(exact.rational_div(&first_size, &second_size)?)
        };
        if first_map != second_map || fixed.as_ref() != Some(&*ratio) {
            incompatible(&mut errors);
            continue;
        }
        kept.push((resolved, ratio));
    }
    if !errors.is_empty() {
        return Ok(Err(errors));
    }

    // Keys, in source order.
    kept.sort_by_key(|(resolved, _)| resolved.form.span.start);
    let mut equivalences = Vec::with_capacity(kept.len());
    for (resolved, ratio) in kept {
        let fault = |cause| vec![error(cause, resolved.form.span)];
        let non_canonical = || {
            fault(AssemblyCause::nominal(
                filament_semantic_value::semantic_node::InvalidSemanticGraph {
                    cause:
                        filament_semantic_value::semantic_node::SemanticGraphCause::NonCanonicalPreimage,
                }
                .into(),
            ))
        };
        let Some([first, second]) = resolved.emitted_keys(exact)? else {
            return Ok(Err(non_canonical()));
        };
        let source_owner = source_owners
            .get(&source_owner_key(resolved.at))
            .unwrap_or(owner);
        let node_owner = source_owner.node_owner(package_name);
        let Some(preimage) = DimensionEquivalencePreimage::new(
            node_owner.clone(),
            first,
            second,
            &ratio,
            exact.bounds(),
            exact.storage(),
        )?
        else {
            return Ok(Err(non_canonical()));
        };
        let [first, second] = preimage.dimensions();
        let key = crate::check::derived_node_key(
            package_name,
            NodeTag::ScalarType,
            "dimension_equivalence",
            vec![PathSegment::Node(first), PathSegment::Node(second)],
            0,
            exact.bounds(),
            exact.storage(),
        )?;
        equivalences.push(DimensionEquivalence {
            key,
            dimensions: preimage.dimensions(),
            root_scale: exact.retain(exact.copy_rational(preimage.root_scale())?)?,
            span: resolved.form.span,
            owner: source_owner.clone(),
        });
    }
    Ok(Ok(equivalences))
}

/// Steps 3 to 5 of one declaration: its root ratio, or `None` with the
/// refusal pushed. A source unit whose target chain fixes no scale is
/// decided up to step 4: its dimension's turn reports the defect.
fn steps_three_to_five(
    resolved: &Resolved<'_>,
    named: &[&Resolved<'_>],
    limits: AssemblyLimits,
    errors: &mut Vec<AssemblyError>,
    exact: Exact<'_>,
) -> Result<Option<StorageBox<Rational>>, Stop> {
    let span = resolved.form.span;
    if let Some(earlier) = named
        .iter()
        .filter(|earlier| earlier.form.span.start < span.start)
        .find(|earlier| earlier.pair() == resolved.pair())
    {
        errors.push(refused(
            EquivalenceFault::Conflicting,
            vec![earlier.retained(), resolved.retained()],
            span,
        ));
        return Ok(None);
    }
    // Step 4: each unit belongs to the dimension it is named for.
    for (unit, dimension) in resolved.units.iter().zip(&resolved.dimensions) {
        if unit.dimension != dimension.id {
            errors.push(refused(
                EquivalenceFault::Incompatible,
                vec![
                    EquivalenceRetained::Unit {
                        name: unit.name.clone(),
                    },
                    dimension.retained(),
                ],
                span,
            ));
            return Ok(None);
        }
    }
    let mut scales = Vec::with_capacity(2);
    for (unit, dimension) in resolved.units.iter().zip(&resolved.dimensions) {
        match &unit.composed {
            Some(composed) => scales.push(composed),
            // A package unit's chain was admitted, so one that fixes no
            // scale is not a unit of the dimension's graph.
            None if unit.package => {
                errors.push(refused(
                    EquivalenceFault::Incompatible,
                    vec![
                        EquivalenceRetained::Unit {
                            name: unit.name.clone(),
                        },
                        dimension.retained(),
                    ],
                    span,
                ));
                return Ok(None);
            }
            None => return Ok(None),
        }
    }
    // Step 5: an affine unit, or a ratio number that is not positive.
    for (unit, (_, offset)) in resolved.units.iter().zip(&scales) {
        if !offset.is_zero() {
            errors.push(refused(
                EquivalenceFault::InvalidValue,
                vec![
                    EquivalenceRetained::Unit {
                        name: unit.name.clone(),
                    },
                    EquivalenceRetained::Value(offset.clone()),
                ],
                span,
            ));
            return Ok(None);
        }
    }
    let mut numbers = Vec::with_capacity(2);
    for term in &resolved.form.ratio {
        match ratio_number(&term.number, limits, exact) {
            Ok(number) if positive(&number) => numbers.push(number),
            Ok(number) => {
                errors.push(refused(
                    EquivalenceFault::InvalidValue,
                    vec![
                        resolved.retained(),
                        EquivalenceRetained::Value(exact.retain(number)?),
                    ],
                    span,
                ));
                return Ok(None);
            }
            Err(refusal) => {
                errors.push(refusal);
                return Ok(None);
            }
        }
    }
    // `x U = y V`, `U` being `a` roots of the first and `V` `b` roots of the
    // second: one root of the first is `(y × b) / (x × a)` of the second.
    let ([x, y], [(a, _), (b, _)]) = (numbers.as_slice(), scales.as_slice()) else {
        return Ok(None);
    };
    let divisor = exact.rational_mul(x, a)?;
    if divisor.is_zero() {
        return Ok(None);
    }
    let ratio = exact.rational_div(&exact.rational_mul(y, b)?, &divisor)?;
    exact.retain(ratio).map(Some)
}

/// The root ratio `pairs` imply between `from` and `to` (`root(from) = r ×
/// root(to)`) and the indexes of the pairs on that path, when they are
/// connected.
#[allow(clippy::type_complexity)]
fn path(
    pairs: &[(&Resolved<'_>, StorageBox<Rational>)],
    from: NodeKey,
    to: NodeKey,
    exact: Exact<'_>,
) -> Result<Option<(StorageBox<Rational>, Vec<usize>)>, Stop> {
    let one = exact.retain(exact.rational_one()?)?;
    let mut reached: BTreeMap<NodeKey, (StorageBox<Rational>, Vec<usize>)> =
        BTreeMap::from([(from.clone(), (one, Vec::new()))]);
    let mut pending = VecDeque::from([from]);
    while let Some(node) = pending.pop_front() {
        let Some((size, via)) = reached.get(&node).cloned() else {
            continue;
        };
        for (index, (resolved, ratio)) in pairs.iter().enumerate() {
            let Some([first, second]) = resolved.keys() else {
                continue;
            };
            // root(from) = size × root(node); root(first) = ratio × root(second).
            let step = if first == node {
                Some((second, exact.rational_mul(&size, ratio)?))
            } else if second == node && !ratio.is_zero() {
                Some((first, exact.rational_div(&size, ratio)?))
            } else {
                None
            };
            let Some((next, next_size)) = step else {
                continue;
            };
            if reached.contains_key(&next) {
                continue;
            }
            let mut next_via = via.clone();
            next_via.push(index);
            reached.insert(next.clone(), (exact.retain(next_size)?, next_via));
            pending.push_back(next);
        }
    }
    Ok(reached.remove(&to))
}
