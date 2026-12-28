// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 Behavior: the state copies. Each field of each universe object is
//! one constant of the field's SMT sort, named `s<i>.<object>.<field>`; an
//! optional field also has a `Bool` presence constant
//! `s<i>.<object>.<field>.present`.
//!
//! Exact state values use the same recursive positional schema in declarations,
//! initial predicates, transitions, equality, and model recovery. Products use
//! declaration-order `.f<i>` leaves; unions use an integer tag and per-arm
//! `.u<i>.p<j>` leaves; bounded collections and maps use a length and active
//! `.e<i>` prefix; text uses a bounded scalar vector, with a byte-length leaf
//! for BinaryUtf8. Native option payload and optional record-slot presence have
//! distinct leaves. Exact relation terms for every admitted text profile are
//! formed from checked native `Text` values, whose retained scalar sequence
//! is already normalized by the Text value/type binding; these are concrete
//! terms, not arbitrary raw-codepoint solver variables.
//!
//! FSpec FR-837's admitted operation fragment is concrete literal value
//! formation, state projection/frame equality, and native equality over these shapes;
//! Rational and Decimal scalar arithmetic and ordering use the exact numeric
//! scalar route. Production authored induction uses this same recursive layout
//! for structural, rational, and decimal binders, constraints, equality, and
//! model recovery. Collection
//! query/index/remove/fold operations and
//! union `Case` dispatch are outside this fragment and remain typed expression
//! refusals. Map construction is admitted when each key pair is statically
//! distinct; a possible duplicate collision remains a typed refusal because
//! native map construction refuses the whole value.
//! The recursive sort, term, equality, constraint, and model paths below are
//! exhaustive for every admitted shape, including nested option/product/union
//! and bounded collection/map members.

use filament_exact::{
    length_amount, Bounds, CollectionKind, EnumMember, FieldValue, Integer, IntegerArithmetic,
    Needed, PhysicalStop, Presence, Rational, Stop, StorageBox, StorageBudget, TextProfile,
    UnionMember, UnionValue, Value, ValueType,
};
use filament_semantic_value::declaration::CompositeShape;
use ix_trace_rs::implements;
use std::ops::Not;

use crate::simulation::model::SymbolicSubject;
use crate::smt::exact_model::ExactModelFootprint;
use crate::smt::exact_tuple::{decimal_term, rational_term};
use crate::smt::expression::ExactKind;
use crate::smt::script::{symbol, Script, Sort, Term};
use crate::smt::{Refusal, SmtEncodingRefusal};

/// One state copy: the prefix of the names of its constants, `s<i>`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StateCopy(String);

impl StateCopy {
    /// The copy at `position` of a single subject.
    pub(crate) fn at(position: u64) -> Self {
        Self(format!("s{position}"))
    }

    /// The copy of trace variable `variable` at joint position `position` of
    /// a hyper query, `s<i>.<t>`.
    pub(crate) fn hyper(position: u64, variable: &str) -> Self {
        Self(format!("s{position}.{variable}"))
    }
}

/// The state an expression reads: a declared copy, or a candidate post-state
/// that takes literals for the fields an operation may write and the base
/// copy's constants for every other field (FR-120 "Post-states").
#[derive(Clone, Debug)]
pub(crate) enum StateRef {
    /// A declared copy.
    Copy(StateCopy),
    /// A candidate over `base`.
    Candidate {
        /// The copy the unwritten fields keep.
        base: StateCopy,
        /// The literal of each written field, by (object, field) position.
        written: std::rc::Rc<Vec<((usize, usize), FieldTerms)>>,
    },
}

impl StateRef {
    /// The terms of `field` of `object` in this state, a candidate's
    /// literals copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn terms(
        &self,
        layout: &StateLayout,
        (object, field): (usize, usize),
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<FieldTerms>, Stop> {
        match self {
            Self::Copy(copy) => Ok(layout.terms(copy, object, field)),
            Self::Candidate { base, written } => {
                match written.iter().find(|(at, _)| *at == (object, field)) {
                    Some((_, terms)) => terms.checked_copy(bounds, storage).map(Some),
                    None => Ok(layout.terms(base, object, field)),
                }
            }
        }
    }
}

/// The SMT sort of one field's value constant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FieldSort {
    /// `Bool`.
    Bool,
    /// `Int`, with the inclusive range its declared type admits.
    Int(Option<(StorageBox<Integer>, StorageBox<Integer>)>),
    /// The exact arithmetic sort of a required immutable field.
    Exact(ExactKind),
    /// A declaration-order record or tuple product.
    Product(Vec<(String, FieldSort)>),
    /// A discriminated union with one positional product per arm.
    Union(Vec<(String, Vec<FieldSort>)>),
    /// A bounded collection with a retained active prefix.
    Collection {
        kind: CollectionKind,
        minimum: u64,
        maximum: u64,
        element: Box<FieldSort>,
    },
    /// A bounded map represented by active-prefix key/value pairs.
    Map {
        minimum: u64,
        maximum: u64,
        key: Box<FieldSort>,
        value: Box<FieldSort>,
    },
    /// A bounded retained text value represented by normalized scalar slots.
    Text {
        minimum: u64,
        maximum: u64,
        profile: TextProfile,
    },
    /// A nested optional value, distinct from a top-level object's field
    /// presence marker.
    Option(Box<FieldSort>),
    /// An optional record position, which is absent independently of an
    /// optional value stored in that position.
    Slot(Box<FieldSort>),
}

/// The name of a value type that has no SMT sort.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{0} has no SMT sort")]
struct NoSort(&'static str);

fn completed<T>(outcome: filament_exact::Outcome<T>) -> Result<T, Stop> {
    match outcome {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Stopped(stop) => Err(stop),
    }
}

/// The sort `value_type` has, or the name of the type that has none, its
/// range's ends held under `bounds` and `storage`.
///
/// # Errors
/// The stop of copying or holding a range end.
#[implements("FSpec-FR-837-AC-1")]
fn sort_of(
    value_type: &ValueType,
    exact: bool,
    types: Option<&filament_semantic_value::declaration::TypeEnvironment>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<FieldSort, NoSort>, Stop> {
    sort_of_inner(value_type, exact, types, bounds, storage, &mut Vec::new())
}

fn sort_of_inner(
    value_type: &ValueType,
    exact: bool,
    types: Option<&filament_semantic_value::declaration::TypeEnvironment>,
    bounds: &Bounds,
    storage: &StorageBudget,
    active: &mut Vec<filament_exact::NodeKey>,
) -> Result<Result<FieldSort, NoSort>, Stop> {
    let held = |end: Integer| StorageBox::admitted(end, bounds, storage);
    Ok(match value_type {
        ValueType::Boolean => Ok(FieldSort::Bool),
        ValueType::Integer => Ok(FieldSort::Int(None)),
        ValueType::Int(interval) => Ok(FieldSort::Int(Some((
            held(interval.lower().checked_copy(bounds, storage)?)?,
            held(interval.upper().checked_copy(bounds, storage)?)?,
        )))),
        ValueType::Enum(shape) => {
            let count = shape.variants().count();
            Ok(FieldSort::Int(Some((
                held(Integer::zero())?,
                held(Integer::from(count.saturating_sub(1)))?,
            ))))
        }
        ValueType::Rational(_) if exact => Ok(FieldSort::Exact(ExactKind::Rational)),
        ValueType::Decimal(_) if exact => Ok(FieldSort::Exact(ExactKind::Decimal)),
        ValueType::Rational(_) => Err(NoSort("a Rational")),
        ValueType::Decimal(_) => Err(NoSort("a Decimal")),
        ValueType::Float(_) => Err(NoSort("a Float")),
        ValueType::Quantity(_) => Err(NoSort("a Quantity")),
        ValueType::BoundedQuantity(_) => Err(NoSort("a BoundedQuantity")),
        ValueType::CarriedQuantity(_) => Err(NoSort("a CarriedQuantity")),
        ValueType::Text(text) if exact => Ok(FieldSort::Text {
            minimum: text.min(),
            maximum: text.max(),
            profile: text.profile(),
        }),
        ValueType::Text(_) => Err(NoSort("Text in a legacy solver expression")),
        ValueType::String => Err(NoSort("a String")),
        ValueType::Bytes => Err(NoSort("Bytes")),
        ValueType::JsonObject => Err(NoSort("JsonObject")),
        ValueType::Uuid => Err(NoSort("a Uuid")),
        ValueType::Timestamp => Err(NoSort("a Timestamp")),
        ValueType::Option(inner) if exact => {
            match sort_of_inner(inner, exact, types, bounds, storage, active)? {
                Ok(inner) => Ok(FieldSort::Option(Box::new(inner))),
                Err(_) => Err(NoSort("an option payload without a supported SMT sort")),
            }
        }
        ValueType::Option(_) => Err(NoSort("an Option")),
        ValueType::Composite(key) if exact => {
            if active.iter().any(|ancestor| ancestor == key) {
                return Ok(Err(NoSort("a recursive composite needs a user bound")));
            }
            active.push(key.clone());
            let result = match types {
                Some(types) => match types.composite(key, bounds, storage)? {
                    Some(declaration) => match declaration.shape() {
                        CompositeShape::Record(fields) => {
                            let mut product = Vec::new();
                            product.reserve(fields.len());
                            for field in fields {
                                let Ok(mut field_sort) = sort_of_inner(
                                    field.value_type(),
                                    exact,
                                    Some(types),
                                    bounds,
                                    storage,
                                    active,
                                )?
                                else {
                                    return Ok(Err(NoSort(
                                        "a record field without a supported SMT sort",
                                    )));
                                };
                                if field.presence() == Presence::Optional {
                                    field_sort = FieldSort::Slot(Box::new(field_sort));
                                }
                                product.push((field.name().to_owned(), field_sort));
                            }
                            Ok(FieldSort::Product(product))
                        }
                        CompositeShape::Tuple(fields) => {
                            let mut product = Vec::new();
                            product.reserve(fields.len());
                            for (index, field) in fields.iter().enumerate() {
                                let Ok(field_sort) = sort_of_inner(
                                    field,
                                    exact,
                                    Some(types),
                                    bounds,
                                    storage,
                                    active,
                                )?
                                else {
                                    return Ok(Err(NoSort(
                                        "a tuple position without a supported SMT sort",
                                    )));
                                };
                                product.push((index.to_string(), field_sort));
                            }
                            Ok(FieldSort::Product(product))
                        }
                        CompositeShape::Union(arms) => {
                            let mut variants = Vec::new();
                            variants.reserve(arms.len());
                            for arm in arms {
                                let mut fields = Vec::new();
                                fields.reserve(arm.positions().len());
                                for position in arm.positions() {
                                    let Ok(position_sort) = sort_of_inner(
                                        position,
                                        exact,
                                        Some(types),
                                        bounds,
                                        storage,
                                        active,
                                    )?
                                    else {
                                        return Ok(Err(NoSort(
                                            "a union payload without a supported SMT sort",
                                        )));
                                    };
                                    fields.push(position_sort);
                                }
                                variants.push((arm.identifier().to_owned(), fields));
                            }
                            Ok(FieldSort::Union(variants))
                        }
                    },
                    None => Err(NoSort("an undeclared composite")),
                },
                None => Err(NoSort("an undeclared composite")),
            };
            active.pop();
            result
        }
        ValueType::Composite(_) => Err(NoSort("a record, tuple or union")),
        ValueType::Collection(collection) if exact => {
            let Some(bound) = collection.bound() else {
                return Ok(Err(NoSort("an unbounded collection needs a user bound")));
            };
            let Ok(element) =
                sort_of_inner(collection.element(), exact, types, bounds, storage, active)?
            else {
                return Ok(Err(NoSort(
                    "a collection element without a supported SMT sort",
                )));
            };
            Ok(FieldSort::Collection {
                kind: collection.kind(),
                minimum: bound.minimum(),
                maximum: bound.maximum(),
                element: Box::new(element),
            })
        }
        ValueType::Collection(_) => Err(NoSort("a collection")),
        ValueType::Map(map) if exact => {
            let Some(bound) = map.bound() else {
                return Ok(Err(NoSort("an unbounded map needs a user bound")));
            };
            let Ok(key) = sort_of_inner(map.key(), exact, types, bounds, storage, active)? else {
                return Ok(Err(NoSort("a map key without a supported SMT sort")));
            };
            let Ok(value) = sort_of_inner(map.values(), exact, types, bounds, storage, active)?
            else {
                return Ok(Err(NoSort("a map value without a supported SMT sort")));
            };
            Ok(FieldSort::Map {
                minimum: bound.minimum(),
                maximum: bound.maximum(),
                key: Box::new(key),
                value: Box::new(value),
            })
        }
        ValueType::Map(_) => Err(NoSort("a Map")),
        ValueType::Reference(_) => Err(NoSort("a Reference")),
        ValueType::ClockReference => Err(NoSort("a ClockReference")),
        ValueType::Population(_) => Err(NoSort("a Population")),
    })
}

pub(super) fn exact_sort_of(
    value_type: &ValueType,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<FieldSort>, Stop> {
    Ok(sort_of(value_type, true, Some(types), bounds, storage)?.ok())
}

/// One field of one object.
#[derive(Clone, Debug)]
pub(crate) struct FieldLayout {
    name: String,
    optional: bool,
    sort: FieldSort,
}

impl FieldLayout {
    /// The field's declared name.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// Whether the field may be absent.
    pub(crate) const fn is_optional(&self) -> bool {
        self.optional
    }

    /// The sort of the field's value constant.
    pub(crate) const fn sort(&self) -> &FieldSort {
        &self.sort
    }

    pub(super) fn constants(&self) -> u64 {
        u64::from(self.optional) + self.sort.constants()
    }
}

impl FieldSort {
    fn contains_exact(&self) -> bool {
        match self {
            Self::Exact(_) => true,
            Self::Product(fields) => fields.iter().any(|(_, sort)| sort.contains_exact()),
            Self::Union(arms) => arms
                .iter()
                .any(|(_, fields)| fields.iter().any(Self::contains_exact)),
            Self::Collection { element, .. } | Self::Option(element) | Self::Slot(element) => {
                element.contains_exact()
            }
            Self::Map { key, value, .. } => key.contains_exact() || value.contains_exact(),
            Self::Bool | Self::Int(_) | Self::Text { .. } => false,
        }
    }

    fn constants(&self) -> u64 {
        match self {
            Self::Bool | Self::Int(_) | Self::Exact(ExactKind::Rational) => 1,
            Self::Exact(ExactKind::Decimal) => 2,
            Self::Text { maximum, .. } => 1_u64.saturating_add(*maximum),
            Self::Product(fields) => fields.iter().fold(0_u64, |total, (_, sort)| {
                total.saturating_add(sort.constants())
            }),
            Self::Union(arms) => {
                1_u64.saturating_add(arms.iter().fold(0_u64, |total, (_, fields)| {
                    total.saturating_add(
                        fields
                            .iter()
                            .fold(0_u64, |sum, sort| sum.saturating_add(sort.constants())),
                    )
                }))
            }
            Self::Collection {
                maximum, element, ..
            } => 1_u64.saturating_add(maximum.saturating_mul(element.constants())),
            Self::Map {
                maximum,
                key,
                value,
                ..
            } => 1_u64.saturating_add(
                maximum.saturating_mul(key.constants().saturating_add(value.constants())),
            ),
            Self::Option(inner) => 1_u64.saturating_add(inner.constants()),
            Self::Slot(inner) => 1_u64.saturating_add(inner.constants()),
        }
    }
}

/// One universe object and its fields.
#[derive(Clone, Debug)]
pub(crate) struct ObjectLayout {
    key: String,
    fields: Vec<FieldLayout>,
}

impl ObjectLayout {
    /// The object's fields in ascending name order.
    pub(crate) fn fields(&self) -> &[FieldLayout] {
        &self.fields
    }
}

/// The terms of one field at one copy: the value constant and, for an
/// optional field, the presence constant.
#[derive(Debug)]
pub(crate) struct FieldTerms {
    /// The scalar value, or the length/tag for an aggregate. Product values
    /// use `true` as a parent marker and carry their positional values in
    /// `parts`.
    pub value: Term,
    /// The presence constant; `None` for a required field.
    pub present: Option<Term>,
    /// The decimal representation selector, where the type retains one.
    pub representation: Option<Term>,
    /// Positional product members, active-prefix elements, or an option's
    /// payload, recursively represented by the same schema.
    pub parts: Vec<FieldTerms>,
}

/// Cross-crate induction binding leaf sort. The recursive schema remains
/// private to this module; replay code receives only the flattened checked
/// declarations needed by its existing query and model route.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InductionValueSort {
    /// An SMT Boolean leaf.
    Boolean,
    /// An SMT integer leaf.
    Integer,
    /// An exact SMT real leaf.
    Real,
}

/// A typed model scalar borrowed from the existing provider decoder.
#[doc(hidden)]
#[derive(Clone, Copy, Debug)]
pub enum InductionValueModel<'a> {
    /// A solver Boolean leaf.
    Boolean(&'a bool),
    /// A solver integer leaf.
    Integer(&'a Integer),
    /// An exact solver real leaf.
    Real(&'a Rational),
}

/// One declared leaf of a recursively encoded induction parameter.
#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductionValueLeaf {
    symbol: String,
    sort: InductionValueSort,
}

impl InductionValueLeaf {
    /// The canonical SMT symbol.
    pub fn symbol(&self) -> &str {
        &self.symbol
    }

    /// The leaf's SMT sort.
    pub const fn sort(&self) -> InductionValueSort {
        self.sort
    }
}

/// One checked recursive FR-837 value shape for authored induction.
///
/// Its recursive schema is the same private `FieldSort` used by model
/// lowering. Consumers cannot derive a second shape model from this handle.
#[doc(hidden)]
pub struct InductionValueLayout {
    sort: FieldSort,
    value_type: StorageBox<ValueType>,
    types: StorageBox<filament_semantic_value::declaration::TypeEnvironment>,
}

impl InductionValueLayout {
    /// Whether the checked type tree has a genuinely unbounded member.
    pub fn needs_user_bound(
        value_type: &ValueType,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        enum Pending<'a> {
            Type(&'a ValueType),
            Exit(filament_exact::NodeKey),
        }
        let mut pending = vec![Pending::Type(value_type)];
        let mut composites = std::collections::HashSet::new();
        while let Some(work) = pending.pop() {
            bounds.poll()?;
            let current = match work {
                Pending::Type(current) => current,
                Pending::Exit(key) => {
                    composites.remove(&key);
                    continue;
                }
            };
            match current {
                ValueType::Integer | ValueType::String | ValueType::Population(None) => {
                    return Ok(true);
                }
                ValueType::Option(inner) => pending.push(Pending::Type(inner)),
                ValueType::Collection(collection) => {
                    if collection.bound().is_none() {
                        return Ok(true);
                    }
                    pending.push(Pending::Type(collection.element()));
                }
                ValueType::Map(map) => {
                    if map.bound().is_none() {
                        return Ok(true);
                    }
                    pending.extend([Pending::Type(map.key()), Pending::Type(map.values())]);
                }
                ValueType::Composite(key) => {
                    if !composites.insert(key.clone()) {
                        return Ok(true);
                    }
                    pending.push(Pending::Exit(key.clone()));
                    let Some(declaration) = types.composite(key, bounds, storage)? else {
                        continue;
                    };
                    match declaration.shape() {
                        CompositeShape::Record(fields) => {
                            pending.extend(
                                fields.iter().map(|field| Pending::Type(field.value_type())),
                            );
                        }
                        CompositeShape::Tuple(fields) => {
                            pending.extend(fields.iter().map(Pending::Type));
                        }
                        CompositeShape::Union(arms) => {
                            pending.extend(
                                arms.iter()
                                    .flat_map(|arm| arm.positions())
                                    .map(Pending::Type),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(false)
    }

    /// Resolve one checked type against its admitted declaration environment.
    /// `None` means that the exact shared layout has no route for this type.
    pub fn checked(
        value_type: &ValueType,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        let Some(sort) = exact_sort_of(value_type, types, bounds, storage)? else {
            return Ok(None);
        };
        let value_type =
            StorageBox::admitted(value_type.checked_copy(bounds, storage)?, bounds, storage)?;
        let types = StorageBox::admitted(types.checked_copy(bounds, storage)?, bounds, storage)?;
        Ok(Some(Self {
            sort,
            value_type,
            types,
        }))
    }

    /// Flatten this value's typed leaves under a parameter prefix.
    pub fn leaves(
        &self,
        prefix: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<InductionValueLeaf>, Stop> {
        let terms = symbolic_terms(&self.sort, prefix, bounds, storage)?;
        let mut leaves = Vec::new();
        collect_leaves(&self.sort, &terms, &mut leaves);
        Ok(leaves)
    }

    /// The symbol of a scalar Boolean binding, if the root is Boolean.
    pub fn boolean_symbol(&self, prefix: &str) -> Option<String> {
        matches!(&self.sort, FieldSort::Bool).then(|| prefix.to_owned())
    }

    /// The symbol of a scalar integer binding, if the root is an integer or
    /// bounded integer.
    pub fn integer_symbol(&self, prefix: &str) -> Option<String> {
        matches!(&self.sort, FieldSort::Int(_)).then(|| prefix.to_owned())
    }

    /// The range, active-prefix, tag, and native-shape constraints for a
    /// symbolic value, printed by the shared exact model term printer.
    pub fn constraints(
        &self,
        prefix: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<String>, Stop> {
        let terms = symbolic_terms(&self.sort, prefix, bounds, storage)?;
        StateLayout::sort_constraints(&self.sort, &terms, bounds, storage)?
            .iter()
            .map(|term| term.text(bounds, storage))
            .collect()
    }

    /// Native equality for two symbolic values of this checked shape.
    pub fn equality(
        &self,
        left: &str,
        right: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, Stop> {
        let left = symbolic_terms(&self.sort, left, bounds, storage)?;
        let right = symbolic_terms(&self.sort, right, bounds, storage)?;
        field_terms_equal(&self.sort, &left, &right).text(bounds, storage)
    }

    /// Native equality between a symbolic value and a checked literal.
    pub fn equality_value(
        &self,
        prefix: &str,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<String>, Stop> {
        let Some(actual) = value_terms(&self.sort, value, bounds, storage)? else {
            return Ok(None);
        };
        let expected = symbolic_terms(&self.sort, prefix, bounds, storage)?;
        field_terms_equal(&self.sort, &expected, &actual)
            .text(bounds, storage)
            .map(Some)
    }

    /// Reconstruct one checked value from the same flattened leaf names used
    /// by [`Self::leaves`]. A missing or mistyped leaf yields `None`.
    pub fn recover<'m>(
        &self,
        prefix: &str,
        lookup: &impl Fn(&str) -> Option<InductionValueModel<'m>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Value>, Stop> {
        recover_induction_value(
            &self.sort,
            &self.value_type,
            prefix,
            lookup,
            &self.types,
            bounds,
            storage,
        )
    }
}

fn recover_induction_value<'m>(
    sort: &FieldSort,
    value_type: &ValueType,
    prefix: &str,
    lookup: &impl Fn(&str) -> Option<InductionValueModel<'m>>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Value>, Stop> {
    let integer = |suffix: &str| match lookup(&format!("{prefix}{suffix}")) {
        Some(InductionValueModel::Integer(value)) => Some(value),
        _ => None,
    };
    let boolean = |suffix: &str| match lookup(&format!("{prefix}{suffix}")) {
        Some(InductionValueModel::Boolean(value)) => Some(value),
        _ => None,
    };
    let real = |suffix: &str| match lookup(&format!("{prefix}{suffix}")) {
        Some(InductionValueModel::Real(value)) => Some(value),
        _ => None,
    };
    let recovered = match (sort, value_type) {
        (FieldSort::Bool, ValueType::Boolean) => boolean("").map(|value| Value::Boolean(*value)),
        (FieldSort::Int(_), ValueType::Integer | ValueType::Int(_)) => match integer("") {
            Some(value) => Some(Value::Integer(value.checked_copy(bounds, storage)?)),
            None => None,
        },
        (FieldSort::Int(_), ValueType::Enum(shape)) => {
            let Some(rank) = integer("")
                .and_then(Integer::to_u64)
                .filter(|rank| *rank <= u64::from(u32::MAX))
            else {
                return Ok(None);
            };
            let Some(variant) = shape.variants().nth(rank as usize) else {
                return Ok(None);
            };
            Some(Value::Enum(EnumMember::construct(
                filament_exact::VariantId::construct(
                    variant.owner().clone(),
                    variant.case().to_owned(),
                    bounds,
                    storage,
                )?,
                rank as u32,
                bounds,
                storage,
            )?))
        }
        (FieldSort::Exact(ExactKind::Rational), ValueType::Rational(_)) => match real("") {
            Some(value) => Some(Value::Rational(value.checked_copy(bounds, storage)?)),
            None => None,
        },
        (FieldSort::Exact(ExactKind::Decimal), ValueType::Decimal(_)) => {
            let (Some(value), Some(scale)) = (real(""), integer(".repr")) else {
                return Ok(None);
            };
            let Some(scale) = scale.to_u64().and_then(|scale| u32::try_from(scale).ok()) else {
                return Ok(None);
            };
            let ten = Integer::from(10_u64);
            let mut factor = Integer::one();
            for _ in 0..scale {
                factor = completed(filament_exact::evaluate_integer_arithmetic(
                    IntegerArithmetic::Multiply(&factor, &ten),
                    None,
                    bounds,
                    storage,
                ))?;
            }
            let numerator = completed(filament_exact::evaluate_integer_arithmetic(
                IntegerArithmetic::Multiply(value.numerator(), &factor),
                None,
                bounds,
                storage,
            ))?;
            let denominator = value.denominator();
            let remainder = completed(filament_exact::modulo(
                &numerator,
                denominator,
                &filament_exact::IntegerDomain::Mathematical,
                bounds,
                storage,
            ))?;
            if !remainder.is_zero() {
                return Ok(None);
            }
            let coefficient = completed(filament_exact::divide(
                filament_exact::DivisionProfile::Euclidean,
                filament_exact::DivisionMember::Quotient,
                &numerator,
                denominator,
                &filament_exact::IntegerDomain::Mathematical,
                bounds,
                storage,
            ))?;
            Some(Value::Decimal(filament_exact::Decimal::from_coefficient(
                coefficient,
                scale,
                bounds,
                storage,
            )?))
        }
        (FieldSort::Product(fields), ValueType::Composite(key)) => {
            let Some(declaration) = types.composite(key, bounds, storage)? else {
                return Ok(None);
            };
            let CompositeShape::Record(declared) = declaration.shape() else {
                let CompositeShape::Tuple(declared) = declaration.shape() else {
                    return Ok(None);
                };
                if fields.len() != declared.len() {
                    return Ok(None);
                }
                let mut slots = Vec::with_capacity(fields.len());
                for (index, (sort, child_type)) in fields.iter().zip(declared).enumerate() {
                    let Some(value) = recover_induction_value(
                        &sort.1,
                        child_type,
                        &format!("{prefix}.f{index}"),
                        lookup,
                        types,
                        bounds,
                        storage,
                    )?
                    else {
                        return Ok(None);
                    };
                    slots.push(FieldValue::Present(value));
                }
                return match filament_exact::from_admitted_slots(
                    key.clone(),
                    slots.into_boxed_slice(),
                    bounds,
                    storage,
                ) {
                    filament_exact::Outcome::Completed(value) => Ok(Some(value)),
                    filament_exact::Outcome::Stopped(stop) => Err(stop),
                };
            };
            if fields.len() != declared.len() {
                return Ok(None);
            }
            let mut slots = Vec::with_capacity(fields.len());
            for (index, ((_, sort), field)) in fields.iter().zip(declared).enumerate() {
                let child_prefix = format!("{prefix}.f{index}");
                let (child_sort, child_type) = match sort {
                    FieldSort::Slot(inner) => (inner.as_ref(), field.value_type()),
                    other => (other, field.value_type()),
                };
                let slot = if matches!(sort, FieldSort::Slot(_)) {
                    match boolean(&format!(".f{index}.present")) {
                        Some(true) => match recover_induction_value(
                            child_sort,
                            child_type,
                            &format!("{child_prefix}.value"),
                            lookup,
                            types,
                            bounds,
                            storage,
                        )? {
                            Some(value) => FieldValue::Present(value),
                            None => return Ok(None),
                        },
                        Some(false) => FieldValue::Absent,
                        None => return Ok(None),
                    }
                } else {
                    let Some(value) = recover_induction_value(
                        child_sort,
                        child_type,
                        &child_prefix,
                        lookup,
                        types,
                        bounds,
                        storage,
                    )?
                    else {
                        return Ok(None);
                    };
                    FieldValue::Present(value)
                };
                slots.push(slot);
            }
            match filament_exact::from_admitted_slots(
                key.clone(),
                slots.into_boxed_slice(),
                bounds,
                storage,
            ) {
                filament_exact::Outcome::Completed(value) => Some(value),
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            }
        }
        (FieldSort::Union(arms), ValueType::Composite(key)) => {
            let Some(declaration) = types.composite(key, bounds, storage)? else {
                return Ok(None);
            };
            let CompositeShape::Union(declared) = declaration.shape() else {
                return Ok(None);
            };
            let Some(index) = integer(".tag")
                .and_then(Integer::to_u64)
                .and_then(|i| usize::try_from(i).ok())
            else {
                return Ok(None);
            };
            let (Some((identifier, sorts)), Some(member)) = (arms.get(index), declared.get(index))
            else {
                return Ok(None);
            };
            if identifier != member.identifier() || sorts.len() != member.positions().len() {
                return Ok(None);
            }
            let mut payload = Vec::with_capacity(sorts.len());
            for (position, (sort, value_type)) in sorts.iter().zip(member.positions()).enumerate() {
                let Some(value) = recover_induction_value(
                    sort,
                    value_type,
                    &format!("{prefix}.u{index}.p{position}"),
                    lookup,
                    types,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                payload.push(value);
            }
            let union_member =
                UnionMember::construct(key.clone(), identifier.clone(), bounds, storage)?;
            match UnionValue::construct_admitted(union_member, payload, bounds, storage) {
                filament_exact::Outcome::Completed(value) => Some(value),
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            }
        }
        (
            FieldSort::Collection {
                kind,
                minimum,
                maximum,
                element,
            },
            ValueType::Collection(collection),
        ) => {
            let Some(length) = integer(".len").and_then(Integer::to_u64) else {
                return Ok(None);
            };
            let Ok(capacity) = usize::try_from(length) else {
                return Ok(None);
            };
            if length < *minimum || length > *maximum {
                return Ok(None);
            }
            let bytes =
                capacity
                    .checked_mul(std::mem::size_of::<Value>())
                    .ok_or(Stop::Physical(PhysicalStop::Capacity {
                        requested: Needed::Unrepresentable,
                    }))?;
            let _held = storage.reserve(length_amount(bytes))?;
            let mut elements = Vec::new();
            elements.try_reserve_exact(capacity).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: bytes,
                })
            })?;
            for index in 0..length {
                let Some(value) = recover_induction_value(
                    element,
                    collection.element(),
                    &format!("{prefix}.e{index}"),
                    lookup,
                    types,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                elements.push(value);
            }
            let declared = filament_exact::CollectionType::new(
                *kind,
                collection.element().checked_copy(bounds, storage)?,
                collection.bound(),
            );
            match filament_exact::form_collection(&declared, elements, bounds, storage) {
                filament_exact::Outcome::Completed(value) => Some(value),
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            }
        }
        (
            FieldSort::Map {
                minimum,
                maximum,
                key,
                value,
            },
            ValueType::Map(map),
        ) => {
            let Some(length) = integer(".len").and_then(Integer::to_u64) else {
                return Ok(None);
            };
            let Ok(capacity) = usize::try_from(length) else {
                return Ok(None);
            };
            if length < *minimum || length > *maximum {
                return Ok(None);
            }
            let bytes = capacity
                .checked_mul(std::mem::size_of::<(Value, Value)>())
                .ok_or(Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                }))?;
            let _held = storage.reserve(length_amount(bytes))?;
            let mut entries = Vec::new();
            entries.try_reserve_exact(capacity).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: bytes,
                })
            })?;
            for index in 0..length {
                let Some(entry_key) = recover_induction_value(
                    key,
                    map.key(),
                    &format!("{prefix}.e{index}.key"),
                    lookup,
                    types,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                let Some(entry_value) = recover_induction_value(
                    value,
                    map.values(),
                    &format!("{prefix}.e{index}.value"),
                    lookup,
                    types,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                entries.push((entry_key, entry_value));
            }
            let Ok(map_type) = filament_exact::MapType::new(
                map.key().checked_copy(bounds, storage)?,
                map.values().checked_copy(bounds, storage)?,
                map.bound(),
            ) else {
                return Ok(None);
            };
            Some(filament_exact::from_admitted_map(
                map_type, entries, bounds, storage,
            )?)
        }
        (
            FieldSort::Text {
                maximum, profile, ..
            },
            ValueType::Text(text_type),
        ) => {
            let Some(length) = integer(".len").and_then(Integer::to_u64) else {
                return Ok(None);
            };
            if length > *maximum {
                return Ok(None);
            }
            let mut text = String::new();
            for index in 0..length {
                let Some(scalar) = integer(&format!(".s{index}"))
                    .and_then(Integer::to_u64)
                    .and_then(|scalar| u32::try_from(scalar).ok())
                else {
                    return Ok(None);
                };
                let Some(character) = char::from_u32(scalar) else {
                    return Ok(None);
                };
                text.push(character);
            }
            if *profile != text_type.profile() {
                return Ok(None);
            }
            match filament_exact::text_from_str(&text, text_type, bounds, storage) {
                filament_exact::Outcome::Completed(text) => Some(Value::Text(text)),
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            }
        }
        (FieldSort::Option(inner), ValueType::Option(option)) => {
            let Some(present) = boolean("") else {
                return Ok(None);
            };
            let payload = if *present {
                let Some(value) = recover_induction_value(
                    inner,
                    option.payload(),
                    &format!("{prefix}.payload"),
                    lookup,
                    types,
                    bounds,
                    storage,
                )?
                else {
                    return Ok(None);
                };
                Some(value)
            } else {
                None
            };
            match filament_exact::OptionValue::construct(
                option.payload().checked_copy(bounds, storage)?,
                payload,
                bounds,
                storage,
            ) {
                filament_exact::Outcome::Completed(value) => Some(value),
                filament_exact::Outcome::Stopped(stop) => return Err(stop),
            }
        }
        _ => None,
    };
    Ok(recovered)
}

fn symbolic_terms(
    sort: &FieldSort,
    prefix: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<FieldTerms, Stop> {
    let constant = |name: String| -> Result<Term, Stop> { Ok(Term::constant(name)) };
    let scalar = |name: String| -> Result<FieldTerms, Stop> {
        Ok(FieldTerms {
            value: constant(name)?,
            present: None,
            representation: None,
            parts: Vec::new(),
        })
    };
    Ok(match sort {
        FieldSort::Bool | FieldSort::Int(_) | FieldSort::Exact(ExactKind::Rational) => {
            scalar(prefix.to_owned())?
        }
        FieldSort::Exact(ExactKind::Decimal) => {
            let mut terms = scalar(prefix.to_owned())?;
            terms.representation = Some(constant(format!("{prefix}.repr"))?);
            terms
        }
        FieldSort::Product(fields) => FieldTerms {
            value: Term::truth(true),
            present: None,
            representation: None,
            parts: fields
                .iter()
                .enumerate()
                .map(|(index, (_, child))| {
                    symbolic_terms(child, &format!("{prefix}.f{index}"), bounds, storage)
                })
                .collect::<Result<_, _>>()?,
        },
        FieldSort::Union(arms) => FieldTerms {
            value: constant(format!("{prefix}.tag"))?,
            present: None,
            representation: None,
            parts: arms
                .iter()
                .enumerate()
                .flat_map(|(arm, (_, fields))| {
                    fields.iter().enumerate().map(move |(position, child)| {
                        symbolic_terms(
                            child,
                            &format!("{prefix}.u{arm}.p{position}"),
                            bounds,
                            storage,
                        )
                    })
                })
                .collect::<Result<_, _>>()?,
        },
        FieldSort::Collection {
            kind,
            maximum,
            element,
            ..
        } => FieldTerms {
            value: constant(format!("{prefix}.len"))?,
            present: None,
            representation: None,
            parts: (0..*maximum)
                .map(|index| {
                    let mut item =
                        symbolic_terms(element, &format!("{prefix}.e{index}"), bounds, storage)?;
                    if kind.is_unique() {
                        item.present = Some(constant(format!("{prefix}.e{index}.present"))?);
                    }
                    Ok(item)
                })
                .collect::<Result<_, Stop>>()?,
        },
        FieldSort::Map {
            maximum,
            key,
            value,
            ..
        } => FieldTerms {
            value: constant(format!("{prefix}.len"))?,
            present: None,
            representation: None,
            parts: (0..*maximum)
                .flat_map(|index| {
                    [
                        symbolic_terms(key, &format!("{prefix}.e{index}.key"), bounds, storage),
                        symbolic_terms(value, &format!("{prefix}.e{index}.value"), bounds, storage),
                    ]
                })
                .collect::<Result<_, _>>()?,
        },
        FieldSort::Text {
            maximum, profile, ..
        } => FieldTerms {
            value: constant(format!("{prefix}.len"))?,
            present: None,
            representation: (*profile == TextProfile::BinaryUtf8)
                .then(|| constant(format!("{prefix}.bytes")))
                .transpose()?,
            parts: (0..*maximum)
                .map(|index| scalar(format!("{prefix}.s{index}")))
                .collect::<Result<_, _>>()?,
        },
        FieldSort::Option(inner) => FieldTerms {
            value: constant(prefix.to_owned())?,
            present: None,
            representation: None,
            parts: vec![symbolic_terms(
                inner,
                &format!("{prefix}.payload"),
                bounds,
                storage,
            )?],
        },
        FieldSort::Slot(inner) => FieldTerms {
            value: Term::truth(true),
            present: Some(constant(format!("{prefix}.present"))?),
            representation: None,
            parts: vec![symbolic_terms(
                inner,
                &format!("{prefix}.value"),
                bounds,
                storage,
            )?],
        },
    })
}

fn collect_leaves(sort: &FieldSort, terms: &FieldTerms, out: &mut Vec<InductionValueLeaf>) {
    match sort {
        FieldSort::Bool => push_leaf(&terms.value, InductionValueSort::Boolean, out),
        FieldSort::Int(_) => push_leaf(&terms.value, InductionValueSort::Integer, out),
        FieldSort::Exact(ExactKind::Rational) => {
            push_leaf(&terms.value, InductionValueSort::Real, out)
        }
        FieldSort::Exact(ExactKind::Decimal) => {
            push_leaf(&terms.value, InductionValueSort::Real, out);
            if let Some(scale) = &terms.representation {
                push_leaf(scale, InductionValueSort::Integer, out);
            }
        }
        FieldSort::Product(fields) => {
            for ((_, child), part) in fields.iter().zip(&terms.parts) {
                collect_leaves(child, part, out);
            }
        }
        FieldSort::Union(arms) => {
            push_leaf(&terms.value, InductionValueSort::Integer, out);
            let mut offset = 0;
            for (_, fields) in arms {
                for child in fields {
                    collect_leaves(child, &terms.parts[offset], out);
                    offset += 1;
                }
            }
        }
        FieldSort::Collection { kind, element, .. } => {
            push_leaf(&terms.value, InductionValueSort::Integer, out);
            for part in &terms.parts {
                collect_leaves(element, part, out);
                if kind.is_unique() {
                    if let Some(active) = &part.present {
                        push_leaf(active, InductionValueSort::Boolean, out);
                    }
                }
            }
        }
        FieldSort::Map { key, value, .. } => {
            push_leaf(&terms.value, InductionValueSort::Integer, out);
            for pair in terms.parts.chunks(2) {
                if let [key_terms, value_terms] = pair {
                    collect_leaves(key, key_terms, out);
                    collect_leaves(value, value_terms, out);
                }
            }
        }
        FieldSort::Text { .. } => {
            push_leaf(&terms.value, InductionValueSort::Integer, out);
            if let Some(bytes) = &terms.representation {
                push_leaf(bytes, InductionValueSort::Integer, out);
            }
            for part in &terms.parts {
                push_leaf(&part.value, InductionValueSort::Integer, out);
            }
        }
        FieldSort::Option(inner) => {
            push_leaf(&terms.value, InductionValueSort::Boolean, out);
            collect_leaves(inner, &terms.parts[0], out);
        }
        FieldSort::Slot(inner) => {
            if let Some(present) = &terms.present {
                push_leaf(present, InductionValueSort::Boolean, out);
            }
            collect_leaves(inner, &terms.parts[0], out);
        }
    }
}

fn push_leaf(term: &Term, sort: InductionValueSort, out: &mut Vec<InductionValueLeaf>) {
    if let Term::Const(symbol) = term {
        out.push(InductionValueLeaf {
            symbol: symbol.clone(),
            sort,
        });
    }
}

impl FieldTerms {
    /// A copy of the terms under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self {
            value: self.value.checked_copy(bounds, storage)?,
            present: self
                .present
                .as_ref()
                .map(|present| present.checked_copy(bounds, storage))
                .transpose()?,
            representation: self
                .representation
                .as_ref()
                .map(|representation| representation.checked_copy(bounds, storage))
                .transpose()?,
            parts: self
                .parts
                .iter()
                .map(|part| part.checked_copy(bounds, storage))
                .collect::<Result<Vec<_>, _>>()?,
        })
    }
}

/// Build the recursive SMT tuple for one admitted value. A decimal retains
/// its authored scale beside its exact rational value, which is sufficient
/// to recover the exact coefficient/scale representation.
#[implements("FSpec-FR-837-AC-1")]
pub(super) fn value_terms(
    sort: &FieldSort,
    value: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<FieldTerms>, Stop> {
    let scalar = |value| {
        Some(FieldTerms {
            value,
            present: None,
            representation: None,
            parts: Vec::new(),
        })
    };
    Ok(match (sort, value) {
        (FieldSort::Bool, Value::Boolean(value)) => scalar(Term::literal(*value)),
        (FieldSort::Int(_), Value::Integer(value)) => {
            scalar(Term::integer(value.checked_copy(bounds, storage)?))
        }
        (FieldSort::Int(_), Value::Enum(member)) => {
            scalar(Term::integer(Integer::from(u64::from(member.rank()))))
        }
        (FieldSort::Exact(ExactKind::Rational), Value::Rational(value)) => {
            scalar(rational_term(value, bounds, storage)?)
        }
        (FieldSort::Exact(ExactKind::Decimal), Value::Decimal(value)) => {
            let Some(mut terms) = scalar(decimal_term(value, bounds, storage)?) else {
                return Ok(None);
            };
            terms.representation = Some(Term::integer(Integer::from(u64::from(
                value.representation().scale(),
            ))));
            Some(terms)
        }
        (FieldSort::Product(fields), Value::Composite(value))
            if fields.len() == value.slots().len() =>
        {
            let mut parts = Vec::with_capacity(fields.len());
            for ((_, child_sort), slot) in fields.iter().zip(value.slots()) {
                let child = match (child_sort, slot) {
                    (FieldSort::Slot(inner), filament_exact::FieldValue::Present(value)) => {
                        let payload = value_terms(inner, value, bounds, storage)?;
                        let Some(payload) = payload else {
                            return Ok(None);
                        };
                        FieldTerms {
                            value: Term::truth(true),
                            present: Some(Term::truth(true)),
                            representation: None,
                            parts: vec![payload],
                        }
                    }
                    (FieldSort::Slot(inner), filament_exact::FieldValue::Absent)
                    | (FieldSort::Slot(inner), filament_exact::FieldValue::Null) => FieldTerms {
                        value: Term::truth(true),
                        present: Some(Term::truth(false)),
                        representation: None,
                        parts: vec![dummy_terms(inner)],
                    },
                    (_, filament_exact::FieldValue::Present(value)) => {
                        let Some(terms) = value_terms(child_sort, value, bounds, storage)? else {
                            return Ok(None);
                        };
                        terms
                    }
                    _ => return Ok(None),
                };
                parts.push(child);
            }
            Some(FieldTerms {
                value: Term::truth(true),
                present: None,
                representation: None,
                parts,
            })
        }
        (FieldSort::Union(arms), Value::Union(value)) => {
            let Some(arm_index) = arms
                .iter()
                .position(|(identifier, _)| identifier == value.member().identifier())
            else {
                return Ok(None);
            };
            let mut parts = Vec::new();
            for (index, (_, positions)) in arms.iter().enumerate() {
                if index == arm_index {
                    if positions.len() != value.payload().len() {
                        return Ok(None);
                    }
                    for (sort, value) in positions.iter().zip(value.payload()) {
                        let Some(terms) = value_terms(sort, value, bounds, storage)? else {
                            return Ok(None);
                        };
                        parts.push(terms);
                    }
                } else {
                    parts.extend(positions.iter().map(dummy_terms));
                }
            }
            Some(FieldTerms {
                value: Term::integer(Integer::from(arm_index)),
                present: None,
                representation: None,
                parts,
            })
        }
        (
            FieldSort::Collection {
                kind,
                maximum,
                element,
                ..
            },
            Value::Collection(value),
        ) if value.collection_type().kind() == *kind
            && value.elements().len() as u64 <= *maximum =>
        {
            let mut parts = Vec::with_capacity(*maximum as usize);
            for item in value.elements() {
                let Some(mut terms) = value_terms(element, item, bounds, storage)? else {
                    return Ok(None);
                };
                if kind.is_unique() {
                    terms.present = Some(Term::truth(true));
                }
                parts.push(terms);
            }
            while parts.len() < *maximum as usize {
                let mut terms = dummy_terms(element);
                if kind.is_unique() {
                    terms.present = Some(Term::truth(false));
                }
                parts.push(terms);
            }
            Some(FieldTerms {
                value: Term::integer(Integer::from(value.elements().len() as u64)),
                present: None,
                representation: None,
                parts,
            })
        }
        (
            FieldSort::Map {
                maximum,
                key,
                value: value_sort,
                ..
            },
            Value::Map(value),
        ) if value.entries().len() as u64 <= *maximum => {
            let mut parts = Vec::with_capacity((*maximum as usize).saturating_mul(2));
            for (entry_key, entry_value) in value.entries() {
                let Some(key_terms) = value_terms(key, entry_key, bounds, storage)? else {
                    return Ok(None);
                };
                let Some(value_terms) = value_terms(value_sort, entry_value, bounds, storage)?
                else {
                    return Ok(None);
                };
                parts.extend([key_terms, value_terms]);
            }
            while parts.len() < (*maximum as usize).saturating_mul(2) {
                parts.extend([dummy_terms(key), dummy_terms(value_sort)]);
            }
            Some(FieldTerms {
                value: Term::integer(Integer::from(value.entries().len() as u64)),
                present: None,
                representation: None,
                parts,
            })
        }
        (
            FieldSort::Text {
                maximum, profile, ..
            },
            Value::Text(value),
        ) => {
            let retained = value.retained();
            let chars = retained.chars().collect::<Vec<_>>();
            if chars.len() > *maximum as usize {
                return Ok(None);
            }
            let mut parts = chars
                .iter()
                .map(|scalar| FieldTerms {
                    value: Term::integer(Integer::from(u64::from(*scalar as u32))),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                })
                .collect::<Vec<_>>();
            while parts.len() < *maximum as usize {
                parts.push(FieldTerms {
                    value: Term::integer(Integer::zero()),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                });
            }
            Some(FieldTerms {
                value: Term::integer(Integer::from(chars.len() as u64)),
                present: None,
                representation: (*profile == TextProfile::BinaryUtf8)
                    .then(|| Term::integer(Integer::from(retained.len() as u64))),
                parts,
            })
        }
        (FieldSort::Option(inner), Value::Option(value)) => {
            let payload = match value.payload() {
                Some(value) => {
                    let Some(payload) = value_terms(inner, value, bounds, storage)? else {
                        return Ok(None);
                    };
                    payload
                }
                None => dummy_terms(inner),
            };
            Some(FieldTerms {
                value: Term::truth(value.payload().is_some()),
                present: None,
                representation: None,
                parts: vec![payload],
            })
        }
        (FieldSort::Option(_), _) => None,
        _ => return Ok(None),
    })
}

pub(super) fn dummy_terms(sort: &FieldSort) -> FieldTerms {
    match sort {
        FieldSort::Bool => FieldTerms {
            value: Term::truth(false),
            present: None,
            representation: None,
            parts: Vec::new(),
        },
        FieldSort::Int(_) => FieldTerms {
            value: Term::integer(Integer::zero()),
            present: None,
            representation: None,
            parts: Vec::new(),
        },
        FieldSort::Exact(kind) => FieldTerms {
            value: Term::real(Integer::zero()),
            present: None,
            representation: (*kind == ExactKind::Decimal).then(|| Term::integer(Integer::zero())),
            parts: Vec::new(),
        },
        FieldSort::Product(fields) => FieldTerms {
            value: Term::truth(true),
            present: None,
            representation: None,
            parts: fields.iter().map(|(_, sort)| dummy_terms(sort)).collect(),
        },
        FieldSort::Union(arms) => FieldTerms {
            value: Term::integer(Integer::zero()),
            present: None,
            representation: None,
            parts: arms
                .iter()
                .flat_map(|(_, fields)| fields.iter().map(dummy_terms))
                .collect(),
        },
        FieldSort::Collection {
            kind,
            maximum,
            element,
            ..
        } => FieldTerms {
            value: Term::integer(Integer::zero()),
            present: None,
            representation: None,
            parts: (0..*maximum)
                .map(|_| {
                    let mut terms = dummy_terms(element);
                    if kind.is_unique() {
                        terms.present = Some(Term::truth(false));
                    }
                    terms
                })
                .collect(),
        },
        FieldSort::Map {
            maximum,
            key,
            value,
            ..
        } => FieldTerms {
            value: Term::integer(Integer::zero()),
            present: None,
            representation: None,
            parts: (0..*maximum)
                .flat_map(|_| [dummy_terms(key), dummy_terms(value)])
                .collect(),
        },
        FieldSort::Text {
            maximum, profile, ..
        } => FieldTerms {
            value: Term::integer(Integer::zero()),
            present: None,
            representation: (*profile == TextProfile::BinaryUtf8)
                .then(|| Term::integer(Integer::zero())),
            parts: (0..*maximum)
                .map(|_| FieldTerms {
                    value: Term::integer(Integer::zero()),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                })
                .collect(),
        },
        FieldSort::Option(inner) => FieldTerms {
            value: Term::truth(false),
            present: None,
            representation: None,
            parts: vec![dummy_terms(inner)],
        },
        FieldSort::Slot(inner) => FieldTerms {
            value: Term::truth(true),
            present: Some(Term::truth(false)),
            representation: None,
            parts: vec![dummy_terms(inner)],
        },
    }
}

/// Equality under the declared native shape. Bounded sequences, sets, bags,
/// ordered sets and maps share this one structural route.
#[implements("FSpec-FR-837-AC-1")]
pub(super) fn field_terms_equal(sort: &FieldSort, left: &FieldTerms, right: &FieldTerms) -> Term {
    match sort {
        FieldSort::Bool | FieldSort::Int(_) | FieldSort::Exact(ExactKind::Rational) => {
            left.value.clone().equal(right.value.clone())
        }
        FieldSort::Exact(ExactKind::Decimal) => left.value.clone().equal(right.value.clone()),
        FieldSort::Product(fields) => Term::all(
            fields
                .iter()
                .zip(left.parts.iter().zip(&right.parts))
                .map(|((_, child_sort), (left, right))| field_terms_equal(child_sort, left, right)),
        ),
        FieldSort::Union(arms) => {
            let same_tag = left.value.clone().equal(right.value.clone());
            let mut parts = Vec::new();
            let mut offset = 0;
            for (arm_index, (_, positions)) in arms.iter().enumerate() {
                let payload_equal =
                    Term::all(positions.iter().enumerate().map(|(position, sort)| {
                        field_terms_equal(
                            sort,
                            &left.parts[offset + position],
                            &right.parts[offset + position],
                        )
                    }));
                let active = left
                    .value
                    .clone()
                    .equal(Term::integer(Integer::from(arm_index)));
                parts.push(active.implies(payload_equal));
                offset += positions.len();
            }
            Term::all([same_tag, Term::all(parts)])
        }
        FieldSort::Collection {
            kind,
            maximum,
            element,
            ..
        } => {
            let same_length = left.value.clone().equal(right.value.clone());
            let active = |terms: &FieldTerms, index: u64| {
                terms.parts[index as usize]
                    .present
                    .clone()
                    .unwrap_or_else(|| {
                        Term::integer(Integer::from(index))
                            .compare(crate::smt::script::Comparison::Less, terms.value.clone())
                    })
            };
            let positional = || {
                (0..*maximum).map(|index| {
                    let equal = field_terms_equal(
                        element,
                        &left.parts[index as usize],
                        &right.parts[index as usize],
                    );
                    active(left, index).implies(equal)
                })
            };
            if *kind == CollectionKind::Sequence {
                Term::all(std::iter::once(same_length).chain(positional()))
            } else if *kind == CollectionKind::OrderedSet {
                let rank = |terms: &FieldTerms, index: u64| {
                    Term::Add(
                        (0..=index)
                            .map(|prior| {
                                active(terms, prior).select(
                                    Term::integer(Integer::one()),
                                    Term::integer(Integer::zero()),
                                )
                            })
                            .collect(),
                    )
                };
                let left_matches = (0..left.parts.len() as u64).map(|left_index| {
                    let left_active = active(left, left_index);
                    let left_rank = rank(left, left_index);
                    let any_right = Term::any((0..right.parts.len() as u64).map(|right_index| {
                        Term::all([
                            active(right, right_index),
                            left_rank.clone().equal(rank(right, right_index)),
                            field_terms_equal(
                                element,
                                &left.parts[left_index as usize],
                                &right.parts[right_index as usize],
                            ),
                        ])
                    }));
                    left_active.implies(any_right)
                });
                let right_matches = (0..right.parts.len() as u64).map(|right_index| {
                    let right_active = active(right, right_index);
                    let right_rank = rank(right, right_index);
                    let any_left = Term::any((0..left.parts.len() as u64).map(|left_index| {
                        Term::all([
                            active(left, left_index),
                            right_rank.clone().equal(rank(left, left_index)),
                            field_terms_equal(
                                element,
                                &left.parts[left_index as usize],
                                &right.parts[right_index as usize],
                            ),
                        ])
                    }));
                    right_active.implies(any_left)
                });
                Term::all(
                    std::iter::once(same_length)
                        .chain(left_matches)
                        .chain(right_matches),
                )
            } else if *kind == CollectionKind::Set {
                let left_matches = (0..left.parts.len() as u64).map(|left_index| {
                    let left_active = active(left, left_index);
                    let any_right = Term::any((0..right.parts.len() as u64).map(|right_index| {
                        let right_active = active(right, right_index);
                        Term::all([
                            right_active,
                            field_terms_equal(
                                element,
                                &left.parts[left_index as usize],
                                &right.parts[right_index as usize],
                            ),
                        ])
                    }));
                    left_active.implies(any_right)
                });
                let right_matches = (0..right.parts.len() as u64).map(|right_index| {
                    let right_active = active(right, right_index);
                    let any_left = Term::any((0..left.parts.len() as u64).map(|left_index| {
                        let left_active = active(left, left_index);
                        Term::all([
                            left_active,
                            field_terms_equal(
                                element,
                                &left.parts[left_index as usize],
                                &right.parts[right_index as usize],
                            ),
                        ])
                    }));
                    right_active.implies(any_left)
                });
                Term::all(
                    std::iter::once(same_length)
                        .chain(left_matches)
                        .chain(right_matches),
                )
            } else {
                let count_equal = (0..*maximum).map(|index| {
                    let key_left = &left.parts[index as usize];
                    let count = |items: &[FieldTerms], len: &Term| {
                        Term::Add(
                            (0..*maximum)
                                .map(|candidate| {
                                    let candidate_active = items[candidate as usize]
                                        .present
                                        .clone()
                                        .unwrap_or_else(|| {
                                            Term::integer(Integer::from(candidate)).compare(
                                                crate::smt::script::Comparison::Less,
                                                len.clone(),
                                            )
                                        });
                                    let equal = field_terms_equal(
                                        element,
                                        key_left,
                                        &items[candidate as usize],
                                    );
                                    let contribution = equal.select(
                                        Term::integer(Integer::from(1_u64)),
                                        Term::integer(Integer::zero()),
                                    );
                                    candidate_active
                                        .select(contribution, Term::integer(Integer::zero()))
                                })
                                .collect(),
                        )
                    };
                    active(left, index).implies(
                        count(&left.parts, &left.value).equal(count(&right.parts, &right.value)),
                    )
                });
                let reverse_count_equal = (0..*maximum).map(|index| {
                    let key_right = &right.parts[index as usize];
                    let count = |items: &[FieldTerms], len: &Term| {
                        Term::Add(
                            (0..*maximum)
                                .map(|candidate| {
                                    let candidate_active = items[candidate as usize]
                                        .present
                                        .clone()
                                        .unwrap_or_else(|| {
                                            Term::integer(Integer::from(candidate)).compare(
                                                crate::smt::script::Comparison::Less,
                                                len.clone(),
                                            )
                                        });
                                    let equal = field_terms_equal(
                                        element,
                                        key_right,
                                        &items[candidate as usize],
                                    );
                                    let contribution = equal.select(
                                        Term::integer(Integer::from(1_u64)),
                                        Term::integer(Integer::zero()),
                                    );
                                    candidate_active
                                        .select(contribution, Term::integer(Integer::zero()))
                                })
                                .collect(),
                        )
                    };
                    active(right, index).implies(
                        count(&left.parts, &left.value).equal(count(&right.parts, &right.value)),
                    )
                });
                Term::all(
                    std::iter::once(same_length)
                        .chain(count_equal)
                        .chain(reverse_count_equal),
                )
            }
        }
        FieldSort::Map {
            maximum,
            key,
            value,
            ..
        } => {
            let same_length = left.value.clone().equal(right.value.clone());
            let left_matches = (0..*maximum).map(|left_index| {
                let active = Term::integer(Integer::from(left_index))
                    .compare(crate::smt::script::Comparison::Less, left.value.clone());
                let any_right = Term::any((0..*maximum).map(|right_index| {
                    let right_active = Term::integer(Integer::from(right_index))
                        .compare(crate::smt::script::Comparison::Less, right.value.clone());
                    let left_offset = left_index as usize * 2;
                    let right_offset = right_index as usize * 2;
                    Term::all([
                        right_active,
                        field_terms_equal(
                            key,
                            &left.parts[left_offset],
                            &right.parts[right_offset],
                        ),
                        field_terms_equal(
                            value,
                            &left.parts[left_offset + 1],
                            &right.parts[right_offset + 1],
                        ),
                    ])
                }));
                active.implies(any_right)
            });
            let right_matches = (0..*maximum).map(|right_index| {
                let active = Term::integer(Integer::from(right_index))
                    .compare(crate::smt::script::Comparison::Less, right.value.clone());
                let any_left = Term::any((0..*maximum).map(|left_index| {
                    let left_active = Term::integer(Integer::from(left_index))
                        .compare(crate::smt::script::Comparison::Less, left.value.clone());
                    let left_offset = left_index as usize * 2;
                    let right_offset = right_index as usize * 2;
                    Term::all([
                        left_active,
                        field_terms_equal(
                            key,
                            &left.parts[left_offset],
                            &right.parts[right_offset],
                        ),
                    ])
                }));
                active.implies(any_left)
            });
            Term::all(
                std::iter::once(same_length)
                    .chain(left_matches)
                    .chain(right_matches),
            )
        }
        FieldSort::Text { maximum, .. } => Term::all(
            std::iter::once(left.value.clone().equal(right.value.clone())).chain(
                (0..*maximum).map(|index| {
                    Term::integer(Integer::from(index))
                        .compare(crate::smt::script::Comparison::Less, left.value.clone())
                        .implies(
                            left.parts[index as usize]
                                .value
                                .clone()
                                .equal(right.parts[index as usize].value.clone()),
                        )
                }),
            ),
        ),
        FieldSort::Option(inner) => Term::all([
            left.value.clone().equal(right.value.clone()),
            left.value
                .clone()
                .implies(field_terms_equal(inner, &left.parts[0], &right.parts[0])),
        ]),
        FieldSort::Slot(inner) => {
            let (Some(left_present), Some(right_present)) = (&left.present, &right.present) else {
                return Term::truth(false);
            };
            Term::all([
                left_present.clone().equal(right_present.clone()),
                left_present.clone().implies(field_terms_equal(
                    inner,
                    &left.parts[0],
                    &right.parts[0],
                )),
            ])
        }
    }
}

/// Equality of concrete state snapshots, including retained Decimal scale.
/// Predicate equality remains normalized numeric equality; initial-state and
/// frame identity must preserve the authored coefficient/scale representation.
pub(super) fn field_terms_identical(
    sort: &FieldSort,
    left: &FieldTerms,
    right: &FieldTerms,
) -> Term {
    Term::all([
        field_terms_equal(sort, left, right),
        representation_equal(sort, left, right),
    ])
}

fn representation_equal(sort: &FieldSort, left: &FieldTerms, right: &FieldTerms) -> Term {
    match sort {
        FieldSort::Exact(ExactKind::Decimal) => match (&left.representation, &right.representation)
        {
            (Some(left), Some(right)) => left.clone().equal(right.clone()),
            _ => Term::truth(false),
        },
        FieldSort::Product(fields) => {
            Term::all(fields.iter().enumerate().map(|(index, (_, child))| {
                representation_equal(child, &left.parts[index], &right.parts[index])
            }))
        }
        FieldSort::Union(arms) => {
            let mut offset = 0;
            Term::all(arms.iter().enumerate().map(|(arm, (_, children))| {
                let selected = left.value.clone().equal(Term::integer(Integer::from(arm)));
                let same = Term::all(children.iter().enumerate().map(|(index, child)| {
                    representation_equal(
                        child,
                        &left.parts[offset + index],
                        &right.parts[offset + index],
                    )
                }));
                offset += children.len();
                selected.implies(same)
            }))
        }
        FieldSort::Collection {
            kind,
            maximum,
            element,
            ..
        } => {
            let active = |terms: &FieldTerms, index: u64| {
                terms.parts[index as usize]
                    .present
                    .clone()
                    .unwrap_or_else(|| {
                        Term::integer(Integer::from(index))
                            .compare(crate::smt::script::Comparison::Less, terms.value.clone())
                    })
            };
            let matches = |left_index: u64, right_index: u64| {
                Term::all([
                    field_terms_equal(
                        element,
                        &left.parts[left_index as usize],
                        &right.parts[right_index as usize],
                    ),
                    representation_equal(
                        element,
                        &left.parts[left_index as usize],
                        &right.parts[right_index as usize],
                    ),
                ])
            };
            if *kind == CollectionKind::Sequence {
                Term::all((0..*maximum).map(|index| {
                    active(left, index).implies(representation_equal(
                        element,
                        &left.parts[index as usize],
                        &right.parts[index as usize],
                    ))
                }))
            } else if *kind == CollectionKind::Bag {
                let representation_count =
                    |source: &FieldTerms, exemplar: &FieldTerms, exemplar_index: u64| {
                        let counts = (0..*maximum)
                            .map(|source_index| {
                                let same_value = field_terms_equal(
                                    element,
                                    &exemplar.parts[exemplar_index as usize],
                                    &source.parts[source_index as usize],
                                );
                                let same_representation = representation_equal(
                                    element,
                                    &exemplar.parts[exemplar_index as usize],
                                    &source.parts[source_index as usize],
                                );
                                Term::all([
                                    active(source, source_index),
                                    same_value,
                                    same_representation,
                                ])
                                .select(
                                    Term::integer(Integer::one()),
                                    Term::integer(Integer::zero()),
                                )
                            })
                            .collect::<Vec<_>>();
                        if counts.is_empty() {
                            Term::integer(Integer::zero())
                        } else {
                            Term::Add(counts)
                        }
                    };
                Term::all((0..*maximum).map(|index| {
                    active(left, index).implies(
                        representation_count(left, left, index)
                            .equal(representation_count(right, left, index)),
                    )
                }))
            } else if *kind == CollectionKind::OrderedSet {
                let rank = |terms: &FieldTerms, index: u64| {
                    Term::Add(
                        (0..=index)
                            .map(|prior| {
                                active(terms, prior).select(
                                    Term::integer(Integer::one()),
                                    Term::integer(Integer::zero()),
                                )
                            })
                            .collect(),
                    )
                };
                Term::all((0..*maximum).map(|left_index| {
                    active(left, left_index).implies(Term::any((0..*maximum).map(|right_index| {
                        Term::all([
                            active(right, right_index),
                            rank(left, left_index).equal(rank(right, right_index)),
                            matches(left_index, right_index),
                        ])
                    })))
                }))
            } else {
                Term::all((0..*maximum).map(|left_index| {
                    active(left, left_index).implies(Term::any((0..*maximum).map(|right_index| {
                        Term::all([active(right, right_index), matches(left_index, right_index)])
                    })))
                }))
            }
        }
        FieldSort::Map {
            maximum,
            key,
            value,
            ..
        } => {
            let active = |terms: &FieldTerms, index: u64| {
                Term::integer(Integer::from(index))
                    .compare(crate::smt::script::Comparison::Less, terms.value.clone())
            };
            Term::all((0..*maximum).map(|left_index| {
                active(left, left_index).implies(Term::any((0..*maximum).map(|right_index| {
                    let left_offset = left_index as usize * 2;
                    let right_offset = right_index as usize * 2;
                    Term::all([
                        active(right, right_index),
                        field_terms_equal(
                            key,
                            &left.parts[left_offset],
                            &right.parts[right_offset],
                        ),
                        representation_equal(
                            key,
                            &left.parts[left_offset],
                            &right.parts[right_offset],
                        ),
                        field_terms_equal(
                            value,
                            &left.parts[left_offset + 1],
                            &right.parts[right_offset + 1],
                        ),
                        representation_equal(
                            value,
                            &left.parts[left_offset + 1],
                            &right.parts[right_offset + 1],
                        ),
                    ])
                })))
            }))
        }
        FieldSort::Option(inner) => {
            left.value
                .clone()
                .implies(representation_equal(inner, &left.parts[0], &right.parts[0]))
        }
        FieldSort::Slot(inner) => {
            let (Some(left_present), Some(right_present)) = (&left.present, &right.present) else {
                return Term::truth(false);
            };
            left_present.clone().implies(representation_equal(
                inner,
                &left.parts[0],
                &right.parts[0],
            ))
        }
        _ => Term::truth(true),
    }
}

/// Whether the current value terms prove two map keys unequal without a
/// solver assumption. A duplicate or symbolic collision cannot be turned
/// into an ordinary predicate because native map construction refuses it.
pub(super) fn field_terms_definitely_distinct(
    sort: &FieldSort,
    left: &FieldTerms,
    right: &FieldTerms,
) -> bool {
    match sort {
        FieldSort::Bool => match (&left.value, &right.value) {
            (Term::Bool(left), Term::Bool(right)) => left != right,
            (Term::Cond(left), Term::Cond(right)) => left != right,
            _ => false,
        },
        FieldSort::Int(_) => match (&left.value, &right.value) {
            (Term::Int(left), Term::Int(right)) => left != right,
            _ => false,
        },
        FieldSort::Exact(_) => match (&left.value, &right.value) {
            (Term::Real(left), Term::Real(right)) => left != right,
            _ => false,
        },
        FieldSort::Product(fields) => fields.iter().enumerate().any(|(index, (_, child))| {
            field_terms_definitely_distinct(child, &left.parts[index], &right.parts[index])
        }),
        FieldSort::Union(arms) => match (&left.value, &right.value) {
            (Term::Int(left_tag), Term::Int(right_tag)) if left_tag != right_tag => true,
            (Term::Int(left_tag), Term::Int(right_tag)) => {
                let Some(tag) = left_tag.to_u64() else {
                    return false;
                };
                if right_tag.to_u64() != Some(tag) {
                    return false;
                }
                let Some((_, fields)) = arms.get(tag as usize) else {
                    return false;
                };
                let offset = arms
                    .iter()
                    .take(tag as usize)
                    .map(|(_, fields)| fields.len())
                    .sum::<usize>();
                fields.iter().enumerate().any(|(position, field)| {
                    field_terms_definitely_distinct(
                        field,
                        &left.parts[offset + position],
                        &right.parts[offset + position],
                    )
                })
            }
            _ => false,
        },
        FieldSort::Option(inner) => {
            let (presence_differs, both_present) = match (&left.value, &right.value) {
                (Term::Bool(left), Term::Bool(right)) => (left != right, *left && *right),
                (Term::Cond(left), Term::Cond(right)) => (left != right, *left && *right),
                _ => (false, false),
            };
            presence_differs
                || (both_present
                    && field_terms_definitely_distinct(inner, &left.parts[0], &right.parts[0]))
        }
        FieldSort::Slot(inner) => {
            let (presence_differs, both_present) = left
                .present
                .as_ref()
                .zip(right.present.as_ref())
                .map_or((false, false), |(left, right)| match (left, right) {
                    (Term::Bool(left), Term::Bool(right)) => (left != right, *left && *right),
                    (Term::Cond(left), Term::Cond(right)) => (left != right, *left && *right),
                    _ => (false, false),
                });
            presence_differs
                || (both_present
                    && field_terms_definitely_distinct(inner, &left.parts[0], &right.parts[0]))
        }
        FieldSort::Text { maximum, .. } => {
            let term_differs = |left: &Term, right: &Term| match (left, right) {
                (Term::Int(left), Term::Int(right)) => left != right,
                (Term::Real(left), Term::Real(right)) => left != right,
                _ => false,
            };
            let (Some(left_length), Some(right_length)) = (
                left.value.as_literal().and_then(Integer::to_u64),
                right.value.as_literal().and_then(Integer::to_u64),
            ) else {
                return false;
            };
            left_length != right_length
                || (0..*maximum).any(|index| {
                    index < left_length
                        && index < right_length
                        && term_differs(
                            &left.parts[index as usize].value,
                            &right.parts[index as usize].value,
                        )
                })
        }
        FieldSort::Collection { .. } | FieldSort::Map { .. } => false,
    }
}

/// The objects and fields every state copy of a subject declares.
#[derive(Clone, Debug)]
pub(crate) struct StateLayout {
    objects: Vec<ObjectLayout>,
}

/// The term a `Value` of a supported sort denotes, an integer copied under
/// `bounds` and `storage`.
///
/// # Errors
/// The stop of a copy.
pub(crate) fn value_term(
    value: &Value,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Term>, Stop> {
    Ok(match value {
        Value::Boolean(value) => Some(Term::literal(*value)),
        Value::Integer(value) => Some(Term::integer(value.checked_copy(bounds, storage)?)),
        Value::Enum(member) => Some(Term::int(i64::from(member.rank()))),
        _ => None,
    })
}

impl StateLayout {
    /// The layout of `subject`'s objects, its ranges held under `bounds` and
    /// `storage`.
    ///
    /// # Errors
    ///
    /// [`Refusal::FieldSort`] naming the first field, in object and
    /// field order, whose sort has no SMT form;
    /// [`Refusal::ConstantName`] for a name that cannot be
    /// printed; the stop of holding a range.
    pub(crate) fn of(
        subject: &SymbolicSubject<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, SmtEncodingRefusal> {
        Self::with_exact(subject, None, bounds, storage)
    }

    pub(super) fn with_exact(
        subject: &SymbolicSubject<'_>,
        mut footprint: Option<&mut ExactModelFootprint>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, SmtEncodingRefusal> {
        let exact = footprint.is_some();
        // Names first, then sorts, in the order of FR-315's refusal table.
        for object in &subject.objects {
            for name in std::iter::once(&object.key).chain(object.fields.iter().map(|f| &f.name)) {
                if name.chars().any(|c| c == '.') {
                    return Err(Refusal::ConstantName { name: name.clone() }.into());
                }
            }
            for field in &object.fields {
                symbol(&format!("s0.{}.{}.present", object.key, field.name))?;
            }
        }
        let mut objects = Vec::new();
        for object in &subject.objects {
            let mut fields = Vec::new();
            for field in &object.fields {
                let sort = sort_of(
                    &field.value_type,
                    exact,
                    Some(subject.types),
                    bounds,
                    storage,
                )?
                .map_err(|NoSort(sort)| Refusal::FieldSort {
                    object: object.key.clone(),
                    field: field.name.clone(),
                    sort,
                })?;
                if let (FieldSort::Exact(_), Some(footprint)) = (&sort, footprint.as_deref_mut()) {
                    footprint.record_exact_field();
                }
                fields.push(FieldLayout {
                    name: field.name.clone(),
                    optional: field.optional,
                    sort,
                });
            }
            objects.push(ObjectLayout {
                key: object.key.clone(),
                fields,
            });
        }
        Ok(Self { objects })
    }

    /// The objects in ascending key order.
    pub(crate) fn objects(&self) -> &[ObjectLayout] {
        &self.objects
    }

    /// Match a solver model's complete initial state against the same
    /// field and presence constants used by the initial-state predicate.
    pub(crate) fn model_initial_index<'m>(
        &self,
        subject: &SymbolicSubject<'_>,
        lookup: impl Fn(&str) -> Option<&'m Value>,
        bounds: &Bounds,
    ) -> Result<Option<usize>, Stop> {
        let copy = StateCopy::at(0);
        for (index, state) in subject.initial.iter().enumerate() {
            bounds.poll()?;
            let mut same = true;
            for (object, values) in self.objects.iter().zip(state) {
                for (field, value) in object.fields.iter().zip(values) {
                    bounds.poll()?;
                    if field.optional {
                        let present = Self::constant_name(&copy, object, field, ".present");
                        same &= matches!(lookup(&present), Some(Value::Boolean(found)) if *found == value.is_some());
                    }
                    let Some(value) = value else {
                        same &= field.optional;
                        continue;
                    };
                    let name = Self::constant_name(&copy, object, field, "");
                    same &= match (value, lookup(&name)) {
                        (Value::Boolean(expected), Some(Value::Boolean(found))) => {
                            expected == found
                        }
                        (Value::Integer(expected), Some(Value::Integer(found))) => {
                            expected == found
                        }
                        (Value::Enum(expected), Some(Value::Integer(found))) => {
                            found == &Integer::from(i64::from(expected.rank()))
                        }
                        _ => false,
                    };
                }
            }
            if same {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    fn constant(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        suffix: &str,
    ) -> Term {
        Term::constant(Self::constant_name(copy, object, field, suffix))
    }

    pub(super) fn constant_name(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        suffix: &str,
    ) -> String {
        Self::constant_path(copy, object, field, suffix)
    }

    fn constant_path(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        path: &str,
    ) -> String {
        let plain = format!("{}.{}.{}{path}", copy.0, object.key, field.name);
        // The layout validated that the name prints, quoted or not.
        symbol(&plain).unwrap_or(plain)
    }

    /// The terms of `field` of `object` at `copy`.
    pub(crate) fn terms(
        &self,
        copy: &StateCopy,
        object: usize,
        field: usize,
    ) -> Option<FieldTerms> {
        let object = self.objects.get(object)?;
        let field = object.fields.get(field)?;
        let mut terms = Self::terms_of_sort(copy, object, field, &field.sort, "")?;
        terms.present = field
            .optional
            .then(|| Self::constant(copy, object, field, ".present"));
        Some(terms)
    }

    fn terms_of_sort(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        sort: &FieldSort,
        path: &str,
    ) -> Option<FieldTerms> {
        let constant = |suffix: &str| {
            Term::constant(Self::constant_path(
                copy,
                object,
                field,
                &format!("{path}{suffix}"),
            ))
        };
        let mut result = match sort {
            FieldSort::Product(children) => FieldTerms {
                value: Term::truth(true),
                present: None,
                representation: None,
                parts: children
                    .iter()
                    .enumerate()
                    .map(|(index, (_, child))| {
                        Self::terms_of_sort(copy, object, field, child, &format!("{path}.f{index}"))
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
            FieldSort::Union(arms) => {
                let mut parts = Vec::new();
                for (arm_index, (_, positions)) in arms.iter().enumerate() {
                    for (position, child) in positions.iter().enumerate() {
                        parts.push(Self::terms_of_sort(
                            copy,
                            object,
                            field,
                            child,
                            &format!("{path}.u{arm_index}.p{position}"),
                        )?);
                    }
                }
                FieldTerms {
                    value: constant(".tag"),
                    present: None,
                    representation: None,
                    parts,
                }
            }
            FieldSort::Collection {
                element, maximum, ..
            } => FieldTerms {
                value: constant(".len"),
                present: None,
                representation: None,
                parts: (0..*maximum)
                    .map(|index| {
                        Self::terms_of_sort(
                            copy,
                            object,
                            field,
                            element,
                            &format!("{path}.e{index}"),
                        )
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
            FieldSort::Map {
                key,
                value,
                maximum,
                ..
            } => {
                let mut parts = Vec::new();
                for index in 0..*maximum {
                    parts.push(Self::terms_of_sort(
                        copy,
                        object,
                        field,
                        key,
                        &format!("{path}.e{index}.key"),
                    )?);
                    parts.push(Self::terms_of_sort(
                        copy,
                        object,
                        field,
                        value,
                        &format!("{path}.e{index}.value"),
                    )?);
                }
                FieldTerms {
                    value: constant(".len"),
                    present: None,
                    representation: None,
                    parts,
                }
            }
            FieldSort::Text {
                maximum, profile, ..
            } => FieldTerms {
                value: constant(".len"),
                present: None,
                representation: (*profile == TextProfile::BinaryUtf8).then(|| constant(".bytes")),
                parts: (0..*maximum)
                    .map(|index| {
                        Some(FieldTerms {
                            value: constant(&format!(".s{index}")),
                            present: None,
                            representation: None,
                            parts: Vec::new(),
                        })
                    })
                    .collect::<Option<Vec<_>>>()?,
            },
            FieldSort::Option(inner) => FieldTerms {
                value: constant(".some"),
                present: None,
                representation: None,
                parts: vec![Self::terms_of_sort(
                    copy,
                    object,
                    field,
                    inner,
                    &format!("{path}.payload"),
                )?],
            },
            FieldSort::Slot(inner) => FieldTerms {
                value: Term::truth(true),
                present: Some(constant(".present")),
                representation: None,
                parts: vec![Self::terms_of_sort(
                    copy,
                    object,
                    field,
                    inner,
                    &format!("{path}.value"),
                )?],
            },
            FieldSort::Bool | FieldSort::Int(_) | FieldSort::Exact(_) => FieldTerms {
                value: constant(""),
                present: None,
                representation: sort
                    .eq(&FieldSort::Exact(ExactKind::Decimal))
                    .then(|| constant(".repr")),
                parts: Vec::new(),
            },
        };
        if path.is_empty() && matches!(sort, FieldSort::Exact(ExactKind::Decimal)) {
            result.representation = Some(constant(".repr"));
        }
        Some(result)
    }

    /// Declare every constant of `copy`, in ascending (object, field) order;
    /// an optional field's value constant precedes its presence constant.
    ///
    /// # Errors
    /// The stop of the script's reservation.
    pub(crate) fn declare(&self, copy: &StateCopy, script: &mut Script) -> Result<(), Stop> {
        for object in &self.objects {
            for field in &object.fields {
                if field.optional {
                    if let Term::Const(name) = &Self::constant(copy, object, field, ".present") {
                        script.declare(name, Sort::Bool)?;
                    }
                }
                Self::declare_sort(copy, object, field, &field.sort, "", script)?;
            }
        }
        Ok(())
    }

    fn declare_sort(
        copy: &StateCopy,
        object: &ObjectLayout,
        field: &FieldLayout,
        sort: &FieldSort,
        path: &str,
        script: &mut Script,
    ) -> Result<(), Stop> {
        let mut declare = |suffix: &str, sort| {
            if let Term::Const(name) = &Term::constant(Self::constant_path(
                copy,
                object,
                field,
                &format!("{path}{suffix}"),
            )) {
                script.declare(name, sort)?;
            }
            Ok::<(), Stop>(())
        };
        match sort {
            FieldSort::Bool => declare("", Sort::Bool)?,
            FieldSort::Int(_) => declare("", Sort::Int)?,
            FieldSort::Exact(kind) => {
                declare("", Sort::Real)?;
                if *kind == ExactKind::Decimal {
                    declare(".repr", Sort::Int)?;
                }
            }
            FieldSort::Product(children) => {
                for (index, (_, child)) in children.iter().enumerate() {
                    Self::declare_sort(
                        copy,
                        object,
                        field,
                        child,
                        &format!("{path}.f{index}"),
                        script,
                    )?;
                }
            }
            FieldSort::Union(arms) => {
                declare(".tag", Sort::Int)?;
                for (arm_index, (_, positions)) in arms.iter().enumerate() {
                    for (position, child) in positions.iter().enumerate() {
                        Self::declare_sort(
                            copy,
                            object,
                            field,
                            child,
                            &format!("{path}.u{arm_index}.p{position}"),
                            script,
                        )?;
                    }
                }
            }
            FieldSort::Collection {
                element, maximum, ..
            } => {
                declare(".len", Sort::Int)?;
                for index in 0..*maximum {
                    Self::declare_sort(
                        copy,
                        object,
                        field,
                        element,
                        &format!("{path}.e{index}"),
                        script,
                    )?;
                }
            }
            FieldSort::Map {
                key,
                value,
                maximum,
                ..
            } => {
                declare(".len", Sort::Int)?;
                for index in 0..*maximum {
                    Self::declare_sort(
                        copy,
                        object,
                        field,
                        key,
                        &format!("{path}.e{index}.key"),
                        script,
                    )?;
                    Self::declare_sort(
                        copy,
                        object,
                        field,
                        value,
                        &format!("{path}.e{index}.value"),
                        script,
                    )?;
                }
            }
            FieldSort::Text {
                maximum, profile, ..
            } => {
                declare(".len", Sort::Int)?;
                if *profile == TextProfile::BinaryUtf8 {
                    declare(".bytes", Sort::Int)?;
                }
                for index in 0..*maximum {
                    declare(&format!(".s{index}"), Sort::Int)?;
                }
            }
            FieldSort::Option(inner) => {
                declare(".some", Sort::Bool)?;
                Self::declare_sort(
                    copy,
                    object,
                    field,
                    inner,
                    &format!("{path}.payload"),
                    script,
                )?;
            }
            FieldSort::Slot(inner) => {
                declare(".present", Sort::Bool)?;
                Self::declare_sort(copy, object, field, inner, &format!("{path}.value"), script)?;
            }
        }
        Ok(())
    }

    /// The range assertion of each ranged value constant of `copy`, in
    /// declaration order, its ends copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn ranges(
        &self,
        copy: &StateCopy,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<Term>, Stop> {
        let mut ranges = Vec::new();
        for (object_index, object) in self.objects.iter().enumerate() {
            for (field_index, field) in object.fields.iter().enumerate() {
                let terms = self
                    .terms(copy, object_index, field_index)
                    .expect("indices came from this layout's object and field iterators");
                let constraints = Self::sort_constraints(&field.sort, &terms, bounds, storage)?;
                if field.optional {
                    if let Some(present) = terms.present {
                        ranges.extend(
                            constraints
                                .into_iter()
                                .map(|constraint| present.clone().implies(constraint)),
                        );
                    }
                } else {
                    ranges.extend(constraints);
                }
            }
        }
        Ok(ranges)
    }

    fn sort_constraints(
        sort: &FieldSort,
        terms: &FieldTerms,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<Term>, Stop> {
        let active = |index: u64, length: &Term| {
            Term::integer(Integer::from(index))
                .compare(crate::smt::script::Comparison::Less, length.clone())
        };
        let mut constraints = Vec::new();
        match sort {
            FieldSort::Bool | FieldSort::Exact(ExactKind::Rational) => {}
            FieldSort::Exact(ExactKind::Decimal) => {
                if let Some(scale) = &terms.representation {
                    constraints.push(scale.within(
                        &Integer::zero(),
                        &Integer::from(u64::from(u32::MAX)),
                        bounds,
                        storage,
                    )?);
                }
            }
            FieldSort::Int(Some((lower, upper))) => {
                constraints.push(terms.value.within(lower, upper, bounds, storage)?);
            }
            FieldSort::Int(None) => {}
            FieldSort::Product(fields) => {
                for ((_, child), child_terms) in fields.iter().zip(&terms.parts) {
                    constraints.extend(Self::sort_constraints(
                        child,
                        child_terms,
                        bounds,
                        storage,
                    )?);
                }
            }
            FieldSort::Union(arms) => {
                constraints.push(terms.value.within(
                    &Integer::zero(),
                    &Integer::from(arms.len().saturating_sub(1)),
                    bounds,
                    storage,
                )?);
                let mut offset = 0;
                for (arm_index, (_, positions)) in arms.iter().enumerate() {
                    let selected = terms
                        .value
                        .clone()
                        .equal(Term::integer(Integer::from(arm_index)));
                    for position in positions {
                        constraints.extend(
                            Self::sort_constraints(
                                position,
                                &terms.parts[offset],
                                bounds,
                                storage,
                            )?
                            .into_iter()
                            .map(|valid| selected.clone().implies(valid)),
                        );
                        offset += 1;
                    }
                }
            }
            FieldSort::Collection {
                kind,
                minimum,
                maximum,
                element,
            } => {
                constraints.push(terms.value.within(
                    &Integer::from(*minimum),
                    &Integer::from(*maximum),
                    bounds,
                    storage,
                )?);
                for (index, item) in terms.parts.iter().enumerate() {
                    constraints.extend(
                        Self::sort_constraints(element, item, bounds, storage)?
                            .into_iter()
                            .map(|valid| active(index as u64, &terms.value).implies(valid)),
                    );
                    if kind.is_unique() {
                        if let Some(present) = &item.present {
                            constraints
                                .push(present.clone().equal(active(index as u64, &terms.value)));
                        }
                        for (later, other) in terms.parts.iter().enumerate().skip(index + 1) {
                            let both = Term::all([
                                active(index as u64, &terms.value),
                                active(later as u64, &terms.value),
                            ]);
                            constraints
                                .push(both.implies(!field_terms_equal(element, item, other)));
                        }
                    }
                }
            }
            FieldSort::Map {
                minimum,
                maximum,
                key,
                value,
            } => {
                constraints.push(terms.value.within(
                    &Integer::from(*minimum),
                    &Integer::from(*maximum),
                    bounds,
                    storage,
                )?);
                for index in 0..*maximum {
                    let offset = index as usize * 2;
                    let entry_active = active(index, &terms.value);
                    constraints.extend(
                        Self::sort_constraints(key, &terms.parts[offset], bounds, storage)?
                            .into_iter()
                            .map(|valid| entry_active.clone().implies(valid)),
                    );
                    constraints.extend(
                        Self::sort_constraints(value, &terms.parts[offset + 1], bounds, storage)?
                            .into_iter()
                            .map(|valid| entry_active.clone().implies(valid)),
                    );
                    for later in index + 1..*maximum {
                        let later_active = active(later, &terms.value);
                        let both = Term::all([entry_active.clone(), later_active]);
                        let later_offset = later as usize * 2;
                        constraints.push(both.implies(!field_terms_equal(
                            key,
                            &terms.parts[offset],
                            &terms.parts[later_offset],
                        )));
                    }
                }
            }
            FieldSort::Text {
                minimum,
                maximum,
                profile,
            } => {
                let zero = Integer::zero();
                constraints.push(terms.value.within(
                    &zero,
                    &Integer::from(*maximum),
                    bounds,
                    storage,
                )?);
                for (index, scalar) in terms.parts.iter().enumerate() {
                    let scalar_value = &scalar.value;
                    let valid_scalar = Term::all([
                        scalar_value.clone().within(
                            &Integer::zero(),
                            &Integer::from(0x10_FFFF_u64),
                            bounds,
                            storage,
                        )?,
                        Term::any([
                            scalar_value.clone().compare(
                                crate::smt::script::Comparison::Less,
                                Term::integer(Integer::from(0xD800_u64)),
                            ),
                            scalar_value.clone().compare(
                                crate::smt::script::Comparison::Greater,
                                Term::integer(Integer::from(0xDFFF_u64)),
                            ),
                        ]),
                    ]);
                    constraints.push(active(index as u64, &terms.value).implies(valid_scalar));
                }
                match profile {
                    TextProfile::UnicodeScalars
                    | TextProfile::Nfc
                    | TextProfile::Nfd
                    | TextProfile::Nfkc
                    | TextProfile::Nfkd => constraints.push(terms.value.within(
                        &Integer::from(*minimum),
                        &Integer::from(*maximum),
                        bounds,
                        storage,
                    )?),
                    TextProfile::BinaryUtf8 => {
                        if let Some(byte_length) = &terms.representation {
                            constraints.push(byte_length.within(
                                &Integer::from(*minimum),
                                &Integer::from(*maximum),
                                bounds,
                                storage,
                            )?);
                        }
                        let widths = terms.parts.iter().enumerate().map(|(index, scalar)| {
                            let value = scalar.value.clone();
                            let width = value
                                .clone()
                                .compare(
                                    crate::smt::script::Comparison::LessOrEqual,
                                    Term::integer(Integer::from(0x7F_u64)),
                                )
                                .select(
                                    Term::integer(Integer::from(1_u64)),
                                    value
                                        .clone()
                                        .compare(
                                            crate::smt::script::Comparison::LessOrEqual,
                                            Term::integer(Integer::from(0x7FF_u64)),
                                        )
                                        .select(
                                            Term::integer(Integer::from(2_u64)),
                                            value
                                                .clone()
                                                .compare(
                                                    crate::smt::script::Comparison::LessOrEqual,
                                                    Term::integer(Integer::from(0xFFFF_u64)),
                                                )
                                                .select(
                                                    Term::integer(Integer::from(3_u64)),
                                                    Term::integer(Integer::from(4_u64)),
                                                ),
                                        ),
                                );
                            active(index as u64, &terms.value)
                                .select(width, Term::integer(Integer::zero()))
                        });
                        let widths = widths.collect::<Vec<_>>();
                        let encoded_width = if widths.is_empty() {
                            Term::integer(Integer::zero())
                        } else {
                            Term::Add(widths)
                        };
                        if let Some(byte_length) = &terms.representation {
                            constraints.push(byte_length.clone().equal(encoded_width));
                        }
                    }
                }
            }
            FieldSort::Option(inner) => {
                constraints.extend(
                    Self::sort_constraints(inner, &terms.parts[0], bounds, storage)?
                        .into_iter()
                        .map(|valid| terms.value.clone().implies(valid)),
                );
            }
            FieldSort::Slot(inner) => {
                if let Some(present) = &terms.present {
                    constraints.extend(
                        Self::sort_constraints(inner, &terms.parts[0], bounds, storage)?
                            .into_iter()
                            .map(|valid| present.clone().implies(valid)),
                    );
                }
            }
        }
        Ok(constraints)
    }

    /// The initial-state predicate on `copy`: some initial state of
    /// `subject` holds there, field for field, its literals copied under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// [`Refusal::ItemForm`] when an initial value is of no
    /// supported sort; the stop of a copy.
    pub(crate) fn initial(
        &self,
        copy: &StateCopy,
        subject: &SymbolicSubject<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Term, SmtEncodingRefusal> {
        let mut states: Vec<Term> = Vec::new();
        for state in &subject.initial {
            let mut conjuncts = Vec::new();
            for (object_index, (object, values)) in self.objects.iter().zip(state).enumerate() {
                for (field_index, (field, value)) in object.fields.iter().zip(values).enumerate() {
                    let present = Self::constant(copy, object, field, ".present");
                    match value {
                        None => conjuncts.push(present.not()),
                        Some(value) => {
                            let expected = value_terms(field.sort(), value, bounds, storage)?
                                .ok_or_else(|| {
                                    SmtEncodingRefusal::fault("an initial value of no SMT sort")
                                })?;
                            if field.optional {
                                conjuncts.push(present);
                            }
                            let actual =
                                self.terms(copy, object_index, field_index).ok_or_else(|| {
                                    SmtEncodingRefusal::fault("an initial field has declared terms")
                                })?;
                            conjuncts.push(field_terms_identical(field.sort(), &actual, &expected));
                        }
                    }
                }
            }
            states.push(Term::all(conjuncts));
        }
        Ok(Term::any(states))
    }

    /// `field` of `object` agrees at `later` and `earlier` (FR-315 "Field
    /// equality"): for a required field `(= V<later> V<earlier>)`, for an
    /// optional field `(and (= P<later> P<earlier>) (or (not P<later>)
    /// (= V<later> V<earlier>)))`, so an absent field's value constant is not
    /// part of the state.
    pub(crate) fn unchanged(
        &self,
        later: &StateCopy,
        earlier: &StateCopy,
        object: usize,
        field: usize,
    ) -> Option<Term> {
        let layout = self.objects.get(object)?;
        let field_layout = layout.fields.get(field)?;
        let (is, was) = (
            self.terms(later, object, field)?,
            self.terms(earlier, object, field)?,
        );
        let equal = field_terms_identical(field_layout.sort(), &is, &was);
        Some(match (is.present, was.present) {
            (Some(is_present), Some(was_present)) => Term::all([
                is_present.clone().equal(was_present),
                Term::any([is_present.not(), equal]),
            ]),
            _ => equal,
        })
    }

    /// The field equalities of `later` with `earlier`, in declaration order.
    pub(crate) fn agreements(&self, later: &StateCopy, earlier: &StateCopy) -> Vec<Term> {
        let mut agreements = Vec::new();
        for (object, layout) in self.objects.iter().enumerate() {
            for field in 0..layout.fields.len() {
                agreements.extend(self.unchanged(later, earlier, object, field));
            }
        }
        agreements
    }

    /// Every exact field is unchanged even when a copy is past the native end.
    pub(super) fn exact_frames(&self, later: &StateCopy, earlier: &StateCopy) -> Vec<Term> {
        let mut frames = Vec::new();
        for (object, layout) in self.objects.iter().enumerate() {
            for (field, entry) in layout.fields.iter().enumerate() {
                if entry.sort().contains_exact() {
                    frames.extend(self.unchanged(later, earlier, object, field));
                }
            }
        }
        frames
    }
}

#[cfg(test)]
mod carried_quantity_tests {
    use super::{sort_of, NoSort};
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        let (bounds, storage) = crate::test_support::context();
        let unit = filament_exact::UnitId::Declared(
            filament_exact::NodeKey::construct(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
                &bounds,
                &storage,
            )
            .expect("a key"),
        );
        let domain = filament_exact::IntegerInterval::construct(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
            &bounds,
            &storage,
        )
        .expect("an interval");
        filament_exact::ValueType::CarriedQuantity(
            filament_exact::StorageBox::admitted(
                filament_exact::CarriedQuantityType::new(
                    unit,
                    filament_exact::QuantityCarrier::Integer {
                        domain,
                        rounding: filament_exact::RoundingMode::Exact,
                    },
                ),
                &bounds,
                &storage,
            )
            .expect("a small box"),
        )
    }

    /// FR-497: a carried quantity has no SMT sort; the layout names it.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_has_no_sort() {
        let (bounds, storage) = crate::test_support::context();
        assert_eq!(
            sort_of(&carried(), false, None, &bounds, &storage)
                .expect("no stop")
                .err(),
            Some(NoSort("a CarriedQuantity"))
        );
    }

    /// FR-230-AC-71: a clock-place reference has no SMT sort; the layout names it.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_has_no_sort() {
        let (bounds, storage) = crate::test_support::context();
        assert_eq!(
            sort_of(
                &filament_exact::ValueType::ClockReference,
                false,
                None,
                &bounds,
                &storage
            )
            .expect("no stop")
            .err(),
            Some(NoSort("a ClockReference"))
        );
    }
}

#[cfg(test)]
mod recursive_equality_tests {
    use super::{field_terms_equal, field_terms_identical, FieldSort, FieldTerms};
    use filament_exact::{CollectionKind, Integer};
    use ix_trace_rs::trace;

    fn item(name: &str) -> FieldTerms {
        FieldTerms {
            value: super::Term::constant(name),
            present: None,
            representation: None,
            parts: Vec::new(),
        }
    }

    fn pair(left: &str, right: &str) -> (FieldTerms, FieldTerms) {
        let left = FieldTerms {
            value: super::Term::integer(Integer::from(2_u64)),
            present: None,
            representation: None,
            parts: vec![item(&format!("{left}0")), item(&format!("{left}1"))],
        };
        let right = FieldTerms {
            value: super::Term::integer(Integer::from(2_u64)),
            present: None,
            representation: None,
            parts: vec![item(&format!("{right}0")), item(&format!("{right}1"))],
        };
        (left, right)
    }

    /// FSpec FR-837: each collection family uses its native equality relation.
    #[trace("FSpec-FR-837-AC-1")]
    #[test]
    fn collection_equality_uses_order_membership_and_multiplicity_by_kind() {
        let int = Box::new(FieldSort::Int(None));
        let (left, right) = pair("l", "r");
        let equality = |kind| {
            field_terms_equal(
                &FieldSort::Collection {
                    kind,
                    minimum: 0,
                    maximum: 2,
                    element: int.clone(),
                },
                &left,
                &right,
            )
        };

        let sequence = equality(CollectionKind::Sequence);
        let set = equality(CollectionKind::Set);
        let bag = equality(CollectionKind::Bag);
        let ordered_set = equality(CollectionKind::OrderedSet);

        assert_ne!(sequence, set);
        assert_ne!(set, bag);
        assert_eq!(sequence, ordered_set);
    }

    /// Decimal native equality uses normalized numeric values, regardless of
    /// the authored representation scale retained in its value terms.
    #[trace("FSpec-FR-837-AC-1")]
    #[test]
    fn decimal_equality_ignores_representation_scale() {
        let left = FieldTerms {
            value: super::Term::constant("normalized"),
            present: None,
            representation: Some(super::Term::integer(Integer::from(1_u64))),
            parts: Vec::new(),
        };
        let right = FieldTerms {
            value: super::Term::constant("normalized"),
            present: None,
            representation: Some(super::Term::integer(Integer::from(2_u64))),
            parts: Vec::new(),
        };
        assert_eq!(
            field_terms_equal(&FieldSort::Exact(super::ExactKind::Decimal), &left, &right),
            super::Term::constant("normalized").equal(super::Term::constant("normalized")),
        );
        assert_ne!(
            field_terms_identical(&FieldSort::Exact(super::ExactKind::Decimal), &left, &right),
            field_terms_equal(&FieldSort::Exact(super::ExactKind::Decimal), &left, &right),
            "state snapshots retain authored scale while predicates compare values",
        );
    }

    /// The same recursive equality route covers positional, tagged, text,
    /// optional, and map leaves instead of deriving a comparison per family.
    #[trace("FSpec-FR-837-AC-1")]
    #[test]
    fn nested_products_unions_text_and_maps_have_structural_equality() {
        let integer = FieldSort::Int(None);
        let text = FieldSort::Text {
            minimum: 0,
            maximum: 2,
            profile: super::TextProfile::UnicodeScalars,
        };
        let optional_text = FieldSort::Option(Box::new(text.clone()));
        let text_terms = |prefix: &str| FieldTerms {
            value: super::Term::integer(Integer::from(1_u64)),
            present: None,
            representation: None,
            parts: vec![item(&format!("{prefix}.0")), item(&format!("{prefix}.1"))],
        };
        let product = FieldSort::Product(vec![
            ("count".to_owned(), integer.clone()),
            ("label".to_owned(), optional_text.clone()),
        ]);
        let product_left = FieldTerms {
            value: super::Term::truth(true),
            present: None,
            representation: None,
            parts: vec![
                item("left.count"),
                FieldTerms {
                    value: super::Term::truth(true),
                    present: None,
                    representation: None,
                    parts: vec![text_terms("left.scalar")],
                },
            ],
        };
        let product_right = FieldTerms {
            value: super::Term::truth(true),
            present: None,
            representation: None,
            parts: vec![
                item("right.count"),
                FieldTerms {
                    value: super::Term::truth(true),
                    present: None,
                    representation: None,
                    parts: vec![text_terms("right.scalar")],
                },
            ],
        };
        let product_equal = field_terms_equal(&product, &product_left, &product_right);
        assert_ne!(product_equal, super::Term::truth(false));

        let union = FieldSort::Union(vec![
            ("Empty".to_owned(), Vec::new()),
            ("WithLabel".to_owned(), vec![text.clone()]),
        ]);
        let union_terms = |tag, scalar| FieldTerms {
            value: super::Term::integer(Integer::from(tag)),
            present: None,
            representation: None,
            parts: vec![text_terms(scalar)],
        };
        let union_equal = field_terms_equal(
            &union,
            &union_terms(1_u64, "left.union"),
            &union_terms(1_u64, "right.union"),
        );
        let different_arm = field_terms_equal(
            &union,
            &union_terms(1_u64, "left.union"),
            &union_terms(0_u64, "right.union"),
        );
        assert_ne!(union_equal, different_arm);

        let map = FieldSort::Map {
            minimum: 0,
            maximum: 1,
            key: Box::new(integer.clone()),
            value: Box::new(optional_text),
        };
        let map_left = FieldTerms {
            value: super::Term::integer(Integer::from(1_u64)),
            present: None,
            representation: None,
            parts: vec![
                item("left.key"),
                FieldTerms {
                    value: super::Term::truth(true),
                    present: None,
                    representation: None,
                    parts: vec![text_terms("left.scalar")],
                },
            ],
        };
        let map_right = FieldTerms {
            value: super::Term::integer(Integer::from(1_u64)),
            present: None,
            representation: None,
            parts: vec![
                item("right.key"),
                FieldTerms {
                    value: super::Term::truth(true),
                    present: None,
                    representation: None,
                    parts: vec![text_terms("right.scalar")],
                },
            ],
        };
        assert_ne!(
            field_terms_equal(&map, &map_left, &map_right),
            super::Term::truth(false),
        );
    }
}
