// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Applications and transition identities": the finite value domain
//! of a declared type, indexed rather than materialized so a caller walks a
//! product of domains one element at a time.

use filament_exact::{
    from_admitted, from_admitted_slots, ClockPlaceReference, CollectionKind, CollectionType,
    EnumMember, FieldValue, Integer, MapType, NodeKey, ObjectId, ObjectReference, OptionValue,
    Presence, TextType, UnionMember, UnionValue, Value, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, TypeEnvironment, UnionMemberDeclaration,
};
use fsl_foundation::walk::{drop_children, fold, Entered, Fold, Kids};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::marker::PhantomData;
use std::str::FromStr;
use std::sync::Arc;

/// Selector maxima authenticated by a timed subject's live-clock bound.
pub(super) type ClockSelectorMaxima = BTreeMap<NodeKey, Vec<u64>>;

/// Adapt a validated clock-place value to the common Reference domain form.
pub(super) fn clock_reference_as_object(
    reference: &ClockPlaceReference,
) -> Option<ObjectReference> {
    Some(ObjectReference::new(
        reference.universe().clone(),
        fsl_semantics::clock_reference_target(),
        ObjectId::new(reference.text()).ok()?,
    ))
}

/// Each record type's slot indices in declaration order, the first the most
/// significant component of its enumerated domain (FR-120, FR-215). A record
/// it does not list enumerates in slot order.
pub(crate) type RecordOrders = BTreeMap<NodeKey, Vec<usize>>;

/// The slot indices of each record of `types` in the declaration order
/// `declared` names its fields, then any slot it does not name in slot
/// order.
pub(crate) fn record_orders(
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
) -> RecordOrders {
    declared
        .iter()
        .filter_map(|(declaration, names)| {
            let CompositeShape::Record(fields) = types.composite(declaration.clone())?.shape()
            else {
                return None;
            };
            let mut order: Vec<usize> = names
                .iter()
                .filter_map(|name| fields.iter().position(|field| field.name() == name))
                .collect();
            let rest: Vec<usize> = (0..fields.len())
                .filter(|slot| !order.contains(slot))
                .collect();
            order.extend(rest);
            Some((declaration.clone(), order))
        })
        .collect()
}

/// The composite declarations open on a walk's current path, innermost
/// last, with a set for the membership test so a deep path costs no
/// quadratic scan.
#[derive(Default)]
struct OpenDeclarations {
    path: Vec<NodeKey>,
    members: std::collections::BTreeSet<NodeKey>,
}

impl OpenDeclarations {
    fn contains(&self, declaration: &NodeKey) -> bool {
        self.members.contains(declaration)
    }

    fn push(&mut self, declaration: NodeKey) {
        self.members.insert(declaration.clone());
        self.path.push(declaration);
    }

    fn pop(&mut self) {
        if let Some(declaration) = self.path.pop() {
            self.members.remove(&declaration);
        }
    }
}

/// Positions of clock-reference leaves in a member's checked data type.
/// Composite cycles are visited once; their ordinary extent check owns recursion.
pub(super) fn clock_reference_paths(
    value_type: &ValueType,
    types: &TypeEnvironment,
) -> Vec<Vec<u32>> {
    let mut walk = ClockReferencePaths {
        types,
        path: Vec::new(),
        entered: OpenDeclarations::default(),
        paths: Vec::new(),
    };
    let Ok(()) = fold(&mut walk, (value_type, None));
    walk.paths
}

/// The pre-order walk of [`clock_reference_paths`] on the heap stack of
/// [`fold`]: a node is a type and its child index (none for the root);
/// `path` is the current path and `entered` the composites open on it.
struct ClockReferencePaths<'t> {
    types: &'t TypeEnvironment,
    path: Vec<u32>,
    entered: OpenDeclarations,
    paths: Vec<Vec<u32>>,
}

impl<'t> Fold for ClockReferencePaths<'t> {
    type Node = (&'t ValueType, Option<u32>);
    /// The child index the node was entered at, and whether it is an open
    /// composite.
    type Frame = (Option<u32>, bool);
    type Out = ();
    type Err = Infallible;

    fn enter(
        &mut self,
        (value_type, index): (&'t ValueType, Option<u32>),
        kids: &mut Kids<'_, '_, (&'t ValueType, Option<u32>)>,
    ) -> Result<Entered<(Option<u32>, bool), ()>, Infallible> {
        if let Some(index) = index {
            self.path.push(index);
        }
        let mut composite = false;
        let children: Vec<&ValueType> = match value_type {
            ValueType::ClockReference => {
                self.paths.push(self.path.clone());
                Vec::new()
            }
            ValueType::Reference(target)
                if fsl_semantics::model::clock_reference::is_clock_type(target) =>
            {
                self.paths.push(self.path.clone());
                Vec::new()
            }
            ValueType::Option(payload) => vec![payload],
            ValueType::Collection(collection) => vec![collection.element()],
            ValueType::Map(map) => vec![map.values()],
            ValueType::Composite(key) if !self.entered.contains(key) => {
                self.entered.push(key.clone());
                composite = true;
                match self
                    .types
                    .composite(key.clone())
                    .map(CompositeDeclaration::shape)
                {
                    Some(CompositeShape::Record(fields)) => {
                        fields.iter().map(|field| field.value_type()).collect()
                    }
                    Some(CompositeShape::Tuple(positions)) => positions.iter().collect(),
                    Some(CompositeShape::Union(members)) => members
                        .iter()
                        .flat_map(|member| member.positions())
                        .collect(),
                    None => Vec::new(),
                }
            }
            _ => Vec::new(),
        };
        for (at, child) in children.into_iter().enumerate() {
            let Ok(at) = u32::try_from(at) else {
                break;
            };
            kids.push((child, Some(at)));
        }
        Ok(Entered::Open((index, composite)))
    }

    fn exit(
        &mut self,
        (index, composite): (Option<u32>, bool),
        _: &mut [()],
    ) -> Result<(), Infallible> {
        if composite {
            self.entered.pop();
        }
        if index.is_some() {
            self.path.pop();
        }
        Ok(())
    }
}

/// Whether this module can enumerate `value_type`: `Boolean`, `Int[..]`,
/// `Option<T>`, `Reference<T>` and a sequence with a declared maximum over
/// one of them. Every other type is an unbounded domain (FR-120 "Bounds").
pub(crate) fn enumerable(value_type: &ValueType) -> bool {
    let mut value_type = value_type;
    loop {
        value_type = match value_type {
            ValueType::Boolean | ValueType::Int(_) | ValueType::Reference(_) => return true,
            ValueType::Text(_) => return true,
            ValueType::Option(payload) => payload,
            ValueType::Collection(collection) => {
                if collection.kind() != CollectionKind::Sequence || collection.bound().is_none() {
                    return false;
                }
                collection.element()
            }
            ValueType::Integer
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Map(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Composite(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => return false,
        };
    }
}

/// The finite space of a template's attempt type (ADR-027 ST-11): a type FR-120
/// enumerates, an enum, a record with optional fields, or a record or tuple of
/// such, indexed in declaration order with the last field moving fastest and
/// an absent optional field first.
pub(super) enum Space {
    Plain(Domain),
    Enum(Vec<Value>),
    Composite {
        declaration: NodeKey,
        fields: Vec<(bool, Space)>,
        /// The slot indices, most significant first.
        order: Vec<usize>,
    },
    /// A union: its members in declaration order, each with the spaces of
    /// its payload positions.
    Union(Vec<(UnionMember, Vec<Space>)>),
}

impl Space {
    /// The space of `value_type`; `None` for a type with no finite space
    /// here (a recursive record, or a field FR-120 does not enumerate).
    #[implements("FR-120-AC-22", "FR-120-AC-23", "FR-120-AC-25")]
    fn of(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders)
    }

    fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let mut builder = Builder::new(objects, clock_references, types, orders);
        match fold(&mut builder, Want::Space(value_type)).ok()? {
            Built::Space(space) => Some(space),
            Built::Domain(_) => None,
        }
    }

    /// The value at `index`; `None` past the end.
    fn nth(&self, index: u128) -> Option<Value> {
        unrank(Ranked::Space(self, index), &mut TextCache::default())
    }
}

impl Drop for Space {
    /// Moves the nested domains and spaces out and drops them through
    /// [`Domain`]'s iterative drop, so a space of any depth drops on a small
    /// fixed native stack.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut children = Vec::new();
        take_space_children(self, &mut children);
        drop(children);
    }
}

/// Move the domains and spaces nested directly in `space` onto `out`, each
/// space wrapped as a [`Domain::Space`], leaving `space` without children.
fn take_space_children(space: &mut Space, out: &mut Vec<Domain>) {
    match space {
        Space::Plain(domain) => out.push(std::mem::replace(domain, Domain::Boolean)),
        Space::Enum(_) => {}
        Space::Composite { fields, .. } => out.extend(
            fields
                .drain(..)
                .map(|(_, space)| Domain::Space(Box::new(space))),
        ),
        Space::Union(members) => out.extend(
            members
                .drain(..)
                .flat_map(|(_, positions)| positions)
                .map(|space| Domain::Space(Box::new(space))),
        ),
    }
}

/// Move the domains and spaces nested directly in `domain` onto `out`,
/// leaving `domain` without children.
fn take_domain_children(domain: &mut Domain, out: &mut Vec<Domain>) {
    match domain {
        Domain::Option { inner, .. }
        | Domain::Sequence { element: inner, .. }
        | Domain::Combinations { element: inner, .. }
        | Domain::Arrangements { element: inner, .. } => {
            out.push(std::mem::replace(&mut **inner, Domain::Boolean));
        }
        Domain::Space(space) => take_space_children(space, out),
        Domain::Boolean
        | Domain::SizeInteger { .. }
        | Domain::Int { .. }
        | Domain::Reference(_)
        | Domain::ClockReference(_)
        | Domain::Text(_)
        | Domain::Listed(_) => {}
    }
}

/// What [`Builder`] is asked for: the domain or the space of a type.
#[derive(Clone, Copy)]
enum Want<'t> {
    Domain(&'t ValueType),
    Space(&'t ValueType),
}

/// A finished [`Want`].
enum Built {
    Domain(Domain),
    Space(Space),
}

/// What an open [`Want`] keeps until its children are built.
enum Building<'t> {
    /// `Domain::Option`; its child is the payload's domain.
    Option(&'t ValueType),
    /// A bounded collection's domain; its child is the element's domain.
    Collection(&'t CollectionType),
    /// `Domain::Space`; its child is the enum's or composite's space.
    Space,
    /// `Space::Plain`; its child is the type's domain.
    Plain,
    /// A record or tuple space; one child per member, in member order.
    Composite {
        declaration: &'t NodeKey,
        optional: Vec<bool>,
    },
    /// A union space; its children are each member's positions, members in
    /// case order, with the number of positions of each.
    Union(Vec<(UnionMember, usize)>),
}

/// A type with no finite domain or space here; the whole build is `None`.
struct NoDomain;

/// Builds [`Domain`]s and [`Space`]s on the heap stack of [`fold`]. Every
/// failure is `None` for the whole build, so the build is all-or-nothing.
/// `visiting` holds the composite declarations open on the current path: a
/// declaration met again below itself has no finite space.
struct Builder<'a> {
    objects: &'a [ObjectReference],
    clock_references: &'a [ClockPlaceReference],
    types: &'a TypeEnvironment,
    orders: &'a RecordOrders,
    visiting: OpenDeclarations,
}

impl<'a> Builder<'a> {
    fn new(
        objects: &'a [ObjectReference],
        clock_references: &'a [ClockPlaceReference],
        types: &'a TypeEnvironment,
        orders: &'a RecordOrders,
    ) -> Self {
        Self {
            objects,
            clock_references,
            types,
            orders,
            visiting: OpenDeclarations::default(),
        }
    }

    fn domain<'t>(
        &mut self,
        value_type: &'t ValueType,
        kids: &mut Kids<'_, '_, Want<'t>>,
    ) -> Result<Entered<Building<'t>, Built>, NoDomain>
    where
        'a: 't,
    {
        let leaf = |domain| Ok(Entered::Done(Built::Domain(domain)));
        match value_type {
            ValueType::Boolean => leaf(Domain::Boolean),
            ValueType::Text(text_type) => leaf(Domain::Text(*text_type)),
            ValueType::Int(interval) => {
                let span = interval.upper().sub(interval.lower()).add(&Integer::one());
                leaf(Domain::Int {
                    lower: interval.lower().clone(),
                    len: span.to_u64().map_or(u128::MAX, u128::from),
                })
            }
            ValueType::Option(payload) => {
                kids.push(Want::Domain(payload));
                Ok(Entered::Open(Building::Option(payload)))
            }
            // FR-120 "Applications" (STD-508): an enum, a record or tuple
            // whose components all have a finite domain, the first declared
            // most significant, and a model-variant union whose payload
            // positions all have one; a clock component is a place, not a
            // component of the checked value.
            ValueType::Enum(_) | ValueType::Composite(_) => {
                kids.push(Want::Space(value_type));
                Ok(Entered::Open(Building::Space))
            }
            // FR-106 "Clock-reference domains": use the exact candidates the
            // model system admitted and derived, never ordinary object values.
            ValueType::Reference(target)
                if fsl_semantics::model::clock_reference::is_clock_type(target) =>
            {
                leaf(Domain::Reference(
                    self.clock_references
                        .iter()
                        .map(clock_reference_as_object)
                        .collect::<Option<Vec<_>>>()
                        .ok_or(NoDomain)?,
                ))
            }
            ValueType::ClockReference => {
                leaf(Domain::ClockReference(self.clock_references.to_vec()))
            }
            ValueType::Reference(target) => leaf(Domain::Reference(
                self.objects
                    .iter()
                    .filter(|object| {
                        self.types
                            .conforms(object.object_type().clone(), target.clone())
                    })
                    .cloned()
                    .collect(),
            )),
            // FR-120-AC-26: a sequence, set or bag with a declared maximum
            // over a finite element, an ordered set by its arrangements.
            ValueType::Collection(collection) => {
                collection.bound().ok_or(NoDomain)?;
                kids.push(Want::Domain(collection.element()));
                Ok(Entered::Open(Building::Collection(collection)))
            }
            _ => Err(NoDomain),
        }
    }

    fn space<'t>(
        &mut self,
        value_type: &'t ValueType,
        kids: &mut Kids<'_, '_, Want<'t>>,
    ) -> Result<Entered<Building<'t>, Built>, NoDomain>
    where
        'a: 't,
    {
        match value_type {
            ValueType::Enum(shape) => Ok(Entered::Done(Built::Space(Space::Enum(
                shape
                    .variants()
                    .enumerate()
                    .map(|(rank, variant)| {
                        u32::try_from(rank)
                            .ok()
                            .map(|rank| Value::Enum(EnumMember::new(variant.clone(), rank)))
                    })
                    .collect::<Option<Vec<Value>>>()
                    .ok_or(NoDomain)?,
            )))),
            ValueType::Composite(declaration) => {
                if self.visiting.contains(declaration) {
                    return Err(NoDomain);
                }
                let shape = self
                    .types
                    .composite(declaration.clone())
                    .map(CompositeDeclaration::shape)
                    .ok_or(NoDomain)?;
                let members: Vec<(bool, &ValueType)> = match shape {
                    CompositeShape::Record(fields) => fields
                        .iter()
                        .map(|field| (field.presence() == Presence::Optional, field.value_type()))
                        .collect(),
                    CompositeShape::Tuple(positions) => {
                        positions.iter().map(|position| (false, position)).collect()
                    }
                    CompositeShape::Union(declared) => {
                        // FR-120: cases in ascending UTF-8 bytes of their
                        // names.
                        let mut declared: Vec<_> = declared.iter().collect();
                        declared.sort_by(|left, right| {
                            left.identifier()
                                .as_bytes()
                                .cmp(right.identifier().as_bytes())
                        });
                        let mut members = Vec::with_capacity(declared.len());
                        for member in declared {
                            let verified = member.member().ok_or(NoDomain)?.clone();
                            members.push((verified, member.positions().len()));
                            kids.extend(member.positions().iter().map(Want::Space));
                        }
                        self.visiting.push(declaration.clone());
                        return Ok(Entered::Open(Building::Union(members)));
                    }
                };
                self.visiting.push(declaration.clone());
                let optional = members.iter().map(|(optional, _)| *optional).collect();
                kids.extend(members.into_iter().map(|(_, member)| Want::Space(member)));
                Ok(Entered::Open(Building::Composite {
                    declaration,
                    optional,
                }))
            }
            other => {
                kids.push(Want::Domain(other));
                Ok(Entered::Open(Building::Plain))
            }
        }
    }
}

/// Move the finished child out of `kids`, leaving a placeholder the adapter
/// drops right after [`Fold::exit`].
fn take_built(kid: &mut Built) -> Built {
    std::mem::replace(kid, Built::Domain(Domain::Boolean))
}

fn built_domain(kid: &mut Built) -> Result<Domain, NoDomain> {
    match take_built(kid) {
        Built::Domain(domain) => Ok(domain),
        Built::Space(_) => Err(NoDomain),
    }
}

fn built_space(kid: &mut Built) -> Result<Space, NoDomain> {
    match take_built(kid) {
        Built::Space(space) => Ok(space),
        Built::Domain(_) => Err(NoDomain),
    }
}

impl<'a> Fold for Builder<'a> {
    type Node = Want<'a>;
    type Frame = Building<'a>;
    type Out = Built;
    type Err = NoDomain;

    fn enter(
        &mut self,
        want: Want<'a>,
        kids: &mut Kids<'_, '_, Want<'a>>,
    ) -> Result<Entered<Building<'a>, Built>, NoDomain> {
        match want {
            Want::Domain(value_type) => self.domain(value_type, kids),
            Want::Space(value_type) => self.space(value_type, kids),
        }
    }

    fn exit(&mut self, building: Building<'a>, kids: &mut [Built]) -> Result<Built, NoDomain> {
        let first = |kids: &mut [Built]| -> Result<Built, NoDomain> {
            kids.first_mut().map(take_built).ok_or(NoDomain)
        };
        Ok(match building {
            Building::Option(payload) => Built::Domain(Domain::Option {
                payload_type: payload.clone(),
                inner: Box::new(built_domain(&mut first(kids)?)?),
            }),
            Building::Collection(collection) => {
                let element = Box::new(built_domain(&mut first(kids)?)?);
                let bound = collection.bound().ok_or(NoDomain)?;
                let (collection, min, max) = (collection.clone(), bound.minimum(), bound.maximum());
                Built::Domain(match collection.kind() {
                    CollectionKind::Sequence => Domain::Sequence {
                        collection,
                        element,
                        min,
                        max,
                    },
                    CollectionKind::Set | CollectionKind::Bag => Domain::Combinations {
                        repeat: collection.kind() == CollectionKind::Bag,
                        collection,
                        element,
                        min,
                        max,
                    },
                    CollectionKind::OrderedSet => Domain::Arrangements {
                        collection,
                        element,
                        min,
                        max,
                    },
                })
            }
            Building::Space => {
                Built::Domain(Domain::Space(Box::new(built_space(&mut first(kids)?)?)))
            }
            Building::Plain => Built::Space(Space::Plain(built_domain(&mut first(kids)?)?)),
            Building::Composite {
                declaration,
                optional,
            } => return self.composite(declaration, &optional, kids),
            Building::Union(members) => return self.union(members, kids),
        })
    }
}

impl Builder<'_> {
    fn composite(
        &mut self,
        declaration: &NodeKey,
        optional: &[bool],
        kids: &mut [Built],
    ) -> Result<Built, NoDomain> {
        self.visiting.pop();
        let fields = optional
            .iter()
            .zip(kids.iter_mut())
            .map(|(optional, kid)| Ok((*optional, built_space(kid)?)))
            .collect::<Result<Vec<_>, NoDomain>>()?;
        let order = self
            .orders
            .get(declaration)
            .filter(|order| order.len() == fields.len())
            .cloned()
            .unwrap_or_else(|| (0..fields.len()).collect());
        Ok(Built::Space(Space::Composite {
            declaration: declaration.clone(),
            fields,
            order,
        }))
    }

    fn union(
        &mut self,
        members: Vec<(UnionMember, usize)>,
        kids: &mut [Built],
    ) -> Result<Built, NoDomain> {
        self.visiting.pop();
        let mut kids = kids.iter_mut();
        let spaces = members
            .into_iter()
            .map(|(member, positions)| {
                let positions = kids
                    .by_ref()
                    .take(positions)
                    .map(built_space)
                    .collect::<Result<Vec<_>, NoDomain>>()?;
                Ok((member, positions))
            })
            .collect::<Result<Vec<_>, NoDomain>>()?;
        Ok(Built::Space(Space::Union(spaces)))
    }
}

/// What [`count`] counts: a domain or a space.
#[derive(Clone, Copy)]
enum Counted<'d> {
    Domain(&'d Domain),
    Space(&'d Space),
}

/// What an open [`Counted`] keeps until its children are counted.
enum Counting {
    /// The count of the one child.
    Same,
    /// An option: the payload's count plus the absent value.
    Option,
    /// A sequence of `min..=max` elements.
    Sequence { min: u64, max: u64 },
    /// A set or bag of `min..=max` elements.
    Combinations { min: u64, max: u64, repeat: bool },
    /// An ordered set of `min..=max` distinct elements.
    Arrangements { min: u64, max: u64 },
    /// A union: the number of positions of each member, in order.
    Union(Vec<usize>),
    /// A record or tuple: whether each field, in order, is optional.
    Composite(Vec<bool>),
}

/// Counts domains and spaces on the heap stack of [`fold`].
struct Counter<'c, 'd> {
    cache: &'c mut TextCache,
    counts: &'c mut Counts,
    counted: PhantomData<Counted<'d>>,
}

/// The count of each domain and space already counted, by [`Counted::key`].
type Counts = std::collections::HashMap<(bool, usize), u128>;

impl Counted<'_> {
    /// The identity of the counted node while it is borrowed: its kind and
    /// address (a plain space and its domain may share an address).
    fn key(self) -> (bool, usize) {
        match self {
            Self::Domain(domain) => (false, std::ptr::from_ref(domain).addr()),
            Self::Space(space) => (true, std::ptr::from_ref(space).addr()),
        }
    }
}

impl<'d> Fold for Counter<'_, 'd> {
    type Node = Counted<'d>;
    type Frame = ((bool, usize), Counting);
    type Out = u128;
    type Err = Infallible;

    fn enter(
        &mut self,
        counted: Counted<'d>,
        kids: &mut Kids<'_, '_, Counted<'d>>,
    ) -> Result<Entered<((bool, usize), Counting), u128>, Infallible> {
        let key = counted.key();
        if let Some(count) = self.counts.get(&key) {
            return Ok(Entered::Done(*count));
        }
        let counts = &mut *self.counts;
        let mut leaf = |count| {
            counts.insert(key, count);
            Ok(Entered::Done(count))
        };
        let open = |counting| Ok(Entered::Open((key, counting)));
        match counted {
            Counted::Domain(domain) => match domain {
                Domain::Boolean => leaf(2),
                Domain::SizeInteger { bits } => leaf((1_u128 << (u32::from(*bits) + 1)) - 1),
                Domain::Int { len, .. } => leaf(*len),
                Domain::Option { inner, .. } => {
                    kids.push(Counted::Domain(inner));
                    open(Counting::Option)
                }
                Domain::Reference(objects) => leaf(objects.len() as u128),
                Domain::ClockReference(references) => leaf(references.len() as u128),
                Domain::Listed(values) => leaf(values.len() as u128),
                Domain::Space(space) => {
                    kids.push(Counted::Space(space));
                    open(Counting::Same)
                }
                Domain::Sequence {
                    element, min, max, ..
                } => {
                    kids.push(Counted::Domain(element));
                    open(Counting::Sequence {
                        min: *min,
                        max: *max,
                    })
                }
                Domain::Combinations {
                    element,
                    min,
                    max,
                    repeat,
                    ..
                } => {
                    kids.push(Counted::Domain(element));
                    open(Counting::Combinations {
                        min: *min,
                        max: *max,
                        repeat: *repeat,
                    })
                }
                Domain::Arrangements {
                    element, min, max, ..
                } => {
                    kids.push(Counted::Domain(element));
                    open(Counting::Arrangements {
                        min: *min,
                        max: *max,
                    })
                }
                Domain::Text(text_type) => leaf(
                    text_domain_count(text_type, self.cache)
                        .and_then(|count| count.to_string().parse::<u128>().ok())
                        .unwrap_or(u128::MAX),
                ),
            },
            Counted::Space(space) => match space {
                Space::Plain(domain) => {
                    kids.push(Counted::Domain(domain));
                    open(Counting::Same)
                }
                Space::Enum(values) => leaf(values.len() as u128),
                Space::Union(members) => {
                    kids.extend(
                        members
                            .iter()
                            .flat_map(|(_, positions)| positions.iter().map(Counted::Space)),
                    );
                    open(Counting::Union(
                        members
                            .iter()
                            .map(|(_, positions)| positions.len())
                            .collect(),
                    ))
                }
                Space::Composite { fields, .. } => {
                    kids.extend(fields.iter().map(|(_, space)| Counted::Space(space)));
                    open(Counting::Composite(
                        fields.iter().map(|(optional, _)| *optional).collect(),
                    ))
                }
            },
        }
    }

    fn exit(
        &mut self,
        (key, counting): ((bool, usize), Counting),
        kids: &mut [u128],
    ) -> Result<u128, Infallible> {
        let first = kids.first().copied().unwrap_or(0);
        let count = match counting {
            Counting::Same => first,
            Counting::Option => first.saturating_add(1),
            Counting::Sequence { min, max } => (min..=max).fold(0u128, |total, length| {
                total.saturating_add(power(first, length))
            }),
            Counting::Combinations { min, max, repeat } => (min..=max)
                .fold(0u128, |total, count| {
                    total.saturating_add(combinations(first, u128::from(count), repeat))
                }),
            Counting::Arrangements { min, max } => (min..=max).fold(0u128, |total, length| {
                total.saturating_add(arrangements(first, u128::from(length)))
            }),
            Counting::Union(members) => {
                let mut kids = kids.iter();
                members.into_iter().fold(0u128, |total, positions| {
                    total.saturating_add(
                        kids.by_ref()
                            .take(positions)
                            .fold(1u128, |product, count| product.saturating_mul(*count)),
                    )
                })
            }
            Counting::Composite(optional) => {
                optional
                    .iter()
                    .zip(kids.iter())
                    .fold(1u128, |total, (optional, count)| {
                        total.saturating_mul(count.saturating_add(u128::from(*optional)))
                    })
            }
        };
        self.counts.insert(key, count);
        Ok(count)
    }
}

/// How many values `counted` holds, saturating at `u128::MAX`.
fn count(counted: Counted<'_>, cache: &mut TextCache) -> u128 {
    count_with(counted, cache, &mut Counts::new())
}

/// [`count`], reusing and extending `counts` while the counted nodes stay
/// borrowed, so counting a node and then each of its children is linear.
fn count_with(counted: Counted<'_>, cache: &mut TextCache, counts: &mut Counts) -> u128 {
    let Ok(count) = fold(
        &mut Counter {
            cache,
            counts,
            counted: PhantomData,
        },
        counted,
    );
    count
}

/// A domain or a space, and the index of the value [`unrank`] is asked for.
#[derive(Clone, Copy)]
enum Ranked<'d> {
    Domain(&'d Domain, u128),
    Space(&'d Space, u128),
}

/// What an open [`Ranked`] keeps until its children's values are built.
enum Ranking<'d> {
    /// The value of the one child.
    Same,
    /// A present option of this payload type.
    Option(&'d ValueType),
    /// A collection of this type, one child per element in order.
    Collection(&'d CollectionType),
    /// A union value of this member, one child per position in order.
    Union(&'d UnionMember),
    /// A record or tuple of this declaration; for each slot in slot order,
    /// whether it is present (and so has the next child).
    Composite {
        declaration: &'d NodeKey,
        present: Vec<bool>,
    },
}

/// A value past the end of a domain or space; the whole unranking is `None`.
struct PastEnd;

/// Unranks values of domains and spaces on the heap stack of [`fold`]. Every
/// failure is `None` for the whole value. The child indices of a node are
/// computed from the node's index and the children's counts alone, before
/// any child is unranked.
struct Unranker<'c, 'd> {
    cache: &'c mut TextCache,
    /// The counts of the nodes below the root, all borrowed for `'d`.
    counts: Counts,
    ranked: PhantomData<Ranked<'d>>,
}

impl<'d> Unranker<'_, 'd> {
    fn domain(
        &mut self,
        domain: &'d Domain,
        index: u128,
        kids: &mut Kids<'_, '_, Ranked<'d>>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        let leaf = |value: Option<Value>| value.map(Entered::Done).ok_or(PastEnd);
        let index_usize = || usize::try_from(index).map_err(|_| PastEnd);
        match domain {
            Domain::Boolean => leaf(match index {
                0 => Some(Value::Boolean(false)),
                1 => Some(Value::Boolean(true)),
                _ => None,
            }),
            Domain::SizeInteger { bits } => leaf(size_integer_nth(*bits, index)),
            Domain::Int { lower, len } => {
                if index >= *len {
                    return Err(PastEnd);
                }
                let offset = u64::try_from(index).map_err(|_| PastEnd)?;
                leaf(Some(Value::Integer(lower.add(&Integer::from(offset)))))
            }
            Domain::Option {
                payload_type,
                inner,
            } => match index.checked_sub(1) {
                None => leaf(Some(OptionValue::none(payload_type.clone()))),
                Some(payload) => {
                    kids.push(Ranked::Domain(inner, payload));
                    Ok(Entered::Open(Ranking::Option(payload_type)))
                }
            },
            Domain::Reference(objects) => {
                leaf(objects.get(index_usize()?).cloned().map(Value::Reference))
            }
            Domain::ClockReference(references) => leaf(
                references
                    .get(index_usize()?)
                    .cloned()
                    .map(Value::ClockReference),
            ),
            Domain::Listed(values) => leaf(values.get(index_usize()?).cloned()),
            Domain::Space(space) => {
                kids.push(Ranked::Space(space, index));
                Ok(Entered::Open(Ranking::Same))
            }
            Domain::Sequence {
                collection,
                element,
                min,
                max,
            } => {
                let base = count_with(Counted::Domain(element), self.cache, &mut self.counts);
                let mut remaining = index;
                for length in *min..=*max {
                    let count = power(base, length);
                    if remaining < count {
                        let mut digits = Vec::new();
                        for _ in 0..length {
                            digits.push(remaining % base);
                            remaining /= base;
                        }
                        digits.reverse();
                        kids.extend(
                            digits
                                .into_iter()
                                .map(|digit| Ranked::Domain(element, digit)),
                        );
                        return Ok(Entered::Open(Ranking::Collection(collection)));
                    }
                    remaining -= count;
                }
                Err(PastEnd)
            }
            Domain::Combinations {
                collection,
                element,
                min,
                max,
                repeat,
            } => {
                let base = count_with(Counted::Domain(element), self.cache, &mut self.counts);
                let mut remaining = index;
                for count in *min..=*max {
                    let count = u128::from(count);
                    let total = combinations(base, count, *repeat);
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Unrank the ascending index combination: each position
                    // takes the least index whose completions cover
                    // `remaining`.
                    let mut indices = Vec::new();
                    let mut least = 0u128;
                    for position in 0..count {
                        let left = count - position - 1;
                        let mut candidate = least;
                        loop {
                            if candidate >= base {
                                return Err(PastEnd);
                            }
                            let after = if *repeat { candidate } else { candidate + 1 };
                            let completions = combinations(base - after, left, *repeat);
                            if remaining < completions {
                                break;
                            }
                            remaining -= completions;
                            candidate += 1;
                        }
                        indices.push(candidate);
                        least = if *repeat { candidate } else { candidate + 1 };
                    }
                    kids.extend(
                        indices
                            .into_iter()
                            .map(|digit| Ranked::Domain(element, digit)),
                    );
                    return Ok(Entered::Open(Ranking::Collection(collection)));
                }
                Err(PastEnd)
            }
            Domain::Arrangements {
                collection,
                element,
                min,
                max,
            } => {
                let base = count_with(Counted::Domain(element), self.cache, &mut self.counts);
                let mut remaining = index;
                for length in *min..=*max {
                    let length = u128::from(length);
                    let total = arrangements(base, length);
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Each position takes the least unused element whose
                    // completions cover `remaining`.
                    let mut used: Vec<u128> = Vec::new();
                    for position in 0..length {
                        let block = arrangements(base - position - 1, length - position - 1);
                        // The `rank`-th unused index, counting past the
                        // used ones (kept ascending).
                        let mut digit = remaining / block;
                        remaining %= block;
                        for taken in &used {
                            if *taken <= digit {
                                digit += 1;
                            }
                        }
                        used.push(digit);
                        used.sort_unstable();
                        kids.push(Ranked::Domain(element, digit));
                    }
                    return Ok(Entered::Open(Ranking::Collection(collection)));
                }
                Err(PastEnd)
            }
            Domain::Text(text_type) => {
                let index = Integer::from_str(&index.to_string()).map_err(|_| PastEnd)?;
                leaf(
                    text_unrank(text_type, &index, self.cache)
                        .and_then(|text| admitted_text_value(text_type, &text)),
                )
            }
        }
    }

    fn space(
        &mut self,
        space: &'d Space,
        index: u128,
        kids: &mut Kids<'_, '_, Ranked<'d>>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        match space {
            Space::Plain(domain) => {
                kids.push(Ranked::Domain(domain, index));
                Ok(Entered::Open(Ranking::Same))
            }
            Space::Enum(values) => usize::try_from(index)
                .ok()
                .and_then(|index| values.get(index))
                .cloned()
                .map(Entered::Done)
                .ok_or(PastEnd),
            Space::Union(members) => {
                let mut remaining = index;
                for (member, positions) in members {
                    let counts: Vec<u128> = positions
                        .iter()
                        .map(|space| {
                            count_with(Counted::Space(space), self.cache, &mut self.counts)
                        })
                        .collect();
                    let total = counts
                        .iter()
                        .fold(1u128, |product, count| product.saturating_mul(*count));
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    let digits = product_digits(remaining, counts.into_iter()).ok_or(PastEnd)?;
                    kids.extend(
                        positions
                            .iter()
                            .zip(digits)
                            .map(|(space, digit)| Ranked::Space(space, digit)),
                    );
                    return Ok(Entered::Open(Ranking::Union(member)));
                }
                Err(PastEnd)
            }
            Space::Composite {
                declaration,
                fields,
                order,
            } => {
                if index >= count_with(Counted::Space(space), self.cache, &mut self.counts) {
                    return Err(PastEnd);
                }
                let mut remaining = index;
                // Per slot: `None` unset, `Some(None)` absent,
                // `Some(Some((space, index)))` present.
                let mut slots: Vec<Option<Option<(&'d Space, u128)>>> = vec![None; fields.len()];
                for slot in order.iter().rev() {
                    let (optional, space) = fields.get(*slot).ok_or(PastEnd)?;
                    let radix = count_with(Counted::Space(space), self.cache, &mut self.counts)
                        .saturating_add(u128::from(*optional));
                    let digit = remaining.checked_rem(radix).ok_or(PastEnd)?;
                    remaining = remaining.checked_div(radix).ok_or(PastEnd)?;
                    *slots.get_mut(*slot).ok_or(PastEnd)? =
                        Some(match (optional, digit.checked_sub(1)) {
                            (true, None) => None,
                            (true, Some(inner)) => Some((space, inner)),
                            (false, _) => Some((space, digit)),
                        });
                }
                let slots = slots
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .ok_or(PastEnd)?;
                let present = slots.iter().map(Option::is_some).collect();
                kids.extend(
                    slots
                        .into_iter()
                        .flatten()
                        .map(|(space, index)| Ranked::Space(space, index)),
                );
                Ok(Entered::Open(Ranking::Composite {
                    declaration,
                    present,
                }))
            }
        }
    }
}

impl<'d> Fold for Unranker<'_, 'd> {
    type Node = Ranked<'d>;
    type Frame = Ranking<'d>;
    type Out = Value;
    type Err = PastEnd;

    fn enter(
        &mut self,
        ranked: Ranked<'d>,
        kids: &mut Kids<'_, '_, Ranked<'d>>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        match ranked {
            Ranked::Domain(domain, index) => self.domain(domain, index, kids),
            Ranked::Space(space, index) => self.space(space, index, kids),
        }
    }

    fn exit(&mut self, ranking: Ranking<'d>, kids: &mut [Value]) -> Result<Value, PastEnd> {
        let mut values = kids
            .iter_mut()
            .map(|kid| std::mem::replace(kid, Value::Boolean(false)));
        Ok(match ranking {
            Ranking::Same => values.next().ok_or(PastEnd)?,
            Ranking::Option(payload_type) => OptionValue::from_admitted(
                payload_type.clone(),
                Some(values.next().ok_or(PastEnd)?),
            ),
            Ranking::Collection(collection) => from_admitted(collection.clone(), values.collect()),
            Ranking::Union(member) => UnionValue::from_admitted(member.clone(), values.collect()),
            Ranking::Composite {
                declaration,
                present,
            } => {
                let slots = present
                    .into_iter()
                    .map(|present| {
                        if present {
                            values.next().map(FieldValue::Present).ok_or(PastEnd)
                        } else {
                            Ok(FieldValue::Absent)
                        }
                    })
                    .collect::<Result<Vec<_>, PastEnd>>()?;
                from_admitted_slots(declaration.clone(), slots.into_boxed_slice())
            }
        })
    }
}

/// The value at the index `ranked` names; `None` past the end.
fn unrank(ranked: Ranked<'_>, cache: &mut TextCache) -> Option<Value> {
    fold(
        &mut Unranker {
            cache,
            counts: Counts::new(),
            ranked: PhantomData,
        },
        ranked,
    )
    .ok()
}

/// Whether `value_type` has a finite FR-120 value domain ([`Domain::of`]).
pub(crate) fn finite(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    Domain::of(value_type, &[], types, &RecordOrders::new()).is_some()
}

/// Whether [`composite_values`] and [`Domain`] together enumerate `value_type`:
/// a type FR-120 enumerates, or an enum, record, tuple or union of finite
/// fields (ADR-027 ST-11: the records of a template's attempt type).
pub(crate) fn enumerable_in(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    match value_type {
        ValueType::Composite(_) | ValueType::Enum(_) => {
            Space::of(value_type, &[], types, &RecordOrders::new()).is_some()
        }
        other => enumerable(other),
    }
}

/// The child-index paths (the classifier's: record field, tuple position,
/// flattened union payload position, each from 0) of the leaves of
/// `value_type` this module cannot enumerate; the type's own path when no
/// leaf is to blame.
pub(crate) fn unenumerable_paths(value_type: &ValueType, types: &TypeEnvironment) -> Vec<Vec<u32>> {
    let mut paths = UnenumerablePaths {
        types,
        path: Vec::new(),
        visiting: OpenDeclarations::default(),
        found: Vec::new(),
    };
    let Ok(()) = fold(&mut paths, (value_type, None));
    let mut found = paths.found;
    if found.is_empty() && !enumerable_in(value_type, types) {
        found.push(Vec::new());
    }
    found
}

/// The pre-order walk of [`unenumerable_paths`] on the heap stack of
/// [`fold`]: a node is a member type and its child index in its composite
/// (none for the root); `path` and `visiting` hold the current path.
struct UnenumerablePaths<'t> {
    types: &'t TypeEnvironment,
    path: Vec<u32>,
    visiting: OpenDeclarations,
    found: Vec<Vec<u32>>,
}

impl UnenumerablePaths<'_> {
    /// Leave a node entered at child `index`.
    fn leave(&mut self, index: Option<u32>) {
        if index.is_some() {
            self.path.pop();
        }
    }
}

impl<'t> Fold for UnenumerablePaths<'t> {
    type Node = (&'t ValueType, Option<u32>);
    /// The child index the open composite was entered at.
    type Frame = Option<u32>;
    type Out = ();
    type Err = Infallible;

    fn enter(
        &mut self,
        (value_type, index): (&'t ValueType, Option<u32>),
        kids: &mut Kids<'_, '_, (&'t ValueType, Option<u32>)>,
    ) -> Result<Entered<Option<u32>, ()>, Infallible> {
        if let Some(index) = index {
            self.path.push(index);
        }
        match value_type {
            ValueType::Enum(_) => {}
            ValueType::Composite(declaration) => {
                if self.visiting.contains(declaration) {
                    self.leave(index);
                    return Ok(Entered::Done(()));
                }
                let Some(declared) = self.types.composite(declaration.clone()) else {
                    self.found.push(self.path.clone());
                    self.leave(index);
                    return Ok(Entered::Done(()));
                };
                let members: Vec<&ValueType> = match declared.shape() {
                    CompositeShape::Record(fields) => {
                        fields.iter().map(|field| field.value_type()).collect()
                    }
                    CompositeShape::Tuple(positions) => positions.iter().collect(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .flat_map(UnionMemberDeclaration::positions)
                        .collect(),
                };
                self.visiting.push(declaration.clone());
                for (at, member) in members.into_iter().enumerate() {
                    let Ok(at) = u32::try_from(at) else {
                        break;
                    };
                    kids.push((member, Some(at)));
                }
                return Ok(Entered::Open(index));
            }
            other => {
                if Domain::of(other, &[], self.types, &RecordOrders::new()).is_none() {
                    self.found.push(self.path.clone());
                }
            }
        }
        self.leave(index);
        Ok(Entered::Done(()))
    }

    fn exit(&mut self, index: Option<u32>, _: &mut [()]) -> Result<(), Infallible> {
        self.visiting.pop();
        self.leave(index);
        Ok(())
    }
}

/// Every value of the composite type `value_type`, in index order; `charge`
/// is called once per value. `None` when the type has no finite space.
#[cfg(test)]
pub(super) fn composite_values<E>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    composite_values_with_clock_references(value_type, objects, &[], types, orders, charge)
}

pub(super) fn composite_values_with_clock_references<E>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    mut charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    let Some(space) =
        Space::of_with_clock_references(value_type, objects, clock_references, types, orders)
    else {
        return Ok(None);
    };
    let mut values = Vec::new();
    let mut index = 0u128;
    while let Some(value) = space.nth(index) {
        charge()?;
        values.push(value);
        index = index.saturating_add(1);
    }
    Ok(Some(values))
}

/// A product's component indices, the last component moving fastest.
fn product_digits(
    mut index: u128,
    radices: impl DoubleEndedIterator<Item = u128>,
) -> Option<Vec<u128>> {
    let mut digits = Vec::new();
    for radix in radices.rev() {
        digits.push(index.checked_rem(radix)?);
        index = index.checked_div(radix)?;
    }
    if index != 0 {
        return None;
    }
    digits.reverse();
    Some(digits)
}

/// The finite domain of one declared type over a set of objects, in
/// FR-120's order: `false` then `true`; the integers ascending; absent then
/// each payload; the objects in the order given; sequences by length then
/// by element index, the first element most significant.
pub(super) enum Domain {
    Boolean,
    /// An unbounded integer type restricted to FR-190's size-ordered `S_b`.
    SizeInteger {
        bits: u8,
    },
    Int {
        lower: Integer,
        len: u128,
    },
    Option {
        payload_type: ValueType,
        inner: Box<Domain>,
    },
    Reference(Vec<ObjectReference>),
    ClockReference(Vec<ClockPlaceReference>),
    Sequence {
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
    },
    /// A `Set` (`repeat` false) or a `Bag` (`repeat` true) with a declared
    /// maximum (FR-120-AC-26): its values by element count, then each
    /// count's combinations of ascending element indices, the smallest
    /// element most significant.
    Combinations {
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
        repeat: bool,
    },
    /// An `OrderedSet` with a declared maximum (FR-120-AC-28): its values by
    /// length, then each length's sequences of distinct elements in
    /// lexicographic element order, the first element most significant.
    Arrangements {
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
    },
    /// A bounded FR-141 text domain in FR-804 retained-value order.
    Text(TextType),
    /// A random parameter's support, in declared order (FR-187, ADR-024
    /// PM-1): its finite domain whatever its declared type.
    Listed(Vec<Value>),
    /// An enum, or a record or tuple of finite components.
    Space(Box<Space>),
}

impl Drop for Domain {
    /// Drops the nested domains and spaces from a heap stack, so a domain of
    /// any depth drops on a small fixed native stack.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, take_domain_children);
    }
}

impl Domain {
    /// The domain of `value_type`, where a `Reference<T>` ranges over the
    /// members of `objects` whose most-specific type conforms to `T`.
    /// `None` when `value_type` is not [`enumerable`].
    pub(super) fn of(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders)
    }

    pub(super) fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let mut builder = Builder::new(objects, clock_references, types, orders);
        match fold(&mut builder, Want::Domain(value_type)).ok()? {
            Built::Domain(domain) => Some(domain),
            Built::Space(_) => None,
        }
    }

    /// The domain of `value_type` under FR-190's size bound for an otherwise
    /// unbounded integer. Other unbounded carriers remain unavailable until
    /// their canonical size measures are implemented.
    pub(super) fn of_bounded(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
    ) -> Option<Self> {
        Self::of_bounded_with_clock_references(
            value_type,
            objects,
            &[],
            types,
            orders,
            max_value_bits,
        )
    }

    pub(super) fn of_bounded_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
    ) -> Option<Self> {
        match value_type {
            ValueType::Integer => Some(Self::SizeInteger {
                bits: max_value_bits?,
            }),
            _ => {
                Self::of_with_clock_references(value_type, objects, clock_references, types, orders)
            }
        }
    }

    /// How many values a `Map<K, V>[min, max]` of FR-120 holds without
    /// enumerating them, saturating at `u128::MAX`: a map is a set of
    /// distinct keys each with a value, so with `|K|` keys and `|V|` values it
    /// holds the sum over entry counts `k` from `min` to `max` of
    /// C(`|K|`, `k`) * `|V|`^`k`. Its values order by entry count, then by
    /// keys ascending in `K`'s domain order, then by values in `V`'s. The
    /// value kernel has no map value, so the domain is counted and never
    /// materialized: [`Self::map_size`] is what a limit check reads.
    #[cfg(test)]
    pub(super) fn map_size(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<u128> {
        Self::map_size_with_clock_references(value_type, objects, &[], types, orders)
    }

    /// [`Self::map_size`] over `clock_references` as well. A map nested as
    /// the value type of a map is counted in one loop down the chain of
    /// value types and then back up. A map key type never nests another
    /// type (`MapType::new` refuses one), so a key is counted as a domain.
    pub(super) fn map_size_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<u128> {
        let size = |member: &ValueType| {
            Self::of_with_clock_references(member, objects, clock_references, types, orders)
                .map(|domain| domain.len())
        };
        let ValueType::Map(map) = value_type else {
            return None;
        };
        let mut map: &MapType = map;
        // Per map from the outermost: its key count and its entry bound.
        let mut levels = Vec::new();
        let values = loop {
            let bound = map.bound()?;
            levels.push((size(map.key())?, bound.minimum(), bound.maximum()));
            match map.values() {
                ValueType::Map(inner) => map = inner,
                other => break size(other)?,
            }
        };
        Some(
            levels
                .into_iter()
                .rev()
                .fold(values, |values, (keys, min, max)| {
                    entries_size(keys, values, min, max)
                }),
        )
    }

    /// How many values the domain holds, saturating at `u128::MAX`.
    pub(super) fn len(&self) -> u128 {
        self.len_with_cache(&mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn len_with_cache(&self, cache: &mut TextCache) -> u128 {
        count(Counted::Domain(self), cache)
    }

    /// The value at `index`; `None` past the end.
    pub(super) fn nth(&self, index: u128) -> Option<Value> {
        self.nth_with_cache(index, &mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn nth_with_cache(&self, index: u128, cache: &mut TextCache) -> Option<Value> {
        unrank(Ranked::Domain(self, index), cache)
    }

    /// The exact number of values when this domain has a supported exact
    /// count. Text counts may exceed the machine integer used by iteration.

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn exact_len_with_cache(&self, cache: &mut TextCache) -> Option<Integer> {
        match self {
            Self::Text(text_type) => text_domain_count(text_type, cache),
            _ => Integer::from_str(&self.len_with_cache(cache).to_string()).ok(),
        }
    }

    /// The value at an exact integer index, including Text domains wider than
    /// the machine index used by finite graph enumeration.

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn nth_exact_with_cache(
        &self,
        index: &Integer,
        cache: &mut TextCache,
    ) -> Option<Value> {
        match self {
            Self::Text(text_type) => text_unrank(text_type, index, cache)
                .and_then(|text| admitted_text_value(text_type, &text)),
            _ => self.nth_with_cache(index.to_string().parse().ok()?, cache),
        }
    }

    /// The zero-based FR-120/FR-190 domain index of `value`.
    pub(super) fn index_of(&self, value: &Value) -> Option<u128> {
        self.index_of_with_cache(value, &mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn index_of_with_cache(&self, value: &Value, cache: &mut TextCache) -> Option<u128> {
        match (self, value) {
            (Self::Boolean, Value::Boolean(false)) => Some(0),
            (Self::Boolean, Value::Boolean(true)) => Some(1),
            (Self::Int { lower, len }, Value::Integer(value)) => {
                let offset = value.sub(lower).to_string().parse::<u128>().ok()?;
                (offset < *len).then_some(offset)
            }
            (Self::SizeInteger { bits }, Value::Integer(value)) => {
                if value.is_zero() {
                    return Some(0);
                }
                let magnitude = value.abs().to_u64()? as u128;
                let level = u8::try_from(u128::BITS - magnitude.leading_zeros()).ok()?;
                if level > *bits {
                    return None;
                }
                let start = (1_u128.checked_shl(u32::from(level))?).checked_sub(1)?;
                let half = 1_u128.checked_shl(u32::from(level - 1))?;
                let offset = if value.is_negative() {
                    (half.checked_mul(2)?.checked_sub(1)?).checked_sub(magnitude)?
                } else {
                    half.checked_add(magnitude.checked_sub(half)?)?
                };
                start.checked_add(offset)
            }
            _ => {
                let mut index = 0_u128;
                while let Some(candidate) = self.nth_with_cache(index, cache) {
                    if super::probabilistic::same_value(&candidate, value) {
                        return Some(index);
                    }
                    index = index.checked_add(1)?;
                }
                None
            }
        }
    }
}

/// `Integer` at the zero-based index in FR-190's size order.
fn text_domain_count(text_type: &TextType, cache: &mut TextCache) -> Option<Integer> {
    let min = text_type.min();
    let max = text_type.max();
    let profile = text_type.profile();
    match profile {
        filament_exact::TextProfile::UnicodeScalars => {
            let alphabet = Integer::from(1_112_064_u64);
            Some((min..=max).fold(Integer::zero(), |total, length| {
                total.add(&alphabet.pow(&Integer::from(length)))
            }))
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let max = usize::try_from(max).ok()?;
            let mut weights = Vec::with_capacity(max.saturating_add(1));
            for length in 0..=max {
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                total = total.add(&Integer::from(alphabet).mul(&weights[previous]));
                            }
                        }
                        total
                    }
                };
                weights.push(count);
            }
            let mut total = Integer::zero();
            for length in usize::try_from(min).ok()?..=max {
                total = total.add(weights.get(length)?);
            }
            Some(total)
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let table = nfd_suffix_counts(cache, profile, max)?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            Some((first..=last).fold(Integer::zero(), |total, length| {
                total.add(&table[length][0])
            }))
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table = composed_suffix_counts(cache, profile, max)?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            Some((first..=last).fold(Integer::zero(), |total, length| {
                total.add(&table[length][0][0])
            }))
        }
    }
}

fn text_unrank(text_type: &TextType, index: &Integer, cache: &mut TextCache) -> Option<String> {
    if index.is_negative() {
        return None;
    }
    if index.is_zero() {
        if text_type.min() == 0 {
            return Some(String::new());
        }
        let count = usize::try_from(text_type.min()).ok()?;
        return Some(std::iter::repeat_n('\0', count).collect());
    }
    if *index >= text_domain_count(text_type, cache)? {
        return None;
    }
    match text_type.profile() {
        filament_exact::TextProfile::UnicodeScalars => {
            let mut prefix = String::new();
            let mut remaining = index.clone();
            loop {
                let length = u64::try_from(prefix.chars().count()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = remaining.sub(&Integer::one());
                }
                let child_count = unicode_prefix_count(length.checked_add(1)?, text_type)?;
                let alphabet = Integer::from(1_112_064_u64);
                let scalar_index = remaining
                    .div_mod_floor(filament_exact::NonZeroInteger::try_from(&child_count).ok()?);
                let scalar_rank = u32::try_from(scalar_index.0.to_u64()?).ok()?;
                if scalar_rank >= 1_112_064 {
                    return None;
                }
                let _ = alphabet;
                remaining = scalar_index.1;
                prefix.push(scalar_from_rank(scalar_rank)?);
            }
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let mut prefix = String::new();
            let mut remaining = index.clone();
            let mut weights = Vec::new();
            let max = usize::try_from(text_type.max()).ok()?;
            for length in 0..=max {
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                total = total.add(&Integer::from(alphabet).mul(&weights[previous]));
                            }
                        }
                        total
                    }
                };
                weights.push(count);
            }
            loop {
                let byte_length = u64::try_from(prefix.len()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&byte_length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = remaining.sub(&Integer::one());
                }
                let mut found = None;
                for (width, start, end) in [
                    (1_usize, 0_u32, 0x7f_u32),
                    (2, 0x80, 0x7ff),
                    (3, 0x800, 0xffff),
                    (4, 0x10000, 0x10ffff),
                ] {
                    let Some(next_bytes) = prefix.len().checked_add(width) else {
                        continue;
                    };
                    let mut child_count = Integer::zero();
                    for length in usize::try_from(text_type.min()).ok()?.max(next_bytes)..=max {
                        let left = length.checked_sub(next_bytes)?;
                        child_count = child_count.add(weights.get(left)?);
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    let width_count = if width == 3 {
                        u64::from(0xd7ff - start + 1) + u64::from(end - 0xe000 + 1)
                    } else {
                        u64::from(end - start + 1)
                    };
                    let group_count = child_count.mul(&Integer::from(width_count));
                    if remaining >= group_count {
                        remaining = remaining.sub(&group_count);
                        continue;
                    }
                    let (rank, suffix) = remaining.div_mod_floor(
                        filament_exact::NonZeroInteger::try_from(&child_count).ok()?,
                    );
                    let rank = u32::try_from(rank.to_u64()?).ok()?;
                    let surrogate_gap = 0xd800 - start;
                    let scalar = if width == 3 && rank >= surrogate_gap {
                        0xe000 + (rank - surrogate_gap)
                    } else {
                        start + rank
                    };
                    found = Some((scalar_from_rank_or_scalar(scalar)?, suffix));
                    break;
                }
                let (character, suffix) = found?;
                prefix.push(character);
                remaining = suffix;
            }
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let mut prefix = String::new();
            let mut remaining = index.clone();
            let max = usize::try_from(text_type.max()).ok()?;
            let table = nfd_suffix_counts(cache, text_type.profile(), text_type.max())?;
            let alphabet = normalized_scalar_alphabet(cache, text_type.profile())?;
            let mut last_ccc = 0_u8;
            loop {
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = remaining.sub(&Integer::one());
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc) in alphabet.iter() {
                    if *ccc != 0 && last_ccc > *ccc {
                        continue;
                    }
                    let new_length = length.checked_add(1)?;
                    let first = usize::try_from(text_type.min()).ok()?.max(new_length);
                    let child_count = (first..=max).fold(Integer::zero(), |total, target| {
                        total.add(&table[target - new_length][usize::from(*ccc)])
                    });
                    if child_count.is_zero() {
                        continue;
                    }
                    if remaining < child_count {
                        selected = Some((*character, *ccc));
                        break;
                    }
                    remaining = remaining.sub(&child_count);
                }
                let (character, ccc) = selected?;
                prefix.push(character);
                last_ccc = ccc;
            }
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table = composed_suffix_counts(cache, text_type.profile(), text_type.max())?;
            let alphabet = composed_scalar_alphabet(cache, text_type.profile())?;
            let mut prefix = String::new();
            let mut remaining = index.clone();
            let mut starter = 0_usize;
            let mut last_ccc = 0_u8;
            let max = usize::try_from(text_type.max()).ok()?;
            loop {
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = remaining.sub(&Integer::one());
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc, next_starter) in &alphabet.alphabet {
                    if *ccc != 0 && last_ccc > *ccc {
                        continue;
                    }
                    if (last_ccc == 0 || last_ccc < *ccc)
                        && composed_pair_exists(&alphabet, starter, *character)
                    {
                        continue;
                    }
                    let new_length = length.checked_add(1)?;
                    let first = usize::try_from(text_type.min()).ok()?.max(new_length);
                    let ccc_index = alphabet.ccc_indexes[usize::from(*ccc)];
                    let child_count = (first..=max).fold(Integer::zero(), |total, target| {
                        total.add(&table[target - new_length][*next_starter][ccc_index])
                    });
                    if child_count.is_zero() {
                        continue;
                    }
                    if remaining < child_count {
                        selected = Some((*character, *ccc, *next_starter));
                        break;
                    }
                    remaining = remaining.sub(&child_count);
                }
                let (character, ccc, next_starter) = selected?;
                prefix.push(character);
                if ccc == 0 {
                    starter = next_starter;
                }
                last_ccc = ccc;
            }
        }
    }
}

fn unicode_prefix_count(prefix_length: u64, text_type: &TextType) -> Option<Integer> {
    if prefix_length > text_type.max() {
        return Some(Integer::zero());
    }
    let alphabet = Integer::from(1_112_064_u64);
    let first = prefix_length.max(text_type.min());
    Some(
        (first..=text_type.max()).fold(Integer::zero(), |total, length| {
            total.add(&alphabet.pow(&Integer::from(length - prefix_length)))
        }),
    )
}

fn scalar_from_rank(rank: u32) -> Option<char> {
    let scalar = if rank < 0xd800 {
        rank
    } else {
        rank.checked_add(0x800)?
    };
    char::from_u32(scalar)
}

fn scalar_from_rank_or_scalar(scalar: u32) -> Option<char> {
    char::from_u32(scalar)
}

fn is_normalized(profile: filament_exact::TextProfile, text: &str) -> bool {
    let Some(form) = profile.normalization() else {
        return true;
    };
    form.apply(text).eq(text.chars())
}

type DecomposedCounts = Vec<Vec<Integer>>;
/// Each normalized scalar of a text profile's alphabet with its encoded length.
type NormalizedAlphabet = Vec<(char, u8)>;
type ComposedCounts = Vec<Vec<Vec<Integer>>>;

#[derive(Default)]
pub(super) struct TextCache {
    normalized: [Option<Arc<NormalizedAlphabet>>; 2],
    decomposed_counts: [BTreeMap<usize, Arc<DecomposedCounts>>; 2],
    composed_tables: [Option<Arc<ComposedTextTables>>; 2],
    composed_counts: [BTreeMap<usize, Arc<ComposedCounts>>; 2],
}

fn normalized_scalar_alphabet(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
) -> Option<Arc<NormalizedAlphabet>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfd => 0,
        filament_exact::TextProfile::Nfkd => 1,
        _ => return None,
    };
    Some(Arc::clone(cache.normalized[slot].get_or_insert_with(
        || {
            Arc::new(
                (0..1_112_064_u32)
                    .filter_map(|rank| {
                        let character = scalar_from_rank(rank)?;
                        is_normalized(profile, &character.to_string()).then_some((
                            character,
                            unicode_normalization::char::canonical_combining_class(character),
                        ))
                    })
                    .collect(),
            )
        },
    )))
}

fn nfd_suffix_counts(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    max: u64,
) -> Option<Arc<DecomposedCounts>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfd => 0,
        filament_exact::TextProfile::Nfkd => 1,
        _ => return None,
    };
    let max = usize::try_from(max).ok()?;
    if let Some(counts) = cache.decomposed_counts[slot].get(&max) {
        return Some(Arc::clone(counts));
    }
    let alphabet = normalized_scalar_alphabet(cache, profile)?;
    let mut by_ccc = [0_u64; 256];
    for (_, ccc) in alphabet.iter() {
        by_ccc[usize::from(*ccc)] = by_ccc[usize::from(*ccc)].saturating_add(1);
    }
    let mut counts = vec![vec![Integer::zero(); 256]; max.saturating_add(1)];
    counts[0].fill(Integer::one());
    for remaining in 1..=max {
        for previous in 0..=u8::MAX {
            let mut total = Integer::from(by_ccc[0]).mul(&counts[remaining - 1][0]);
            for ccc in 1..=u8::MAX {
                if previous <= ccc {
                    total = total.add(
                        &Integer::from(by_ccc[usize::from(ccc)])
                            .mul(&counts[remaining - 1][usize::from(ccc)]),
                    );
                }
            }
            counts[remaining][usize::from(previous)] = total;
        }
    }
    let counts = Arc::new(counts);
    cache.decomposed_counts[slot].insert(max, Arc::clone(&counts));
    Some(counts)
}

struct ComposedTextTables {
    alphabet: Vec<(char, u8, usize)>,
    starters: Vec<char>,
    compositions: BTreeMap<char, Vec<char>>,
    by_ccc: [u64; 256],
    ccc_values: Vec<u8>,
    ccc_indexes: [usize; 256],
    by_starter: Vec<u64>,
}

fn composed_scalar_alphabet(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
) -> Option<Arc<ComposedTextTables>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfc => 0,
        filament_exact::TextProfile::Nfkc => 1,
        _ => return None,
    };
    Some(Arc::clone(cache.composed_tables[slot].get_or_insert_with(
        || {
            use unicode_normalization::char::{
                canonical_combining_class, compose, decompose_canonical,
            };

            let alphabet: Vec<(char, u8)> = (0..1_112_064_u32)
                .filter_map(|rank| {
                    let character = scalar_from_rank(rank)?;
                    is_normalized(profile, &character.to_string())
                        .then_some((character, canonical_combining_class(character)))
                })
                .collect();
            let members: std::collections::BTreeSet<char> =
                alphabet.iter().map(|(character, _)| *character).collect();
            let mut compositions = BTreeMap::<char, Vec<char>>::new();
            for (output, _) in &alphabet {
                let mut decomposition = Vec::new();
                decompose_canonical(*output, |character| decomposition.push(character));
                let Some(mut starter) = decomposition.first().copied() else {
                    continue;
                };
                for character in decomposition.into_iter().skip(1) {
                    if let Some(composed) = compose(starter, character) {
                        if members.contains(&character) {
                            compositions.entry(starter).or_default().push(character);
                        }
                        starter = composed;
                    } else if canonical_combining_class(character) == 0 {
                        starter = character;
                    }
                }
            }
            for candidates in compositions.values_mut() {
                candidates.sort_unstable();
                candidates.dedup();
            }
            compositions.retain(|_, candidates| !candidates.is_empty());
            let starters: Vec<char> = compositions.keys().copied().collect();
            let state_of = |character: char| {
                starters
                    .binary_search(&character)
                    .map_or(0, |index| index + 1)
            };
            let mut by_ccc = [0_u64; 256];
            let mut by_starter = vec![0_u64; starters.len() + 1];
            let alphabet = alphabet
                .into_iter()
                .map(|(character, ccc)| {
                    by_ccc[usize::from(ccc)] = by_ccc[usize::from(ccc)].saturating_add(1);
                    let next_starter = if ccc == 0 { state_of(character) } else { 0 };
                    if ccc == 0 {
                        by_starter[next_starter] = by_starter[next_starter].saturating_add(1);
                    }
                    (character, ccc, next_starter)
                })
                .collect();
            let ccc_values: Vec<u8> = (0..=u8::MAX)
                .filter(|ccc| by_ccc[usize::from(*ccc)] > 0)
                .collect();
            let mut ccc_indexes = [0_usize; 256];
            for (index, ccc) in ccc_values.iter().copied().enumerate() {
                ccc_indexes[usize::from(ccc)] = index;
            }
            Arc::new(ComposedTextTables {
                alphabet,
                starters,
                compositions,
                by_ccc,
                ccc_values,
                ccc_indexes,
                by_starter,
            })
        },
    )))
}

fn composed_pair_exists(tables: &ComposedTextTables, starter: usize, following: char) -> bool {
    starter > 0
        && tables
            .starters
            .get(starter - 1)
            .and_then(|starter| tables.compositions.get(starter))
            .is_some_and(|candidates| candidates.binary_search(&following).is_ok())
}

fn composed_suffix_counts(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    max: u64,
) -> Option<Arc<ComposedCounts>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfc => 0,
        filament_exact::TextProfile::Nfkc => 1,
        _ => return None,
    };
    let max = usize::try_from(max).ok()?;
    if let Some(counts) = cache.composed_counts[slot].get(&max) {
        return Some(Arc::clone(counts));
    }
    let tables = composed_scalar_alphabet(cache, profile)?;
    let states = tables.starters.len() + 1;
    let mut counts =
        vec![vec![vec![Integer::zero(); tables.ccc_values.len()]; states]; max.saturating_add(1)];
    for starter in &mut counts[0] {
        starter.fill(Integer::one());
    }
    for remaining in 1..=max {
        let mut zero_total = Integer::zero();
        for (next_starter, amount) in tables.by_starter.iter().enumerate() {
            zero_total = zero_total
                .add(&Integer::from(*amount).mul(&counts[remaining - 1][next_starter][0]));
        }
        for starter in 0..states {
            for (previous_index, previous_ccc) in tables.ccc_values.iter().copied().enumerate() {
                let mut total = zero_total.clone();
                if previous_ccc == 0 && starter > 0 {
                    let character = tables.starters[starter - 1];
                    if let Some(composing) = tables.compositions.get(&character) {
                        for following in composing {
                            if unicode_normalization::char::canonical_combining_class(*following)
                                == 0
                            {
                                let following_starter = tables
                                    .starters
                                    .binary_search(following)
                                    .map_or(0, |index| index + 1);
                                let ccc_zero = tables.ccc_indexes[0];
                                total =
                                    total.sub(&counts[remaining - 1][following_starter][ccc_zero]);
                            }
                        }
                    }
                }
                for ccc in tables.ccc_values.iter().copied().filter(|ccc| *ccc > 0) {
                    if previous_ccc > ccc || tables.by_ccc[usize::from(ccc)] == 0 {
                        continue;
                    }
                    let mut allowed = tables.by_ccc[usize::from(ccc)];
                    if previous_ccc < ccc && starter > 0 {
                        let character = tables.starters[starter - 1];
                        if let Some(composing) = tables.compositions.get(&character) {
                            let composed = composing
                                .iter()
                                .filter(|following| {
                                    unicode_normalization::char::canonical_combining_class(
                                        **following,
                                    ) == ccc
                                })
                                .count() as u64;
                            allowed = allowed.saturating_sub(composed);
                        }
                    }
                    total = total.add(&Integer::from(allowed).mul(
                        &counts[remaining - 1][starter][tables.ccc_indexes[usize::from(ccc)]],
                    ));
                }
                counts[remaining][starter][previous_index] = total;
            }
        }
    }
    let counts = Arc::new(counts);
    cache.composed_counts[slot].insert(max, Arc::clone(&counts));
    Some(counts)
}

pub(super) fn admitted_text_value(text_type: &TextType, text: &str) -> Option<Value> {
    use filament_exact::{admit_text, Meter, Outcome, TextPayload};
    let payload = TextPayload::from_utf8(text.as_bytes()).ok()?;
    let unlimited = filament_exact::ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
    };
    match admit_text(&payload, text_type, &mut Meter::new(unlimited)) {
        Outcome::Completed(value) => Some(Value::Text(value)),
        Outcome::Undefined(_) | Outcome::Refused(_) | Outcome::Incomplete(_) => None,
    }
}

fn size_integer_nth(bits: u8, index: u128) -> Option<Value> {
    if index == 0 {
        return Some(Value::Integer(Integer::from(0_i64)));
    }
    let level = u8::try_from(127_u32.checked_sub((index + 1).leading_zeros())?).ok()?;
    if level == 0 || level > bits {
        return None;
    }
    let start = (1_u128.checked_shl(u32::from(level))?).checked_sub(1)?;
    let offset = index.checked_sub(start)?;
    let half = 1_u128.checked_shl(u32::from(level - 1))?;
    let magnitude = if offset < half {
        (half.checked_mul(2)?).checked_sub(1)?.checked_sub(offset)?
    } else {
        half.checked_add(offset.checked_sub(half)?)?
    };
    let magnitude = Integer::from(u64::try_from(magnitude).ok()?);
    let value = if offset < half {
        magnitude.mul(&Integer::from(-1_i64))
    } else {
        magnitude
    };
    Some(Value::Integer(value))
}

/// The number of maps of `min` to `max` entries over `keys` possible keys and
/// `values` possible values: the sum over entry counts `k` of
/// C(`keys`, `k`) * `values`^`k`, saturating at `u128::MAX`. A map holds at
/// most one entry for each key, so the terms above `keys` are 0 and the sum
/// covers `min` to `min(max, keys)` only: a term outside the declared range
/// is never computed, so a binomial that overflows below `min` does not
/// saturate the sum. Each term is exact or saturates, and a saturated term
/// saturates the sum, so a declared bound as wide as `u64::MAX` costs no
/// more than the terms up to the first that no longer fits.
fn entries_size(keys: u128, values: u128, min: u64, max: u64) -> u128 {
    if values == 0 {
        // Only the empty map exists.
        return u128::from(min == 0);
    }
    let top = max.min(u64::try_from(keys).unwrap_or(u64::MAX));
    let mut total = 0u128;
    for count in min..=top {
        let term = combinations(keys, u128::from(count), false)
            .saturating_mul(values.saturating_pow(u32::try_from(count).unwrap_or(u32::MAX)));
        total = total.saturating_add(term);
        if total == u128::MAX {
            break;
        }
    }
    total
}

/// The number of `length`-element sequences of distinct values drawn from
/// `base` values, P(`base`, `length`), saturating at `u128::MAX`; 0 when
/// `length` exceeds `base`.
#[implements("FR-120-AC-28")]
#[inline(always)]
fn arrangements(base: u128, length: u128) -> u128 {
    if length > base {
        return 0;
    }
    let mut total = 1_u128;
    let mut step = 0_u128;
    let mut remaining = length;
    while remaining != 0 {
        let factor = base - step;
        total = arrangements_multiply_step(total, factor);
        if total == u128::MAX {
            return total;
        }
        step += 1;
        remaining -= 1;
    }
    total
}

/// One full-width saturating product in the arrangements recurrence.
#[implements("FR-120-AC-28")]
#[cfg_attr(kani, inline(never))]
fn arrangements_multiply_step(current: u128, factor: u128) -> u128 {
    let product = current.saturating_mul(factor);
    #[cfg(kani)]
    {
        // Verus proves this exact postcondition over all u128 inputs,
        // including overflow; keep the matching assumption at the real step.
        assert!(
            product == current.saturating_mul(factor)
                && match current.checked_mul(factor) {
                    Some(exact) => product == exact,
                    None => product == u128::MAX,
                }
        );
        kani::assume(
            product == current.saturating_mul(factor)
                && match current.checked_mul(factor) {
                    Some(exact) => product == exact,
                    None => product == u128::MAX,
                },
        );
    }
    product
}

/// The number of `count`-element subsets of `base` values, or of
/// `count`-element multisets when `repeat`, saturating at `u128::MAX`.
#[implements("FR-120-AC-26", "FR-120-AC-28")]
#[inline(always)]
fn combinations(base: u128, count: u128, repeat: bool) -> u128 {
    let pool = if repeat {
        if base == 0 {
            return u128::from(count == 0);
        }
        if base == 1 {
            return 1;
        }
        if base > u128::MAX - count {
            return u128::MAX;
        }
        let total = base + count;
        if total == 0 {
            return u128::from(count == 0);
        }
        total - 1
    } else {
        base
    };
    if count > pool {
        return 0;
    }
    let count = count.min(pool - count);
    if count <= 3 {
        return small_binomial(pool, count);
    }
    let mut total = 1u128;
    let mut step = 0_u128;
    let mut remaining = count;
    #[cfg_attr(kani, kani::loop_invariant(step <= count))]
    #[cfg_attr(
        kani,
        kani::loop_invariant(remaining == count - step)
    )]
    #[cfg_attr(kani, kani::loop_decreases(remaining))]
    while remaining != 0 {
        let mut numerator = pool - step;
        let mut denominator = step + 1;
        let common = greatest_common_divisor(numerator, denominator);
        if common == 0 {
            return u128::MAX;
        }
        numerator /= common;
        denominator /= common;

        let common = greatest_common_divisor(total, denominator);
        if common == 0 {
            return u128::MAX;
        }
        total /= common;
        denominator /= common;
        if denominator != 1 {
            return u128::MAX;
        }
        total = match total.checked_mul(numerator) {
            Some(product) => product,
            None => return u128::MAX,
        };
        step += 1;
        remaining -= 1;
    }
    total
}

#[inline(always)]
#[implements("FR-120-AC-26", "FR-120-AC-28")]
fn small_binomial(pool: u128, count: u128) -> u128 {
    if count > pool {
        return 0;
    }
    match count {
        0 => 1,
        1 => pool,
        2 => {
            let predecessor = pool - 1;
            if pool.is_multiple_of(2) {
                (pool / 2).saturating_mul(predecessor)
            } else {
                pool.saturating_mul(predecessor / 2)
            }
        }
        3 => {
            let factors = [pool, pool - 1, pool - 2];
            let (a, b, c) = if factors[0].is_multiple_of(2) {
                (factors[0] / 2, factors[1], factors[2])
            } else if factors[1].is_multiple_of(2) {
                (factors[0], factors[1] / 2, factors[2])
            } else {
                (factors[0], factors[1], factors[2] / 2)
            };
            let (a, b, c) = if a.is_multiple_of(3) {
                (a / 3, b, c)
            } else if b.is_multiple_of(3) {
                (a, b / 3, c)
            } else {
                (a, b, c / 3)
            };
            a.saturating_mul(b).saturating_mul(c)
        }
        _ => u128::MAX,
    }
}

#[inline(always)]
#[implements("FR-120-AC-26", "FR-120-AC-28")]
fn greatest_common_divisor(mut left: u128, mut right: u128) -> u128 {
    #[cfg_attr(kani, kani::loop_invariant(left > 0 || right > 0))]
    #[cfg_attr(kani, kani::loop_decreases(right))]
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

#[cfg(kani)]
mod proofs;

/// Every combination of digits `0..radix` for a list of radices, the last
/// digit moving fastest, produced one at a time. No radices is one empty
/// combination; a zero radix is none.
pub(super) struct Odometer {
    radices: Vec<u128>,
    digits: Vec<u128>,
    started: bool,
    exhausted: bool,
}

impl Odometer {
    /// An odometer over `radices`.
    pub(super) fn new(radices: Vec<u128>) -> Self {
        Self {
            digits: vec![0; radices.len()],
            radices,
            started: false,
            exhausted: false,
        }
    }

    /// The next combination, or `None` once every one has been produced.
    pub(super) fn next_digits(&mut self) -> Option<Vec<u128>> {
        if self.exhausted {
            return None;
        }
        if !self.started {
            self.started = true;
            if self.radices.contains(&0) {
                self.exhausted = true;
                return None;
            }
            return Some(self.digits.clone());
        }
        let mut position = self.digits.len();
        loop {
            let Some(previous) = position.checked_sub(1) else {
                self.exhausted = true;
                return None;
            };
            position = previous;
            self.digits[position] += 1;
            if self.digits[position] < self.radices[position] {
                return Some(self.digits.clone());
            }
            self.digits[position] = 0;
        }
    }
}

/// `base` to the `exponent`, saturating at `u128::MAX`.
fn power(base: u128, exponent: u64) -> u128 {
    (0..exponent).fold(1u128, |product, _| product.saturating_mul(base))
}

#[cfg(test)]
mod tests {
    use filament_exact::{CardinalityBound, IntegerInterval};
    use ix_trace_rs::trace;
    use unicode_normalization::UnicodeNormalization;

    use super::super::encode::{value_enc, Enc, Typing};
    use super::*;

    fn types() -> TypeEnvironment {
        TypeEnvironment::new([], []).expect("an empty environment admits")
    }

    /// `value`'s typed canonical form over the declarations `types`.
    fn typed(value: &Value, types: &TypeEnvironment) -> Enc {
        value_enc(value, Typing::with_variants(types, &[]))
    }

    fn int(lower: i64, upper: i64) -> ValueType {
        ValueType::Int(
            IntegerInterval::new(Integer::from(lower), Integer::from(upper)).expect("nonempty"),
        )
    }

    fn integer(value: &Value) -> String {
        match value {
            Value::Integer(integer) => integer.to_string(),
            other => panic!("expected an integer, got {other:?}"),
        }
    }

    /// A clock-reference domain holds exactly the supplied declared-place
    /// identities, never an owner object; ordinary object references still
    /// enumerate their actual owners.
    #[trace("TC-3084", "FR-106-AC-80")]
    #[test]
    fn clock_reference_domains_hold_exactly_the_supplied_place_identities() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        use fsl_semantics::model::intake::{admit_unit, package_input};
        use fsl_semantics::model::state::StateModel;

        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.model.complete/v1\";\n\
            profile t = \"filament.temporal.complete/v1\";\n\
            dimension Time; unit ms : Time = rational(1, 1); time Call dense unit ms;\n\
            object Call { q: Sequence<Clock>[0, 2]; x: Clock; }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "clock-reference-domain"),
            "clock-domain.native",
            source.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("forms build");
        let packages =
            package_input(std::iter::empty::<&[u8]>()).expect("source-only package input");
        let models = admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("model selections");
        let graph = fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "clock-reference-domain".to_owned(),
            unit,
            models,
            Vec::new(),
        )
        .expect("declarations assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("source clock model checks: {refusals:?}"));
        let [timed] = graph.timed_models() else {
            panic!("one checked timed model")
        };
        let templates: Vec<_> = timed.clocks().iter().zip(timed.place_nodes()).collect();
        let [(collection, _), (scalar, _)] = templates.as_slice() else {
            panic!("q and x templates")
        };
        assert_eq!(
            collection
                .slots()
                .map(|shape| shape.max)
                .collect::<Vec<_>>(),
            [Some(2)]
        );
        assert_eq!(scalar.slots().count(), 0);
        let model = StateModel::new(
            graph.model_inputs(),
            graph.scope().types(),
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("checked source model");
        let owner_type = model
            .type_key(collection.owner())
            .expect("declared owner type");
        let c1 = model
            .object_reference(owner_type, "c1")
            .expect("first owner");
        let c2 = model
            .object_reference(owner_type, "c2")
            .expect("second owner");
        let references = [c1.clone(), c2.clone()];
        let target = graph
            .scope()
            .types()
            .object_types()
            .find(|declaration| {
                fsl_semantics::model::clock_reference::is_clock_type(&declaration.key())
            })
            .expect("checked native clock reference target")
            .key();
        let value_type = ValueType::Reference(target);
        let owners_only = Domain::of_bounded_with_clock_references(
            &value_type,
            &references,
            &[],
            graph.scope().types(),
            &RecordOrders::new(),
            None,
        )
        .expect("a clock reference domain is finite");
        assert_eq!(
            owners_only.len(),
            0,
            "an owner object is never a clock-place identity"
        );
        let clock_places = ["place-a", "place-b"].map(|name| {
            let Value::ClockReference(fixture) =
                crate::test_clock_reference::clock_reference_of(name)
            else {
                panic!("a canonical clock-place fixture")
            };
            ClockPlaceReference::new(c1.universe().clone(), fixture.text())
                .expect("a supplied canonical clock-place identity")
        });
        let candidates = [c1.clone(), c2.clone()];
        let supplied = Domain::of_bounded_with_clock_references(
            &value_type,
            &candidates,
            &clock_places,
            graph.scope().types(),
            &RecordOrders::new(),
            None,
        )
        .expect("a clock reference domain is finite");
        assert_eq!(supplied.len(), 2);
        for (index, expected) in [(0, &clock_places[0]), (1, &clock_places[1])] {
            let Some(Value::Reference(actual)) = supplied.nth(index) else {
                panic!("a clock reference candidate");
            };
            assert_eq!(
                actual,
                super::clock_reference_as_object(expected).expect("place adapts")
            );
        }
        assert!(supplied.nth(2).is_none());
        let ordinary = Domain::of(
            &ValueType::Reference(collection.owner()),
            &references,
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("ordinary references remain enumerable");
        assert_eq!(ordinary.len(), 2);
        for (index, expected) in [(0, c1), (1, c2)] {
            let Some(Value::Reference(actual)) = ordinary.nth(index) else {
                panic!("the ordinary reference domain retains both real owners");
            };
            assert_eq!(actual, expected);
        }
        assert!(ordinary.nth(2).is_none());
    }

    /// A supplied clock identity enumerates through optional values, collections,
    /// records, tuples and union cases, and the domain size is exact.
    #[trace("TC-3084", "FR-106-AC-80")]
    #[test]
    fn clock_reference_domains_enumerate_through_nested_carriers() {
        use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};

        let target = filament_exact::EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("filament/native", "Clock"),
        );
        let clock = ValueType::Reference(target.clone());
        let place = ObjectReference::new(
            crate::test_ids::universe_id(b"clock-owner"),
            target.clone(),
            filament_exact::ObjectId::new("place-a").expect("place id"),
        );
        let Value::ClockReference(fixture) =
            crate::test_clock_reference::clock_reference_of("place-a")
        else {
            panic!("a canonical clock-place fixture")
        };
        let clock_place = ClockPlaceReference::new(place.universe().clone(), fixture.text())
            .expect("a supplied canonical clock-place identity");
        let expected_place = super::clock_reference_as_object(&clock_place).expect("place adapts");
        let record = crate::test_ids::node_key([21]);
        let tuple = crate::test_ids::node_key([22]);
        let union = crate::test_ids::node_key([23]);
        let types = TypeEnvironment::new(
            [
                CompositeDeclaration::new(
                    record.clone(),
                    "Record",
                    CompositeShape::Record(vec![
                        FieldDeclaration::new("clock", clock.clone(), Presence::Optional),
                        FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                    ]),
                ),
                CompositeDeclaration::new(
                    tuple.clone(),
                    "Tuple",
                    CompositeShape::Tuple(vec![ValueType::Boolean, clock.clone()]),
                ),
                CompositeDeclaration::new(
                    union.clone(),
                    "Choice",
                    CompositeShape::Union(vec![
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(union.clone(), "Flag").expect("case name"),
                            vec![ValueType::Boolean],
                        ),
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(union.clone(), "Clock").expect("case name"),
                            vec![clock.clone()],
                        ),
                    ]),
                ),
            ],
            [ObjectTypeDeclaration::new(
                target,
                "ClockReference",
                Vec::new(),
            )],
        )
        .expect("carrier declarations admit");
        let sequence = ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            clock.clone(),
            Some(CardinalityBound::new(0, 2).expect("bounded collection")),
        ));
        // One identity: a bare clock holds it, an option adds absence, a
        // sequence of at most two holds the empty and each repetition, a
        // record multiplies its optional clock (2) by its flag (2), a tuple
        // its flag by the clock, and a union sums its two cases.
        for (value_type, size) in [
            (clock.clone(), 1),
            (ValueType::option(clock), 2),
            (ValueType::option(sequence.clone()), 4),
            (sequence, 3),
            (ValueType::Composite(record), 4),
            (ValueType::Composite(tuple), 2),
            (ValueType::Composite(union), 3),
        ] {
            let domain = Domain::of_with_clock_references(
                &value_type,
                &[],
                std::slice::from_ref(&clock_place),
                &types,
                &RecordOrders::new(),
            )
            .unwrap_or_else(|| panic!("a clock domain for {value_type:?}"));
            assert_eq!(domain.len(), size, "domain size of {value_type:?}");
            assert!(domain.nth(size).is_none());
            let mut seen = 0;
            while let Some(value) = domain.nth(seen) {
                seen += 1;
                if let Value::Reference(reference) = value {
                    assert_eq!(reference, expected_place);
                }
            }
            assert_eq!(seen, size);
        }
    }

    /// FR-120 "Applications": an `Int[lower, upper]` domain is every integer
    /// in the range, ascending, and `Option<T>` is absent then each value.
    #[trace("TC-471", "FR-120-AC-2")]
    #[test]
    fn integers_ascend_and_an_option_starts_absent() {
        let domain = Domain::of(&int(-1, 1), &[], &types(), &RecordOrders::new())
            .expect("Int is enumerable");
        let values: Vec<String> = (0..domain.len())
            .map(|index| integer(&domain.nth(index).expect("in range")))
            .collect();
        assert_eq!(values, ["-1", "0", "1"]);
        assert!(domain.nth(3).is_none());

        let option = Domain::of(
            &ValueType::option(int(0, 1)),
            &[],
            &types(),
            &RecordOrders::new(),
        )
        .expect("enumerable");
        assert_eq!(option.len(), 3);
        let Some(Value::Option(none)) = option.nth(0) else {
            panic!("index 0 is an option")
        };
        assert!(none.payload().is_none());
    }

    /// FSpec FR-190's size domain is ordered least-magnitude first and has
    /// exactly `2^(bits + 1) - 1` signed integers.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
    #[test]
    fn size_bounded_integer_uses_the_pinned_size_order() {
        let domain = Domain::of_bounded(
            &ValueType::Integer,
            &[],
            &types(),
            &RecordOrders::new(),
            Some(3),
        )
        .expect("max_value_bits bounds Integer");
        let values: Vec<String> = (0..domain.len())
            .map(|index| integer(&domain.nth(index).expect("in range")))
            .collect();
        assert_eq!(
            values,
            ["0", "-1", "1", "-3", "-2", "2", "3", "-7", "-6", "-5", "-4", "4", "5", "6", "7"]
        );
        assert_eq!(domain.len(), 15);
        assert!(domain.nth(15).is_none());
    }

    /// FR-120: a sequence with a declared maximum ranges over every length
    /// from its minimum to its maximum; with `Int[0, 1]` elements and bound
    /// `[0, 2]` that is 1 + 2 + 4 sequences.
    #[trace("TC-471", "FR-120-AC-2")]
    #[test]
    fn a_bounded_sequence_ranges_over_every_length() {
        let sequence = ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            int(0, 1),
            Some(CardinalityBound::new(0, 2).expect("bound")),
        ));
        let domain =
            Domain::of(&sequence, &[], &types(), &RecordOrders::new()).expect("enumerable");
        assert_eq!(domain.len(), 7);
        let lengths: Vec<usize> = (0..7)
            .map(|index| match domain.nth(index) {
                Some(Value::Collection(collection)) => collection.elements().len(),
                other => panic!("expected a sequence, got {other:?}"),
            })
            .collect();
        assert_eq!(lengths, [0, 1, 1, 2, 2, 2, 2]);
    }

    /// The odometer visits every combination once, last digit fastest.
    #[trace("TC-471", "FR-120-AC-3")]
    #[test]
    fn an_odometer_visits_every_combination_once() {
        let mut odometer = Odometer::new(vec![2, 3]);
        let mut seen = Vec::new();
        while let Some(digits) = odometer.next_digits() {
            seen.push(digits);
        }
        assert_eq!(seen.len(), 6);
        assert_eq!(seen[0], [0, 0]);
        assert_eq!(seen[1], [0, 1]);
        assert_eq!(seen[5], [1, 2]);
        assert_eq!(Odometer::new(vec![]).next_digits(), Some(vec![]));
        assert_eq!(Odometer::new(vec![2, 0]).next_digits(), None);
    }

    /// Every other type is unbounded here.
    #[trace("TC-472", "FR-120-AC-7")]
    #[test]
    fn an_unenumerable_type_has_no_domain() {
        assert!(!enumerable(&ValueType::Integer));
        assert!(Domain::of(&ValueType::String, &[], &types(), &RecordOrders::new()).is_none());
    }

    /// The type environment of `Inner { e: Boolean, o?: Boolean }` and
    /// `Outer { inner: Inner, flag: Boolean }`.
    fn nested() -> (TypeEnvironment, NodeKey, NodeKey) {
        use filament_semantic_value::declaration::FieldDeclaration;
        let inner = crate::test_ids::node_key([2]);
        let outer = crate::test_ids::node_key([3]);
        let declarations = [
            CompositeDeclaration::new(
                inner.clone(),
                "Inner",
                CompositeShape::Record(vec![
                    FieldDeclaration::new("e", ValueType::Boolean, Presence::Required),
                    FieldDeclaration::new("o", ValueType::Boolean, Presence::Optional),
                ]),
            ),
            CompositeDeclaration::new(
                outer.clone(),
                "Outer",
                CompositeShape::Record(vec![
                    FieldDeclaration::new(
                        "inner",
                        ValueType::Composite(inner.clone()),
                        Presence::Required,
                    ),
                    FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                ]),
            ),
        ];
        (
            TypeEnvironment::new(declarations, []).expect("the declarations admit"),
            inner,
            outer,
        )
    }

    /// ADR-027 ST-11: the records of an attempt type range over its whole
    /// finite domain: an optional field (absent first) and a nested record of
    /// finite fields enumerate, each combination once.
    #[test]
    fn an_attempt_type_of_finite_fields_enumerates_every_record() {
        let (types, inner, outer) = nested();
        let mut charged = 0;
        let values = |declaration, charged: &mut u32| {
            composite_values::<()>(
                &ValueType::Composite(declaration),
                &[],
                &types,
                &RecordOrders::new(),
                || {
                    *charged += 1;
                    Ok(())
                },
            )
            .expect("no stop")
            .expect("a finite domain")
        };
        assert_eq!(values(inner, &mut charged).len(), 6);
        assert_eq!(values(outer.clone(), &mut charged).len(), 12);
        assert_eq!(charged, 18);
        let all = values(outer, &mut charged);
        let distinct: std::collections::BTreeSet<String> = all
            .iter()
            .map(|value| format!("{:?}", typed(value, &types)))
            .collect();
        assert_eq!(distinct.len(), 12);
    }

    /// ADR-027 ST-11: a union over finite members enumerates every member
    /// with every combination of its payload, in declaration order, and is
    /// written as FR-120's union form.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_union_attempt_type_enumerates_every_member() {
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([5]);
        let member = |name: &str, _key: u8, positions: Vec<ValueType>| {
            UnionMemberDeclaration::from_verified(
                UnionMember::from_admitted(union.clone(), name).expect("a member name"),
                positions,
            )
        };
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Choice",
            CompositeShape::Union(vec![
                member("Flag", 6, vec![ValueType::Boolean]),
                member("Pair", 7, vec![ValueType::Boolean, int(0, 1)]),
                member("Nothing", 8, vec![]),
            ]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<()>(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("a finite domain");
        assert_eq!(values.len(), 2 + 4 + 1);
        let written = quire_canonical::to_vec(
            &typed(&values[1], &types),
            quire_canonical::Limits::new(u64::MAX),
        )
        .expect("encodes");
        assert_eq!(
            String::from_utf8(written).expect("UTF-8"),
            r#"{"components":[{"type":"boolean","value":true}],"member":"Flag","name":"{\"node\":\"[5]\",\"package\":\"fixture\"}","type":"union"}"#
        );
    }

    /// FR-120 "Applications": a model-variant union's cases are ordered by
    /// ascending UTF-8 bytes of their names, whatever their declared order:
    /// `Zed` declared before `Alpha` still lists `Alpha` first.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_variant_union_orders_its_cases_by_name() {
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([12]);
        let case = |_byte: u8, name: &str| {
            UnionMember::from_admitted(union.clone(), name).expect("a member name")
        };
        let (zed, alpha) = (case(13, "Zed"), case(14, "Alpha"));
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Ordered",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(zed.clone(), vec![]),
                UnionMemberDeclaration::from_verified(alpha.clone(), vec![]),
            ]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        let domain = Domain::of(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
        )
        .expect("a finite domain");
        let names: Vec<String> = (0..domain.len())
            .map(|index| match domain.nth(index) {
                Some(Value::Union(value)) => value.member().identifier().to_owned(),
                other => panic!("a union value: {other:?}"),
            })
            .collect();
        assert_eq!(names, ["Alpha", "Zed"]);
    }

    /// FR-120-AC-25 / TC-1270: an admitted model variant union adds the
    /// nullary case's one value to each value of a finite Boolean payload.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_variant_union_adds_nullary_and_payload_case_domains() {
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([9]);
        let empty = UnionMember::from_admitted(union.clone(), "Empty").expect("a member name");
        let enabled = UnionMember::from_admitted(union.clone(), "Enabled").expect("a member name");
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Choice",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(empty.clone(), vec![]),
                UnionMemberDeclaration::from_verified(enabled.clone(), vec![ValueType::Boolean]),
            ]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<()>(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("the union has a finite domain");
        assert_eq!(values.len(), 3);
        let Value::Union(empty_value) = &values[0] else {
            panic!("the nullary case is first")
        };
        assert_eq!(empty_value.member().variant(), empty.variant());
        assert!(empty_value.payload().is_empty());
        for (index, expected) in [(1, false), (2, true)] {
            let Value::Union(enabled_value) = &values[index] else {
                panic!("the payload case follows the nullary case")
            };
            assert_eq!(enabled_value.member().variant(), enabled.variant());
            assert!(
                matches!(enabled_value.payload(), [Value::Boolean(value)] if *value == expected)
            );
        }
    }

    /// FR-120-AC-22 / TC-1270: a tuple's finite domain is the ordered
    /// Cartesian product of its positions, with the first position most
    /// significant.
    #[trace("TC-1270", "FR-120-AC-22")]
    #[test]
    fn a_tuple_value_domain_is_the_ordered_product_of_its_positions() {
        let tuple = crate::test_ids::node_key([12]);
        let declaration = CompositeDeclaration::new(
            tuple.clone(),
            "Pair",
            CompositeShape::Tuple(vec![ValueType::Boolean, int(0, 1)]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(tuple.clone()), &types));
        let values = composite_values::<()>(
            &ValueType::Composite(tuple),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("both positions have finite domains");
        assert_eq!(values.len(), 4);
        let rendered = values
            .iter()
            .map(|value| {
                let Value::Composite(tuple_value) = value else {
                    panic!("the tuple declaration yields tuple values")
                };
                let [
                    FieldValue::Present(Value::Boolean(first)),
                    FieldValue::Present(Value::Integer(second)),
                ] = tuple_value.slots()
                else {
                    panic!("both tuple positions retain their declared order")
                };
                (*first, second.to_string())
            })
            .collect::<Vec<_>>();
        assert_eq!(
            rendered,
            [
                (false, "0".into()),
                (false, "1".into()),
                (true, "0".into()),
                (true, "1".into())
            ]
        );
    }

    /// FR-120's record form, written exactly: `type`, the DeclarationKey's
    /// RFC 8785 text as `name`, and one `{name, value}` entry per declared
    /// field with an absent optional field `null`.
    #[test]
    fn a_record_value_is_written_in_fr_120_s_record_form() {
        let (types, inner, _) = nested();
        let first = composite_values::<()>(
            &ValueType::Composite(inner.clone()),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("a finite domain")
        .remove(0);
        let written = quire_canonical::to_vec(
            &typed(&first, &types),
            quire_canonical::Limits::new(u64::MAX),
        )
        .expect("encodes");
        assert_eq!(
            String::from_utf8(written).expect("UTF-8"),
            r#"{"fields":[{"name":"e","value":{"type":"boolean","value":false}},{"name":"o","value":null}],"name":"{\"node\":\"[2]\",\"package\":\"fixture\"}","type":"record"}"#
        );
    }

    /// FR-120-AC-28: an `OrderedSet<E>[0, N]` is every sequence of up to `N`
    /// distinct elements, by length and then lexicographically: 1 + 2 + 2
    /// for `Boolean` and `[0, 2]`, and 1 + 3 + 6 + 6 = 16 for `Int[0, 2]`
    /// with `[0, 3]` and with `[0, 5]`.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn a_bounded_ordered_set_ranges_over_distinct_arrangements() {
        let ordered = |element: ValueType, max: u64| {
            ValueType::collection(CollectionType::new(
                CollectionKind::OrderedSet,
                element,
                Some(CardinalityBound::new(0, max).expect("bound")),
            ))
        };
        let render = |value_type: &ValueType| -> Vec<String> {
            let domain = Domain::of(value_type, &[], &types(), &RecordOrders::new())
                .expect("a finite domain");
            let values: Vec<String> = (0..domain.len())
                .map(|index| format!("{:?}", domain.nth(index).expect("in range")))
                .collect();
            assert!(domain.nth(domain.len()).is_none());
            values
        };
        let booleans = render(&ordered(ValueType::Boolean, 2));
        assert_eq!(booleans.len(), 5);
        let flags = |value: &str| -> Vec<bool> {
            value
                .match_indices("Boolean(")
                .map(|(at, _)| value[at + 8..].starts_with("true"))
                .collect()
        };
        let shapes: Vec<Vec<bool>> = booleans.iter().map(|value| flags(value)).collect();
        assert_eq!(
            shapes,
            [
                vec![],
                vec![false],
                vec![true],
                vec![false, true],
                vec![true, false]
            ]
        );
        let small = render(&ordered(int(0, 2), 3));
        assert_eq!(small.len(), 16);
        let digits = |value: &str| -> String {
            value
                .match_indices("Integer(Integer(")
                .map(|(at, _)| value[at + 16..].chars().next().unwrap_or('?'))
                .collect()
        };
        let order: Vec<String> = small.iter().map(|value| digits(value)).collect();
        let wide: Vec<String> = render(&ordered(int(0, 2), 5))
            .iter()
            .map(|value| digits(value))
            .collect();
        assert_eq!(wide, order);
        assert_eq!(
            order,
            [
                "", "0", "1", "2", "01", "02", "10", "12", "20", "21", "012", "021", "102", "120",
                "201", "210"
            ]
        );
    }

    /// FR-120-AC-28: an `OrderedSet` whose size does not fit in 128 bits
    /// saturates at `u128::MAX`, which exceeds every limit, rather than
    /// wrapping to a small size.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn an_overflowing_ordered_set_size_saturates() {
        let huge = Integer::from(u64::MAX).add(&Integer::from(u64::MAX));
        let element =
            ValueType::Int(IntegerInterval::new(Integer::from(0_i64), huge).expect("nonempty"));
        let ordered = ValueType::collection(CollectionType::new(
            CollectionKind::OrderedSet,
            element,
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let domain =
            Domain::of(&ordered, &[], &types(), &RecordOrders::new()).expect("a finite domain");
        assert_eq!(domain.len(), u128::MAX);
        // Within 128 bits the sum is exact: 1 + 3 + 3 * 2 + 3 * 2 * 1.
        let small = ValueType::collection(CollectionType::new(
            CollectionKind::OrderedSet,
            int(0, 2),
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let exact = Domain::of(&small, &[], &types(), &RecordOrders::new()).expect("finite");
        assert_eq!(exact.len(), 16);
    }

    /// FR-120-AC-26 / TC-1270: a multiset count whose pool addition exceeds
    /// `u128` saturates instead of panicking in a debug build.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_multiset_count_near_the_type_limit_saturates() {
        assert_eq!(combinations(u128::MAX, 2, true), u128::MAX);
    }

    /// FR-120-AC-26 / TC-1270: a one-value domain has exactly one multiset at
    /// every cardinality, including when forming the stars-and-bars pool
    /// would overflow `u128`.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_single_value_multiset_count_does_not_overflow() {
        assert_eq!(combinations(1, u128::MAX, true), 1);
    }

    /// FR-120-AC-26 / TC-1270: division before multiplication avoids
    /// saturating an exact binomial coefficient whose unreduced product is too
    /// large for `u128`.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_binomial_coefficient_can_fit_after_reducing_its_factors() {
        let base = (1_u128 << 64) + 1;
        let expected = (1_u128 << 127) + (1_u128 << 63);
        assert_eq!(combinations(base, 2, false), expected);
    }

    /// FR-120-AC-28: a `Map<K, V>[min, max]` holds the sum over entry counts
    /// `k` of C(`|K|`, `k`) * `|V|`^`k` values, counted without enumeration
    /// and saturating rather than wrapping.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn a_bounded_map_counts_its_entries_by_key_subsets_and_values() {
        let map = |keys: ValueType, values: ValueType, min: u64, max: u64| {
            ValueType::map(
                filament_exact::MapType::new(
                    keys,
                    values,
                    Some(CardinalityBound::new(min, max).expect("ordered")),
                )
                .expect("a leaf key"),
            )
        };
        let size = |value: &ValueType| Domain::map_size(value, &[], &types(), &RecordOrders::new());
        // |K| = 3, |V| = 2: 1 + 3*2 + 3*4 = 19.
        assert_eq!(size(&map(int(0, 2), ValueType::Boolean, 0, 2)), Some(19));
        // A lower bound drops the smaller entry counts: 6 + 12.
        assert_eq!(size(&map(int(0, 2), ValueType::Boolean, 1, 2)), Some(18));
        // More entries than keys add nothing.
        assert_eq!(size(&map(int(0, 1), ValueType::Boolean, 0, 5)), Some(9));
        // A key or value with no finite domain, or an unbounded map, has no size.
        assert_eq!(
            size(&map(ValueType::String, ValueType::Boolean, 0, 2)),
            None
        );
        assert_eq!(size(&ValueType::Boolean), None);
        // Overflow saturates.
        let wide = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(u64::MAX)).expect("nonempty"),
        );
        assert_eq!(size(&map(wide.clone(), wide, 0, 40)), Some(u128::MAX));
        // A declared bound far above the key count costs no more than the keys:
        // 1 + 2*2 + 1*4 = 9 for two Boolean keys and two values.
        let started = std::time::Instant::now();
        for upper in [10_000_000, u64::MAX] {
            assert_eq!(
                size(&map(ValueType::Boolean, ValueType::Boolean, 0, upper)),
                Some(9)
            );
        }
        let wide_keys = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(9_999_999_i64))
                .expect("nonempty"),
        );
        assert_eq!(
            size(&map(wide_keys, ValueType::Boolean, 0, u64::MAX)),
            Some(u128::MAX)
        );
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        // A bound that excludes the large terms does not saturate: 200 keys
        // and one value held to exactly 200 entries is one map, and a lower
        // bound above the key count leaves none.
        let keys200 = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(199_i64)).expect("nonempty"),
        );
        let one_value = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(0_i64)).expect("nonempty"),
        );
        assert_eq!(
            size(&map(keys200.clone(), one_value.clone(), 200, 200)),
            Some(1)
        );
        assert_eq!(size(&map(keys200, one_value, 201, 300)), Some(0));
    }

    /// FR-190-AC-18: the unranked Text domains use exact profile lengths and
    /// FR-804 prefix-first scalar or UTF-8 byte order.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-18")]
    #[test]
    fn text_domains_unrank_unicode_and_binary_utf8_prefixes() {
        let text = |max, profile| {
            Domain::of(
                &ValueType::Text(TextType::new(0, max, profile).expect("Text bounds")),
                &[],
                &types(),
                &RecordOrders::new(),
            )
            .expect("finite Text domain")
        };
        let unicode = text(2, filament_exact::TextProfile::UnicodeScalars);
        assert_eq!(unicode.len(), 1_236_687_452_161);
        let text_at = |domain: &Domain, index| match domain.nth(index) {
            Some(Value::Text(text)) => text.retained().to_owned(),
            value => panic!("expected Text at {index}, got {value:?}"),
        };
        assert_eq!(text_at(&unicode, 0), "");
        assert_eq!(text_at(&unicode, 1), "\0");
        assert_eq!(text_at(&unicode, 2), "\0\0");
        assert_eq!(text_at(&unicode, 3), "\0\u{1}");
        assert_eq!(text_at(&unicode, 1_112_066), "\u{1}");
        assert_eq!(text_at(&unicode, 61_492_746_241), "\u{e000}");
        assert_eq!(text_at(&unicode, 1_236_687_452_160), "\u{10ffff}\u{10ffff}");
        assert_eq!(text_at(&unicode, 968_414_557_300), "\u{d51a9}\u{87ac9}");

        let binary = text(3, filament_exact::TextProfile::BinaryUtf8);
        assert_eq!(binary.len(), 2_668_545);
        assert_eq!(text_at(&binary, 18_434), "\u{1}");
        assert_eq!(text_at(&binary, 2_359_425), "\u{80}");
        assert_eq!(text_at(&binary, 2_607_105), "\u{800}");
        assert_eq!(text_at(&binary, 2_668_544), "\u{ffff}");

        let single = |profile| {
            Domain::of(
                &ValueType::Text(TextType::new(0, 1, profile).expect("Text bounds")),
                &[],
                &types(),
                &RecordOrders::new(),
            )
            .expect("finite one-scalar Text domain")
        };
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::UnicodeScalars), 193),
            "\u{c0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfc), 193),
            "\u{c0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfd), 193),
            "\u{c6}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfc), 161),
            "\u{a0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfkc), 161),
            "\u{a1}"
        );

        let nfc = text(2, filament_exact::TextProfile::Nfc);
        for index in [0, 1, 2, 3, 4, nfc.len() / 2, nfc.len() - 1] {
            let value = text_at(&nfc, index);
            assert!(value.chars().eq(value.chars().nfc()));
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::{clock_reference_paths, enumerable, Domain, RecordOrders};
    use filament_exact::{Value, ValueType};
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference carrier is not enumerated by the
    /// ordinary domain; its identities come from the clock-reference domain.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_is_not_ordinarily_enumerable() {
        assert!(!enumerable(&ValueType::ClockReference));
        assert!(!enumerable(&ValueType::option(ValueType::ClockReference)));
    }

    /// The checked ClockReference type ranges over the canonical identities
    /// supplied by the model system and produces kernel ClockReference values.
    #[trace("FR-106-AC-80", "TC-3084")]
    #[test]
    fn kernel_clock_reference_domain_contains_the_supplied_place_values() {
        let Value::ClockReference(expected) = crate::test_clock_reference::clock_reference_of("x")
        else {
            panic!("a clock-reference fixture");
        };
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        let domain = Domain::of_with_clock_references(
            &ValueType::ClockReference,
            &[],
            std::slice::from_ref(&expected),
            &types,
            &RecordOrders::new(),
        )
        .expect("the model supplies a finite ClockReference domain");
        assert_eq!(domain.len(), 1);
        let Some(Value::ClockReference(actual)) = domain.nth(0) else {
            panic!("the candidate is a kernel ClockReference value");
        };
        assert_eq!(actual, expected);
        assert!(domain.nth(1).is_none());
        assert_eq!(
            clock_reference_paths(&ValueType::option(ValueType::ClockReference), &types),
            vec![vec![0]],
            "ClockReference remains discoverable through its option wrapper"
        );
    }
}

/// The walks of this module at depth: values and types built in code, each
/// run on a 512 KiB stack, where the recursive walks overflowed.
#[cfg(test)]
mod oracle_tests;

#[cfg(test)]
mod deep_tests {
    use super::*;
    use filament_exact::{CardinalityBound, CollectionType};
    use filament_semantic_value::declaration::FieldDeclaration;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const DROP_DEPTH: usize = 1_000_000;

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack")
    }

    fn bound(minimum: u64, maximum: u64) -> CardinalityBound {
        CardinalityBound::new(minimum, maximum).expect("a nonempty bound")
    }

    /// `depth` levels over `leaf`, alternating `Option<_>` and a sequence of
    /// zero or one element, so each level adds one value to the domain.
    fn option_and_sequence_chain(depth: usize, leaf: ValueType) -> ValueType {
        (0..depth).fold(leaf, |inner, level| {
            if level % 2 == 0 {
                ValueType::option(inner)
            } else {
                ValueType::Collection(Arc::new(CollectionType::new(
                    CollectionKind::Sequence,
                    inner,
                    Some(bound(0, 1)),
                )))
            }
        })
    }

    fn key(at: usize) -> NodeKey {
        crate::test_ids::node_key(u64::try_from(at).expect("fits").to_le_bytes())
    }

    /// Records `R0 .. R{depth - 1}`, each with one required field holding the
    /// next; the last holds one optional field of `leaf`.
    fn record_chain(depth: usize, leaf: ValueType) -> TypeEnvironment {
        let declarations = (0..depth).map(|at| {
            let field = if at + 1 == depth {
                FieldDeclaration::new("leaf", leaf.clone(), Presence::Optional)
            } else {
                FieldDeclaration::new(
                    "next",
                    ValueType::Composite(key(at + 1)),
                    Presence::Required,
                )
            };
            CompositeDeclaration::new(key(at), "R", CompositeShape::Record(vec![field]))
        });
        TypeEnvironment::new(declarations, []).expect("the declarations admit")
    }

    /// FR-752-AC-9/10 (TC-902): a 100,000-level option and sequence chain
    /// builds its domain, counts it, unranks its deepest value, is classified
    /// enumerable and drops, on a 512 KiB stack.
    #[trace("FR-752-AC-9", "FR-752-AC-10", "TC-902")]
    #[test]
    fn a_deep_option_and_sequence_domain_runs_on_a_small_stack() {
        on_small_stack(|| {
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let value_type = option_and_sequence_chain(DEPTH, ValueType::Boolean);
            assert!(enumerable(&value_type));
            assert!(finite(&value_type, &types));
            assert!(unenumerable_paths(&value_type, &types).is_empty());
            let domain =
                Domain::of(&value_type, &[], &types, &RecordOrders::new()).expect("a domain");
            let len = domain.len();
            assert_eq!(len, 2 + DEPTH as u128);
            assert!(domain.nth(len - 1).is_some(), "the deepest value unranks");
            assert!(domain.nth(len).is_none(), "past the end");
            drop(domain);

            let unbounded = option_and_sequence_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable(&unbounded));
            assert!(Domain::of(&unbounded, &[], &types, &RecordOrders::new()).is_none());
            assert_eq!(
                unenumerable_paths(&unbounded, &types),
                vec![Vec::<u32>::new()]
            );

            let clocked = option_and_sequence_chain(DEPTH, ValueType::ClockReference);
            assert_eq!(
                clock_reference_paths(&clocked, &types),
                vec![vec![0_u32; DEPTH]]
            );
        });
    }

    /// FR-120-AC-22 (TC-902): a chain of 100,000 records, each holding the
    /// next, builds its space, counts and unranks it, and names the one
    /// unenumerable leaf by its 100,000-step path, on a 512 KiB stack.
    #[trace("FR-120-AC-22", "TC-902")]
    #[test]
    fn a_deep_record_chain_space_runs_on_a_small_stack() {
        on_small_stack(|| {
            let root = ValueType::Composite(key(0));
            let types = record_chain(DEPTH, ValueType::Boolean);
            assert!(enumerable_in(&root, &types));
            assert!(unenumerable_paths(&root, &types).is_empty());
            let domain = Domain::of(&root, &[], &types, &RecordOrders::new()).expect("a domain");
            // The optional Boolean leaf: absent, false, true.
            assert_eq!(domain.len(), 3);
            assert!(domain.nth(2).is_some());
            assert!(domain.nth(3).is_none());
            let values =
                composite_values::<()>(&root, &[], &types, &RecordOrders::new(), || Ok(()))
                    .expect("no stop")
                    .expect("a finite space");
            assert_eq!(values.len(), 3);
            drop(values);
            drop(domain);

            let types = record_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable_in(&root, &types));
            assert!(Domain::of(&root, &[], &types, &RecordOrders::new()).is_none());
            assert_eq!(unenumerable_paths(&root, &types), vec![vec![0_u32; DEPTH]]);
        });
    }

    /// FR-752-AC-9/10 (TC-902): a map whose value type nests maps 100,000
    /// deep is counted without recursion (the count saturates), on a 512 KiB
    /// stack; a one-level map counts its entries exactly.
    #[trace("FR-752-AC-9", "FR-752-AC-10", "TC-902")]
    #[test]
    fn a_deep_map_chain_counts_on_a_small_stack() {
        let map = |values| {
            ValueType::map(
                MapType::new(ValueType::Boolean, values, Some(bound(0, 1))).expect("a leaf key"),
            )
        };
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        // No entry, or one of 2 keys with one of 2 values.
        assert_eq!(
            Domain::map_size(&map(ValueType::Boolean), &[], &types, &RecordOrders::new()),
            Some(5)
        );
        // 1 + 2 * 5.
        assert_eq!(
            Domain::map_size(
                &map(map(ValueType::Boolean)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            Some(11)
        );
        assert_eq!(
            Domain::map_size(
                &map(map(ValueType::Integer)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            None
        );
        on_small_stack(move || {
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let deep = (0..DEPTH).fold(ValueType::Boolean, |inner, _| map(inner));
            assert_eq!(
                Domain::map_size_with_clock_references(
                    &deep,
                    &[],
                    &[],
                    &types,
                    &RecordOrders::new()
                ),
                Some(u128::MAX)
            );
        });
    }

    /// FR-356-AC-8: a 1,000,000-deep domain mixing options, plain spaces and
    /// record spaces drops on a 512 KiB stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_million_deep_domain_drops_on_a_small_stack() {
        on_small_stack(|| {
            let declaration = key(0);
            let mut domain = Domain::Boolean;
            for level in 0..DROP_DEPTH {
                domain = match level % 3 {
                    0 => Domain::Option {
                        payload_type: ValueType::Boolean,
                        inner: Box::new(domain),
                    },
                    1 => Domain::Space(Box::new(Space::Plain(domain))),
                    _ => Domain::Space(Box::new(Space::Composite {
                        declaration: declaration.clone(),
                        fields: vec![(false, Space::Plain(domain))],
                        order: vec![0],
                    })),
                };
            }
            drop(domain);
            let mut space = Space::Enum(Vec::new());
            for _ in 0..DROP_DEPTH {
                space = Space::Union(vec![(
                    UnionMember::from_admitted(declaration.clone(), "Next").expect("a member"),
                    vec![space],
                )]);
            }
            drop(space);
        });
    }

    /// A record that holds an optional value of itself has no finite domain:
    /// the declaration is met again below itself through the option.
    #[test]
    fn a_record_nested_in_itself_through_an_option_has_no_domain() {
        let types = TypeEnvironment::new(
            [CompositeDeclaration::new(
                key(0),
                "Loop",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "next",
                    ValueType::option(ValueType::Composite(key(0))),
                    Presence::Required,
                )]),
            )],
            [],
        )
        .expect("the declaration admits");
        let root = ValueType::Composite(key(0));
        assert!(Domain::of(&root, &[], &types, &RecordOrders::new()).is_none());
        assert!(!enumerable_in(&root, &types));
        assert_eq!(unenumerable_paths(&root, &types), vec![vec![0_u32]]);
    }

    /// The recursive body [`unenumerable_paths`] replaced, as the oracle.
    fn recursive_walk(
        value_type: &ValueType,
        types: &TypeEnvironment,
        path: &mut Vec<u32>,
        visiting: &mut Vec<NodeKey>,
        found: &mut Vec<Vec<u32>>,
    ) {
        match value_type {
            ValueType::Enum(_) => {}
            ValueType::Composite(declaration) => {
                if visiting.contains(declaration) {
                    return;
                }
                let Some(declared) = types.composite(declaration.clone()) else {
                    found.push(path.clone());
                    return;
                };
                let members: Vec<&ValueType> = match declared.shape() {
                    CompositeShape::Record(fields) => {
                        fields.iter().map(|field| field.value_type()).collect()
                    }
                    CompositeShape::Tuple(positions) => positions.iter().collect(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .flat_map(UnionMemberDeclaration::positions)
                        .collect(),
                };
                visiting.push(declaration.clone());
                for (index, member) in members.into_iter().enumerate() {
                    let Ok(index) = u32::try_from(index) else {
                        break;
                    };
                    path.push(index);
                    recursive_walk(member, types, path, visiting, found);
                    path.pop();
                }
                visiting.pop();
            }
            other => {
                if Domain::of(other, &[], types, &RecordOrders::new()).is_none() {
                    found.push(path.clone());
                }
            }
        }
    }

    fn recursive_paths(value_type: &ValueType, types: &TypeEnvironment) -> Vec<Vec<u32>> {
        let mut found = Vec::new();
        recursive_walk(
            value_type,
            types,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut found,
        );
        if found.is_empty() && !enumerable_in(value_type, types) {
            found.push(Vec::new());
        }
        found
    }

    /// The path-copying loop [`clock_reference_paths`] replaced, as the oracle.
    fn path_copying_clock_reference_paths(
        value_type: &ValueType,
        types: &TypeEnvironment,
    ) -> Vec<Vec<u32>> {
        let mut paths = Vec::new();
        let mut pending = vec![(value_type, Vec::new(), Vec::new())];
        while let Some((value_type, path, mut entered)) = pending.pop() {
            let children: Vec<&ValueType> = match value_type {
                ValueType::ClockReference => {
                    paths.push(path);
                    continue;
                }
                ValueType::Reference(target)
                    if fsl_semantics::model::clock_reference::is_clock_type(target) =>
                {
                    paths.push(path);
                    continue;
                }
                ValueType::Option(payload) => vec![payload],
                ValueType::Collection(collection) => vec![collection.element()],
                ValueType::Map(map) => vec![map.values()],
                ValueType::Composite(key) if !entered.contains(key) => {
                    entered.push(key.clone());
                    match types
                        .composite(key.clone())
                        .map(CompositeDeclaration::shape)
                    {
                        Some(CompositeShape::Record(fields)) => {
                            fields.iter().map(|field| field.value_type()).collect()
                        }
                        Some(CompositeShape::Tuple(positions)) => positions.iter().collect(),
                        Some(CompositeShape::Union(members)) => members
                            .iter()
                            .flat_map(|member| member.positions())
                            .collect(),
                        None => Vec::new(),
                    }
                }
                _ => Vec::new(),
            };
            for (at, child) in children.into_iter().enumerate().rev() {
                let Ok(at) = u32::try_from(at) else {
                    continue;
                };
                let mut child_path = path.clone();
                child_path.push(at);
                pending.push((child, child_path, entered.clone()));
            }
        }
        paths
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("fits")).expect("fits")
        }
    }

    /// A random member type: a leaf, an unenumerable leaf, an option, a
    /// declared composite (cycles included) or an undeclared one.
    fn member(rng: &mut Rng, declarations: usize) -> ValueType {
        match rng.below(9) {
            0 => ValueType::Boolean,
            7 => ValueType::ClockReference,
            8 => ValueType::option(ValueType::ClockReference),
            1 => ValueType::Integer,
            2 => ValueType::option(ValueType::Composite(key(rng.below(declarations)))),
            3 => ValueType::Composite(key(declarations + 1)),
            _ => ValueType::Composite(key(rng.below(declarations))),
        }
    }

    /// FR-120-AC-22: on random environments of records, tuples and unions
    /// (with cycles, undeclared composites, unenumerable leaves and clock
    /// references), the unenumerable paths equal the recursive body's and the
    /// clock-reference paths equal the path-copying loop's, in order.
    #[trace("FR-120-AC-22", "TC-902")]
    #[test]
    fn unenumerable_paths_match_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut nonempty = 0;
        let mut clock_paths = 0;
        for _ in 0..2_000 {
            let declarations = 1 + rng.below(6);
            let environment = (0..declarations).map(|at| {
                let width = rng.below(4);
                let members: Vec<ValueType> =
                    (0..width).map(|_| member(&mut rng, declarations)).collect();
                let shape = match rng.below(3) {
                    0 => CompositeShape::Record(
                        members
                            .into_iter()
                            .enumerate()
                            .map(|(slot, value_type)| {
                                FieldDeclaration::new(
                                    format!("f{slot}"),
                                    value_type,
                                    Presence::Required,
                                )
                            })
                            .collect(),
                    ),
                    1 => CompositeShape::Tuple(members),
                    _ => CompositeShape::Union(vec![
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(key(at), "A").expect("a member"),
                            members,
                        ),
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(key(at), "B").expect("a member"),
                            vec![member(&mut rng, declarations)],
                        ),
                    ]),
                };
                CompositeDeclaration::new(key(at), "T", shape)
            });
            let Ok(types) = TypeEnvironment::new(environment.collect::<Vec<_>>(), []) else {
                continue;
            };
            let root = member(&mut rng, declarations);
            let expected = recursive_paths(&root, &types);
            nonempty += usize::from(!expected.is_empty());
            assert_eq!(unenumerable_paths(&root, &types), expected);
            let clocks = path_copying_clock_reference_paths(&root, &types);
            clock_paths += usize::from(!clocks.is_empty());
            assert_eq!(clock_reference_paths(&root, &types), clocks);
        }
        assert!(
            nonempty > 200,
            "the generator finds unenumerable leaves: {nonempty}"
        );
        assert!(
            clock_paths > 100,
            "the generator finds clock references: {clock_paths}"
        );
    }
}
