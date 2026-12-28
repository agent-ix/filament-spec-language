// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reconstruct an Exact value from the active checked children of one node.

use filament_exact::{
    form_grouped, from_admitted_map, from_admitted_slots, Bounds, ConstructionCause,
    ConstructionRefusal, FieldValue, OptionValue, SemanticStop, Stop, StorageBudget, StorageLease,
    UnionValue, Value, ValueType,
};
use ix_trace_rs::implements;

use super::{
    check_count, check_grouping, decode, exact_result, funded_vector, permits, require_scope,
    FieldState, TransportError,
};
use crate::shape::{copy_member, Field, Order, Shape, SumDeclaration, Tag};
use crate::term::{FieldId, Program, ShapeId};

/// A value reconstructed at its original checked shape.
#[derive(Debug)]
pub struct ReifiedValue<'program, 'source> {
    program: &'program Program<'source>,
    shape: ShapeId,
    exact: Value,
}

impl<'program, 'source> ReifiedValue<'program, 'source> {
    /// Admit a native Exact payload obtained from its physical representation.
    pub fn leaf(
        program: &'program Program<'source>,
        shape: ShapeId,
        exact: Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, TransportError> {
        Ok(Self {
            program,
            shape,
            exact: decode(program, shape, exact, bounds, storage)?,
        })
    }

    /// The original checked shape of this value.
    pub const fn shape(&self) -> ShapeId {
        self.shape
    }

    /// Borrow the admitted Exact observation.
    pub const fn exact(&self) -> &Value {
        &self.exact
    }

    /// Transfer the admitted Exact result to the caller.
    pub fn into_exact(self) -> Value {
        self.exact
    }
}

/// One active field slot or payload position in declaration order.
pub enum ActiveField<'node, 'program, 'source> {
    /// This field is absent.
    Absent(FieldId),
    /// This field is explicitly null.
    Null(FieldId),
    /// This field holds the admitted child value.
    Present(FieldId, &'node ReifiedValue<'program, 'source>),
}

/// One occurrence in a collection's declared visit order.
pub enum ActiveElement<'node, 'program, 'source> {
    /// The occurrence holds an admitted child value.
    Value(&'node ReifiedValue<'program, 'source>),
    /// A Sequence retains this index but has no observation for it.
    Unavailable,
}

/// Ordered native children supplied by a physical representation.
pub enum ActiveNode<'node, 'program, 'source> {
    /// Record or tuple fields in original declaration order.
    Product(&'node [ActiveField<'node, 'program, 'source>]),
    /// The selected checked tag and its ordered active payload fields.
    Arm(Tag, &'node [ActiveField<'node, 'program, 'source>]),
    /// Exactly the active element occurrences, in their original visit order.
    Elements(&'node [ActiveElement<'node, 'program, 'source>]),
    /// The original map entry order. Each row carries an admitted key and value.
    Entries(
        &'node [(
            ReifiedValue<'program, 'source>,
            ReifiedValue<'program, 'source>,
        )],
    ),
}

/// Reconstruct one native node from its original ordered active children.
///
/// A physical decoder can build recursive values from the leaves up. This
/// operation checks the immediate typed child loans and uses Exact's original
/// constructors. The physical decoder admits the encoded indices, counts,
/// storage bounds and inactive slots before supplying these children.
#[implements("FSpec-FR-840-AC-2")]
pub fn reify_node<'program, 'source>(
    program: &'program Program<'source>,
    shape: ShapeId,
    children: ActiveNode<'_, 'program, 'source>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ReifiedValue<'program, 'source>, TransportError> {
    require_scope(program, bounds, storage)?;
    bounds.poll()?;
    let reifier = Reifier {
        program,
        bounds,
        storage,
    };
    let exact = reifier.node(shape, children)?;
    Ok(ReifiedValue {
        program,
        shape,
        exact,
    })
}

struct Reifier<'program, 'source> {
    program: &'program Program<'source>,
    bounds: &'program Bounds,
    storage: &'program StorageBudget,
}

impl<'program, 'source> Reifier<'program, 'source> {
    fn node(
        &self,
        id: ShapeId,
        children: ActiveNode<'_, 'program, 'source>,
    ) -> Result<Value, TransportError> {
        let shape = self
            .program
            .shape(id)
            .ok_or(TransportError::ForeignShape(id))?;
        let original = self.program.shape_domain(id);
        let mismatch = || TransportError::Domain(id);
        match (shape, original, children) {
            (
                Shape::Product { fields, .. },
                Some(ValueType::Composite(key)),
                ActiveNode::Product(slots),
            ) => {
                let (slots, _held) = self.fields(id, fields, slots, Ok)?;
                exact_result(from_admitted_slots(
                    key.clone(),
                    slots.into_boxed_slice(),
                    self.bounds,
                    self.storage,
                ))
            }
            (Shape::Sum { declaration, arms }, original, ActiveNode::Arm(tag, slots)) => {
                let arm = arms
                    .get(tag.position() as usize)
                    .ok_or(TransportError::Discriminant(id))?;
                if let SumDeclaration::RecordFamily(_) = declaration {
                    let key = arm.record().ok_or_else(mismatch)?;
                    let (fields, _held) = self.fields(id, arm.payload(), slots, Ok)?;
                    return exact_result(from_admitted_slots(
                        key.clone(),
                        fields.into_boxed_slice(),
                        self.bounds,
                        self.storage,
                    ));
                }
                let (mut payload, _held) =
                    self.fields(id, arm.payload(), slots, |slot| match slot {
                        FieldValue::Present(value) => Ok(value),
                        _ => Err(TransportError::Discriminant(id)),
                    })?;
                match (declaration, original) {
                    (SumDeclaration::Option, Some(ValueType::Option(domain))) => {
                        if payload.len() != usize::from(tag.position() == 1) {
                            return Err(TransportError::Discriminant(id));
                        }
                        exact_result(OptionValue::construct_admitted(
                            domain.payload().checked_copy(self.bounds, self.storage)?,
                            payload.pop(),
                            self.bounds,
                            self.storage,
                        ))
                    }
                    (SumDeclaration::Union(_), _) => {
                        let member = arm.member().ok_or_else(mismatch)?;
                        exact_result(UnionValue::construct_admitted(
                            copy_member(member, self.bounds, self.storage)?,
                            payload,
                            self.bounds,
                            self.storage,
                        ))
                    }
                    _ => Err(mismatch()),
                }
            }
            (
                Shape::Seq { elem, size, order },
                Some(ValueType::Collection(domain)),
                ActiveNode::Elements(elements),
            ) => {
                check_count(id, *size, elements.len())?;
                let (mut values, _held) = funded_vector(elements.len(), self.storage)?;
                for element in elements {
                    self.bounds.poll()?;
                    let value = match element {
                        ActiveElement::Value(value) => self.child(*elem, value)?,
                        ActiveElement::Unavailable if *order == Order::Sequence => {
                            Value::unavailable_sequence_occurrence()
                        }
                        ActiveElement::Unavailable => return Err(mismatch()),
                    };
                    values.push(value);
                }
                let result = exact_result(form_grouped(domain, values, self.bounds, self.storage))?;
                let Value::Collection(collection) = &result else {
                    return Err(mismatch());
                };
                if *order != Order::Sequence {
                    check_grouping(id, collection, self.bounds, self.storage)?;
                    for (supplied, retained) in elements.iter().zip(collection.elements()) {
                        let ActiveElement::Value(supplied) = supplied else {
                            return Err(mismatch());
                        };
                        if !exact_result(filament_exact::member_equal(
                            supplied.exact(),
                            retained,
                            self.bounds,
                            self.storage,
                        ))? {
                            return Err(TransportError::TraversalOrder(id));
                        }
                    }
                }
                Ok(result)
            }
            (
                Shape::Map { key, val, size },
                Some(ValueType::Map(domain)),
                ActiveNode::Entries(entries),
            ) => {
                check_count(id, *size, entries.len())?;
                let (mut values, _held) = funded_vector(entries.len(), self.storage)?;
                for (k, v) in entries {
                    self.bounds.poll()?;
                    values.push((self.child(*key, k)?, self.child(*val, v)?));
                }
                from_admitted_map(
                    domain.checked_copy(self.bounds, self.storage)?,
                    values,
                    self.bounds,
                    self.storage,
                )
                .map_err(|stop| match stop {
                    Stop::Semantic(SemanticStop::Construction(ConstructionRefusal {
                        cause: ConstructionCause::DuplicateMember,
                        ..
                    })) => TransportError::DuplicateMember(id),
                    stop => stop.into(),
                })
            }
            _ => Err(mismatch()),
        }
    }

    fn fields<T>(
        &self,
        owner: ShapeId,
        fields: &[Field],
        supplied: &[ActiveField<'_, 'program, 'source>],
        mut convert: impl FnMut(FieldValue) -> Result<T, TransportError>,
    ) -> Result<(Vec<T>, StorageLease), TransportError> {
        if fields.len() != supplied.len() {
            return Err(TransportError::Cardinality(owner));
        }
        let (mut values, held) = funded_vector(supplied.len(), self.storage)?;
        for (field, supplied) in fields.iter().zip(supplied) {
            self.bounds.poll()?;
            let (id, state) = match *supplied {
                ActiveField::Absent(id) => (id, FieldState::Absent),
                ActiveField::Null(id) => (id, FieldState::Null),
                ActiveField::Present(id, _) => (id, FieldState::Present),
            };
            if id != field.name() || !permits(field.presence(), state) {
                return Err(TransportError::Discriminant(owner));
            }
            let slot = match supplied {
                ActiveField::Present(_, value) => {
                    FieldValue::Present(self.child(field.shape(), value)?)
                }
                ActiveField::Absent(_) => FieldValue::Absent,
                ActiveField::Null(_) => FieldValue::Null,
            };
            values.push(convert(slot)?);
        }
        Ok((values, held))
    }

    fn child(
        &self,
        expected: ShapeId,
        value: &ReifiedValue<'program, 'source>,
    ) -> Result<Value, TransportError> {
        self.bounds.poll()?;
        if !std::ptr::eq(self.program, value.program) {
            return Err(TransportError::ForeignShape(value.shape));
        }
        if expected != value.shape {
            return Err(TransportError::Domain(value.shape));
        }
        Ok(value.exact.checked_copy(self.bounds, self.storage)?)
    }
}
