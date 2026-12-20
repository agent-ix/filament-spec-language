// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resource admission for the existing certificate grammar owners.

use crate::certificate::exact_ops::{Route as _, RouteParts};
use filament_exact::{Integer, Rational, Stop};
use fsl_replay_base::reference_codec::DbmBoundExt as _;
use fsl_replay_base::reference_codec::RationalObjectExt as _;
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use fsl_replay_base::reference_codec::StateLocusExt as _;
use serde_json::{Map, Value};

use super::{child, shared_defect, TaskProductShapeReason, TaskProductShapeRefusal};
use crate::shared_wire::{DbmBound, RationalObject, StateLocus};
use fsl_eval::simulation::StateKey;

pub(crate) struct WireResources<'a, 's, 'c, 'm, 'r, E> {
    pub(crate) references: Option<&'a mut crate::ReferenceScope<'s, 'c, 'm, 'r>>,
    pub(crate) stop: fn(crate::ReferenceCodecError) -> E,
    shape: fn(TaskProductShapeRefusal) -> E,
    /// The first kernel stop of a context-free reader or writer, held for
    /// its caller: the error returned beside it is only a carrier.
    held: Option<Stop>,
}

impl<'a, 's, 'c, 'm, 'r, E> WireResources<'a, 's, 'c, 'm, 'r, E> {
    pub(crate) fn new(
        references: &'a mut crate::ReferenceScope<'s, 'c, 'm, 'r>,
        stop: fn(crate::ReferenceCodecError) -> E,
        shape: fn(TaskProductShapeRefusal) -> E,
    ) -> Self {
        Self {
            references: Some(references),
            stop,
            shape,
            held: None,
        }
    }

    pub(crate) fn legacy(shape: fn(TaskProductShapeRefusal) -> E) -> Self {
        Self {
            references: None,
            stop: |_| unreachable!("a legacy wire context has no reference resources"),
            shape,
            held: None,
        }
    }

    /// The fixed route of a context-free reader or writer: the serde limits
    /// of the shared wire, the only bounds such a caller has.
    fn legacy_route() -> RouteParts<'static> {
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        RouteParts {
            bounds,
            storage: storage.clone(),
        }
    }

    /// Hold `stop` for the caller and return the carrier error beside it.
    fn halt(&mut self, stop: Stop, pointer: &str) -> E {
        self.held.get_or_insert(stop);
        (self.shape)(TaskProductShapeRefusal {
            pointer: pointer.to_owned(),
            reason: TaskProductShapeReason::NotCanonical,
        })
    }

    /// The kernel stop a context-free read or write met, if any. A caller
    /// checks it before the error it returned: that error is then only the
    /// carrier of the stop.
    pub(crate) fn held_stop(&mut self) -> Option<Stop> {
        self.held.take()
    }

    pub(crate) fn poll(&mut self, pointer: &str) -> Result<(), E> {
        if let Some(r) = self.references.as_deref_mut() {
            r.resource_suffix(pointer, |r| r.resource_work(0))
                .map_err(self.stop)?;
        }
        Ok(())
    }

    pub(crate) fn json(&mut self, value: &Value, pointer: &str) -> Result<Value, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_json(value))
                .map_err(self.stop),
            None => Ok(value.clone()),
        }
    }

    pub(crate) fn size_mul(
        &mut self,
        left: usize,
        right: usize,
        pointer: &str,
    ) -> Result<usize, E> {
        left.checked_mul(right)
            .ok_or_else(|| match self.references.as_deref_mut() {
                Some(r) => (self.stop)(r.resource_overflow()),
                None => (self.shape)(TaskProductShapeRefusal {
                    pointer: pointer.to_owned(),
                    reason: TaskProductShapeReason::NotCanonical,
                }),
            })
    }

    pub(crate) fn integer_equal(
        &mut self,
        left: Option<&Integer>,
        right: Option<&Integer>,
        pointer: &str,
    ) -> Result<bool, E> {
        match (left, right) {
            (Some(left), Some(right)) => match self.references.as_deref_mut() {
                Some(r) => r
                    .resource_suffix(pointer, |r| r.resource_compare(left, right))
                    .map(|order| order.is_eq())
                    .map_err(self.stop),
                None => Ok(left == right),
            },
            (None, None) => {
                self.poll(pointer)?;
                Ok(true)
            }
            _ => {
                self.poll(pointer)?;
                Ok(false)
            }
        }
    }

    pub(crate) fn copy_slice<T: Copy>(&mut self, values: &[T], pointer: &str) -> Result<Vec<T>, E> {
        self.poll(pointer)?;
        let mut out = self.vec(values.len(), pointer)?;
        out.extend_from_slice(values);
        Ok(out)
    }

    pub(crate) fn clock_name(
        &mut self,
        source: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
        place: usize,
        pointer: &str,
    ) -> Result<Option<String>, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_clock_name(source, place))
                .map(Some)
                .map_err(self.stop),
            None => Ok(source.clock_place_identity(place)),
        }
    }

    pub(crate) fn zone_value(
        &mut self,
        zone: &crate::certificate::zone::Zone,
        pointer: &str,
    ) -> Result<Value, E> {
        let dim = zone.dim();
        self.size_mul(dim, dim, pointer)?;
        let mut rows = self.vec(dim, pointer)?;
        for i in 0..dim {
            let at = self.child(pointer, i)?;
            let mut row = self.vec(dim, &at)?;
            for j in 0..dim {
                let at = self.child(&at, j)?;
                let shape = self.shape;
                let bound = match self.references.as_deref_mut() {
                    Some(r) => r
                        .resource_suffix(&at, |r| {
                            zone.bound_with(i, j, r, |_| {
                                ScalarStep::Shape(shape(TaskProductShapeRefusal {
                                    pointer: at.clone(),
                                    reason: TaskProductShapeReason::NotCanonical,
                                }))
                            })
                        })
                        .map_err(|error| scalar_error(error, self.stop))?,
                    None => match zone.bound(i, j, &Self::legacy_route()) {
                        Ok(bound) => bound,
                        Err(crate::certificate::zone::ZoneError::Stopped(stop)) => {
                            return Err(self.halt(stop, &at));
                        }
                        Err(_) => {
                            return Err(shape(TaskProductShapeRefusal {
                                pointer: at.clone(),
                                reason: TaskProductShapeReason::NotCanonical,
                            }));
                        }
                    },
                };
                row.push(self.bound_value(
                    bound.as_ref().map(|(integer, strict)| (integer, *strict)),
                    &at,
                )?);
            }
            rows.push(Value::Array(row));
        }
        Ok(Value::Array(rows))
    }

    pub(crate) fn zone(
        &mut self,
        value: &Value,
        pointer: &str,
    ) -> Result<crate::certificate::zone::Zone, E> {
        let rows = self.array(value, pointer)?;
        let dim = rows.len();
        let count = self.size_mul(dim, dim, pointer)?;
        let mut cells = self.vec(count, pointer)?;
        for (i, row) in rows.iter().enumerate() {
            let at = self.child(pointer, i)?;
            let row = self.array(row, &at)?;
            if row.len() != dim {
                return Err((self.shape)(TaskProductShapeRefusal {
                    pointer: at,
                    reason: TaskProductShapeReason::NotCanonical,
                }));
            }
            for (j, value) in row.iter().enumerate() {
                let at = self.child(&at, j)?;
                cells.push(self.bound(value, &at)?);
            }
        }
        let shape = self.shape;
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| {
                    crate::certificate::zone::Zone::from_matrix_with(dim, cells, r, |_| {
                        ScalarStep::Shape(shape(TaskProductShapeRefusal {
                            pointer: pointer.to_owned(),
                            reason: TaskProductShapeReason::NotCanonical,
                        }))
                    })
                })
                .map_err(|error| scalar_error(error, self.stop)),
            None => {
                match crate::certificate::zone::Zone::from_matrix(dim, cells, &Self::legacy_route())
                {
                    Ok(zone) => Ok(zone),
                    Err(crate::certificate::zone::ZoneError::Stopped(stop)) => {
                        Err(self.halt(stop, pointer))
                    }
                    Err(_) => Err(shape(TaskProductShapeRefusal {
                        pointer: pointer.to_owned(),
                        reason: TaskProductShapeReason::NotCanonical,
                    })),
                }
            }
        }
    }

    pub(crate) fn object<'v>(
        &mut self,
        value: &'v Value,
        pointer: &str,
        required: &[&str],
        optional: &[&str],
    ) -> Result<&'v Map<String, Value>, E> {
        self.poll(pointer)?;
        if let Some(map) = value.as_object() {
            for _ in map.keys() {
                self.poll(pointer)?;
            }
        }
        super::object(value, pointer, required, optional).map_err(self.shape)
    }

    pub(crate) fn array<'v>(&mut self, value: &'v Value, pointer: &str) -> Result<&'v [Value], E> {
        self.poll(pointer)?;
        super::array(value, pointer).map_err(self.shape)
    }

    pub(crate) fn vec<T>(&mut self, len: usize, pointer: &str) -> Result<Vec<T>, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_vec(len))
                .map_err(self.stop),
            None => Ok(Vec::with_capacity(len)),
        }
    }

    pub(crate) fn text(&mut self, text: &str, pointer: &str) -> Result<String, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_text(text))
                .map_err(self.stop),
            None => Ok(text.to_owned()),
        }
    }

    pub(crate) fn read_text(&mut self, value: &Value, pointer: &str) -> Result<String, E> {
        self.poll(pointer)?;
        let text = value.as_str().ok_or_else(|| {
            (self.shape)(TaskProductShapeRefusal {
                pointer: pointer.to_owned(),
                reason: TaskProductShapeReason::WrongKind,
            })
        })?;
        if text.is_empty() {
            return Err((self.shape)(TaskProductShapeRefusal {
                pointer: pointer.to_owned(),
                reason: TaskProductShapeReason::NotCanonical,
            }));
        }
        self.text(text, pointer)
    }

    pub(crate) fn count(&mut self, value: &Value, pointer: &str) -> Result<u64, E> {
        self.poll(pointer)?;
        super::count(value, pointer).map_err(self.shape)
    }

    pub(crate) fn integer(&mut self, value: &Value, pointer: &str) -> Result<Integer, E> {
        let Some(r) = self.references.as_deref_mut() else {
            return match super::integer(value, pointer, &Self::legacy_route()) {
                Ok(read) => read.map_err(self.shape),
                Err(stop) => Err(self.halt(stop, pointer)),
            };
        };
        let shape = self.shape;
        let result = r
            .resource_suffix(pointer, |r| {
                r.resource_work(0)?;
                let Some(text) = value.as_str() else {
                    return Ok(None);
                };
                r.resource_integer(text)
            })
            .map_err(self.stop)?;
        result.ok_or_else(|| {
            shape(TaskProductShapeRefusal {
                pointer: pointer.to_owned(),
                reason: if value.is_string() {
                    TaskProductShapeReason::NotCanonical
                } else {
                    TaskProductShapeReason::WrongKind
                },
            })
        })
    }

    pub(crate) fn decimal(&mut self, value: &Integer, pointer: &str) -> Result<String, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_decimal(value))
                .map_err(self.stop),
            None => {
                let route = Self::legacy_route();
                value
                    .to_decimal_text(route.bounds(), route.storage())
                    .map(|text| text.as_str().to_owned())
                    .map_err(|stop| self.halt(stop, pointer))
            }
        }
    }

    pub(crate) fn rational(&mut self, value: &Value, pointer: &str) -> Result<Rational, E> {
        match self.references.as_deref_mut() {
            Some(r) => {
                let shape = self.shape;
                r.resource_suffix(pointer, |r| {
                    RationalObject::read_with(value, r, |defect| {
                        ScalarStep::Shape(shape(shared_defect(pointer, defect)))
                    })
                })
                .map_err(|error| scalar_error(error, self.stop))
            }
            None => match super::rational(value, pointer, &Self::legacy_route()) {
                Ok(read) => read.map_err(self.shape),
                Err(stop) => Err(self.halt(stop, pointer)),
            },
        }
    }

    pub(crate) fn rational_value(&mut self, value: &Rational, pointer: &str) -> Result<Value, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| RationalObject::value_with(value, r))
                .map_err(self.stop),
            None => {
                let route = Self::legacy_route();
                RationalObject::value(value, route.bounds(), route.storage())
                    .map_err(|stop| self.halt(stop, pointer))
            }
        }
    }

    pub(crate) fn bound(
        &mut self,
        value: &Value,
        pointer: &str,
    ) -> Result<Option<(Integer, bool)>, E> {
        if value.is_object() {
            self.object(value, pointer, &DbmBound::MEMBERS, &[])?;
        }
        match self.references.as_deref_mut() {
            Some(r) => {
                let shape = self.shape;
                r.resource_suffix(pointer, |r| {
                    DbmBound::read_with(value, r, |defect| {
                        ScalarStep::Shape(shape(shared_defect(pointer, defect)))
                    })
                })
                .map(|bound| bound.0)
                .map_err(|error| scalar_error(error, self.stop))
            }
            None => {
                let route = Self::legacy_route();
                match DbmBound::read(value, route.bounds(), route.storage()) {
                    Ok(read) => read
                        .map(|bound| bound.0)
                        .map_err(|defect| (self.shape)(shared_defect(pointer, defect))),
                    Err(stop) => Err(self.halt(stop, pointer)),
                }
            }
        }
    }

    pub(crate) fn bound_value(
        &mut self,
        value: Option<(&Integer, bool)>,
        pointer: &str,
    ) -> Result<Value, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| DbmBound::value_with(value, r))
                .map_err(self.stop),
            None => {
                let route = Self::legacy_route();
                let bound = match value {
                    Some((integer, strict)) => Some((
                        integer
                            .checked_copy(route.bounds(), route.storage())
                            .map_err(|stop| self.halt(stop, pointer))?,
                        strict,
                    )),
                    None => None,
                };
                DbmBound(bound)
                    .value(route.bounds(), route.storage())
                    .map_err(|stop| self.halt(stop, pointer))
            }
        }
    }

    pub(crate) fn state(&mut self, value: &Value, pointer: &str) -> Result<StateKey, E> {
        match self.references.as_deref_mut() {
            Some(r) => {
                let shape = self.shape;
                r.resource_suffix(pointer, |r| {
                    StateLocus::read_with(value, r, |defect| {
                        ScalarStep::Shape(shape(shared_defect(pointer, defect)))
                    })
                })
                .map(StateLocus::into_key)
                .map_err(|error| scalar_error(error, self.stop))
            }
            None => StateLocus::read(value)
                .map(StateLocus::into_key)
                .map_err(|defect| (self.shape)(shared_defect(pointer, defect))),
        }
    }

    pub(crate) fn state_value(&mut self, value: &StateKey, pointer: &str) -> Result<Value, E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| StateLocus::value_with(value, r))
                .map_err(self.stop),
            None => Ok(
                serde_json::to_value(StateLocus::from(value)).expect("a state locus serializes")
            ),
        }
    }

    pub(crate) fn put(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: Value,
        pointer: &str,
    ) -> Result<(), E> {
        match self.references.as_deref_mut() {
            Some(r) => r
                .resource_suffix(pointer, |r| r.resource_put(map, name, value))
                .map_err(self.stop),
            None => {
                map.insert(name.to_owned(), value);
                Ok(())
            }
        }
    }

    pub(crate) fn put_text(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        text: &str,
        pointer: &str,
    ) -> Result<(), E> {
        let at = self.child(pointer, name)?;
        let text = self.text(text, &at)?;
        self.put(map, name, Value::String(text), &at)
    }

    pub(crate) fn put_integer(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: &Integer,
        pointer: &str,
    ) -> Result<(), E> {
        let at = self.child(pointer, name)?;
        let text = self.decimal(value, &at)?;
        self.put(map, name, Value::String(text), &at)
    }

    pub(crate) fn put_rational(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: &Rational,
        pointer: &str,
    ) -> Result<(), E> {
        let at = self.child(pointer, name)?;
        let value = self.rational_value(value, &at)?;
        self.put(map, name, value, &at)
    }

    pub(crate) fn put_count(
        &mut self,
        map: &mut Map<String, Value>,
        name: &str,
        value: u64,
        pointer: &str,
    ) -> Result<(), E> {
        let at = self.child(pointer, name)?;
        self.poll(&at)?;
        self.put(map, name, Value::from(value), &at)
    }

    pub(crate) fn enumerated<T: Copy>(
        &mut self,
        value: &Value,
        pointer: &str,
        values: &[(&str, T)],
    ) -> Result<T, E> {
        self.poll(pointer)?;
        if value.is_string() {
            for _ in values {
                self.poll(pointer)?;
            }
        }
        super::enumerated(value, pointer, values).map_err(self.shape)
    }

    pub(crate) fn child(
        &mut self,
        pointer: &str,
        name: impl std::fmt::Display,
    ) -> Result<String, E> {
        // The index/name is a bounded native scalar or a declared field name.
        // Account its complete formatted path before returning the owned text.
        let mut count = Count(0);
        use std::fmt::Write as _;
        if write!(&mut count, "{pointer}/{name}").is_err() {
            return Err(match self.references.as_deref_mut() {
                Some(r) => (self.stop)(r.resource_overflow()),
                None => (self.shape)(TaskProductShapeRefusal {
                    pointer: pointer.to_owned(),
                    reason: TaskProductShapeReason::NotCanonical,
                }),
            });
        }
        if let Some(r) = self.references.as_deref_mut() {
            r.resource_work(0).map_err(self.stop)?;
            r.resource_reserve(count.0).map_err(self.stop)?;
            let mut text = String::new();
            text.try_reserve_exact(count.0)
                .map_err(|_| (self.stop)(r.resource_allocation(count.0)))?;
            write!(&mut text, "{pointer}/{name}").expect("an admitted string write cannot fail");
            Ok(text)
        } else {
            Ok(child(pointer, name))
        }
    }
}

enum ScalarStep<E> {
    Reference(crate::ReferenceCodecError),
    Shape(E),
}
impl<E> From<crate::ReferenceCodecError> for ScalarStep<E> {
    fn from(error: crate::ReferenceCodecError) -> Self {
        Self::Reference(error)
    }
}
fn scalar_error<E>(error: ScalarStep<E>, stop: fn(crate::ReferenceCodecError) -> E) -> E {
    match error {
        ScalarStep::Reference(error) => stop(error),
        ScalarStep::Shape(error) => error,
    }
}

struct Count(usize);
impl std::fmt::Write for Count {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.0 = self.0.checked_add(text.len()).ok_or(std::fmt::Error)?;
        Ok(())
    }
}
