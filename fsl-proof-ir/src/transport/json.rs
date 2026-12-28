// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind Exact's active JSON events to the original checked shape edges.

use filament_exact::{
    Bounds, CheckedInvariantCause, JsonEvent, JsonObject, Refusal, SemanticStop, Stop,
    StorageBudget, StorageLease,
};

use super::{capacity, Emit, FieldState, Occurrence, Position, TransportError};
use crate::shape::{Shape, SumDeclaration};
use crate::term::{Program, ShapeId};
use crate::visit::Edge;

pub(super) fn walk<'value>(
    program: &Program<'_>,
    root: ShapeId,
    json: &'value JsonObject,
    bounds: &Bounds,
    storage: &StorageBudget,
    visit: &mut Emit<'_, 'value>,
) -> Result<(), TransportError> {
    let mut tree = Tree {
        program,
        root,
        storage,
        containers: Vec::new(),
        held: storage.reserve(0)?,
        string: None,
    };
    let mut failure = None;
    let result = json.walk_canonical(bounds, storage, |event| {
        match tree.event(event, visit) {
            Ok(()) => Ok(()),
            Err(TransportError::Stopped(stop)) => Err(stop),
            Err(error) => {
                failure = Some(error);
                // End the Exact walk immediately. The caller receives the
                // original shape error from this layer below.
                Err(Stop::Semantic(SemanticStop::Refused(
                    Refusal::CheckedInvariant {
                        cause: CheckedInvariantCause::ValueKindMismatch,
                    },
                )))
            }
        }
    });
    if let Some(error) = failure {
        return Err(error);
    }
    result?;
    Ok(())
}

struct Tree<'program, 'source> {
    program: &'program Program<'source>,
    root: ShapeId,
    storage: &'program StorageBudget,
    containers: Vec<Container>,
    held: StorageLease,
    string: Option<StringFrame>,
}

#[derive(Clone, Copy)]
struct Sum {
    shape: ShapeId,
    top: bool,
}

#[derive(Clone, Copy)]
struct Payload {
    shape: ShapeId,
    sum: Sum,
}

struct Container {
    payload: Payload,
    children: Contents,
    next: usize,
}

#[derive(Clone, Copy)]
enum Contents {
    Array(ShapeId),
    Object { key: ShapeId, value: ShapeId },
}

struct StringFrame {
    shape: ShapeId,
    elem: ShapeId,
    sum: Option<Sum>,
    next: usize,
}

impl Tree<'_, '_> {
    fn event<'value>(
        &mut self,
        event: JsonEvent<'value>,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        match event {
            JsonEvent::Null => {
                let (sum, _) = self.begin(0, visit)?;
                self.complete(sum, visit)?;
            }
            JsonEvent::Boolean(value) => {
                let payload = self.payload(1, visit)?;
                visit(Occurrence::JsonBoolean(value))?;
                self.leave(payload, visit)?;
            }
            JsonEvent::Number(value) => {
                let payload = self.payload(2, visit)?;
                visit(Occurrence::JsonNumber(value))?;
                self.leave(payload, visit)?;
            }
            JsonEvent::StringStart => {
                let payload = self.payload(3, visit)?;
                self.start_string(payload.shape, Some(payload.sum))?;
            }
            JsonEvent::KeyStart => {
                let Some(Container {
                    children: Contents::Object { key, .. },
                    next,
                    ..
                }) = self.containers.last()
                else {
                    return Err(self.invalid());
                };
                let shape = *key;
                let position = Position {
                    edge: Edge::Key,
                    index: *next,
                };
                visit(Occurrence::Enter(shape, Some(position)))?;
                self.start_string(shape, None)?;
            }
            JsonEvent::Scalar(character) => {
                let invalid = self.invalid();
                let frame = self.string.as_mut().ok_or(invalid)?;
                let position = Position {
                    edge: Edge::Element,
                    index: frame.next,
                };
                frame.next += 1;
                visit(Occurrence::Enter(frame.elem, Some(position)))?;
                visit(Occurrence::Unicode(character))?;
                visit(Occurrence::Exit(frame.elem))?;
            }
            JsonEvent::StringEnd(count) => {
                let frame = self.string.take().ok_or_else(|| self.invalid())?;
                if frame.next != count {
                    return Err(TransportError::Cardinality(frame.shape));
                }
                visit(Occurrence::Count(count))?;
                visit(Occurrence::Exit(frame.shape))?;
                if let Some(sum) = frame.sum {
                    self.complete(sum, visit)?;
                }
            }
            JsonEvent::ArrayStart | JsonEvent::ObjectStart => self.open(event, visit)?,
            JsonEvent::ArrayEnd(count) | JsonEvent::ObjectEnd(count) => {
                let frame = self.containers.pop().ok_or_else(|| self.invalid())?;
                let object = matches!(event, JsonEvent::ObjectEnd(_));
                if matches!(frame.children, Contents::Object { .. }) != object {
                    return Err(TransportError::Domain(frame.payload.shape));
                }
                if frame.next != count {
                    return Err(TransportError::Cardinality(frame.payload.shape));
                }
                visit(Occurrence::Count(count))?;
                self.leave(frame.payload, visit)?;
            }
        }
        Ok(())
    }

    fn invalid(&self) -> TransportError {
        TransportError::Domain(self.root)
    }

    fn begin<'value>(
        &self,
        ordinal: usize,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(Sum, Option<ShapeId>), TransportError> {
        let child = self.containers.last().map(|container| {
            let (shape, edge) = match container.children {
                Contents::Array(elem) => (elem, Edge::Element),
                Contents::Object { value, .. } => (value, Edge::Value),
            };
            (
                shape,
                Position {
                    edge,
                    index: container.next,
                },
            )
        });
        let shape = child.map_or(self.root, |(shape, _)| shape);
        let Some(Shape::Sum {
            declaration: SumDeclaration::Json,
            arms,
        }) = self.program.shape(shape)
        else {
            return Err(TransportError::Domain(shape));
        };
        let arm = arms
            .get(ordinal)
            .ok_or(TransportError::Discriminant(shape))?;
        if let Some((_, position)) = child {
            visit(Occurrence::Enter(shape, Some(position)))?;
        }
        visit(Occurrence::Arm(arm.tag()))?;
        let payload = match arm.payload() {
            [] => None,
            [field] => {
                visit(Occurrence::Field(field.name(), FieldState::Present))?;
                visit(Occurrence::Enter(
                    field.shape(),
                    Some(Position {
                        edge: Edge::Payload(arm.tag(), field.name()),
                        index: 0,
                    }),
                ))?;
                Some(field.shape())
            }
            _ => return Err(TransportError::Discriminant(shape)),
        };
        Ok((
            Sum {
                shape,
                top: child.is_none(),
            },
            payload,
        ))
    }

    fn payload<'value>(
        &self,
        ordinal: usize,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<Payload, TransportError> {
        let (sum, shape) = self.begin(ordinal, visit)?;
        let shape = shape.ok_or(TransportError::Discriminant(sum.shape))?;
        Ok(Payload { shape, sum })
    }

    fn open<'value>(
        &mut self,
        event: JsonEvent<'value>,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        let object = matches!(event, JsonEvent::ObjectStart);
        let payload = self.payload(if object { 5 } else { 4 }, visit)?;
        let children = match self.program.shape(payload.shape) {
            Some(Shape::Seq { elem, .. }) if !object => Contents::Array(*elem),
            Some(Shape::Map { key, val, .. }) if object => Contents::Object {
                key: *key,
                value: *val,
            },
            _ => return Err(TransportError::Domain(payload.shape)),
        };
        super::push(
            &mut self.containers,
            &mut self.held,
            self.storage,
            Container {
                payload,
                children,
                next: 0,
            },
        )?;
        Ok(())
    }

    fn start_string(&mut self, shape: ShapeId, sum: Option<Sum>) -> Result<(), TransportError> {
        let Some(Shape::Seq { elem, .. }) = self.program.shape(shape) else {
            return Err(TransportError::Domain(shape));
        };
        self.string = Some(StringFrame {
            shape,
            elem: *elem,
            sum,
            next: 0,
        });
        Ok(())
    }

    fn leave<'value>(
        &mut self,
        payload: Payload,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        visit(Occurrence::Exit(payload.shape))?;
        self.complete(payload.sum, visit)
    }

    fn complete<'value>(
        &mut self,
        sum: Sum,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        if !sum.top {
            visit(Occurrence::Exit(sum.shape))?;
        }
        if let Some(parent) = self.containers.last_mut() {
            parent.next = parent.next.checked_add(1).ok_or_else(capacity)?;
        }
        Ok(())
    }
}
