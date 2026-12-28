// SPDX-License-Identifier: AGPL-3.0-or-later
//! One ordered, stack-safe traversal of a sealed semantic shape.

use filament_exact::{Bounds, PhysicalStop, Stop, StorageBudget};

use crate::shape::{Shape, Tag};
use crate::term::{FieldId, Program, ShapeId};

/// One edge of the source shape.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Edge {
    /// A product field, in declaration order.
    Field(FieldId),
    /// An active arm, including an arm with no payload.
    Arm(Tag),
    /// A field of the selected arm's payload.
    Payload(Tag, FieldId),
    /// A repeated element.
    Element,
    /// A map key, visited before its value.
    Key,
    /// The map's associated value.
    Value,
    /// An object of the original population.
    PopulationObject,
    /// A field of an allowed concrete population object.
    PopulationField(FieldId),
    /// A declared population relationship.
    PopulationRelationship(usize),
}

/// An event from the ordered shape walk.
#[derive(Debug)]
pub enum Event<'a> {
    /// Enter a semantic node.
    Enter(ShapeId, &'a Shape<'a>),
    /// Visit an ordered edge before descending.
    Edge(Edge, Option<ShapeId>),
    /// An edge closed a recursive cycle through a currently active node.
    Recursive(ShapeId),
    /// Leave a semantic node.
    Exit(ShapeId),
}

/// The walk could not read the original shape or its execution owner stopped.
#[derive(Debug)]
pub enum VisitRefusal {
    /// A root or child ID does not belong to this program.
    ForeignShape(ShapeId),
    /// The original scoped operation stopped.
    Stopped(Stop),
}

#[derive(Default)]
pub(crate) struct Edges {
    position: usize,
    payload: Option<usize>,
}

impl Edges {
    pub(crate) fn next(&mut self, shape: &Shape<'_>) -> Option<(Edge, Option<ShapeId>)> {
        let position = self.position;
        let (edge, child) = match shape {
            Shape::Bool | Shape::Scalar(_) | Shape::Tag(_) | Shape::Ref(_) => return None,
            Shape::Product { fields, .. } => {
                let field = fields.get(position)?;
                (Edge::Field(field.name()), Some(field.shape()))
            }
            Shape::Sum { arms, .. } => {
                let mut arm = arms.get(position)?;
                if let Some(payload) = self.payload {
                    if let Some(field) = arm.payload().get(payload) {
                        self.payload = Some(payload + 1);
                        return Some((Edge::Payload(arm.tag(), field.name()), Some(field.shape())));
                    }
                    self.position += 1;
                    arm = arms.get(self.position)?;
                }
                self.payload = Some(0);
                return Some((Edge::Arm(arm.tag()), None));
            }
            Shape::Seq { elem, .. } => (position == 0).then_some((Edge::Element, Some(*elem)))?,
            Shape::Map { key, val, .. } => [(Edge::Key, Some(*key)), (Edge::Value, Some(*val))]
                .get(position)
                .copied()?,
            Shape::Population {
                object,
                objects,
                relationships,
                ..
            } => {
                if position == 0 {
                    (Edge::PopulationObject, Some(*object))
                } else {
                    loop {
                        let Some(object) = objects.get(self.position - 1) else {
                            let relation = self.position - 1 - objects.len();
                            relationships.get(relation)?;
                            break (Edge::PopulationRelationship(relation), None);
                        };
                        let field = self.payload.unwrap_or_default();
                        if let Some(member) = object.fields().get(field) {
                            self.payload = Some(field + 1);
                            return Some((
                                Edge::PopulationField(member.name()),
                                Some(member.shape()),
                            ));
                        }
                        self.position += 1;
                        self.payload = None;
                    }
                }
            }
        };
        self.position += 1;
        Some((edge, child))
    }
}

/// The original ordered edges of one shape, without following child IDs.
///
/// A sum yields each arm before its payload. Repeated elements and entries
/// yield their single schema edge regardless of their eventual cardinality.
pub fn edges<'a>(shape: &'a Shape<'_>) -> impl Iterator<Item = (Edge, Option<ShapeId>)> + 'a {
    let mut edges = Edges::default();
    std::iter::from_fn(move || edges.next(shape))
}

struct Frame {
    shape: ShapeId,
    edges: Edges,
}

/// Walk ordered fields, arms, elements and keys without using the Rust call stack.
///
/// A back edge reports recursion without needing a physical encoding or
/// following a runtime reference. The caller retains the original proof owners.
pub fn walk<'a>(
    program: &'a Program<'a>,
    root: ShapeId,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut event: impl FnMut(Event<'a>) -> Result<(), Stop>,
) -> Result<(), VisitRefusal> {
    bounds.poll().map_err(VisitRefusal::Stopped)?;
    let shape = program
        .shape(root)
        .ok_or(VisitRefusal::ForeignShape(root))?;
    let count = program.shapes().len();
    let bytes = count
        .checked_mul(std::mem::size_of::<Frame>() + std::mem::size_of::<bool>())
        .ok_or(VisitRefusal::Stopped(Stop::Physical(
            PhysicalStop::Capacity {
                requested: filament_exact::Needed::Unrepresentable,
            },
        )))?;
    let _held = storage
        .reserve(bytes as u64)
        .map_err(VisitRefusal::Stopped)?;
    let allocation = |_| {
        VisitRefusal::Stopped(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: bytes,
        }))
    };
    let mut stack = Vec::new();
    stack.try_reserve_exact(count).map_err(allocation)?;
    let mut active = Vec::new();
    active.try_reserve_exact(count).map_err(allocation)?;
    active.resize(count, false);
    bounds.poll().map_err(VisitRefusal::Stopped)?;
    event(Event::Enter(root, shape)).map_err(VisitRefusal::Stopped)?;
    active[root.ordinal() as usize] = true;
    stack.push(Frame {
        shape: root,
        edges: Edges::default(),
    });

    while let Some(frame) = stack.last_mut() {
        bounds.poll().map_err(VisitRefusal::Stopped)?;
        let id = frame.shape;
        let shape = program.shape(id).ok_or(VisitRefusal::ForeignShape(id))?;
        match frame.edges.next(shape) {
            None => {
                active[id.ordinal() as usize] = false;
                stack.pop();
                event(Event::Exit(id)).map_err(VisitRefusal::Stopped)?;
            }
            Some((edge, child)) => {
                event(Event::Edge(edge, child)).map_err(VisitRefusal::Stopped)?;
                let Some(child) = child else { continue };
                let shape = program
                    .shape(child)
                    .ok_or(VisitRefusal::ForeignShape(child))?;
                if active[child.ordinal() as usize] {
                    event(Event::Recursive(child)).map_err(VisitRefusal::Stopped)?;
                } else {
                    active[child.ordinal() as usize] = true;
                    event(Event::Enter(child, shape)).map_err(VisitRefusal::Stopped)?;
                    stack.push(Frame {
                        shape: child,
                        edges: Edges::default(),
                    });
                }
            }
        }
    }
    bounds.poll().map_err(VisitRefusal::Stopped)
}
