// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project the structure of Exact's admitted canonical JSON spelling.

use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};

use super::{capacity, Emit, Occurrence, Position, TransportError};
use crate::shape::{Shape, SumDeclaration};
use crate::term::{Program, ShapeId};
use crate::visit::Edge;

#[derive(Clone, Copy)]
enum Container {
    Array(ShapeId),
    Object { key: ShapeId, value: ShapeId },
}

struct Frame {
    owner: ShapeId,
    payload: ShapeId,
    contents: Container,
    count: usize,
    root: bool,
}

/// This cursor consumes a value already parsed and canonicalized by Exact.
/// Bytes borrowed for numbers retain their original JCS representation.
pub(super) fn walk<'value>(
    program: &Program<'_>,
    root: ShapeId,
    canonical: &'value str,
    bounds: &Bounds,
    storage: &StorageBudget,
    visit: &mut Emit<'_, 'value>,
) -> Result<(), TransportError> {
    let mut tree = Tree {
        program,
        root,
        bounds,
        storage,
        frames: Vec::new(),
        held: storage.reserve(0)?,
        tail: canonical,
    };
    tree.start(root, None, visit)?;
    while let Some(frame) = tree.frames.last() {
        bounds.poll()?;
        let index = frame.count;
        let close = match frame.contents {
            Container::Array(_) => b']',
            Container::Object { .. } => b'}',
        };
        if tree.tail.as_bytes().first() == Some(&close) {
            tree.tail = &tree.tail[1..];
            let frame = tree.frames.pop().expect("current JSON frame");
            visit(Occurrence::Count(frame.count))?;
            visit(Occurrence::Exit(frame.payload))?;
            if !frame.root {
                visit(Occurrence::Exit(frame.owner))?;
            }
            continue;
        }
        let contents = frame.contents;
        if index != 0 {
            tree.take(",")?;
        }
        let frame = tree.frames.last_mut().expect("current JSON frame");
        frame.count = index.checked_add(1).ok_or_else(capacity)?;
        match contents {
            Container::Array(elem) => tree.start(
                elem,
                Some(Position {
                    edge: Edge::Element,
                    index,
                }),
                visit,
            )?,
            Container::Object { key, value } => {
                tree.string(
                    key,
                    Position {
                        edge: Edge::Key,
                        index,
                    },
                    visit,
                )?;
                tree.take(":")?;
                tree.start(
                    value,
                    Some(Position {
                        edge: Edge::Value,
                        index,
                    }),
                    visit,
                )?;
            }
        }
    }
    if !tree.tail.is_empty() {
        return Err(TransportError::Domain(root));
    }
    Ok(())
}

struct Tree<'program, 'source, 'value> {
    program: &'program Program<'source>,
    root: ShapeId,
    bounds: &'program Bounds,
    storage: &'program StorageBudget,
    frames: Vec<Frame>,
    held: StorageLease,
    tail: &'value str,
}

impl<'value> Tree<'_, '_, 'value> {
    fn start(
        &mut self,
        shape: ShapeId,
        position: Option<Position>,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        let invalid = || TransportError::Domain(shape);
        let root = position.is_none();
        let Some(Shape::Sum {
            declaration: SumDeclaration::Json,
            arms,
        }) = self.program.shape(shape)
        else {
            return Err(invalid());
        };
        let first = *self.tail.as_bytes().first().ok_or_else(invalid)?;
        let ordinal = match first {
            b'n' => 0,
            b'f' | b't' => 1,
            b'-' | b'0'..=b'9' => 2,
            b'"' => 3,
            b'[' => 4,
            b'{' => 5,
            _ => return Err(invalid()),
        };
        let arm = arms.get(ordinal).ok_or_else(invalid)?;
        if position.is_some() {
            visit(Occurrence::Enter(shape, position))?;
        }
        visit(Occurrence::Arm(arm.tag()))?;
        if ordinal == 0 {
            self.take("null")?;
        } else {
            let [field] = arm.payload() else {
                return Err(invalid());
            };
            let payload = field.shape();
            let position = Position {
                edge: Edge::Payload(arm.tag(), field.name()),
                index: 0,
            };
            visit(Occurrence::Field(field.name(), super::FieldState::Present))?;
            match ordinal {
                1 => {
                    let boolean = first == b't';
                    self.take(if boolean { "true" } else { "false" })?;
                    visit(Occurrence::Enter(payload, Some(position)))?;
                    visit(Occurrence::JsonBoolean(boolean))?;
                    visit(Occurrence::Exit(payload))?;
                }
                2 => {
                    let mut len = 0;
                    for byte in self.tail.bytes() {
                        self.bounds.poll()?;
                        if !matches!(byte, b'0'..=b'9' | b'-' | b'+' | b'.' | b'e') {
                            break;
                        }
                        len += 1;
                    }
                    let (number, tail) = self.tail.split_at(len);
                    self.tail = tail;
                    visit(Occurrence::Enter(payload, Some(position)))?;
                    visit(Occurrence::JsonNumber(number))?;
                    visit(Occurrence::Exit(payload))?;
                }
                3 => self.string(payload, position, visit)?,
                4 | 5 => {
                    let contents = match self.program.shape(payload) {
                        Some(Shape::Seq { elem, .. }) if ordinal == 4 => Container::Array(*elem),
                        Some(Shape::Map { key, val, .. }) if ordinal == 5 => Container::Object {
                            key: *key,
                            value: *val,
                        },
                        _ => return Err(invalid()),
                    };
                    self.tail = &self.tail[1..];
                    visit(Occurrence::Enter(payload, Some(position)))?;
                    self.push(Frame {
                        owner: shape,
                        payload,
                        contents,
                        count: 0,
                        root,
                    })?;
                    return Ok(());
                }
                _ => return Err(invalid()),
            }
        }
        if position.is_some() {
            visit(Occurrence::Exit(shape))?;
        }
        Ok(())
    }

    fn string(
        &mut self,
        shape: ShapeId,
        position: Position,
        visit: &mut Emit<'_, 'value>,
    ) -> Result<(), TransportError> {
        let invalid = || TransportError::Domain(shape);
        let Some(Shape::Seq { elem, .. }) = self.program.shape(shape) else {
            return Err(invalid());
        };
        self.take("\"")?;
        visit(Occurrence::Enter(shape, Some(position)))?;
        let mut index = 0;
        loop {
            self.bounds.poll()?;
            let character = self.tail.chars().next().ok_or_else(invalid)?;
            self.tail = &self.tail[character.len_utf8()..];
            let character = match character {
                '"' => break,
                '\\' => self.escape(shape)?,
                other => other,
            };
            visit(Occurrence::Enter(
                *elem,
                Some(Position {
                    edge: Edge::Element,
                    index,
                }),
            ))?;
            visit(Occurrence::Unicode(character))?;
            visit(Occurrence::Exit(*elem))?;
            index += 1;
        }
        visit(Occurrence::Count(index))?;
        visit(Occurrence::Exit(shape))?;
        Ok(())
    }

    fn escape(&mut self, shape: ShapeId) -> Result<char, TransportError> {
        let invalid = || TransportError::Domain(shape);
        let byte = *self.tail.as_bytes().first().ok_or_else(invalid)?;
        self.tail = self.tail.get(1..).ok_or_else(invalid)?;
        Ok(match byte {
            b'"' => '"',
            b'\\' => '\\',
            b'b' => '\u{0008}',
            b'f' => '\u{000c}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                // Canonical JCS escapes only control characters this way.
                let hex = self.tail.get(..4).ok_or_else(invalid)?;
                let value = u32::from_str_radix(hex, 16).map_err(|_| invalid())?;
                self.tail = &self.tail[4..];
                char::from_u32(value).ok_or_else(invalid)?
            }
            _ => return Err(invalid()),
        })
    }

    fn take(&mut self, prefix: &str) -> Result<(), TransportError> {
        self.tail = self
            .tail
            .strip_prefix(prefix)
            .ok_or(TransportError::Domain(self.root))?;
        Ok(())
    }

    fn push(&mut self, frame: Frame) -> Result<(), Stop> {
        super::push(&mut self.frames, &mut self.held, self.storage, frame)
    }
}
