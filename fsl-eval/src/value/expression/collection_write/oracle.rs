// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356 Behavior 11 (TC-902), E40: the recursive body of
//! [`Walk::occurrences`](super::Walk::occurrences) that the iterative walk
//! replaced, kept verbatim (adapted only to compile) as the oracle the walk
//! is compared with, and the log of the evaluator calls a walk makes.
//!
//! Only a test build has it (`test-support`). [`recursive`] runs a closure
//! with the oracle standing in for the walk on the calling thread, and
//! [`logged`] collects the evaluations the walk (or the oracle) makes, in
//! order.

use super::{Occurrence, Provenance, Short, Walk};
use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::node::NodeKind;
use filament_checked::node::Visit;
use filament_checked::CheckedNode;
use filament_exact::Value;
use std::cell::{Cell, RefCell};

thread_local! {
    static RECURSIVE: Cell<bool> = const { Cell::new(false) };
    static LOG: RefCell<Option<Vec<String>>> = const { RefCell::new(None) };
}

/// `run` with the recursive oracle in place of the iterative walk.
pub fn recursive<T>(run: impl FnOnce() -> T) -> T {
    let before = RECURSIVE.with(|flag| flag.replace(true));
    let result = run();
    RECURSIVE.with(|flag| flag.set(before));
    result
}

/// `run`, and the evaluations it made: each one's node and frame, in order.
pub fn logged<T>(run: impl FnOnce() -> T) -> (T, Vec<String>) {
    LOG.with(|log| *log.borrow_mut() = Some(Vec::new()));
    let result = run();
    let log = LOG.with(|log| log.borrow_mut().take()).unwrap_or_default();
    (result, log)
}

pub(super) fn is_recursive() -> bool {
    RECURSIVE.with(Cell::get)
}

/// Notes that the walk evaluates `node` over `frame`.
pub(super) fn note(node: &CheckedNode<'_>, frame: &[Option<Value>]) {
    LOG.with(|log| {
        if let Some(log) = log.borrow_mut().as_mut() {
            log.push(format!("{:?} over {frame:?}", node.kind()));
        }
    });
}

impl Walk<'_, '_, '_, '_> {
    /// The recursive body [`Walk::occurrences`] replaced.
    pub(super) fn occurrences_recursive(
        &mut self,
        written: &CheckedClockWritten,
        node: CheckedNode<'_>,
    ) -> Result<Vec<Occurrence>, Short> {
        let shape = || Short::Fault("collection-write-shape");
        match (written, node.kind()) {
            (CheckedClockWritten::Field { pre: false, .. }, _) => Err(Short::PostState),
            (CheckedClockWritten::Field { field, pre: true }, _) => {
                let Value::Collection(collection) = self.value(node)? else {
                    return Err(shape());
                };
                collection
                    .elements()
                    .iter()
                    .enumerate()
                    .map(|(slot, element)| {
                        Ok((
                            self.copy(element)?,
                            Provenance::Carried {
                                field: field.clone(),
                                slot,
                            },
                        ))
                    })
                    .collect()
            }
            (
                CheckedClockWritten::Literal { occurrences, .. },
                NodeKind::Collection { elements, .. },
            ) => {
                if occurrences.len() != elements.len() {
                    return Err(shape());
                }
                occurrences
                    .iter()
                    .zip(elements)
                    .map(|(written, element)| self.element(written, node.at(*element)))
                    .collect()
            }
            (CheckedClockWritten::Flatten(inner), NodeKind::Flatten(operand)) => {
                let operand = node.at(*operand);
                let (
                    CheckedClockWritten::Literal { occurrences, .. },
                    NodeKind::Collection { elements, .. },
                ) = (&**inner, operand.kind())
                else {
                    return Err(shape());
                };
                if occurrences.len() != elements.len() {
                    return Err(shape());
                }
                let mut flat = Vec::new();
                for (written, element) in occurrences.iter().zip(elements) {
                    flat.extend(self.occurrences_recursive(written, operand.at(*element))?);
                }
                Ok(flat)
            }
            (CheckedClockWritten::Convert(inner), NodeKind::ConvertCollection { operand, .. }) => {
                self.occurrences_recursive(inner, node.at(*operand))
            }
            (
                CheckedClockWritten::Filter(source),
                NodeKind::Query {
                    visit: Visit::Filter,
                    slot,
                    source: from,
                    body,
                    ..
                },
            ) => {
                let mut kept = Vec::new();
                for (value, provenance) in self.occurrences_recursive(source, node.at(*from))? {
                    if matches!(
                        self.bound(*slot, self.copy(&value)?, |walk| walk.value(node.at(*body)))?,
                        Value::Boolean(true)
                    ) {
                        kept.push((value, provenance));
                    }
                }
                Ok(kept)
            }
            (
                CheckedClockWritten::Map { source, body },
                NodeKind::Query {
                    visit: Visit::Map,
                    slot,
                    source: from,
                    body: mapped,
                    ..
                },
            ) => {
                let mut out = Vec::new();
                for (value, provenance) in self.occurrences_recursive(source, node.at(*from))? {
                    self.carried.push((*slot, provenance));
                    let element =
                        self.bound(*slot, value, |walk| walk.element(body, node.at(*mapped)));
                    self.carried.pop();
                    out.push(element?);
                }
                Ok(out)
            }
            _ => Err(shape()),
        }
    }
}
