// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "Collection-valued writes", executed: the collection a
//! postcondition conjunct `self.f = E` writes, computed from the pre-state,
//! and the provenance of each of its slots (FSpec FR-181 "Timed subjects":
//! a carried clock moves with its element, a fresh one takes its literal's
//! constant).
//!
//! The written collection is evaluated whole, and each occurrence of `E` is
//! walked beside its checked [`CheckedClockWritten`] record to say where it comes from.
//! Which occurrence each slot of the result is, the caller decides by value
//! (see [`WrittenCollection::Computed`]).

use filament_checked::model::timed::CheckedClockWritten;
use filament_checked::model::timed::ClockId;
use filament_checked::node::{Connective, NodeKind, Visit};
use filament_checked::CheckedGraph;
use filament_checked::CheckedNode;
use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, Rational, Stop, Value};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::EqualityOperator;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use std::marker::PhantomData;

use super::evaluate::{Machine, PreObservation};
use super::{CallFailure, ClauseSetup};
use crate::context::EvalContext;

#[cfg(feature = "test-support")]
pub mod oracle;

/// Where one slot of a written collection comes from.
#[derive(Debug, Eq, PartialEq)]
pub enum Provenance {
    /// Carried from the slot `slot` of the pre-state collection `field` of
    /// the receiver: its clocks keep their values.
    Carried {
        /// The receiver's collection field.
        field: String,
        /// The slot in the pre-state.
        slot: usize,
    },
    /// Fresh, each clock at its literal's constant.
    Fresh(Vec<(ClockId, Rational)>),
}

impl Provenance {
    /// A copy of this provenance, each clock constant copied under `bounds`
    /// and `storage`.
    pub(crate) fn checked_copy(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(match self {
            Self::Carried { field, slot } => Self::Carried {
                field: field.clone(),
                slot: *slot,
            },
            Self::Fresh(clocks) => Self::Fresh(copy_clocks(clocks, bounds, storage)?),
        })
    }
}

/// A copy of `clocks`, each constant copied under `bounds` and `storage`.
fn copy_clocks(
    clocks: &[(ClockId, Rational)],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<(ClockId, Rational)>, Stop> {
    let mut copied = Vec::new();
    copied.try_reserve_exact(clocks.len()).map_err(|_| {
        super::s6a::separation::allocation_stop::<(ClockId, Rational)>(clocks.len())
    })?;
    for (clock, constant) in clocks {
        copied.push((*clock, constant.checked_copy(bounds, storage)?));
    }
    Ok(copied)
}

/// What a collection write writes at one pre- and post-state.
#[derive(Debug)]
pub enum WrittenCollection {
    /// The written collection and its occurrences. A slot of `value` is the
    /// occurrence it equals: the `k`-th slot equal to a value is the `k`-th
    /// occurrence equal to it, so a `Set` or `OrderedSet` keeps the first of
    /// equal occurrences and a `Bag` or `Sequence` keeps them all, by value
    /// and never by spelling.
    Computed {
        /// The written value.
        value: Box<Value>,
        /// Original reference-choice metadata of the computed right side.
        origins: ReferenceOrigins,
        /// Each occurrence of the written expression, in FR-145's visiting
        /// order: its value and provenance.
        occurrences: Vec<(Value, Provenance)>,
    },
    /// The write reads a collection it carries from in the post-state
    /// (`self.g` rather than `pre(self.g)`, FR-104), so it constrains the
    /// post-state and is no function of the pre-state (STD-493 item 28).
    ReadsPostState,
    /// An evaluation the write needs had no value.
    Undecided(Box<FamilyOutcome<Value>>),
}

/// An occurrence of the written expression: its value and provenance.
type Occurrence = (Value, Provenance);

/// Why the walk stopped short of a provenance.
enum Short {
    PostState,
    Undecided(Box<FamilyOutcome<Value>>),
    Fault(&'static str),
    Stopped(Stop),
}

impl From<Stop> for Short {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The write of `field` in `setup`'s clause, `written` its checked record.
pub(super) fn evaluate(
    package: &fsl_package_base::CheckedPackage,
    setup: &ClauseSetup<'_>,
    field: &str,
    written: &CheckedClockWritten,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<WrittenCollection>, CallFailure> {
    let Some(right) = written_side(setup.declaration.body().root(), field) else {
        return Ok(None);
    };
    let slots = setup.declaration.slots().max(setup.bindings.len());
    let mut frame: Vec<Option<Value>> = Vec::new();
    frame.try_reserve_exact(slots).map_err(|_| {
        super::bare::package_stop(super::s6a::separation::allocation_stop::<Option<Value>>(
            slots,
        ))
    })?;
    for binding in &setup.bindings {
        frame.push(Some(
            binding
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(super::bare::package_stop)?,
        ));
    }
    frame.resize_with(slots, || None);
    let mut walk = Walk {
        graph: package.checked(),
        clocks: package.clock_declaration_table(),
        setup,
        ctx,
        frame,
        carried: Vec::new(),
    };
    let result = walk
        .value_preserving::<true>(right)
        .and_then(|(value, origins)| Ok((value, origins, walk.occurrences(written, right)?)));
    let (value, origins, occurrences) = match result {
        Ok(found) => found,
        Err(Short::PostState) => return Ok(Some(WrittenCollection::ReadsPostState)),
        Err(Short::Undecided(outcome)) => return Ok(Some(WrittenCollection::Undecided(outcome))),
        Err(Short::Fault(what)) => {
            return Err(CallFailure::Fault(InternalFault::new("S6a", what)));
        }
        Err(Short::Stopped(stop)) => return Err(super::bare::package_stop(stop)),
    };
    Ok(Some(WrittenCollection::Computed {
        value: Box::new(value),
        origins,
        occurrences,
    }))
}

/// The right side of the top-level conjunct `self.field = E` of `body`.
fn written_side<'a>(body: CheckedNode<'a>, field: &str) -> Option<CheckedNode<'a>> {
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        match node.kind() {
            NodeKind::Connective(Connective::And, _, left, right) => {
                pending.push(node.at(*right));
                pending.push(node.at(*left));
            }
            NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                let left = node.at(*left);
                if let NodeKind::Attribute {
                    reference,
                    field: written,
                    ..
                } = left.kind()
                {
                    if written.name == field
                        && matches!(left.at(*reference).kind(), NodeKind::Local(0))
                    {
                        return Some(node.at(*right));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

struct Walk<'w, 'a, 'm, 'b> {
    graph: &'w CheckedGraph,
    clocks: &'w fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    setup: &'w ClauseSetup<'a>,
    ctx: &'m mut EvalContext<'b>,
    /// The clause's frame, each traversal's binder set while its body is
    /// walked.
    frame: Vec<Option<Value>>,
    /// The provenance of each bound traversal element, by binder slot.
    carried: Vec<(usize, Provenance)>,
}

impl Walk<'_, '_, '_, '_> {
    /// A copy of `value` under the context's bounds and storage.
    fn copy(&self, value: &Value) -> Result<Value, Short> {
        Ok(value.checked_copy(self.ctx.bounds(), self.ctx.builder())?)
    }

    /// `node`'s value on the current frame.
    fn value(&mut self, node: CheckedNode<'_>) -> Result<Value, Short> {
        self.value_preserving::<false>(node).map(|(value, _)| value)
    }

    fn value_preserving<const PRESERVE: bool>(
        &mut self,
        node: CheckedNode<'_>,
    ) -> Result<(Value, ReferenceOrigins), Short> {
        #[cfg(feature = "test-support")]
        oracle::note(&node, &self.frame);
        let mut frame = Vec::new();
        frame.try_reserve_exact(self.frame.len()).map_err(|_| {
            super::s6a::separation::allocation_stop::<Option<Value>>(self.frame.len())
        })?;
        for held in &self.frame {
            frame.push(held.as_ref().map(|value| self.copy(value)).transpose()?);
        }
        let graph = self.graph;
        let reads: std::collections::BTreeMap<_, _> = self
            .setup
            .declaration
            .reads()
            .map(|(location, observation)| (location.clone(), observation))
            .collect();
        let (evaluation, origins, _) = Machine::with_pre(
            graph.scope(),
            graph,
            Some(self.clocks),
            self.setup.current,
            PreObservation {
                pre_objects: self.setup.pre,
                reads: Some(&reads),
            },
            self.ctx,
            graph.dispatch_tables(),
        )
        .with_reference_origins(self.setup.reference_origins.clone())
        .run_frame_preserving::<PRESERVE>(node, frame)
        .map_err(|_| Short::Fault("collection-write-evaluation-fault"))?;
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok((value, origins)),
            other => Err(Short::Undecided(Box::new(other))),
        }
    }

    /// The occurrences of the collection `node`, checked as `written`.
    ///
    /// The written record and the expression nest together; the walk runs
    /// on [`fold`]'s heap stack, entering each operand collection in the
    /// order the record lists it and evaluating a filter's predicate or a
    /// map's body for each occurrence once the operand's occurrences are
    /// known.
    fn occurrences<'x, 'n>(
        &mut self,
        written: &'x CheckedClockWritten,
        node: CheckedNode<'n>,
    ) -> Result<Vec<Occurrence>, Short> {
        #[cfg(feature = "test-support")]
        if oracle::is_recursive() {
            return self.occurrences_recursive(written, node);
        }
        fold(
            &mut Occurrences {
                walk: self,
                nodes: PhantomData,
            },
            (written, node),
        )
    }

    /// The one occurrence the element `node`, checked as `written`, is.
    fn element(
        &mut self,
        written: &CheckedClockWritten,
        node: CheckedNode<'_>,
    ) -> Result<Occurrence, Short> {
        match (written, node.kind()) {
            (CheckedClockWritten::Element(_), NodeKind::Local(slot)) => {
                let value = self
                    .frame
                    .get(*slot)
                    .and_then(Option::as_ref)
                    .ok_or(Short::Fault("collection-write-unbound-element"))?;
                let value = self.copy(value)?;
                let provenance = self
                    .carried
                    .iter()
                    .rev()
                    .find(|(bound, _)| bound == slot)
                    .ok_or(Short::Fault("collection-write-unbound-element"))?
                    .1
                    .checked_copy(self.ctx.bounds(), self.ctx.builder())?;
                Ok((value, provenance))
            }
            (CheckedClockWritten::Fresh(clocks), NodeKind::Record { .. }) => {
                let value = self.value(node)?;
                let clocks = copy_clocks(clocks, self.ctx.bounds(), self.ctx.builder())?;
                Ok((value, Provenance::Fresh(clocks)))
            }
            _ => Err(Short::Fault("collection-write-shape")),
        }
    }

    /// `run` with the binder slot `slot` bound to `value`.
    fn bound<T>(
        &mut self,
        slot: usize,
        value: Value,
        run: impl FnOnce(&mut Self) -> Result<T, Short>,
    ) -> Result<T, Short> {
        if self.frame.len() <= slot {
            self.frame.resize_with(slot + 1, || None);
        }
        let held = self.frame.get_mut(slot).map(|held| held.replace(value));
        let result = run(self);
        if let (Some(previous), Some(held)) = (held, self.frame.get_mut(slot)) {
            *held = previous;
        }
        result
    }
}

/// What an open operand of [`Walk::occurrences`] does once its operands'
/// occurrences are known.
enum Then<'x, 'n> {
    /// Concatenate the operands' occurrences, in order.
    Flatten,
    /// Pass the one operand's occurrences on.
    Convert,
    /// Keep each occurrence whose element satisfies `body` with `slot`
    /// bound to it.
    Filter { slot: usize, body: CheckedNode<'n> },
    /// Write `body`, checked as `written`, for each occurrence, with `slot`
    /// bound to it and carrying its provenance.
    Map {
        slot: usize,
        written: &'x CheckedClockWritten,
        body: CheckedNode<'n>,
    },
}

/// [`Walk::occurrences`] as a [`Fold`] over the written record beside its
/// expression.
struct Occurrences<'s, 'w, 'a, 'm, 'b, 'x, 'n> {
    walk: &'s mut Walk<'w, 'a, 'm, 'b>,
    nodes: PhantomData<(&'x CheckedClockWritten, CheckedNode<'n>)>,
}

impl<'x, 'n> Fold for Occurrences<'_, '_, '_, '_, '_, 'x, 'n> {
    type Node = (&'x CheckedClockWritten, CheckedNode<'n>);
    type Frame = Then<'x, 'n>;
    type Out = Vec<Occurrence>;
    type Err = Short;

    fn enter(
        &mut self,
        (written, node): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Short> {
        let shape = || Short::Fault("collection-write-shape");
        match (written, node.kind()) {
            (CheckedClockWritten::Field { pre: false, .. }, _) => Err(Short::PostState),
            (CheckedClockWritten::Field { field, pre: true }, _) => {
                let Value::Collection(collection) = self.walk.value(node)? else {
                    return Err(shape());
                };
                let elements = collection.elements();
                let mut carried = Vec::new();
                carried.try_reserve_exact(elements.len()).map_err(|_| {
                    super::s6a::separation::allocation_stop::<Occurrence>(elements.len())
                })?;
                for (slot, element) in elements.iter().enumerate() {
                    carried.push((
                        self.walk.copy(element)?,
                        Provenance::Carried {
                            field: field.clone(),
                            slot,
                        },
                    ));
                }
                Ok(Entered::Done(carried))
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
                    .map(|(written, element)| self.walk.element(written, node.at(*element)))
                    .collect::<Result<_, _>>()
                    .map(Entered::Done)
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
                kids.extend(
                    occurrences
                        .iter()
                        .zip(elements)
                        .map(|(written, element)| (written, operand.at(*element))),
                );
                Ok(Entered::Open(Then::Flatten))
            }
            (CheckedClockWritten::Convert(inner), NodeKind::ConvertCollection { operand, .. }) => {
                kids.push((&**inner, node.at(*operand)));
                Ok(Entered::Open(Then::Convert))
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
                kids.push((&**source, node.at(*from)));
                Ok(Entered::Open(Then::Filter {
                    slot: *slot,
                    body: node.at(*body),
                }))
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
                kids.push((&**source, node.at(*from)));
                Ok(Entered::Open(Then::Map {
                    slot: *slot,
                    written: body,
                    body: node.at(*mapped),
                }))
            }
            _ => Err(shape()),
        }
    }

    fn exit(&mut self, then: Self::Frame, kids: &mut [Self::Out]) -> Result<Self::Out, Short> {
        match then {
            Then::Flatten => Ok(kids.iter_mut().flat_map(core::mem::take).collect()),
            Then::Convert => Ok(kids.first_mut().map(core::mem::take).unwrap_or_default()),
            Then::Filter { slot, body } => {
                let source = kids.first_mut().map(core::mem::take).unwrap_or_default();
                let mut kept = Vec::new();
                for (value, provenance) in source {
                    let bound = self.walk.copy(&value)?;
                    if matches!(
                        self.walk.bound(slot, bound, |walk| walk.value(body))?,
                        Value::Boolean(true)
                    ) {
                        kept.push((value, provenance));
                    }
                }
                Ok(kept)
            }
            Then::Map {
                slot,
                written,
                body,
            } => {
                let source = kids.first_mut().map(core::mem::take).unwrap_or_default();
                let mut out = Vec::new();
                for (value, provenance) in source {
                    self.walk.carried.push((slot, provenance));
                    let element = self
                        .walk
                        .bound(slot, value, |walk| walk.element(written, body));
                    self.walk.carried.pop();
                    out.push(element?);
                }
                Ok(out)
            }
        }
    }
}
