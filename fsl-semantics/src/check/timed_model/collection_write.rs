// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "Collection-valued writes": a postcondition conjunct `self.f =
//! E`, `f` a clock collection field of the receiver, with `E` a
//! place-preserving collection expression. The checker records what each
//! occurrence of the written value is: carried from the slot of the
//! pre-state element it comes from, or fresh with the exact constants of a
//! record literal's clock components.

use filament_checked::model::timed::ClockPlaceStep;
use std::collections::BTreeSet;
use std::rc::Rc;

use filament_checked::key::DeclarationKey;
use filament_exact::{CollectionKind, EffectiveId, Rational};
use filament_walk::drop_children;
use fsl_forms::{BinderQuery, ExprId, ExprNode};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{self_path, Clocks, Located, RecordWrite, ResetCut};
use crate::check::refusal::TemporalCause;
use filament_checked::model::timed::ClockId;

/// What a clock collection write writes (FR-230 `Provenance`, read over
/// the written expression): each occurrence carried from its pre-state
/// slot or fresh.
#[derive(Eq)]
pub enum Written {
    /// `pre(self.g)`, or `self.g`: each element carried from its slot of
    /// the collection `g`. Under FR-104 a bare `self.g` on the right reads
    /// the post-state (`pre: false`), so the write is a constraint on the
    /// post-state, not a value of the pre-state (STD-493 item 28).
    Field {
        /// The read collection field.
        field: String,
        /// Whether it is read in the pre-state, `pre(self.g)`.
        pre: bool,
    },
    /// The element the traversal binding the named binder binds, carried
    /// from its slot.
    Element(String),
    /// A record literal: fresh, its clocks at the exact constants of its
    /// clock components.
    Fresh(Vec<(ClockId, Rational)>),
    /// A collection literal of `kind`, its occurrences in source order. Of
    /// a `Set` or `OrderedSet`, occurrences equal as values are one element,
    /// whose clocks are the first occurrence's: the executor decides it on
    /// the values, which may read the state.
    Literal {
        /// The literal's kind.
        kind: CollectionKind,
        /// The occurrences, in source order.
        occurrences: Vec<Written>,
    },
    /// `filter(e in S: P)`: the occurrences of `S` whose element satisfies
    /// `P`, each keeping its provenance.
    Filter(Box<Written>),
    /// `flatten(S)`: the occurrences of each collection of `S`, in order.
    Flatten(Box<Written>),
    /// `convert<T>(S)`: the occurrences of `S` in the target collection.
    Convert(Box<Written>),
    /// `map(e in S: B)`: `B` for each occurrence of `S`, the bound element
    /// carried or a fresh literal.
    Map {
        /// The mapped collection.
        source: Box<Written>,
        /// What the body writes for each occurrence.
        body: Box<Written>,
    },
}

struct CopyWritten<'a>(std::marker::PhantomData<&'a Written>);

impl<'a> Fold for CopyWritten<'a> {
    type Node = &'a Written;
    type Frame = &'a Written;
    type Out = Written;
    type Err = std::convert::Infallible;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        written: &'a Written,
        kids: &mut Kids<'_, '_, &'a Written>,
    ) -> Result<Entered<Self::Frame, Written>, Self::Err> {
        Ok(match written {
            Written::Field { field, pre } => Entered::Done(Written::Field {
                field: field.clone(),
                pre: *pre,
            }),
            Written::Element(name) => Entered::Done(Written::Element(name.clone())),
            Written::Fresh(clocks) => Entered::Done(Written::Fresh(clocks.clone())),
            Written::Literal { occurrences, .. } => {
                kids.extend(occurrences);
                Entered::Open(written)
            }
            Written::Filter(source) | Written::Flatten(source) | Written::Convert(source) => {
                kids.push(source);
                Entered::Open(written)
            }
            Written::Map { source, body } => {
                kids.push(source);
                kids.push(body);
                Entered::Open(written)
            }
        })
    }

    #[implements("FR-356-AC-14")]
    fn exit(&mut self, written: Self::Frame, kids: &mut [Written]) -> Result<Written, Self::Err> {
        let mut children = kids
            .iter_mut()
            .map(|child| std::mem::replace(child, Written::Element(String::new())));
        let mut child = || Box::new(children.next().expect("each written child was copied"));
        Ok(match written {
            Written::Literal { kind, .. } => Written::Literal {
                kind: *kind,
                occurrences: children.collect(),
            },
            Written::Filter(_) => Written::Filter(child()),
            Written::Flatten(_) => Written::Flatten(child()),
            Written::Convert(_) => Written::Convert(child()),
            Written::Map { .. } => Written::Map {
                source: child(),
                body: child(),
            },
            Written::Field { .. } | Written::Element(_) | Written::Fresh(_) => {
                unreachable!("a leaf was copied in enter")
            }
        })
    }
}

impl Clone for Written {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        match fold(&mut CopyWritten(std::marker::PhantomData), self) {
            Ok(copy) => copy,
            Err(never) => match never {},
        }
    }
}

impl PartialEq for Written {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (
                    Self::Field {
                        field: left,
                        pre: left_pre,
                    },
                    Self::Field {
                        field: right,
                        pre: right_pre,
                    },
                ) if left == right && left_pre == right_pre => {}
                (Self::Element(left), Self::Element(right)) if left == right => {}
                (Self::Fresh(left), Self::Fresh(right)) if left == right => {}
                (
                    Self::Literal {
                        kind: left_kind,
                        occurrences: left,
                    },
                    Self::Literal {
                        kind: right_kind,
                        occurrences: right,
                    },
                ) if left_kind == right_kind && left.len() == right.len() => {
                    pending.extend(left.iter().zip(right).rev());
                }
                (Self::Filter(left), Self::Filter(right))
                | (Self::Flatten(left), Self::Flatten(right))
                | (Self::Convert(left), Self::Convert(right)) => pending.push((left, right)),
                (
                    Self::Map {
                        source: left_source,
                        body: left_body,
                    },
                    Self::Map {
                        source: right_source,
                        body: right_body,
                    },
                ) => {
                    pending.push((left_body, right_body));
                    pending.push((left_source, right_source));
                }
                _ => return false,
            }
        }
        true
    }
}

impl std::fmt::Debug for Written {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
        debug_tree(f, self, |written| match written {
            Self::Field { field, pre } => DebugNode::record(
                "Field",
                [
                    ("field", DebugField::Value(field)),
                    ("pre", DebugField::Value(pre)),
                ],
            ),
            Self::Element(name) => DebugNode::tuple("Element", [DebugField::Value(name)]),
            Self::Fresh(clocks) => DebugNode::tuple("Fresh", [DebugField::Value(clocks)]),
            Self::Literal { kind, occurrences } => DebugNode::record(
                "Literal",
                [
                    ("kind", DebugField::Value(kind)),
                    (
                        "occurrences",
                        DebugField::Nodes(occurrences.iter().collect()),
                    ),
                ],
            ),
            Self::Filter(source) => DebugNode::tuple("Filter", [DebugField::Node(source.as_ref())]),
            Self::Flatten(source) => {
                DebugNode::tuple("Flatten", [DebugField::Node(source.as_ref())])
            }
            Self::Convert(source) => {
                DebugNode::tuple("Convert", [DebugField::Node(source.as_ref())])
            }
            Self::Map { source, body } => DebugNode::record(
                "Map",
                [
                    ("source", DebugField::Node(source.as_ref())),
                    ("body", DebugField::Node(body.as_ref())),
                ],
            ),
        })
    }
}

#[cfg(test)]
mod owned_operation_tests;

/// A write `self.f = E` of a clock collection field (FR-230
/// "Collection-valued writes").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CollectionWrite {
    field: String,
    written: Written,
    span: Span,
}

impl Written {
    /// Whether the write is a function of the pre-state: every collection
    /// it carries from is read in the pre-state.
    pub fn of_pre_state(&self) -> bool {
        // Pure and order-free: the write is of the pre-state when no
        // `Field` read below it is a post-state read, so the pending list
        // replaces the `&&` of the recursive body.
        let mut pending = vec![self];
        while let Some(written) = pending.pop() {
            match written {
                Self::Field { pre, .. } => {
                    if !*pre {
                        return false;
                    }
                }
                Self::Element(_) | Self::Fresh(_) => {}
                Self::Literal { occurrences, .. } => pending.extend(occurrences),
                Self::Filter(source) | Self::Flatten(source) | Self::Convert(source) => {
                    pending.push(source);
                }
                Self::Map { source, body } => {
                    pending.push(source);
                    pending.push(body);
                }
            }
        }
        true
    }
}

impl Drop for Written {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // A write nests as deep as the written expression does: drop it from
        // an explicit stack, not one native frame per level.
        let leaf = || Self::Element(String::new());
        drop_children(self, |written, pending| match written {
            Self::Field { .. } | Self::Element(_) | Self::Fresh(_) => {}
            Self::Literal { occurrences, .. } => pending.append(occurrences),
            Self::Filter(source) | Self::Flatten(source) | Self::Convert(source) => {
                pending.push(std::mem::replace(&mut **source, leaf()));
            }
            Self::Map { source, body } => {
                pending.push(std::mem::replace(&mut **source, leaf()));
                pending.push(std::mem::replace(&mut **body, leaf()));
            }
        });
    }
}

impl CollectionWrite {
    /// The receiver's written collection field.
    pub fn field(&self) -> &str {
        &self.field
    }

    /// What it writes.
    pub fn written(&self) -> &Written {
        &self.written
    }

    /// The span of the conjunct.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// The receiver's clock collection field node `id` names: `self.f` whose
/// clock places lie below a slot of `f`.
pub(super) fn collection_field(
    located: &Located<'_>,
    id: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
) -> Option<(String, Vec<ClockPlaceStep>)> {
    let path = self_path(located.form, id)?;
    let [ClockPlaceStep::Field(field)] = path.as_slice() else {
        return None;
    };
    clocks.fields.iter().find_map(|clock| {
        if !clocks.model.conforms(context.clone(), clock.owner.clone())
            || !clock.path.starts_with(&path)
        {
            return None;
        }
        match clock.path.get(path.len()) {
            Some(ClockPlaceStep::Slot(_)) => {
                Some((field.clone(), clock.path[..=path.len()].to_vec()))
            }
            _ => None,
        }
    })
}

/// One collection write being read: the conjunct's write context and the
/// slot path of the written field.
pub(super) struct Writing<'w, 'f, 'c> {
    pub(super) record: RecordWrite<'w, 'f, 'c>,
    /// `[f, Slot]`: the path to an element of the written field.
    pub(super) element: Vec<ClockPlaceStep>,
}

impl Writing<'_, '_, '_> {
    /// The write `self.f = value` of the clock collection field `field`.
    ///
    /// # Errors
    ///
    /// `clock-write` when the operation's frame does not name `f`, and the
    /// refusals of [`Self::written`].
    pub(super) fn write(
        &self,
        field: String,
        key: Option<&DeclarationKey>,
        value: ExprId,
        cut: &mut ResetCut,
    ) -> Result<CollectionWrite, TemporalCause> {
        let span = self.record.span;
        if !key.is_some_and(|key| self.record.written.contains(key)) {
            return Err(TemporalCause::ClockWrite { span });
        }
        let written = self.written(value, cut)?;
        Ok(CollectionWrite {
            field,
            written,
            span,
        })
    }

    /// What node `id` of the written value writes, with no binder of a
    /// traversal around it.
    ///
    /// # Errors
    ///
    /// `clock-write` at an occurrence that is neither carried nor a record
    /// literal with constant clock components.
    fn written(&self, id: ExprId, cut: &mut ResetCut) -> Result<Written, TemporalCause> {
        fold(
            &mut WrittenWalk { writing: self, cut },
            (id, Rc::new(BTreeSet::new())),
        )
    }

    /// The receiver's clock collection field node `id` names, `self.g`.
    fn collection(&self, id: ExprId) -> Option<String> {
        let path = self_path(self.record.located.form, id)?;
        let [ClockPlaceStep::Field(field)] = path.as_slice() else {
            return None;
        };
        self.record
            .clocks
            .fields
            .iter()
            .any(|clock| {
                clock.path.len() > 1
                    && clock.path[0] == path[0]
                    && matches!(clock.path[1], ClockPlaceStep::Slot(_))
            })
            .then(|| field.clone())
    }
}

/// The binders of the traversals of clock collections around a node of the
/// written value, shared by the nodes below the traversal.
type Bound<'f> = Rc<BTreeSet<&'f str>>;

/// The walk of [`Writing::written`]: one node of the written expression at a
/// time, so the depth of the expression is not the depth of the native
/// stack.
struct WrittenWalk<'a, 'w, 'f, 'c> {
    writing: &'a Writing<'w, 'f, 'c>,
    cut: &'a mut ResetCut,
}

/// What an open node of the written value keeps until its operands are read.
enum WrittenFrame {
    /// A collection literal of this kind.
    Literal(CollectionKind),
    Flatten,
    Convert,
    /// `filter(e in S: P)`, with the node of `P`.
    Filter(ExprId),
    /// `map(e in S: B)` at this node.
    Map(ExprId),
}

impl<'f> Fold for WrittenWalk<'_, '_, 'f, '_> {
    type Node = (ExprId, Bound<'f>);
    type Frame = WrittenFrame;
    type Out = Written;
    type Err = TemporalCause;

    fn enter(
        &mut self,
        (id, bound): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<WrittenFrame, Written>, TemporalCause> {
        let located = self.writing.record.located;
        let refused = || TemporalCause::ClockWrite {
            span: located.span(id),
        };
        match located.node(id) {
            Some(ExprNode::Name(name))
                if name.segments.len() == 1 && bound.contains(name.name.as_str()) =>
            {
                Ok(Entered::Done(Written::Element(name.name.clone())))
            }
            Some(ExprNode::Pre(operand)) => match self.writing.collection(*operand) {
                Some(field) => Ok(Entered::Done(Written::Field { field, pre: true })),
                None => Err(refused()),
            },
            Some(ExprNode::Map { .. }) => Err(refused()),
            Some(ExprNode::Record { .. }) => {
                let mut components = Vec::new();
                self.writing
                    .record
                    .components(
                        self.writing.element.clone(),
                        id,
                        &mut *self.cut,
                        &mut components,
                    )
                    .map_err(|cause| match cause {
                        // A clock component that is no constant, or left
                        // out: the occurrence is neither carried nor fresh.
                        TemporalCause::ClockReadOutsideConstraint { .. }
                        | TemporalCause::ClockWrite { .. } => refused(),
                        other => other,
                    })?;
                Ok(Entered::Done(Written::Fresh(
                    components
                        .into_iter()
                        .map(|(clock, value, _)| (clock, value))
                        .collect(),
                )))
            }
            Some(ExprNode::Collection { kind, elements }) => {
                kids.extend(elements.iter().map(|element| (*element, bound.clone())));
                Ok(Entered::Open(WrittenFrame::Literal(*kind)))
            }
            Some(ExprNode::Flatten(operand)) => {
                kids.push((*operand, bound));
                Ok(Entered::Open(WrittenFrame::Flatten))
            }
            Some(ExprNode::Convert { operand, .. }) => {
                kids.push((*operand, bound));
                Ok(Entered::Open(WrittenFrame::Convert))
            }
            Some(ExprNode::Query {
                query: query @ (BinderQuery::Filter | BinderQuery::Map),
                binder,
                source,
                body,
            }) => {
                kids.push((*source, bound.clone()));
                if *query == BinderQuery::Filter {
                    // The body is not read: it only must read no clock, which
                    // `exit` checks once the source is read.
                    return Ok(Entered::Open(WrittenFrame::Filter(*body)));
                }
                let mut inner = BTreeSet::clone(&bound);
                inner.insert(binder.as_str());
                kids.push((*body, Rc::new(inner)));
                Ok(Entered::Open(WrittenFrame::Map(id)))
            }
            _ => match self.writing.collection(id) {
                Some(field) => Ok(Entered::Done(Written::Field { field, pre: false })),
                None => Err(refused()),
            },
        }
    }

    fn exit(
        &mut self,
        frame: WrittenFrame,
        kids: &mut [Written],
    ) -> Result<Written, TemporalCause> {
        let located = self.writing.record.located;
        let take = |kid: &mut Written| std::mem::replace(kid, Written::Element(String::new()));
        Ok(match frame {
            WrittenFrame::Literal(kind) => Written::Literal {
                kind,
                occurrences: kids.iter_mut().map(take).collect(),
            },
            WrittenFrame::Flatten => Written::Flatten(Box::new(take(&mut kids[0]))),
            WrittenFrame::Convert => Written::Convert(Box::new(take(&mut kids[0]))),
            WrittenFrame::Filter(body) => {
                if let Some(span) = located.first(body) {
                    return Err(TemporalCause::ClockReadOutsideConstraint { span });
                }
                Written::Filter(Box::new(take(&mut kids[0])))
            }
            WrittenFrame::Map(id) => {
                let body = take(&mut kids[1]);
                if !matches!(body, Written::Element(_) | Written::Fresh(_)) {
                    return Err(TemporalCause::ClockWrite {
                        span: located.span(id),
                    });
                }
                Written::Map {
                    source: Box::new(take(&mut kids[0])),
                    body: Box::new(body),
                }
            }
        })
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use std::collections::BTreeSet;

    use fsl_forms::BinderQuery;
    use ix_trace_rs::trace;

    use super::super::stack_safe_fixture::{located, Fixture, Tree};
    use super::super::{RecordWrite, ResetCut};
    use super::*;
    use crate::small_stack::on_small_stack;

    /// How deep the deep tests nest: a native frame per level overflows the
    /// 512 KiB stack long before it.
    const DEEP: usize = 100_000;

    fn assert_written_result_eq(
        old: Result<Written, TemporalCause>,
        new: Result<Written, TemporalCause>,
        label: &str,
    ) {
        match (old, new) {
            (Ok(old), Ok(new)) => assert_eq!(old, new, "{label}"),
            (
                Err(TemporalCause::ClockWrite { span: old }),
                Err(TemporalCause::ClockWrite { span: new }),
            ) => assert_eq!(old, new, "{label}"),
            (old, new) => panic!("{label}: recursive/new write outcomes differ: {old:?} / {new:?}"),
        }
    }

    fn field(name: &str, pre: bool) -> Written {
        Written::Field {
            field: name.to_owned(),
            pre,
        }
    }

    /// The body of `of_pre_state` before it was made stack-safe.
    fn of_pre_state_recursive(written: &Written) -> bool {
        match written {
            Written::Field { pre, .. } => *pre,
            Written::Element(_) | Written::Fresh(_) => true,
            Written::Literal { occurrences, .. } => occurrences.iter().all(of_pre_state_recursive),
            Written::Filter(source) | Written::Flatten(source) | Written::Convert(source) => {
                of_pre_state_recursive(source)
            }
            Written::Map { source, body } => {
                of_pre_state_recursive(source) && of_pre_state_recursive(body)
            }
        }
    }

    /// Every write of up to `depth` levels over the leaves.
    fn writes(depth: usize) -> Vec<Written> {
        let mut all = vec![
            field("g", true),
            field("g", false),
            Written::Element("e".to_owned()),
            Written::Fresh(Vec::new()),
        ];
        for _ in 0..depth {
            let below = all.clone();
            for inner in &below {
                all.push(Written::Filter(Box::new(inner.clone())));
                all.push(Written::Flatten(Box::new(inner.clone())));
                all.push(Written::Convert(Box::new(inner.clone())));
                all.push(Written::Literal {
                    kind: CollectionKind::Sequence,
                    occurrences: vec![inner.clone(), field("h", true)],
                });
                for other in &below {
                    all.push(Written::Map {
                        source: Box::new(inner.clone()),
                        body: Box::new(other.clone()),
                    });
                }
            }
        }
        all
    }

    /// FR-356-AC-11: the stack-safe `of_pre_state` answers as the recursive
    /// body does on every write of up to two levels.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_of_pre_state_matches_recursive() {
        let all = writes(2);
        assert!(all.len() > 100);
        for written in &all {
            assert_eq!(
                written.of_pre_state(),
                of_pre_state_recursive(written),
                "{written:?}"
            );
        }
        assert!(all.iter().any(Written::of_pre_state));
        assert!(all.iter().any(|written| !written.of_pre_state()));
    }

    /// A write `levels` deep over `leaf`: `flatten`, `filter` and `map`
    /// sources, and a collection literal.
    fn deep(levels: usize, leaf: Written) -> Written {
        let mut written = leaf;
        for level in 0..levels {
            written = match level % 4 {
                0 => Written::Flatten(Box::new(written)),
                1 => Written::Map {
                    source: Box::new(written),
                    body: Box::new(Written::Element("e".to_owned())),
                },
                2 => Written::Filter(Box::new(written)),
                _ => Written::Literal {
                    kind: CollectionKind::Set,
                    occurrences: vec![written],
                },
            };
        }
        written
    }

    /// FR-356-AC-11: `of_pre_state` of a write 100,000 levels deep, whose
    /// post-state read is at the bottom, runs on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_of_pre_state_deep() {
        on_small_stack(|| {
            assert!(deep(DEEP, field("g", true)).of_pre_state());
            assert!(!deep(DEEP, field("g", false)).of_pre_state());
        });
    }

    /// FR-356-AC-8: a write 100,000 levels deep drops on a 512 KiB stack.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_written() {
        on_small_stack(|| drop(deep(DEEP, field("g", true))));
    }

    /// The `written` of a write whose collection field is `g`, over the
    /// tree `form`, with the one binder `e` the oracle's `bound` names.
    struct Reading {
        fixture: Fixture,
    }

    impl Reading {
        fn new() -> Self {
            Self {
                fixture: Fixture::new(),
            }
        }

        /// Run `body` over a `Writing` of the field `g` read at `form`.
        fn writing<R>(
            &self,
            form: &fsl_forms::ExpressionForm,
            with_located: impl FnOnce(&mut Located<'_>),
            body: impl FnOnce(&Writing<'_, '_, '_>) -> R,
        ) -> R {
            let mut located = located(form);
            with_located(&mut located);
            let place = self.fixture.slot_place("g");
            let element = place.path.clone();
            self.fixture.with_clocks(&[], vec![place], |clocks| {
                let frame = BTreeSet::new();
                let writing = Writing {
                    record: RecordWrite {
                        located: &located,
                        context: self.fixture.context.clone(),
                        clocks,
                        written: &frame,
                        span: Span { start: 0, end: 0 },
                    },
                    element,
                };
                body(&writing)
            })
        }
    }

    /// The body of `Writing::written` before it was made stack-safe.
    fn written_recursive(
        writing: &Writing<'_, '_, '_>,
        id: ExprId,
        bound: &BTreeSet<&str>,
        cut: &mut ResetCut,
    ) -> Result<Written, TemporalCause> {
        let located = writing.record.located;
        let refused = || TemporalCause::ClockWrite {
            span: located.span(id),
        };
        match located.node(id) {
            Some(ExprNode::Name(name))
                if name.segments.len() == 1 && bound.contains(name.name.as_str()) =>
            {
                Ok(Written::Element(name.name.clone()))
            }
            Some(ExprNode::Pre(operand)) => match writing.collection(*operand) {
                Some(field) => Ok(Written::Field { field, pre: true }),
                None => Err(refused()),
            },
            Some(ExprNode::Record { .. }) => {
                let mut components = Vec::new();
                writing
                    .record
                    .components(writing.element.clone(), id, cut, &mut components)
                    .map_err(|cause| match cause {
                        TemporalCause::ClockReadOutsideConstraint { .. }
                        | TemporalCause::ClockWrite { .. } => refused(),
                        other => other,
                    })?;
                Ok(Written::Fresh(
                    components
                        .into_iter()
                        .map(|(clock, value, _)| (clock, value))
                        .collect(),
                ))
            }
            Some(ExprNode::Collection { kind, elements }) => Ok(Written::Literal {
                kind: *kind,
                occurrences: elements
                    .iter()
                    .map(|element| written_recursive(writing, *element, bound, cut))
                    .collect::<Result<_, _>>()?,
            }),
            Some(ExprNode::Flatten(operand)) => Ok(Written::Flatten(Box::new(written_recursive(
                writing, *operand, bound, cut,
            )?))),
            Some(ExprNode::Convert { operand, .. }) => Ok(Written::Convert(Box::new(
                written_recursive(writing, *operand, bound, cut)?,
            ))),
            Some(ExprNode::Query {
                query: query @ (BinderQuery::Filter | BinderQuery::Map),
                binder,
                source,
                body,
            }) => {
                let source = Box::new(written_recursive(writing, *source, bound, cut)?);
                let mut inner = bound.clone();
                inner.insert(binder.as_str());
                if *query == BinderQuery::Filter {
                    if let Some(span) = located.first(*body) {
                        return Err(TemporalCause::ClockReadOutsideConstraint { span });
                    }
                    return Ok(Written::Filter(source));
                }
                let body = written_recursive(writing, *body, &inner, cut)?;
                if !matches!(body, Written::Element(_) | Written::Fresh(_)) {
                    return Err(refused());
                }
                Ok(Written::Map {
                    source,
                    body: Box::new(body),
                })
            }
            _ => match writing.collection(id) {
                Some(field) => Ok(Written::Field { field, pre: false }),
                None => Err(refused()),
            },
        }
    }

    /// FR-356-AC-11: the stack-safe `written` returns, and cuts, what the
    /// recursive body does, refusal order included.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_writing_written_matches_recursive() {
        let reading = Reading::new();
        // Each case builds a tree and names the nodes whose body reads a
        // clock.
        type CaseBuilder = Box<dyn Fn(&mut Tree) -> (ExprId, Vec<ExprId>)>;
        let cases: Vec<(&str, CaseBuilder)> = vec![
            ("post-state read", Box::new(|t| (t.self_field("g"), vec![]))),
            (
                "pre-state read",
                Box::new(|t| {
                    let read = t.self_field("g");
                    (t.push(ExprNode::Pre(read)), vec![])
                }),
            ),
            (
                "pre of no field",
                Box::new(|t| {
                    let read = t.self_field("other");
                    (t.push(ExprNode::Pre(read)), vec![])
                }),
            ),
            (
                "flatten of a literal of reads",
                Box::new(|t| {
                    let first = t.self_field("g");
                    let second = t.self_field("g");
                    let pre = t.push(ExprNode::Pre(second));
                    let literal = t.push(ExprNode::Collection {
                        kind: CollectionKind::Sequence,
                        elements: vec![first, pre],
                    });
                    (t.push(ExprNode::Flatten(literal)), vec![])
                }),
            ),
            (
                "a literal refusing at its second element",
                Box::new(|t| {
                    let first = t.self_field("g");
                    let second = t.self_field("nope");
                    let third = t.self_field("nope");
                    let literal = t.push(ExprNode::Collection {
                        kind: CollectionKind::Set,
                        elements: vec![first, second, third],
                    });
                    (literal, vec![])
                }),
            ),
            (
                "map carrying its element",
                Box::new(|t| {
                    let source = t.self_field("g");
                    let body = t.name("e");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Map,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (query, vec![])
                }),
            ),
            (
                "map of a body that carries no element",
                Box::new(|t| {
                    let source = t.self_field("g");
                    let body = t.self_field("g");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Map,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (query, vec![])
                }),
            ),
            (
                "map of a refused source and a refused body",
                Box::new(|t| {
                    let source = t.self_field("nope");
                    let body = t.self_field("also");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Map,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (query, vec![])
                }),
            ),
            (
                "filter of a body that reads no clock",
                Box::new(|t| {
                    let source = t.self_field("g");
                    let body = t.name("e");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Filter,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (t.push(ExprNode::Flatten(query)), vec![])
                }),
            ),
            (
                "filter of a body that reads a clock",
                Box::new(|t| {
                    let source = t.self_field("g");
                    let body = t.name("e");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Filter,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (query, vec![body])
                }),
            ),
            (
                "filter of a refused source and a clock body",
                Box::new(|t| {
                    let source = t.self_field("nope");
                    let body = t.name("e");
                    let query = t.push(ExprNode::Query {
                        query: BinderQuery::Filter,
                        binder: "e".to_owned(),
                        source,
                        body,
                    });
                    (query, vec![body])
                }),
            ),
            (
                "a record literal with no clock component",
                Box::new(|t| {
                    let record = t.push(ExprNode::Record {
                        name: fsl_forms::NameForm {
                            name: "R".to_owned(),
                            segments: Box::new(["R".to_owned()]),
                            span: Span { start: 0, end: 0 },
                        },
                        fields: Vec::new(),
                    });
                    (t.push(ExprNode::Flatten(record)), vec![])
                }),
            ),
            (
                "a node that is no write",
                Box::new(|t| (t.push(ExprNode::Boolean(true)), vec![])),
            ),
        ];
        let reading = &reading;
        for (name, build) in &cases {
            let mut tree = Tree::new();
            let (_, reads) = build(&mut tree);
            let form = tree.form();
            let root = form.expression.root_id();
            let old = reading.writing(
                &form,
                |located| {
                    located.first = vec![None; form.expression.len()];
                    for read in &reads {
                        located.first[read.index()] = Some(Span { start: 99, end: 99 });
                    }
                },
                |writing| {
                    let mut cut = ResetCut::default();
                    let result = written_recursive(writing, root, &BTreeSet::new(), &mut cut);
                    (result, cut.literals, cut.removed)
                },
            );
            let new = reading.writing(
                &form,
                |located| {
                    located.first = vec![None; form.expression.len()];
                    for read in &reads {
                        located.first[read.index()] = Some(Span { start: 99, end: 99 });
                    }
                },
                |writing| {
                    let mut cut = ResetCut::default();
                    let result = writing.written(root, &mut cut);
                    (result, cut.literals, cut.removed)
                },
            );
            assert_written_result_eq(old.0, new.0, name);
            assert_eq!(old.1, new.1, "{name}: literal cut");
            assert_eq!(old.2, new.2, "{name}: removed cut");
        }
    }

    /// FR-356-AC-11: `written` of a write 100,000 levels deep runs on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_writing_written_deep() {
        on_small_stack(|| {
            let mut tree = Tree::new();
            let mut at = tree.self_field("g");
            at = tree.push(ExprNode::Pre(at));
            for level in 0..DEEP {
                at = if level % 100 == 99 {
                    let body = tree.name("e");
                    tree.push(ExprNode::Query {
                        query: BinderQuery::Map,
                        binder: "e".to_owned(),
                        source: at,
                        body,
                    })
                } else {
                    tree.push(ExprNode::Flatten(at))
                };
            }
            let form = tree.form();
            let root = form.expression.root_id();
            let reading = Reading::new();
            reading.writing(
                &form,
                |_| {},
                |writing| {
                    let mut cut = ResetCut::default();
                    let written = writing.written(root, &mut cut).expect("a carried write");
                    assert!(written.of_pre_state());
                    assert!(matches!(written, Written::Map { .. }));
                },
            );
        });
    }
}
