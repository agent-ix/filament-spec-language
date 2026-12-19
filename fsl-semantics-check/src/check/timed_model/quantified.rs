// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "Quantified reads": `forall(e in self.f: B)` and `exists(e in
//! self.f: B)` over a clock collection `self.f` in a precondition, `B` a
//! Boolean combination of data predicates over `e`'s data part and atomic
//! clock constraints over `e`'s clocks.
//!
//! The guard of a `forall` is, for each size `s` from the collection's
//! minimum to its maximum, the part "the collection holds `s` elements"
//! conjoined with `B` read at each slot below `s` (true on an empty
//! collection). The guard of an `exists` is one part for each slot `j`,
//! "the collection holds slot `j`" conjoined with `B` read at slot `j`
//! (false on an empty collection). `B` read at slot `j` constrains the
//! clocks of slot `j` and reads its data through an [`ClockElementBinding`],
//! the binder renamed for the slot.

use filament_checked::model::timed::{ClockCollectionShape, ClockPlaceStep};
use std::collections::BTreeSet;
use std::rc::Rc;

use fsl_forms::{
    BinaryOperator, BinderQuery, ExprId, ExprNode, Expression, ExpressionForm, ExpressionSpans,
    QuantifiedClockBoundForm, QuantifierKind,
};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::reading::free_occurrences;
use super::{
    self_path, timed, ClockConstraintDraft, ClockElementBinding, ClockSlotRef, Clocks, DataLiteral,
    Dnf, FamilyDraft, Located, PartBudget, ResetDraft,
};
use crate::check::check::reserved_slot_cause;
use crate::check::refusal::{CheckCause, TemporalCause};
use filament_checked::key::DeclarationKey;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::ClockId;
use filament_exact::EffectiveId;

/// A quantifier over a clock collection field of the receiver.
struct Quantifier<'f> {
    query: BinderQuery,
    binder: &'f str,
    /// The field names from the receiver to the collection: its field, or
    /// a collection below a record field.
    path: Vec<String>,
    shape: ClockCollectionShape,
    body: ExprId,
    /// The quantifier's span, used to locate the selected data predicate.
    span: fsl_foundation::Span,
}

/// The quantifier at node `id` when it ranges over a clock collection
/// field of an object of type `context`: `forall` or `exists`, its source
/// `self.f` with `f` holding clock places below its slot.
fn quantifier<'f>(
    located: &Located<'f>,
    id: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
) -> Option<Quantifier<'f>> {
    let Some(ExprNode::Query {
        query: query @ (BinderQuery::Forall | BinderQuery::Exists),
        binder,
        source,
        body,
    }) = located.node(id)
    else {
        return None;
    };
    let path = self_path(located.form, *source)?;
    let shape = clocks.fields.iter().find_map(|clock| {
        if !clocks.model.conforms(context.clone(), clock.owner.clone())
            || !clock.path.starts_with(&path)
        {
            return None;
        }
        match clock.path.get(path.len()) {
            Some(ClockPlaceStep::Slot(shape)) => Some(*shape),
            _ => None,
        }
    })?;
    let path = path
        .into_iter()
        .map(|step| match step {
            ClockPlaceStep::Field(name) => Some(name),
            ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some(Quantifier {
        query: *query,
        binder: binder.as_str(),
        path,
        shape,
        body: *body,
        span: located.span(id),
    })
}

/// The body nodes of every quantifier over a clock collection in
/// `located`: [`read`] reads them, so the guard's own reading skips them.
pub(super) fn bodies(
    located: &Located<'_>,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
) -> BTreeSet<ExprId> {
    let mut found = BTreeSet::new();
    for node in located.form.expression.iter() {
        let Some(quantifier) = quantifier(located, node.id(), clocks, context) else {
            continue;
        };
        let mut pending = vec![quantifier.body];
        while let Some(at) = pending.pop() {
            if found.insert(at) {
                if let Some(node) = located.node(at) {
                    pending.extend(node.children());
                }
            }
        }
    }
    found
}

/// The disjunctive forms, read positively and negated, of the quantifier
/// over a clock collection at node `id`; `None` when the node is none.
///
/// # Errors
///
/// The refusals of [`slot`] for its body. Over a collection with no
/// declared maximum the read is the family of the entries indexed by size,
/// a [`DataLiteral::Family`] whose body is read once at
/// [`ClockSlotRef::Family`].
#[implements("FR-230-AC-70")]
pub(super) fn read(
    located: &Located<'_>,
    id: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    budget: &mut PartBudget,
) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
    let Some(quantifier) = quantifier(located, id, clocks, context) else {
        return Ok(None);
    };
    let span = located.span(id);
    if let Some(cause) = reserved_slot_cause(quantifier.binder, Some(located.binder_span(id))) {
        return Err(cause);
    }
    let Some(max) = quantifier.shape.max() else {
        // The family of the entries indexed by size: the body read once at
        // the template slot, instantiated at each held slot by the reading.
        let binding = filament_checked::construct::clock_element_binding(
            format!("{}#{}#n", quantifier.binder, quantifier.path.join(".")),
            quantifier.path.clone(),
            ClockSlotRef::Family,
        );
        let (positive, negative) = slot(
            located,
            quantifier.body,
            &quantifier,
            &binding,
            clocks,
            budget,
        )?;
        let family = Rc::new(FamilyDraft {
            binder: quantifier.binder.to_owned(),
            forall: quantifier.query == BinderQuery::Forall,
            path: quantifier.path.clone(),
            positive,
            negative,
        });
        return Ok(Some((
            vec![(
                vec![(DataLiteral::Family(family.clone()), true)],
                Vec::new(),
            )],
            vec![(vec![(DataLiteral::Family(family), false)], Vec::new())],
        )));
    };
    let mut slots = Vec::new();
    for at in 0..max {
        let binding = filament_checked::construct::clock_element_binding(
            format!("{}#{}#{at}", quantifier.binder, quantifier.path.join(".")),
            quantifier.path.clone(),
            ClockSlotRef::Held(at),
        );
        slots.push(slot(
            located,
            quantifier.body,
            &quantifier,
            &binding,
            clocks,
            budget,
        )?);
    }
    let size = |operator: BinaryOperator, count: u64| -> Result<DataLiteral, CheckCause> {
        let expression = Expression::binary(
            operator,
            Expression::size(
                quantifier
                    .path
                    .iter()
                    .fold(Expression::self_ref(), |operand, name| {
                        Expression::field(operand, name.clone())
                    }),
                None,
            ),
            Expression::integer(count),
        );
        let body_span = located.span(quantifier.body);
        let generated_span = Span {
            start: span.start.min(body_span.start),
            end: body_span.start,
        };
        let spans = expression_spans_at(&expression, generated_span)
            .map_err(|_| timed(located.outside(id)))?;
        let form = ExpressionForm { expression, spans };
        if operator == BinaryOperator::Equal && count == 0 {
            Ok(DataLiteral::EmptyCollection(form))
        } else {
            Ok(DataLiteral::Formed(Rc::new(form)))
        }
    };
    // `size(self.f) = s` conjoined with `pick(j)` of each slot below `s`.
    let each =
        |pick: fn(&(Dnf, Dnf)) -> &Dnf, budget: &mut PartBudget| -> Result<Dnf, CheckCause> {
            let mut parts = Vec::new();
            for count in quantifier.shape.min()..=max {
                let mut entry: Dnf = vec![(
                    vec![(size(BinaryOperator::Equal, count)?, true)],
                    Vec::new(),
                )];
                for read in slots
                    .iter()
                    .take(usize::try_from(count).unwrap_or(usize::MAX))
                {
                    entry = budget.product(&entry, pick(read))?;
                }
                parts.extend(entry);
            }
            Ok(parts)
        };
    // `size(self.f) > j` conjoined with `pick(j)`, for each slot `j`.
    let some = |pick: fn(&(Dnf, Dnf)) -> &Dnf,
                budget: &mut PartBudget|
     -> Result<Dnf, CheckCause> {
        let mut parts = Vec::new();
        for (at, read) in (0_u64..).zip(&slots) {
            let held: Dnf = vec![(vec![(size(BinaryOperator::Greater, at)?, true)], Vec::new())];
            parts.extend(budget.product(&held, pick(read))?);
        }
        Ok(parts)
    };
    let positive: fn(&(Dnf, Dnf)) -> &Dnf = |read| &read.0;
    let negative: fn(&(Dnf, Dnf)) -> &Dnf = |read| &read.1;
    Ok(Some(match quantifier.query {
        BinderQuery::Forall => (each(positive, budget)?, some(negative, budget)?),
        _ => (some(positive, budget)?, each(negative, budget)?),
    }))
}

/// Read one S2 quantified invariant bound, keeping its slot selector as a
/// family term so it applies to every currently live element.
pub(super) fn invariant_bound(
    form: &QuantifiedClockBoundForm,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
) -> Result<(ClockElementBinding, ClockConstraintDraft), CheckCause> {
    if form.quantifier != QuantifierKind::Forall {
        return Err(timed(TemporalCause::TimeInvariantShape { span: form.span }));
    }
    if let Some(cause) = reserved_slot_cause(&form.binder.name, Some(form.binder.span)) {
        return Err(cause);
    }
    let collection = Located::of(&form.collection, clocks, context)
        .ok_or_else(|| timed(TemporalCause::TimeInvariantShape { span: form.span }))?;
    let collection_path = self_path(&form.collection, collection.root())
        .ok_or_else(|| timed(TemporalCause::TimeInvariantShape { span: form.span }))?;
    let shape = clocks
        .fields
        .iter()
        .find_map(|clock| {
            if !clocks.model.conforms(context.clone(), clock.owner.clone())
                || !clock.path.starts_with(&collection_path)
            {
                return None;
            }
            match clock.path.get(collection_path.len()) {
                Some(ClockPlaceStep::Slot(shape)) => Some(*shape),
                _ => None,
            }
        })
        .ok_or_else(|| timed(TemporalCause::TimeInvariantShape { span: form.span }))?;
    let path = collection_path
        .into_iter()
        .map(|step| match step {
            ClockPlaceStep::Field(name) => Some(name),
            ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_) => None,
        })
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| timed(TemporalCause::TimeInvariantShape { span: form.span }))?;
    let binding = filament_checked::construct::clock_element_binding(
        form.binder.name.clone(),
        path.clone(),
        ClockSlotRef::Family,
    );
    let quantifier = Quantifier {
        query: BinderQuery::Forall,
        binder: &form.binder.name,
        path,
        shape,
        body: form.clock.expression.root_id(),
        span: form.span,
    };
    let located = Located::of(&form.clock, clocks, context)
        .ok_or_else(|| timed(TemporalCause::TimeInvariantShape { span: form.span }))?;
    let clock = element_clock(&located, quantifier.body, &quantifier, clocks)
        .ok_or_else(|| timed(located.outside(quantifier.body)))?;
    Ok((
        binding.clone(),
        ClockConstraintDraft::from_parts(
            clock,
            Vec::new(),
            vec![ClockSlotRef::Family],
            Some(binding),
            if form.strict {
                ClockOp::Less
            } else {
                ClockOp::LessOrEqual
            },
            clocks.quantity(&form.bound).map_err(timed)?,
            form.span,
            None,
        ),
    ))
}

/// The generated cardinality expression belongs to the written quantifier.
/// Divide that source range among its nodes so each expression occurrence
/// produced by typing the synthetic size read has a non-empty provenance
/// region. A quantifier located at a point (read through a clock-reading
/// declaration, located at its call) has no range to divide: every node of
/// the expression is then an empty span at that point.
fn expression_spans_at(
    expression: &Expression,
    span: Span,
) -> Result<ExpressionSpans, fsl_forms::SpanRefusal> {
    // A quantifier read through a clock-reading declaration is located at
    // its call, a point with no source range to divide: its generated nodes
    // sit at that point, as the call's other grafted nodes do.
    if span.start == span.end {
        return ExpressionSpans::at_point(expression, span.start);
    }
    let mut spans = ExpressionSpans::new(span)?;
    let root_span = spans.root();
    let root = expression.root_id();
    let mut order = Vec::with_capacity(expression.len());
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        let node = expression
            .get(id)
            .ok_or(fsl_forms::SpanRefusal::UnknownParent(root_span))?;
        order.push(id);
        pending.extend(node.node().children());
    }
    let mut node_counts = vec![0_usize; expression.len()];
    for id in order.into_iter().rev() {
        let node = expression
            .get(id)
            .ok_or(fsl_forms::SpanRefusal::UnknownParent(root_span))?;
        let count = node
            .node()
            .children()
            .into_iter()
            .try_fold(1_usize, |count, child| {
                count.checked_add(node_counts[child.index()])
            });
        node_counts[id.index()] = count.ok_or(fsl_forms::SpanRefusal::UnknownParent(root_span))?;
    }
    let needed = node_counts[root.index()];
    if span.end.saturating_sub(span.start) < needed {
        return Err(fsl_forms::SpanRefusal::Reversed(span));
    }
    let mut pending = vec![(root, spans.root(), span)];
    while let Some((id, parent, region)) = pending.pop() {
        let node = expression
            .get(id)
            .ok_or(fsl_forms::SpanRefusal::UnknownParent(parent))?;
        let mut start = region.start;
        let mut children = Vec::new();
        for child in node.node().children() {
            let width = node_counts[child.index()];
            let end = start
                .checked_add(width)
                .ok_or(fsl_forms::SpanRefusal::Reversed(region))?;
            let child_region = Span { start, end };
            let child_parent = spans.push_child(parent, child_region)?;
            children.push((child, child_parent, child_region));
            start = end;
        }
        pending.extend(children.into_iter().rev());
    }
    Ok(spans)
}

/// The disjunctive forms, read positively and negated, of the quantifier
/// body node `id` at the slot of `binding`.
///
/// # Errors
///
/// `clock-read-outside-constraint` at a clock read no constraint takes,
/// `clock-comparison` for a constraint whose bound reads a clock, and the
/// refusals of a constant bound.
fn slot(
    located: &Located<'_>,
    id: ExprId,
    quantifier: &Quantifier<'_>,
    binding: &ClockElementBinding,
    clocks: &Clocks<'_>,
    budget: &mut PartBudget,
) -> Result<(Dnf, Dnf), CheckCause> {
    fold(
        &mut SlotWalk {
            located,
            quantifier,
            binding,
            clocks,
            budget,
        },
        id,
    )
}

/// The walk of [`slot`]: one node of the quantifier body at a time, so the
/// depth of the body is not the depth of the native stack.
struct SlotWalk<'a, 'f, 'q, 'c, 'm> {
    located: &'a Located<'f>,
    quantifier: &'a Quantifier<'q>,
    binding: &'a ClockElementBinding,
    clocks: &'a Clocks<'c>,
    budget: &'a mut PartBudget<'m>,
}

/// What an open node of the body keeps until its operands are read.
enum SlotFrame {
    Not,
    /// `and`, `or` or `implies` of two operands.
    Operator(BinaryOperator),
    /// `present(e) implies W`: the presence and absence of the slot, whose
    /// parts `W` keeps present.
    Guarded(Dnf, Dnf),
}

impl Fold for SlotWalk<'_, '_, '_, '_, '_> {
    type Node = ExprId;
    type Frame = SlotFrame;
    type Out = (Dnf, Dnf);
    type Err = CheckCause;

    fn enter(
        &mut self,
        id: ExprId,
        kids: &mut Kids<'_, '_, ExprId>,
    ) -> Result<Entered<SlotFrame, (Dnf, Dnf)>, CheckCause> {
        let (located, quantifier, binding, clocks) =
            (self.located, self.quantifier, self.binding, self.clocks);
        // `present(e)`: the presence of the element place at this slot, which
        // a clock constraint of `e` beside it relies on (FR-930 "Shared
        // binder"). `present(e) implies W` holds where the slot is absent, and
        // otherwise where `W` does, so `W`'s parts keep the slot present.
        if let Some(presence) = binder_presence_literal(located, id, quantifier, binding, clocks) {
            return Ok(Entered::Done(presence));
        }
        if let Some(ExprNode::Binary {
            operator: BinaryOperator::Implies,
            left,
            right,
        }) = located.node(id)
        {
            if let Some((present, absent)) =
                binder_presence_literal(located, *left, quantifier, binding, clocks)
            {
                kids.push(*right);
                return Ok(Entered::Open(SlotFrame::Guarded(present, absent)));
            }
        }
        if !located.reads_clock(id) {
            let literal = element_literal(located, id, quantifier, binding)?;
            return Ok(Entered::Done((
                vec![(vec![(literal.clone(), true)], Vec::new())],
                vec![(vec![(literal, false)], Vec::new())],
            )));
        }
        match located.node(id) {
            Some(ExprNode::Not(operand)) => {
                kids.push(*operand);
                Ok(Entered::Open(SlotFrame::Not))
            }
            Some(ExprNode::Binary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies),
                left,
                right,
            }) => {
                kids.push(*left);
                kids.push(*right);
                Ok(Entered::Open(SlotFrame::Operator(*operator)))
            }
            Some(ExprNode::Binary {
                operator,
                left,
                right,
            }) => {
                let span = located.span(id);
                let (clock, op, constant) = match (
                    element_clock(located, *left, quantifier, clocks),
                    element_clock(located, *right, quantifier, clocks),
                ) {
                    (Some(_), Some(_)) => {
                        return Err(timed(TemporalCause::ClockComparison { span }))
                    }
                    (Some(clock), None) => (
                        clock,
                        crate::check::timed_model::clock_op_of(*operator),
                        *right,
                    ),
                    (None, Some(clock)) => (
                        clock,
                        crate::check::timed_model::clock_op_of(*operator)
                            .map(crate::check::timed_model::clock_op_mirrored),
                        *left,
                    ),
                    (None, None) => return Err(timed(located.outside(id))),
                };
                let Some(op) = op else {
                    return Err(timed(located.outside(id)));
                };
                if located.reads_clock(constant) {
                    return Err(timed(TemporalCause::ClockComparison { span }));
                }
                let bound = located.constant(constant, clocks).map_err(timed)?;
                let constraint = ClockConstraintDraft::from_parts(
                    clock,
                    Vec::new(),
                    vec![binding.slot()],
                    Some(binding.clone()),
                    op,
                    bound,
                    span,
                    None,
                );
                let exact = self.budget.exact;
                let negative = crate::check::timed_model::clock_op_negated(op)
                    .into_iter()
                    .map(|negated| Ok((Vec::new(), vec![constraint.with_op(negated, exact)?])))
                    .collect::<Result<_, _>>()
                    .map_err(CheckCause::Stopped)?;
                Ok(Entered::Done((
                    vec![(Vec::new(), vec![constraint])],
                    negative,
                )))
            }
            _ => Err(timed(located.outside(id))),
        }
    }

    fn exit(
        &mut self,
        frame: SlotFrame,
        kids: &mut [(Dnf, Dnf)],
    ) -> Result<(Dnf, Dnf), CheckCause> {
        match frame {
            SlotFrame::Not => {
                let (positive, negative) = std::mem::take(&mut kids[0]);
                Ok((negative, positive))
            }
            SlotFrame::Guarded(present, absent) => {
                let (positive, negative) = std::mem::take(&mut kids[0]);
                Ok((
                    super::union(absent, self.budget.product(&present, &positive)?),
                    self.budget.product(&present, &negative)?,
                ))
            }
            SlotFrame::Operator(operator) => {
                let (lp, ln) = std::mem::take(&mut kids[0]);
                let (rp, rn) = std::mem::take(&mut kids[1]);
                Ok(match operator {
                    BinaryOperator::And => (self.budget.product(&lp, &rp)?, super::union(ln, rn)),
                    BinaryOperator::Or => (super::union(lp, rp), self.budget.product(&ln, &rn)?),
                    _ => (super::union(ln, rp), self.budget.product(&lp, &rn)?),
                })
            }
        }
    }
}

/// The presence of the element place `present(e)` at node `id` reads at the
/// slot of `binding`, as the disjunctive forms of its presence and absence;
/// `None` when the node is no `present` of the binder.
fn binder_presence_literal(
    located: &Located<'_>,
    id: ExprId,
    quantifier: &Quantifier<'_>,
    binding: &ClockElementBinding,
    clocks: &Clocks<'_>,
) -> Option<(Dnf, Dnf)> {
    if !binder_presence(located, id, quantifier.binder) {
        return None;
    }
    let Some(ExprNode::Present(operand)) = located.node(id) else {
        return None;
    };
    let clock = element_clock(located, *operand, quantifier, clocks)?;
    let literal = DataLiteral::ElementPresence(clock, binding.clone());
    Some((
        vec![(vec![(literal.clone(), true)], Vec::new())],
        vec![(vec![(literal, false)], Vec::new())],
    ))
}

/// The clock place body node `id` reads of an element bound by the
/// quantifier: `e.x`, `e.r.x`, a clock of the collection's element type.
fn element_clock(
    located: &Located<'_>,
    id: ExprId,
    quantifier: &Quantifier<'_>,
    clocks: &Clocks<'_>,
) -> Option<ClockId> {
    let mut steps = Vec::new();
    let mut at = id;
    loop {
        match located.node(at)? {
            ExprNode::Field { operand, field, .. } => {
                steps.push(field.clone());
                at = *operand;
            }
            ExprNode::Name(name) if name.segments.len() == 1 && name.name == quantifier.binder => {
                break;
            }
            _ => return None,
        }
    }
    // The element itself, a clock of a bare clock collection
    // (`b: Bag<Clock>`, latent until the IR admits one: IR-1036), or a
    // clock below it.
    steps.reverse();
    let position = clocks.fields.iter().position(|clock| {
        let Some((head, rest)) = clock.path.split_at_checked(quantifier.path.len()) else {
            return false;
        };
        let [ClockPlaceStep::Slot(_), below @ ..] = rest else {
            return false;
        };
        head.iter()
            .zip(&quantifier.path)
            .all(|(step, name)| matches!(step, ClockPlaceStep::Field(field) if field == name))
            && below.len() == steps.len()
            && below
                .iter()
                .zip(&steps)
                .all(|(step, name)| matches!(step, ClockPlaceStep::Field(below) if below == name))
    })?;
    Some(ClockId::from_index(position))
}

/// The data predicate body node `id` states of the element at the slot of
/// `binding`: the node with each free occurrence of `binder` renamed to the
/// binding's name.
fn element_literal(
    located: &Located<'_>,
    id: ExprId,
    quantifier: &Quantifier<'_>,
    binding: &ClockElementBinding,
) -> Result<DataLiteral, CheckCause> {
    let form = renamed(located, id, quantifier.binder, binding.name()).map_err(timed)?;
    Ok(DataLiteral::Element(
        Rc::new(form),
        binding.clone(),
        quantifier.span,
    ))
}

/// Body node `id` with each free occurrence of `binder` renamed to `name`,
/// located at the node.
fn renamed(
    located: &Located<'_>,
    id: ExprId,
    binder: &str,
    name: &str,
) -> Result<ExpressionForm, TemporalCause> {
    let names: BTreeSet<&str> = std::iter::once(binder).collect();
    let renamed = Expression::name(name.to_owned());
    let grafts = free_occurrences(&located.form.expression, id, &names)
        .into_iter()
        .map(|(occurrence, _)| (occurrence, &renamed))
        .collect();
    let expression = located
        .form
        .expression
        .graft(id, &grafts)
        .ok_or_else(|| located.outside(id))?;
    let spans =
        expression_spans_at(&expression, located.span(id)).map_err(|_| located.outside(id))?;
    Ok(ExpressionForm { expression, spans })
}

/// Whether `id` is `present(binder)`: the presence of the selected
/// element's place alone.
fn binder_presence(located: &Located<'_>, id: ExprId, binder: &str) -> bool {
    match located.node(id) {
        Some(ExprNode::Present(operand)) => matches!(
            located.node(*operand),
            Some(ExprNode::Name(read)) if read.segments.len() == 1 && read.name == binder
        ),
        _ => false,
    }
}

/// Whether `id` is `forall(e in ..: present(e) implies W)`: a reset by
/// selection whose condition is the presence of the binder's place (FSpec
/// FR-322 `SD-02`), whose presence read is the reset's `condition` rather
/// than a presence read this slice does not take.
pub(super) fn presence_selection(located: &Located<'_>, id: ExprId) -> bool {
    let Some(ExprNode::Query {
        query: BinderQuery::Forall,
        binder,
        body,
        ..
    }) = located.node(id)
    else {
        return false;
    };
    let Some(ExprNode::Binary {
        operator: BinaryOperator::Implies,
        left,
        ..
    }) = located.node(*body)
    else {
        return false;
    };
    // The write `W` is checked by [`reset`].
    binder_presence(located, *left, binder)
}

/// The reset a postcondition conjunct `forall(e in self.f: P(e) implies
/// e.x = c)` or `forall(e in self.f: e.x = c)` writes (FR-230 "Resets by
/// selection"): the clock `x` of each held slot whose element satisfies
/// `P`, to the exact constant `c`. `None` when node `id` is no quantifier
/// over a clock collection.
///
/// # Errors
///
/// `clock-write` for an `exists`, a body of another shape, a value that
/// is no exact non-negative time constant or a collection field the
/// operation's frame does not name; `clock-read-outside-constraint` at a
/// clock read in `P`.
pub(super) fn reset(
    located: &Located<'_>,
    id: ExprId,
    clocks: &Clocks<'_>,
    context: &EffectiveId,
    written: &BTreeSet<&DeclarationKey>,
) -> Result<Option<ResetDraft>, TemporalCause> {
    let Some(quantifier) = quantifier(located, id, clocks, context) else {
        return Ok(None);
    };
    let span = located.span(id);
    if quantifier.query != BinderQuery::Forall {
        return Err(TemporalCause::ClockWrite { span });
    }
    let (premise, write) = match located.node(quantifier.body) {
        Some(ExprNode::Binary {
            operator: BinaryOperator::Implies,
            left,
            right,
        }) => (Some(*left), *right),
        _ => (None, quantifier.body),
    };
    if let Some(premise) = premise {
        // `present(e)` of the selected element reads its presence alone,
        // the condition of a reset by presence (FSpec `SD-02`); any other
        // clock read in the premise is refused.
        if located.reads_clock(premise) && !binder_presence(located, premise, quantifier.binder) {
            return Err(located.outside(premise));
        }
    }
    let Some(ExprNode::Binary {
        operator: BinaryOperator::Equal,
        left,
        right,
    }) = located.node(write)
    else {
        return Err(TemporalCause::ClockWrite { span });
    };
    let (clock, value) = match (
        element_clock(located, *left, &quantifier, clocks),
        element_clock(located, *right, &quantifier, clocks),
    ) {
        (Some(clock), None) => (clock, *right),
        (None, Some(clock)) => (clock, *left),
        _ => return Err(TemporalCause::ClockWrite { span }),
    };
    if located.reads_clock(value) {
        return Err(TemporalCause::ClockWrite { span });
    }
    let value = match located.constant(value, clocks) {
        Ok(value) => value,
        Err(TemporalCause::ClockBoundNotConstant { .. }) => {
            return Err(TemporalCause::ClockWrite { span });
        }
        Err(cause) => return Err(cause),
    };
    let in_frame = clocks
        .fields
        .get(clock.index())
        .is_some_and(|field| written.contains(&field.field));
    if !in_frame {
        return Err(TemporalCause::ClockWrite { span });
    }
    let name = format!("{}#{}", quantifier.binder, quantifier.path.join("."));
    let predicate = premise
        .map(|premise| {
            renamed(located, premise, quantifier.binder, &name)
                .map(|form| (form, located.span(premise)))
        })
        .transpose()?;
    Ok(Some(ResetDraft {
        parameter: None,
        slots: Vec::new(),
        clock,
        value,
        span,
        selection: Some(super::SelectionDraft {
            path: quantifier.path,
            name,
            binder: quantifier.binder.to_owned(),
            condition: predicate,
        }),
    }))
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;

    fn size_read() -> Expression {
        Expression::binary(
            BinaryOperator::Equal,
            Expression::size(Expression::field(Expression::self_ref(), "ts"), None),
            Expression::integer(0_u64),
        )
    }

    /// FR-230-AC-21: the generated size read of a quantifier located at a
    /// point (its call, for a clock-reading declaration) places every node at
    /// that point; a quantifier with a source range divides it, so no node
    /// span is empty.
    #[test]
    fn a_point_located_quantifier_places_every_generated_node_at_the_point() {
        let expression = size_read();
        let point = Span { start: 7, end: 7 };
        let at_point = expression_spans_at(&expression, point)
            .expect("a point span places the nodes")
            .of_nodes(&expression)
            .expect("one span for each node");
        assert_eq!(at_point.len(), expression.len());
        assert!(at_point.iter().all(|span| *span == point), "{at_point:?}");

        let range = Span { start: 7, end: 40 };
        let divided = expression_spans_at(&expression, range)
            .expect("a range is divided")
            .of_nodes(&expression)
            .expect("one span for each node");
        assert!(
            divided.iter().all(|span| span.end > span.start),
            "{divided:?}"
        );
    }

    // ---- stack-safe `slot` (FR-356-AC-11, TC-902) ----

    use super::super::stack_safe_fixture::{located, Fixture, Tree};
    use crate::small_stack::on_small_stack;
    use ix_trace_rs::trace;

    /// `left` then `right`, in one list.
    fn joined<T>(mut left: Vec<T>, right: Vec<T>) -> Vec<T> {
        left.extend(right);
        left
    }

    /// How deep the deep test nests: a native frame per level overflows the
    /// 512 KiB stack long before it.
    const DEEP: usize = 100_000;

    /// A body of the quantifier: leaves and the operators over them.
    #[derive(Clone)]
    enum Shape {
        /// `present(e)`.
        Present,
        /// A node that reads no clock.
        Data,
        /// A node that reads a clock no constraint takes.
        Bad,
        Not(Box<Shape>),
        Operator(BinaryOperator, Box<Shape>, Box<Shape>),
        /// A comparison of two operands: the clock constraint arm.
        Compare(BinaryOperator, Side, Side),
    }

    /// An operand of a comparison.
    #[derive(Clone, Copy)]
    enum Side {
        /// The element `e`, a clock.
        Clock,
        /// An integer constant.
        Constant,
        /// A boolean: no clock and no constant.
        Other,
    }

    /// Every shape of up to `depth` levels.
    fn shapes(depth: usize) -> Vec<Shape> {
        let mut all = vec![Shape::Present, Shape::Data, Shape::Bad];
        for _ in 0..depth {
            let below = all.clone();
            for inner in &below {
                all.push(Shape::Not(Box::new(inner.clone())));
                for operator in [
                    BinaryOperator::And,
                    BinaryOperator::Or,
                    BinaryOperator::Implies,
                ] {
                    for other in &below {
                        all.push(Shape::Operator(
                            operator,
                            Box::new(inner.clone()),
                            Box::new(other.clone()),
                        ));
                    }
                }
            }
        }
        // The comparisons are enumerated beside the operator shapes, not
        // inside them: crossed with every shape of two levels they would
        // number in the tens of millions.
        let mut compares = Vec::new();
        for operator in [
            BinaryOperator::Less,
            BinaryOperator::GreaterOrEqual,
            BinaryOperator::Equal,
            BinaryOperator::Add,
        ] {
            for left in [Side::Clock, Side::Constant, Side::Other] {
                for right in [Side::Clock, Side::Constant, Side::Other] {
                    compares.push(Shape::Compare(operator, left, right));
                }
            }
        }
        let leaves = [Shape::Present, Shape::Data, Shape::Bad];
        for compare in &compares {
            all.push(compare.clone());
            all.push(Shape::Not(Box::new(compare.clone())));
            for operator in [
                BinaryOperator::And,
                BinaryOperator::Or,
                BinaryOperator::Implies,
            ] {
                for leaf in &leaves {
                    for (left, right) in [(compare, leaf), (leaf, compare)] {
                        all.push(Shape::Operator(
                            operator,
                            Box::new(left.clone()),
                            Box::new(right.clone()),
                        ));
                    }
                }
                // A comparison against a comparison of the same body.
                all.push(Shape::Operator(
                    operator,
                    Box::new(compare.clone()),
                    Box::new(compares[0].clone()),
                ));
            }
        }
        all
    }

    /// Push `shape` into `tree`, noting the nodes that read a clock.
    fn push(shape: &Shape, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
        match shape {
            Shape::Present => {
                let binder = tree.name("e");
                tree.push(ExprNode::Present(binder))
            }
            Shape::Data => tree.push(ExprNode::Boolean(true)),
            Shape::Bad => {
                let id = tree.push(ExprNode::Boolean(false));
                reads.push(id);
                id
            }
            Shape::Not(operand) => {
                let operand = push(operand, tree, reads);
                let id = tree.push(ExprNode::Not(operand));
                reads.push(id);
                id
            }
            Shape::Compare(operator, left, right) => {
                let side = |side: &Side, tree: &mut Tree| match side {
                    Side::Clock => tree.name("e"),
                    Side::Constant => {
                        tree.push(ExprNode::Integer(fsl_forms::IntegerLiteral::from(5_i64)))
                    }
                    Side::Other => tree.push(ExprNode::Boolean(true)),
                };
                let left = side(left, tree);
                let right = side(right, tree);
                let id = tree.push(ExprNode::Binary {
                    operator: *operator,
                    left,
                    right,
                });
                reads.push(id);
                id
            }
            Shape::Operator(operator, left, right) => {
                let left = push(left, tree, reads);
                let right = push(right, tree, reads);
                let id = tree.push(ExprNode::Binary {
                    operator: *operator,
                    left,
                    right,
                });
                reads.push(id);
                id
            }
        }
    }

    /// Run `body` over the quantifier body `form`, whose nodes `reads` read
    /// a clock, with a budget of `limit` parts.
    fn over_body<R>(
        form: &ExpressionForm,
        reads: &[ExprId],
        limit: u64,
        body: impl FnOnce(
            &Located<'_>,
            &Quantifier<'_>,
            &ClockElementBinding,
            &Clocks<'_>,
            &mut PartBudget<'_>,
        ) -> R,
    ) -> R {
        let fixture = Fixture::new();
        let mut located = located(form);
        located.first = vec![None; form.expression.len()];
        for read in reads {
            located.first[read.index()] = Some(Span {
                start: 1000 + read.index(),
                end: 1000 + read.index(),
            });
        }
        let place = fixture.slot_place("g");
        let shape = match &place.path[1] {
            ClockPlaceStep::Slot(shape) => *shape,
            _ => unreachable!("a slot place"),
        };
        let quantifier = Quantifier {
            query: BinderQuery::Forall,
            binder: "e",
            path: vec!["g".to_owned()],
            shape,
            body: form.expression.root_id(),
            span: Span { start: 0, end: 0 },
        };
        let binding = filament_checked::construct::clock_element_binding(
            "e".to_owned(),
            vec!["g".to_owned()],
            ClockSlotRef::Held(0),
        );
        fixture.with_clocks(&[], vec![place], |clocks| {
            let exec = crate::check::stage_exec::StageExec::roomy();
            let locate = |_: Span| None;
            let mut budget = PartBudget {
                limit,
                used: 0,
                exact: crate::check::exact_ops::Exact::new(exec.bounds(), exec.storage()),
                locate: &locate,
            };
            body(&located, &quantifier, &binding, clocks, &mut budget)
        })
    }

    /// The body of `slot` before it was made stack-safe.
    fn slot_recursive(
        located: &Located<'_>,
        id: ExprId,
        quantifier: &Quantifier<'_>,
        binding: &ClockElementBinding,
        clocks: &Clocks<'_>,
        budget: &mut PartBudget,
    ) -> Result<(Dnf, Dnf), CheckCause> {
        if let Some(presence) = binder_presence_literal(located, id, quantifier, binding, clocks) {
            return Ok(presence);
        }
        if let Some(ExprNode::Binary {
            operator: BinaryOperator::Implies,
            left,
            right,
        }) = located.node(id)
        {
            if let Some((present, absent)) =
                binder_presence_literal(located, *left, quantifier, binding, clocks)
            {
                let (positive, negative) =
                    slot_recursive(located, *right, quantifier, binding, clocks, budget)?;
                return Ok((
                    joined(absent, budget.product(&present, &positive)?),
                    budget.product(&present, &negative)?,
                ));
            }
        }
        if !located.reads_clock(id) {
            let literal = element_literal(located, id, quantifier, binding)?;
            return Ok((
                vec![(vec![(literal.clone(), true)], Vec::new())],
                vec![(vec![(literal, false)], Vec::new())],
            ));
        }
        match located.node(id) {
            Some(ExprNode::Not(operand)) => {
                let (positive, negative) =
                    slot_recursive(located, *operand, quantifier, binding, clocks, budget)?;
                Ok((negative, positive))
            }
            Some(ExprNode::Binary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies),
                left,
                right,
            }) => {
                let (lp, ln) = slot_recursive(located, *left, quantifier, binding, clocks, budget)?;
                let (rp, rn) =
                    slot_recursive(located, *right, quantifier, binding, clocks, budget)?;
                Ok(match operator {
                    BinaryOperator::And => (budget.product(&lp, &rp)?, joined(ln, rn)),
                    BinaryOperator::Or => (joined(lp, rp), budget.product(&ln, &rn)?),
                    _ => (joined(ln, rp), budget.product(&lp, &rn)?),
                })
            }
            Some(ExprNode::Binary {
                operator,
                left,
                right,
            }) => {
                let span = located.span(id);
                let (clock, op, constant) = match (
                    element_clock(located, *left, quantifier, clocks),
                    element_clock(located, *right, quantifier, clocks),
                ) {
                    (Some(_), Some(_)) => {
                        return Err(timed(TemporalCause::ClockComparison { span }))
                    }
                    (Some(clock), None) => (
                        clock,
                        crate::check::timed_model::clock_op_of(*operator),
                        *right,
                    ),
                    (None, Some(clock)) => (
                        clock,
                        crate::check::timed_model::clock_op_of(*operator)
                            .map(crate::check::timed_model::clock_op_mirrored),
                        *left,
                    ),
                    (None, None) => return Err(timed(located.outside(id))),
                };
                let Some(op) = op else {
                    return Err(timed(located.outside(id)));
                };
                if located.reads_clock(constant) {
                    return Err(timed(TemporalCause::ClockComparison { span }));
                }
                let bound = located.constant(constant, clocks).map_err(timed)?;
                let constraint = |op: ClockOp| {
                    ClockConstraintDraft::from_parts(
                        clock,
                        Vec::new(),
                        vec![binding.slot()],
                        Some(binding.clone()),
                        op,
                        crate::check::test_exact::exact()
                            .copy_rational(&bound)
                            .expect("within the fixture limits"),
                        span,
                        None,
                    )
                };
                Ok((
                    vec![(Vec::new(), vec![constraint(op)])],
                    crate::check::timed_model::clock_op_negated(op)
                        .into_iter()
                        .map(|negated| (Vec::new(), vec![constraint(negated)]))
                        .collect(),
                ))
            }
            _ => Err(timed(located.outside(id))),
        }
    }

    /// FR-356-AC-11: the stack-safe `slot` returns what the recursive body
    /// does, error order and budget exhaustion included, on every body of up
    /// to two levels.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_slot_matches_recursive() {
        let all = shapes(2);
        let mut causes = std::collections::BTreeSet::new();
        let (mut accepted, mut refused) = (0, 0);
        for limit in [u64::MAX, 4] {
            for shape in &all {
                let mut tree = Tree::new();
                let mut reads = Vec::new();
                push(shape, &mut tree, &mut reads);
                let form = tree.form();
                let root = form.expression.root_id();
                let old = over_body(&form, &reads, limit, |l, q, b, c, budget| {
                    let result = slot_recursive(l, root, q, b, c, budget);
                    format!("{result:?} {}", budget.used)
                });
                let new = over_body(&form, &reads, limit, |l, q, b, c, budget| {
                    let result = slot(l, root, q, b, c, budget);
                    format!("{result:?} {}", budget.used)
                });
                assert_eq!(old, new);
                for kind in [
                    "ClockComparison",
                    "ClockBoundNotConstant",
                    "ClockReadOutsideConstraint",
                ] {
                    if matches!(shape, Shape::Compare(..)) && old.contains(kind) {
                        causes.insert(kind);
                    }
                }
                if old.starts_with("Ok") {
                    accepted += 1;
                } else {
                    refused += 1;
                }
            }
        }
        assert!(accepted > 1000 && refused > 1000, "{accepted} {refused}");
        // The comparison arm was reached, and refused in its own ways.
        assert!(causes.len() >= 2, "{causes:?}");
    }

    /// FR-356-AC-11: `slot` of a body 100,000 levels deep, `not` throughout
    /// and a `present(e) implies` every 10,000 levels, runs on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_slot_deep() {
        on_small_stack(|| {
            let mut tree = Tree::new();
            let mut reads = Vec::new();
            let mut at = tree.push(ExprNode::Boolean(true));
            let mut guards = 0;
            for level in 0..DEEP {
                at = if level % 10_000 == 9_999 {
                    let binder = tree.name("e");
                    let present = tree.push(ExprNode::Present(binder));
                    guards += 1;
                    let id = tree.push(ExprNode::Binary {
                        operator: BinaryOperator::Implies,
                        left: present,
                        right: at,
                    });
                    reads.push(id);
                    id
                } else {
                    let id = tree.push(ExprNode::Not(at));
                    reads.push(id);
                    id
                };
            }
            assert_eq!(guards, 10);
            let form = tree.form();
            let root = form.expression.root_id();
            over_body(&form, &reads, u64::MAX, |l, q, b, c, budget| {
                let (positive, negative) = slot(l, root, q, b, c, budget).expect("a readable body");
                assert!(!positive.is_empty() && !negative.is_empty());
            });
        });
    }
}
