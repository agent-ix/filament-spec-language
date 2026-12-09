// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230 "Clock-reading declarations": a function or predicate of the
//! unit's own source whose parameter or result is clock-bearing.
//!
//! Such a declaration has no checked node. [`check_declaration`] checks its
//! body by "Clock constraints and guards": a clock parameter is read only as
//! the clock operand of an atomic clock constraint whose bound is a time
//! quantity literal or a quantity parameter, as an argument for a clock
//! parameter of another clock-reading declaration, or as a branch of a
//! place expression; and a declaration whose result is `Clock` has a place
//! expression as its body.
//!
//! [`Expansion`] expands a call where a precondition reads it. The
//! arguments are read at the call site: a clock argument as the places it
//! can denote, each with the data condition that selects it; `self` for an
//! object parameter as the receiver; and a data argument as the call-site
//! term it is. The body is then read with its parameters bound to those
//! arguments, into the disjunctive form the precondition's guard takes:
//! each data predicate of the body is read at the call, its parameters
//! replaced by their arguments, so the recorded guard holds atomic clock
//! constraints over the receiver's clocks only.

use filament_checked::model::timed::ClockPlaceStep;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use filament_exact::{EffectiveId, Integer, NonZeroInteger, Rational};
use filament_walk::drop_children;
use fsl_forms::{
    BinaryOperator, BinderQuery, ExprId, ExprNode, Expression, ExpressionForm, ExpressionSpans,
    NameForm, TypeFormHead,
};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::walk::{fold as walk_fold, Entered as Opened, Flow, Fold, Kids};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{timed, ClockConstraintDraft, Clocks, DataLiteral, Dnf, Located, PartBudget};
use crate::check::assemble::{ClockReadingDeclaration, ClockSlot};
use crate::check::lowering::AdmittedModel;
use crate::check::model_spelling::ModelSpellings;
use crate::check::refusal::{CheckCause, TemporalCause, TimeUnitCause, TimedConstruct};
use filament_checked::key::DeclarationKey;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::ClockId;

/// The places a place expression can denote, each with the data literals
/// that select it.
pub(super) type Places = Vec<(Vec<(DataLiteral, bool)>, Place)>;

/// A clock place relative to the receiver.
#[derive(Clone, Debug)]
pub(super) struct Place {
    /// The reference fields walked from the receiver to the object holding
    /// the clock; none for the receiver's own clock.
    pub(super) via: Vec<ClockPlaceStep>,
    /// The clock.
    pub(super) clock: ClockId,
    /// The operation's `Clock` parameter position, for a place an instance
    /// binds that parameter to (FR-230 "Operation parameters").
    pub(super) parameter: Option<usize>,
}

/// The unit's clock-reading declarations, by name.
pub(crate) struct Declarations<'r> {
    by_name: BTreeMap<&'r str, &'r ClockReadingDeclaration>,
    /// The admitted models, whose object types hold the clock fields a body
    /// reads as `self.x` or `o.x`.
    models: &'r [AdmittedModel],
    /// Each unit's model aliases, through which a declaration's parameter
    /// type `M::T` names a model (FR-480 "Selections and imports").
    spellings: &'r ModelSpellings,
    /// The source unit of each declaration, by declared name.
    source_owners: &'r BTreeMap<String, RawSourceRef>,
    /// The cycle of calls through each recursive declaration, from it back
    /// to itself.
    cycles: BTreeMap<&'r str, Vec<String>>,
}

impl<'r> Declarations<'r> {
    pub(crate) fn new(
        declarations: &'r [ClockReadingDeclaration],
        models: &'r [AdmittedModel],
        spellings: &'r ModelSpellings,
        source_owners: &'r BTreeMap<String, RawSourceRef>,
    ) -> Self {
        let calls = call_graph(declarations);
        let cycles = declarations
            .iter()
            .enumerate()
            .filter_map(|(start, declaration)| {
                let members = cycle_from(&calls, start)?;
                let names = members
                    .iter()
                    .filter_map(|member| declarations.get(*member))
                    .map(|member| member.function.name.clone())
                    .collect();
                Some((declaration.function.name.as_str(), names))
            })
            .collect();
        Self {
            by_name: declarations
                .iter()
                .map(|declaration| (declaration.function.name.as_str(), declaration))
                .collect(),
            models,
            spellings,
            source_owners,
            cycles,
        }
    }

    /// The declarations on the cycle of calls through `name`, in call
    /// order from `name` back to itself; `None` when `name` is not
    /// recursive.
    fn cycle(&self, name: &str) -> Option<&[String]> {
        self.cycles.get(name).map(Vec::as_slice)
    }

    /// The declaration a written call name names: an unqualified name of
    /// the unit's own source.
    pub(super) fn named(&self, name: &NameForm) -> Option<&'r ClockReadingDeclaration> {
        if name.segments.len() > 1 {
            return None;
        }
        self.by_name.get(name.name.as_str()).copied()
    }

    /// Whether node `id` of `expression` is a call of a clock-reading
    /// declaration.
    pub(super) fn is_call(&self, expression: &Expression, id: ExprId) -> bool {
        matches!(
            expression.get(id).map(|node| node.node()),
            Some(ExprNode::Call { name, arguments: _ }) if self.named(name).is_some()
        )
    }

    /// What the path `steps` below `root` reaches. From an object
    /// parameter, the leading reference fields select the object the rest
    /// of the path is read on (FR-230-AC-10's `o.peer.x`).
    fn path_kind(&self, root: &PathRoot, steps: &[ClockPlaceStep]) -> PathKind {
        let reached: Vec<(Vec<ClockPlaceStep>, &[ClockPlaceStep])> = match root {
            PathRoot::Object(object) => self
                .models
                .iter()
                .flat_map(|model| {
                    let (rest, holder) = match object {
                        Some(object) => {
                            let (walked, holder) = model.through_references(object.clone(), steps);
                            (&steps[walked..], Some(holder))
                        }
                        None => (steps, None),
                    };
                    model
                        .clock_places()
                        .iter()
                        .filter(|place| {
                            holder
                                .clone()
                                .is_none_or(|holder| model.conforms(holder, place.owner.clone()))
                        })
                        .map(|place| (place.path.clone(), rest))
                        .collect::<Vec<_>>()
                })
                .collect(),
            PathRoot::Record(model, key) => self
                .models
                .get(*model)
                .map(|model| {
                    model
                        .record_clock_paths(key)
                        .into_iter()
                        .map(|path| (path, steps))
                        .collect()
                })
                .unwrap_or_default(),
        };
        if reached
            .iter()
            .any(|(place, rest)| place.as_slice() == *rest)
        {
            PathKind::Clock
        } else if reached
            .iter()
            .any(|(place, rest)| crate::check::lowering::strictly_below(place, rest))
        {
            PathKind::Bearing
        } else {
            PathKind::Data
        }
    }

    /// The models, with their indices, a type name `name` written in
    /// `declaration` can name: for `M::T`, the model of the package the
    /// declaration's unit binds `M` to; for a bare name, every model.
    fn written_models<'n>(
        &self,
        declaration: &ClockReadingDeclaration,
        name: &'n NameForm,
    ) -> impl Iterator<Item = (usize, &'r AdmittedModel)> + 'n
    where
        'r: 'n,
    {
        let package = match &name.segments[..] {
            [qualifier, _] => Some(
                self.spellings
                    .selection(
                        self.source_owners.get(&declaration.function.name),
                        qualifier,
                    )
                    .map(|selection| selection.identity.as_str()),
            ),
            _ => None,
        };
        self.models.iter().enumerate().filter(move |(_, model)| {
            package.is_none_or(|package| package == Some(model.selection().identity.as_str()))
        })
    }

    /// The package record type a parameter's written type of `declaration`
    /// names, with the index of its model, when it names one that holds a
    /// clock.
    fn record_type(
        &self,
        declaration: &ClockReadingDeclaration,
        written: &fsl_forms::TypeForm,
    ) -> Option<(usize, DeclarationKey)> {
        let TypeFormHead::Name(name) = &written.head else {
            return None;
        };
        self.written_models(declaration, name)
            .find_map(|(index, model)| {
                let key = model.record_named(name)?;
                (!model.record_clock_paths(key).is_empty()).then(|| (index, key.clone()))
            })
    }

    /// The object type a parameter's written type of `declaration` names,
    /// with its model, when it names one.
    fn object_type(
        &self,
        declaration: &ClockReadingDeclaration,
        written: &fsl_forms::TypeForm,
    ) -> Option<(&'r AdmittedModel, EffectiveId)> {
        let TypeFormHead::Name(name) = &written.head else {
            return None;
        };
        self.written_models(declaration, name)
            .find_map(|(_, model)| Some((model, model.object_type_named(name)?)))
    }
}

/// Where a place path of a body starts.
enum PathRoot {
    /// An object: `self` (`None`, any object type) or an object parameter.
    Object(Option<EffectiveId>),
    /// A record parameter, by its model's index and its record type.
    Record(usize, DeclarationKey),
}

/// What a place path reaches.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PathKind {
    /// A clock place.
    Clock,
    /// A value holding clock places below it.
    Bearing,
    /// A data value.
    Data,
}

/// A declaration's parameter: its name, how it is read, and the object
/// type or clock-bearing package record type it is typed by, when it is
/// one.
struct Parameter<'d> {
    name: &'d str,
    slot: ClockSlot,
    object: Option<EffectiveId>,
    record: Option<(usize, DeclarationKey)>,
}

/// The parameter a body node names, when it is a bare name of one.
fn parameter<'d>(
    declarations: &Declarations<'_>,
    declaration: &'d ClockReadingDeclaration,
    node: &ExprNode,
) -> Option<Parameter<'d>> {
    let ExprNode::Name(name) = node else {
        return None;
    };
    if name.segments.len() > 1 {
        return None;
    }
    let index = declaration
        .function
        .parameters
        .iter()
        .position(|(parameter, _)| *parameter == name.name)?;
    let (written, type_form) = declaration.function.parameters.get(index)?;
    Some(Parameter {
        name: written.as_str(),
        slot: declaration.parameters.get(index).copied()?,
        object: declarations
            .object_type(declaration, type_form)
            .map(|(_, object)| object),
        record: declarations.record_type(declaration, type_form),
    })
}

/// One declaration's body and the span of each of its nodes.
struct Body<'d> {
    declaration: &'d ClockReadingDeclaration,
    spans: Vec<Span>,
}

impl<'d> Body<'d> {
    fn of(declaration: &'d ClockReadingDeclaration) -> Self {
        let function = &declaration.function;
        let spans = function
            .spans()
            .and_then(|spans| spans.body.of_nodes(&function.body))
            .unwrap_or_default();
        Self { declaration, spans }
    }

    fn expression(&self) -> &'d Expression {
        &self.declaration.function.body
    }

    fn node(&self, id: ExprId) -> Option<&'d ExprNode> {
        self.expression().get(id).map(|node| node.node())
    }

    fn span(&self, id: ExprId) -> Span {
        self.spans
            .get(id.index())
            .copied()
            .or_else(|| {
                self.declaration
                    .function
                    .spans()
                    .map(|spans| spans.declaration)
            })
            .unwrap_or(Span { start: 0, end: 0 })
    }

    /// The parameter body node `id` names, when it is a bare name of one.
    fn parameter(&self, declarations: &Declarations<'_>, id: ExprId) -> Option<Parameter<'d>> {
        parameter(declarations, self.declaration, self.node(id)?)
    }

    /// The place path at `id`: the field steps of `r.f.g…` and the node `r`
    /// they start from, `self` or a parameter. `None` when `id` is no field
    /// path.
    fn path(&self, id: ExprId) -> Option<(ExprId, Vec<ClockPlaceStep>)> {
        let mut steps = Vec::new();
        let mut at = id;
        while let Some(ExprNode::Field { operand, field, .. }) = self.node(at) {
            steps.push(ClockPlaceStep::Field(field.clone()));
            at = *operand;
        }
        if steps.is_empty() {
            return None;
        }
        steps.reverse();
        Some((at, steps))
    }

    /// What the place path at `id` reaches, when it is one from `self`, an
    /// object parameter or a clock-bearing record parameter.
    fn path_kind(&self, id: ExprId, declarations: &Declarations<'_>) -> Option<PathKind> {
        let (root, steps) = self.path(id)?;
        let root = match self.node(root)? {
            ExprNode::SelfRef => PathRoot::Object(None),
            ExprNode::Name(_) => {
                let parameter = self.parameter(declarations, root)?;
                match (parameter.object, parameter.record) {
                    (Some(object), _) => PathRoot::Object(Some(object)),
                    (None, Some((model, key))) => PathRoot::Record(model, key),
                    (None, None) => return None,
                }
            }
            _ => return None,
        };
        Some(declarations.path_kind(&root, &steps))
    }

    /// Whether node `id` reads a clock place directly: `self.x`, `o.x` of an
    /// object parameter or `r.x` of a record parameter, through record
    /// fields.
    fn is_clock_field(&self, id: ExprId, declarations: &Declarations<'_>) -> bool {
        self.path_kind(id, declarations) == Some(PathKind::Clock)
    }

    /// Whether node `id` can be the argument for a clock-bearing parameter:
    /// a clock-bearing parameter, or a place path to a clock-bearing value.
    fn is_bearing_place(&self, id: ExprId, declarations: &Declarations<'_>) -> bool {
        match self.node(id) {
            Some(ExprNode::Name(_)) => self
                .parameter(declarations, id)
                .is_some_and(|parameter| parameter.slot == ClockSlot::Bearing),
            Some(ExprNode::Field { .. }) => {
                self.path_kind(id, declarations) == Some(PathKind::Bearing)
            }
            _ => false,
        }
    }

    /// Whether node `id` is a place expression of this body: a clock
    /// parameter, a clock field of `self` or of an object parameter, an `if`
    /// whose branches are place expressions, or a call of a declaration
    /// whose result is `Clock`.
    fn is_place(&self, id: ExprId, declarations: &Declarations<'_>) -> bool {
        // Pure: every leaf of the `if` tree must be a place, in any order, so
        // the branches wait on a list instead of nesting.
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            let place = match self.node(id) {
                Some(ExprNode::Name(_)) => self
                    .parameter(declarations, id)
                    .is_some_and(|parameter| parameter.slot == ClockSlot::Clock),
                Some(ExprNode::Field { .. }) => self.is_clock_field(id, declarations),
                Some(ExprNode::If {
                    then, otherwise, ..
                }) => {
                    pending.push(*then);
                    pending.push(*otherwise);
                    continue;
                }
                Some(ExprNode::Call { name, .. }) => declarations
                    .named(name)
                    .is_some_and(|called| called.result == ClockSlot::Clock),
                _ => false,
            };
            if !place {
                return false;
            }
        }
        true
    }

    /// Whether node `id` is shaped as a bound: a time quantity literal, a
    /// negated one, or a data parameter.
    fn is_bound(&self, id: ExprId, declarations: &Declarations<'_>) -> bool {
        match self.node(id) {
            Some(ExprNode::Quantity(_)) => true,
            Some(ExprNode::Negate(operand)) => {
                matches!(self.node(*operand), Some(ExprNode::Quantity(_)))
            }
            Some(ExprNode::Name(_)) => self
                .parameter(declarations, id)
                .is_some_and(|parameter| parameter.slot == ClockSlot::Data),
            _ => false,
        }
    }

    /// The first node under `id` that reads a clock: a clock or
    /// clock-bearing parameter, a clock field, or a call of a clock-reading
    /// declaration. `None` when the subtree is data.
    fn first_clock_read(&self, id: ExprId, declarations: &Declarations<'_>) -> Option<ExprId> {
        let mut pending = vec![id];
        let mut found: Option<ExprId> = None;
        while let Some(id) = pending.pop() {
            let Some(node) = self.node(id) else {
                continue;
            };
            let reads = match node {
                ExprNode::Name(_) => self
                    .parameter(declarations, id)
                    .is_some_and(|parameter| parameter.slot != ClockSlot::Data),
                ExprNode::Field { .. } => match self.path_kind(id, declarations) {
                    Some(PathKind::Clock | PathKind::Bearing) => true,
                    // A data field of a clock-bearing value reads no clock.
                    Some(PathKind::Data) => continue,
                    None => false,
                },
                ExprNode::Call { name, .. } => declarations.named(name).is_some(),
                _ => false,
            };
            if reads {
                let earlier =
                    found.is_none_or(|first| self.span(id).start < self.span(first).start);
                if earlier {
                    found = Some(id);
                }
                continue;
            }
            pending.extend(node.children());
        }
        found
    }
}

/// The bare-name nodes under `root` that name one of `names` free of every
/// binder above them in the subtree: the occurrences of a parameter.
pub(super) fn free_occurrences<'n>(
    expression: &Expression,
    root: ExprId,
    names: &BTreeSet<&'n str>,
) -> Vec<(ExprId, &'n str)> {
    let mut found = Vec::new();
    let mut pending: Vec<(ExprId, BTreeSet<&str>)> = vec![(root, BTreeSet::new())];
    while let Some((id, shadowed)) = pending.pop() {
        let Some(node) = expression.get(id).map(|node| node.node()) else {
            continue;
        };
        if let ExprNode::Name(name) = node {
            if name.segments.len() == 1 {
                if let Some(parameter) = names.get(name.name.as_str()) {
                    if !shadowed.contains(*parameter) {
                        found.push((id, *parameter));
                    }
                }
            }
            continue;
        }
        // The children outside each binder's scope: a `let` value, a
        // query's or accumulation's source, an accumulation's identity, a
        // sequence's bounds and a case's scrutinee.
        let outside: Vec<ExprId> = match node {
            ExprNode::Let { value, .. } => vec![*value],
            ExprNode::Query { source, .. }
            | ExprNode::Count { source, .. }
            | ExprNode::Sum { source, .. } => vec![*source],
            ExprNode::Accumulate {
                source, identity, ..
            } => std::iter::once(*source).chain(*identity).collect(),
            ExprNode::Seq { low, high, .. } => vec![*low, *high],
            ExprNode::Case(case) => vec![case.scrutinee],
            _ => Vec::new(),
        };
        let mut inner = shadowed.clone();
        for binder in node.binders() {
            if let Some(parameter) = names.get(binder) {
                inner.insert(*parameter);
            }
        }
        for child in node.children() {
            let scope = if outside.contains(&child) {
                shadowed.clone()
            } else {
                inner.clone()
            };
            pending.push((child, scope));
        }
    }
    found
}

/// Where a body node is read.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Position {
    /// As a place: a clock operand, a clock argument or a place branch.
    Place,
    /// Anywhere else.
    Other,
}

/// FR-230's check of one clock-reading declaration's body.
///
/// # Errors
///
/// `ill_typed`/`type-mismatch` at a `Clock`-result body that is no place
/// expression; `clock-comparison` at a comparison of two clocks;
/// `negative-clock-constant` or `clock-bound-not-constant` at a bound that
/// is not a time quantity literal or a quantity parameter;
/// `clock-read-outside-constraint` at any other read of a clock parameter
/// or clock field, including an equation that sets a data value from one.
pub(crate) fn check_declaration(
    declaration: &ClockReadingDeclaration,
    declarations: &Declarations<'_>,
) -> Result<(), TemporalCause> {
    let body = Body::of(declaration);
    let root = body.expression().root_id();
    let start = if declaration.result == ClockSlot::Clock {
        if !body.is_place(root, declarations) {
            return Err(TemporalCause::NotAPlaceExpression {
                span: body.span(root),
            });
        }
        Position::Place
    } else {
        Position::Other
    };
    let mut pending = vec![(root, start)];
    while let Some((id, position)) = pending.pop() {
        let Some(node) = body.node(id) else {
            continue;
        };
        match node {
            ExprNode::Name(_) => {
                let clock = body
                    .parameter(declarations, id)
                    .is_some_and(|parameter| parameter.slot != ClockSlot::Data);
                if clock && position != Position::Place {
                    return Err(TemporalCause::ClockReadOutsideConstraint {
                        span: body.span(id),
                    });
                }
            }
            ExprNode::Binary {
                operator,
                left,
                right,
            } if crate::check::timed_model::clock_op_of(*operator).is_some()
                && (body.is_place(*left, declarations) || body.is_place(*right, declarations)) =>
            {
                let (place, bound) = if body.is_place(*left, declarations) {
                    (*left, *right)
                } else {
                    (*right, *left)
                };
                if body.is_place(bound, declarations) {
                    return Err(TemporalCause::ClockComparison {
                        span: body.span(id),
                    });
                }
                if !body.is_bound(bound, declarations) {
                    // An equation that sets a data value from a clock reads
                    // the clock outside a constraint; an order comparison
                    // with a non-constant bound has no constant.
                    return Err(if *operator == BinaryOperator::Equal {
                        TemporalCause::ClockReadOutsideConstraint {
                            span: body.span(place),
                        }
                    } else {
                        TemporalCause::ClockBoundNotConstant {
                            span: body.span(bound),
                        }
                    });
                }
                if let Some(ExprNode::Negate(_)) = body.node(bound) {
                    return Err(TemporalCause::NegativeClockConstant {
                        span: body.span(bound),
                    });
                }
                pending.push((place, Position::Place));
                pending.push((bound, Position::Other));
            }
            ExprNode::If {
                condition,
                then,
                otherwise,
            } if position == Position::Place => {
                pending.push((*condition, Position::Other));
                pending.push((*then, Position::Place));
                pending.push((*otherwise, Position::Place));
            }
            ExprNode::Field { .. } if body.path_kind(id, declarations).is_some() => {
                // A clock or clock-bearing value is read only as a place; a
                // data field of one is a data read.
                if body.path_kind(id, declarations) != Some(PathKind::Data)
                    && position != Position::Place
                {
                    return Err(TemporalCause::ClockReadOutsideConstraint {
                        span: body.span(id),
                    });
                }
            }
            // A quantifier over a clock collection: its source is read as a
            // place, and its body is checked where a call expands it
            // (FR-230 "Quantified reads").
            ExprNode::Query {
                query: BinderQuery::Forall | BinderQuery::Exists,
                source,
                body: quantified,
                ..
            } if body.is_bearing_place(*source, declarations) => {
                pending.push((*source, Position::Place));
                pending.push((*quantified, Position::Other));
            }
            ExprNode::Call { name, arguments } => {
                let called = declarations.named(name);
                if position != Position::Place
                    && called.is_some_and(|called| called.result == ClockSlot::Clock)
                {
                    return Err(TemporalCause::ClockReadOutsideConstraint {
                        span: body.span(id),
                    });
                }
                for (index, argument) in arguments.iter().enumerate() {
                    let slot = called
                        .and_then(|called| called.parameters.get(index).copied())
                        .unwrap_or(ClockSlot::Data);
                    let place = match slot {
                        ClockSlot::Data => None,
                        ClockSlot::Clock => Some(body.is_place(*argument, declarations)),
                        ClockSlot::Bearing => Some(body.is_bearing_place(*argument, declarations)),
                    };
                    let read = match place {
                        None => Position::Other,
                        Some(true) => Position::Place,
                        Some(false) => {
                            return Err(TemporalCause::NotAPlaceExpression {
                                span: body.span(*argument),
                            });
                        }
                    };
                    pending.push((*argument, read));
                }
            }
            _ => pending.extend(
                node.children()
                    .into_iter()
                    .map(|child| (child, Position::Other)),
            ),
        }
    }
    Ok(())
}

/// A clock-reading declaration's argument, read at the call site.
#[derive(Clone)]
enum Argument {
    /// The places a clock argument can denote.
    Places(Places),
    /// A place path below the receiver: `self` (no steps) for an object
    /// parameter, or a clock-bearing record value for a record parameter.
    Path(Vec<ClockPlaceStep>),
    /// A data argument: the call-site term it is, and its value as a
    /// constant time quantity, or why it is none.
    Value {
        term: DataLiteral,
        constant: Box<Result<Rational, ConstantFailure>>,
        /// Its value, when it is an integer or Boolean constant.
        known: Option<Known>,
    },
}

/// The only temporal refusals retained with a data argument's constant
/// result. Keeping this small, copyable failure record lets readers reuse the
/// argument without cloning the complete diagnostic cause graph.
#[derive(Clone)]
enum ConstantFailure {
    NotConstant(Span),
    Negative(Span),
    TimeQuantity(Box<TimeUnitCause>, Span),
}

impl ConstantFailure {
    fn from_temporal(cause: TemporalCause) -> Self {
        match &cause {
            TemporalCause::ClockBoundNotConstant { span } => Self::NotConstant(*span),
            TemporalCause::NegativeClockConstant { span } => Self::Negative(*span),
            TemporalCause::TimeQuantity { cause, span } => {
                Self::TimeQuantity(Box::new((**cause).clone()), *span)
            }
            _ => unreachable!("constant evaluation returns only constant failures"),
        }
    }

    fn into_temporal(self) -> TemporalCause {
        match self {
            Self::NotConstant(span) => TemporalCause::ClockBoundNotConstant { span },
            Self::Negative(span) => TemporalCause::NegativeClockConstant { span },
            Self::TimeQuantity(cause, span) => TemporalCause::TimeQuantity { cause, span },
        }
    }
}

fn retained_constant(result: Result<Rational, TemporalCause>) -> Result<Rational, ConstantFailure> {
    result.map_err(ConstantFailure::from_temporal)
}

impl Argument {
    /// Whether the argument is a constant the checker evaluates, or no data
    /// argument at all.
    fn is_constant(&self) -> bool {
        match self {
            Self::Value {
                constant, known, ..
            } => known.is_some() || constant.is_ok(),
            Self::Places(_) | Self::Path(_) => true,
        }
    }
}

/// A constant a data argument or a condition evaluates to.
enum Known {
    Integer(Integer),
    Boolean(bool),
    /// A union value written `U::member(payload…)` or `U::member`.
    Union {
        member: String,
        payload: Vec<Known>,
    },
}

struct CopyKnown<'a>(std::marker::PhantomData<&'a Known>);

impl<'a> Fold for CopyKnown<'a> {
    type Node = &'a Known;
    type Frame = String;
    type Out = Known;
    type Err = std::convert::Infallible;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        known: &'a Known,
        kids: &mut Kids<'_, '_, &'a Known>,
    ) -> Result<Opened<String, Known>, Self::Err> {
        Ok(match known {
            Known::Integer(value) => Opened::Done(Known::Integer(value.clone())),
            Known::Boolean(value) => Opened::Done(Known::Boolean(*value)),
            Known::Union { member, payload } => {
                let member = member.clone();
                kids.extend(payload);
                Opened::Open(member)
            }
        })
    }

    #[implements("FR-356-AC-14")]
    fn exit(&mut self, member: String, kids: &mut [Known]) -> Result<Known, Self::Err> {
        Ok(Known::Union {
            member,
            payload: kids
                .iter_mut()
                .map(|child| std::mem::replace(child, Known::Boolean(false)))
                .collect(),
        })
    }
}

impl Clone for Known {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        match walk_fold(&mut CopyKnown(std::marker::PhantomData), self) {
            Ok(copy) => copy,
            Err(never) => match never {},
        }
    }
}

impl PartialEq for Known {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (Self::Integer(left), Self::Integer(right)) if left == right => {}
                (Self::Boolean(left), Self::Boolean(right)) if left == right => {}
                (
                    Self::Union {
                        member: left_member,
                        payload: left,
                    },
                    Self::Union {
                        member: right_member,
                        payload: right,
                    },
                ) if left_member == right_member && left.len() == right.len() => {
                    pending.extend(left.iter().zip(right).rev());
                }
                _ => return false,
            }
        }
        true
    }
}

impl std::fmt::Debug for Known {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
        debug_tree(f, self, |known| match known {
            Self::Integer(value) => DebugNode::tuple("Integer", [DebugField::Value(value)]),
            Self::Boolean(value) => DebugNode::tuple("Boolean", [DebugField::Value(value)]),
            Self::Union { member, payload } => DebugNode::record(
                "Union",
                [
                    ("member", DebugField::Value(member)),
                    ("payload", DebugField::Nodes(payload.iter().collect())),
                ],
            ),
        })
    }
}

#[cfg(test)]
mod owned_operation_tests;

impl Drop for Known {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // A union value nests as deep as the expression it was folded from:
        // drop it from an explicit stack, not one native frame per level.
        drop_children(self, |known, pending| {
            if let Self::Union { payload, .. } = known {
                pending.append(payload);
            }
        });
    }
}

/// The constant node `id` of `expression` evaluates to: a literal, a name
/// `resolve` gives a constant, a union value, or an operation over
/// constants. `Err` carries the bit length of an integer result past
/// `bits`; `None` is a value that is not a constant.
fn fold(
    expression: &Expression,
    resolve: &dyn Fn(ExprId) -> Option<Known>,
    id: ExprId,
    bits: u64,
) -> Result<Option<Known>, u64> {
    walk_fold(
        &mut KnownWalk {
            expression,
            resolve,
            bits,
        },
        id,
    )
}

/// The walk of [`fold`]: one node at a time, so the depth of the expression
/// is not the depth of the native stack.
struct KnownWalk<'a> {
    expression: &'a Expression,
    resolve: &'a dyn Fn(ExprId) -> Option<Known>,
    bits: u64,
}

/// What an open node keeps until its operands are folded.
enum KnownFrame {
    /// `U::member(payload…)`, with the member name.
    Union(String),
    Negate,
    Not,
    Operator(BinaryOperator),
}

impl Fold for KnownWalk<'_> {
    type Node = ExprId;
    type Frame = KnownFrame;
    type Out = Option<Known>;
    type Err = u64;

    fn enter(
        &mut self,
        id: ExprId,
        kids: &mut Kids<'_, '_, ExprId>,
    ) -> Result<Opened<KnownFrame, Option<Known>>, u64> {
        let Some(node) = self.expression.get(id).map(|node| node.node()) else {
            return Ok(Opened::Done(None));
        };
        match node {
            ExprNode::Integer(value) => Ok(Opened::Done(bounded(value.clone(), self.bits)?)),
            ExprNode::Boolean(value) => Ok(Opened::Done(Some(Known::Boolean(*value)))),
            ExprNode::Name(name) if name.segments.len() == 1 => {
                Ok(Opened::Done((self.resolve)(id)))
            }
            ExprNode::Name(name) => Ok(Opened::Done(Some(Known::Union {
                member: member_of(name),
                payload: Vec::new(),
            }))),
            ExprNode::Call { name, arguments } if name.segments.len() > 1 => {
                kids.extend(arguments.iter().copied());
                Ok(Opened::Open(KnownFrame::Union(member_of(name))))
            }
            ExprNode::Negate(operand) => {
                kids.push(*operand);
                Ok(Opened::Open(KnownFrame::Negate))
            }
            ExprNode::Not(operand) => {
                kids.push(*operand);
                Ok(Opened::Open(KnownFrame::Not))
            }
            // Both operands are folded, the left first, whether or not the
            // left is a constant: an integer result of the right past the
            // bit limit is refused either way.
            ExprNode::Binary {
                operator,
                left,
                right,
            } => {
                kids.push(*left);
                kids.push(*right);
                Ok(Opened::Open(KnownFrame::Operator(*operator)))
            }
            _ => Ok(Opened::Done(None)),
        }
    }

    fn after_child(&mut self, frame: &mut KnownFrame, child: &Option<Known>) -> Result<Flow, u64> {
        // A union value with an operand that is no constant is none, and its
        // later operands are not read.
        Ok(
            if matches!(frame, KnownFrame::Union(_)) && child.is_none() {
                Flow::Skip
            } else {
                Flow::Continue
            },
        )
    }

    fn exit(
        &mut self,
        frame: KnownFrame,
        kids: &mut [Option<Known>],
    ) -> Result<Option<Known>, u64> {
        match frame {
            KnownFrame::Union(member) => {
                let mut payload = Vec::with_capacity(kids.len());
                for kid in kids.iter_mut() {
                    match kid.take() {
                        Some(known) => payload.push(known),
                        None => return Ok(None),
                    }
                }
                Ok(Some(Known::Union { member, payload }))
            }
            KnownFrame::Negate => match kids[0].take() {
                Some(Known::Integer(ref value)) => bounded(value.neg(), self.bits),
                _ => Ok(None),
            },
            KnownFrame::Not => match kids[0].take() {
                Some(Known::Boolean(value)) => Ok(Some(Known::Boolean(!value))),
                _ => Ok(None),
            },
            KnownFrame::Operator(operator) => {
                let (Some(left), Some(right)) = (kids[0].take(), kids[1].take()) else {
                    return Ok(None);
                };
                operate(operator, left, right, self.bits)
            }
        }
    }
}

/// The last segment of a union member's written name.
fn member_of(name: &NameForm) -> String {
    name.segments.last().cloned().unwrap_or_default()
}

fn bounded(value: Integer, bits: u64) -> Result<Option<Known>, u64> {
    let wide = value.magnitude_bits();
    if wide > bits {
        Err(wide)
    } else {
        Ok(Some(Known::Integer(value)))
    }
}

/// `left operator right` over constants.
fn operate(
    operator: BinaryOperator,
    left: Known,
    right: Known,
    bits: u64,
) -> Result<Option<Known>, u64> {
    let truth = |value: bool| Ok(Some(Known::Boolean(value)));
    match (&left, &right) {
        (Known::Integer(l), Known::Integer(r)) => match operator {
            BinaryOperator::Add => bounded(l.add(r), bits),
            BinaryOperator::Subtract => bounded(l.sub(r), bits),
            BinaryOperator::Multiply => bounded(l.mul(r), bits),
            BinaryOperator::IntegerDiv
            | BinaryOperator::IntegerRem
            | BinaryOperator::IntegerMod => Ok(divide(operator, l, r)),
            BinaryOperator::Equal => truth(l == r),
            BinaryOperator::NotEqual => truth(l != r),
            BinaryOperator::Less => truth(l < r),
            BinaryOperator::LessOrEqual => truth(l <= r),
            BinaryOperator::Greater => truth(l > r),
            BinaryOperator::GreaterOrEqual => truth(l >= r),
            _ => Ok(None),
        },
        (Known::Boolean(l), Known::Boolean(r)) => match operator {
            BinaryOperator::And => truth(*l && *r),
            BinaryOperator::Or => truth(*l || *r),
            BinaryOperator::Implies => truth(!*l || *r),
            BinaryOperator::Equal => truth(l == r),
            BinaryOperator::NotEqual => truth(l != r),
            _ => Ok(None),
        },
        (Known::Union { .. }, Known::Union { .. }) => match operator {
            BinaryOperator::Equal => truth(left == right),
            BinaryOperator::NotEqual => truth(left != right),
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// `div`, `rem` or `mod` of a non-negative dividend by a positive divisor,
/// where every division law gives the same result. A negative operand or a
/// zero divisor is left to the law and the value checker, so it is no
/// constant.
fn divide(operator: BinaryOperator, dividend: &Integer, divisor: &Integer) -> Option<Known> {
    if dividend.is_negative() || divisor.is_negative() {
        return None;
    }
    let divisor = NonZeroInteger::try_from(divisor).ok()?;
    let (quotient, remainder) = dividend.div_rem_truncating(divisor);
    Some(Known::Integer(if operator == BinaryOperator::IntegerDiv {
        quotient
    } else {
        remainder
    }))
}

/// The frame a reading is in: the body of a declaration a call entered,
/// with that call's arguments.
#[derive(Clone)]
struct Current<'e>(Rc<Entered<'e>>);

impl<'e> Current<'e> {
    fn new(entered: Entered<'e>) -> Self {
        Self(Rc::new(entered))
    }

    fn frame(&self) -> Frame<'_, 'e> {
        Frame {
            body: &self.0.body,
            environment: &self.0.environment,
            site: self.0.site,
        }
    }
}

/// A body a call entered: the called body, its arguments, and the
/// outermost call site.
struct Entered<'d> {
    body: Body<'d>,
    environment: BTreeMap<String, Argument>,
    site: ExprId,
}

/// What reading one Boolean body node comes to.
enum Step<'e> {
    /// The node's disjunctive forms, read positively and negated.
    Done((Dnf, Dnf)),
    /// The node is the negation of body node `0`.
    Negate(ExprId),
    /// The node combines two operands the reading reads in turn.
    Split {
        operator: BinaryOperator,
        left: ExprId,
        right: ExprId,
    },
    /// The node's value is that of body node `id`, in the frame `into`
    /// enters (the same frame when `None`).
    Read {
        id: ExprId,
        into: Option<Entered<'e>>,
    },
    /// The node compares the place expression `place` with the bound
    /// `bound`.
    Compare {
        place: ExprId,
        bound: ExprId,
        op: ClockOp,
    },
    /// The node calls the declaration with these argument nodes.
    Call(&'e ClockReadingDeclaration, Vec<ExprId>),
}

/// What reading one place expression node comes to.
enum PlacesStep<'e> {
    Done(Places),
    Read {
        id: ExprId,
        into: Option<Entered<'e>>,
    },
    /// An `if` whose condition is data: read the condition, then each
    /// branch.
    Condition {
        condition: ExprId,
        then: ExprId,
        otherwise: ExprId,
    },
    /// The node calls the declaration with these argument nodes.
    Call(&'e ClockReadingDeclaration, Vec<ExprId>),
}

/// What a reading does next.
enum Task<'e> {
    /// Read place expression `1` in the frame `0`.
    Places(Current<'e>, ExprId),
    /// Read Boolean node `1` in the frame `0`.
    Boolean(Current<'e>, ExprId),
    /// Read call-site node `0` as a place expression.
    Site(ExprId),
    /// Read the rest of a call's arguments.
    Arguments(Arguments<'e>),
}

/// What a finished read comes to.
enum Read {
    Places(Places),
    Boolean((Dnf, Dnf)),
    /// What a call-site node denotes, `None` when it is no place expression.
    Site(Option<Places>),
}

impl Read {
    /// The places of a read that is one. The reading asks for each kind of
    /// result in the one place that is waiting for it, so no other kind
    /// arrives.
    fn places(self) -> Places {
        match self {
            Self::Places(places) => places,
            Self::Boolean(_) | Self::Site(_) => unreachable!("a place read is waiting"),
        }
    }

    /// The forms of a read that is Boolean (see [`Self::places`]).
    fn boolean(self) -> (Dnf, Dnf) {
        match self {
            Self::Boolean(read) => read,
            Self::Places(_) | Self::Site(_) => unreachable!("a Boolean read is waiting"),
        }
    }

    /// The result of a call-site read (see [`Self::places`]).
    fn site(self) -> Option<Places> {
        match self {
            Self::Site(places) => places,
            Self::Places(_) | Self::Boolean(_) => unreachable!("a call-site read is waiting"),
        }
    }
}

/// What the reading is about to do, or what it finished.
enum Next<'e> {
    Task(Task<'e>),
    Read(Read),
}

/// How the body of a called declaration is read once its arguments are.
#[derive(Clone, Copy)]
enum Resume {
    Places,
    Boolean,
}

/// Where a call is written.
enum Origin<'e> {
    /// In the body read in `current`; `recursive` when the callee is already
    /// being expanded.
    Body {
        current: Current<'e>,
        recursive: bool,
        resume: Resume,
    },
    /// At the call-site node `call`.
    Site { call: ExprId, resume: Resume },
}

impl<'e> Origin<'e> {
    fn current(&self) -> Option<Current<'e>> {
        match self {
            Self::Body { current, .. } => Some(current.clone()),
            Self::Site { .. } => None,
        }
    }
}

/// The arguments of one call, read in order: the parameters before `next`
/// are in `bound`.
struct Arguments<'e> {
    called: &'e ClockReadingDeclaration,
    arguments: Vec<ExprId>,
    next: usize,
    bound: BTreeMap<String, Argument>,
    origin: Origin<'e>,
}

/// What a reading does with the result of the node it is reading. The
/// reading keeps its own stack of these instead of nesting, so a recursive
/// declaration, and an argument or condition that is itself a place or
/// Boolean expression, are read to any depth the node limit and work budget
/// admit without nesting the reading.
enum Pending<'e> {
    /// Swap the positive and negated forms.
    Swap,
    /// Read `right` next, in `current`, with `stack` cut back to `depth`.
    Right {
        operator: BinaryOperator,
        right: ExprId,
        current: Current<'e>,
        depth: usize,
    },
    /// Combine the left operand's forms with the result.
    Join {
        operator: BinaryOperator,
        left: (Dnf, Dnf),
    },
    /// The nested read is over: cut the stack of bodies back to `0`.
    Truncate(usize),
    /// The result is the places of a comparison with `bound`.
    Compare {
        current: Current<'e>,
        bound: ExprId,
        op: ClockOp,
    },
    /// The result is the forms of the condition of a place-valued `if`.
    Condition {
        current: Current<'e>,
        condition: ExprId,
        then: ExprId,
        otherwise: ExprId,
    },
    /// The result is the places of the `then` branch.
    Then {
        selected: Dnf,
        rejected: Dnf,
        current: Current<'e>,
        otherwise: ExprId,
    },
    /// The result is the places of the `otherwise` branch.
    Branches {
        selected: Dnf,
        rejected: Dnf,
        then: Places,
    },
    /// The result is the argument `next` of a call.
    Argument(Box<Arguments<'e>>),
    /// The result is the `then` branch of a call-site `if`.
    SiteThen {
        condition: ExprId,
        otherwise: ExprId,
    },
    /// The result is the `otherwise` branch of a call-site `if`.
    SiteBranches {
        condition: ExprId,
        then: Option<Places>,
    },
    /// The result is the places a call-site call denotes.
    Denoted,
    /// The reading of a call-site call is over: the stack of bodies of the
    /// reading it was nested in comes back.
    Restore(Stack),
}

/// The expansion of the calls of one precondition, at one call site.
pub(super) struct Expansion<'e, 'f, 'c> {
    pub(super) located: &'e Located<'f>,
    pub(super) clocks: &'e Clocks<'c>,
    pub(super) declarations: &'e Declarations<'e>,
    /// The object type `self` ranges over at the call site.
    pub(super) context: EffectiveId,
}

/// The not-yet-checked refusal of `construct`, which this build does not
/// expand, at `span`.
fn not_checked(construct: TimedConstruct, span: Span) -> CheckCause {
    CheckCause::TimedNotChecked { construct, span }
}

/// The bodies being expanded, outermost first, to refuse recursion.
type Stack = Vec<String>;

/// A body reading in progress: the body, its parameters' arguments, and
/// the call-site node the outermost call is.
#[derive(Clone, Copy)]
struct Frame<'b, 'd> {
    body: &'b Body<'d>,
    environment: &'b BTreeMap<String, Argument>,
    site: ExprId,
}

impl<'e, 'f, 'c> Expansion<'e, 'f, 'c> {
    /// The places call-site node `id` can denote when it is a place
    /// expression: `self.x`, an `if` whose branches are place expressions,
    /// or a call of a declaration whose result is `Clock`. `None` when it
    /// is none.
    pub(super) fn site_places(
        &self,
        id: ExprId,
        budget: &mut PartBudget,
    ) -> Result<Option<Places>, CheckCause> {
        Ok(self.run(Task::Site(id), &mut Vec::new(), budget)?.site())
    }

    /// The disjunctive forms of the call at call-site node `id` of a
    /// clock-reading predicate, read positively and negated.
    pub(super) fn predicate(
        &self,
        id: ExprId,
        budget: &mut PartBudget,
    ) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
        let Some(ExprNode::Call { name, arguments }) = self.located.node(id) else {
            return Ok(None);
        };
        let Some(declaration) = self.declarations.named(name) else {
            return Ok(None);
        };
        if declaration.result == ClockSlot::Clock {
            // A place expression: the comparison that reads it expands it.
            return Ok(None);
        }
        budget.unfold(self.located.span(id))?;
        let call = Arguments {
            called: declaration,
            arguments: arguments.clone(),
            next: 0,
            bound: BTreeMap::new(),
            origin: Origin::Site {
                call: id,
                resume: Resume::Boolean,
            },
        };
        let read = self.run(Task::Arguments(call), &mut Vec::new(), budget)?;
        Ok(Some(read.boolean()))
    }

    /// The reference fields a call-site argument for an object parameter of
    /// type `type_form` walks from `self`: none for `self`, `[peer]` for
    /// `self.peer`, each a required single reference to an object of the
    /// parameter's type. `None` for any other argument, which is data.
    fn site_object(
        &self,
        declaration: &ClockReadingDeclaration,
        type_form: &fsl_forms::TypeForm,
        argument: ExprId,
    ) -> Option<Vec<ClockPlaceStep>> {
        let (model, expected) = self.declarations.object_type(declaration, type_form)?;
        let path = match self.located.node(argument)? {
            ExprNode::SelfRef => Vec::new(),
            _ => super::self_path(self.located.form, argument)?,
        };
        let (walked, holder) = model.through_references(self.context.clone(), &path);
        (walked == path.len() && model.conforms(holder, expected)).then_some(path)
    }

    /// The record path a call-site argument for a clock-bearing parameter of
    /// type `type_form` denotes: a place path `self.f…` to a value of that
    /// record type.
    fn site_record(
        &self,
        declaration: &ClockReadingDeclaration,
        type_form: &fsl_forms::TypeForm,
        argument: ExprId,
    ) -> Result<Vec<ClockPlaceStep>, CheckCause> {
        let span = self.located.span(argument);
        let not_a_place = || timed(TemporalCause::NotAPlaceExpression { span });
        let Some((_, expected)) = self.declarations.record_type(declaration, type_form) else {
            // A clock-bearing type of the unit's own source: no place of the
            // model holds one.
            return Err(not_a_place());
        };
        let path = super::self_path(self.located.form, argument).ok_or_else(not_a_place)?;
        if self.clocks.model.record_at(self.context.clone(), &path) != Some(&expected) {
            return Err(not_a_place());
        }
        Ok(path)
    }

    /// The collection path a call-site argument for a clock collection
    /// parameter denotes: a place path `self.f…` to a collection of the
    /// receiver holding clock places below its slot.
    fn site_collection(&self, argument: ExprId) -> Result<Vec<ClockPlaceStep>, CheckCause> {
        let span = self.located.span(argument);
        let path = super::self_path(self.located.form, argument)
            .ok_or_else(|| timed(TemporalCause::NotAPlaceExpression { span }))?;
        let collection = self.clocks.fields.iter().any(|clock| {
            self.clocks
                .model
                .conforms(self.context.clone(), clock.owner.clone())
                && clock.path.starts_with(&path)
                && matches!(clock.path.get(path.len()), Some(ClockPlaceStep::Slot(_)))
        });
        if collection {
            Ok(path)
        } else {
            Err(timed(TemporalCause::NotAPlaceExpression { span }))
        }
    }

    /// The receiver path the place path at body node `root` starts from:
    /// none for `self`, an object or record parameter's argument path.
    fn prefix(
        &self,
        frame: &Frame<'_, 'e>,
        root: ExprId,
    ) -> Result<Vec<ClockPlaceStep>, CheckCause> {
        let body = frame.body;
        match body.node(root) {
            Some(ExprNode::SelfRef) => Ok(Vec::new()),
            Some(ExprNode::Name(_)) => match body
                .parameter(self.declarations, root)
                .and_then(|parameter| frame.environment.get(parameter.name))
            {
                Some(Argument::Path(prefix)) => Ok(prefix.clone()),
                // A clock of another object: a place through a reference
                // (FR-230-AC-10's `peer_clock`).
                Some(Argument::Value { .. }) => Err(not_checked(
                    TimedConstruct::ReferencedClock,
                    body.span(root),
                )),
                _ => Err(timed(TemporalCause::NotAPlaceExpression {
                    span: body.span(root),
                })),
            },
            _ => Err(timed(TemporalCause::NotAPlaceExpression {
                span: body.span(root),
            })),
        }
    }

    /// The constant body node `id` evaluates to, with its parameters
    /// replaced by their constant arguments.
    ///
    /// # Errors
    ///
    /// The rational-bit limit, at an integer result too wide for it.
    fn known(
        &self,
        frame: &Frame<'_, 'e>,
        id: ExprId,
        budget: &PartBudget,
    ) -> Result<Option<Known>, CheckCause> {
        let body = frame.body;
        let resolve = |name: ExprId| -> Option<Known> {
            let ExprNode::Name(written) = body.node(name)? else {
                return None;
            };
            match frame.environment.get(&written.name)? {
                Argument::Value { known, .. } => known.clone(),
                _ => None,
            }
        };
        fold(body.expression(), &resolve, id, self.clocks.rational_bits).map_err(|bits| {
            budget.too_wide(
                self.clocks.rational_bits,
                bits,
                self.located.span(frame.site),
            )
        })
    }

    /// The constant call-site node `id` evaluates to.
    ///
    /// # Errors
    ///
    /// The rational-bit limit, at an integer result too wide for it.
    fn site_known(&self, id: ExprId, budget: &PartBudget) -> Result<Option<Known>, CheckCause> {
        fold(
            &self.located.form.expression,
            &|_| None,
            id,
            self.clocks.rational_bits,
        )
        .map_err(|bits| budget.too_wide(self.clocks.rational_bits, bits, self.located.span(id)))
    }

    /// The data term of constant `known`, located at the outermost call.
    fn literal(&self, frame: &Frame<'_, 'e>, known: &Known) -> Result<DataLiteral, CheckCause> {
        let expression = match known {
            Known::Integer(value) => Expression::integer(value.clone()),
            Known::Boolean(value) => Expression::boolean(*value),
            Known::Union { .. } => return Err(timed(self.located.outside(frame.site))),
        };
        let spans = ExpressionSpans::at_point(&expression, self.located.span(frame.site).start)
            .map_err(|_| timed(self.located.outside(frame.site)))?;
        Ok(DataLiteral::Formed(Rc::new(ExpressionForm {
            expression,
            spans,
        })))
    }

    /// The refusal of a read whose unfolding no finite set of atomic
    /// constraints stands for, at the outermost call `site` of the
    /// declaration `name`: the cycle's declarations when it is recursive.
    fn unfolding_refusal(&self, name: &str, site: ExprId) -> CheckCause {
        timed(match self.declarations.cycle(name) {
            Some(cycle) => TemporalCause::ClockReadingCycle {
                cycle: cycle.to_vec(),
                span: self.located.span(site),
            },
            None => self.located.outside(site),
        })
    }

    /// Body node `id`, a data term, read at the call site: its parameters
    /// replaced by their arguments, located at the outermost call.
    ///
    /// # Errors
    ///
    /// `clock-read-outside-constraint` at the first clock read under `id`.
    fn formed(&self, frame: &Frame<'_, 'e>, id: ExprId) -> Result<DataLiteral, CheckCause> {
        let body = frame.body;
        if let Some(read) = body.first_clock_read(id, self.declarations) {
            return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                span: body.span(read),
            }));
        }
        // A bare data parameter is its argument.
        if let Some(Argument::Value { term, .. }) = body
            .parameter(self.declarations, id)
            .and_then(|parameter| frame.environment.get(parameter.name))
        {
            return Ok(term.clone());
        }
        Ok(DataLiteral::Formed(Rc::new(self.grafted(frame, id)?)))
    }

    /// Body node `id` read at the call: each parameter replaced by its
    /// argument (a data argument's term, `self.f…` for a path argument),
    /// every node located at the call site.
    ///
    /// # Errors
    ///
    /// `clock-read-outside-constraint` at a clock parameter, which no data
    /// term stands for.
    fn grafted(&self, frame: &Frame<'_, 'e>, id: ExprId) -> Result<ExpressionForm, CheckCause> {
        let body = frame.body;
        let site_span = self.located.span(frame.site);
        let names: BTreeSet<&str> = frame.environment.keys().map(String::as_str).collect();
        let mut trees: Vec<(ExprId, Expression)> = Vec::new();
        for (occurrence, name) in free_occurrences(body.expression(), id, &names) {
            match frame.environment.get(name) {
                Some(Argument::Value { term, .. }) => trees.push((occurrence, self.term(term)?)),
                // `self.f…`: the receiver's value at the path.
                Some(Argument::Path(path)) => {
                    let mut tree = Expression::self_ref();
                    for step in path {
                        // An argument path names a single record or object,
                        // never a collection slot.
                        let ClockPlaceStep::Field(field) = step else {
                            return Err(timed(TemporalCause::NotAPlaceExpression {
                                span: body.span(occurrence),
                            }));
                        };
                        tree = Expression::field(tree, field.clone());
                    }
                    trees.push((occurrence, tree));
                }
                // A clock parameter read as data was refused above.
                Some(Argument::Places(_)) | None => {
                    return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                        span: body.span(occurrence),
                    }));
                }
            }
        }
        let grafts: BTreeMap<ExprId, &Expression> = trees
            .iter()
            .map(|(occurrence, tree)| (*occurrence, tree))
            .collect();
        let expression = body
            .expression()
            .graft(id, &grafts)
            .ok_or_else(|| timed(self.located.outside(frame.site)))?;
        let spans = ExpressionSpans::at_point(&expression, site_span.start)
            .map_err(|_| timed(self.located.outside(frame.site)))?;
        Ok(ExpressionForm { expression, spans })
    }

    /// The disjunctive forms of the quantifier at body node `id` read at
    /// the call, when it ranges over a clock collection of the receiver.
    fn quantified(
        &self,
        frame: &Frame<'_, 'e>,
        id: ExprId,
        budget: &mut PartBudget,
    ) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
        let form = self.grafted(frame, id)?;
        let Some(located) = Located::of(&form, self.clocks, &self.context) else {
            return Ok(None);
        };
        super::quantified::read(&located, located.root(), self.clocks, &self.context, budget)
    }

    /// The expression a data term denotes.
    fn term(&self, term: &DataLiteral) -> Result<Expression, CheckCause> {
        match term {
            DataLiteral::Site(id) => self
                .located
                .form
                .cut(*id, &BTreeMap::new())
                .map(|form| form.expression)
                .ok_or_else(|| timed(self.located.outside(*id))),
            DataLiteral::Formed(form) | DataLiteral::Element(form, ..) => {
                Ok(form.expression.clone())
            }
            DataLiteral::EmptyCollection(form) => Ok(form.expression.clone()),
            DataLiteral::Family(_)
            | DataLiteral::Presence(_)
            | DataLiteral::ElementPresence(..) => Err(CheckCause::TimedNotChecked {
                construct: crate::check::refusal::TimedConstruct::Clock,
                span: self.located.span(self.located.root()),
            }),
        }
    }

    /// Read `start`, with `stack` the bodies being expanded. The reading
    /// keeps its own stack of what is left to do with each result, so its
    /// depth is the heap's, not the native stack's.
    fn run(
        &self,
        start: Task<'e>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Read, CheckCause> {
        let mut pending: Vec<Pending<'e>> = Vec::new();
        let mut next = Next::Task(start);
        loop {
            next = match next {
                Next::Task(task) => self.advance(task, &mut pending, stack, budget)?,
                Next::Read(read) => match pending.pop() {
                    None => return Ok(read),
                    Some(done) => self.resume(done, read, &mut pending, stack, budget)?,
                },
            };
        }
    }

    /// Do one step of `task`.
    fn advance(
        &self,
        task: Task<'e>,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        Ok(match task {
            Task::Boolean(current, id) => match self.boolean_step(&current.frame(), id, budget)? {
                Step::Done(read) => Next::Read(Read::Boolean(read)),
                Step::Negate(operand) => {
                    pending.push(Pending::Swap);
                    Next::Task(Task::Boolean(current, operand))
                }
                Step::Split {
                    operator,
                    left,
                    right,
                } => {
                    // Each operand left unread is held, so the node limit
                    // bounds how many.
                    budget.charge(1)?;
                    pending.push(Pending::Right {
                        operator,
                        right,
                        current: current.clone(),
                        depth: stack.len(),
                    });
                    Next::Task(Task::Boolean(current, left))
                }
                Step::Read { id: next, into } => {
                    Next::Task(Task::Boolean(into.map_or(current, Current::new), next))
                }
                Step::Compare { place, bound, op } => {
                    pending.push(Pending::Compare {
                        current: current.clone(),
                        bound,
                        op,
                    });
                    pending.push(Pending::Truncate(stack.len()));
                    Next::Task(Task::Places(current, place))
                }
                Step::Call(called, arguments) => self.call(
                    current,
                    called,
                    arguments,
                    Resume::Boolean,
                    pending,
                    stack,
                    budget,
                )?,
            },
            Task::Places(current, id) => match self.places_step(&current.frame(), id, budget)? {
                PlacesStep::Done(places) => Next::Read(Read::Places(places)),
                PlacesStep::Read { id: next, into } => {
                    Next::Task(Task::Places(into.map_or(current, Current::new), next))
                }
                PlacesStep::Condition {
                    condition,
                    then,
                    otherwise,
                } => {
                    pending.push(Pending::Condition {
                        current: current.clone(),
                        condition,
                        then,
                        otherwise,
                    });
                    pending.push(Pending::Truncate(stack.len()));
                    Next::Task(Task::Boolean(current, condition))
                }
                PlacesStep::Call(called, arguments) => self.call(
                    current,
                    called,
                    arguments,
                    Resume::Places,
                    pending,
                    stack,
                    budget,
                )?,
            },
            Task::Site(id) => self.site_step(id, pending, stack, budget)?,
            Task::Arguments(call) => self.read_arguments(call, pending, stack, budget)?,
        })
    }

    /// Finish the reading of `read`, the result `done` was waiting for.
    fn resume(
        &self,
        done: Pending<'e>,
        read: Read,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        Ok(match done {
            Pending::Swap => {
                let (positive, negative) = read.boolean();
                Next::Read(Read::Boolean((negative, positive)))
            }
            Pending::Right {
                operator,
                right,
                current,
                depth,
            } => {
                stack.truncate(depth);
                pending.push(Pending::Join {
                    operator,
                    left: read.boolean(),
                });
                Next::Task(Task::Boolean(current, right))
            }
            Pending::Join {
                operator,
                left: (lp, ln),
            } => {
                let (rp, rn) = read.boolean();
                Next::Read(Read::Boolean(match operator {
                    BinaryOperator::And => (budget.product(&lp, &rp)?, [ln, rn].concat()),
                    BinaryOperator::Or => ([lp, rp].concat(), budget.product(&ln, &rn)?),
                    _ => ([ln, rp].concat(), budget.product(&lp, &rn)?),
                }))
            }
            Pending::Truncate(depth) => {
                stack.truncate(depth);
                Next::Read(read)
            }
            Pending::Compare { current, bound, op } => {
                let frame = current.frame();
                let bound = self.bound(&frame, bound)?;
                Next::Read(Read::Boolean(constraints(
                    read.places(),
                    op,
                    &bound,
                    self.located.span(frame.site),
                )))
            }
            Pending::Condition {
                current,
                condition,
                then,
                otherwise,
            } => {
                // The condition is data: a clock read there selects no place.
                let (selected, rejected) = read.boolean();
                if selected
                    .iter()
                    .chain(&rejected)
                    .any(|(_, clocks)| !clocks.is_empty())
                {
                    return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                        span: current.frame().body.span(condition),
                    }));
                }
                pending.push(Pending::Then {
                    selected,
                    rejected,
                    current: current.clone(),
                    otherwise,
                });
                pending.push(Pending::Truncate(stack.len()));
                Next::Task(Task::Places(current, then))
            }
            Pending::Then {
                selected,
                rejected,
                current,
                otherwise,
            } => {
                pending.push(Pending::Branches {
                    selected,
                    rejected,
                    then: read.places(),
                });
                pending.push(Pending::Truncate(stack.len()));
                Next::Task(Task::Places(current, otherwise))
            }
            Pending::Branches {
                selected,
                rejected,
                then,
            } => {
                let otherwise = read.places();
                let mut places = Vec::new();
                for (condition, branch) in [(selected, then), (rejected, otherwise)] {
                    for (literals, _) in condition {
                        for (selecting, place) in &branch {
                            places.push((
                                literals.iter().chain(selecting).cloned().collect(),
                                place.clone(),
                            ));
                        }
                    }
                }
                budget.charge(places.len())?;
                Next::Read(Read::Places(places))
            }
            Pending::Argument(call) => self.argument_read(*call, read, pending, stack, budget)?,
            Pending::SiteThen {
                condition,
                otherwise,
            } => {
                pending.push(Pending::SiteBranches {
                    condition,
                    then: read.site(),
                });
                Next::Task(Task::Site(otherwise))
            }
            Pending::SiteBranches { condition, then } => {
                let (Some(then), Some(otherwise)) = (then, read.site()) else {
                    return Ok(Next::Read(Read::Site(None)));
                };
                let mut places = guarded(then, (DataLiteral::Site(condition), true));
                places.extend(guarded(otherwise, (DataLiteral::Site(condition), false)));
                budget.charge(places.len())?;
                Next::Read(Read::Site(Some(places)))
            }
            Pending::Denoted => Next::Read(Read::Site(Some(read.places()))),
            Pending::Restore(saved) => {
                *stack = saved;
                Next::Read(read)
            }
        })
    }

    /// One step of reading call-site node `id` as a place expression.
    fn site_step(
        &self,
        id: ExprId,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        if let Some(clock) = self.located.clock(id) {
            return Ok(Next::Read(Read::Site(Some(vec![(
                Vec::new(),
                Place {
                    via: Vec::new(),
                    clock,
                    parameter: None,
                },
            )]))));
        }
        // A `Clock` parameter: one place for each clock field of its range,
        // the one an instance binds it to.
        if let Some(parameter) = self.located.parameter(id) {
            budget.charge(parameter.range.len())?;
            return Ok(Next::Read(Read::Site(Some(
                parameter
                    .range
                    .iter()
                    .map(|clock| {
                        (
                            Vec::new(),
                            Place {
                                via: Vec::new(),
                                clock: *clock,
                                parameter: Some(parameter.position),
                            },
                        )
                    })
                    .collect(),
            ))));
        }
        match self.located.node(id) {
            Some(ExprNode::If {
                condition,
                then,
                otherwise,
            }) => {
                if self.located.reads_clock(*condition) {
                    return Err(timed(self.located.outside(*condition)));
                }
                pending.push(Pending::SiteThen {
                    condition: *condition,
                    otherwise: *otherwise,
                });
                Ok(Next::Task(Task::Site(*then)))
            }
            Some(ExprNode::Call { name, arguments }) => {
                let Some(declaration) = self.declarations.named(name) else {
                    return Ok(Next::Read(Read::Site(None)));
                };
                if declaration.result != ClockSlot::Clock {
                    return Ok(Next::Read(Read::Site(None)));
                }
                budget.unfold(self.located.span(id))?;
                let call = Arguments {
                    called: declaration,
                    arguments: arguments.clone(),
                    next: 0,
                    bound: BTreeMap::new(),
                    origin: Origin::Site {
                        call: id,
                        resume: Resume::Places,
                    },
                };
                self.read_arguments(call, pending, stack, budget)
            }
            _ => Ok(Next::Read(Read::Site(None))),
        }
    }

    /// Enter the called declaration `called` from `current`: charge the
    /// unfolding and read the arguments, then (see [`Self::finish_call`])
    /// refuse a recursive call whose data is not constant.
    #[allow(clippy::too_many_arguments)]
    fn call(
        &self,
        current: Current<'e>,
        called: &'e ClockReadingDeclaration,
        arguments: Vec<ExprId>,
        resume: Resume,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        let recursive = stack.contains(&called.function.name);
        budget.unfold(self.located.span(current.frame().site))?;
        let call = Arguments {
            called,
            arguments,
            next: 0,
            bound: BTreeMap::new(),
            origin: Origin::Body {
                current,
                recursive,
                resume,
            },
        };
        self.read_arguments(call, pending, stack, budget)
    }

    /// Read the arguments of `call` from the one it stopped at, by parameter
    /// name of the called declaration: a call written in a body reads a
    /// `Clock` argument as the places of the body's place expression; a call
    /// at the call site reads it as the call-site places. A `Clock` argument
    /// is left waiting for that read.
    fn read_arguments(
        &self,
        mut call: Arguments<'e>,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        let called = call.called;
        loop {
            let at = call.next;
            let (Some((name, type_form)), Some(slot), Some(argument)) = (
                called.function.parameters.get(at),
                called.parameters.get(at).copied(),
                call.arguments.get(at).copied(),
            ) else {
                return self.finish_call(call, pending, stack);
            };
            let read = if let Some(current) = call.origin.current() {
                let frame = current.frame();
                let body = frame.body;
                match slot {
                    ClockSlot::Clock => {
                        pending.push(Pending::Argument(Box::new(call)));
                        pending.push(Pending::Truncate(stack.len()));
                        return Ok(Next::Task(Task::Places(current, argument)));
                    }
                    ClockSlot::Bearing => {
                        if let Some(passed) = body
                            .parameter(self.declarations, argument)
                            .and_then(|parameter| frame.environment.get(parameter.name))
                        {
                            passed.clone()
                        } else {
                            let (root, steps) = body.path(argument).ok_or_else(|| {
                                timed(TemporalCause::NotAPlaceExpression {
                                    span: body.span(argument),
                                })
                            })?;
                            let mut path = self.prefix(&frame, root)?;
                            path.extend(steps);
                            let expected = self.declarations.record_type(called, type_form);
                            if expected.as_ref().map(|(_, key)| key)
                                != self.clocks.model.record_at(self.context.clone(), &path)
                            {
                                return Err(timed(TemporalCause::NotAPlaceExpression {
                                    span: body.span(argument),
                                }));
                            }
                            Argument::Path(path)
                        }
                    }
                    ClockSlot::Data => {
                        if let Some(passed) = body
                            .parameter(self.declarations, argument)
                            .and_then(|parameter| frame.environment.get(parameter.name))
                        {
                            passed.clone()
                        } else if matches!(body.node(argument), Some(ExprNode::SelfRef))
                            && self.declarations.object_type(called, type_form).is_some()
                        {
                            Argument::Path(Vec::new())
                        } else {
                            let constant = match body.node(argument) {
                                Some(ExprNode::Quantity(quantity)) => {
                                    self.clocks.quantity(quantity)
                                }
                                Some(ExprNode::Negate(operand))
                                    if matches!(
                                        body.node(*operand),
                                        Some(ExprNode::Quantity(_))
                                    ) =>
                                {
                                    Err(TemporalCause::NegativeClockConstant {
                                        span: body.span(argument),
                                    })
                                }
                                _ => Err(TemporalCause::ClockBoundNotConstant {
                                    span: body.span(argument),
                                }),
                            };
                            let known = self.known(&frame, argument, budget)?;
                            let term = match &known {
                                Some(known @ (Known::Integer(_) | Known::Boolean(_))) => {
                                    self.literal(&frame, known)?
                                }
                                _ => self.formed(&frame, argument)?,
                            };
                            Argument::Value {
                                term,
                                constant: Box::new(retained_constant(constant)),
                                known,
                            }
                        }
                    }
                }
            } else {
                match slot {
                    ClockSlot::Clock => {
                        pending.push(Pending::Argument(Box::new(call)));
                        return Ok(Next::Task(Task::Site(argument)));
                    }
                    ClockSlot::Bearing if matches!(type_form.head, TypeFormHead::Collection(_)) => {
                        Argument::Path(self.site_collection(argument)?)
                    }
                    ClockSlot::Bearing => {
                        Argument::Path(self.site_record(called, type_form, argument)?)
                    }
                    ClockSlot::Data => {
                        if self.located.reads_clock(argument) {
                            return Err(timed(self.located.outside(argument)));
                        }
                        if let Some(path) = self.site_object(called, type_form, argument) {
                            // `self`, or an object `self` refers to.
                            Argument::Path(path)
                        } else {
                            Argument::Value {
                                term: DataLiteral::Site(argument),
                                constant: Box::new(retained_constant(
                                    self.located.constant(argument, self.clocks),
                                )),
                                known: self.site_known(argument, budget)?,
                            }
                        }
                    }
                }
            };
            call.bound.insert(name.clone(), read);
            call.next += 1;
        }
    }

    /// The result `read` of the `Clock` argument of `call` that was waiting
    /// for it: bind it, and read on.
    fn argument_read(
        &self,
        mut call: Arguments<'e>,
        read: Read,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
        budget: &mut PartBudget,
    ) -> Result<Next<'e>, CheckCause> {
        let at = call.next;
        let argument = call.arguments[at];
        let bound = match (&call.origin, read) {
            (Origin::Body { .. }, read) => Argument::Places(read.places()),
            (Origin::Site { call: site, .. }, read) => match read.site() {
                Some(places) => Argument::Places(places),
                // A clock of another object, read through a binder, is a
                // clock read outside a constraint, at the call.
                None if self.located.reads_clock(argument) => {
                    return Err(timed(self.located.outside(*site)));
                }
                None => {
                    return Err(timed(TemporalCause::NotAPlaceExpression {
                        span: self.located.span(argument),
                    }));
                }
            },
        };
        call.bound
            .insert(call.called.function.parameters[at].0.clone(), bound);
        call.next += 1;
        self.read_arguments(call, pending, stack, budget)
    }

    /// The arguments of `call` are read: a call written in a body refuses a
    /// recursive call whose data is not constant and enters the callee's
    /// body; a call at the call site reads the callee's body with the stack
    /// of bodies starting from the callee.
    fn finish_call(
        &self,
        call: Arguments<'e>,
        pending: &mut Vec<Pending<'e>>,
        stack: &mut Stack,
    ) -> Result<Next<'e>, CheckCause> {
        let Arguments {
            called,
            bound: environment,
            origin,
            ..
        } = call;
        let name = &called.function.name;
        Ok(Next::Task(match origin {
            Origin::Body {
                current,
                recursive,
                resume,
            } => {
                let site = current.frame().site;
                if recursive && !environment.values().all(Argument::is_constant) {
                    return Err(self.unfolding_refusal(name, site));
                }
                if !recursive {
                    stack.push(name.clone());
                }
                let entered = Current::new(Entered {
                    body: Body::of(called),
                    environment,
                    site,
                });
                let root = entered.frame().body.expression().root_id();
                match resume {
                    Resume::Places => Task::Places(entered, root),
                    Resume::Boolean => Task::Boolean(entered, root),
                }
            }
            Origin::Site { call, resume } => {
                let entered = Current::new(Entered {
                    body: Body::of(called),
                    environment,
                    site: call,
                });
                let root = entered.frame().body.expression().root_id();
                pending.push(Pending::Restore(std::mem::replace(
                    stack,
                    vec![name.clone()],
                )));
                match resume {
                    Resume::Places => {
                        pending.push(Pending::Denoted);
                        Task::Places(entered, root)
                    }
                    Resume::Boolean => Task::Boolean(entered, root),
                }
            }
        }))
    }

    /// One step of reading place expression `id`.
    fn places_step(
        &self,
        frame: &Frame<'_, 'e>,
        id: ExprId,
        budget: &mut PartBudget,
    ) -> Result<PlacesStep<'e>, CheckCause> {
        let body = frame.body;
        let not_a_place = || {
            timed(TemporalCause::NotAPlaceExpression {
                span: body.span(id),
            })
        };
        match body.node(id) {
            Some(ExprNode::Name(_)) => match body
                .parameter(self.declarations, id)
                .and_then(|parameter| frame.environment.get(parameter.name))
            {
                Some(Argument::Places(places)) => Ok(PlacesStep::Done(places.clone())),
                _ => Err(not_a_place()),
            },
            Some(ExprNode::Field { .. }) => {
                let (root, steps) = body.path(id).ok_or_else(not_a_place)?;
                let mut path = self.prefix(frame, root)?;
                path.extend(steps);
                // A clock of another object: the leading reference fields
                // select the object holding it (FR-230-AC-10's `peer`).
                let (walked, holder) = self
                    .clocks
                    .model
                    .through_references(self.context.clone(), &path);
                let (via, rest) = path.split_at(walked);
                let clock = self
                    .clocks
                    .fields
                    .iter()
                    .position(|clock| {
                        clock.path == rest
                            && self
                                .clocks
                                .model
                                .conforms(holder.clone(), clock.owner.clone())
                    })
                    .map(ClockId::from_index)
                    .ok_or_else(not_a_place)?;
                Ok(PlacesStep::Done(vec![(
                    Vec::new(),
                    Place {
                        parameter: None,
                        via: via.to_vec(),
                        clock,
                    },
                )]))
            }
            Some(ExprNode::If {
                condition,
                then,
                otherwise,
            }) => {
                // A condition over constants keeps the branch it selects.
                match self.known(frame, *condition, budget)? {
                    Some(Known::Boolean(true)) => {
                        return Ok(PlacesStep::Read {
                            id: *then,
                            into: None,
                        });
                    }
                    Some(Known::Boolean(false)) => {
                        return Ok(PlacesStep::Read {
                            id: *otherwise,
                            into: None,
                        });
                    }
                    _ => {}
                }
                // A recursive unfolding has no finite set of places for a
                // condition that is not a constant.
                let name = &body.declaration.function.name;
                if self.declarations.cycle(name).is_some() {
                    return Err(self.unfolding_refusal(name, frame.site));
                }
                // The condition is data, read next; then each branch.
                Ok(PlacesStep::Condition {
                    condition: *condition,
                    then: *then,
                    otherwise: *otherwise,
                })
            }
            Some(ExprNode::Call { name, arguments }) => {
                let called = self
                    .declarations
                    .named(name)
                    .filter(|called| called.result == ClockSlot::Clock)
                    .ok_or_else(not_a_place)?;
                Ok(PlacesStep::Call(called, arguments.clone()))
            }
            _ => Err(not_a_place()),
        }
    }

    /// The constant body node `id` denotes as a bound.
    fn bound(&self, frame: &Frame<'_, 'e>, id: ExprId) -> Result<Rational, CheckCause> {
        let body = frame.body;
        match body.node(id) {
            Some(ExprNode::Quantity(quantity)) => self.clocks.quantity(quantity).map_err(timed),
            Some(ExprNode::Name(_)) => match body
                .parameter(self.declarations, id)
                .and_then(|parameter| frame.environment.get(parameter.name))
            {
                Some(Argument::Value { constant, .. }) => match constant.as_ref() {
                    Ok(value) => Ok(value.clone()),
                    Err(failure) => Err(timed(failure.clone().into_temporal())),
                },
                _ => Err(timed(TemporalCause::ClockBoundNotConstant {
                    span: body.span(id),
                })),
            },
            Some(ExprNode::Negate(_)) => Err(timed(TemporalCause::NegativeClockConstant {
                span: body.span(id),
            })),
            _ => Err(timed(TemporalCause::ClockBoundNotConstant {
                span: body.span(id),
            })),
        }
    }

    /// One step of reading Boolean body node `id`.
    fn boolean_step(
        &self,
        frame: &Frame<'_, 'e>,
        id: ExprId,
        budget: &mut PartBudget,
    ) -> Result<Step<'e>, CheckCause> {
        let body = frame.body;
        let name = &body.declaration.function.name;
        let truth = || vec![(Vec::new(), Vec::new())];
        let done = |read| Ok(Step::Done(read));
        match body.node(id) {
            Some(ExprNode::Boolean(true)) => done((truth(), Vec::new())),
            Some(ExprNode::Boolean(false)) => done((Vec::new(), truth())),
            Some(ExprNode::Not(operand)) => Ok(Step::Negate(*operand)),
            // An `if` that reads a clock keeps the branch its condition
            // selects; a condition that is not a constant has no finite set
            // of atomic constraints.
            Some(ExprNode::If {
                condition,
                then,
                otherwise,
            }) if body.first_clock_read(id, self.declarations).is_some() => {
                let selected = match self.known(frame, *condition, budget)? {
                    Some(Known::Boolean(true)) => *then,
                    Some(Known::Boolean(false)) => *otherwise,
                    _ => return Err(self.unfolding_refusal(name, frame.site)),
                };
                Ok(Step::Read {
                    id: selected,
                    into: None,
                })
            }
            // A `case` that reads a clock keeps the arm its scrutinee
            // selects, its binders bound to the payload.
            Some(ExprNode::Case(case))
                if body.first_clock_read(id, self.declarations).is_some() =>
            {
                let Some(mut known) = self.known(frame, case.scrutinee, budget)? else {
                    return Err(self.unfolding_refusal(name, frame.site));
                };
                let Known::Union { member, payload } = &mut known else {
                    return Err(self.unfolding_refusal(name, frame.site));
                };
                let (member, payload) = (std::mem::take(member), std::mem::take(payload));
                let Some(arm) = case.arms.iter().find(|arm| {
                    arm.member.segments.last() == Some(&member)
                        && arm.binders.len() == payload.len()
                }) else {
                    return Err(self.unfolding_refusal(name, frame.site));
                };
                let mut environment = frame.environment.clone();
                for (binder, value) in arm.binders.iter().zip(payload) {
                    environment.insert(
                        binder.name.clone(),
                        Argument::Value {
                            term: self.literal(frame, &value)?,
                            constant: Box::new(Err(ConstantFailure::NotConstant(
                                body.span(arm.body),
                            ))),
                            known: Some(value),
                        },
                    );
                }
                Ok(Step::Read {
                    id: arm.body,
                    into: Some(Entered {
                        body: Body::of(body.declaration),
                        environment,
                        site: frame.site,
                    }),
                })
            }
            Some(ExprNode::Binary {
                operator:
                    operator @ (BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies),
                left,
                right,
            }) if body.first_clock_read(id, self.declarations).is_some() => Ok(Step::Split {
                operator: *operator,
                left: *left,
                right: *right,
            }),
            Some(ExprNode::Binary {
                operator,
                left,
                right,
            }) if body.is_place(*left, self.declarations)
                || body.is_place(*right, self.declarations) =>
            {
                let Some(op) = crate::check::timed_model::clock_op_of(*operator) else {
                    return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                        span: body.span(id),
                    }));
                };
                let (place, bound, op) = if body.is_place(*left, self.declarations) {
                    (*left, *right, op)
                } else {
                    (
                        *right,
                        *left,
                        crate::check::timed_model::clock_op_mirrored(op),
                    )
                };
                Ok(Step::Compare { place, bound, op })
            }
            Some(ExprNode::Call { name, arguments })
                if self
                    .declarations
                    .named(name)
                    .is_some_and(|called| called.result != ClockSlot::Clock) =>
            {
                let Some(called) = self.declarations.named(name) else {
                    return Err(timed(self.located.outside(frame.site)));
                };
                Ok(Step::Call(called, arguments.clone()))
            }
            // A quantifier over a clock collection (FR-230 "Quantified
            // reads"): read at the call site, its source the receiver's
            // collection its argument names.
            Some(ExprNode::Query {
                query: BinderQuery::Forall | BinderQuery::Exists,
                ..
            }) => match self.quantified(frame, id, budget)? {
                Some(read) => done(read),
                None => {
                    let literal = self.formed(frame, id)?;
                    done((
                        vec![(vec![(literal.clone(), true)], Vec::new())],
                        vec![(vec![(literal, false)], Vec::new())],
                    ))
                }
            },
            // A data predicate: read at the call site.
            _ => {
                let literal = self.formed(frame, id)?;
                done((
                    vec![(vec![(literal.clone(), true)], Vec::new())],
                    vec![(vec![(literal, false)], Vec::new())],
                ))
            }
        }
    }
}

/// `places`, each selected also by `literal`.
fn guarded(places: Places, literal: (DataLiteral, bool)) -> Places {
    places
        .into_iter()
        .map(|(mut literals, clock)| {
            literals.insert(0, literal.clone());
            (literals, clock)
        })
        .collect()
}

/// The disjunctive forms of `place ~ bound` over `places`, read positively
/// and negated. The places' selecting conditions are exclusive and
/// exhaustive (each place expression's branches partition its conditions),
/// so the negation is the same places with each constraint negated.
pub(super) fn constraints(places: Places, op: ClockOp, bound: &Rational, span: Span) -> (Dnf, Dnf) {
    let constraint = |place: &Place, op: ClockOp| ClockConstraintDraft {
        clock: place.clock,
        via: place.via.clone(),
        slots: Vec::new(),
        binding: None,
        op,
        bound: bound.clone(),
        site: super::TimedSite::Source(span),
        parameter: place.parameter,
    };
    let positive = places
        .iter()
        .map(|(literals, place)| (literals.clone(), vec![constraint(place, op)]))
        .collect();
    let negative = places
        .iter()
        .flat_map(|(literals, place)| {
            crate::check::timed_model::clock_op_negated(op)
                .into_iter()
                .map(move |negated| (literals.clone(), vec![constraint(place, negated)]))
        })
        .collect();
    (positive, negative)
}

/// The span of the first call of a clock-reading declaration in
/// `expression`, which no clock rule admits there.
pub(super) fn first_call(
    declarations: &Declarations<'_>,
    expression: &Expression,
    spans: &ExpressionSpans,
) -> Option<Span> {
    let spans = spans.of_nodes(expression)?;
    expression
        .iter()
        .filter(|node| declarations.is_call(expression, node.id()))
        .filter_map(|node| spans.get(node.id().index()).copied())
        .min_by_key(|span| span.start)
}

/// The region site a clock-reading declaration's name is registered under,
/// which locates a refusal of the declaration as a whole.
pub(crate) fn site(name: &str) -> String {
    format!("clock-reading {name}")
}

/// The first cycle of calls among `declarations` (FR-146's call graph over
/// them) with a member written without `decreases`, as the member names
/// from the first member back to it, and the name of its first member: a
/// recursive declaration with no measure (FR-091-AC-30 `missing-measure`).
pub(crate) fn unmeasured_cycle(
    declarations: &[ClockReadingDeclaration],
) -> Option<(Vec<String>, &str)> {
    let calls = call_graph(declarations);
    for (start, declaration) in declarations.iter().enumerate() {
        let Some(members) = cycle_from(&calls, start) else {
            continue;
        };
        let unmeasured = members.iter().any(|member| {
            declarations
                .get(*member)
                .is_some_and(|member| member.function.measure.is_none())
        });
        if unmeasured {
            let names = members
                .iter()
                .filter_map(|member| declarations.get(*member))
                .map(|member| member.function.name.clone())
                .collect();
            return Some((names, declaration.function.name.as_str()));
        }
    }
    None
}

/// The declarations each of `declarations` calls, by position (FR-146's call
/// graph over them).
fn call_graph(declarations: &[ClockReadingDeclaration]) -> Vec<Vec<usize>> {
    let index: BTreeMap<&str, usize> = declarations
        .iter()
        .enumerate()
        .map(|(position, declaration)| (declaration.function.name.as_str(), position))
        .collect();
    declarations
        .iter()
        .map(|declaration| {
            let mut called: Vec<usize> = declaration
                .function
                .body
                .iter()
                .filter_map(|node| match node.node() {
                    ExprNode::Call { name, .. } if name.segments.len() == 1 => {
                        index.get(name.name.as_str()).copied()
                    }
                    _ => None,
                })
                .collect();
            called.sort_unstable();
            called.dedup();
            called
        })
        .collect()
}

/// The shortest call path from declaration `start` back to itself, as the
/// positions from `start` to `start`; `None` when `start` is not recursive.
fn cycle_from(calls: &[Vec<usize>], start: usize) -> Option<Vec<usize>> {
    let mut previous: BTreeMap<usize, usize> = BTreeMap::new();
    let mut pending = std::collections::VecDeque::from([start]);
    let mut closing = None;
    'walk: while let Some(at) = pending.pop_front() {
        for &next in calls.get(at).into_iter().flatten() {
            if next == start {
                closing = Some(at);
                break 'walk;
            }
            if previous.contains_key(&next) {
                continue;
            }
            previous.insert(next, at);
            pending.push_back(next);
        }
    }
    let mut at = closing?;
    let mut members = vec![start];
    let mut back = Vec::new();
    while at != start {
        back.push(at);
        at = previous.get(&at).copied().unwrap_or(start);
    }
    members.extend(back.into_iter().rev());
    members.push(start);
    Some(members)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::Meter;
    use fsl_forms::{ArmForm, BuiltinType, CaseForm, DeclaredName, FunctionDeclaration, TypeForm};
    use ix_trace_rs::trace;

    use super::super::stack_safe_fixture::{located, Fixture, Tree};
    use super::*;
    use crate::check::family::SCALAR_LIMITS_UNLIMITED;
    use crate::small_stack::on_small_stack;

    /// How deep the deep tests nest: a native frame per level overflows the
    /// 512 KiB stack long before it.
    const DEEP: usize = 100_000;

    fn point(at: usize) -> Span {
        Span { start: at, end: at }
    }

    // -- `fold` --

    /// The body of `fold` before it was made stack-safe.
    fn fold_recursive(
        expression: &Expression,
        resolve: &dyn Fn(ExprId) -> Option<Known>,
        id: ExprId,
        bits: u64,
    ) -> Result<Option<Known>, u64> {
        let Some(node) = expression.get(id).map(|node| node.node()) else {
            return Ok(None);
        };
        let again = |id: ExprId| fold_recursive(expression, resolve, id, bits);
        match node {
            ExprNode::Integer(value) => bounded(value.clone(), bits),
            ExprNode::Boolean(value) => Ok(Some(Known::Boolean(*value))),
            ExprNode::Name(name) if name.segments.len() == 1 => Ok(resolve(id)),
            ExprNode::Name(name) => Ok(Some(Known::Union {
                member: member_of(name),
                payload: Vec::new(),
            })),
            ExprNode::Call { name, arguments } if name.segments.len() > 1 => {
                let mut payload = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    match again(*argument)? {
                        Some(known) => payload.push(known),
                        None => return Ok(None),
                    }
                }
                Ok(Some(Known::Union {
                    member: member_of(name),
                    payload,
                }))
            }
            ExprNode::Negate(operand) => match again(*operand)? {
                Some(Known::Integer(ref value)) => bounded(value.neg(), bits),
                _ => Ok(None),
            },
            ExprNode::Not(operand) => match again(*operand)? {
                Some(Known::Boolean(value)) => Ok(Some(Known::Boolean(!value))),
                _ => Ok(None),
            },
            ExprNode::Binary {
                operator,
                left,
                right,
            } => {
                let (Some(left), Some(right)) = (again(*left)?, again(*right)?) else {
                    return Ok(None);
                };
                operate(*operator, left, right, bits)
            }
            _ => Ok(None),
        }
    }

    fn qualified(text: &str) -> NameForm {
        NameForm {
            name: text.to_owned(),
            segments: text.split("::").map(str::to_owned).collect(),
            span: point(0),
        }
    }

    /// A constant expression of the shapes `fold` reads.
    #[derive(Clone)]
    enum Term {
        Integer(u64),
        Boolean(bool),
        Single,
        Qualified,
        Other,
        Call(Vec<Term>),
        Negate(Box<Term>),
        Not(Box<Term>),
        Binary(BinaryOperator, Box<Term>, Box<Term>),
    }

    fn push_term(term: &Term, tree: &mut Tree) -> ExprId {
        match term {
            Term::Integer(value) => tree.push(ExprNode::Integer(Integer::from(*value))),
            Term::Boolean(value) => tree.push(ExprNode::Boolean(*value)),
            Term::Single => tree.name("x"),
            Term::Qualified => tree.push(ExprNode::Name(qualified("U::a"))),
            Term::Other => tree.push(ExprNode::Null),
            Term::Call(arguments) => {
                let arguments = arguments.iter().map(|term| push_term(term, tree)).collect();
                tree.push(ExprNode::Call {
                    name: qualified("U::m"),
                    arguments,
                })
            }
            Term::Negate(operand) => {
                let operand = push_term(operand, tree);
                tree.push(ExprNode::Negate(operand))
            }
            Term::Not(operand) => {
                let operand = push_term(operand, tree);
                tree.push(ExprNode::Not(operand))
            }
            Term::Binary(operator, left, right) => {
                let left = push_term(left, tree);
                let right = push_term(right, tree);
                tree.push(ExprNode::Binary {
                    operator: *operator,
                    left,
                    right,
                })
            }
        }
    }

    /// FR-356-AC-11: the stack-safe `fold` returns what the recursive body
    /// does, wide results and unknown operands included, over the constant
    /// expressions of up to two levels.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reading_fold_matches_recursive() {
        let leaves = vec![
            Term::Integer(5),
            Term::Integer(1 << 40),
            Term::Boolean(true),
            Term::Single,
            Term::Qualified,
            Term::Other,
        ];
        let operators = [
            BinaryOperator::Add,
            BinaryOperator::Subtract,
            BinaryOperator::Multiply,
            BinaryOperator::IntegerDiv,
            BinaryOperator::Less,
            BinaryOperator::Equal,
            BinaryOperator::And,
            BinaryOperator::Implies,
        ];
        let mut one = leaves.clone();
        for leaf in &leaves {
            one.push(Term::Negate(Box::new(leaf.clone())));
            one.push(Term::Not(Box::new(leaf.clone())));
            for other in &leaves {
                one.push(Term::Call(vec![leaf.clone(), other.clone()]));
                for operator in operators {
                    one.push(Term::Binary(
                        operator,
                        Box::new(leaf.clone()),
                        Box::new(other.clone()),
                    ));
                }
            }
        }
        let mut all = one.clone();
        for inner in &one {
            all.push(Term::Negate(Box::new(inner.clone())));
            all.push(Term::Not(Box::new(inner.clone())));
            for leaf in &leaves {
                all.push(Term::Call(vec![inner.clone(), leaf.clone()]));
                for operator in [
                    BinaryOperator::Add,
                    BinaryOperator::And,
                    BinaryOperator::Equal,
                ] {
                    all.push(Term::Binary(
                        operator,
                        Box::new(inner.clone()),
                        Box::new(leaf.clone()),
                    ));
                    all.push(Term::Binary(
                        operator,
                        Box::new(leaf.clone()),
                        Box::new(inner.clone()),
                    ));
                }
            }
        }
        let resolve = |_: ExprId| Some(Known::Integer(Integer::from(7_u64)));
        let (mut known, mut unknown, mut wide) = (0, 0, 0);
        for term in &all {
            let mut tree = Tree::new();
            push_term(term, &mut tree);
            let expression = tree.expression();
            let root = expression.root_id();
            for bits in [8, 64] {
                let old = fold_recursive(&expression, &resolve, root, bits);
                let new = fold(&expression, &resolve, root, bits);
                assert_eq!(old, new);
                match old {
                    Ok(Some(_)) => known += 1,
                    Ok(None) => unknown += 1,
                    Err(_) => wide += 1,
                }
            }
        }
        assert!(
            known > 1000 && unknown > 1000 && wide > 100,
            "{known} {unknown} {wide}"
        );
    }

    /// FR-356-AC-11: `fold` of a negation chain, a sum chain and a union
    /// value, each 100,000 levels deep, runs on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reading_fold_deep() {
        on_small_stack(|| {
            let resolve = |_: ExprId| None;
            let mut tree = Tree::new();
            let mut at = tree.push(ExprNode::Integer(Integer::from(1_u64)));
            for _ in 0..DEEP {
                at = tree.push(ExprNode::Negate(at));
            }
            let expression = tree.expression();
            let negated = fold(&expression, &resolve, expression.root_id(), 64);
            assert_eq!(negated, Ok(Some(Known::Integer(Integer::from(1_u64)))));

            let mut tree = Tree::new();
            let mut at = tree.push(ExprNode::Integer(Integer::from(1_u64)));
            for _ in 0..DEEP {
                let one = tree.push(ExprNode::Integer(Integer::from(1_u64)));
                at = tree.push(ExprNode::Binary {
                    operator: BinaryOperator::Add,
                    left: at,
                    right: one,
                });
            }
            let expression = tree.expression();
            let sum = fold(&expression, &resolve, expression.root_id(), 64);
            assert_eq!(
                sum,
                Ok(Some(Known::Integer(Integer::from(DEEP as u64 + 1))))
            );

            let mut tree = Tree::new();
            let mut at = tree.push(ExprNode::Integer(Integer::from(1_u64)));
            for _ in 0..DEEP {
                at = tree.push(ExprNode::Call {
                    name: qualified("U::m"),
                    arguments: vec![at],
                });
            }
            let expression = tree.expression();
            let union = fold(&expression, &resolve, expression.root_id(), 64)
                .expect("within the bits")
                .expect("a constant");
            let mut levels = 0;
            let mut held = &union;
            while let Known::Union { payload, .. } = held {
                held = &payload[0];
                levels += 1;
            }
            assert_eq!(levels, DEEP);
            assert!(matches!(held, Known::Integer(_)));
        });
    }

    /// FR-356-AC-8: a union value 100,000 levels deep drops on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_known() {
        on_small_stack(|| {
            let mut known = Known::Boolean(true);
            for _ in 0..DEEP {
                known = Known::Union {
                    member: "m".to_owned(),
                    payload: vec![known, Known::Boolean(false)],
                };
            }
            drop(known);
        });
    }

    // -- `Body::is_place` --

    /// `is_place` before it was made stack-safe.
    fn is_place_recursive(body: &Body<'_>, id: ExprId, declarations: &Declarations<'_>) -> bool {
        match body.node(id) {
            Some(ExprNode::Name(_)) => body
                .parameter(declarations, id)
                .is_some_and(|parameter| parameter.slot == ClockSlot::Clock),
            Some(ExprNode::Field { .. }) => body.is_clock_field(id, declarations),
            Some(ExprNode::If {
                then, otherwise, ..
            }) => {
                is_place_recursive(body, *then, declarations)
                    && is_place_recursive(body, *otherwise, declarations)
            }
            Some(ExprNode::Call { name, .. }) => declarations
                .named(name)
                .is_some_and(|called| called.result == ClockSlot::Clock),
            _ => false,
        }
    }

    fn slot_type() -> TypeForm {
        TypeForm::builtin(BuiltinType::Boolean, point(0))
    }

    /// The clock-reading declaration `name` over `parameters`, with body
    /// `body`.
    fn declaration(
        name: &str,
        parameters: &[(&str, ClockSlot)],
        result: ClockSlot,
        body: Expression,
    ) -> ClockReadingDeclaration {
        ClockReadingDeclaration {
            function: FunctionDeclaration::new(
                name,
                parameters
                    .iter()
                    .map(|(name, _)| ((*name).to_owned(), slot_type()))
                    .collect(),
                slot_type(),
                None,
                body,
            ),
            parameters: parameters.iter().map(|(_, slot)| *slot).collect(),
            result,
        }
    }

    /// The declarations the place and reading tests call.
    fn library() -> Vec<ClockReadingDeclaration> {
        let mut library = Vec::new();
        let clock = ClockSlot::Clock;
        let data = ClockSlot::Data;
        // `pick(c) = c`.
        let mut tree = Tree::new();
        tree.name("c");
        library.push(declaration(
            "pick",
            &[("c", clock)],
            clock,
            tree.expression(),
        ));
        // `twice(c) = pick(pick(c))`.
        let mut tree = Tree::new();
        let c = tree.name("c");
        let inner = tree.call("pick", vec![c]);
        tree.call("pick", vec![inner]);
        library.push(declaration(
            "twice",
            &[("c", clock)],
            clock,
            tree.expression(),
        ));
        // `choose(c, d, k) = if k then c else d`.
        let mut tree = Tree::new();
        let (k, c, d) = (tree.name("k"), tree.name("c"), tree.name("d"));
        tree.push(ExprNode::If {
            condition: k,
            then: c,
            otherwise: d,
        });
        library.push(declaration(
            "choose",
            &[("c", clock), ("d", clock), ("k", data)],
            clock,
            tree.expression(),
        ));
        // `bad(c) = 5`.
        let mut tree = Tree::new();
        tree.push(ExprNode::Integer(Integer::from(5_u64)));
        library.push(declaration(
            "bad",
            &[("c", clock)],
            clock,
            tree.expression(),
        ));
        // `idle(k) = not k`.
        let mut tree = Tree::new();
        let k = tree.name("k");
        tree.push(ExprNode::Not(k));
        library.push(declaration("idle", &[("k", data)], data, tree.expression()));
        // `gate(c, k) = idle(k) and idle(k)`.
        let mut tree = Tree::new();
        let (first, second) = (tree.name("k"), tree.name("k"));
        let (left, right) = (
            tree.call("idle", vec![first]),
            tree.call("idle", vec![second]),
        );
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::And,
            left,
            right,
        });
        library.push(declaration(
            "gate",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `pass(c, k) = gate(pick(c), k)`.
        let mut tree = Tree::new();
        let (c, k) = (tree.name("c"), tree.name("k"));
        let picked = tree.call("pick", vec![c]);
        tree.call("gate", vec![picked, k]);
        library.push(declaration(
            "pass",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `stable(k) = idle(k) and (not idle(k) or idle(true))`.
        let mut tree = Tree::new();
        let k = tree.name("k");
        let first = tree.call("idle", vec![k]);
        let k = tree.name("k");
        let second = tree.call("idle", vec![k]);
        let negated = tree.push(ExprNode::Not(second));
        let yes = tree.push(ExprNode::Boolean(true));
        let third = tree.call("idle", vec![yes]);
        let either = tree.push(ExprNode::Binary {
            operator: BinaryOperator::Or,
            left: negated,
            right: third,
        });
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::And,
            left: first,
            right: either,
        });
        library.push(declaration(
            "stable",
            &[("k", data)],
            data,
            tree.expression(),
        ));
        // Clock-bound comparisons: the bound is a data parameter, an integer,
        // a negation, or the comparison has no constraint operator.
        // `below(c, k) = c < k`.
        let mut tree = Tree::new();
        let (c, k) = (tree.name("c"), tree.name("k"));
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::Less,
            left: c,
            right: k,
        });
        library.push(declaration(
            "below",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `within(c) = 5 >= c`: the place on the right, mirrored.
        let mut tree = Tree::new();
        let five = tree.push(ExprNode::Integer(Integer::from(5_u64)));
        let c = tree.name("c");
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::GreaterOrEqual,
            left: five,
            right: c,
        });
        library.push(declaration(
            "within",
            &[("c", clock)],
            data,
            tree.expression(),
        ));
        // `owing(c) = c < -5`.
        let mut tree = Tree::new();
        let c = tree.name("c");
        let five = tree.push(ExprNode::Integer(Integer::from(5_u64)));
        let negated = tree.push(ExprNode::Negate(five));
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::Less,
            left: c,
            right: negated,
        });
        library.push(declaration(
            "owing",
            &[("c", clock)],
            data,
            tree.expression(),
        ));
        // `odd(c) = c + 5`: no constraint operator.
        let mut tree = Tree::new();
        let c = tree.name("c");
        let five = tree.push(ExprNode::Integer(Integer::from(5_u64)));
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::Add,
            left: c,
            right: five,
        });
        library.push(declaration("odd", &[("c", clock)], data, tree.expression()));
        // `gated(c, k) = if k then below(c, k) else idle(k)`: an `if` that
        // reads a clock, selected by a data argument.
        let mut tree = Tree::new();
        let (c, k) = (tree.name("c"), tree.name("k"));
        let condition = tree.name("k");
        let then = tree.call("below", vec![c, k]);
        let again = tree.name("k");
        let otherwise = tree.call("idle", vec![again]);
        tree.push(ExprNode::If {
            condition,
            then,
            otherwise,
        });
        library.push(declaration(
            "gated",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `spin(c, k) = if k then c else spin(c, k)`: a recursive place.
        let mut tree = Tree::new();
        let (condition, c) = (tree.name("k"), tree.name("c"));
        let (c2, k2) = (tree.name("c"), tree.name("k"));
        let again = tree.call("spin", vec![c2, k2]);
        tree.push(ExprNode::If {
            condition,
            then: c,
            otherwise: again,
        });
        library.push(declaration(
            "spin",
            &[("c", clock), ("k", data)],
            clock,
            tree.expression(),
        ));
        // `ping(c, k) = pong(c, k)` and `pong(c, k) = if k then below(c, k)
        // else ping(c, k)`: a recursive predicate through two declarations.
        let mut tree = Tree::new();
        let (c, k) = (tree.name("c"), tree.name("k"));
        tree.call("pong", vec![c, k]);
        library.push(declaration(
            "ping",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        let mut tree = Tree::new();
        let (condition, c, k) = (tree.name("k"), tree.name("c"), tree.name("k"));
        let then = tree.call("below", vec![c, k]);
        let (c, k) = (tree.name("c"), tree.name("k"));
        let otherwise = tree.call("ping", vec![c, k]);
        tree.push(ExprNode::If {
            condition,
            then,
            otherwise,
        });
        library.push(declaration(
            "pong",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `grow(c, k) = within(c) and grow(c, k)`: a recursive predicate
        // that splits on `and`.
        let mut tree = Tree::new();
        let c = tree.name("c");
        let left = tree.call("within", vec![c]);
        let (c, k) = (tree.name("c"), tree.name("k"));
        let right = tree.call("grow", vec![c, k]);
        tree.push(ExprNode::Binary {
            operator: BinaryOperator::And,
            left,
            right,
        });
        library.push(declaration(
            "grow",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        // `bears(r, k) = idle(k)`: a Bearing parameter the body never reads.
        let mut tree = Tree::new();
        let k = tree.name("k");
        tree.call("idle", vec![k]);
        library.push(declaration(
            "bears",
            &[("r", ClockSlot::Bearing), ("k", data)],
            data,
            tree.expression(),
        ));
        // `cased(c, k) = case k of Member(b) => below(c, k)`: a `case` that
        // reads a clock.
        let mut tree = Tree::new();
        let scrutinee = tree.name("k");
        let (c, k) = (tree.name("c"), tree.name("k"));
        let body = tree.call("below", vec![c, k]);
        let at = Span { start: 0, end: 0 };
        tree.push(ExprNode::Case(CaseForm {
            scrutinee,
            arms: vec![ArmForm {
                member: NameForm {
                    name: "Member".to_owned(),
                    segments: Box::new(["Member".to_owned()]),
                    span: at,
                },
                binders: vec![DeclaredName {
                    name: "b".to_owned(),
                    span: at,
                }],
                body,
                span: at,
            }],
            span: at,
        }));
        library.push(declaration(
            "cased",
            &[("c", clock), ("k", data)],
            data,
            tree.expression(),
        ));
        library
    }

    /// A node of a place expression body.
    #[derive(Clone)]
    enum Branch {
        /// The `Clock` parameter `c`.
        Parameter,
        /// The `Data` parameter `k`.
        Data,
        /// `pick(c)`.
        Pick,
        /// `idle(k)`.
        Idle,
        Integer,
        If(Box<Branch>, Box<Branch>),
    }

    fn push_branch(branch: &Branch, tree: &mut Tree) -> ExprId {
        match branch {
            Branch::Parameter => tree.name("c"),
            Branch::Data => tree.name("k"),
            Branch::Pick => {
                let c = tree.name("c");
                tree.call("pick", vec![c])
            }
            Branch::Idle => {
                let k = tree.name("k");
                tree.call("idle", vec![k])
            }
            Branch::Integer => tree.push(ExprNode::Integer(Integer::from(1_u64))),
            Branch::If(then, otherwise) => {
                let condition = tree.name("k");
                let then = push_branch(then, tree);
                let otherwise = push_branch(otherwise, tree);
                tree.push(ExprNode::If {
                    condition,
                    then,
                    otherwise,
                })
            }
        }
    }

    /// Run `body` over the body `branch` of a declaration `host(c, k)`.
    fn over_host<R>(
        branch: &Branch,
        body: impl FnOnce(&Body<'_>, ExprId, &Declarations<'_>) -> R,
    ) -> R {
        let mut tree = Tree::new();
        push_branch(branch, &mut tree);
        let mut declared = library();
        declared.push(declaration(
            "host",
            &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
            ClockSlot::Clock,
            tree.expression(),
        ));
        let spellings = ModelSpellings::default();
        let owners = BTreeMap::new();
        let declarations = Declarations::new(&declared, &[], &spellings, &owners);
        let host = declared.last().expect("the host");
        let body_of = Body::of(host);
        let root = body_of.expression().root_id();
        body(&body_of, root, &declarations)
    }

    /// FR-356-AC-11: the stack-safe `is_place` answers as the recursive
    /// body does over the `if` trees of up to two levels.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_is_place_matches_recursive() {
        let leaves = [
            Branch::Parameter,
            Branch::Data,
            Branch::Pick,
            Branch::Idle,
            Branch::Integer,
        ];
        let mut all: Vec<Branch> = leaves.to_vec();
        for then in &leaves {
            for otherwise in &leaves {
                all.push(Branch::If(
                    Box::new(then.clone()),
                    Box::new(otherwise.clone()),
                ));
            }
        }
        let one = all.clone();
        for then in &one {
            for otherwise in &one {
                all.push(Branch::If(
                    Box::new(then.clone()),
                    Box::new(otherwise.clone()),
                ));
            }
        }
        let (mut places, mut others) = (0, 0);
        for branch in &all {
            let (old, new) = over_host(branch, |body, root, declarations| {
                (
                    is_place_recursive(body, root, declarations),
                    body.is_place(root, declarations),
                )
            });
            assert_eq!(old, new);
            if old {
                places += 1;
            } else {
                others += 1;
            }
        }
        assert!(places > 10 && others > 100, "{places} {others}");
    }

    /// FR-356-AC-11: `is_place` of an `if` chain 100,000 levels deep, on
    /// either branch, runs on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_is_place_deep() {
        on_small_stack(|| {
            for (bottom, expected) in [(Branch::Parameter, true), (Branch::Integer, false)] {
                let mut tree = Tree::new();
                let mut at = push_branch(&bottom, &mut tree);
                for level in 0..DEEP {
                    let condition = tree.name("k");
                    let other = tree.name("c");
                    at = if level % 2 == 0 {
                        tree.push(ExprNode::If {
                            condition,
                            then: at,
                            otherwise: other,
                        })
                    } else {
                        tree.push(ExprNode::If {
                            condition,
                            then: other,
                            otherwise: at,
                        })
                    };
                }
                let mut declared = library();
                declared.push(declaration(
                    "host",
                    &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
                    ClockSlot::Clock,
                    tree.expression(),
                ));
                let spellings = ModelSpellings::default();
                let owners = BTreeMap::new();
                let declarations = Declarations::new(&declared, &[], &spellings, &owners);
                let host = declared.last().expect("the host");
                let body = Body::of(host);
                assert_eq!(
                    body.is_place(body.expression().root_id(), &declarations),
                    expected
                );
            }
        });
    }

    // -- the reading of calls: `site_places`, `predicate` and the bodies
    // they enter --

    /// The reading of calls before it was made stack-safe: each argument,
    /// place expression and Boolean node read by a native call.
    mod oracle {
        use super::*;

        #[derive(Clone)]
        enum OldCurrent<'b, 'e> {
            Outer(Frame<'b, 'e>),
            Inner(Rc<Entered<'e>>),
        }

        impl<'b, 'e> OldCurrent<'b, 'e> {
            fn frame(&self) -> Frame<'_, 'e> {
                match self {
                    Self::Outer(frame) => *frame,
                    Self::Inner(entered) => Frame {
                        body: &entered.body,
                        environment: &entered.environment,
                        site: entered.site,
                    },
                }
            }
        }

        enum OldStep<'e> {
            Done((Dnf, Dnf)),
            Negate(ExprId),
            Split {
                operator: BinaryOperator,
                left: ExprId,
                right: ExprId,
            },
            Read {
                id: ExprId,
                into: Option<Entered<'e>>,
            },
        }

        enum OldPending<'b, 'e> {
            Swap,
            Right {
                operator: BinaryOperator,
                right: ExprId,
                current: OldCurrent<'b, 'e>,
                depth: usize,
            },
            Join {
                operator: BinaryOperator,
                left: (Dnf, Dnf),
            },
        }

        enum OldPlacesStep<'e> {
            Done(Places),
            Read {
                id: ExprId,
                into: Option<Entered<'e>>,
            },
        }

        impl<'e, 'f, 'c> Expansion<'e, 'f, 'c> {
            pub(super) fn site_places_old(
                &self,
                id: ExprId,
                budget: &mut PartBudget,
            ) -> Result<Option<Places>, CheckCause> {
                if let Some(clock) = self.located.clock(id) {
                    return Ok(Some(vec![(
                        Vec::new(),
                        Place {
                            via: Vec::new(),
                            clock,
                            parameter: None,
                        },
                    )]));
                }
                // A `Clock` parameter: one place for each clock field of its range,
                // the one an instance binds it to.
                if let Some(parameter) = self.located.parameter(id) {
                    budget.charge(parameter.range.len())?;
                    return Ok(Some(
                        parameter
                            .range
                            .iter()
                            .map(|clock| {
                                (
                                    Vec::new(),
                                    Place {
                                        via: Vec::new(),
                                        clock: *clock,
                                        parameter: Some(parameter.position),
                                    },
                                )
                            })
                            .collect(),
                    ));
                }
                match self.located.node(id) {
                    Some(ExprNode::If {
                        condition,
                        then,
                        otherwise,
                    }) => {
                        if self.located.reads_clock(*condition) {
                            return Err(timed(self.located.outside(*condition)));
                        }
                        let (Some(then), Some(otherwise)) = (
                            self.site_places_old(*then, budget)?,
                            self.site_places_old(*otherwise, budget)?,
                        ) else {
                            return Ok(None);
                        };
                        let mut places = guarded(then, (DataLiteral::Site(*condition), true));
                        places.extend(guarded(otherwise, (DataLiteral::Site(*condition), false)));
                        budget.charge(places.len())?;
                        Ok(Some(places))
                    }
                    Some(ExprNode::Call { name, arguments }) => {
                        let Some(declaration) = self.declarations.named(name) else {
                            return Ok(None);
                        };
                        if declaration.result != ClockSlot::Clock {
                            return Ok(None);
                        }
                        budget.unfold(self.located.span(id))?;
                        let environment =
                            self.site_arguments_old(declaration, arguments, id, budget)?;
                        let body = Body::of(declaration);
                        let frame = Frame {
                            body: &body,
                            environment: &environment,
                            site: id,
                        };
                        let mut stack = vec![declaration.function.name.clone()];
                        self.places_old(&frame, body.expression().root_id(), &mut stack, budget)
                            .map(Some)
                    }
                    _ => Ok(None),
                }
            }

            pub(super) fn predicate_old(
                &self,
                id: ExprId,
                budget: &mut PartBudget,
            ) -> Result<Option<(Dnf, Dnf)>, CheckCause> {
                let Some(ExprNode::Call { name, arguments }) = self.located.node(id) else {
                    return Ok(None);
                };
                let Some(declaration) = self.declarations.named(name) else {
                    return Ok(None);
                };
                if declaration.result == ClockSlot::Clock {
                    // A place expression: the comparison that reads it expands it.
                    return Ok(None);
                }
                budget.unfold(self.located.span(id))?;
                let environment = self.site_arguments_old(declaration, arguments, id, budget)?;
                let body = Body::of(declaration);
                let frame = Frame {
                    body: &body,
                    environment: &environment,
                    site: id,
                };
                let mut stack = vec![declaration.function.name.clone()];
                self.boolean_old(&frame, body.expression().root_id(), &mut stack, budget)
                    .map(Some)
            }

            fn site_arguments_old(
                &self,
                declaration: &ClockReadingDeclaration,
                arguments: &[ExprId],
                call: ExprId,
                budget: &mut PartBudget,
            ) -> Result<BTreeMap<String, Argument>, CheckCause> {
                let mut bound = BTreeMap::new();
                for ((name, type_form), (slot, argument)) in
                    declaration.function.parameters.iter().zip(
                        declaration
                            .parameters
                            .iter()
                            .copied()
                            .zip(arguments.iter().copied()),
                    )
                {
                    let span = self.located.span(argument);
                    let read = match slot {
                        ClockSlot::Clock => match self.site_places_old(argument, budget)? {
                            Some(places) => Argument::Places(places),
                            // A clock of another object, read through a binder, is a
                            // clock read outside a constraint, at the call.
                            None if self.located.reads_clock(argument) => {
                                return Err(timed(self.located.outside(call)));
                            }
                            None => {
                                return Err(timed(TemporalCause::NotAPlaceExpression { span }));
                            }
                        },
                        ClockSlot::Bearing
                            if matches!(type_form.head, TypeFormHead::Collection(_)) =>
                        {
                            Argument::Path(self.site_collection(argument)?)
                        }
                        ClockSlot::Bearing => {
                            Argument::Path(self.site_record(declaration, type_form, argument)?)
                        }
                        ClockSlot::Data => {
                            if self.located.reads_clock(argument) {
                                return Err(timed(self.located.outside(argument)));
                            }
                            if let Some(path) = self.site_object(declaration, type_form, argument) {
                                // `self`, or an object `self` refers to.
                                Argument::Path(path)
                            } else {
                                Argument::Value {
                                    term: DataLiteral::Site(argument),
                                    constant: Box::new(retained_constant(
                                        self.located.constant(argument, self.clocks),
                                    )),
                                    known: self.site_known(argument, budget)?,
                                }
                            }
                        }
                    };
                    bound.insert(name.clone(), read);
                }
                Ok(bound)
            }

            fn body_arguments_old(
                &self,
                frame: &Frame<'_, 'e>,
                called: &ClockReadingDeclaration,
                arguments: &[ExprId],
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<BTreeMap<String, Argument>, CheckCause> {
                let body = frame.body;
                let mut bound = BTreeMap::new();
                for ((name, type_form), (slot, argument)) in called.function.parameters.iter().zip(
                    called
                        .parameters
                        .iter()
                        .copied()
                        .zip(arguments.iter().copied()),
                ) {
                    let read = match slot {
                        ClockSlot::Clock => {
                            Argument::Places(self.places_old(frame, argument, stack, budget)?)
                        }
                        ClockSlot::Bearing => {
                            if let Some(passed) = body
                                .parameter(self.declarations, argument)
                                .and_then(|parameter| frame.environment.get(parameter.name))
                            {
                                passed.clone()
                            } else {
                                let (root, steps) = body.path(argument).ok_or_else(|| {
                                    timed(TemporalCause::NotAPlaceExpression {
                                        span: body.span(argument),
                                    })
                                })?;
                                let mut path = self.prefix(frame, root)?;
                                path.extend(steps);
                                let expected = self.declarations.record_type(called, type_form);
                                if expected.as_ref().map(|(_, key)| key)
                                    != self.clocks.model.record_at(self.context.clone(), &path)
                                {
                                    return Err(timed(TemporalCause::NotAPlaceExpression {
                                        span: body.span(argument),
                                    }));
                                }
                                Argument::Path(path)
                            }
                        }
                        ClockSlot::Data => {
                            if let Some(passed) = body
                                .parameter(self.declarations, argument)
                                .and_then(|parameter| frame.environment.get(parameter.name))
                            {
                                passed.clone()
                            } else if matches!(body.node(argument), Some(ExprNode::SelfRef))
                                && self.declarations.object_type(called, type_form).is_some()
                            {
                                Argument::Path(Vec::new())
                            } else {
                                let constant = match body.node(argument) {
                                    Some(ExprNode::Quantity(quantity)) => {
                                        self.clocks.quantity(quantity)
                                    }
                                    Some(ExprNode::Negate(operand))
                                        if matches!(
                                            body.node(*operand),
                                            Some(ExprNode::Quantity(_))
                                        ) =>
                                    {
                                        Err(TemporalCause::NegativeClockConstant {
                                            span: body.span(argument),
                                        })
                                    }
                                    _ => Err(TemporalCause::ClockBoundNotConstant {
                                        span: body.span(argument),
                                    }),
                                };
                                let known = self.known(frame, argument, budget)?;
                                let term = match &known {
                                    Some(known @ (Known::Integer(_) | Known::Boolean(_))) => {
                                        self.literal(frame, known)?
                                    }
                                    _ => self.formed(frame, argument)?,
                                };
                                Argument::Value {
                                    term,
                                    constant: Box::new(retained_constant(constant)),
                                    known,
                                }
                            }
                        }
                    };
                    bound.insert(name.clone(), read);
                }
                Ok(bound)
            }

            fn enter_old(
                &self,
                frame: &Frame<'_, 'e>,
                called: &'e ClockReadingDeclaration,
                arguments: &[ExprId],
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<Entered<'e>, CheckCause> {
                let name = &called.function.name;
                let recursive = stack.contains(name);
                budget.unfold(self.located.span(frame.site))?;
                let environment =
                    self.body_arguments_old(frame, called, arguments, stack, budget)?;
                if recursive && !environment.values().all(Argument::is_constant) {
                    return Err(self.unfolding_refusal(name, frame.site));
                }
                if !recursive {
                    stack.push(name.clone());
                }
                Ok(Entered {
                    body: Body::of(called),
                    environment,
                    site: frame.site,
                })
            }

            fn places_old(
                &self,
                frame: &Frame<'_, 'e>,
                id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<Places, CheckCause> {
                let depth = stack.len();
                let read = self.read_places_old(OldCurrent::Outer(*frame), id, stack, budget);
                stack.truncate(depth);
                read
            }

            fn read_places_old(
                &self,
                start: OldCurrent<'_, 'e>,
                mut id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<Places, CheckCause> {
                let mut current = start;
                loop {
                    match self.places_step_old(&current.frame(), id, stack, budget)? {
                        OldPlacesStep::Done(places) => return Ok(places),
                        OldPlacesStep::Read { id: next, into } => {
                            id = next;
                            if let Some(into) = into {
                                current = OldCurrent::Inner(Rc::new(into));
                            }
                        }
                    }
                }
            }

            fn places_step_old(
                &self,
                frame: &Frame<'_, 'e>,
                id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<OldPlacesStep<'e>, CheckCause> {
                let body = frame.body;
                let not_a_place = || {
                    timed(TemporalCause::NotAPlaceExpression {
                        span: body.span(id),
                    })
                };
                match body.node(id) {
                    Some(ExprNode::Name(_)) => match body
                        .parameter(self.declarations, id)
                        .and_then(|parameter| frame.environment.get(parameter.name))
                    {
                        Some(Argument::Places(places)) => Ok(OldPlacesStep::Done(places.clone())),
                        _ => Err(not_a_place()),
                    },
                    Some(ExprNode::Field { .. }) => {
                        let (root, steps) = body.path(id).ok_or_else(not_a_place)?;
                        let mut path = self.prefix(frame, root)?;
                        path.extend(steps);
                        // A clock of another object: the leading reference fields
                        // select the object holding it (FR-230-AC-10's `peer`).
                        let (walked, holder) = self
                            .clocks
                            .model
                            .through_references(self.context.clone(), &path);
                        let (via, rest) = path.split_at(walked);
                        let clock = self
                            .clocks
                            .fields
                            .iter()
                            .position(|clock| {
                                clock.path == rest
                                    && self
                                        .clocks
                                        .model
                                        .conforms(holder.clone(), clock.owner.clone())
                            })
                            .map(ClockId::from_index)
                            .ok_or_else(not_a_place)?;
                        Ok(OldPlacesStep::Done(vec![(
                            Vec::new(),
                            Place {
                                parameter: None,
                                via: via.to_vec(),
                                clock,
                            },
                        )]))
                    }
                    Some(ExprNode::If {
                        condition,
                        then,
                        otherwise,
                    }) => {
                        // A condition over constants keeps the branch it selects.
                        match self.known(frame, *condition, budget)? {
                            Some(Known::Boolean(true)) => {
                                return Ok(OldPlacesStep::Read {
                                    id: *then,
                                    into: None,
                                });
                            }
                            Some(Known::Boolean(false)) => {
                                return Ok(OldPlacesStep::Read {
                                    id: *otherwise,
                                    into: None,
                                });
                            }
                            _ => {}
                        }
                        // A recursive unfolding has no finite set of places for a
                        // condition that is not a constant.
                        let name = &body.declaration.function.name;
                        if self.declarations.cycle(name).is_some() {
                            return Err(self.unfolding_refusal(name, frame.site));
                        }
                        // The condition is data: a clock read there selects no place.
                        let (selected, rejected) =
                            self.boolean_old(frame, *condition, stack, budget)?;
                        if selected
                            .iter()
                            .chain(&rejected)
                            .any(|(_, clocks)| !clocks.is_empty())
                        {
                            return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                                span: body.span(*condition),
                            }));
                        }
                        let then = self.places_old(frame, *then, stack, budget)?;
                        let otherwise = self.places_old(frame, *otherwise, stack, budget)?;
                        let mut places = Vec::new();
                        for (condition, branch) in [(selected, then), (rejected, otherwise)] {
                            for (literals, _) in condition {
                                for (selecting, place) in &branch {
                                    places.push((
                                        literals.iter().chain(selecting).cloned().collect(),
                                        place.clone(),
                                    ));
                                }
                            }
                        }
                        budget.charge(places.len())?;
                        Ok(OldPlacesStep::Done(places))
                    }
                    Some(ExprNode::Call { name, arguments }) => {
                        let called = self
                            .declarations
                            .named(name)
                            .filter(|called| called.result == ClockSlot::Clock)
                            .ok_or_else(not_a_place)?;
                        let entered = self.enter_old(frame, called, arguments, stack, budget)?;
                        Ok(OldPlacesStep::Read {
                            id: entered.body.expression().root_id(),
                            into: Some(entered),
                        })
                    }
                    _ => Err(not_a_place()),
                }
            }

            fn boolean_old(
                &self,
                frame: &Frame<'_, 'e>,
                id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<(Dnf, Dnf), CheckCause> {
                let depth = stack.len();
                let read = self.read_boolean_old(OldCurrent::Outer(*frame), id, stack, budget);
                stack.truncate(depth);
                read
            }

            fn read_boolean_old(
                &self,
                start: OldCurrent<'_, 'e>,
                mut id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<(Dnf, Dnf), CheckCause> {
                let mut current = start;
                let mut pending: Vec<OldPending<'_, 'e>> = Vec::new();
                loop {
                    let mut read =
                        match self.boolean_step_old(&current.frame(), id, stack, budget)? {
                            OldStep::Done(read) => read,
                            OldStep::Negate(operand) => {
                                pending.push(OldPending::Swap);
                                id = operand;
                                continue;
                            }
                            OldStep::Split {
                                operator,
                                left,
                                right,
                            } => {
                                // Each operand left unread is held, so the node limit
                                // bounds how many.
                                budget.charge(1)?;
                                pending.push(OldPending::Right {
                                    operator,
                                    right,
                                    current: current.clone(),
                                    depth: stack.len(),
                                });
                                id = left;
                                continue;
                            }
                            OldStep::Read { id: next, into } => {
                                id = next;
                                if let Some(into) = into {
                                    current = OldCurrent::Inner(Rc::new(into));
                                }
                                continue;
                            }
                        };
                    loop {
                        match pending.pop() {
                            None => return Ok(read),
                            Some(OldPending::Swap) => read = (read.1, read.0),
                            Some(OldPending::Right {
                                operator,
                                right,
                                current: resumed,
                                depth,
                            }) => {
                                stack.truncate(depth);
                                pending.push(OldPending::Join {
                                    operator,
                                    left: read,
                                });
                                current = resumed;
                                id = right;
                                break;
                            }
                            Some(OldPending::Join {
                                operator,
                                left: (lp, ln),
                            }) => {
                                let (rp, rn) = read;
                                read = match operator {
                                    BinaryOperator::And => {
                                        (budget.product(&lp, &rp)?, [ln, rn].concat())
                                    }
                                    BinaryOperator::Or => {
                                        ([lp, rp].concat(), budget.product(&ln, &rn)?)
                                    }
                                    _ => ([ln, rp].concat(), budget.product(&lp, &rn)?),
                                };
                            }
                        }
                    }
                }
            }

            fn boolean_step_old(
                &self,
                frame: &Frame<'_, 'e>,
                id: ExprId,
                stack: &mut Stack,
                budget: &mut PartBudget,
            ) -> Result<OldStep<'e>, CheckCause> {
                let body = frame.body;
                let name = &body.declaration.function.name;
                let truth = || vec![(Vec::new(), Vec::new())];
                let done = |read| Ok(OldStep::Done(read));
                match body.node(id) {
                    Some(ExprNode::Boolean(true)) => done((truth(), Vec::new())),
                    Some(ExprNode::Boolean(false)) => done((Vec::new(), truth())),
                    Some(ExprNode::Not(operand)) => Ok(OldStep::Negate(*operand)),
                    // An `if` that reads a clock keeps the branch its condition
                    // selects; a condition that is not a constant has no finite set
                    // of atomic constraints.
                    Some(ExprNode::If {
                        condition,
                        then,
                        otherwise,
                    }) if body.first_clock_read(id, self.declarations).is_some() => {
                        let selected = match self.known(frame, *condition, budget)? {
                            Some(Known::Boolean(true)) => *then,
                            Some(Known::Boolean(false)) => *otherwise,
                            _ => return Err(self.unfolding_refusal(name, frame.site)),
                        };
                        Ok(OldStep::Read {
                            id: selected,
                            into: None,
                        })
                    }
                    // A `case` that reads a clock keeps the arm its scrutinee
                    // selects, its binders bound to the payload.
                    Some(ExprNode::Case(case))
                        if body.first_clock_read(id, self.declarations).is_some() =>
                    {
                        let Some(mut scrutinee) = self.known(frame, case.scrutinee, budget)? else {
                            return Err(self.unfolding_refusal(name, frame.site));
                        };
                        let Known::Union { member, payload } = &mut scrutinee else {
                            return Err(self.unfolding_refusal(name, frame.site));
                        };
                        let (member, payload) = (member.clone(), std::mem::take(payload));
                        let Some(arm) = case.arms.iter().find(|arm| {
                            arm.member.segments.last() == Some(&member)
                                && arm.binders.len() == payload.len()
                        }) else {
                            return Err(self.unfolding_refusal(name, frame.site));
                        };
                        let mut environment = frame.environment.clone();
                        for (binder, value) in arm.binders.iter().zip(payload) {
                            environment.insert(
                                binder.name.clone(),
                                Argument::Value {
                                    term: self.literal(frame, &value)?,
                                    constant: Box::new(Err(ConstantFailure::NotConstant(
                                        body.span(arm.body),
                                    ))),
                                    known: Some(value),
                                },
                            );
                        }
                        Ok(OldStep::Read {
                            id: arm.body,
                            into: Some(Entered {
                                body: Body::of(body.declaration),
                                environment,
                                site: frame.site,
                            }),
                        })
                    }
                    Some(ExprNode::Binary {
                        operator:
                            operator @ (BinaryOperator::And
                            | BinaryOperator::Or
                            | BinaryOperator::Implies),
                        left,
                        right,
                    }) if body.first_clock_read(id, self.declarations).is_some() => {
                        Ok(OldStep::Split {
                            operator: *operator,
                            left: *left,
                            right: *right,
                        })
                    }
                    Some(ExprNode::Binary {
                        operator,
                        left,
                        right,
                    }) if body.is_place(*left, self.declarations)
                        || body.is_place(*right, self.declarations) =>
                    {
                        let Some(op) = crate::check::timed_model::clock_op_of(*operator) else {
                            return Err(timed(TemporalCause::ClockReadOutsideConstraint {
                                span: body.span(id),
                            }));
                        };
                        let (place, bound, op) = if body.is_place(*left, self.declarations) {
                            (*left, *right, op)
                        } else {
                            (
                                *right,
                                *left,
                                crate::check::timed_model::clock_op_mirrored(op),
                            )
                        };
                        let places = self.places_old(frame, place, stack, budget)?;
                        let bound = self.bound(frame, bound)?;
                        done(constraints(
                            places,
                            op,
                            &bound,
                            self.located.span(frame.site),
                        ))
                    }
                    Some(ExprNode::Call { name, arguments })
                        if self
                            .declarations
                            .named(name)
                            .is_some_and(|called| called.result != ClockSlot::Clock) =>
                    {
                        let Some(called) = self.declarations.named(name) else {
                            return Err(timed(self.located.outside(frame.site)));
                        };
                        let entered = self.enter_old(frame, called, arguments, stack, budget)?;
                        Ok(OldStep::Read {
                            id: entered.body.expression().root_id(),
                            into: Some(entered),
                        })
                    }
                    // A quantifier over a clock collection (FR-230 "Quantified
                    // reads"): read at the call site, its source the receiver's
                    // collection its argument names.
                    Some(ExprNode::Query {
                        query: BinderQuery::Forall | BinderQuery::Exists,
                        ..
                    }) => match self.quantified(frame, id, budget)? {
                        Some(read) => done(read),
                        None => {
                            let literal = self.formed(frame, id)?;
                            done((
                                vec![(vec![(literal.clone(), true)], Vec::new())],
                                vec![(vec![(literal, false)], Vec::new())],
                            ))
                        }
                    },
                    // A data predicate: read at the call site.
                    _ => {
                        let literal = self.formed(frame, id)?;
                        done((
                            vec![(vec![(literal.clone(), true)], Vec::new())],
                            vec![(vec![(literal, false)], Vec::new())],
                        ))
                    }
                }
            }
        }
    }

    /// A clock argument of a call at the call site.
    #[derive(Clone)]
    enum ClockArgument {
        /// `self.x`, a clock the located tree reads.
        Place,
        /// A node that is no place.
        Nothing,
        /// A name no declaration has.
        Unknown,
        Pick(Box<ClockArgument>),
        Twice(Box<ClockArgument>),
        Bad(Box<ClockArgument>),
        Choose(Box<ClockArgument>, Box<ClockArgument>, DataArgument),
    }

    /// A data argument of a call at the call site.
    #[derive(Clone)]
    enum DataArgument {
        True,
        False,
        Integer,
        /// `self.x`, which a data argument may not read.
        Clock,
    }

    /// A call site: a place expression or a predicate call.
    #[derive(Clone)]
    enum Site {
        Places(ClockArgument),
        Gate(ClockArgument, DataArgument),
        Pass(ClockArgument, DataArgument),
        Stable(DataArgument),
        Idle(DataArgument),
        /// A predicate over a clock and a data argument.
        Predicate(&'static str, ClockArgument, DataArgument),
        /// A predicate over a clock argument only.
        OfClock(&'static str, ClockArgument),
        /// The recursive place `spin`.
        Spin(ClockArgument, DataArgument),
        /// `bears`, over a Bearing argument: `self`, or the clock `self.x`.
        Bears(bool, DataArgument),
    }

    fn push_data(argument: &DataArgument, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
        match argument {
            DataArgument::True => tree.push(ExprNode::Boolean(true)),
            DataArgument::False => tree.push(ExprNode::Boolean(false)),
            DataArgument::Integer => tree.push(ExprNode::Integer(Integer::from(5_u64))),
            DataArgument::Clock => {
                let read = tree.self_field("x");
                reads.push(read);
                read
            }
        }
    }

    fn push_clock(argument: &ClockArgument, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
        match argument {
            ClockArgument::Place => {
                let read = tree.self_field("x");
                reads.push(read);
                read
            }
            ClockArgument::Nothing => tree.push(ExprNode::Integer(Integer::from(3_u64))),
            ClockArgument::Unknown => tree.name("nope"),
            ClockArgument::Pick(inner) => {
                let inner = push_clock(inner, tree, reads);
                tree.call("pick", vec![inner])
            }
            ClockArgument::Twice(inner) => {
                let inner = push_clock(inner, tree, reads);
                tree.call("twice", vec![inner])
            }
            ClockArgument::Bad(inner) => {
                let inner = push_clock(inner, tree, reads);
                tree.call("bad", vec![inner])
            }
            ClockArgument::Choose(first, second, selector) => {
                let first = push_clock(first, tree, reads);
                let second = push_clock(second, tree, reads);
                let selector = push_data(selector, tree, reads);
                tree.call("choose", vec![first, second, selector])
            }
        }
    }

    fn push_site(site: &Site, tree: &mut Tree, reads: &mut Vec<ExprId>) -> ExprId {
        match site {
            Site::Places(argument) => push_clock(argument, tree, reads),
            Site::Gate(clock, data) | Site::Pass(clock, data) => {
                let clock_node = push_clock(clock, tree, reads);
                let data_node = push_data(data, tree, reads);
                let name = if matches!(site, Site::Gate(..)) {
                    "gate"
                } else {
                    "pass"
                };
                tree.call(name, vec![clock_node, data_node])
            }
            Site::Predicate(_, clock, data) | Site::Spin(clock, data) => {
                let clock_node = push_clock(clock, tree, reads);
                let data_node = push_data(data, tree, reads);
                let name = if let Site::Predicate(name, ..) = site {
                    *name
                } else {
                    "spin"
                };
                tree.call(name, vec![clock_node, data_node])
            }
            Site::OfClock(name, clock) => {
                let clock_node = push_clock(clock, tree, reads);
                tree.call(name, vec![clock_node])
            }
            Site::Bears(own, data) => {
                let bearing = if *own {
                    tree.name("self")
                } else {
                    let read = tree.self_field("x");
                    reads.push(read);
                    read
                };
                let data_node = push_data(data, tree, reads);
                tree.call("bears", vec![bearing, data_node])
            }
            Site::Stable(data) | Site::Idle(data) => {
                let data_node = push_data(data, tree, reads);
                let name = if matches!(site, Site::Stable(_)) {
                    "stable"
                } else {
                    "idle"
                };
                tree.call(name, vec![data_node])
            }
        }
    }

    /// Run `body` over the call site `site`, in a located tree reading the
    /// clock `self.x`, with the declarations `declared` and a work limit of
    /// `work` unfoldings.
    fn over_site<R>(
        fixture: &Fixture,
        declared: &[ClockReadingDeclaration],
        build: impl FnOnce(&mut Tree, &mut Vec<ExprId>) -> ExprId,
        work: u64,
        body: impl FnOnce(&Expansion<'_, '_, '_>, ExprId, &mut PartBudget<'_>) -> R,
    ) -> R {
        let mut tree = Tree::new();
        let mut reads = Vec::new();
        build(&mut tree, &mut reads);
        let form = tree.form();
        let root = form.expression.root_id();
        let mut located = located(&form);
        located.clock = vec![None; form.expression.len()];
        located.first = vec![None; form.expression.len()];
        for read in &reads {
            located.clock[read.index()] = Some(ClockId::from_index(0));
            located.first[read.index()] = Some(point(read.index()));
        }
        let x = fixture.place("x", vec![ClockPlaceStep::Field("x".to_owned())]);
        fixture.with_clocks(declared, vec![x], |clocks| {
            let expansion = Expansion {
                located: &located,
                clocks,
                declarations: clocks.declarations,
                context: fixture.context.clone(),
            };
            let mut meter = Meter::new(filament_exact::ScalarLimits {
                work_units: work,
                ..SCALAR_LIMITS_UNLIMITED
            });
            let locate = |_: Span| None;
            let mut budget = PartBudget {
                limit: u64::MAX,
                used: 0,
                meter: &mut meter,
                locate: &locate,
            };
            body(&expansion, root, &mut budget)
        })
    }

    fn is_predicate(site: &Site) -> bool {
        !matches!(site, Site::Places(_) | Site::Spin(..))
    }

    /// FR-356-AC-11: the stack-safe reading of a call returns what the
    /// recursive reading does, the work spent and the refusal it stops at
    /// included, over call sites whose arguments are calls, places, data
    /// and refusals, under work limits that run out at each unfolding.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reading_arguments_matches_recursive() {
        use ClockArgument as C;
        let place = || Box::new(C::Place);
        let clocks = vec![
            C::Place,
            C::Nothing,
            C::Unknown,
            C::Pick(place()),
            C::Twice(place()),
            C::Pick(Box::new(C::Pick(place()))),
            C::Bad(place()),
            C::Twice(Box::new(C::Bad(place()))),
            C::Choose(place(), Box::new(C::Pick(place())), DataArgument::True),
            C::Choose(place(), Box::new(C::Pick(place())), DataArgument::False),
            C::Choose(place(), place(), DataArgument::Integer),
            C::Choose(
                Box::new(C::Bad(place())),
                Box::new(C::Unknown),
                DataArgument::Integer,
            ),
        ];
        let data = [
            DataArgument::True,
            DataArgument::False,
            DataArgument::Integer,
            DataArgument::Clock,
        ];
        let mut sites: Vec<Site> = clocks.iter().cloned().map(Site::Places).collect();
        for clock in &clocks {
            for argument in &data {
                sites.push(Site::Gate(clock.clone(), argument.clone()));
                sites.push(Site::Pass(clock.clone(), argument.clone()));
            }
        }
        let place_clocks = [C::Place, C::Nothing, C::Pick(place()), C::Bad(place())];
        for clock in &place_clocks {
            for name in ["below", "gated", "ping", "pong", "grow", "cased"] {
                for argument in &data {
                    sites.push(Site::Predicate(name, clock.clone(), argument.clone()));
                }
            }
            for name in ["within", "owing", "odd"] {
                sites.push(Site::OfClock(name, clock.clone()));
            }
            for argument in &data {
                sites.push(Site::Spin(clock.clone(), argument.clone()));
            }
        }
        for own in [true, false] {
            for argument in &data {
                sites.push(Site::Bears(own, argument.clone()));
            }
        }
        for argument in &data {
            sites.push(Site::Stable(argument.clone()));
            sites.push(Site::Idle(argument.clone()));
        }
        let fixture = Fixture::new();
        let declared = library();
        // The refusals the new declarations are there to reach.
        const KINDS: [&str; 4] = [
            "ClockReadingCycle",
            "ClockBoundNotConstant",
            "ClockReadOutsideConstraint",
            "NegativeClockConstant",
        ];
        let mut seen = std::collections::BTreeSet::new();
        let (mut accepted, mut refused, mut exhausted) = (0, 0, 0);
        for site in &sites {
            // A recursive declaration read without a work limit would unfold
            // forever on both sides: it is read under limits only.
            let recursive = matches!(
                site,
                Site::Spin(..) | Site::Predicate("ping" | "pong" | "grow", ..)
            );
            let limits: &[u64] = if recursive {
                &[1, 2, 3, 4, 7, 40]
            } else {
                &[u64::MAX, 1, 2, 3, 4, 7]
            };
            for work in limits.iter().copied() {
                let old = over_site(
                    &fixture,
                    &declared,
                    |t, r| push_site(site, t, r),
                    work,
                    |expansion, root, budget| {
                        let read = if is_predicate(site) {
                            format!("{:?}", expansion.predicate_old(root, budget))
                        } else {
                            format!("{:?}", expansion.site_places_old(root, budget))
                        };
                        format!("{read} {}", budget.used)
                    },
                );
                let new = over_site(
                    &fixture,
                    &declared,
                    |t, r| push_site(site, t, r),
                    work,
                    |expansion, root, budget| {
                        let read = if is_predicate(site) {
                            format!("{:?}", expansion.predicate(root, budget))
                        } else {
                            format!("{:?}", expansion.site_places(root, budget))
                        };
                        format!("{read} {}", budget.used)
                    },
                );
                assert_eq!(old, new);
                for kind in KINDS {
                    if old.contains(kind) {
                        seen.insert(kind);
                    }
                }
                if old.starts_with("Ok(Some") {
                    accepted += 1;
                } else if old.contains("WorkBudget") {
                    exhausted += 1;
                } else {
                    refused += 1;
                }
            }
        }
        assert!(
            accepted > 50 && refused > 50 && exhausted > 50,
            "{accepted} {refused} {exhausted}"
        );
        assert!(seen.len() >= 3, "{seen:?}");
    }

    /// FR-356-AC-11: reading a call site whose arguments nest 100,000 calls
    /// deep, a predicate site over such an argument, a declaration whose
    /// body nests 100,000 calls and one whose body nests 2,000 `if`s on a
    /// condition that is no constant, runs on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reading_arguments_deep() {
        on_small_stack(|| {
            let fixture = Fixture::new();
            let mut declared = library();
            // `nest(c) = pick(pick(... c ...))`, 100,000 calls deep.
            let mut tree = Tree::new();
            let mut at = tree.name("c");
            for _ in 0..DEEP {
                at = tree.call("pick", vec![at]);
            }
            declared.push(declaration(
                "nest",
                &[("c", ClockSlot::Clock)],
                ClockSlot::Clock,
                tree.expression(),
            ));
            // `deepif(c, k) = if k then (if k then ... else c) else c`.
            //
            // The depth is 2,000, not 100,000, for its cost: a condition
            // that is no constant reads both branches, so each level
            // clones the places of the levels below it, and a body of N
            // levels clones O(N^2) places (about 2,000 * 2,000 / 2 =
            // 2 million for N = 2,000; 100,000 levels would be 5 billion).
            // The 100,000-level depth is covered by the `nest` and `pick`
            // cases below, which clone no places per level.
            let mut tree = Tree::new();
            let mut at = tree.name("c");
            for _ in 0..2_000 {
                let (condition, other) = (tree.name("k"), tree.name("c"));
                at = tree.push(ExprNode::If {
                    condition,
                    then: at,
                    otherwise: other,
                });
            }
            declared.push(declaration(
                "deepif",
                &[("c", ClockSlot::Clock), ("k", ClockSlot::Data)],
                ClockSlot::Clock,
                tree.expression(),
            ));
            let places = |build: &dyn Fn(&mut Tree, &mut Vec<ExprId>) -> ExprId| {
                over_site(
                    &fixture,
                    &declared,
                    build,
                    u64::MAX,
                    |expansion, root, budget| {
                        expansion
                            .site_places(root, budget)
                            .map(|read| read.map(|places| places.len()))
                    },
                )
            };

            // `pick(pick(... self.x ...))` at the site, 100,000 calls deep.
            let nested = places(&|tree, reads| {
                let mut at = tree.self_field("x");
                reads.push(at);
                for _ in 0..DEEP {
                    at = tree.call("pick", vec![at]);
                }
                at
            });
            assert!(matches!(nested, Ok(Some(1))));
            // `nest(self.x)`: the body nests the calls.
            let body = places(&|tree, reads| {
                let x = tree.self_field("x");
                reads.push(x);
                tree.call("nest", vec![x])
            });
            assert!(matches!(body, Ok(Some(1))));
            // `deepif(self.x, 5)`: a condition that is no constant.
            let conditions = places(&|tree, reads| {
                let x = tree.self_field("x");
                reads.push(x);
                let five = tree.push(ExprNode::Integer(Integer::from(5_u64)));
                tree.call("deepif", vec![x, five])
            });
            assert!(matches!(conditions, Ok(Some(_))), "{conditions:?}");
            // `gate(pick(... self.x ...), true)`.
            let gated = over_site(
                &fixture,
                &declared,
                |tree, reads| {
                    let mut at = tree.self_field("x");
                    reads.push(at);
                    for _ in 0..DEEP {
                        at = tree.call("pick", vec![at]);
                    }
                    let yes = tree.push(ExprNode::Boolean(true));
                    tree.call("gate", vec![at, yes])
                },
                u64::MAX,
                |expansion, root, budget| {
                    expansion.predicate(root, budget).map(|read| read.is_some())
                },
            );
            assert!(matches!(gated, Ok(true)));
        });
    }
}
