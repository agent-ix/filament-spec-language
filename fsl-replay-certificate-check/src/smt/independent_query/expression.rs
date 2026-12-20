// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 Behavior, ADR-018 UE-1, UE-4, UE-6: a checked clause body read as a
//! linear term and the condition under which it is defined.
//!
//! The encoding reads undefinedness as a refutation, never as `false` and
//! never as a disabled step, so every expression is encoded as an
//! [`Encoded`]: its value and its definedness condition (a divisor not zero,
//! a `value` of a present option, a value inside its sort's range). A caller
//! that asserts the negated property includes the negation of the
//! definedness condition of every atom it reads and of every guard a step
//! reads.

use filament_checked::model::observation::Observation;
use filament_checked::node::NodeId;
use filament_checked::node::{
    Arithmetic, CheckedLiteral, Connective, IntegerDivisionOperator, NodeKind, OrderedKind,
};
use filament_checked::CheckedNode;
use filament_exact::{Integer, IntegerInterval, OrderingOperator, Value, ValueType};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Flow, Fold, Kids};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;
use std::ops::Not;
use std::rc::Rc;

use super::layout::{FieldSort, StateLayout, StateRef};
use super::script::{Comparison, Term};
use crate::certificate::exact_ops::{self, Route};
use fsl_eval::simulation::model::SymbolicSubject;
use fsl_eval::smt::ExpressionLocus;
use fsl_eval::smt::{Refusal, SmtEncodingRefusal};

/// What a sub-expression denotes.
///
/// An option nests its payload, so `Drop`, `Clone` and `Debug` walk the
/// chain of options in a loop (ADR-030 D-1.2).
pub(super) enum Sym {
    /// A Boolean term.
    Bool(Term),
    /// An integer or enumeration-rank term.
    Int(Term),
    /// An option: its presence and, where present, its payload.
    Option {
        /// Whether a payload is present.
        present: Term,
        /// The payload.
        value: Box<Sym>,
    },
    /// A universe object, by its index in the layout.
    Object(usize),
}

impl Sym {
    /// Move this value out, leaving the object `0` in its place.
    pub(crate) fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Object(0))
    }
}

impl Drop for Sym {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |sym, out| {
            if let Self::Option { value, .. } = sym {
                out.push(value.take());
            }
        });
    }
}

impl Clone for Sym {
    fn clone(&self) -> Self {
        let mut presents = Vec::new();
        let mut at = self;
        let mut copy = loop {
            match at {
                Self::Option { present, value } => {
                    presents.push(present);
                    at = value;
                }
                Self::Bool(term) => break Self::Bool(term.clone()),
                Self::Int(term) => break Self::Int(term.clone()),
                Self::Object(index) => break Self::Object(*index),
            }
        };
        for present in presents.into_iter().rev() {
            copy = Self::Option {
                present: present.clone(),
                value: Box::new(copy),
            };
        }
        copy
    }
}

/// The derived `Debug` form, written from the outermost option inwards.
impl fmt::Debug for Sym {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |sym| match sym {
            Self::Option { present, value } => DebugNode::record(
                "Option",
                [
                    ("present", DebugField::Value(present)),
                    ("value", DebugField::Node(&**value)),
                ],
            ),
            Self::Bool(term) => DebugNode::tuple("Bool", [DebugField::Value(term)]),
            Self::Int(term) => DebugNode::tuple("Int", [DebugField::Value(term)]),
            Self::Object(index) => DebugNode::tuple("Object", [DebugField::Value(index)]),
        })
    }
}

/// An expression's value and the condition under which it is defined.
#[derive(Clone, Debug)]
pub(super) struct Encoded {
    /// What the expression denotes where it is defined.
    pub(super) sym: Sym,
    /// The condition under which it is defined.
    pub(super) defined: Term,
}

impl Encoded {
    fn total(sym: Sym) -> Self {
        Self {
            sym,
            defined: Term::truth(true),
        }
    }
}

/// The state copies a body's reads observe (FR-104): `pre` and `post` are the
/// operation's, `current` the state an invariant or an atom reads.
#[derive(Clone, Debug)]
pub(super) struct Views {
    /// The state `Observation::Pre` reads.
    pub(super) pre: StateRef,
    /// The state `Observation::Post` reads.
    pub(super) post: StateRef,
    /// The state `Observation::Current` reads.
    pub(super) current: StateRef,
}

impl Views {
    /// Views that read `state` whatever the observation.
    pub(super) fn of(state: StateRef) -> Self {
        Self {
            pre: state.clone(),
            post: state.clone(),
            current: state,
        }
    }

    fn state(&self, observation: Observation) -> &StateRef {
        match observation {
            Observation::Pre => &self.pre,
            Observation::Post => &self.post,
            Observation::Current => &self.current,
        }
    }
}

/// The components of a hyper atom: the layout and subject each trace variable
/// reads, the state of its copy at the position read, and the component each
/// model read of the condition reads (FR-315 "Hyper self-composition
/// queries").
pub(super) struct Components<'r, 'a> {
    /// The layout and subject of each trace variable, in quantifier order.
    pub(super) layouts: Vec<(&'r StateLayout, &'r SymbolicSubject<'a>)>,
    /// The state of each trace variable's copy.
    pub(super) states: Vec<StateRef>,
    /// The trace variable of each model read, by the read's location.
    pub(super) reads: &'r BTreeMap<Location, usize>,
    /// The name of each trace variable.
    pub(super) variables: Vec<String>,
}

impl Components<'_, '_> {
    /// The trace variable of the first model read at or below `node`.
    fn component_of(&self, node: &Location) -> Option<usize> {
        self.reads
            .iter()
            .find(|(read, _)| {
                let mut at = Some((*read).clone());
                while let Some(location) = at {
                    if location == *node {
                        return true;
                    }
                    at = location.parent();
                }
                false
            })
            .map(|(_, component)| *component)
    }
}

/// Reads checked expressions of one clause or atom over one set of views.
pub(super) struct Reader<'r, 'a> {
    components: Option<Components<'r, 'a>>,
    layout: &'r StateLayout,
    subject: &'r SymbolicSubject<'a>,
    clause: &'r str,
    default: Observation,
    reads: Vec<(&'r Location, Observation)>,
    views: &'r Views,
    slots: Vec<Option<Sym>>,
    /// The route the read's literals are copied and spelled under.
    route: &'r dyn Route,
}

impl<'r, 'a> Reader<'r, 'a> {
    /// A reader of the body of the clause `clause`, whose model reads observe
    /// `reads` and otherwise `default`, with `slots` bound in slot order,
    /// over `layout` and under `route`.
    pub(super) fn new(
        (layout, route): (&'r StateLayout, &'r dyn Route),
        subject: &'r SymbolicSubject<'a>,
        clause: &'r str,
        default: Observation,
        reads: Vec<(&'r Location, Observation)>,
        views: &'r Views,
        slots: Vec<Option<Sym>>,
    ) -> Self {
        Self {
            components: None,
            layout,
            subject,
            clause,
            default,
            reads,
            views,
            slots,
            route,
        }
    }

    /// The Boolean `node` denotes and its definedness.
    ///
    /// # Errors
    ///
    /// [`SmtEncodingRefusal::Expression`] naming the first construct outside
    /// the fragment.
    #[implements("FR-315-AC-4", "FR-315-AC-58")]
    pub(super) fn boolean(
        &mut self,
        node: CheckedNode<'_>,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let mut encoded = self.encode(node)?;
        match &mut encoded.sym {
            Sym::Bool(term) => Ok((term.take(), encoded.defined)),
            _ => Err(self.refuse(node, "non-Boolean clause")),
        }
    }

    /// What `node` denotes and its definedness, whatever its sort.
    ///
    /// # Errors
    ///
    /// [`SmtEncodingRefusal::Refused`] naming the first construct outside
    /// the fragment.
    #[implements("FR-315-AC-4")]
    pub(super) fn value(&mut self, node: CheckedNode<'_>) -> Result<Encoded, SmtEncodingRefusal> {
        self.encode(node)
    }

    fn refuse(&self, node: CheckedNode<'_>, form: &'static str) -> SmtEncodingRefusal {
        let component = self.components.as_ref().and_then(|components| {
            let at = components.component_of(node.location())?;
            components.variables.get(at).cloned()
        });
        Refusal::OutOfFragment {
            form,
            locus: ExpressionLocus {
                clause: self.clause.to_owned(),
                node: node.id().index(),
                component,
            },
        }
        .into()
    }

    fn observation_of(&self, location: &Location) -> Observation {
        self.reads
            .iter()
            .find(|(read, _)| *read == location)
            .map_or(self.default, |(_, observation)| *observation)
    }

    /// What `node` denotes, read on the fold's heap stack: an expression of
    /// any depth encodes on a small fixed native stack, and the first
    /// refusal ends the reading at the point the construct is met.
    fn encode(&mut self, node: CheckedNode<'_>) -> Result<Encoded, SmtEncodingRefusal> {
        let mut encoding = Encoding {
            reader: self,
            bound: Vec::new(),
            nodes: PhantomData,
        };
        let encoded = fold(&mut encoding, node);
        if encoded.is_err() {
            // A refusal inside a `let` body leaves no binding behind: each
            // open `let` restores the slot it shadowed, innermost first.
            while let Some((slot, previous)) = encoding.bound.pop() {
                encoding.reader.slots[slot] = previous;
            }
        }
        encoded
    }

    fn literal(&self, node: CheckedNode<'_>, value: &Value) -> Result<Encoded, SmtEncodingRefusal> {
        let sym =
            match value {
                Value::Boolean(value) => Sym::Bool(Term::literal(*value)),
                Value::Integer(value) => Sym::Int(Term::Int(Rc::new(exact_ops::copy_integer(
                    value, self.route,
                )?))),
                Value::Enum(member) => Sym::Int(Term::int(i64::from(member.rank()))),
                Value::Reference(reference) => {
                    // A literal belongs to no model read, so under components it
                    // names an object only if every component's layout puts that
                    // object at one index.
                    let subjects: Vec<&SymbolicSubject<'_>> = match &self.components {
                        Some(components) => components.layouts.iter().map(|(_, s)| *s).collect(),
                        None => vec![self.subject],
                    };
                    let mut found: Option<usize> = None;
                    for subject in subjects {
                        let at = subject
                            .objects
                            .iter()
                            .position(|object| object.reference == *reference)
                            .ok_or_else(|| {
                                self.refuse(node, "reference to an object outside the universe")
                            })?;
                        if found.is_some_and(|earlier| earlier != at) {
                            return Err(self.refuse(
                                node,
                                "reference to an object the components' layouts index differently",
                            ));
                        }
                        found = Some(at);
                    }
                    Sym::Object(found.ok_or_else(|| {
                        super::admission::fault("a reference literal has a subject")
                    })?)
                }
                _ => return Err(self.refuse(node, "literal of an unsupported sort")),
            };
        Ok(Encoded::total(sym))
    }

    /// The field `name` of the object `holder` denotes, read at `node`.
    fn attribute(
        &self,
        node: CheckedNode<'_>,
        name: &str,
        optional: bool,
        holder: Encoded,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let Sym::Object(object) = holder.sym else {
            return Err(self.refuse(node, "attribute of a computed reference"));
        };
        let observation = self.observation_of(node.location());
        let (layout_of, state) = match &self.components {
            Some(components) => {
                let at = *components.reads.get(node.location()).ok_or_else(|| {
                    super::admission::fault("a read of a condition that component_reads records")
                })?;
                let (layout, _) = components
                    .layouts
                    .get(at)
                    .ok_or_else(|| super::admission::fault("a component has a layout"))?;
                let state = components
                    .states
                    .get(at)
                    .ok_or_else(|| super::admission::fault("a component has a state"))?;
                (*layout, state)
            }
            None => (self.layout, self.views.state(observation)),
        };
        let layout = layout_of
            .objects()
            .get(object)
            .ok_or_else(|| self.refuse(node, "object outside the layout"))?;
        let index = layout
            .fields()
            .iter()
            .position(|field| field.name() == name)
            .ok_or_else(|| self.refuse(node, "field outside the layout"))?;
        let terms = state
            .terms(layout_of, object, index)
            .ok_or_else(|| self.refuse(node, "field outside the layout"))?;
        let value = match layout.fields()[index].sort() {
            FieldSort::Bool => Sym::Bool(terms.value),
            FieldSort::Int(_) => Sym::Int(terms.value),
        };
        let sym = match (optional, terms.present) {
            (false, _) => value,
            (true, Some(present)) => Sym::Option {
                present,
                value: Box::new(value),
            },
            (true, None) => return Err(self.refuse(node, "optional read of a required field")),
        };
        Ok(Encoded {
            sym,
            defined: holder.defined,
        })
    }
}

/// The sort an operand must denote, checked as soon as it is read.
#[derive(Clone, Copy)]
enum Wanted {
    Any,
    Int,
    Bool,
}

/// An expression node whose operands are being read.
struct Open<'n> {
    node: CheckedNode<'n>,
    /// The operands entry named, in reading order, with the sort each must
    /// denote.
    operands: [Option<(NodeId, Wanted)>; 3],
    /// How many operands have been read.
    read: usize,
}

/// [`Reader::encode`] as a fold. Entry refuses a construct outside the
/// fragment before its operands are read; each operand's sort is checked as
/// soon as it is read, before the next is entered; a `let` binds its slot
/// between its value and its body; exit combines the operands.
struct Encoding<'s, 'r, 'a, 'n> {
    reader: &'s mut Reader<'r, 'a>,
    /// Each open `let` body's slot and the binding it shadowed.
    bound: Vec<(usize, Option<Sym>)>,
    nodes: PhantomData<CheckedNode<'n>>,
}

impl<'n> Fold for Encoding<'_, '_, '_, 'n> {
    type Node = CheckedNode<'n>;
    type Frame = Open<'n>;
    type Out = Encoded;
    type Err = SmtEncodingRefusal;

    fn enter(
        &mut self,
        node: CheckedNode<'n>,
        kids: &mut Kids<'_, '_, CheckedNode<'n>>,
    ) -> Result<Entered<Open<'n>, Encoded>, SmtEncodingRefusal> {
        let reader = &mut *self.reader;
        let operands: [Option<(NodeId, Wanted)>; 3] = match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => {
                return reader.literal(node, value).map(Entered::Done)
            }
            NodeKind::Local(slot) => {
                return reader
                    .slots
                    .get(*slot)
                    .cloned()
                    .flatten()
                    .map(|sym| Entered::Done(Encoded::total(sym)))
                    .ok_or_else(|| reader.refuse(node, "binding with no value"))
            }
            NodeKind::Let { value, body, .. } => [
                Some((*value, Wanted::Any)),
                Some((*body, Wanted::Any)),
                None,
            ],
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => [
                Some((*condition, Wanted::Bool)),
                Some((*then, Wanted::Any)),
                Some((*otherwise, Wanted::Any)),
            ],
            NodeKind::Coerce(operand, _) | NodeKind::Negate(operand) => {
                [Some((*operand, Wanted::Int)), None, None]
            }
            NodeKind::Arithmetic(_, left, right)
            | NodeKind::IntegerDivision {
                operator: IntegerDivisionOperator::Mod,
                left,
                right,
                ..
            } => [
                Some((*left, Wanted::Int)),
                Some((*right, Wanted::Int)),
                None,
            ],
            NodeKind::Order(_, kind, left, right) => {
                if !matches!(kind, OrderedKind::Integers | OrderedKind::Enums) {
                    return Err(reader.refuse(node, "ordering of non-integers"));
                }
                [
                    Some((*left, Wanted::Int)),
                    Some((*right, Wanted::Int)),
                    None,
                ]
            }
            NodeKind::Equality(_, _, left, right) => [
                Some((*left, Wanted::Any)),
                Some((*right, Wanted::Any)),
                None,
            ],
            NodeKind::IeeeNumericEquality(_, _) => {
                return Err(reader.refuse(
                    node,
                    "IEEE numeric equality is not in the scalar SMT subset",
                ))
            }
            NodeKind::IeeeTotalOrder(..) | NodeKind::IeeeBitIdentical(..) => {
                return Err(reader.refuse(
                    node,
                    "IEEE total order and bit identity are not in the scalar SMT subset",
                ))
            }
            NodeKind::Connective(_, _, left, right) => [
                Some((*left, Wanted::Bool)),
                Some((*right, Wanted::Bool)),
                None,
            ],
            NodeKind::Not(operand) => [Some((*operand, Wanted::Bool)), None, None],
            NodeKind::Present(operand) | NodeKind::Value(operand) | NodeKind::Pre(operand) => {
                [Some((*operand, Wanted::Any)), None, None]
            }
            NodeKind::Attribute { reference, .. } => [Some((*reference, Wanted::Any)), None, None],
            other => return Err(reader.refuse(node, form_name(other))),
        };
        kids.extend(operands.iter().flatten().map(|(id, _)| node.at(*id)));
        Ok(Entered::Open(Open {
            node,
            operands,
            read: 0,
        }))
    }

    fn after_child(
        &mut self,
        open: &mut Open<'n>,
        operand: &Encoded,
    ) -> Result<Flow, SmtEncodingRefusal> {
        let at = open.read;
        open.read += 1;
        let Some(Some((id, wanted))) = open.operands.get(at).copied() else {
            return Err(super::admission::fault(
                "an operand read was named on entry",
            ));
        };
        match (wanted, &operand.sym) {
            (Wanted::Any, _) | (Wanted::Int, Sym::Int(_)) | (Wanted::Bool, Sym::Bool(_)) => {}
            (Wanted::Int, _) => {
                return Err(self.reader.refuse(open.node.at(id), "non-integer operand"))
            }
            (Wanted::Bool, _) => {
                return Err(self.reader.refuse(open.node.at(id), "non-Boolean operand"))
            }
        }
        if let (0, NodeKind::Let { slot, .. }) = (at, open.node.kind()) {
            let slots = &mut self.reader.slots;
            if slots.len() <= *slot {
                slots.resize(*slot + 1, None);
            }
            let previous = slots[*slot].replace(operand.sym.clone());
            self.bound.push((*slot, previous));
        }
        Ok(Flow::Continue)
    }

    fn exit(
        &mut self,
        open: Open<'n>,
        operands: &mut [Encoded],
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let node = open.node;
        let reader = &mut *self.reader;
        let mut operands = operands
            .iter_mut()
            .map(|operand| std::mem::replace(operand, Encoded::total(Sym::Object(0))));
        let mut next = || {
            operands
                .next()
                .ok_or_else(|| super::admission::fault("each operand named on entry was read"))
        };
        match node.kind() {
            NodeKind::Let { .. } => {
                let bound = next()?;
                let inner = next()?;
                let (slot, previous) = self.bound.pop().ok_or_else(|| {
                    super::admission::fault("a let body restores the binding it shadowed")
                })?;
                reader.slots[slot] = previous;
                Ok(Encoded {
                    sym: inner.sym,
                    defined: Term::all([bound.defined, inner.defined]),
                })
            }
            NodeKind::If { .. } => {
                let (test, test_defined) = sorted(next()?)?;
                let mut taken = next()?;
                let mut other = next()?;
                let defined = Term::all([
                    test_defined,
                    test.clone().select(taken.defined, other.defined),
                ]);
                let sym = match (&mut taken.sym, &mut other.sym) {
                    (Sym::Bool(left), Sym::Bool(right)) => {
                        Sym::Bool(test.select(left.take(), right.take()))
                    }
                    (Sym::Int(left), Sym::Int(right)) => {
                        Sym::Int(test.select(left.take(), right.take()))
                    }
                    _ => return Err(reader.refuse(node, "conditional of options or objects")),
                };
                Ok(Encoded { sym, defined })
            }
            NodeKind::Coerce(operand, interval) => {
                let (term, defined) = sorted(next()?)?;
                let inside = match node.at(*operand).value_type() {
                    ValueType::Int(source) => {
                        holds(interval, source.lower()) && holds(interval, source.upper())
                    }
                    _ => false,
                };
                let literal_inside = term
                    .as_literal()
                    .is_some_and(|literal| holds(interval, literal));
                let range = if inside || literal_inside {
                    Term::truth(true)
                } else {
                    let route = reader.route;
                    term.clone().within(
                        &Rc::new(exact_ops::copy_integer(interval.lower(), route)?),
                        &Rc::new(exact_ops::copy_integer(interval.upper(), route)?),
                    )
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all([defined, range]),
                })
            }
            NodeKind::Arithmetic(operator, _, _) => {
                let (left, left_defined) = sorted(next()?)?;
                let (right, right_defined) = sorted(next()?)?;
                let term = match operator {
                    Arithmetic::Add => left.plus(right),
                    Arithmetic::Subtract => left.minus(right),
                    Arithmetic::Multiply => left
                        .times(right)
                        .ok_or_else(|| reader.refuse(node, "nonlinear multiplication"))?,
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all([left_defined, right_defined]),
                })
            }
            NodeKind::Negate(_) => {
                let (term, defined) = sorted(next()?)?;
                Ok(Encoded {
                    sym: Sym::Int(term.negated()),
                    defined,
                })
            }
            NodeKind::IntegerDivision { .. } => {
                let (dividend, dividend_defined) = sorted(next()?)?;
                let (divisor, divisor_defined) = sorted(next()?)?;
                let Some(divisor) = divisor.as_literal().cloned() else {
                    return Err(reader.refuse(node, "modulus by a non-literal"));
                };
                let nonzero = !divisor.is_zero();
                let term = if nonzero {
                    dividend.modulo(divisor)
                } else {
                    Term::int(0)
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all([dividend_defined, divisor_defined, Term::truth(nonzero)]),
                })
            }
            NodeKind::Order(operator, ..) => {
                let (left, left_defined) = sorted(next()?)?;
                let (right, right_defined) = sorted(next()?)?;
                let comparison = match operator {
                    OrderingOperator::Less => Comparison::Less,
                    OrderingOperator::LessOrEqual => Comparison::LessOrEqual,
                    OrderingOperator::Greater => Comparison::Greater,
                    OrderingOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
                };
                Ok(Encoded {
                    sym: Sym::Bool(left.compare(comparison, right)),
                    defined: Term::all([left_defined, right_defined]),
                })
            }
            NodeKind::Equality(operator, ..) => {
                let mut left = next()?;
                let mut right = next()?;
                let same = match (&mut left.sym, &mut right.sym) {
                    (Sym::Bool(left), Sym::Bool(right)) | (Sym::Int(left), Sym::Int(right)) => {
                        left.take().equal(right.take())
                    }
                    (Sym::Object(left), Sym::Object(right)) => Term::literal(left == right),
                    _ => return Err(reader.refuse(node, "equality of options or mixed sorts")),
                };
                let value = match operator {
                    EqualityOperator::Equal => same,
                    EqualityOperator::NotEqual => same.not(),
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all([left.defined, right.defined]),
                })
            }
            NodeKind::Connective(connective, ..) => {
                let (left, left_defined) = sorted(next()?)?;
                let (right, right_defined) = sorted(next()?)?;
                // The right operand is skipped, so it need only be defined
                // where the left operand does not decide the connective.
                let (value, reached) = match connective {
                    Connective::And => (Term::all([left.clone(), right]), left.clone()),
                    Connective::Or => (Term::any([left.clone(), right]), left.clone().not()),
                    Connective::Implies => (Term::any([left.clone().not(), right]), left.clone()),
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all([left_defined, reached.implies(right_defined)]),
                })
            }
            NodeKind::Not(_) => {
                let (term, defined) = sorted(next()?)?;
                Ok(Encoded {
                    sym: Sym::Bool(term.not()),
                    defined,
                })
            }
            NodeKind::Present(_) => {
                let mut encoded = next()?;
                match &mut encoded.sym {
                    Sym::Option { present, .. } => Ok(Encoded {
                        sym: Sym::Bool(present.take()),
                        defined: encoded.defined,
                    }),
                    _ => Err(reader.refuse(node, "presence of a non-option")),
                }
            }
            NodeKind::Value(_) => {
                let mut encoded = next()?;
                match &mut encoded.sym {
                    Sym::Option { present, value } => Ok(Encoded {
                        sym: value.take(),
                        defined: Term::all([encoded.defined, present.take()]),
                    }),
                    _ => Err(reader.refuse(node, "value of a non-option")),
                }
            }
            NodeKind::Pre(_) => next(),
            NodeKind::Attribute {
                field, optional, ..
            } => reader.attribute(node, &field.name, *optional, next()?),
            _ => Err(super::admission::fault(
                "only a construct entry opened is exited",
            )),
        }
    }
}

/// The term of an operand whose sort was checked when it was read, and its
/// definedness.
/// Whether `value` lies in the inclusive `interval`.
fn holds(interval: &IntegerInterval, value: &Integer) -> bool {
    interval.lower() <= value && value <= interval.upper()
}

fn sorted(mut encoded: Encoded) -> Result<(Term, Term), SmtEncodingRefusal> {
    match &mut encoded.sym {
        Sym::Bool(term) | Sym::Int(term) => Ok((term.take(), encoded.defined)),
        Sym::Option { .. } | Sym::Object(_) => Err(super::admission::fault(
            "an operand's sort is checked when it is read",
        )),
    }
}

/// The name a refusal gives the construct `kind`.
fn form_name(kind: &NodeKind<filament_checked::node::NodeId>) -> &'static str {
    match kind {
        NodeKind::IntegerDivision { .. } => "integer division",
        NodeKind::Divide { .. } => "division",
        NodeKind::Rational { .. } | NodeKind::RationalNegate(..) => "rational arithmetic",
        NodeKind::Decimal { .. } | NodeKind::DecimalNegate(..) | NodeKind::ConvertDecimal(..) => {
            "decimal arithmetic"
        }
        NodeKind::Ieee(..) | NodeKind::IeeeToRational(..) => "floating-point arithmetic",
        NodeKind::Quantity(..) => "quantity arithmetic",
        NodeKind::Field { .. } | NodeKind::Record { .. } | NodeKind::Tuple { .. } => {
            "record or tuple"
        }
        NodeKind::Case { .. } | NodeKind::UnionValue { .. } => "union",
        NodeKind::Navigate { .. } | NodeKind::Reaches { .. } | NodeKind::ReachesEnd { .. } => {
            "relationship navigation"
        }
        NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => "call",
        NodeKind::Collection { .. }
        | NodeKind::ConvertCollection { .. }
        | NodeKind::Query { .. }
        | NodeKind::Flatten(..)
        | NodeKind::Fold { .. }
        | NodeKind::Size(..)
        | NodeKind::Contains(..)
        | NodeKind::Seq { .. } => "collection",
        NodeKind::AllInstances { .. }
        | NodeKind::Lookup { .. }
        | NodeKind::NamedPopulation { .. }
        | NodeKind::PopulationObjects { .. } => "population",
        NodeKind::ConvertScalar(..) => "scalar conversion",
        NodeKind::ProtocolReference { .. } => "protocol reference",
        NodeKind::History { .. } => "history field",
        _ => "expression",
    }
}
