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
    RecordSlot,
};
use filament_checked::CheckedNode;
use filament_exact::{
    ArithmeticOperator, Bounds, DecimalType, Integer, IntegerInterval, OrderingOperator,
    RoundingMode, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::EqualityOperator;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Flow, Fold, Kids};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;

use crate::simulation::model::SymbolicSubject;
use crate::smt::exact_domain::ExactDomain;
use crate::smt::exact_model::ExactModelFootprint;
use crate::smt::exact_tuple::ExactBindings;
use crate::smt::layout::{
    dummy_terms, exact_sort_of, field_terms_definitely_distinct, field_terms_equal, value_terms,
    FieldSort, FieldTerms, StateLayout, StateRef,
};
use crate::smt::refusal::ExpressionLocus;
use crate::smt::script::{Comparison, Term};
use crate::smt::{Refusal, SmtEncodingRefusal};

/// What a sub-expression denotes.
///
/// An option nests its payload, so `Drop`, `checked_copy` and `Debug` walk
/// the chain of options in a loop (ADR-030 D-1.2).
pub(crate) enum Sym {
    /// A Boolean term.
    Bool(Term),
    /// An integer or enumeration-rank term.
    Int(Term),
    /// A real term retaining its checked exact numeric family.
    Exact(ExactKind, Term),
    /// An option: its presence and, where present, its payload.
    Option {
        /// Whether a payload is present.
        present: Term,
        /// The payload.
        value: Box<Sym>,
    },
    /// A universe object, by its index in the layout.
    Object(usize),
    /// A statically known operation identity used by hyper `μ_U` lowering.
    String(String),
    /// A value with a recursive positional encoding.
    Structured(FieldSort, FieldTerms),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ExactKind {
    /// A reduced numerator and positive denominator.
    Rational,
    /// A coefficient and a decimal scale.
    Decimal,
}

impl Sym {
    /// Move this value out, leaving the object `0` in its place.
    pub(crate) fn take(&mut self) -> Self {
        std::mem::replace(self, Self::Object(0))
    }

    /// Remove a structured value while leaving a leaf placeholder for Drop.
    fn take_structured(&mut self) -> Option<(FieldSort, FieldTerms)> {
        let Self::Structured(sort, terms) = self else {
            return None;
        };
        let sort = std::mem::replace(sort, FieldSort::Bool);
        let terms = std::mem::replace(
            terms,
            FieldTerms {
                value: Term::truth(false),
                present: None,
                representation: None,
                parts: Vec::new(),
            },
        );
        Some((sort, terms))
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

impl Sym {
    /// A copy of this value, its terms copied under `bounds` and `storage`.
    ///
    /// # Errors
    /// The stop of a copy.
    pub(crate) fn checked_copy(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut presents = Vec::new();
        let mut at = self;
        let mut copy = loop {
            match at {
                Self::Option { present, value } => {
                    presents.push(present);
                    at = value;
                }
                Self::Bool(term) => break Self::Bool(term.checked_copy(bounds, storage)?),
                Self::Int(term) => break Self::Int(term.checked_copy(bounds, storage)?),
                Self::Exact(kind, term) => {
                    break Self::Exact(*kind, term.checked_copy(bounds, storage)?)
                }
                Self::Object(index) => break Self::Object(*index),
                Self::String(value) => break Self::String(value.clone()),
                Self::Structured(sort, terms) => {
                    break Self::Structured(sort.clone(), terms.checked_copy(bounds, storage)?)
                }
            }
        };
        for present in presents.into_iter().rev() {
            copy = Self::Option {
                present: present.checked_copy(bounds, storage)?,
                value: Box::new(copy),
            };
        }
        Ok(copy)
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
            Self::Exact(kind, term) => {
                DebugNode::tuple("Exact", [DebugField::Value(kind), DebugField::Value(term)])
            }
            Self::Object(index) => DebugNode::tuple("Object", [DebugField::Value(index)]),
            Self::String(value) => DebugNode::tuple("String", [DebugField::Value(value)]),
            Self::Structured(sort, terms) => DebugNode::record(
                "Structured",
                [
                    ("sort", DebugField::Value(sort)),
                    ("terms", DebugField::Value(terms)),
                ],
            ),
        })
    }
}

/// Equality of SMT values whose checked expression types already agree.
#[implements("FR-315-AC-73")]
fn equal_symbols(
    left: &mut Sym,
    right: &mut Sym,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Term>, Stop> {
    Ok(match (left, right) {
        (Sym::Bool(left), Sym::Bool(right)) | (Sym::Int(left), Sym::Int(right)) => {
            Some(left.take().equal(right.take()))
        }
        (Sym::Exact(left_kind, left), Sym::Exact(right_kind, right)) if left_kind == right_kind => {
            Some(left.take().equal(right.take()))
        }
        (Sym::Object(left), Sym::Object(right)) => Some(Term::literal(left == right)),
        (Sym::String(left), Sym::String(right)) => Some(Term::literal(left == right)),
        (
            Sym::Option {
                present: left_present,
                value: left_value,
            },
            Sym::Option {
                present: right_present,
                value: right_value,
            },
        ) => {
            let Some(values_equal) =
                equal_symbols(left_value.as_mut(), right_value.as_mut(), bounds, storage)?
            else {
                return Ok(None);
            };
            let both_absent = Term::all([
                left_present.checked_copy(bounds, storage)?.not(),
                right_present.checked_copy(bounds, storage)?.not(),
            ]);
            Some(Term::any([
                both_absent,
                Term::all([left_present.take(), right_present.take(), values_equal]),
            ]))
        }
        _ => None,
    })
}

/// An expression's value and the condition under which it is defined.
#[derive(Debug)]
pub(super) struct Encoded {
    /// What the expression denotes where it is defined.
    pub sym: Sym,
    /// The condition under which it is defined.
    pub defined: Term,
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
pub(crate) struct Views {
    /// The state `Observation::Pre` reads.
    pub pre: StateRef,
    /// The state `Observation::Post` reads.
    pub post: StateRef,
    /// The state `Observation::Current` reads.
    pub current: StateRef,
}

impl Views {
    /// Views that read `state` whatever the observation.
    pub(crate) fn of(state: StateRef) -> Self {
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
    pub layouts: Vec<(&'r StateLayout, &'r SymbolicSubject<'a>)>,
    /// The state of each trace variable's copy.
    pub states: Vec<StateRef>,
    /// The trace variable of each model read, by the read's location.
    pub reads: &'r BTreeMap<Location, usize>,
    /// The name of each trace variable.
    pub variables: Vec<String>,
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
    state: Option<ModelReads<'r, 'a>>,
    exact: Option<&'r mut ExactBindings>,
    model_footprint: Option<&'r mut ExactModelFootprint>,
    exact_types: Option<&'r filament_semantic_value::declaration::TypeEnvironment>,
    clause: &'r str,
    default: Observation,
    reads: Vec<(&'r Location, Observation)>,
    slots: Vec<Option<Sym>>,
    bounds: &'r Bounds,
    storage: &'r StorageBudget,
}

struct ModelReads<'r, 'a> {
    layout: &'r StateLayout,
    subject: &'r SymbolicSubject<'a>,
    views: &'r Views,
}

impl<'r, 'a> Reader<'r, 'a> {
    /// A reader of the body of the clause `clause`, whose model reads observe
    /// `reads` and otherwise `default`, with `slots` bound in slot order; it
    /// copies terms and decides ranges under `bounds` and `storage`.
    #[allow(
        clippy::too_many_arguments,
        reason = "the reader's inputs are independent; the copy route is the last pair"
    )]
    pub(super) fn new(
        layout: &'r StateLayout,
        subject: &'r SymbolicSubject<'a>,
        clause: &'r str,
        default: Observation,
        reads: Vec<(&'r Location, Observation)>,
        views: &'r Views,
        slots: Vec<Option<Sym>>,
        (bounds, storage): (&'r Bounds, &'r StorageBudget),
    ) -> Self {
        Self {
            components: None,
            state: Some(ModelReads {
                layout,
                subject,
                views,
            }),
            exact: None,
            model_footprint: None,
            exact_types: None,
            clause,
            default,
            reads,
            slots,
            bounds,
            storage,
        }
    }

    pub(super) fn exact_tuple(
        clause: &'r str,
        slots: Vec<Option<Sym>>,
        exact: &'r mut ExactBindings,
        types: &'r filament_semantic_value::declaration::TypeEnvironment,
        (bounds, storage): (&'r Bounds, &'r StorageBudget),
    ) -> Self {
        Self {
            components: None,
            state: None,
            exact: Some(exact),
            model_footprint: None,
            exact_types: Some(types),
            clause,
            default: Observation::Current,
            reads: Vec::new(),
            slots,
            bounds,
            storage,
        }
    }

    pub(super) fn with_exact_model(
        mut self,
        bindings: &'r mut ExactBindings,
        footprint: Option<&'r mut ExactModelFootprint>,
    ) -> Self {
        self.exact = Some(bindings);
        self.model_footprint = footprint;
        self
    }

    fn reads_exact_tuple(&self) -> bool {
        self.exact.is_some() && self.state.is_none()
    }

    fn type_environment(&self) -> Option<&filament_semantic_value::declaration::TypeEnvironment> {
        self.exact_types.or_else(|| {
            self.state
                .as_ref()
                .map(|state| state.subject.types)
                .or_else(|| {
                    self.components.as_ref().and_then(|components| {
                        components.layouts.first().map(|(_, subject)| subject.types)
                    })
                })
        })
    }

    /// A copy of `term` under the reader's bounds and storage.
    fn copy(&self, term: &Term) -> Result<Term, Stop> {
        term.checked_copy(self.bounds, self.storage)
    }

    /// A copy of the value bound to `slot`, if one is.
    fn slot(&self, slot: usize) -> Result<Option<Sym>, Stop> {
        match self.slots.get(slot) {
            Some(Some(sym)) => sym.checked_copy(self.bounds, self.storage).map(Some),
            _ => Ok(None),
        }
    }

    /// Whether `interval` holds `value`, under the reader's bounds.
    fn contains(&self, interval: &IntegerInterval, value: &Integer) -> Result<bool, Stop> {
        crate::value::interval_contains(interval, value, self.bounds)
    }

    /// A copy of `value` under the reader's bounds and storage.
    fn copy_integer(&self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// The reader reads each model read in the component `components` names
    /// for it.
    #[must_use]
    pub(super) fn in_components(mut self, components: Components<'r, 'a>) -> Self {
        self.components = Some(components);
        self
    }

    /// The Boolean `node` denotes and its definedness.
    ///
    /// # Errors
    ///
    /// [`SmtEncodingRefusal::Expression`] naming the first construct outside
    /// the fragment.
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
    pub(super) fn value(&mut self, node: CheckedNode<'_>) -> Result<Encoded, SmtEncodingRefusal> {
        self.encode(node)
    }

    fn expression_locus(&self, node: CheckedNode<'_>) -> ExpressionLocus {
        let component = self.components.as_ref().and_then(|components| {
            let at = components.component_of(node.location())?;
            components.variables.get(at).cloned()
        });
        ExpressionLocus {
            clause: self.clause.to_owned(),
            node: node.id().index(),
            component,
        }
    }

    fn refuse(&self, node: CheckedNode<'_>, form: &'static str) -> SmtEncodingRefusal {
        Refusal::OutOfFragment {
            form,
            locus: self.expression_locus(node),
        }
        .into()
    }

    fn exact_decimal_target(
        &self,
        node: CheckedNode<'_>,
        target: &DecimalType,
    ) -> Result<(), SmtEncodingRefusal> {
        if target.rounding() == RoundingMode::Exact {
            Ok(())
        } else {
            Err(self.refuse(node, "decimal arithmetic with non-exact rounding"))
        }
    }

    fn exact_result(
        &mut self,
        domain: ExactDomain<'_>,
        term: Term,
        defined: Term,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let exact = self.exact.as_deref_mut().ok_or_else(|| {
            SmtEncodingRefusal::fault("the exact result belongs to an exact expression reader")
        })?;
        let (value, in_domain) = exact.bind_result(domain, &term, self.bounds, self.storage)?;
        Ok(Encoded {
            sym: Sym::Exact(domain.kind(), value),
            defined: Term::all([defined, in_domain], self.bounds, self.storage)?,
        })
    }

    fn exact_binary(
        &mut self,
        operator: ArithmeticOperator,
        domain: ExactDomain<'_>,
        (left, left_defined): (Term, Term),
        (right, right_defined): (Term, Term),
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let mut nonzero = Term::truth(true);
        let value = match operator {
            ArithmeticOperator::Add => left.plus(right, self.bounds, self.storage)?,
            ArithmeticOperator::Subtract => left.minus(right, self.bounds, self.storage)?,
            ArithmeticOperator::Multiply => Term::product(left, right, self.bounds, self.storage)?,
            ArithmeticOperator::Divide => {
                let zero = || Term::real(Integer::zero(), self.bounds, self.storage);
                nonzero = Term::not(
                    self.copy(&right)?
                        .equal(zero()?, self.bounds, self.storage)?,
                    self.bounds,
                    self.storage,
                )?;
                self.copy(&nonzero)?.select(
                    Term::quotient(left, right, self.bounds, self.storage)?,
                    zero()?,
                    self.bounds,
                    self.storage,
                )?
            }
        };
        self.exact_result(
            domain,
            value,
            Term::all(
                [left_defined, right_defined, nonzero],
                self.bounds,
                self.storage,
            )?,
        )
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

    #[implements("FR-315-AC-73")]
    fn literal(&self, node: CheckedNode<'_>, value: &Value) -> Result<Encoded, SmtEncodingRefusal> {
        if self.reads_exact_tuple() {
            let types = self.type_environment().ok_or_else(|| {
                self.refuse(node, "exact tuple without the checked type environment")
            })?;
            return ExactBindings::tuple_value(
                value,
                node.value_type(),
                types,
                self.bounds,
                self.storage,
            )?
            .map(Encoded::total)
            .ok_or_else(|| self.refuse(node, "literal outside the exact numeric tuple fragment"));
        }
        if self.exact.is_some() {
            if let Some(value) = ExactBindings::exact_value(value, self.bounds, self.storage)? {
                return Ok(Encoded::total(value));
            }
            if matches!(
                node.value_type(),
                ValueType::Text(_)
                    | ValueType::Option(_)
                    | ValueType::Composite(_)
                    | ValueType::Collection(_)
                    | ValueType::Map(_)
            ) {
                if let Some(types) = self.type_environment() {
                    if let Some(sort) =
                        exact_sort_of(node.value_type(), types, self.bounds, self.storage)?
                    {
                        let terms = value_terms(&sort, value, self.bounds, self.storage)?
                            .ok_or_else(|| {
                                self.refuse(
                                    node,
                                    "literal is admitted by its exact recursive shape",
                                )
                            })?;
                        return Ok(Encoded::total(self.value_sym(node, &sort, terms)?));
                    }
                }
            }
        }
        let sym = match value {
            Value::Boolean(value) => Sym::Bool(Term::literal(*value)),
            Value::String(value) => Sym::String(value.as_str().to_owned()),
            Value::Integer(value) => Sym::Int(Term::integer(
                self.copy_integer(value)?,
                self.bounds,
                self.storage,
            )?),
            Value::Enum(member) => Sym::Int(Term::integer(
                Integer::from(u64::from(member.rank())),
                self.bounds,
                self.storage,
            )?),
            Value::Reference(reference) => {
                // A literal belongs to no model read, so under components it
                // names an object only if every component's layout puts that
                // object at one index.
                let subjects: Vec<&SymbolicSubject<'_>> = match &self.components {
                    Some(components) => components.layouts.iter().map(|(_, s)| *s).collect(),
                    None => vec![
                        self.state
                            .as_ref()
                            .ok_or_else(|| self.refuse(node, "reference outside the state reader"))?
                            .subject,
                    ],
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
                    SmtEncodingRefusal::fault("a reference literal has a subject")
                })?)
            }
            Value::Rational(_) | Value::Decimal(_)
                if self.state.is_some() && self.components.is_none() =>
            {
                let family = if matches!(value, Value::Rational(_)) {
                    super::ExactModelFamily::Rational
                } else {
                    super::ExactModelFamily::Decimal
                };
                return Err(Refusal::ExactScalar {
                    family,
                    operation: "literal",
                    locus: self.expression_locus(node),
                }
                .into());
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
        mut holder: Encoded,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let Sym::Object(object) = holder.sym.take() else {
            return Err(self.refuse(node, "attribute of a computed reference"));
        };
        let observation = self.observation_of(node.location());
        let (layout_of, state) = match &self.components {
            Some(components) => {
                let at = *components.reads.get(node.location()).ok_or_else(|| {
                    SmtEncodingRefusal::fault("a read of a condition that component_reads records")
                })?;
                let (layout, _) = components
                    .layouts
                    .get(at)
                    .ok_or_else(|| SmtEncodingRefusal::fault("a component has a layout"))?;
                let state = components
                    .states
                    .get(at)
                    .ok_or_else(|| SmtEncodingRefusal::fault("a component has a state"))?;
                (*layout, state)
            }
            None => {
                let source = self
                    .state
                    .as_ref()
                    .ok_or_else(|| self.refuse(node, "state read outside the model reader"))?;
                (source.layout, source.views.state(observation))
            }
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
            .terms(layout_of, (object, index), self.bounds, self.storage)?
            .ok_or_else(|| self.refuse(node, "field outside the layout"))?;
        let field_presence = terms.present.clone();
        let value = self.value_sym(node, layout.fields()[index].sort(), terms)?;
        let sym = match (optional, field_presence) {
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

    fn value_sym(
        &self,
        node: CheckedNode<'_>,
        sort: &FieldSort,
        terms: FieldTerms,
    ) -> Result<Sym, SmtEncodingRefusal> {
        Ok(match sort {
            FieldSort::Bool => Sym::Bool(terms.value),
            FieldSort::Int(_) => Sym::Int(terms.value),
            FieldSort::Exact(kind) if self.exact.is_some() => Sym::Exact(*kind, terms.value),
            FieldSort::Exact(_) => {
                return Err(self.refuse(node, "exact field in a legacy SMT expression"))
            }
            FieldSort::Option(inner) => {
                let payload = terms.parts.into_iter().next().ok_or_else(|| {
                    SmtEncodingRefusal::fault("nested optional field terms carry one payload")
                })?;
                Sym::Option {
                    present: terms.value,
                    value: Box::new(self.value_sym(node, inner, payload)?),
                }
            }
            FieldSort::Slot(inner) => {
                let present = terms.present.ok_or_else(|| {
                    SmtEncodingRefusal::fault("an optional record slot carries its presence bit")
                })?;
                let payload = terms.parts.into_iter().next().ok_or_else(|| {
                    SmtEncodingRefusal::fault("an optional record slot carries one payload")
                })?;
                Sym::Option {
                    present,
                    value: Box::new(self.value_sym(node, inner, payload)?),
                }
            }
            sort => Sym::Structured(sort.clone(), terms),
        })
    }

    fn product(
        &self,
        node: CheckedNode<'_>,
        operands: &mut [Encoded],
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let types = self.type_environment().ok_or_else(|| {
            self.refuse(
                node,
                "product construction without the checked type environment",
            )
        })?;
        let sort = exact_sort_of(node.value_type(), types, self.bounds, self.storage)?.ok_or_else(
            || {
                self.refuse(
                    node,
                    "product construction outside the exact shape fragment",
                )
            },
        )?;
        let mut next = operands.iter_mut();
        let mut parts = Vec::new();
        let mut value_term = Term::truth(true);
        match node.kind() {
            NodeKind::Tuple { arguments, .. } => {
                let FieldSort::Product(fields) = &sort else {
                    return Err(self.refuse(node, "tuple construction has a product type"));
                };
                if fields.len() != arguments.len() {
                    return Err(self.refuse(node, "tuple construction matches its declared arity"));
                }
                for (_, child_sort) in fields {
                    let encoded = next.next().ok_or_else(|| {
                        SmtEncodingRefusal::fault("tuple operands follow declaration order")
                    })?;
                    parts.push(self.terms_from_sym(node, child_sort, encoded.sym.take())?);
                }
            }
            NodeKind::UnionValue {
                member, arguments, ..
            } => {
                let FieldSort::Union(arms) = &sort else {
                    return Err(self.refuse(node, "union construction has a union type"));
                };
                let Some((_, selected)) = arms.get(*member) else {
                    return Err(self.refuse(node, "union construction selects a declared member"));
                };
                if selected.len() != arguments.len() {
                    return Err(self.refuse(node, "union construction matches its declared arity"));
                }
                let mut selected_terms = Vec::new();
                for child_sort in selected {
                    let encoded = next.next().ok_or_else(|| {
                        SmtEncodingRefusal::fault("union operands follow member position order")
                    })?;
                    selected_terms.push(self.terms_from_sym(
                        node,
                        child_sort,
                        encoded.sym.take(),
                    )?);
                }
                for (arm, (_, positions)) in arms.iter().enumerate() {
                    if arm == *member {
                        parts.append(&mut selected_terms);
                    } else {
                        parts.extend(
                            positions
                                .iter()
                                .map(|sort| dummy_terms(sort, self.bounds, self.storage))
                                .collect::<Result<Vec<_>, _>>()?,
                        );
                    }
                }
                value_term = Term::integer(Integer::from(*member), self.bounds, self.storage)?;
            }
            NodeKind::Record { slots, .. } => {
                let FieldSort::Product(fields) = &sort else {
                    return Err(self.refuse(node, "record construction has a product type"));
                };
                if fields.len() != slots.len() {
                    return Err(self.refuse(node, "record construction matches its declared arity"));
                }
                for ((_, child_sort), slot) in fields.iter().zip(slots) {
                    match (child_sort, slot) {
                        (FieldSort::Slot(inner), RecordSlot::Present(_)) => {
                            let encoded = next.next().ok_or_else(|| {
                                SmtEncodingRefusal::fault("record operands follow present slots")
                            })?;
                            let payload = self.terms_from_sym(node, inner, encoded.sym.take())?;
                            parts.push(FieldTerms {
                                value: Term::truth(true),
                                present: Some(Term::truth(true)),
                                representation: None,
                                parts: vec![payload],
                            });
                        }
                        (FieldSort::Slot(_), RecordSlot::Absent | RecordSlot::Null) => {
                            parts.push(dummy_terms(child_sort, self.bounds, self.storage)?);
                        }
                        (_, RecordSlot::Present(_)) => {
                            let encoded = next.next().ok_or_else(|| {
                                SmtEncodingRefusal::fault("record operands follow present slots")
                            })?;
                            parts.push(self.terms_from_sym(
                                node,
                                child_sort,
                                encoded.sym.take(),
                            )?);
                        }
                        _ => return Err(self.refuse(node, "required record slots are present")),
                    }
                }
            }
            NodeKind::Collection {
                collection_type,
                elements,
            } => {
                let FieldSort::Collection {
                    kind: expected_kind,
                    minimum,
                    maximum,
                    element,
                } = &sort
                else {
                    return Err(self.refuse(node, "collection construction has a collection type"));
                };
                if collection_type.kind() != *expected_kind {
                    return Err(
                        self.refuse(node, "collection constructor matches its declared kind")
                    );
                }
                if elements.len() < *minimum as usize
                    || (!expected_kind.is_unique() && elements.len() > *maximum as usize)
                {
                    return Err(self.refuse(
                        node,
                        "collection literal length is within its declared bounds",
                    ));
                }
                let mut active_members = Vec::new();
                for _ in elements {
                    let encoded = next.next().ok_or_else(|| {
                        SmtEncodingRefusal::fault("collection operands follow source order")
                    })?;
                    let mut terms = self.terms_from_sym(node, element, encoded.sym.take())?;
                    if expected_kind.is_unique() {
                        let distinct = parts
                            .iter()
                            .filter(|earlier| earlier.present.is_some())
                            .map(|earlier| {
                                Term::not(
                                    field_terms_equal(
                                        element,
                                        earlier,
                                        &terms,
                                        self.bounds,
                                        self.storage,
                                    )?,
                                    self.bounds,
                                    self.storage,
                                )
                            })
                            .collect::<Result<Vec<_>, Stop>>()?;
                        let active = Term::all(distinct, self.bounds, self.storage)?;
                        terms.present = Some(active.clone());
                        active_members.push(active);
                    }
                    parts.push(terms);
                }
                if expected_kind.is_unique() {
                    while parts.len() < *maximum as usize {
                        let mut terms = dummy_terms(element, self.bounds, self.storage)?;
                        terms.present = Some(Term::truth(false));
                        parts.push(terms);
                    }
                    value_term = if active_members.is_empty() {
                        Term::integer(Integer::zero(), self.bounds, self.storage)?
                    } else {
                        Term::add(
                            active_members
                                .into_iter()
                                .map(|active| {
                                    active.select(
                                        Term::integer(Integer::one(), self.bounds, self.storage)?,
                                        Term::integer(Integer::zero(), self.bounds, self.storage)?,
                                        self.bounds,
                                        self.storage,
                                    )
                                })
                                .collect::<Result<Vec<_>, Stop>>()?,
                            self.bounds,
                            self.storage,
                        )?
                    };
                } else {
                    value_term =
                        Term::integer(Integer::from(elements.len()), self.bounds, self.storage)?;
                    while parts.len() < *maximum as usize {
                        parts.push(dummy_terms(element, self.bounds, self.storage)?);
                    }
                }
            }
            NodeKind::Map { entries, .. } => {
                let FieldSort::Map {
                    minimum,
                    maximum,
                    key,
                    value,
                } = &sort
                else {
                    return Err(self.refuse(node, "map construction has a map type"));
                };
                if entries.len() < *minimum as usize || entries.len() > *maximum as usize {
                    return Err(
                        self.refuse(node, "map literal length is within its declared bounds")
                    );
                }
                for _ in entries {
                    let key_operand = next
                        .next()
                        .ok_or_else(|| SmtEncodingRefusal::fault("map key precedes its value"))?;
                    let key_terms = self.terms_from_sym(node, key, key_operand.sym.take())?;
                    if (0..parts.len() / 2).any(|prior| {
                        !field_terms_definitely_distinct(key, &parts[prior * 2], &key_terms)
                    }) {
                        return Err(self.refuse(
                            node,
                            "map keys are not statically distinct under native key equality",
                        ));
                    }
                    parts.push(key_terms);
                    let value_operand = next
                        .next()
                        .ok_or_else(|| SmtEncodingRefusal::fault("map key precedes its value"))?;
                    parts.push(self.terms_from_sym(node, value, value_operand.sym.take())?);
                }
                while parts.len() < (*maximum as usize).saturating_mul(2) {
                    parts.extend([
                        dummy_terms(key, self.bounds, self.storage)?,
                        dummy_terms(value, self.bounds, self.storage)?,
                    ]);
                }
                value_term =
                    Term::integer(Integer::from(entries.len()), self.bounds, self.storage)?;
            }
            _ => {
                return Err(SmtEncodingRefusal::fault(
                    "product helper receives a product node",
                ))
            }
        }
        let defined = Term::all(
            operands.iter().map(|operand| operand.defined.clone()),
            self.bounds,
            self.storage,
        )?;
        Ok(Encoded {
            sym: Sym::Structured(
                sort,
                FieldTerms {
                    value: value_term,
                    present: None,
                    representation: None,
                    parts,
                },
            ),
            defined,
        })
    }

    fn terms_from_sym(
        &self,
        node: CheckedNode<'_>,
        sort: &FieldSort,
        mut sym: Sym,
    ) -> Result<FieldTerms, SmtEncodingRefusal> {
        let recovered = match (sort, &mut sym) {
            (FieldSort::Bool, Sym::Bool(value)) | (FieldSort::Int(_), Sym::Int(value)) => {
                FieldTerms {
                    value: std::mem::replace(value, Term::truth(false)),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                }
            }
            (FieldSort::Exact(ExactKind::Rational), Sym::Exact(ExactKind::Rational, value)) => {
                FieldTerms {
                    value: std::mem::replace(value, Term::truth(false)),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                }
            }
            (FieldSort::Exact(ExactKind::Decimal), Sym::Exact(ExactKind::Decimal, value)) => {
                FieldTerms {
                    value: std::mem::replace(value, Term::truth(false)),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                }
            }
            (FieldSort::Option(inner), Sym::Option { present, value }) => FieldTerms {
                value: std::mem::replace(present, Term::truth(false)),
                present: None,
                representation: None,
                parts: vec![self.terms_from_sym(node, inner, value.take())?],
            },
            (FieldSort::Slot(inner), Sym::Option { present, value }) => FieldTerms {
                value: Term::truth(true),
                present: Some(std::mem::replace(present, Term::truth(false))),
                representation: None,
                parts: vec![self.terms_from_sym(node, inner, value.take())?],
            },
            (expected, Sym::Structured(found, terms)) if expected == found => {
                let _ = std::mem::replace(found, FieldSort::Bool);
                std::mem::replace(
                    terms,
                    FieldTerms {
                        value: Term::truth(false),
                        present: None,
                        representation: None,
                        parts: Vec::new(),
                    },
                )
            }
            _ => return Err(self.refuse(node, "product operand matches its declared shape")),
        };
        Ok(recovered)
    }

    fn project(
        &self,
        node: CheckedNode<'_>,
        mut holder: Encoded,
        position: usize,
        expected_name: Option<&str>,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let Some((sort, mut terms)) = holder.sym.take_structured() else {
            return Err(self.refuse(node, "projection of a non-product value"));
        };
        let FieldSort::Product(fields) = sort else {
            return Err(self.refuse(node, "projection of a non-product value"));
        };
        let index = match expected_name {
            Some(name) => fields
                .iter()
                .position(|(field, _)| field == name)
                .ok_or_else(|| self.refuse(node, "record field outside its declared product"))?,
            None => position,
        };
        let (_, sort) = fields
            .get(index)
            .ok_or_else(|| self.refuse(node, "product position outside its declared shape"))?;
        let value = terms
            .parts
            .get_mut(index)
            .ok_or_else(|| SmtEncodingRefusal::fault("a product term has one part per field"))?;
        let terms = std::mem::replace(
            value,
            crate::smt::layout::dummy_terms(sort, self.bounds, self.storage)?,
        );
        Ok(Encoded {
            sym: self.value_sym(node, sort, terms)?,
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
    Exact(ExactKind),
}

/// An expression node whose operands are being read.
struct Open<'n> {
    node: CheckedNode<'n>,
    /// The operands entry named, in reading order, with the sort each must
    /// denote.
    operands: [Option<(NodeId, Wanted)>; 3],
    /// The children of a product constructor, in declaration order.
    many: Option<Vec<(NodeId, Wanted)>>,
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
        if let Some(footprint) = &mut reader.model_footprint {
            footprint.record_predicate(node.value_type(), node.id().index());
        }
        let many = match node.kind() {
            NodeKind::Tuple { arguments, .. } => Some(
                arguments
                    .iter()
                    .map(|id| (*id, Wanted::Any))
                    .collect::<Vec<_>>(),
            ),
            NodeKind::UnionValue { arguments, .. } => Some(
                arguments
                    .iter()
                    .map(|id| (*id, Wanted::Any))
                    .collect::<Vec<_>>(),
            ),
            NodeKind::Record { slots, .. } => Some(
                slots
                    .iter()
                    .filter_map(|slot| match slot {
                        RecordSlot::Present(id) => Some((*id, Wanted::Any)),
                        RecordSlot::Absent | RecordSlot::Null => None,
                    })
                    .collect::<Vec<_>>(),
            ),
            NodeKind::Collection { elements, .. } => Some(
                elements
                    .iter()
                    .map(|id| (*id, Wanted::Any))
                    .collect::<Vec<_>>(),
            ),
            NodeKind::Map { entries, .. } => Some(
                entries
                    .iter()
                    .flat_map(|(key, value)| [(*key, Wanted::Any), (*value, Wanted::Any)])
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        };
        if let Some(many) = many {
            kids.extend(many.iter().map(|(id, _)| node.at(*id)));
            return Ok(Entered::Open(Open {
                node,
                operands: [None; 3],
                many: Some(many),
                read: 0,
            }));
        }
        let operands: [Option<(NodeId, Wanted)>; 3] = match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => {
                return reader.literal(node, value).map(Entered::Done)
            }
            NodeKind::Local(slot) => {
                if reader.reads_exact_tuple()
                    && matches!(node.value_type(), ValueType::Reference(_))
                {
                    return Err(reader.refuse(node, "reference binder in an exact numeric tuple"));
                }
                return reader
                    .slot(*slot)?
                    .map(|sym| Entered::Done(Encoded::total(sym)))
                    .ok_or_else(|| reader.refuse(node, "binding with no value"));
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
            NodeKind::Arithmetic(_, left, right) => [
                Some((*left, Wanted::Int)),
                Some((*right, Wanted::Int)),
                None,
            ],
            NodeKind::IntegerDivision {
                operator: IntegerDivisionOperator::Mod,
                left,
                right,
                ..
            } if !reader.reads_exact_tuple() => [
                Some((*left, Wanted::Int)),
                Some((*right, Wanted::Int)),
                None,
            ],
            NodeKind::Divide { left, right, .. } if reader.exact.is_some() => [
                Some((*left, Wanted::Int)),
                Some((*right, Wanted::Int)),
                None,
            ],
            NodeKind::Rational { left, right, .. } if reader.exact.is_some() => [
                Some((*left, Wanted::Exact(ExactKind::Rational))),
                Some((*right, Wanted::Exact(ExactKind::Rational))),
                None,
            ],
            NodeKind::RationalNegate(operand, _) if reader.exact.is_some() => [
                Some((*operand, Wanted::Exact(ExactKind::Rational))),
                None,
                None,
            ],
            NodeKind::Decimal {
                left,
                right,
                target,
                ..
            } if reader.exact.is_some() => {
                reader.exact_decimal_target(node, target)?;
                [
                    Some((*left, Wanted::Exact(ExactKind::Decimal))),
                    Some((*right, Wanted::Exact(ExactKind::Decimal))),
                    None,
                ]
            }
            NodeKind::DecimalNegate(operand, target) if reader.exact.is_some() => {
                reader.exact_decimal_target(node, target)?;
                [
                    Some((*operand, Wanted::Exact(ExactKind::Decimal))),
                    None,
                    None,
                ]
            }
            NodeKind::Order(_, kind, left, right) => {
                let wanted = match kind {
                    OrderedKind::Integers | OrderedKind::Enums => Wanted::Int,
                    OrderedKind::Rationals if reader.exact.is_some() => {
                        Wanted::Exact(ExactKind::Rational)
                    }
                    OrderedKind::Decimals if reader.exact.is_some() => {
                        Wanted::Exact(ExactKind::Decimal)
                    }
                    OrderedKind::Rationals | OrderedKind::Decimals
                        if reader.state.is_some() && reader.components.is_none() =>
                    {
                        let family = if matches!(kind, OrderedKind::Rationals) {
                            super::ExactModelFamily::Rational
                        } else {
                            super::ExactModelFamily::Decimal
                        };
                        return Err(Refusal::ExactScalar {
                            family,
                            operation: "order",
                            locus: reader.expression_locus(node),
                        }
                        .into());
                    }
                    _ => return Err(reader.refuse(node, "ordering of non-integers")),
                };
                [Some((*left, wanted)), Some((*right, wanted)), None]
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
            NodeKind::Present(operand) | NodeKind::Value(operand) | NodeKind::Pre(operand)
                if reader.exact.is_none() =>
            {
                [Some((*operand, Wanted::Any)), None, None]
            }
            NodeKind::Present(operand) | NodeKind::Value(operand) if reader.exact.is_some() => {
                [Some((*operand, Wanted::Any)), None, None]
            }
            NodeKind::OptionSome(operand) if reader.exact.is_some() => {
                [Some((*operand, Wanted::Any)), None, None]
            }
            NodeKind::Attribute { reference, .. } if !reader.reads_exact_tuple() => {
                [Some((*reference, Wanted::Any)), None, None]
            }
            NodeKind::Field { operand, .. } | NodeKind::TupleProject { operand, .. } => {
                [Some((*operand, Wanted::Any)), None, None]
            }
            NodeKind::Attribute { .. } => {
                return Err(reader.refuse(node, "model-state read in an exact numeric tuple"))
            }
            other => return Err(reader.refuse(node, form_name(other))),
        };
        kids.extend(operands.iter().flatten().map(|(id, _)| node.at(*id)));
        Ok(Entered::Open(Open {
            node,
            operands,
            many: None,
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
        let (id, wanted) =
            if let Some(many) = &open.many {
                many.get(at).copied().ok_or_else(|| {
                    SmtEncodingRefusal::fault("a product operand was named on entry")
                })?
            } else {
                open.operands.get(at).copied().flatten().ok_or_else(|| {
                    SmtEncodingRefusal::fault("an operand read was named on entry")
                })?
            };
        match (wanted, &operand.sym) {
            (Wanted::Any, _) | (Wanted::Int, Sym::Int(_)) | (Wanted::Bool, Sym::Bool(_)) => {}
            (Wanted::Exact(expected), Sym::Exact(actual, _)) if expected == *actual => {}
            (Wanted::Exact(_), _) => {
                return Err(self.reader.refuse(
                    open.node.at(id),
                    "operand outside the checked exact numerical family",
                ))
            }
            (Wanted::Int, _) => {
                return Err(self.reader.refuse(open.node.at(id), "non-integer operand"))
            }
            (Wanted::Bool, _) => {
                return Err(self.reader.refuse(open.node.at(id), "non-Boolean operand"))
            }
        }
        if let (0, NodeKind::Let { slot, .. }) = (at, open.node.kind()) {
            let bound = operand
                .sym
                .checked_copy(self.reader.bounds, self.reader.storage)?;
            let slots = &mut self.reader.slots;
            if slots.len() <= *slot {
                slots.resize_with(*slot + 1, || None);
            }
            let previous = slots[*slot].replace(bound);
            self.bound.push((*slot, previous));
        }
        Ok(Flow::Continue)
    }

    #[implements("FR-315-AC-73")]
    fn exit(
        &mut self,
        open: Open<'n>,
        operands: &mut [Encoded],
    ) -> Result<Encoded, SmtEncodingRefusal> {
        let node = open.node;
        let reader = &mut *self.reader;
        if open.many.is_some() {
            return reader.product(node, operands);
        }
        let mut operands = operands
            .iter_mut()
            .map(|operand| std::mem::replace(operand, Encoded::total(Sym::Object(0))));
        let mut next = || {
            operands
                .next()
                .ok_or_else(|| SmtEncodingRefusal::fault("each operand named on entry was read"))
        };
        match node.kind() {
            NodeKind::Let { .. } => {
                let bound = next()?;
                let inner = next()?;
                let (slot, previous) = self.bound.pop().ok_or_else(|| {
                    SmtEncodingRefusal::fault("a let body restores the binding it shadowed")
                })?;
                reader.slots[slot] = previous;
                Ok(Encoded {
                    sym: inner.sym,
                    defined: Term::all(
                        [bound.defined, inner.defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::If { .. } => {
                let (test, test_defined) = sorted(next()?)?;
                let mut taken = next()?;
                let mut other = next()?;
                let defined = Term::all(
                    [
                        test_defined,
                        reader.copy(&test)?.select(
                            taken.defined,
                            other.defined,
                            reader.bounds,
                            reader.storage,
                        )?,
                    ],
                    reader.bounds,
                    reader.storage,
                )?;
                let sym = match (&mut taken.sym, &mut other.sym) {
                    (Sym::Bool(left), Sym::Bool(right)) => Sym::Bool(test.select(
                        left.take(),
                        right.take(),
                        reader.bounds,
                        reader.storage,
                    )?),
                    (Sym::Int(left), Sym::Int(right)) => Sym::Int(test.select(
                        left.take(),
                        right.take(),
                        reader.bounds,
                        reader.storage,
                    )?),
                    (Sym::Exact(left_kind, left), Sym::Exact(right_kind, right))
                        if left_kind == right_kind =>
                    {
                        Sym::Exact(
                            *left_kind,
                            test.select(left.take(), right.take(), reader.bounds, reader.storage)?,
                        )
                    }
                    (Sym::Structured(left_sort, left), Sym::Structured(right_sort, right))
                        if left_sort == right_sort =>
                    {
                        Sym::Structured(
                            left_sort.clone(),
                            field_terms_select(
                                &test,
                                left_sort,
                                left,
                                right,
                                reader.bounds,
                                reader.storage,
                            )?,
                        )
                    }
                    (
                        Sym::Option {
                            present: left_present,
                            value: left_value,
                        },
                        Sym::Option {
                            present: right_present,
                            value: right_value,
                        },
                    ) => Sym::Option {
                        present: test.clone().select(
                            left_present.take(),
                            right_present.take(),
                            reader.bounds,
                            reader.storage,
                        )?,
                        value: Box::new(
                            sym_select(
                                &test,
                                left_value,
                                right_value,
                                reader.bounds,
                                reader.storage,
                            )?
                            .ok_or_else(|| {
                                reader.refuse(node, "conditional of mixed option payloads")
                            })?,
                        ),
                    },
                    _ => return Err(reader.refuse(node, "conditional of options or objects")),
                };
                Ok(Encoded { sym, defined })
            }
            NodeKind::Coerce(operand, interval) => {
                let (term, defined) = sorted(next()?)?;
                let inside = match node.at(*operand).value_type() {
                    ValueType::Int(source) => {
                        reader.contains(interval, source.lower())?
                            && reader.contains(interval, source.upper())?
                    }
                    _ => false,
                };
                let literal_inside = match term.as_literal() {
                    Some(literal) => reader.contains(interval, literal)?,
                    None => false,
                };
                let range = if inside || literal_inside {
                    Term::truth(true)
                } else {
                    term.within(
                        interval.lower(),
                        interval.upper(),
                        reader.bounds,
                        reader.storage,
                    )?
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all([defined, range], reader.bounds, reader.storage)?,
                })
            }
            NodeKind::Arithmetic(operator, _, _) => {
                let (left, left_defined) = sorted(next()?)?;
                let (right, right_defined) = sorted(next()?)?;
                let term = match operator {
                    Arithmetic::Add => left.plus(right, reader.bounds, reader.storage)?,
                    Arithmetic::Subtract => left.minus(right, reader.bounds, reader.storage)?,
                    Arithmetic::Multiply if reader.reads_exact_tuple() => {
                        Term::product(left, right, reader.bounds, reader.storage)?
                    }
                    Arithmetic::Multiply => left
                        .times(right, reader.bounds, reader.storage)?
                        .ok_or_else(|| reader.refuse(node, "nonlinear multiplication"))?,
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all(
                        [left_defined, right_defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Negate(_) => {
                let (term, defined) = sorted(next()?)?;
                Ok(Encoded {
                    sym: Sym::Int(term.negated(reader.bounds, reader.storage)?),
                    defined,
                })
            }
            NodeKind::Divide { domain, .. } => {
                let promote = |(term, defined)| -> Result<_, SmtEncodingRefusal> {
                    let term = if reader.reads_exact_tuple() {
                        term
                    } else {
                        Term::to_real(term, reader.bounds, reader.storage)?
                    };
                    Ok((term, defined))
                };
                let left = promote(sorted(next()?)?)?;
                let right = promote(sorted(next()?)?)?;
                reader.exact_binary(
                    ArithmeticOperator::Divide,
                    ExactDomain::Rational(domain),
                    left,
                    right,
                )
            }
            NodeKind::Rational {
                operator, domain, ..
            } => reader.exact_binary(
                *operator,
                ExactDomain::Rational(domain),
                sorted(next()?)?,
                sorted(next()?)?,
            ),
            NodeKind::Decimal {
                operator, target, ..
            } => reader.exact_binary(
                *operator,
                ExactDomain::Decimal(target),
                sorted(next()?)?,
                sorted(next()?)?,
            ),
            NodeKind::RationalNegate(_, domain) => {
                let (value, defined) = sorted(next()?)?;
                reader.exact_result(
                    ExactDomain::Rational(domain),
                    value.negated(reader.bounds, reader.storage)?,
                    defined,
                )
            }
            NodeKind::DecimalNegate(_, target) => {
                let (value, defined) = sorted(next()?)?;
                reader.exact_result(
                    ExactDomain::Decimal(target),
                    value.negated(reader.bounds, reader.storage)?,
                    defined,
                )
            }
            NodeKind::IntegerDivision { .. } => {
                let (dividend, dividend_defined) = sorted(next()?)?;
                let (divisor, divisor_defined) = sorted(next()?)?;
                let Some(divisor) = divisor.as_literal() else {
                    return Err(reader.refuse(node, "modulus by a non-literal"));
                };
                let divisor = reader.copy_integer(divisor)?;
                let nonzero = !divisor.is_zero();
                let term = if nonzero {
                    dividend.modulo(divisor, reader.bounds, reader.storage)?
                } else {
                    Term::int(0, reader.bounds, reader.storage)?
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all(
                        [dividend_defined, divisor_defined, Term::truth(nonzero)],
                        reader.bounds,
                        reader.storage,
                    )?,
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
                    sym: Sym::Bool(left.compare(
                        comparison,
                        right,
                        reader.bounds,
                        reader.storage,
                    )?),
                    defined: Term::all(
                        [left_defined, right_defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Equality(operator, ..) => {
                let mut left = next()?;
                let mut right = next()?;
                let same = match (&mut left.sym, &mut right.sym) {
                    (Sym::Bool(left), Sym::Bool(right)) | (Sym::Int(left), Sym::Int(right)) => {
                        left.take().equal(right.take())
                    }
                    (Sym::Exact(left_kind, left), Sym::Exact(right_kind, right))
                        if left_kind == right_kind =>
                    {
                        left.take().equal(right.take())
                    }
                    (Sym::Object(left), Sym::Object(right)) => Term::literal(left == right),
                    _ => return Err(reader.refuse(node, "equality of options or mixed sorts")),
                };
                let value = match operator {
                    EqualityOperator::Equal => same,
                    EqualityOperator::NotEqual => Term::not(same, reader.bounds, reader.storage)?,
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all(
                        [left.defined, right.defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Connective(connective, ..) => {
                let (left, left_defined) = sorted(next()?)?;
                let (right, right_defined) = sorted(next()?)?;
                // The right operand is skipped, so it need only be defined
                // where the left operand does not decide the connective.
                let (value, reached) = match connective {
                    Connective::And => (
                        Term::all([reader.copy(&left)?, right], reader.bounds, reader.storage)?,
                        left,
                    ),
                    Connective::Or => (
                        Term::any([reader.copy(&left)?, right], reader.bounds, reader.storage)?,
                        Term::not(left, reader.bounds, reader.storage)?,
                    ),
                    Connective::Implies => (
                        Term::any(
                            [
                                Term::not(reader.copy(&left)?, reader.bounds, reader.storage)?,
                                right,
                            ],
                            reader.bounds,
                            reader.storage,
                        )?,
                        left,
                    ),
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all(
                        [
                            left_defined,
                            reached.implies(right_defined, reader.bounds, reader.storage)?,
                        ],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Not(_) => {
                let (term, defined) = sorted(next()?)?;
                Ok(Encoded {
                    sym: Sym::Bool(Term::not(term, reader.bounds, reader.storage)?),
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
                    Sym::Structured(FieldSort::Option(_), terms) => Ok(Encoded {
                        sym: Sym::Bool(terms.value.take()),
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
                        defined: Term::all(
                            [encoded.defined, present.take()],
                            reader.bounds,
                            reader.storage,
                        )?,
                    }),
                    Sym::Structured(FieldSort::Option(inner), terms) => {
                        let Some(payload) = terms.parts.get_mut(0) else {
                            return Err(SmtEncodingRefusal::fault(
                                "an option term has one payload",
                            ));
                        };
                        let payload = std::mem::replace(
                            payload,
                            dummy_terms(inner, reader.bounds, reader.storage)?,
                        );
                        Ok(Encoded {
                            sym: reader.value_sym(node, inner, payload)?,
                            defined: Term::all(
                                [encoded.defined, terms.value.take()],
                                reader.bounds,
                                reader.storage,
                            )?,
                        })
                    }
                    Sym::Structured(FieldSort::Slot(inner), terms) => {
                        let present = terms.present.as_mut().ok_or_else(|| {
                            SmtEncodingRefusal::fault("an optional slot term has a presence bit")
                        })?;
                        let payload = terms.parts.get_mut(0).ok_or_else(|| {
                            SmtEncodingRefusal::fault("an optional slot term has one payload")
                        })?;
                        let payload = std::mem::replace(
                            payload,
                            dummy_terms(inner, reader.bounds, reader.storage)?,
                        );
                        Ok(Encoded {
                            sym: reader.value_sym(node, inner, payload)?,
                            defined: Term::all(
                                [encoded.defined, present.take()],
                                reader.bounds,
                                reader.storage,
                            )?,
                        })
                    }
                    _ => Err(reader.refuse(node, "value of a non-option")),
                }
            }
            NodeKind::OptionSome(_) => {
                let mut encoded = next()?;
                let types = reader.type_environment().ok_or_else(|| {
                    reader.refuse(
                        node,
                        "option construction without the checked type environment",
                    )
                })?;
                let Some(FieldSort::Option(inner)) =
                    exact_sort_of(node.value_type(), types, reader.bounds, reader.storage)?
                else {
                    return Err(reader.refuse(node, "option construction has an option type"));
                };
                let terms = reader.terms_from_sym(node, &inner, encoded.sym.take())?;
                let payload = reader.value_sym(node, &inner, terms)?;
                Ok(Encoded {
                    sym: Sym::Option {
                        present: Term::truth(true),
                        value: Box::new(payload),
                    },
                    defined: encoded.defined,
                })
            }
            NodeKind::Pre(_) => next(),
            NodeKind::Attribute {
                field, optional, ..
            } => reader.attribute(node, &field.name, *optional, next()?),
            NodeKind::Field { field, .. } => reader.project(node, next()?, 0, Some(field.name())),
            NodeKind::TupleProject { position, .. } => {
                reader.project(node, next()?, *position, None)
            }
            _ => Err(SmtEncodingRefusal::fault(
                "only a construct entry opened is exited",
            )),
        }
    }
}

fn sym_select(
    condition: &Term,
    left: &mut Sym,
    right: &mut Sym,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Sym>, Stop> {
    Ok(Some(match (left, right) {
        (Sym::Bool(left), Sym::Bool(right)) => Sym::Bool(condition.clone().select(
            left.take(),
            right.take(),
            bounds,
            storage,
        )?),
        (Sym::Int(left), Sym::Int(right)) => Sym::Int(condition.clone().select(
            left.take(),
            right.take(),
            bounds,
            storage,
        )?),
        (Sym::Exact(left_kind, left), Sym::Exact(right_kind, right)) if left_kind == right_kind => {
            Sym::Exact(
                *left_kind,
                condition
                    .clone()
                    .select(left.take(), right.take(), bounds, storage)?,
            )
        }
        (Sym::Structured(left_sort, left), Sym::Structured(right_sort, right))
            if left_sort == right_sort =>
        {
            Sym::Structured(
                left_sort.clone(),
                field_terms_select(condition, left_sort, left, right, bounds, storage)?,
            )
        }
        (
            Sym::Option {
                present: left_present,
                value: left_value,
            },
            Sym::Option {
                present: right_present,
                value: right_value,
            },
        ) => {
            let Some(value) = sym_select(condition, left_value, right_value, bounds, storage)?
            else {
                return Ok(None);
            };
            Sym::Option {
                present: condition.clone().select(
                    left_present.take(),
                    right_present.take(),
                    bounds,
                    storage,
                )?,
                value: Box::new(value),
            }
        }
        _ => return Ok(None),
    }))
}

fn field_terms_select(
    condition: &Term,
    sort: &FieldSort,
    when_true: &FieldTerms,
    when_false: &FieldTerms,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<FieldTerms, Stop> {
    let select = |left: &Term, right: &Term| {
        condition
            .clone()
            .select(left.clone(), right.clone(), bounds, storage)
    };
    Ok(FieldTerms {
        value: select(&when_true.value, &when_false.value)?,
        present: when_true
            .present
            .as_ref()
            .zip(when_false.present.as_ref())
            .map(|(left, right)| select(left, right))
            .transpose()?,
        representation: when_true
            .representation
            .as_ref()
            .zip(when_false.representation.as_ref())
            .map(|(left, right)| select(left, right))
            .transpose()?,
        parts: when_true
            .parts
            .iter()
            .zip(&when_false.parts)
            .enumerate()
            .map(|(index, (left, right))| {
                let child_sort = match sort {
                    FieldSort::Product(fields) => &fields[index].1,
                    FieldSort::Union(arms) => {
                        let mut offset = 0;
                        let mut found = None;
                        for (_, fields) in arms {
                            if index < offset + fields.len() {
                                found = fields.get(index - offset);
                                break;
                            }
                            offset += fields.len();
                        }
                        found.expect("union payload indices come from the same sort")
                    }
                    FieldSort::Collection { element, .. } => element,
                    FieldSort::Map { key, value, .. } => {
                        if index % 2 == 0 {
                            key
                        } else {
                            value
                        }
                    }
                    FieldSort::Text { .. } => {
                        return Ok(FieldTerms {
                            value: select(&left.value, &right.value)?,
                            present: None,
                            representation: None,
                            parts: Vec::new(),
                        });
                    }
                    FieldSort::Option(inner) | FieldSort::Slot(inner) => inner,
                    FieldSort::Bool | FieldSort::Int(_) | FieldSort::Exact(_) => {
                        return Ok(FieldTerms {
                            value: select(&left.value, &right.value)?,
                            present: None,
                            representation: None,
                            parts: Vec::new(),
                        });
                    }
                };
                field_terms_select(condition, child_sort, left, right, bounds, storage)
            })
            .collect::<Result<Vec<_>, _>>()?,
    })
}

/// The term of an operand whose sort was checked when it was read, and its
/// definedness.
fn sorted(mut encoded: Encoded) -> Result<(Term, Term), SmtEncodingRefusal> {
    match &mut encoded.sym {
        Sym::Bool(term) | Sym::Int(term) | Sym::Exact(_, term) => {
            Ok((term.take(), encoded.defined))
        }
        Sym::Option { .. } | Sym::Object(_) | Sym::String(_) | Sym::Structured(_, _) => Err(
            SmtEncodingRefusal::fault("an operand's sort is checked when it is read"),
        ),
    }
}

fn sym_equal(
    left: &Sym,
    right: &Sym,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Term>, Stop> {
    let (mut left, mut right) = (left, right);
    let mut conditions = Vec::new();
    let mut active = Term::truth(true);
    loop {
        match (left, right) {
            (
                Sym::Option {
                    present: a,
                    value: av,
                },
                Sym::Option {
                    present: b,
                    value: bv,
                },
            ) => {
                conditions.push(active.clone().implies(
                    a.clone().equal(b.clone(), bounds, storage)?,
                    bounds,
                    storage,
                )?);
                active = Term::all([active, a.clone()], bounds, storage)?;
                left = av;
                right = bv;
            }
            (Sym::Bool(left), Sym::Bool(right)) | (Sym::Int(left), Sym::Int(right)) => {
                conditions.push(active.implies(
                    left.clone().equal(right.clone(), bounds, storage)?,
                    bounds,
                    storage,
                )?);
                return Term::all(conditions, bounds, storage).map(Some);
            }
            (Sym::Exact(left_kind, left), Sym::Exact(right_kind, right))
                if left_kind == right_kind =>
            {
                conditions.push(active.implies(
                    left.clone().equal(right.clone(), bounds, storage)?,
                    bounds,
                    storage,
                )?);
                return Term::all(conditions, bounds, storage).map(Some);
            }
            (Sym::Object(left), Sym::Object(right)) => {
                conditions.push(active.implies(Term::literal(left == right), bounds, storage)?);
                return Term::all(conditions, bounds, storage).map(Some);
            }
            (Sym::String(left), Sym::String(right)) => {
                conditions.push(active.implies(Term::literal(left == right), bounds, storage)?);
                return Term::all(conditions, bounds, storage).map(Some);
            }
            (Sym::Structured(left_sort, left), Sym::Structured(right_sort, right))
                if left_sort == right_sort =>
            {
                conditions.push(active.implies(
                    field_terms_equal(left_sort, left, right, bounds, storage)?,
                    bounds,
                    storage,
                )?);
                return Term::all(conditions, bounds, storage).map(Some);
            }
            _ => return Ok(None),
        }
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
        NodeKind::StepRead { .. } => "protocol step identity read",
        NodeKind::StepIdentityProject { .. } => "step identity projection",
        NodeKind::History { .. } => "history field",
        _ => "expression",
    }
}

#[cfg(test)]
mod tests {
    use super::{sym_equal, Encoded, Reader, Sym, Views};
    use crate::simulation::model::SymbolicSubject;
    use crate::smt::layout::{StateCopy, StateLayout, StateRef};
    use crate::smt::script::{Comparison, Term};
    use crate::smt::SmtEncodingRefusal;
    use filament_checked::model::observation::Observation;
    use filament_checked::node::NodeId;
    use filament_checked::node::{
        Arithmetic, CheckedLiteral, Connective, IntegerDivisionOperator, NodeKind, OrderedKind,
    };
    use filament_checked::CheckedNode;
    use filament_exact::{Integer, IntegerInterval, OrderingOperator, ValueType};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::declaration::EqualityOperator;
    use fsl_forms::{BinaryOperator, Expression};
    use fsl_package_base::CheckedPackage;
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const SMALL_STACK: usize = 512 * 1024;

    /// The recursive reading this module's fold replaced, kept as the
    /// oracle: the same arms in the same order, without the old nesting cap.
    fn recursive(
        reader: &mut Reader<'_, '_>,
        node: CheckedNode<'_>,
    ) -> Result<Encoded, SmtEncodingRefusal> {
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => reader.literal(node, value),
            NodeKind::Local(slot) => reader
                .slot(*slot)?
                .map(Encoded::total)
                .ok_or_else(|| reader.refuse(node, "binding with no value")),
            NodeKind::Let {
                slot, value, body, ..
            } => {
                let bound = recursive(reader, node.at(*value))?;
                if reader.slots.len() <= *slot {
                    reader.slots.resize_with(*slot + 1, || None);
                }
                let copied = bound.sym.checked_copy(reader.bounds, reader.storage)?;
                let previous = reader.slots[*slot].replace(copied);
                let inner = recursive(reader, node.at(*body));
                reader.slots[*slot] = previous;
                let inner = inner?;
                Ok(Encoded {
                    sym: inner.sym,
                    defined: Term::all(
                        [bound.defined, inner.defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => {
                let (test, test_defined) = boolean(reader, node, *condition)?;
                let mut taken = recursive(reader, node.at(*then))?;
                let mut other = recursive(reader, node.at(*otherwise))?;
                let defined = Term::all(
                    [
                        test_defined,
                        reader.copy(&test)?.select(
                            taken.defined,
                            other.defined,
                            reader.bounds,
                            reader.storage,
                        )?,
                    ],
                    reader.bounds,
                    reader.storage,
                )?;
                let sym = match (&mut taken.sym, &mut other.sym) {
                    (Sym::Bool(left), Sym::Bool(right)) => Sym::Bool(test.select(
                        left.take(),
                        right.take(),
                        reader.bounds,
                        reader.storage,
                    )?),
                    (Sym::Int(left), Sym::Int(right)) => Sym::Int(test.select(
                        left.take(),
                        right.take(),
                        reader.bounds,
                        reader.storage,
                    )?),
                    _ => return Err(reader.refuse(node, "conditional of options or objects")),
                };
                Ok(Encoded { sym, defined })
            }
            NodeKind::Coerce(operand, interval) => {
                let (term, defined) = integer(reader, node, *operand)?;
                let inside = match node.at(*operand).value_type() {
                    ValueType::Int(source) => {
                        reader.contains(interval, source.lower())?
                            && reader.contains(interval, source.upper())?
                    }
                    _ => false,
                };
                let literal_inside = match term.as_literal() {
                    Some(literal) => reader.contains(interval, literal)?,
                    None => false,
                };
                let range = if inside || literal_inside {
                    Term::truth(true)
                } else {
                    term.within(
                        interval.lower(),
                        interval.upper(),
                        reader.bounds,
                        reader.storage,
                    )?
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all([defined, range], reader.bounds, reader.storage)?,
                })
            }
            NodeKind::Arithmetic(operator, left, right) => {
                let (left, left_defined) = integer(reader, node, *left)?;
                let (right, right_defined) = integer(reader, node, *right)?;
                let term = match operator {
                    Arithmetic::Add => left.plus(right, reader.bounds, reader.storage)?,
                    Arithmetic::Subtract => left.minus(right, reader.bounds, reader.storage)?,
                    Arithmetic::Multiply => left
                        .times(right, reader.bounds, reader.storage)?
                        .ok_or_else(|| reader.refuse(node, "nonlinear multiplication"))?,
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all(
                        [left_defined, right_defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Negate(operand) => {
                let (term, defined) = integer(reader, node, *operand)?;
                Ok(Encoded {
                    sym: Sym::Int(term.negated(reader.bounds, reader.storage)?),
                    defined,
                })
            }
            NodeKind::IntegerDivision {
                operator: IntegerDivisionOperator::Mod,
                left,
                right,
                ..
            } => {
                let (dividend, dividend_defined) = integer(reader, node, *left)?;
                let (divisor, divisor_defined) = integer(reader, node, *right)?;
                let Some(divisor) = divisor.as_literal() else {
                    return Err(reader.refuse(node, "modulus by a non-literal"));
                };
                let divisor = reader.copy_integer(divisor)?;
                let nonzero = !divisor.is_zero();
                let term = if nonzero {
                    dividend.modulo(divisor, reader.bounds, reader.storage)?
                } else {
                    Term::int(0, reader.bounds, reader.storage)?
                };
                Ok(Encoded {
                    sym: Sym::Int(term),
                    defined: Term::all(
                        [dividend_defined, divisor_defined, Term::truth(nonzero)],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Order(operator, kind, left, right) => {
                if !matches!(kind, OrderedKind::Integers | OrderedKind::Enums) {
                    return Err(reader.refuse(node, "ordering of non-integers"));
                }
                let (left, left_defined) = integer(reader, node, *left)?;
                let (right, right_defined) = integer(reader, node, *right)?;
                let comparison = match operator {
                    OrderingOperator::Less => Comparison::Less,
                    OrderingOperator::LessOrEqual => Comparison::LessOrEqual,
                    OrderingOperator::Greater => Comparison::Greater,
                    OrderingOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
                };
                Ok(Encoded {
                    sym: Sym::Bool(left.compare(
                        comparison,
                        right,
                        reader.bounds,
                        reader.storage,
                    )?),
                    defined: Term::all(
                        [left_defined, right_defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Equality(operator, _, left, right) => {
                let left = recursive(reader, node.at(*left))?;
                let right = recursive(reader, node.at(*right))?;
                let same = sym_equal(&left.sym, &right.sym, reader.bounds, reader.storage)?
                    .ok_or_else(|| reader.refuse(node, "equality of mixed sorts"))?;
                let value = match operator {
                    EqualityOperator::Equal => same,
                    EqualityOperator::NotEqual => Term::not(same, reader.bounds, reader.storage)?,
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all(
                        [left.defined, right.defined],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::IeeeNumericEquality(_, _) => Err(reader.refuse(
                node,
                "IEEE numeric equality is not in the scalar SMT subset",
            )),
            NodeKind::IeeeTotalOrder(..) | NodeKind::IeeeBitIdentical(..) => Err(reader.refuse(
                node,
                "IEEE total order and bit identity are not in the scalar SMT subset",
            )),
            NodeKind::Connective(connective, _, left, right) => {
                let (left, left_defined) = boolean(reader, node, *left)?;
                let (right, right_defined) = boolean(reader, node, *right)?;
                let (value, reached) = match connective {
                    Connective::And => (
                        Term::all([reader.copy(&left)?, right], reader.bounds, reader.storage)?,
                        left,
                    ),
                    Connective::Or => (
                        Term::any([reader.copy(&left)?, right], reader.bounds, reader.storage)?,
                        Term::not(left, reader.bounds, reader.storage)?,
                    ),
                    Connective::Implies => (
                        Term::any(
                            [
                                Term::not(reader.copy(&left)?, reader.bounds, reader.storage)?,
                                right,
                            ],
                            reader.bounds,
                            reader.storage,
                        )?,
                        left,
                    ),
                };
                Ok(Encoded {
                    sym: Sym::Bool(value),
                    defined: Term::all(
                        [
                            left_defined,
                            reached.implies(right_defined, reader.bounds, reader.storage)?,
                        ],
                        reader.bounds,
                        reader.storage,
                    )?,
                })
            }
            NodeKind::Not(operand) => {
                let (term, defined) = boolean(reader, node, *operand)?;
                Ok(Encoded {
                    sym: Sym::Bool(Term::not(term, reader.bounds, reader.storage)?),
                    defined,
                })
            }
            NodeKind::Present(operand) => {
                let mut encoded = recursive(reader, node.at(*operand))?;
                match &mut encoded.sym {
                    Sym::Option { present, .. } => Ok(Encoded {
                        sym: Sym::Bool(present.take()),
                        defined: encoded.defined,
                    }),
                    _ => Err(reader.refuse(node, "presence of a non-option")),
                }
            }
            NodeKind::Value(operand) => {
                let mut encoded = recursive(reader, node.at(*operand))?;
                match &mut encoded.sym {
                    Sym::Option { present, value } => Ok(Encoded {
                        sym: value.take(),
                        defined: Term::all(
                            [encoded.defined, present.take()],
                            reader.bounds,
                            reader.storage,
                        )?,
                    }),
                    _ => Err(reader.refuse(node, "value of a non-option")),
                }
            }
            NodeKind::Pre(operand) => recursive(reader, node.at(*operand)),
            NodeKind::Attribute {
                reference,
                field,
                optional,
                ..
            } => {
                let holder = recursive(reader, node.at(*reference))?;
                reader.attribute(node, &field.name, *optional, holder)
            }
            other => Err(reader.refuse(node, super::form_name(other))),
        }
    }

    fn integer(
        reader: &mut Reader<'_, '_>,
        parent: CheckedNode<'_>,
        id: NodeId,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let mut encoded = recursive(reader, parent.at(id))?;
        match &mut encoded.sym {
            Sym::Int(term) => Ok((term.take(), encoded.defined)),
            _ => Err(reader.refuse(parent.at(id), "non-integer operand")),
        }
    }

    fn boolean(
        reader: &mut Reader<'_, '_>,
        parent: CheckedNode<'_>,
        id: NodeId,
    ) -> Result<(Term, Term), SmtEncodingRefusal> {
        let mut encoded = recursive(reader, parent.at(id))?;
        match &mut encoded.sym {
            Sym::Bool(term) => Ok((term.take(), encoded.defined)),
            _ => Err(reader.refuse(parent.at(id), "non-Boolean operand")),
        }
    }

    /// A checked package with no model, to check standalone expressions in.
    fn package() -> CheckedPackage {
        let text = "language \"ix:native\" edition \"1-draft\";\n\
                    profile v = \"filament.value.complete/v1\";\n\
                    function Noop using v(): Boolean pure { true }\n";
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", "smt-expression"),
            "smt-expression.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        let (bounds, storage) = crate::test_support::context();
        CheckedPackage::link(
            PackageDeclarations::assemble(
                parsed.source().reference().clone(),
                "smt-expression".to_owned(),
                unit,
                Vec::new(),
                Vec::new(),
                &bounds,
                &storage,
            )
            .expect("assembly")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
        )
    }

    fn level() -> ValueType {
        let (bounds, storage) = crate::test_support::context();
        ValueType::Int(crate::test_support::built(IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(3_i64),
            &bounds,
            &storage,
        )))
    }

    /// The parameters every generated expression reads, in slot order.
    fn parameters() -> Vec<(String, ValueType)> {
        vec![
            ("a".to_owned(), ValueType::Boolean),
            ("b".to_owned(), ValueType::Boolean),
            ("n".to_owned(), level()),
            ("m".to_owned(), level()),
            ("o".to_owned(), {
                let (bounds, storage) = crate::test_support::context();
                crate::test_support::built(ValueType::option(level(), &bounds, &storage))
            }),
        ]
    }

    /// The parameters' symbols, in slot order.
    fn slots() -> Vec<Option<Sym>> {
        let (bounds, storage) = crate::test_support::context();
        let constant = |name| Term::constant(name, &bounds, &storage).expect("symbol fits");
        vec![
            Some(Sym::Bool(constant("a"))),
            Some(Sym::Bool(constant("b"))),
            Some(Sym::Int(constant("n"))),
            Some(Sym::Int(constant("m"))),
            Some(Sym::Option {
                present: constant("o.present"),
                value: Box::new(Sym::Int(constant("o.value"))),
            }),
        ]
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    fn name(text: &str) -> Expression {
        Expression::name(text.to_owned())
    }

    fn binary(operator: BinaryOperator, left: Expression, right: Expression) -> Expression {
        Expression::binary(operator, left, right)
    }

    /// A random integer expression of at most `depth` levels over the
    /// parameters and the integer names `bound` in scope. Some shapes are
    /// outside the encoded fragment on purpose.
    fn int(rng: &mut Rng, depth: usize, bound: &mut Vec<String>) -> Expression {
        if depth == 0 || rng.below(5) == 0 {
            return match rng.below(5) {
                0 => name("n"),
                1 => name("m"),
                2 => Expression::if_then_else(
                    Expression::present(name("o")),
                    Expression::value(name("o")),
                    Expression::integer(0_i64),
                ),
                3 if !bound.is_empty() => {
                    let at = usize::try_from(rng.below(u64::try_from(bound.len()).unwrap_or(1)))
                        .unwrap_or(0);
                    name(&bound[at])
                }
                _ => Expression::integer(rng.below(4)),
            };
        }
        let depth = depth - 1;
        match rng.below(10) {
            0 => binary(
                BinaryOperator::Add,
                int(rng, depth, bound),
                int(rng, depth, bound),
            ),
            1 => binary(
                BinaryOperator::Subtract,
                int(rng, depth, bound),
                int(rng, depth, bound),
            ),
            2 => {
                let left = int(rng, depth, bound);
                binary(BinaryOperator::Multiply, left, int(rng, depth, bound))
            }
            3 => Expression::negate(int(rng, depth, bound)),
            4 => {
                let left = int(rng, depth, bound);
                let right = if rng.below(2) == 0 {
                    Expression::integer(1 + rng.below(3))
                } else {
                    int(rng, depth, bound)
                };
                binary(BinaryOperator::IntegerMod, left, right)
            }
            5 => {
                let condition = boolean_expression(rng, depth, bound);
                let then = int(rng, depth, bound);
                Expression::if_then_else(condition, then, int(rng, depth, bound))
            }
            6 => {
                let value = int(rng, depth, bound);
                let binder = format!("i{}", bound.len());
                bound.push(binder.clone());
                let body = int(rng, depth, bound);
                bound.pop();
                Expression::let_in(binder, value, body)
            }
            7 => binary(
                BinaryOperator::IntegerDiv,
                int(rng, depth, bound),
                Expression::integer(2_i64),
            ),
            _ => binary(
                BinaryOperator::Add,
                int(rng, depth, bound),
                Expression::integer(1_i64),
            ),
        }
    }

    /// A random Boolean expression, as [`int`].
    fn boolean_expression(rng: &mut Rng, depth: usize, bound: &mut Vec<String>) -> Expression {
        if depth == 0 || rng.below(5) == 0 {
            return match rng.below(4) {
                0 => name("a"),
                1 => name("b"),
                2 => Expression::present(name("o")),
                _ => Expression::boolean(rng.below(2) == 0),
            };
        }
        let depth = depth - 1;
        let pick = rng.below(12);
        match pick {
            0..=2 => {
                let operator = [
                    BinaryOperator::And,
                    BinaryOperator::Or,
                    BinaryOperator::Implies,
                ][usize::try_from(pick).unwrap_or(0)];
                let left = boolean_expression(rng, depth, bound);
                binary(operator, left, boolean_expression(rng, depth, bound))
            }
            3 => Expression::logical_not(boolean_expression(rng, depth, bound)),
            4 | 5 => {
                let operator = [
                    BinaryOperator::Less,
                    BinaryOperator::LessOrEqual,
                    BinaryOperator::Greater,
                    BinaryOperator::GreaterOrEqual,
                    BinaryOperator::Equal,
                    BinaryOperator::NotEqual,
                ][usize::try_from(rng.below(6)).unwrap_or(0)];
                let left = int(rng, depth, bound);
                binary(operator, left, int(rng, depth, bound))
            }
            6 => {
                let left = boolean_expression(rng, depth, bound);
                binary(
                    BinaryOperator::Equal,
                    left,
                    boolean_expression(rng, depth, bound),
                )
            }
            7 => binary(BinaryOperator::Equal, name("o"), name("o")),
            8 => {
                let condition = boolean_expression(rng, depth, bound);
                let then = boolean_expression(rng, depth, bound);
                Expression::if_then_else(condition, then, boolean_expression(rng, depth, bound))
            }
            9 => {
                let value = int(rng, depth, bound);
                let binder = format!("i{}", bound.len());
                bound.push(binder.clone());
                let body = boolean_expression(rng, depth, bound);
                bound.pop();
                Expression::let_in(binder, value, body)
            }
            10 => Expression::present(Expression::if_then_else(
                boolean_expression(rng, depth, bound),
                name("o"),
                name("o"),
            )),
            _ => binary(
                BinaryOperator::Less,
                Expression::decimal(rng.below(9).into(), 1),
                Expression::decimal(rng.below(9).into(), 1),
            ),
        }
    }

    /// Read `root` with a fresh reader through `read`, and give back the
    /// result and the reader's slots afterwards, both as `Debug` text.
    fn read_with(
        package: &CheckedPackage,
        root: CheckedNode<'_>,
        slots: Vec<Option<Sym>>,
        read: impl FnOnce(&mut Reader<'_, '_>, CheckedNode<'_>) -> Result<Encoded, SmtEncodingRefusal>,
    ) -> (String, String) {
        let subject = SymbolicSubject {
            objects: Vec::new(),
            initial: Vec::new(),
            types: package.checked().scope().types(),
            package,
        };
        let (bounds, storage) = crate::test_support::context();
        let layout =
            StateLayout::of(&subject, &bounds, &storage).expect("an empty universe has a layout");
        let views = Views::of(StateRef::Copy(StateCopy::at(0)));
        let mut reader = Reader::new(
            &layout,
            &subject,
            "C",
            Observation::Current,
            Vec::new(),
            &views,
            slots,
            (&bounds, &storage),
        );
        let result = read(&mut reader, root);
        (format!("{result:?}"), format!("{:?}", reader.slots))
    }

    /// FR-315 / ADR-030 D-1.1: on 4,000 random expressions of up to 7 levels
    /// (lets, conditionals, arithmetic, comparisons, options, and constructs
    /// outside the fragment), the fold reads exactly what the recursive
    /// reading did: the same terms, the same first refusal at the same node,
    /// and the same slots afterwards, refusal or not.
    #[trace("FR-315-AC-1", "TC-902")]
    #[test]
    fn the_fold_reads_as_the_recursive_reading_did() {
        let package = package();
        let _graph = package.checked();
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let (mut compared, mut refused, mut unbound, mut restored) = (0, 0, 0, 0);
        for round in 0..4000 {
            let depth = 1 + round % 7;
            let expression = if rng.below(2) == 0 {
                boolean_expression(&mut rng, depth, &mut Vec::new())
            } else {
                int(&mut rng, depth, &mut Vec::new())
            };
            let Ok(checked) = package.checker_record().check_expression(
                parameters(),
                &expression,
                None,
                CheckMode::Linked,
                CheckingLimits::default(),
            ) else {
                continue;
            };
            // A third of the rounds read `m` with no value, so a local
            // that reads it is refused; a third start with values in the
            // slots past the parameters, so each `let` there restores the
            // value it shadowed.
            let mut held = slots();
            match round % 3 {
                1 => held[3] = None,
                2 => {
                    let (bounds, storage) = crate::test_support::context();
                    held.extend((0..4).map(|at| {
                        Some(Sym::Int(
                            Term::constant(format!("h{at}"), &bounds, &storage)
                                .expect("symbol fits"),
                        ))
                    }));
                }
                _ => {}
            }
            let root = checked.term().body().root();
            let (bounds, storage) = crate::test_support::context();
            let copied = held
                .iter()
                .map(|slot| {
                    slot.as_ref()
                        .map(|sym| sym.checked_copy(&bounds, &storage).expect("copies"))
                })
                .collect();
            let expected = read_with(&package, root, copied, recursive);
            let actual = read_with(&package, root, held, |reader, root| reader.value(root));
            assert_eq!(actual, expected, "{expression:?}");
            compared += 1;
            unbound += usize::from(round % 3 == 1 && expected.0.contains("binding with no value"));
            // A `let` binds slot 5 first, which held `h0`; reading it again
            // afterwards shows the restore.
            restored += usize::from(
                round % 3 == 2
                    && format!("{expression:?}").contains("Let")
                    && expected.1.contains("h0"),
            );
            refused += usize::from(expected.0.starts_with("Err"));
        }
        assert!(
            compared > 1000,
            "the checker admits most generated expressions: {compared}"
        );
        assert!(refused > 100, "the generator reaches refusals: {refused}");
        assert!(
            compared - refused > 500,
            "the generator reaches readings: {compared}"
        );
        assert!(unbound > 50, "locals read with no value: {unbound}");
        assert!(restored > 100, "shadowed slots restored: {restored}");
    }

    /// `n` under `levels` nested `-( … )` and `+ 1`, alternately.
    fn chain(levels: usize) -> Expression {
        let mut body = name("n");
        for level in 0..levels {
            body = if level % 2 == 0 {
                Expression::negate(body)
            } else {
                binary(BinaryOperator::Add, body, Expression::integer(1_i64))
            };
        }
        binary(
            BinaryOperator::LessOrEqual,
            body,
            Expression::integer(1_i64),
        )
    }

    /// The old reading refused any expression nested past 256 levels; a
    /// 300-level chain now reads as the recursive reading reads it without
    /// that cap (on a stack large enough for the recursion).
    #[trace("FR-315-AC-1", "TC-902")]
    #[test]
    fn a_chain_past_the_old_cap_reads_as_the_uncapped_recursion() {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let package = package();
                let checked = package
                    .checker_record()
                    .check_expression(
                        parameters(),
                        &chain(300),
                        None,
                        CheckMode::Linked,
                        CheckingLimits::default(),
                    )
                    .expect("the chain checks");
                let root = checked.term().body().root();
                let expected = read_with(&package, root, slots(), recursive);
                assert!(expected.0.starts_with("Ok"), "{}", expected.0);
                assert_eq!(
                    read_with(&package, root, slots(), |reader, root| reader.value(root)),
                    expected
                );
            })
            .expect("the thread starts")
            .join()
            .expect("the readings complete");
    }

    /// ADR-030 D-1.1: a 100,000-level chain reads on a 512 KiB stack, with
    /// no nesting refusal, into a term that prints, clones, compares and
    /// drops there too.
    #[trace("FR-315-AC-1", "TC-902")]
    #[test]
    fn a_deep_chain_reads_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| {
                let package = package();
                let limits = CheckingLimits::default()
                    .with_nodes(u64::try_from(8 * DEPTH).unwrap_or(u64::MAX));
                let checked = package
                    .checker_record()
                    .check_expression(parameters(), &chain(DEPTH), None, CheckMode::Linked, limits)
                    .expect("the chain checks");
                let root = checked.term().body().root();
                let (text, _) = read_with(&package, root, slots(), |reader, root| {
                    let encoded = reader.value(root)?;
                    let Sym::Bool(term) = &encoded.sym else {
                        panic!("a comparison reads as a Boolean");
                    };
                    let (bounds, storage) = (reader.bounds, reader.storage);
                    let printed = term.text(bounds, storage)?;
                    assert!(printed.len() > DEPTH, "the printing holds every level");
                    let copy = term.checked_copy(bounds, storage)?;
                    assert_eq!(&copy, term);
                    assert_eq!(copy.text(bounds, storage)?, printed);
                    Ok(encoded)
                });
                assert!(text.starts_with("Ok"), "the chain reads");
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }

    /// An option chain `levels` deep over the integer `x`, built in a loop.
    fn options(levels: usize) -> Sym {
        let (bounds, storage) = crate::test_support::context();
        let mut sym = Sym::Int(Term::constant("x", &bounds, &storage).expect("symbol fits"));
        for level in 0..levels {
            sym = Sym::Option {
                present: Term::constant(format!("p{level}"), &bounds, &storage)
                    .expect("symbol fits"),
                value: Box::new(sym),
            };
        }
        sym
    }

    /// FR-356-AC-8: a 1,000,000-deep option chain drops on a 512 KiB stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_deep_option_chain_drops_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| drop(options(1_000_000)))
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }

    /// A 100,000-deep option chain copies and formats on a 512 KiB stack,
    /// and both write what a derived `Clone` and `Debug` write.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_option_chain_clones_and_formats_on_a_small_stack() {
        assert_eq!(
            format!("{:?}", options(2)),
            "Option { present: Const(\"p1\"), value: Option { present: Const(\"p0\"), \
             value: Int(Const(\"x\")) } }"
        );
        #[allow(
            dead_code,
            reason = "the fields are read only through the derived Debug"
        )]
        #[derive(Debug)]
        enum Derived {
            Bool(Term),
            Int(Term),
            String(String),
            Exact(super::ExactKind, Term),
            Option {
                present: Term,
                value: Box<Derived>,
            },
            Object(usize),
            Structured {
                sort: super::FieldSort,
                terms: super::FieldTerms,
            },
        }
        fn derived(sym: &Sym) -> Derived {
            let (bounds, storage) = crate::test_support::context();
            let copy = |term: &Term| term.checked_copy(&bounds, &storage).expect("copies");
            match sym {
                Sym::Bool(term) => Derived::Bool(copy(term)),
                Sym::Int(term) => Derived::Int(copy(term)),
                Sym::String(value) => Derived::String(value.clone()),
                Sym::Exact(kind, term) => Derived::Exact(*kind, copy(term)),
                Sym::Option { present, value } => Derived::Option {
                    present: copy(present),
                    value: Box::new(derived(value)),
                },
                Sym::Object(index) => Derived::Object(*index),
                Sym::Structured(sort, terms) => Derived::Structured {
                    sort: sort.clone(),
                    terms: terms.checked_copy(&bounds, &storage).expect("copies"),
                },
            }
        }
        for sym in [
            options(0),
            options(3),
            Sym::Object(255),
            Sym::Bool({
                let (bounds, storage) = crate::test_support::context();
                Term::int(300, &bounds, &storage).expect("integer fits")
            }),
            Sym::Exact(super::ExactKind::Decimal, {
                let (bounds, storage) = crate::test_support::context();
                Term::real(Integer::one(), &bounds, &storage).expect("real fits")
            }),
            Sym::Structured(
                super::FieldSort::Product(Vec::new()),
                super::FieldTerms {
                    value: Term::truth(true),
                    present: None,
                    representation: None,
                    parts: Vec::new(),
                },
            ),
        ] {
            let mirror = derived(&sym);
            assert_eq!(format!("{sym:?}"), format!("{mirror:?}"));
            assert_eq!(format!("{sym:#?}"), format!("{mirror:#?}"));
            assert_eq!(format!("{sym:x?}"), format!("{mirror:x?}"));
        }
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(|| {
                let (bounds, storage) = crate::test_support::context();
                let chain = options(DEPTH);
                let shown = format!("{chain:?}");
                let copy = chain.checked_copy(&bounds, &storage).expect("copies");
                assert_eq!(format!("{copy:?}"), shown);
                assert_eq!(shown.matches("Option {").count(), DEPTH);
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }
}
