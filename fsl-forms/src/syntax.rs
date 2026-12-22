// SPDX-License-Identifier: AGPL-3.0-or-later
//! The S2 parsed value-expression and declaration forms (ADR-011 §6.2
//! module map, layer-2 `forms`), as typed trees over source names. An
//! expression is an arena of nodes, each naming its children by id
//! (ADR-030 D-4.2).
//!
//! Names are unresolved source spellings: a parameter, `let` or binder name,
//! a qualified enum member `E::m`, or a qualified call target. A location in
//! a refusal is the path of child indices from the declaration root, each
//! index numbered as [`ExprNode::children`] lists the children.

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::fmt;
use std::marker::PhantomData;
use std::ops::ControlFlow;

use filament_exact::{Bounds, CollectionKind, Integer, Stop, StorageBudget};
pub(super) use filament_semantic_value::absence::AbsenceMode;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::protocol::ProtocolNodeKind;
use filament_semantic_value::temporal::{StateClauseKind, TemporalNodeId, TemporalOperator};
use fsl_foundation::{SignificantContent, Span, Spanned};
use ix_trace_rs::implements;

use super::protocol_control::{
    AwaitForm, ChannelForm, ParallelForm, ProtocolMemberForm, RepeatForm,
};
use super::spans::{DeclarationSpans, ExpressionSpans, SpansMismatch};

/// An integer literal exactly as the source value, held as the kernel's
/// canonical decimal spelling: an optional `-`, no leading zeros, and `0` for
/// zero. Two literals are equal exactly when they are the same number. The
/// tree stays cloneable and the kernel integer is built only where a consumer
/// supplies the bounds it is built under.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct IntegerLiteral(String);

impl IntegerLiteral {
    /// The literal written as `spelling`: an optional sign, then decimal
    /// digits. `None` for any other spelling.
    pub fn parse(spelling: &str) -> Option<Self> {
        let (negative, digits) = match spelling.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, spelling.strip_prefix('+').unwrap_or(spelling)),
        };
        if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
            return None;
        }
        let digits = digits.trim_start_matches('0');
        Some(Self(match (digits.is_empty(), negative) {
            (true, _) => "0".to_owned(),
            (false, true) => format!("-{digits}"),
            (false, false) => digits.to_owned(),
        }))
    }

    /// The canonical decimal spelling.
    pub fn as_str(&self) -> &str {
        &self.0
    }

    /// The literal as a count that fits `u64`.
    pub fn to_u64(&self) -> Option<u64> {
        self.0.parse().ok()
    }

    /// The literal as a scale or count that fits `u32`.
    pub fn to_u32(&self) -> Option<u32> {
        self.0.parse().ok()
    }

    /// The kernel integer, built under the caller's bounds and storage.
    ///
    /// # Errors
    /// The kernel stop when the literal exceeds a bound.
    pub fn to_integer(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Integer, Stop> {
        Integer::parse_canonical(&self.0, bounds, storage)
    }
}

impl fmt::Display for IntegerLiteral {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

macro_rules! literal_from {
    ($($integer:ty),*) => {$(
        impl From<$integer> for IntegerLiteral {
            fn from(value: $integer) -> Self {
                Self(value.to_string())
            }
        }
    )*};
}

literal_from!(i8, i16, i32, i64, i128, u8, u16, u32, u64, u128);

/// A builtin type keyword a [`TypeForm`] can be headed by, other than a
/// collection kind (see [`TypeFormHead::Collection`]). Closed: `check`'s
/// resolution matches it exhaustively (FR-091-CON-2).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuiltinType {
    /// `Boolean`.
    Boolean,
    /// `Integer`: unbounded.
    Integer,
    /// `Int[lower, upper]`, or a carrier spelling with an optional rounding
    /// mode inside `Quantity<u, Int[lower, upper; mode]>`.
    Int,
    /// `Rational[numerator lower, numerator upper; denominator lower,
    /// denominator upper]`.
    Rational,
    /// `Decimal[lower, upper; min scale, max scale; rounding mode]`.
    Decimal,
    /// `Float32`, carrying no width payload: FR-091-OQ-4 puts the rounding
    /// mode in the floating type, so the head names the keyword only.
    Float32,
    /// `Float64`; see [`Self::Float32`].
    Float64,
    /// `Text[min, max; profile]`.
    Text,
    /// `Option<T>`.
    Option,
    /// `Map<K, V>`.
    Map,
    /// `Reference<T>`.
    Reference,
    /// `Quantity<u>` or `Quantity<u, C>` (FSpec FR-142): the first argument
    /// is the named unit `u`, looked up in the unit namespace; the optional
    /// second argument is a bounded `Int` or `Decimal` carrier.
    Quantity,
    /// `Clock`, the built-in clock type: only an unqualified `Clock`
    /// (FR-393). Whether a unit admits it is S3's decision (FR-230).
    Clock,
}

/// A [`TypeForm`]'s head.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeFormHead {
    /// A builtin keyword type.
    Builtin(BuiltinType),
    /// A collection type (`Sequence`, `Set`, `Bag`, `OrderedSet`), carried
    /// as the kernel [`CollectionKind`] the same way
    /// [`ExprNode::Collection`] carries it (ADR-011 §6.1: layer 2 depends
    /// on "1, F, K"; ADR-013 OQ-A).
    Collection(CollectionKind),
    /// `Population<T>[N]` (FR-153): its one argument is the named element
    /// type `T`, its one bound the declared maximum `N`.
    Population,
    /// A qualified name that `check` resolves against a declared alias,
    /// record or tuple, enum or model object type.
    Name(NameForm),
    /// A product or explicit power in a quantity type, in source order.
    UnitExpression(Vec<UnitTermForm>),
}

/// One named factor in a quantity type's unit expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitTermForm {
    /// The unit's qualified source name and span.
    pub name: NameForm,
    /// The explicit signed exponent and its span, if written.
    pub exponent: Option<(IntegerLiteral, Span)>,
}

/// A declared type as spelled in source (ADR-011 §1's stage table:
/// "Unchecked syntactic forms per family, each with a span. No semantic
/// identity."; §2.2 row E2: "Declared bounds and extents carried as
/// syntax").
///
/// It carries no `ValueType` and no `NodeKey` (FR-091-AC-11). [`Self::head`]
/// is a builtin keyword, a kernel collection kind, `Population`, a name,
/// or the unit expression of a `Quantity` argument.
/// [`Self::arguments`] are this same syntactic type recursively (an element,
/// payload, or carried-quantity carrier). [`Self::bounds`] are declared bound
/// or extent literals,
/// spelled exactly as written (e.g. `Int[0, 10]`'s `"0"`, `"10"`;
/// `Text[1, 100; nfc]`'s `"nfc"`); FR-091-OQ-9 is open on whether they
/// become kernel values. `check` resolves a type form to the kernel
/// `ValueType` at E3 (ADR-013 O-14/C-26), and declaration identity is
/// minted over that resolved type, never over this spelling.
///
/// A type nests as deep as its source writes it (`Option<Option<...>>`), so
/// its `Clone`, `PartialEq`, `Debug` and `Drop` run on an explicit heap
/// stack rather than recursing once per level (ADR-030).
pub struct TypeForm {
    /// The type's head.
    pub head: TypeFormHead,
    /// Type arguments in source order (e.g. `Sequence<Int[0,10]>`'s element,
    /// `Option<T>`'s payload, or `Population<M::A>[3]`'s named element type,
    /// which the kernel `ValueType::Population` does not itself carry).
    pub arguments: Vec<TypeForm>,
    /// Declared bound or extent literals, spelled exactly as written, in
    /// source order.
    pub bounds: Vec<String>,
    /// Inclusive quantity bounds written as `Quantity<u>[min, max]`.
    /// These remain source forms until S3 resolves their units and exact
    /// magnitudes.
    pub quantity_bounds: Option<Box<(QuantityForm, QuantityForm)>>,
    /// The source span.
    pub span: Span,
}

/// Clones a [`TypeForm`] bottom up: each exit rebuilds its node from the
/// clones of its arguments, which its children's exits left on `built`.
struct CloneTypes<'t> {
    built: Vec<TypeForm>,
    source: PhantomData<&'t TypeForm>,
    #[cfg(test)]
    gauge: crate::syntax::stack_peak::Gauge,
}

impl<'t> filament_walk::Walk for CloneTypes<'t> {
    type Node = &'t TypeForm;
    type Frame = &'t TypeForm;
    type Stop = Infallible;

    fn enter(
        &mut self,
        node: &'t TypeForm,
        children: &mut filament_walk::Children<'_, &'t TypeForm>,
    ) -> ControlFlow<Infallible, &'t TypeForm> {
        #[cfg(test)]
        self.gauge.enter(node.arguments.len());
        children.extend(&node.arguments);
        ControlFlow::Continue(node)
    }

    fn exit(&mut self, node: &'t TypeForm) -> ControlFlow<Infallible> {
        #[cfg(test)]
        {
            self.gauge.exit();
            crate::syntax::stack_peak::note("type_form_clone_built", self.built.len());
        }
        let arguments = self
            .built
            .split_off(self.built.len() - node.arguments.len());
        self.built.push(TypeForm {
            head: node.head.clone(),
            arguments,
            bounds: node.bounds.clone(),
            quantity_bounds: node.quantity_bounds.clone(),
            span: node.span,
        });
        ControlFlow::Continue(())
    }
}

impl Clone for TypeForm {
    fn clone(&self) -> Self {
        let mut clone = CloneTypes {
            built: Vec::new(),
            source: PhantomData,
            #[cfg(test)]
            gauge: crate::syntax::stack_peak::Gauge::new("type_form_clone"),
        };
        match filament_walk::walk(&mut clone, self) {
            ControlFlow::Continue(()) => {}
            ControlFlow::Break(never) => match never {},
        }
        clone.built.pop().expect("the root's exit leaves its clone")
    }
}

/// Compares two [`TypeForm`]s node by node, stopping at the first pair
/// that differs.
struct CompareTypes<'t> {
    forms: PhantomData<&'t TypeForm>,
    #[cfg(test)]
    gauge: crate::syntax::stack_peak::Gauge,
}

impl<'t> filament_walk::Walk for CompareTypes<'t> {
    type Node = (&'t TypeForm, &'t TypeForm);
    type Frame = ();
    type Stop = ();

    fn enter(
        &mut self,
        (left, right): (&'t TypeForm, &'t TypeForm),
        children: &mut filament_walk::Children<'_, (&'t TypeForm, &'t TypeForm)>,
    ) -> ControlFlow<()> {
        if left.head != right.head
            || left.bounds != right.bounds
            || left.quantity_bounds != right.quantity_bounds
            || left.span != right.span
            || left.arguments.len() != right.arguments.len()
        {
            return ControlFlow::Break(());
        }
        #[cfg(test)]
        self.gauge.enter(left.arguments.len());
        children.extend(left.arguments.iter().zip(&right.arguments));
        ControlFlow::Continue(())
    }

    fn exit(&mut self, (): ()) -> ControlFlow<()> {
        #[cfg(test)]
        self.gauge.exit();
        ControlFlow::Continue(())
    }
}

impl PartialEq for TypeForm {
    fn eq(&self, other: &Self) -> bool {
        filament_walk::walk(
            &mut CompareTypes {
                forms: PhantomData,
                #[cfg(test)]
                gauge: crate::syntax::stack_peak::Gauge::new("type_form_compare"),
            },
            (self, other),
        )
        .is_continue()
    }
}

impl Eq for TypeForm {}

/// Writes a [`TypeForm`] in the shape `#[derive(Debug)]` gives it:
/// `TypeForm { head: .., arguments: [..], bounds: [..], span: .. }`.
struct FormatTypes<'f, 'g, 't> {
    out: &'f mut fmt::Formatter<'g>,
    source: PhantomData<&'t TypeForm>,
    #[cfg(test)]
    gauge: crate::syntax::stack_peak::Gauge,
}

impl<'t> filament_walk::Walk for FormatTypes<'_, '_, 't> {
    /// The node, and whether an earlier sibling was written before it.
    type Node = (&'t TypeForm, bool);
    type Frame = &'t TypeForm;
    type Stop = fmt::Error;

    fn enter(
        &mut self,
        (node, after_sibling): (&'t TypeForm, bool),
        children: &mut filament_walk::Children<'_, (&'t TypeForm, bool)>,
    ) -> ControlFlow<fmt::Error, &'t TypeForm> {
        let written = (|| {
            if after_sibling {
                self.out.write_str(", ")?;
            }
            write!(self.out, "TypeForm {{ head: {:?}, arguments: [", node.head)
        })();
        if let Err(error) = written {
            return ControlFlow::Break(error);
        }
        #[cfg(test)]
        self.gauge.enter(node.arguments.len());
        children.extend(
            node.arguments
                .iter()
                .enumerate()
                .map(|(index, argument)| (argument, index > 0)),
        );
        ControlFlow::Continue(node)
    }

    fn exit(&mut self, node: &'t TypeForm) -> ControlFlow<fmt::Error> {
        #[cfg(test)]
        self.gauge.exit();
        match write!(
            self.out,
            "], bounds: {:?}, quantity_bounds: {:?}, span: {:?} }}",
            node.bounds, node.quantity_bounds, node.span
        ) {
            Ok(()) => ControlFlow::Continue(()),
            Err(error) => ControlFlow::Break(error),
        }
    }
}

impl fmt::Debug for TypeForm {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match filament_walk::walk(
            &mut FormatTypes {
                out,
                source: PhantomData,
                #[cfg(test)]
                gauge: crate::syntax::stack_peak::Gauge::new("type_form_format"),
            },
            (self, false),
        ) {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(error) => Err(error),
        }
    }
}

impl Drop for TypeForm {
    /// Moves every descendant onto one heap stack and drops each with its
    /// arguments already taken, so dropping a deep type never recurses.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        filament_walk::drop_children(self, |form, out| out.append(&mut form.arguments));
    }
}

impl TypeForm {
    /// A type form headed by `head`, with no arguments or bounds yet.
    pub fn new(head: TypeFormHead, span: Span) -> Self {
        Self {
            head,
            arguments: Vec::new(),
            bounds: Vec::new(),
            quantity_bounds: None,
            span,
        }
    }

    /// A builtin keyword type with no arguments or bounds yet, e.g.
    /// `Boolean`.
    pub fn builtin(builtin: BuiltinType, span: Span) -> Self {
        Self::new(TypeFormHead::Builtin(builtin), span)
    }

    /// A collection type of `kind` with no element argument or bounds yet.
    pub fn collection(kind: CollectionKind, span: Span) -> Self {
        Self::new(TypeFormHead::Collection(kind), span)
    }

    /// A bare qualified name, e.g. a record, tuple, enum or model object
    /// type's own declared name.
    pub fn name(name: impl Into<String>, span: Span) -> Self {
        Self::new(TypeFormHead::Name(NameForm::new(name, span)), span)
    }

    /// This type's own declared type arguments, in source order.
    #[must_use]
    pub fn with_arguments(mut self, arguments: Vec<TypeForm>) -> Self {
        self.arguments = arguments;
        self
    }

    /// This type's own declared bound or extent literals, spelled exactly as
    /// written, in source order.
    #[must_use]
    pub fn with_bounds(mut self, bounds: Vec<String>) -> Self {
        self.bounds = bounds;
        self
    }

    /// The two authored bounds of `Quantity<u>[min, max]`, in source order.
    #[must_use]
    pub fn with_quantity_bounds(mut self, bounds: (QuantityForm, QuantityForm)) -> Self {
        self.quantity_bounds = Some(Box::new(bounds));
        self
    }
}

/// A binary operator of the expression grammar.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BinaryOperator {
    /// `+`.
    Add,
    /// `-`.
    Subtract,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
    /// `div`.
    IntegerDiv,
    /// `rem`.
    IntegerRem,
    /// `mod`.
    IntegerMod,
    /// `=`.
    Equal,
    /// `!=`.
    NotEqual,
    /// `<`.
    Less,
    /// `<=`.
    LessOrEqual,
    /// `>`.
    Greater,
    /// `>=`.
    GreaterOrEqual,
    /// `and`.
    And,
    /// `or`.
    Or,
    /// `implies`.
    Implies,
}

/// A record field initializer `f: e` or `f: null`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldInitializer {
    /// `f: e`, the value named by its id in the record's arena.
    Value(ExprId),
    /// `f: null`.
    Null,
}

/// A one-binder collection query form.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BinderQuery {
    /// `map(x in c: e)`, also spelled `collect`.
    Map,
    /// `filter(x in c: p)`.
    Filter,
    /// `flatMap(x in c: e)`: exactly `flatten(map(x in c: e))`.
    FlatMap,
    /// `forall(x in c: p)`.
    Forall,
    /// `exists(x in c: p)`.
    Exists,
    /// `only(x in c: e)`, requiring exactly one source element.
    Only,
}

/// A population-valued form of a refinement row (FR-139, ADR-020 RM-8).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PopulationForm {
    /// `count(x in P where c)`.
    Count,
    /// `sum(x in P where c: e)`.
    Sum,
    /// `exists(x in P where c)`.
    Exists,
    /// `all(x in P where c)`.
    All,
    /// `only(x in P where c: e)`.
    Only,
}

/// An accumulating collection form.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Accumulation {
    /// `fold<A>(acc, x in c: step, identity: i)`.
    Fold,
    /// `reduce<A>(acc, x in c: step)`.
    Reduce,
}

/// The clause a checked declaration is. FR-151's dispatch-call restriction
/// (`filament.model.dispatch.single/v1`) gates a dispatched
/// `receiver.member(args)` call on this context, not on syntax alone: it
/// checks inside an invariant, constraint, precondition or postcondition, and is refused
/// `ill_typed`/`operator-ineligible` inside a function or operation body
/// (TC-196 D07).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ClauseKind {
    /// A model invariant clause.
    Invariant,
    /// An operation's precondition clause.
    Precondition,
    /// An operation's postcondition clause.
    Postcondition,
    /// A function body, an operation body, or a `decreases` measure.
    Body,
}

/// The [`ClauseKind`] a [`FunctionDeclaration::clause`] entry may declare.
/// [`ClauseKind::Postcondition`] has no variant here: `pre(...)` legality
/// belongs to `check`'s `CheckedGraph::check_postcondition_expression`'s own
/// `pre_anchor`/population wiring, which no `PackageDeclarations::functions`
/// entry ever has, so the type itself rules the case out instead of a
/// runtime check on an otherwise-valid `ClauseKind` value.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum DeclaredClauseKind {
    /// A model invariant clause.
    Invariant,
    /// An operation's precondition clause.
    Precondition,
    /// A function body, an operation body, or a `decreases` measure.
    Body,
    /// A probabilistic `reward` expression, owned by its operation member
    /// (FSpec FR-322, FR-640).
    Reward,
}

impl From<DeclaredClauseKind> for ClauseKind {
    fn from(kind: DeclaredClauseKind) -> Self {
        match kind {
            DeclaredClauseKind::Invariant => Self::Invariant,
            DeclaredClauseKind::Precondition => Self::Precondition,
            // A reward expression is pure over the operation's parameters:
            // it is checked like a body, which refuses a dispatched call a
            // precondition context admits (TC-196 D06-D08).
            DeclaredClauseKind::Body | DeclaredClauseKind::Reward => Self::Body,
        }
    }
}

/// The typed index of one node of an [`Expression`] arena.
///
/// An id names a node of the arena that minted it: every node a
/// [`ExprNode`] names as a child, and the root, are ids of the node's own
/// arena. Ids are positions, so they stay valid in a clone of that arena.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ExprId(usize);

impl ExprId {
    /// The node's position in its arena: the number of nodes stored before
    /// it.
    pub fn index(self) -> usize {
        self.0
    }
}

impl fmt::Debug for ExprId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// Which label of a step a `trace.step.<label>` read names (FR-171).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepLabelForm {
    /// `trace.step.op`: the operation of the step into the current position.
    Operation,
    /// `trace.step.receiver`: the step's receiver key.
    Receiver,
    /// `trace.step.Operation::name.parameter`: one argument of the step, as
    /// the qualified operation name and the parameter name were written.
    Argument {
        /// The operation's qualified name, segments joined by `::`.
        operation: String,
        /// The parameter name.
        parameter: String,
    },
}

/// A quoted text literal: the decoded Unicode scalar sequence and the exact
/// quoted spelling it was decoded from. Two spellings of one sequence, such as
/// a raw `é` and `\u00e9`, decode to one value (FSpec FR-141) and stay
/// distinct provenance.
///
/// Equality is the decoded text's: a form compares by the value it spells,
/// never by its spelling. [`Self::spelling`] reads the spelling for
/// provenance.
#[derive(Clone, Debug, Eq)]
pub struct StringLiteral {
    text: String,
    spelling: String,
}

impl PartialEq for StringLiteral {
    fn eq(&self, other: &Self) -> bool {
        self.text == other.text
    }
}

impl StringLiteral {
    /// The literal a quoted `spelling` writes, or `None` when `spelling` is
    /// not one well-formed quoted text.
    pub fn from_spelling(spelling: impl Into<String>) -> Option<Self> {
        let spelling = spelling.into();
        let text = fsl_cst::token::decode_quoted(&spelling)?;
        Some(Self { text, spelling })
    }

    /// The literal of `text`, spelled as its canonical quoted text.
    pub fn from_text(text: impl Into<String>) -> Self {
        let text = text.into();
        let spelling = fsl_cst::token::encode_quoted(&text);
        Self { text, spelling }
    }

    /// The decoded Unicode scalar sequence.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// The quoted source spelling, escapes undecoded.
    pub fn spelling(&self) -> &str {
        &self.spelling
    }
}

/// One node of a value expression: its payload, with each subexpression
/// named by its [`ExprId`] in the same [`Expression`] arena.
///
/// `#[cfg(seam_probe)]` adds one further probe-only variant (ADR-012 §5.1
/// S2, FR-063): under `--cfg seam_probe`, every closed `match` over
/// this type outside this module becomes non-exhaustive (`E0004`) unless
/// it has its own probe arm. Never constructed outside the probe build.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExprNode {
    /// A union `case`, whose child handles belong to this expression arena.
    Case(CaseForm),
    /// `true` or `false`.
    Boolean(bool),
    /// `absent`, the absent option: it takes its type from the `Option<T>`
    /// its context expects.
    Absent,
    /// The source token `null`, kept distinct from an option's `absent` value
    /// so S3 can refuse it as an ill-typed expression.
    Null,
    /// An integer literal.
    Integer(IntegerLiteral),
    /// The exact bits of `float32(bits: 0xHHHHHHHH)`.
    Float32(u32),
    /// The exact bits of `float64(bits: 0xHHHHHHHHHHHHHHHH)`.
    Float64(u64),
    /// `rational(n, d)`; it takes its unique expected `Rational[..]` type.
    Rational(IntegerLiteral, IntegerLiteral),
    /// `decimal(c, s)`: the coefficient and the scale exactly as written,
    /// unreduced; `spelling` distinguishes a constructor from a bare
    /// `decimal-literal`; it takes its unique expected `Decimal[..]` type.
    DecimalValue {
        /// The signed coefficient `c`.
        coefficient: IntegerLiteral,
        /// The unsigned scale `s`.
        scale: u32,
        /// Whether the source used `decimal(c, s)` or a bare decimal literal.
        spelling: DecimalSpellingKind,
    },
    /// A quantity literal such as `5 ms` (FR-393): the magnitude and the
    /// spelled unit. S2 resolves neither.
    Quantity(QuantityForm),
    /// A quoted text literal (FR-091 "Native scalar literals"): the decoded
    /// Unicode scalar sequence, kept exactly, with the source spelling it was
    /// decoded from. It is always a `String`.
    String(StringLiteral),
    /// `M::T#"key"`: an object reference whose model type is resolved later.
    ReferenceLiteral {
        /// The qualified object type, exactly as written.
        type_name: NameForm,
        /// The decoded key and its source spelling.
        key: StringLiteral,
        /// The quoted key token's source span, for located S3 refusals.
        key_span: Span,
    },
    /// A parameter, `let` or binder name, or a qualified enum member.
    Name(NameForm),
    /// `let name [: type] = value in body`.
    Let {
        /// The bound name.
        name: String,
        /// The declared binder type, when the source writes one.
        annotation: Option<TypeForm>,
        /// The initializer, evaluated once.
        value: ExprId,
        /// The scope of the binding.
        body: ExprId,
    },
    /// `if condition then then else otherwise`.
    If {
        /// The Boolean condition.
        condition: ExprId,
        /// Taken when the condition is true.
        then: ExprId,
        /// Taken when the condition is false.
        otherwise: ExprId,
    },
    /// `left op right`.
    Binary {
        /// The operator.
        operator: BinaryOperator,
        /// The left operand.
        left: ExprId,
        /// The right operand.
        right: ExprId,
    },
    /// Unary `-e`.
    Negate(ExprId),
    /// `base ^ exponent` (FR-091 "Integer power spelling"): the exponent is
    /// the signed integer literal as written, any magnitude, so the checker
    /// forms the result's unit from it.
    Power {
        /// The quantity operand.
        base: ExprId,
        /// The exponent literal.
        exponent: IntegerLiteral,
    },
    /// `not e`.
    Not(ExprId),
    /// `e.f`.
    Field {
        /// The record, or `deref(r)`, operand.
        operand: ExprId,
        /// The field or attribute name.
        field: String,
        /// Its source token when the expression was read from source.
        member_span: Option<fsl_foundation::Span>,
    },
    /// `operand[index]`, a tuple position or keyed collection read.
    Index {
        /// The tuple or collection operand.
        operand: ExprId,
        /// The position or key expression.
        index: ExprId,
    },
    /// `present(e)`.
    Present(ExprId),
    /// `value(e)`.
    Value(ExprId),
    /// `deref(r)`; only an attribute projection `deref(r).f` is a value.
    Deref(ExprId),
    /// `ref(p)`; the place id of the clock place `p` (FR-230 "Clock references").
    Ref(ExprId),
    /// A call of a qualified name: a function, tuple constructor, or another
    /// declaration or undeclared name that the checker refuses.
    Call {
        /// The call target as written, with its ordered segments.
        name: NameForm,
        /// Arguments in source order.
        arguments: Vec<ExprId>,
    },
    /// `R { f: e, ... }` in source order.
    Record {
        /// The record declaration name as written.
        name: NameForm,
        /// Field initializers in source order.
        fields: Vec<(String, FieldInitializer)>,
    },
    /// `sequence[..]`, `set[..]`, `bag[..]` or `orderedSet[..]`; it takes its
    /// unique expected collection type.
    Collection {
        /// The literal's kind.
        kind: CollectionKind,
        /// Element expressions in source order.
        elements: Vec<ExprId>,
    },
    /// `map[key -> value, ...]`, a constant map literal.
    Map {
        /// Entries in source order, each key before its value.
        entries: Vec<(ExprId, ExprId)>,
    },
    /// `convert<T>(e)`.
    Convert {
        /// The target type.
        target: TypeForm,
        /// The converted operand.
        operand: ExprId,
    },
    /// A one-binder query `q(binder in source: body)`.
    Query {
        /// The form.
        query: BinderQuery,
        /// The binder name.
        binder: String,
        /// The collection operand.
        source: ExprId,
        /// The body, predicate or mapped expression.
        body: ExprId,
    },
    /// `flatten(source)`.
    Flatten(ExprId),
    /// `dropFirst(c)` (FSpec FR-145-AC-10).
    DropFirst(ExprId),
    /// `removeOne(c, v)` (FSpec FR-145-AC-11).
    RemoveOne {
        /// The collection operand.
        collection: ExprId,
        /// The value whose one occurrence is removed.
        item: ExprId,
    },
    /// `fold<A>(acc, x in c: step, identity: i)` or `reduce<A>(acc, x in c:
    /// step)`; the identity is kept whichever form is written so its presence
    /// is checked.
    Accumulate {
        /// Fold or reduce.
        form: Accumulation,
        /// The qualified name of the accumulator type `A`.
        accumulator_type: String,
        /// The span of the accumulator type's name; empty when the form
        /// was not read from a source unit.
        accumulator_type_span: Span,
        /// The accumulator name.
        accumulator: String,
        /// The element binder name.
        binder: String,
        /// The collection operand.
        source: ExprId,
        /// The step.
        step: ExprId,
        /// The `identity:` expression, when written.
        identity: Option<ExprId>,
    },
    /// `count<N>(x in c: p)`.
    Count {
        /// The qualified name of the result type `N`.
        result_type: String,
        /// The span of the result type's name; empty when the form was not
        /// read from a source unit.
        result_type_span: Span,
        /// The binder name.
        binder: String,
        /// The collection operand.
        source: ExprId,
        /// The predicate.
        predicate: ExprId,
    },
    /// `sum<N>(x in c: e)`, or a plan objective's `Reach.steps.sum(s => e)`
    /// (`result_type` is `None`: the total takes the summand's own family).
    Sum {
        /// The qualified name of the result type `N`.
        result_type: Option<String>,
        /// The span of an authored result type; absent for an inferred sum.
        result_type_span: Option<Span>,
        /// The binder name.
        binder: String,
        /// The collection operand.
        source: ExprId,
        /// The summand.
        summand: ExprId,
    },
    /// `count`, `sum`, `exists`, `all` or `only` over a concrete population
    /// (FR-139): `form(binder in population where condition [: body])`.
    Population {
        /// The form.
        form: PopulationForm,
        /// The binder name.
        binder: String,
        /// The qualified name of the concrete population.
        population: String,
        /// The span of the population's name; empty when the form was not
        /// read from a source unit.
        population_span: Span,
        /// The `where` condition, when written.
        condition: Option<ExprId>,
        /// The body of `sum` and `only`; `None` for the other forms.
        body: Option<ExprId>,
    },
    /// `seq(binder in low .. high: body)` (FR-139): the sequence of `body`
    /// for each integer from `low` to `high`.
    Seq {
        /// The binder name.
        binder: String,
        /// The first integer.
        low: ExprId,
        /// The last integer.
        high: ExprId,
        /// The element expression.
        body: ExprId,
    },
    /// `size<N>(c)` or `size(c)`, where `N` is the optional result domain.
    Size {
        /// The collection or text whose size is queried.
        operand: ExprId,
        /// The result integer domain written by the caller, if any.
        type_argument: Option<TypeForm>,
    },
    /// `contains(c, v)`.
    Contains {
        /// The collection operand.
        collection: ExprId,
        /// The searched value.
        item: ExprId,
    },
    /// `p[s]` (FR-230 "Selection"): the selector `s` of a clock place
    /// expression, an index `i` of a `Sequence` or `OrderedSet` or a key `k`
    /// of a `Map`. S2 builds it only when it directly follows a field access
    /// or another selector (`r.f[s]`); the checker decides whether the whole
    /// is a clock place expression.
    Select {
        /// The collection place operand `p`.
        place: ExprId,
        /// The selector operand.
        selector: ExprId,
    },
    /// `allInstances<T>(p)` (FR-153): every current member of `p` whose
    /// most-specific type conforms to `T`.
    AllInstances {
        /// The queried type `T`.
        target: TypeForm,
        /// The population operand `p`.
        population: ExprId,
    },
    /// `lookup<T>(p, r) absent m` (FR-153): `r`'s presence in `p`, per `m`.
    Lookup {
        /// The queried type `T`.
        target: TypeForm,
        /// The population operand `p`.
        population: ExprId,
        /// The reference operand `r`.
        reference: ExprId,
        /// The absence mode `m`.
        absence: AbsenceMode,
    },
    /// `receiver.member(args)` (FR-151): a dispatched call, resolved at
    /// check time to the receiver's static type's exposed effective
    /// operation, and at link time to the receiver's most-specific runtime
    /// type. Only checks inside an invariant, precondition or postcondition
    /// clause (TC-196 D07); a call in a function or operation body is
    /// `ill_typed`/`operator-ineligible`.
    Dispatch {
        /// `self`, a `deref(...)` result, or another `Reference<T>` value.
        receiver: ExprId,
        /// The unqualified member name.
        member: String,
        /// Arguments in source order.
        arguments: Vec<ExprId>,
    },
    /// `pre(e)` (FR-153): `e`, evaluated with every `allInstances`/`lookup`
    /// underneath it reading its population operand's invocation pre state
    /// instead of the ambient post state. A caller-side anchor operation,
    /// valid only where a checked declaration's postcondition body admits
    /// it; `e`'s own type is unchanged.
    Pre(ExprId),
    /// `self` (FR-102, ADR-012 §15.2): the state clause's current object.
    /// Owned by `ProtocolClause`, which reads the clause's own observation
    /// to give it a value; `Value`'s evaluator never meets this node
    /// (legal only inside a state clause).
    SelfRef,
    /// `result` (FR-102, ADR-012 §15.2): an operation postcondition's
    /// result value. Owned by `ProtocolClause`, for the same reason as
    /// [`Self::SelfRef`]. Nothing here checks that it appears only in a
    /// postcondition; S3 does (FR-104).
    Result,
    /// `reaches(source, target, edge)` (FR-102, ADR-012 §15.2): whether
    /// `target` is reachable from `source` by following `edge` in the
    /// state clause's own observation. Owned by `StateModel`, which reads
    /// object fields (§15.2's "Field reads, `deref`, `reaches` and object
    /// identity equality"); legal only inside a state clause (FR-104).
    /// `edge` is one member name and its span: a qualified spelling names
    /// nothing more than the operands' own type, which S3 resolves, so a
    /// multi-segment edge refuses at S2 (FR-102-AC-3).
    Reaches {
        /// The source reference.
        source: ExprId,
        /// The target reference.
        target: ExprId,
        /// The edge member name, as spelled.
        edge: String,
        /// The span of the edge member name.
        edge_span: Span,
    },
    /// `protocol <qualified-name>` (FR-308): a reference to a protocol
    /// declared in the same unit, written as `target` and resolved by S3
    /// (FR-218). It carries no package selector, alias or key.
    ProtocolReference {
        /// The written qualified name, segments joined by `::`.
        target: String,
    },
    /// `read @ trace` (FR-171): a model member read taken from one trace
    /// variable of a `hyper` clause. S3 binds `trace` to its quantifier.
    Indexed {
        /// The member read, as written.
        read: ExprId,
        /// The trace variable's name.
        trace: String,
    },
    /// `trace.step.op`, `trace.step.receiver` or
    /// `trace.step.Operation::name.parameter` (FR-171): one label of the step
    /// into a trace's current position, read in a `hyper` clause's `match`
    /// block.
    StepLabel {
        /// The trace variable's name.
        trace: String,
        /// Which label.
        label: StepLabelForm,
    },
    /// `stutter` (FR-171): the step label of a terminal stutter step, read in
    /// a `hyper` clause's `match` block.
    Stutter,
    /// FR-063/S2: exists only so `--cfg seam_probe` makes every
    /// match over `ExprNode` outside this module non-exhaustive. Never
    /// constructed outside the probe build.
    #[cfg(seam_probe)]
    __SeamProbe,
}

/// The source spelling that produced an exact decimal value expression.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecimalSpellingKind {
    /// An explicit `decimal(c, s)` constructor.
    DecimalConstructor,
    /// A bare decimal-literal primary such as `0.9`.
    DecimalLiteral,
}

impl ExprNode {
    /// The direct subexpressions, in location-index order: a location's
    /// child index `i` names the `i`th of them.
    pub fn children(&self) -> Vec<ExprId> {
        match self {
            Self::Case(case) => std::iter::once(case.scrutinee)
                .chain(case.arms.iter().map(|arm| arm.body))
                .collect(),
            Self::Boolean(_)
            | Self::Absent
            | Self::Null
            | Self::Integer(_)
            | Self::Float32(_)
            | Self::Float64(_)
            | Self::Rational(..)
            | Self::DecimalValue { .. }
            | Self::Quantity(_)
            | Self::String(_)
            | Self::ReferenceLiteral { .. }
            | Self::Name(_)
            | Self::SelfRef
            | Self::Result
            | Self::ProtocolReference { .. }
            | Self::Stutter
            | Self::StepLabel { .. } => Vec::new(),
            Self::Let { value, body, .. } => vec![*value, *body],
            Self::If {
                condition,
                then,
                otherwise,
            } => vec![*condition, *then, *otherwise],
            Self::Binary { left, right, .. } => vec![*left, *right],
            Self::Negate(operand)
            | Self::Not(operand)
            | Self::Present(operand)
            | Self::Value(operand)
            | Self::Deref(operand)
            | Self::Ref(operand)
            | Self::Flatten(operand)
            | Self::DropFirst(operand)
            | Self::Size { operand, .. }
            | Self::Field { operand, .. }
            | Self::Convert { operand, .. }
            | Self::Indexed { read: operand, .. }
            | Self::Power { base: operand, .. }
            | Self::Pre(operand) => vec![*operand],
            Self::Call { arguments, .. } => arguments.clone(),
            Self::Record { fields, .. } => fields
                .iter()
                .filter_map(|(_, initializer)| match initializer {
                    FieldInitializer::Value(expression) => Some(*expression),
                    FieldInitializer::Null => None,
                })
                .collect(),
            Self::Collection { elements, .. } => elements.clone(),
            Self::Map { entries } => entries
                .iter()
                .flat_map(|(key, value)| [*key, *value])
                .collect(),
            Self::Query { source, body, .. } => vec![*source, *body],
            Self::Accumulate {
                source,
                step,
                identity,
                ..
            } => {
                let mut children = vec![*source, *step];
                children.extend(*identity);
                children
            }
            Self::Count {
                source, predicate, ..
            } => vec![*source, *predicate],
            Self::Sum {
                source, summand, ..
            } => vec![*source, *summand],
            Self::Population {
                condition, body, ..
            } => condition.iter().chain(body.iter()).copied().collect(),
            Self::Seq {
                low, high, body, ..
            } => vec![*low, *high, *body],
            Self::Contains { collection, item } | Self::RemoveOne { collection, item } => {
                vec![*collection, *item]
            }
            Self::Select { place, selector } => vec![*place, *selector],
            Self::Index { operand, index } => vec![*operand, *index],
            Self::AllInstances { population, .. } => vec![*population],
            Self::Lookup {
                population,
                reference,
                ..
            } => vec![*population, *reference],
            Self::Dispatch {
                receiver,
                arguments,
                ..
            } => {
                let mut children = vec![*receiver];
                children.extend(arguments.iter().copied());
                children
            }
            Self::Reaches { source, target, .. } => vec![*source, *target],
            #[cfg(seam_probe)]
            Self::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }

    /// The names this node binds, in binding order: a `let`'s name, a
    /// query's, count's or sum's binder, or an accumulation's accumulator
    /// then its binder; a case's arm binders in arm and payload order.
    /// Empty for every other node. Arm scopes belong to their own bodies.
    pub fn binders(&self) -> Vec<&str> {
        match self {
            Self::Case(case) => case
                .arms
                .iter()
                .flat_map(|arm| arm.binders.iter().map(|binder| binder.name.as_str()))
                .collect(),
            Self::Let { name: binder, .. }
            | Self::Query { binder, .. }
            | Self::Count { binder, .. }
            | Self::Sum { binder, .. }
            | Self::Population { binder, .. }
            | Self::Seq { binder, .. } => vec![binder],
            Self::Accumulate {
                accumulator,
                binder,
                ..
            } => vec![accumulator, binder],
            Self::Boolean(_)
            | Self::Absent
            | Self::Null
            | Self::Integer(_)
            | Self::Float32(_)
            | Self::Float64(_)
            | Self::Rational(..)
            | Self::DecimalValue { .. }
            | Self::Quantity(_)
            | Self::String(_)
            | Self::ReferenceLiteral { .. }
            | Self::Name(_)
            | Self::SelfRef
            | Self::Result
            | Self::If { .. }
            | Self::Binary { .. }
            | Self::Negate(_)
            | Self::Power { .. }
            | Self::Not(_)
            | Self::Present(_)
            | Self::Value(_)
            | Self::Deref(_)
            | Self::Ref(_)
            | Self::Flatten(_)
            | Self::DropFirst(_)
            | Self::Size { .. }
            | Self::Field { .. }
            | Self::Index { .. }
            | Self::Convert { .. }
            | Self::Pre(_)
            | Self::Call { .. }
            | Self::Record { .. }
            | Self::Collection { .. }
            | Self::Map { .. }
            | Self::Contains { .. }
            | Self::Select { .. }
            | Self::RemoveOne { .. }
            | Self::AllInstances { .. }
            | Self::Lookup { .. }
            | Self::Dispatch { .. }
            | Self::Reaches { .. }
            | Self::Indexed { .. }
            | Self::StepLabel { .. }
            | Self::Stutter
            | Self::ProtocolReference { .. } => Vec::new(),
            #[cfg(seam_probe)]
            Self::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }

    /// The name this node reads and the names it binds, writable, with no
    /// child id in reach.
    fn spellings_mut(&mut self) -> Spellings<'_> {
        match self {
            // Dispatch rewriting respells arm binders, in the order
            // `binders` lists them, and never a member selector (FR-313).
            Self::Case(case) => Spellings {
                reference: None,
                binders: case
                    .arms
                    .iter_mut()
                    .flat_map(|arm| arm.binders.iter_mut().map(|binder| &mut binder.name))
                    .collect(),
            },
            Self::Name(name) => Spellings {
                reference: Some(name),
                binders: Vec::new(),
            },
            Self::Let { name: binder, .. }
            | Self::Query { binder, .. }
            | Self::Count { binder, .. }
            | Self::Sum { binder, .. }
            | Self::Population { binder, .. }
            | Self::Seq { binder, .. } => Spellings {
                reference: None,
                binders: vec![binder],
            },
            Self::Accumulate {
                accumulator,
                binder,
                ..
            } => Spellings {
                reference: None,
                binders: vec![accumulator, binder],
            },
            Self::Boolean(_)
            | Self::Absent
            | Self::Null
            | Self::Integer(_)
            | Self::Float32(_)
            | Self::Float64(_)
            | Self::Rational(..)
            | Self::DecimalValue { .. }
            | Self::Quantity(_)
            | Self::String(_)
            | Self::ReferenceLiteral { .. }
            | Self::SelfRef
            | Self::Result
            | Self::If { .. }
            | Self::Binary { .. }
            | Self::Negate(_)
            | Self::Power { .. }
            | Self::Not(_)
            | Self::Present(_)
            | Self::Value(_)
            | Self::Deref(_)
            | Self::Ref(_)
            | Self::Flatten(_)
            | Self::DropFirst(_)
            | Self::Size { .. }
            | Self::Field { .. }
            | Self::Index { .. }
            | Self::Convert { .. }
            | Self::Pre(_)
            | Self::Call { .. }
            | Self::Record { .. }
            | Self::Collection { .. }
            | Self::Map { .. }
            | Self::Contains { .. }
            | Self::Select { .. }
            | Self::RemoveOne { .. }
            | Self::AllInstances { .. }
            | Self::Lookup { .. }
            | Self::Dispatch { .. }
            | Self::Reaches { .. }
            | Self::Indexed { .. }
            | Self::StepLabel { .. }
            | Self::Stutter
            | Self::ProtocolReference { .. } => Spellings {
                reference: None,
                binders: Vec::new(),
            },
            #[cfg(seam_probe)]
            Self::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }

    /// Apply `shift` to every child id this node names.
    fn shift_children(&mut self, shift: impl Fn(ExprId) -> ExprId) {
        let one = |id: &mut ExprId| *id = shift(*id);
        match self {
            Self::Case(case) => {
                one(&mut case.scrutinee);
                for arm in &mut case.arms {
                    one(&mut arm.body);
                }
            }
            Self::Boolean(_)
            | Self::Absent
            | Self::Null
            | Self::Integer(_)
            | Self::Float32(_)
            | Self::Float64(_)
            | Self::Rational(..)
            | Self::DecimalValue { .. }
            | Self::Quantity(_)
            | Self::String(_)
            | Self::ReferenceLiteral { .. }
            | Self::Name(_)
            | Self::SelfRef
            | Self::Result
            | Self::StepLabel { .. }
            | Self::Stutter
            | Self::ProtocolReference { .. } => {}
            Self::Negate(operand)
            | Self::Not(operand)
            | Self::Present(operand)
            | Self::Value(operand)
            | Self::Deref(operand)
            | Self::Ref(operand)
            | Self::Flatten(operand)
            | Self::DropFirst(operand)
            | Self::Size { operand, .. }
            | Self::Field { operand, .. }
            | Self::Convert { operand, .. }
            | Self::AllInstances {
                population: operand,
                ..
            }
            | Self::Indexed { read: operand, .. }
            | Self::Power { base: operand, .. }
            | Self::Pre(operand) => one(operand),
            Self::Let {
                value: first,
                body: second,
                ..
            }
            | Self::Binary {
                left: first,
                right: second,
                ..
            }
            | Self::Query {
                source: first,
                body: second,
                ..
            }
            | Self::Count {
                source: first,
                predicate: second,
                ..
            }
            | Self::Sum {
                source: first,
                summand: second,
                ..
            }
            | Self::Select {
                place: first,
                selector: second,
            }
            | Self::Index {
                operand: first,
                index: second,
            }
            | Self::Contains {
                collection: first,
                item: second,
            }
            | Self::RemoveOne {
                collection: first,
                item: second,
            }
            | Self::Lookup {
                population: first,
                reference: second,
                ..
            }
            | Self::Reaches {
                source: first,
                target: second,
                ..
            } => {
                one(first);
                one(second);
            }
            Self::If {
                condition,
                then,
                otherwise,
            } => {
                one(condition);
                one(then);
                one(otherwise);
            }
            Self::Accumulate {
                source,
                step,
                identity,
                ..
            } => {
                one(source);
                one(step);
                if let Some(identity) = identity {
                    one(identity);
                }
            }
            Self::Call { arguments, .. }
            | Self::Collection {
                elements: arguments,
                ..
            } => arguments.iter_mut().for_each(one),
            Self::Population {
                condition, body, ..
            } => {
                condition.iter_mut().for_each(one);
                body.iter_mut().for_each(one);
            }
            Self::Seq {
                low, high, body, ..
            } => {
                one(low);
                one(high);
                one(body);
            }
            Self::Dispatch {
                receiver,
                arguments,
                ..
            } => {
                one(receiver);
                arguments.iter_mut().for_each(one);
            }
            Self::Record { fields, .. } => {
                for (_, initializer) in fields {
                    if let FieldInitializer::Value(value) = initializer {
                        one(value);
                    }
                }
            }
            Self::Map { entries } => {
                entries.iter_mut().for_each(|(key, value)| {
                    one(key);
                    one(value);
                });
            }
            #[cfg(seam_probe)]
            Self::__SeamProbe => unreachable!("never constructed outside the probe build"),
        }
    }
}

/// One value expression: an arena of [`ExprNode`]s, each stored after its
/// children, with the root last (ADR-030 D-4.2, FR-257).
///
/// Children are named by [`ExprId`], so `Clone`, `PartialEq` and `Drop`
/// run over one flat vector and never recurse, however deep the tree, and
/// [`fmt::Debug`] renders the tree over the walker toolkit's explicit
/// stack. A bottom-up computation is one forward loop over [`Self::iter`].
///
/// Build one with [`ExpressionBuilder`], or compose one from subtrees with
/// the constructors below (`Expression::binary`, `Expression::name`, ...).
/// Every constructor keeps the invariant that each node names only nodes
/// stored before it and the root is the last node.
#[derive(Clone, Eq, PartialEq)]
pub struct Expression {
    /// Never empty: the root is the last node.
    nodes: Vec<ExprNode>,
}

/// A node of an [`Expression`] together with the arena it lives in, so its
/// children can be reached.
#[derive(Clone, Copy)]
pub struct ExprRef<'a> {
    tree: &'a Expression,
    id: ExprId,
    node: &'a ExprNode,
}

impl<'a> ExprRef<'a> {
    /// This node's id in its arena.
    pub fn id(self) -> ExprId {
        self.id
    }

    /// The node's payload.
    pub fn node(self) -> &'a ExprNode {
        self.node
    }

    /// The arena this node lives in.
    pub fn tree(self) -> &'a Expression {
        self.tree
    }

    /// The node `id` names in this node's arena.
    ///
    /// # Panics
    ///
    /// When `id` is from another arena and past this one's last node.
    pub fn at(self, id: ExprId) -> ExprRef<'a> {
        self.tree.at(id)
    }

    /// The direct subexpressions, in location-index order
    /// ([`ExprNode::children`]).
    pub fn children(self) -> Vec<ExprRef<'a>> {
        self.node
            .children()
            .into_iter()
            .map(|id| self.at(id))
            .collect()
    }

    /// Whether this subtree and `other`, of any arena, are the same
    /// expression: equal node payloads, child for child. The nodes'
    /// positions in their arenas play no part; a payload that records the
    /// span of a type it names (a conversion's target, an accumulation's or
    /// a count's result type) compares that span as part of the payload.
    /// Field-member source-token spans are diagnostic locations and do not
    /// participate in expression equality.
    /// Runs on an explicit stack, so a deep tree compares in constant
    /// native stack.
    pub fn same_tree(self, other: ExprRef<'_>) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            let (mut left_node, mut right_node) = (left.node.clone(), right.node.clone());
            left_node.shift_children(|_| ExprId(0));
            right_node.shift_children(|_| ExprId(0));
            if let ExprNode::Field { member_span, .. } = &mut left_node {
                *member_span = None;
            }
            if let ExprNode::Field { member_span, .. } = &mut right_node {
                *member_span = None;
            }
            if left_node != right_node {
                return false;
            }
            let (left_children, right_children) = (left.children(), right.children());
            if left_children.len() != right_children.len() {
                return false;
            }
            pending.extend(left_children.into_iter().zip(right_children));
        }
        true
    }

    /// Whether these subtrees are structurally equal, polling `bounds` while
    /// comparing nodes so an exact comparison remains interruptible.
    pub fn same_tree_bounded(
        self,
        other: ExprRef<'_>,
        bounds: &filament_exact::Bounds,
    ) -> Result<bool, filament_exact::Stop> {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            bounds.poll()?;
            let (mut left_node, mut right_node) = (left.node.clone(), right.node.clone());
            left_node.shift_children(|_| ExprId(0));
            right_node.shift_children(|_| ExprId(0));
            if let ExprNode::Field { member_span, .. } = &mut left_node {
                *member_span = None;
            }
            if let ExprNode::Field { member_span, .. } = &mut right_node {
                *member_span = None;
            }
            if left_node != right_node {
                return Ok(false);
            }
            let (left_children, right_children) = (left.children(), right.children());
            if left_children.len() != right_children.len() {
                return Ok(false);
            }
            pending.extend(left_children.into_iter().zip(right_children));
        }
        Ok(true)
    }
}

impl fmt::Debug for ExprRef<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        render(self.tree, self.id, f)
    }
}

impl Expression {
    /// A tree of the one childless `node`.
    fn single(node: ExprNode) -> Self {
        Self { nodes: vec![node] }
    }

    /// `true` or `false`.
    pub fn boolean(value: bool) -> Self {
        Self::single(ExprNode::Boolean(value))
    }

    /// `absent`, the absent option.
    pub fn absent() -> Self {
        Self::single(ExprNode::Absent)
    }

    /// An integer literal.
    pub fn integer(value: impl Into<IntegerLiteral>) -> Self {
        Self::single(ExprNode::Integer(value.into()))
    }

    /// The exact bits of a `float32(bits: ..)` value literal.
    pub fn float32_bits(bits: u32) -> Self {
        Self::single(ExprNode::Float32(bits))
    }

    /// The exact bits of a `float64(bits: ..)` value literal.
    pub fn float64_bits(bits: u64) -> Self {
        Self::single(ExprNode::Float64(bits))
    }

    /// A quoted text literal holding the decoded scalar sequence `text`,
    /// spelled as the canonical quoted text of `text`.
    pub fn string(text: impl Into<String>) -> Self {
        Self::single(ExprNode::String(StringLiteral::from_text(text)))
    }

    /// `rational(numerator, denominator)`.
    pub fn rational(numerator: IntegerLiteral, denominator: IntegerLiteral) -> Self {
        Self::single(ExprNode::Rational(numerator, denominator))
    }

    /// `decimal(coefficient, scale)`.
    pub fn decimal(coefficient: IntegerLiteral, scale: u32) -> Self {
        Self::single(ExprNode::DecimalValue {
            coefficient,
            scale,
            spelling: DecimalSpellingKind::DecimalConstructor,
        })
    }

    /// A quantity literal such as `5 ms` (FR-393).
    pub fn quantity(quantity: QuantityForm) -> Self {
        Self::single(ExprNode::Quantity(quantity))
    }

    /// A name.
    pub fn name(name: impl Into<String>) -> Self {
        Self::single(ExprNode::Name(NameForm::synthetic(name.into())))
    }

    /// `self`.
    pub fn self_ref() -> Self {
        Self::single(ExprNode::SelfRef)
    }

    /// `result`.
    pub fn result() -> Self {
        Self::single(ExprNode::Result)
    }

    /// `let name = value in body`.
    pub fn let_in(name: impl Into<String>, value: Self, body: Self) -> Self {
        let name = name.into();
        Self::compose([value, body], |[value, body]| ExprNode::Let {
            name,
            annotation: None,
            value,
            body,
        })
    }

    /// `let name: annotation = value in body`.
    pub fn let_in_annotated(
        name: impl Into<String>,
        annotation: TypeForm,
        value: Self,
        body: Self,
    ) -> Self {
        let name = name.into();
        Self::compose([value, body], |[value, body]| ExprNode::Let {
            name,
            annotation: Some(annotation),
            value,
            body,
        })
    }

    /// `if condition then then else otherwise`.
    pub fn if_then_else(condition: Self, then: Self, otherwise: Self) -> Self {
        Self::compose(
            [condition, then, otherwise],
            |[condition, then, otherwise]| ExprNode::If {
                condition,
                then,
                otherwise,
            },
        )
    }

    /// `left operator right`.
    pub fn binary(operator: BinaryOperator, left: Self, right: Self) -> Self {
        Self::compose([left, right], |[left, right]| ExprNode::Binary {
            operator,
            left,
            right,
        })
    }

    /// `-operand`.
    pub fn negate(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Negate(operand))
    }

    /// `base ^ exponent`.
    pub fn power(base: Self, exponent: IntegerLiteral) -> Self {
        Self::compose([base], |[base]| ExprNode::Power { base, exponent })
    }

    /// `not operand`.
    pub fn logical_not(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Not(operand))
    }

    /// `operand.field`.
    pub fn field(operand: Self, field: impl Into<String>) -> Self {
        let field = field.into();
        Self::compose([operand], |[operand]| ExprNode::Field {
            operand,
            field,
            member_span: None,
        })
    }

    /// `present(operand)`.
    pub fn present(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Present(operand))
    }

    /// `value(operand)`.
    pub fn value(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Value(operand))
    }

    /// `deref(operand)`.
    pub fn deref(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Deref(operand))
    }

    /// `ref(operand)`.
    pub fn place_ref(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Ref(operand))
    }

    /// `pre(operand)`.
    pub fn pre(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Pre(operand))
    }

    /// `read @ trace`.
    #[implements("FR-171-AC-1")]
    pub fn indexed(read: Self, trace: impl Into<String>) -> Self {
        let trace = trace.into();
        Self::compose([read], |[read]| ExprNode::Indexed { read, trace })
    }

    /// `stutter`.
    pub fn stutter() -> Self {
        Self::single(ExprNode::Stutter)
    }

    /// `trace.step.<label>`.
    #[implements("FR-171-AC-1")]
    pub fn step_label(trace: impl Into<String>, label: StepLabelForm) -> Self {
        Self::single(ExprNode::StepLabel {
            trace: trace.into(),
            label,
        })
    }

    /// `flatten(operand)`.
    pub fn flatten(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Flatten(operand))
    }

    /// `dropFirst(operand)`.
    pub fn drop_first(operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::DropFirst(operand))
    }

    /// `removeOne(collection, item)`.
    pub fn remove_one(collection: Self, item: Self) -> Self {
        Self::compose([collection, item], |[collection, item]| {
            ExprNode::RemoveOne { collection, item }
        })
    }

    /// `size<N>(operand)` or `size(operand)`.
    pub fn size(operand: Self, type_argument: Option<TypeForm>) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Size {
            operand,
            type_argument,
        })
    }

    /// `name(arguments)`.
    pub fn call(name: impl Into<String>, arguments: Vec<Self>) -> Self {
        let name = name.into();
        let mut nodes = Vec::new();
        let arguments = arguments
            .into_iter()
            .map(|argument| append(&mut nodes, argument))
            .collect();
        nodes.push(ExprNode::Call {
            name: NameForm::synthetic(name),
            arguments,
        });
        Self { nodes }
    }

    /// `name { field: value, ... }`, where a `None` value is `null`.
    pub fn record(name: impl Into<String>, fields: Vec<(String, Option<Self>)>) -> Self {
        let name = NameForm::synthetic(name.into());
        let mut nodes = Vec::new();
        let fields = fields
            .into_iter()
            .map(|(field, value)| {
                let initializer = match value {
                    Some(value) => FieldInitializer::Value(append(&mut nodes, value)),
                    None => FieldInitializer::Null,
                };
                (field, initializer)
            })
            .collect();
        nodes.push(ExprNode::Record { name, fields });
        Self { nodes }
    }

    /// `kind[elements]`.
    pub fn collection(kind: CollectionKind, elements: Vec<Self>) -> Self {
        let mut nodes = Vec::new();
        let elements = elements
            .into_iter()
            .map(|element| append(&mut nodes, element))
            .collect();
        nodes.push(ExprNode::Collection { kind, elements });
        Self { nodes }
    }

    /// `map[key -> value, ...]`.
    #[implements("FSpec-FR-144-AC-35")]
    pub fn map(entries: Vec<(Self, Self)>) -> Self {
        let mut nodes = Vec::new();
        let entries = entries
            .into_iter()
            .map(|(key, value)| (append(&mut nodes, key), append(&mut nodes, value)))
            .collect();
        nodes.push(ExprNode::Map { entries });
        Self { nodes }
    }

    /// `convert<target>(operand)`.
    pub fn convert(target: TypeForm, operand: Self) -> Self {
        Self::compose([operand], |[operand]| ExprNode::Convert { target, operand })
    }

    /// `query(binder in source: body)`.
    pub fn query(query: BinderQuery, binder: impl Into<String>, source: Self, body: Self) -> Self {
        let binder = binder.into();
        Self::compose([source, body], |[source, body]| ExprNode::Query {
            query,
            binder,
            source,
            body,
        })
    }

    /// `fold<A>(accumulator, binder in source: step, identity: i)` or
    /// `reduce<A>(accumulator, binder in source: step)`, `A` being
    /// `accumulator_type`.
    pub fn accumulate(
        form: Accumulation,
        accumulator_type: DeclaredName,
        accumulator: impl Into<String>,
        binder: impl Into<String>,
        source: Self,
        step: Self,
        identity: Option<Self>,
    ) -> Self {
        let mut nodes = Vec::new();
        let source = append(&mut nodes, source);
        let step = append(&mut nodes, step);
        let identity = identity.map(|identity| append(&mut nodes, identity));
        nodes.push(ExprNode::Accumulate {
            form,
            accumulator_type: accumulator_type.name,
            accumulator_type_span: accumulator_type.span,
            accumulator: accumulator.into(),
            binder: binder.into(),
            source,
            step,
            identity,
        });
        Self { nodes }
    }

    /// `count<N>(binder in source: predicate)`, `N` being `result_type`.
    pub fn count(
        result_type: DeclaredName,
        binder: impl Into<String>,
        source: Self,
        predicate: Self,
    ) -> Self {
        let binder = binder.into();
        Self::compose([source, predicate], |[source, predicate]| ExprNode::Count {
            result_type: result_type.name,
            result_type_span: result_type.span,
            binder,
            source,
            predicate,
        })
    }

    /// `sum<N>(binder in source: summand)`, `N` being `result_type`.
    pub fn sum(
        result_type: DeclaredName,
        binder: impl Into<String>,
        source: Self,
        summand: Self,
    ) -> Self {
        let binder = binder.into();
        Self::compose([source, summand], |[source, summand]| ExprNode::Sum {
            result_type: Some(result_type.name),
            result_type_span: Some(result_type.span),
            binder,
            source,
            summand,
        })
    }

    /// `form(binder in population where condition [: body])` over a
    /// concrete population (FR-139). `body` is the operand of `sum` and
    /// `only`.
    pub fn population_form(
        form: PopulationForm,
        binder: impl Into<String>,
        population: DeclaredName,
        condition: Option<Self>,
        body: Option<Self>,
    ) -> Self {
        let mut nodes = Vec::new();
        let condition = condition.map(|condition| append(&mut nodes, condition));
        let body = body.map(|body| append(&mut nodes, body));
        nodes.push(ExprNode::Population {
            form,
            binder: binder.into(),
            population: population.name,
            population_span: population.span,
            condition,
            body,
        });
        Self { nodes }
    }

    /// `seq(binder in low .. high: body)` (FR-139).
    pub fn seq(binder: impl Into<String>, low: Self, high: Self, body: Self) -> Self {
        let binder = binder.into();
        Self::compose([low, high, body], |[low, high, body]| ExprNode::Seq {
            binder,
            low,
            high,
            body,
        })
    }

    /// `contains(collection, item)`.
    pub fn contains(collection: Self, item: Self) -> Self {
        Self::compose([collection, item], |[collection, item]| {
            ExprNode::Contains { collection, item }
        })
    }

    /// `place[selector]`.
    pub fn select(place: Self, selector: Self) -> Self {
        Self::compose([place, selector], |[place, selector]| ExprNode::Select {
            place,
            selector,
        })
    }

    /// `operand[index]`.
    pub fn index(operand: Self, index: Self) -> Self {
        Self::compose([operand, index], |[operand, index]| ExprNode::Index {
            operand,
            index,
        })
    }

    /// `allInstances<target>(population)`.
    pub fn all_instances(target: TypeForm, population: Self) -> Self {
        Self::compose([population], |[population]| ExprNode::AllInstances {
            target,
            population,
        })
    }

    /// `lookup<target>(population, reference) absent absence`.
    pub fn lookup(
        target: TypeForm,
        population: Self,
        reference: Self,
        absence: AbsenceMode,
    ) -> Self {
        Self::compose([population, reference], |[population, reference]| {
            ExprNode::Lookup {
                target,
                population,
                reference,
                absence,
            }
        })
    }

    /// `receiver.member(arguments)`.
    pub fn dispatch(receiver: Self, member: impl Into<String>, arguments: Vec<Self>) -> Self {
        let mut nodes = Vec::new();
        let receiver = append(&mut nodes, receiver);
        let arguments = arguments
            .into_iter()
            .map(|argument| append(&mut nodes, argument))
            .collect();
        nodes.push(ExprNode::Dispatch {
            receiver,
            member: member.into(),
            arguments,
        });
        Self { nodes }
    }

    /// `reaches(source, target, edge)`.
    pub fn reaches(source: Self, target: Self, edge: impl Into<String>, edge_span: Span) -> Self {
        let edge = edge.into();
        Self::compose([source, target], |[source, target]| ExprNode::Reaches {
            source,
            target,
            edge,
            edge_span,
        })
    }

    /// The tree whose root `node` takes `children`, each appended in order.
    fn compose<const N: usize>(
        children: [Self; N],
        node: impl FnOnce([ExprId; N]) -> ExprNode,
    ) -> Self {
        let mut nodes = Vec::with_capacity(children.iter().map(Self::len).sum::<usize>() + 1);
        let ids = children.map(|child| append(&mut nodes, child));
        nodes.push(node(ids));
        Self { nodes }
    }

    /// The root node.
    pub fn root(&self) -> ExprRef<'_> {
        self.at(ExprId(self.nodes.len().saturating_sub(1)))
    }

    /// The root's id: the last node's.
    pub fn root_id(&self) -> ExprId {
        ExprId(self.nodes.len().saturating_sub(1))
    }

    /// The root node's payload.
    pub fn root_node(&self) -> &ExprNode {
        self.root().node()
    }

    /// The node `id` names, or `None` when `id` is past this arena's last
    /// node.
    pub fn get(&self, id: ExprId) -> Option<ExprRef<'_>> {
        self.nodes.get(id.0).map(|node| ExprRef {
            tree: self,
            id,
            node,
        })
    }

    /// The node `id` names.
    ///
    /// # Panics
    ///
    /// When `id` is from another arena and past this one's last node.
    pub fn at(&self, id: ExprId) -> ExprRef<'_> {
        ExprRef {
            tree: self,
            id,
            node: &self.nodes[id.0],
        }
    }

    /// The number of nodes.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Always `false`: an expression has at least its root.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// A copy of this tree with each node's payload rewritten by `respell`,
    /// which is handed each node (children first) and a copy of its payload
    /// to change in place: a name, a binder, an operator. The tree's shape
    /// never changes: a rewrite that names other children than the node did
    /// refuses the whole copy with [`ShapeChanged`], naming that node.
    pub fn respelled(
        &self,
        mut respell: impl FnMut(ExprRef<'_>, &mut ExprNode),
    ) -> Result<Self, ShapeChanged> {
        let nodes = self
            .iter()
            .map(|node| {
                let mut copy = node.node().clone();
                respell(node, &mut copy);
                if copy.children() == node.node().children() {
                    Ok(copy)
                } else {
                    Err(ShapeChanged(node.id()))
                }
            })
            .collect::<Result<_, _>>()?;
        Ok(Self { nodes })
    }

    /// A copy of this tree with the names its nodes read and bind
    /// respelled by `respell`, which is handed each node's id (children
    /// first) and that node's [`Spellings`]. It reaches no child id, so the
    /// copy always has this tree's shape. Case member selectors and arm
    /// binder declarations remain authored; their body references are
    /// visited as ordinary child name nodes (FR-313).
    pub fn respell_names(&self, mut respell: impl FnMut(ExprId, Spellings<'_>)) -> Self {
        let nodes = self
            .nodes
            .iter()
            .enumerate()
            .map(|(index, node)| {
                let mut copy = node.clone();
                respell(ExprId(index), copy.spellings_mut());
                copy
            })
            .collect();
        Self { nodes }
    }

    /// The tree under `root`, with each node `leaves` names replaced,
    /// together with its descendants, by the childless node it maps to.
    /// Nodes keep their relative order, so the copy is numbered children
    /// first as every tree is. `None` when `root` or a leaf is no node of
    /// this arena, or a replacement has children.
    pub fn cut(&self, root: ExprId, leaves: &BTreeMap<ExprId, ExprNode>) -> Option<Self> {
        self.cut_removing(root, leaves, &BTreeSet::new())
    }

    /// [`Self::cut`], with each node of `removed` dropped together with its
    /// descendants: a removed node must be the value of a record literal's
    /// field initializer, and that initializer is dropped from the literal.
    /// `None` as for [`Self::cut`], or when a removed node is no such value.
    pub fn cut_removing(
        &self,
        root: ExprId,
        leaves: &BTreeMap<ExprId, ExprNode>,
        removed: &BTreeSet<ExprId>,
    ) -> Option<Self> {
        if leaves.values().any(|leaf| !leaf.children().is_empty()) {
            return None;
        }
        let mut kept = Vec::new();
        let mut dropped = 0;
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            let node = self.nodes.get(id.0)?;
            kept.push(id);
            if leaves.contains_key(&id) {
                continue;
            }
            for child in node.children() {
                if !removed.contains(&child) {
                    pending.push(child);
                    continue;
                }
                let ExprNode::Record { fields, .. } = node else {
                    return None;
                };
                if !fields
                    .iter()
                    .any(|(_, value)| *value == FieldInitializer::Value(child))
                {
                    return None;
                }
                dropped += 1;
            }
        }
        if dropped != removed.len() {
            return None;
        }
        kept.sort_unstable();
        let mut renumbered = vec![None; self.nodes.len()];
        for (new, old) in kept.iter().enumerate() {
            renumbered[old.0] = Some(ExprId(new));
        }
        let nodes = kept
            .iter()
            .map(|id| match leaves.get(id) {
                Some(leaf) => leaf.clone(),
                None => {
                    let mut copy = self.nodes[id.0].clone();
                    if let ExprNode::Record { fields, .. } = &mut copy {
                        fields.retain(|(_, value)| match value {
                            FieldInitializer::Value(child) => !removed.contains(child),
                            FieldInitializer::Null => true,
                        });
                    }
                    copy.shift_children(|child| renumbered[child.0].unwrap_or(ExprId(usize::MAX)));
                    copy
                }
            })
            .collect();
        Some(Self { nodes })
    }

    /// The tree under `root`, each node `grafts` names replaced, with its
    /// descendants, by the whole tree it maps to. Nodes keep their relative
    /// order and each grafted tree its own, so the copy is numbered children
    /// first as every tree is. `None` when `root` is no node of this arena or
    /// a grafted tree is malformed.
    pub fn graft(&self, root: ExprId, grafts: &BTreeMap<ExprId, &Expression>) -> Option<Self> {
        /// One source node to copy, and whether its children are copied.
        struct Pending<'a> {
            tree: &'a Expression,
            id: ExprId,
            expanded: bool,
        }
        let mut nodes: Vec<ExprNode> = Vec::new();
        // The new id of each copied node whose parent is not yet copied, in
        // copy order: a node's children are the last of them when it is
        // copied.
        let mut done: Vec<ExprId> = Vec::new();
        let mut pending = vec![Pending {
            tree: self,
            id: root,
            expanded: false,
        }];
        while let Some(Pending { tree, id, expanded }) = pending.pop() {
            let (tree, id) = match grafts.get(&id) {
                Some(grafted) if !expanded && std::ptr::eq(tree, self) => {
                    (*grafted, grafted.root_id())
                }
                _ => (tree, id),
            };
            let node = tree.nodes.get(id.0)?;
            let children = node.children();
            if !expanded {
                pending.push(Pending {
                    tree,
                    id,
                    expanded: true,
                });
                for child in children.into_iter().rev() {
                    pending.push(Pending {
                        tree,
                        id: child,
                        expanded: false,
                    });
                }
                continue;
            }
            let first = done.len().checked_sub(children.len())?;
            let renumbered: BTreeMap<ExprId, ExprId> =
                children.into_iter().zip(done.drain(first..)).collect();
            let mut copy = node.clone();
            copy.shift_children(|child| {
                renumbered
                    .get(&child)
                    .copied()
                    .unwrap_or(ExprId(usize::MAX))
            });
            done.push(ExprId(nodes.len()));
            nodes.push(copy);
        }
        Some(Self { nodes })
    }

    /// Every node with its id, each after its children, the root last.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = ExprRef<'_>> + '_ {
        self.nodes.iter().enumerate().map(|(index, node)| ExprRef {
            tree: self,
            id: ExprId(index),
            node,
        })
    }

    /// Fold each arena node once in ascending id order, after folding its
    /// children. The callback receives the node and a slice of its children's
    /// results in [`ExprNode::children`] order; the returned value for the
    /// root is the result of the fold.
    ///
    /// The traversal uses a forward pass over the arena and does not recurse
    /// with expression depth. It clones each child result into the callback's
    /// ordered slice, so `T` must be `Clone`. Stack safety of the callback and
    /// of dropping `T` is the caller's responsibility.
    #[implements("FR-356-AC-13")]
    pub fn fold<T: Clone>(&self, mut fold_node: impl FnMut(ExprRef<'_>, &[T]) -> T) -> T {
        let mut results: Vec<T> = Vec::with_capacity(self.nodes.len());
        for (index, node) in self.nodes.iter().enumerate() {
            let child_results: Vec<T> = node
                .children()
                .into_iter()
                .map(|child| results[child.index()].clone())
                .collect();
            let expression = ExprRef {
                tree: self,
                id: ExprId(index),
                node,
            };
            results.push(fold_node(expression, &child_results));
        }
        results.pop().expect("an expression always has a root node")
    }

    /// Whether this tree contains an IEEE bit-pattern literal.
    pub fn contains_ieee_literal(&self) -> bool {
        self.iter().any(|expression| {
            matches!(
                expression.node(),
                ExprNode::Float32(_) | ExprNode::Float64(_)
            )
        })
    }
}

/// Append `tree`'s nodes to `nodes`, shifting every child id past the nodes
/// already there, and return the id of `tree`'s root.
fn append(nodes: &mut Vec<ExprNode>, tree: Expression) -> ExprId {
    let offset = nodes.len();
    nodes.extend(tree.nodes.into_iter().map(|mut node| {
        node.shift_children(|id| ExprId(id.0 + offset));
        node
    }));
    ExprId(nodes.len().saturating_sub(1))
}

impl fmt::Debug for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        render(self, self.root_id(), f)
    }
}

/// Render the subtree under `root` as nested text: each node's payload,
/// then its children in brackets. Runs on the walker toolkit's explicit
/// stack, so a deep tree formats in constant native stack.
fn render(tree: &Expression, root: ExprId, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    struct Render<'t, 'f, 'g> {
        tree: &'t Expression,
        f: &'f mut fmt::Formatter<'g>,
        #[cfg(test)]
        gauge: crate::syntax::stack_peak::Gauge,
    }
    impl filament_walk::Walk for Render<'_, '_, '_> {
        /// A node to render, and whether it is its parent's first child.
        type Node = (ExprId, bool);
        /// Whether the node opened a child list to close on exit.
        type Frame = bool;
        type Stop = fmt::Error;

        fn enter(
            &mut self,
            (id, first): (ExprId, bool),
            children: &mut filament_walk::Children<'_, (ExprId, bool)>,
        ) -> ControlFlow<fmt::Error, bool> {
            let write = |result: fmt::Result| match result {
                Ok(()) => ControlFlow::Continue(()),
                Err(error) => ControlFlow::Break(error),
            };
            if !first {
                write(self.f.write_str(", "))?;
            }
            let Some(node) = self.tree.get(id) else {
                return ControlFlow::Break(fmt::Error);
            };
            write(write!(self.f, "{id:?} {:?}", node.node()))?;
            let ids = node.node().children();
            let opened = !ids.is_empty();
            if opened {
                write(self.f.write_str(" ["))?;
            }
            #[cfg(test)]
            self.gauge.enter(ids.len());
            children.extend(
                ids.into_iter()
                    .enumerate()
                    .map(|(index, child)| (child, index == 0)),
            );
            ControlFlow::Continue(opened)
        }

        fn exit(&mut self, opened: bool) -> ControlFlow<fmt::Error> {
            #[cfg(test)]
            self.gauge.exit();
            if opened {
                if let Err(error) = self.f.write_str("]") {
                    return ControlFlow::Break(error);
                }
            }
            ControlFlow::Continue(())
        }
    }
    let mut render = Render {
        tree,
        f,
        #[cfg(test)]
        gauge: crate::syntax::stack_peak::Gauge::new("expression_debug"),
    };
    match filament_walk::walk(&mut render, (root, true)) {
        ControlFlow::Continue(()) => Ok(()),
        ControlFlow::Break(error) => Err(error),
    }
}

/// The names one expression node writes, each writable, and no child id:
/// what [`Expression::respell_names`] hands its closure.
#[derive(Debug)]
pub struct Spellings<'n> {
    /// The name a `Name` node reads; `None` for every other node.
    pub reference: Option<&'n mut NameForm>,
    /// The names the node binds, in [`ExprNode::binders`] order.
    pub binders: Vec<&'n mut String>,
}

/// [`Expression::respelled`]'s rewrite of this node named other children
/// than the node has.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ShapeChanged(pub ExprId);

impl fmt::Display for ShapeChanged {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a respelling changed the children of expression node {}",
            self.0.index()
        )
    }
}

impl std::error::Error for ShapeChanged {}

/// Builds an [`Expression`] node by node, children first. Every node but
/// the root is the child of exactly one later node, so what it builds is a
/// tree.
#[derive(Clone, Debug, Default)]
pub struct ExpressionBuilder {
    nodes: Vec<ExprNode>,
    /// Whether each stored node is already some later node's child.
    claimed: Vec<bool>,
}

/// Why an [`ExpressionBuilder`] refused a node or a build.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TreeRefusal {
    /// A pushed node named a child the builder has not stored.
    UnknownChild(ExprId),
    /// A pushed node named a child that another node, or this node
    /// already, names.
    ClaimedTwice(ExprId),
    /// The build found this node, not the last, with no parent.
    Unclaimed(ExprId),
    /// The build found no node to be the root.
    Empty,
}

impl fmt::Display for TreeRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownChild(id) => {
                write!(f, "expression node {} is not built yet", id.index())
            }
            Self::ClaimedTwice(id) => {
                write!(f, "expression node {} already has a parent", id.index())
            }
            Self::Unclaimed(id) => {
                write!(
                    f,
                    "expression node {} has no parent and is not the root",
                    id.index()
                )
            }
            Self::Empty => f.write_str("an expression needs at least its root"),
        }
    }
}

impl std::error::Error for TreeRefusal {}

impl ExpressionBuilder {
    /// An empty builder.
    pub fn new() -> Self {
        Self::default()
    }

    /// Store `node` after every node already stored and return its id.
    /// Refused when `node` names a child this builder has not stored, or
    /// one that already has a parent.
    pub fn push(&mut self, node: ExprNode) -> Result<ExprId, TreeRefusal> {
        let children = node.children();
        for (position, child) in children.iter().enumerate() {
            match self.claimed.get(child.0) {
                None => return Err(TreeRefusal::UnknownChild(*child)),
                Some(true) => return Err(TreeRefusal::ClaimedTwice(*child)),
                Some(false) if children[..position].contains(child) => {
                    return Err(TreeRefusal::ClaimedTwice(*child));
                }
                Some(false) => {}
            }
        }
        for child in &children {
            self.claimed[child.0] = true;
        }
        let next = self.nodes.len();
        self.nodes.push(node);
        self.claimed.push(false);
        Ok(ExprId(next))
    }

    /// Copy every node of `tree` in, after every node already stored, and
    /// return the id of its root, which has no parent yet.
    pub fn graft(&mut self, tree: Expression) -> ExprId {
        let root = append(&mut self.nodes, tree);
        self.claimed.resize(self.nodes.len(), true);
        if let Some(last) = self.claimed.last_mut() {
            *last = false;
        }
        root
    }

    /// The expression whose root is the last node stored. Refused when no
    /// node is stored, or when a node other than the last has no parent.
    pub fn build(self) -> Result<Expression, TreeRefusal> {
        let Some((_, rest)) = self.claimed.split_last() else {
            return Err(TreeRefusal::Empty);
        };
        if let Some(orphan) = rest.iter().position(|claimed| !claimed) {
            return Err(TreeRefusal::Unclaimed(ExprId(orphan)));
        }
        Ok(Expression { nodes: self.nodes })
    }
}

/// `function name using V(parameters): result pure [decreases(measure)] {
/// body }`.
///
/// Also used for a checked FR-151 dispatch candidate's own body or effective
/// precondition, so both share the FR-146 call-graph and termination
/// machinery: [`clause_kind`](Self::clause_kind) then reads
/// [`ClauseKind::Precondition`] instead of the default
/// [`ClauseKind::Body`], since a dispatched call is admitted inside a
/// precondition but not inside an operation body (TC-196 D06/D07/D08).
///
/// `clause_kind` and `callable_by_name` are private fields, read through
/// [`Self::clause_kind`] and [`Self::callable_by_name`]: neither is a bare
/// mutable field a caller can set independently of the other, and a
/// synthesized FR-151 dispatch candidate body or precondition clause is
/// never itself reachable through an ordinary named [`ExprNode::Call`]
/// (TC-196 D07's own restriction would otherwise be reachable by calling a
/// candidate directly instead of dispatching to it). Build one with
/// [`Self::new`] (an ordinary named function, name-callable) or
/// [`Self::clause`] (an invariant/precondition/postcondition clause, or a
/// synthesized dispatch candidate, never name-callable).
#[derive(Clone, Debug)]
pub struct FunctionDeclaration {
    /// The declared name.
    pub name: String,
    /// Parameters in order.
    pub parameters: Vec<(String, TypeForm)>,
    /// The declared result type.
    pub result: TypeForm,
    /// The `decreases` measure, when written.
    pub measure: Option<Expression>,
    /// The body.
    pub body: Expression,
    /// The clause this declaration's body is checked as. Every ordinary
    /// named function is [`ClauseKind::Body`].
    clause_kind: ClauseKind,
    /// Whether this is a `function` or a `predicate` declaration
    /// (FR-091 "Predicate form").
    kind: DeclarationKind,
    /// Whether an ordinary named [`ExprNode::Call`] elsewhere in the same
    /// package may resolve to this declaration. `false` for every
    /// FR-151 synthesized function (TC-196 D07's bypass:
    /// closing the clause-kind restriction off syntax alone still leaves a
    /// candidate's body or precondition callable by plain name unless this
    /// is also `false`).
    callable_by_name: bool,
    /// The form's byte spans (FR-091-AC-10), when it was read from a source
    /// unit. A declaration built by hand or synthesized (FR-151) has none.
    spans: Option<DeclarationSpans>,
    /// Each parameter's complete declaration span, when read from source.
    parameter_spans: Option<Vec<Span>>,
    /// The `using` alias as written, when the declaration was read from a
    /// source unit (FR-091-AC-2). A declaration built by hand has none.
    using: Option<UsingAlias>,
}

/// The declaration kind of a [`FunctionDeclaration`] (FR-091 "Predicate
/// form"): every declaration other than a `predicate` is a `Function`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeclarationKind {
    /// A `function` declaration, or a synthesized function or clause.
    Function,
    /// A `predicate` declaration: a function with a `Boolean` result and an
    /// optional `decreases` measure.
    Predicate,
}

/// A declaration's `using` alias as written, with the span of the alias
/// (FR-091-AC-2). S2 resolves nothing: the assembler resolves it to one of
/// the unit's profile selections.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UsingAlias {
    /// The alias spelling.
    pub alias: String,
    /// The span of the alias.
    pub span: Span,
}

impl FunctionDeclaration {
    /// An ordinary named function: a real, name-callable declaration checked
    /// as [`ClauseKind::Body`].
    pub fn new(
        name: impl Into<String>,
        parameters: Vec<(String, TypeForm)>,
        result: TypeForm,
        measure: Option<Expression>,
        body: Expression,
    ) -> Self {
        Self {
            name: name.into(),
            parameters,
            result,
            measure,
            body,
            clause_kind: ClauseKind::Body,
            kind: DeclarationKind::Function,
            callable_by_name: true,
            spans: None,
            parameter_spans: None,
            using: None,
        }
    }

    /// This declaration with declaration kind `kind`: a `predicate`
    /// declaration is a function whose kind is [`DeclarationKind::Predicate`].
    #[must_use]
    pub fn with_kind(mut self, kind: DeclarationKind) -> Self {
        self.kind = kind;
        self
    }

    /// Whether this is a `function` or a `predicate` declaration.
    pub fn kind(&self) -> DeclarationKind {
        self.kind
    }

    /// A declaration checked as `clause_kind`, never reachable through an
    /// ordinary named [`ExprNode::Call`]: an invariant or precondition
    /// clause, or a synthesized FR-151 dispatch candidate
    /// body or effective precondition. `clause_kind` is
    /// [`DeclaredClauseKind`], not [`ClauseKind`]: admitting
    /// `ClauseKind::Postcondition` here would let any caller assembling a
    /// package hand an ordinary function `pre(...)` legality it never
    /// earned — `pre(...)` is legal only behind a real postcondition's own
    /// `pre_anchor`/population wiring
    /// (`check`'s `CheckedGraph::check_postcondition_expression`, a standalone
    /// expression check outside `PackageDeclarations::functions` entirely),
    /// which no package function has — so `DeclaredClauseKind` leaves that
    /// case unrepresentable rather than accepting it and refusing later.
    pub fn clause(
        name: impl Into<String>,
        parameters: Vec<(String, TypeForm)>,
        result: TypeForm,
        measure: Option<Expression>,
        body: Expression,
        clause_kind: DeclaredClauseKind,
    ) -> Self {
        Self {
            name: name.into(),
            parameters,
            result,
            measure,
            body,
            clause_kind: clause_kind.into(),
            kind: DeclarationKind::Function,
            callable_by_name: false,
            spans: None,
            parameter_spans: None,
            using: None,
        }
    }

    /// This declaration with its `using` alias as written (FR-091-AC-2).
    #[must_use]
    pub fn with_using(mut self, using: UsingAlias) -> Self {
        self.using = Some(using);
        self
    }

    /// The `using` alias as written, when the declaration was read from a
    /// source unit.
    pub fn using(&self) -> Option<&UsingAlias> {
        self.using.as_ref()
    }

    /// The clause this declaration's body is checked as:
    /// [`ClauseKind::Body`] for [`Self::new`], the declared kind for
    /// [`Self::clause`].
    pub fn clause_kind(&self) -> ClauseKind {
        self.clause_kind
    }

    /// Whether an ordinary named [`ExprNode::Call`] may resolve to this
    /// declaration: `true` for [`Self::new`], `false` for [`Self::clause`].
    pub fn callable_by_name(&self) -> bool {
        self.callable_by_name
    }

    /// This declaration read from a source unit, with its form's spans
    /// (FR-091-AC-10). Refused when the body spans do not have the body's
    /// shape, the measure spans the measure's, or either lies outside the
    /// declaration's span.
    pub fn with_spans(mut self, spans: DeclarationSpans) -> Result<Self, SpansMismatch> {
        spans.fit(&self.body, self.measure.as_ref())?;
        self.spans = Some(spans);
        Ok(self)
    }

    /// The form's byte spans, when it was read from a source unit and they
    /// still fit its body and measure. `body` and `measure` are public, so
    /// an edit after [`Self::with_spans`] can change the tree's shape; the
    /// spans are then withheld rather than let a path reach the wrong node.
    pub fn spans(&self) -> Option<&DeclarationSpans> {
        self.spans
            .as_ref()
            .filter(|spans| spans.fit(&self.body, self.measure.as_ref()).is_ok())
    }

    /// Attach each parameter's complete declaration span in parameter order.
    /// Every span must lie inside this declaration and contain the declared
    /// type's span. Source-less declarations carry no parameter spans.
    pub fn with_parameter_spans(mut self, spans: Vec<Span>) -> Result<Self, SpansMismatch> {
        let declaration = self
            .spans()
            .ok_or(SpansMismatch::OutsideDeclaration)?
            .declaration;
        if spans.len() != self.parameters.len()
            || spans.iter().zip(&self.parameters).any(|(span, (_, ty))| {
                span.start < declaration.start
                    || span.end > declaration.end
                    || span.start >= span.end
                    || span.start > ty.span.start
                    || span.end < ty.span.end
            })
        {
            return Err(SpansMismatch::OutsideDeclaration);
        }
        self.parameter_spans = Some(spans);
        Ok(self)
    }

    /// Each source parameter's declaration span, in parameter order.
    pub fn parameter_spans(&self) -> Option<&[Span]> {
        self.parameter_spans
            .as_deref()
            .filter(|spans| spans.len() == self.parameters.len())
    }
}

/// A declared name and the span of its identifier token.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredName {
    /// The name as written.
    pub name: String,
    /// The span of the name's identifier.
    pub span: Span,
}

/// `type Name = T;` (FR-091 "Alias form").
#[derive(Clone, Debug)]
pub struct AliasForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The aliased type.
    pub target: TypeForm,
}

/// One `f: T;` or `f: T?;` field of a record form.
#[derive(Clone, Debug)]
pub struct RecordFieldForm {
    /// The field name.
    pub name: String,
    /// The field's declared type.
    pub type_form: TypeForm,
    /// Whether the field is written with the optional marker `?`.
    pub optional: bool,
}

/// `record Name { f: T; ... }` (FR-091 "Record form").
#[derive(Clone, Debug)]
pub struct RecordForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The fields in source order.
    pub fields: Vec<RecordFieldForm>,
}

/// `[abstract] object T [extends A, B] [identity (f, g)] { member* }`
/// (FR-569): a source-declared object type, its parts spelled and spanned in
/// source order and resolved by the assembler.
#[derive(Clone, Debug)]
pub struct ObjectForm {
    /// The declared type name.
    pub name: DeclaredName,
    /// The span of the `abstract` word, when written.
    pub abstract_span: Option<Span>,
    /// The `extends` supertype names, as written, in source order.
    pub extends: Vec<NameForm>,
    /// The `identity` field names, in source order.
    pub identity: Vec<DeclaredName>,
    /// The fields, populations and operations, in source order.
    pub members: Vec<ObjectMemberForm>,
    /// The span of the whole declaration.
    pub span: Span,
}

/// One member of an [`ObjectForm`].
#[derive(Clone, Debug)]
pub enum ObjectMemberForm {
    /// `f: T;` or `f: T?;`.
    Field(ObjectFieldForm),
    /// `[symmetric] population p;`.
    Population(ObjectPopulationForm),
    /// `operation op(...) ...;`.
    Operation(ObjectOperationForm),
}

/// One `f: T;` or `f: T?;` field of an [`ObjectForm`].
#[derive(Clone, Debug)]
pub struct ObjectFieldForm {
    /// The field name and the span of its identifier.
    pub name: DeclaredName,
    /// The declared type, as spelled.
    pub type_form: TypeForm,
    /// Whether the field is written with the optional marker `?`.
    pub optional: bool,
    /// The span of the whole field.
    pub span: Span,
}

/// One `[symmetric] population p;` of an [`ObjectForm`].
#[derive(Clone, Debug)]
pub struct ObjectPopulationForm {
    /// The population name and the span of its identifier.
    pub name: DeclaredName,
    /// Whether `symmetric` is written.
    pub symmetric: bool,
    /// The span of the whole member.
    pub span: Span,
}

/// `redefines T::op` of an [`ObjectOperationForm`].
#[derive(Clone, Debug)]
pub struct RedefinesForm {
    /// The ancestor type name.
    pub declaring: DeclaredName,
    /// The redefined operation's name.
    pub member: DeclaredName,
}

/// One entry of an operation's `modifies`, `creates` or `deletes` clause.
#[derive(Clone, Debug)]
pub enum FrameEntryForm {
    /// `modifies self.f`: a receiver-scoped field entry.
    ModifiesReceiver {
        /// The field name.
        field: DeclaredName,
    },
    /// `modifies f`: an every-object entry of the declaring type's field.
    ModifiesField {
        /// The field name.
        field: DeclaredName,
    },
    /// `modifies T.f`: an every-object entry of another type's field.
    ModifiesTypeField {
        /// The type name.
        object: DeclaredName,
        /// The field name.
        field: DeclaredName,
    },
    /// `creates T`.
    Creates(DeclaredName),
    /// `deletes self`, with the span of `self`.
    DeletesReceiver(Span),
    /// `deletes p` or `deletes T`.
    Deletes(DeclaredName),
}

/// One `operation op(params): R [redefines T::op] frame* ;` of an
/// [`ObjectForm`].
#[derive(Clone, Debug)]
pub struct ObjectOperationForm {
    /// The operation name and the span of its identifier.
    pub name: DeclaredName,
    /// The parameters, in order.
    pub parameters: Vec<ParameterForm>,
    /// The result type, when written.
    pub result: Option<TypeForm>,
    /// The redefined ancestor operation, when written.
    pub redefines: Option<RedefinesForm>,
    /// The frame entries of every clause, in source order.
    pub frame: Vec<FrameEntryForm>,
    /// The span of the whole member.
    pub span: Span,
}

/// `tuple Name(T, ...);` (FR-091 "Tuple form").
#[derive(Clone, Debug)]
pub struct TupleForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The element types in source order.
    pub elements: Vec<TypeForm>,
}

/// One member of an [`EnumForm`]: its case name, and its display string as
/// spelled when `= "text"` is written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumMemberForm {
    /// The case name and the span of its identifier.
    pub case: DeclaredName,
    /// The display string exactly as spelled, quotes included, with the
    /// span of the string literal; `None` when none is written. It enters
    /// no identity and no comparison (FSpec FR-141).
    pub display: Option<(String, Span)>,
}

/// `enum Name { A, B = "text" }` and `ordered enum Name { .. }` (FR-091
/// "Enum form").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumForm {
    /// The declared name.
    pub name: DeclaredName,
    /// Whether the declaration is written `ordered enum`.
    pub ordered: bool,
    /// The members in source order.
    pub members: Vec<EnumMemberForm>,
}

/// One union member, preserving authored payload positions (FR-313).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnionMemberForm {
    /// The member identifier and its span.
    pub name: DeclaredName,
    /// Payload types in source order; empty for a nullary member.
    pub payload: Vec<TypeForm>,
    /// The whole member's source span.
    pub span: Span,
}

/// A closed union declaration at S2 (FR-313).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnionForm {
    /// The union identifier and its span.
    pub name: DeclaredName,
    /// Members in source order, without semantic validation.
    pub members: Vec<UnionMemberForm>,
    /// The declaration's source span.
    pub span: Span,
}

/// An expression case arm, with arena-local body handle (FR-313).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArmForm {
    /// Bare or qualified member selector as authored.
    pub member: NameForm,
    /// Binder identifiers and spans in payload order.
    pub binders: Vec<DeclaredName>,
    /// Body in the enclosing expression arena.
    pub body: ExprId,
    /// The whole arm, including its terminating semicolon.
    pub span: Span,
}

/// An expression case, with children in the enclosing arena (FR-313).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseForm {
    /// Scrutinee in the enclosing expression arena.
    pub scrutinee: ExprId,
    /// Arms in source order, including duplicates for S3 to diagnose.
    pub arms: Vec<ArmForm>,
    /// The whole expression's source span.
    pub span: Span,
}

/// A qualified name as written, with its ordered identifier segments and span.
#[derive(Clone, Debug)]
pub struct NameForm {
    /// The name as written.
    pub name: String,
    /// The identifier segments, in source order.
    pub segments: Box<[String]>,
    /// The span of the name.
    pub span: Span,
}

// Source locations are carried for diagnostics, but they do not change the
// identity or meaning of a name. Keeping them out of equality also lets
// callers compare a parsed name with a synthesized expected form.
impl PartialEq for NameForm {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name && self.segments == other.segments
    }
}

impl Eq for NameForm {}

impl std::hash::Hash for NameForm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        self.segments.hash(state);
    }
}

impl NameForm {
    /// Construct a name form from its spelling and source span.
    pub fn new(name: impl Into<String>, span: Span) -> Self {
        let name = name.into();
        let segments = name
            .split("::")
            .map(str::to_owned)
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self {
            name,
            segments,
            span,
        }
    }

    /// Whether the source name contains a qualifier.
    pub fn is_qualified(&self) -> bool {
        self.segments.len() > 1
    }

    /// Replace the spelling of a synthesized expression name and refresh its
    /// segment values. Source forms are otherwise built from the CST.
    pub fn set_spelling(&mut self, spelling: impl Into<String>) {
        self.name = spelling.into();
        self.segments = self
            .name
            .split("::")
            .map(str::to_owned)
            .collect::<Vec<_>>()
            .into_boxed_slice();
    }

    /// Build a name form for a name synthesized without a source span.
    fn synthetic(name: String) -> Self {
        Self::new(name, Span { start: 0, end: 0 })
    }
}

impl From<String> for NameForm {
    fn from(name: String) -> Self {
        Self::synthetic(name)
    }
}

impl From<&str> for NameForm {
    fn from(name: &str) -> Self {
        Self::synthetic(name.to_owned())
    }
}

/// The operator that precedes a dimension term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TermOperator {
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
}

/// One term of a derived dimension: `Name` or `Name^-2` (FR-091 "Dimension
/// form").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DimensionTermForm {
    /// The operator before the term; `None` for the first term.
    pub operator: Option<TermOperator>,
    /// The dimension's qualified name, as written.
    pub name: NameForm,
    /// The exponent when `^` is written, with the span of the signed
    /// integer.
    pub exponent: Option<(IntegerLiteral, Span)>,
}

/// `dimension Name;` (a base dimension, no terms) or `dimension Name = T
/// * U / V;` (FR-091 "Dimension form").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DimensionForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The terms in source order; empty when no `=` is written.
    pub terms: Vec<DimensionTermForm>,
}

/// `dimension A ~ B by x U = y V;` (FR-091 "Dimension-equivalence form"):
/// the two dimension names and the two ratio terms as written, resolved,
/// reordered and reduced by nothing.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DimensionEquivalenceForm {
    /// The two dimension names, in source order.
    pub dimensions: [NameForm; 2],
    /// The two ratio terms of the `by` clause, in source order.
    pub ratio: [RatioTermForm; 2],
    /// The span of the declaration.
    pub span: Span,
}

/// One side `x U` of a dimension equivalence's `by` clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatioTermForm {
    /// The ratio number `x`.
    pub number: RatioNumberForm,
    /// The unit name `U`, as written.
    pub unit: NameForm,
    /// The span of the term.
    pub span: Span,
}

/// Which spelling a [`RatioNumberForm`] was written in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RatioNumberKind {
    /// An unsigned integer, its value over 1.
    Integer,
    /// `rational(numerator, denominator)`.
    Rational,
    /// `decimal(coefficient, scale)`.
    Decimal,
}

/// A ratio number as written: its spelling kind and its two parts
/// (numerator and denominator, or coefficient and scale).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RatioNumberForm {
    /// The spelling kind.
    pub kind: RatioNumberKind,
    /// The numerator, or the coefficient.
    pub first: IntegerLiteral,
    /// The denominator, or the scale.
    pub second: IntegerLiteral,
    /// The span of the number.
    pub span: Span,
}

/// Which spelling an [`ExactNumberForm`] was written in.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactNumberKind {
    /// `rational(numerator, denominator)`.
    Rational,
    /// `decimal(coefficient, scale)`.
    Decimal,
}

/// An exact number as written, neither reduced nor checked (FR-091 "Unit
/// form"): the assembler reduces it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactNumberForm {
    /// The spelling kind.
    pub kind: ExactNumberKind,
    /// The numerator, or the coefficient.
    pub first: IntegerLiteral,
    /// The denominator, or the scale.
    pub second: IntegerLiteral,
    /// The span of the whole exact number.
    pub span: Span,
}

/// `unit name : Dimension = scale [* target] [+ offset];` (FR-091 "Unit
/// form").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The dimension's qualified name after `:`.
    pub dimension: NameForm,
    /// The scale, the exact number after `=`.
    pub scale: ExactNumberForm,
    /// The target unit's qualified name after `*`, when written.
    pub target: Option<NameForm>,
    /// The offset, the exact number after `+`, when written.
    pub offset: Option<ExactNumberForm>,
}

/// `invariant N using p on M::T at current { e }`, `constraint N using p on
/// M::T at current { e }`, `pre N using p on M::T::op { e }` or `post N using
/// p on M::T::op { e }` (FR-102 "Outputs",
/// ADR-012 §15.2: owned by `ProtocolClause`). S2 keeps the `using` alias,
/// the model context and the operation member spelled and spanned,
/// unresolved: it resolves none of them, and neither does it check where
/// the clause may appear; the assembler and S3 do (FR-104).
#[derive(Clone, Debug)]
pub struct StateClauseForm {
    /// Invariant, constraint, precondition or postcondition.
    pub kind: StateClauseKind,
    /// The declared clause name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `model-name` (`M::T`) context, as spelled.
    pub context: NameForm,
    /// The operation member name, for a `pre` or `post` clause; `None` for
    /// an invariant.
    pub operation: Option<DeclaredName>,
    /// The body.
    pub body: Expression,
    /// The form's byte spans (FR-091-AC-10 applied to a state clause): the
    /// whole declaration's, and one per node of the body. A state clause
    /// declares no `decreases` measure, so `measure` is always `None`.
    pub spans: DeclarationSpans,
}

/// `body L using p on M::T::op (a, b) { e }` (FR-102 "Outputs", FSpec
/// FR-151): the one operation body a unit supplies for an operation
/// candidate. S2 keeps the label, the `using` alias, each segment of the
/// target name, each positional parameter name and the body expression
/// spelled and spanned, resolving none of them: the assembler and S3 resolve
/// the target to the operation's `DeclarationKey` (FR-104). The label is
/// local to the unit and is not the operation's identity.
#[derive(Clone, Debug)]
pub struct OperationBodyForm {
    /// The declared label.
    pub label: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The target name's segments as written (`model-alias`, `Type`,
    /// `operation` for a well-formed target), each with its own span.
    pub target: Vec<DeclaredName>,
    /// The span of the whole target name.
    pub target_span: Span,
    /// The receiver-less parameter names, in written order.
    pub parameters: Vec<DeclaredName>,
    /// The body.
    pub body: Expression,
    /// The form's byte spans: the whole declaration's, and one per node of
    /// the body. A body declares no `decreases` measure, so `measure` is
    /// always `None`.
    pub spans: DeclarationSpans,
}

/// `bound L on M::p [N]` (FR-380 "The declaration"): an authored finite
/// maximum for the domain-package population `p` of the model `M`. S2 keeps
/// the label, the model alias, the population name and the digits of `N`,
/// each spelled and spanned, and resolves none of them: the assembler
/// resolves the alias to a `model` declaration and `p` to a population of
/// its domain package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PopulationBoundForm {
    /// The declared label.
    pub label: DeclaredName,
    /// The model alias, as written; `None` for a source population's
    /// one-segment name.
    pub model: Option<DeclaredName>,
    /// The population name, as written.
    pub population: DeclaredName,
    /// The digits of `N` exactly as written; the assembler reads them.
    pub maximum: DeclaredName,
    /// The span of the bracketed `[N]`.
    pub bracketed: Span,
    /// The span of the whole declaration.
    pub span: Span,
}

/// One segment of a `NodeReference`, exactly as written: its text and the
/// span of that segment alone (FR-112 "Outputs"). `Main::Applied` has two
/// segments, `Tried` has one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnchorSegment {
    /// The segment's text, unjoined from its neighbors.
    pub text: String,
    /// The span of this segment alone.
    pub span: Span,
}

/// A protocol node reference's segments in source order, with the span of
/// the whole reference (FR-112 "Outputs"). S2 keeps the segments exactly as
/// written: it does not join them into one qualified string, drop a
/// segment, or read a segment as a display name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AnchorForm {
    /// The reference's segments, in source order.
    pub segments: Vec<AnchorSegment>,
    /// The span of the whole reference.
    pub span: Span,
}

/// One named control that lexically encloses a scoped anchor's reference
/// (FR-112 "Outputs"): a `sequence`, `choice`, `parallel`, `branch`,
/// `case` or `repeat`'s own declared name, with the span of that name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopeName {
    /// The enclosing control's declared name.
    pub name: String,
    /// The span of that name's identifier.
    pub span: Span,
}

/// The index of one [`ScopeEntry`] in its protocol's
/// [`ProtocolDeclarationForm::scopes`] arena. `None` in a `scope` field is
/// the protocol's empty top-level scope.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ScopeId(pub(crate) usize);

impl ScopeId {
    /// This scope's index in [`ProtocolDeclarationForm::scopes`].
    pub fn index(self) -> usize {
        self.0
    }
}

/// One named control's scope: its own name and the scope that encloses it.
/// A chain of named controls shares each enclosing entry, so a protocol of
/// any nesting depth stores each scope once rather than copying the whole
/// enclosing path into every anchor, declaration and binder (ADR-030).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopeEntry {
    /// The control whose name opens this scope.
    pub name: ScopeName,
    /// The enclosing scope; `None` when this scope sits directly in the
    /// protocol's top level.
    pub parent: Option<ScopeId>,
}

/// Which reference position a [`ScopedAnchorForm`] fills (FR-112
/// "Outputs").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnchorSite {
    /// The `NodeReference` after `of` in a `receive` event node.
    ReceiveOf,
    /// The `NodeReference` after `of` in an `effect` event node.
    EffectOf,
    /// The `NodeReference` after `for` in an `event` node.
    EventFor,
    /// The `NodeReference` after `after` in an `await` control.
    AwaitAfter,
    /// The `NodeReference` after `for` in a `compensate` declaration.
    CompensateFor,
    /// The `NodeReference` after `commit` in a `compensate` declaration,
    /// when it is not `never`.
    CompensateCommit,
}

/// One protocol node reference and the lexical control scope it is written
/// in (FR-112, ADR-012 §12.2 Form row). A scoped anchor is a clause of its
/// construct with its own refusal causes (FR-113), so it is a typed
/// subnode, not a string kept inside the construct's form. It is
/// represented only inside S2 and S3: it has no `CheckedClauseKind`
/// variant and no checked-package/v2 node. S2 records the reference and
/// where it was written; it resolves nothing (FR-113 is S3's job).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedAnchorForm {
    /// Which reference position this anchor fills.
    pub site: AnchorSite,
    /// The reference itself, as written.
    pub anchor: AnchorForm,
    /// The innermost named control enclosing the reference;
    /// [`ProtocolDeclarationForm::scope_names`] lists the whole path,
    /// outermost first, from the protocol's `run` control. `None` for a
    /// reference in a protocol-level requirement (a `compensate`
    /// declaration).
    pub scope: Option<ScopeId>,
    /// The channel the owning `receive` event node is written `via`, for a
    /// `receive-of` anchor (FR-113's channel-mismatch check); `None` for
    /// every other site.
    pub channel: Option<String>,
    /// The index into [`ProtocolDeclarationForm::declarations`] of the node
    /// that writes the reference: the `receive`, `effect`, `event` or
    /// `await` for a site of the `run` tree, the `compensate` template for
    /// a template's `for` and `commit` references.
    pub owner: usize,
}

/// One static protocol node a scope declares directly (FR-113 Inputs: "for
/// each scope ..., the names of the static nodes it declares directly,
/// with their spans"). `scope` follows the same convention as
/// [`ScopedAnchorForm::scope`]: the named controls that enclose this
/// declaration, outermost first, empty for a top-level declaration (the
/// `run` control itself, the `finish` node and each `compensate`
/// template). A `send` or `receive` event node also carries the channel it
/// is written `via`, for FR-113's channel-mismatch check; every other kind
/// carries `None`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolNodeDeclaration {
    /// The kind of node this declaration is.
    pub kind: ProtocolNodeKind,
    /// The declared name and its span.
    pub name: DeclaredName,
    /// The construct's complete source span.
    pub span: Span,
    /// The innermost named control enclosing this declaration; `None` at
    /// the top level.
    pub scope: Option<ScopeId>,
    /// The channel a `send` or `receive` is written `via`, with its span;
    /// `None` for every other kind.
    pub channel: Option<DeclaredName>,
    /// The `related by` clauses of a `send`, `receive`, `attempt`, `effect`
    /// or `event` node, one per clause in source order (FR-308); empty for
    /// every other kind.
    pub related: Vec<RelatedForm>,
    /// The role an `attempt`, `event` or `commit` is written `by`; `None`
    /// for every other kind.
    pub role: Option<DeclaredName>,
    /// Whether this control was introduced by the `observe` prefix.
    pub observe_only: bool,
}

/// A binder's syntactic role (FR-113 "Refusals": a record binder, a
/// capture, a compensation trigger and a retry or recovery parameter all
/// share the one no-shadowing rule, FSpec `shared-grammar.md`: "the same
/// no-shadowing rule applies to binders and captures").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinderKind {
    /// The protocol's own `over (p)` input parameter, visible everywhere in
    /// the protocol (FR-113 "Refusals"; composed lane: `BinderKind::Input`).
    Input,
    /// The protocol's own `activation on each (p) [when (...)]` parameter,
    /// when written (`on origin` binds nothing); visible everywhere in the
    /// protocol (FR-113 "Refusals").
    ActivationParameter,
    /// The `as (x: T)` of an event node (`send`, `receive`, `attempt`,
    /// `effect` or `event`), a `commit`, a `finish` or a `compensate`
    /// declaration's own bound parameter.
    RecordBinder,
    /// A `capture p = e;`, at the protocol's top level or inside a
    /// `compensate` declaration.
    Capture,
    /// A `compensate` declaration's `activate first (p)` trigger parameter.
    Trigger,
    /// One of a `compensate` declaration's `retry (a, b)` parameters.
    RetryParameter,
    /// A `compensate` declaration's `recover (p)` parameter.
    RecoveryParameter,
}

/// One binder FR-113's no-shadowing rule checks: its own declared name and
/// the scope it is visible in. `scope` follows the same convention
/// [`ScopedAnchorForm::scope`] and [`ProtocolNodeDeclaration::scope`] do:
/// the named controls enclosing the binder, outermost first, empty at the
/// protocol's top level. A binder inside a `compensate` declaration is
/// scoped by that declaration's own name (the same way a structural
/// control's children are scoped by its name); the `compensate`
/// declaration's own record binder is scoped one level shallower, at the
/// empty top-level scope its own declaration lives in (FR-113-AC-5: a
/// nested `capture` shadows it).
///
/// `scope` gives FR-113 the named-control ancestry used to determine which
/// earlier local binders remain active at this declaration. A completed
/// child scope and a disjoint sibling scope do not conflict with a later
/// binder. The finish and compensation-template record binders are local to
/// their owning declaration, whose identity S3 adds because neither has a
/// named-control scope. Package aliases and native declarations remain
/// visible independently of this local scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BinderForm {
    /// The binder's syntactic role.
    pub kind: BinderKind,
    /// The declared name and its span.
    pub name: DeclaredName,
    /// The innermost named control enclosing the binder; `None` at the
    /// protocol's top level.
    pub scope: Option<ScopeId>,
    /// The binder's declared type (`x: T`'s `T`), as spelled: S3 resolves
    /// it against the package scope.
    pub value_type: TypeForm,
}

/// One `role R on M::T;` or `role R each M::T from ...;` declaration of a
/// protocol: its declared name and the object type it is `on`
/// (or replicated `each` over), spelled and unresolved.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoleForm {
    /// The declared role name and its span.
    pub name: DeclaredName,
    /// The `M::T` object type the role is `on` or `each`, as spelled.
    pub context: NameForm,
    /// The population, maximum and lifetime of a replicated `each` role;
    /// `None` for a static `on` role (FR-308 `RoleForm::Replicated`).
    pub replicated: Option<ReplicatedRoleForm>,
    /// Whether this role was introduced by the `observe` prefix.
    pub observe_only: bool,
    /// The span of the whole member, `;` included.
    pub span: Span,
}

/// The replicated part of `role R each M::T from population max n lifetime
/// l;` (FR-308), as written and unresolved.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplicatedRoleForm {
    /// The population the instances are drawn `from`.
    pub population: DeclaredName,
    /// The authored maximum number of live instances.
    pub max: u64,
    /// The span of the maximum.
    pub max_span: Span,
    /// The lifetime of one instance.
    pub lifetime: RoleLifetime,
}

/// A replicated role's `lifetime` (FR-308).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RoleLifetime {
    /// `lifetime workflow`, with the span of `workflow`.
    Workflow(Span),
    /// `lifetime scope`, with the span of `scope`.
    Scope(Span),
    /// `lifetime until(e)`, with the condition expression.
    Until(ExpressionForm),
}

/// One `case N when { guard } control` of a `choice` (FR-308): its label
/// and its guard expression, as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChoiceCaseForm {
    /// The case label.
    pub name: DeclaredName,
    /// The guard expression.
    pub guard: ExpressionForm,
}

/// `choice N by R visible (..) { case ..; case ..; }` (FR-308): the owner,
/// the visible facts and each case's guard, as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChoiceForm {
    /// The index of the control's own declaration.
    pub declaration: usize,
    /// The control's name.
    pub name: DeclaredName,
    /// The owning role, as written.
    pub owner: DeclaredName,
    /// The `visible` entries, in source order.
    pub visible: Vec<ExpressionForm>,
    /// The span of the whole `visible(..)` list.
    pub visible_span: Span,
    /// The cases, in source order.
    pub cases: Vec<ChoiceCaseForm>,
    /// The span of the whole control.
    pub span: Span,
}

/// `check N using p { e };` (FR-308): the profile alias the check is
/// written `using`. Its body is the [`ProtocolBodyForm`] its declaration
/// owns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckForm {
    /// The index of the control's own declaration.
    pub declaration: usize,
    /// The `using` profile alias.
    pub using: UsingAlias,
}

/// A part of a protocol declaration that is neither a static node (a
/// [`ProtocolNodeDeclaration`]), a binder, a role, nor an attempt's own
/// operation and `contracts` list. S2 records only that it is
/// present and where, so S3 can tell a protocol it checks in full from one
/// holding content it does not check yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProtocolConstructKind {
    /// A `capture p = e;` at the protocol's top level.
    Capture,
    /// An `activation on each (p) [when (...)]` (rather than `on origin`).
    ActivationEach,
    /// A replicated `role R each M::T from ... max N lifetime ...;`.
    ReplicatedRole,
    /// A `relationship r = M::R;` declaration.
    Relationship,
    /// A `channel C from R to R carries T ...;` declaration.
    Channel,
    /// A `requires temporal T;` requirement.
    Requirement,
    /// A `related by r (e, e)` clause of an event node.
    Related,
    /// A channel written `ordering fifo by (m: T) { key }`.
    FifoOrdering,
    /// A `parallel` joined by `predicate(name)`.
    JoinPredicate,
    /// A `terminal when { predicate };` member.
    TerminalWhen,
}

impl ProtocolConstructKind {
    /// The construct's own keyword phrase, for a refusal naming it.
    pub fn label(self) -> &'static str {
        match self {
            Self::Capture => "capture",
            Self::ActivationEach => "activation on each",
            Self::ReplicatedRole => "role each",
            Self::Relationship => "relationship",
            Self::Channel => "channel",
            Self::Requirement => "requires temporal",
            Self::Related => "related by",
            Self::FifoOrdering => "channel ordering fifo",
            Self::JoinPredicate => "join predicate",
            Self::TerminalWhen => "terminal when",
        }
    }
}

/// One [`ProtocolConstructKind`] occurrence and its span.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProtocolConstructForm {
    /// Which construct this is.
    pub kind: ProtocolConstructKind,
    /// The construct's own span.
    pub span: Span,
}

/// One `relationship Name = M::target;` member of a protocol (FR-308): the
/// name and the target as written. S2 merges and resolves nothing, so a
/// target or name written twice builds twice.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelationshipForm {
    /// The declared relationship name.
    pub name: DeclaredName,
    /// The `M::r` target, as spelled.
    pub target: NameForm,
    /// The span of the whole member, `;` included.
    pub span: Span,
}

/// One `requires temporal Name;` member of a protocol (FR-308): the name as
/// written, unresolved.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RequirementForm {
    /// The temporal clause name the protocol requires.
    pub temporal: DeclaredName,
    /// The span of the whole member, `;` included.
    pub span: Span,
}

/// One `related by Name (e, e)` clause of an event node (FR-308): the
/// relationship name and both end expressions in written order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RelatedForm {
    /// The relationship name.
    pub relationship: DeclaredName,
    /// The two end expressions, first then second.
    pub ends: [ExpressionForm; 2],
    /// The span of the whole clause.
    pub span: Span,
}

/// A compensation's `attempts N of T;` member, as written (FR-308): a zero
/// count is built, not refused.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompensationAttempts {
    /// The attempt count; S1 admits only a decimal `u64`.
    pub count: u64,
    /// The span of the count literal.
    pub count_span: Span,
    /// The `M::T` record type of one attempt, as spelled.
    pub record: TypeForm,
}

/// A compensation's `retry (earlier: T, later: T) { relation };` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompensationRetry {
    /// The first retry parameter.
    pub earlier: ParameterForm,
    /// The second retry parameter.
    pub later: ParameterForm,
    /// The relation body expression.
    pub relation: ExpressionForm,
}

/// A compensation's `commit` member: a node reference or `never`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompensationCommit {
    /// `commit M::Node;`, the reference as spelled.
    Node(NameForm),
    /// `commit never;`, with the span of `never`.
    Never(Span),
}

/// A compensation's `recover (p: T) { predicate };` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompensationRecover {
    /// The recovery binder.
    pub binder: ParameterForm,
    /// The recovery predicate body expression.
    pub predicate: ExpressionForm,
}

/// One `compensate` template with every member as written (FR-308). S2
/// resolves nothing and decides no stage or ordering; S3 checks it
/// (FR-381).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompensationForm {
    /// The declared template name.
    pub name: DeclaredName,
    /// The `for` node reference, as spelled.
    pub target: NameForm,
    /// The `as (forward: T)` binder.
    pub forward: ParameterForm,
    /// The role the compensation runs `by`.
    pub role: DeclaredName,
    /// The `M::T::op` operation, as spelled.
    pub operation: NameForm,
    /// The `using` profile alias.
    pub using: UsingAlias,
    /// The `clock "<string>"`.
    pub clock: ClockForm,
    /// The captures written before `activate`, in source order.
    pub registration_captures: Vec<CaptureForm>,
    /// The `activate first (trigger: T)` binder.
    pub trigger: ParameterForm,
    /// The `when { guard }` body expression.
    pub guard: ExpressionForm,
    /// The captures written in the activation block, in source order.
    pub activation_captures: Vec<CaptureForm>,
    /// The `within` interval, as written.
    pub within: IntervalForm,
    /// The `attempts` member.
    pub attempts: CompensationAttempts,
    /// The `retry` member.
    pub retry: CompensationRetry,
    /// The `commit` member.
    pub commit: CompensationCommit,
    /// The `recover` member.
    pub recover: CompensationRecover,
    /// The span of the whole template.
    pub span: Span,
}

/// The `{ e }` body block of an event node, a `commit`, a `check` or the
/// `finish` node, recorded by the index of the static declaration that owns
/// it, with its expression as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolBodyForm {
    /// The index into [`ProtocolDeclarationForm::declarations`] of the node
    /// that owns this body.
    pub owner: usize,
    /// The body's expression.
    pub expression: ExpressionForm,
    /// The span of the body's expression.
    pub span: Span,
}

/// One `attempt`'s `on M::T::op` operation name and `contracts [...]` list
/// (FR-114 "Inputs"), captured alongside its own `ProtocolNodeKind::Attempt`
/// static declaration. S2 keeps the context and operation member spelled
/// and unresolved, the same contract [`StateClauseForm::operation`] keeps
/// (FR-102): the assembler resolves the operation (FR-114 "Behavior",
/// mirroring FR-104's own resolution of a state clause's operation), and S3
/// checks each `contracts` entry against the resolved anchor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttemptForm {
    /// The index into [`ProtocolDeclarationForm::declarations`] of this
    /// attempt's own static declaration (`ProtocolNodeKind::Attempt`), so a
    /// later stage locates the declaration this operation and these
    /// contracts belong to without a second name lookup.
    pub declaration: usize,
    /// The role the attempt is performed `by`, as spelled.
    pub role: DeclaredName,
    /// The `M::T` context of `on M::T::op`, as spelled.
    pub context: NameForm,
    /// The operation member name `op`, as spelled.
    pub operation: DeclaredName,
    /// The `contracts [...]` list, in source order; empty when written
    /// `contracts []`.
    pub contracts: Vec<DeclaredName>,
    /// The `ordering o` memory order with the span of its text, when
    /// written (FR-220).
    pub ordering: Option<Spanned<filament_semantic_value::protocol::AccessOrdering>>,
    /// True when this operation reference belongs to a side-effect-free
    /// `recommend` control rather than an `attempt`.
    pub recommendation: bool,
}

/// `protocol Name using p over (params) activation { ... run Control
/// Finish }` (FR-112 "Outputs", ADR-012 §12.2). S2 builds the scoped
/// anchors and the declaration collection FR-113 resolves them against,
/// and the parts S3 needs to tell a protocol it checks in full
/// from one it does not: the `using` alias, the roles, each body block, and
/// every other construct present ([`Self::constructs`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolDeclarationForm {
    /// The declared protocol name.
    pub name: DeclaredName,
    /// The profile alias the protocol is written `using`.
    pub using: UsingAlias,
    /// Every role declaration, in source order.
    pub roles: Vec<RoleForm>,
    /// Every body block of an event node, `commit`, `check` or `finish`, in
    /// source order. Bodies inside a `compensate` template, a `case`'s
    /// `when`, a `repeat`'s blocks or a `choice`'s visibility are not
    /// recorded: each of those constructs is itself a static declaration S3
    /// reads by kind.
    pub bodies: Vec<ProtocolBodyForm>,
    /// Every capture, `activation on each`, replicated role,
    /// relationship, channel, requirement and `related by` clause, in
    /// source order.
    pub constructs: Vec<ProtocolConstructForm>,
    /// Every named control's scope, each entered once, in source order of
    /// the controls that open them. Anchors, declarations and binders name
    /// their scope by index here.
    pub scopes: Vec<ScopeEntry>,
    /// Every scoped anchor the declaration holds, in source order of their
    /// references (FR-112-AC-1).
    pub scoped_anchors: Vec<ScopedAnchorForm>,
    /// Every static node the declaration's scopes declare directly, in
    /// source order (FR-113 Inputs).
    pub declarations: Vec<ProtocolNodeDeclaration>,
    /// Every binder the declaration holds, in source order (FR-113
    /// "Refusals" binder no-shadowing rule).
    pub binders: Vec<BinderForm>,
    /// Every `attempt`'s operation name and `contracts` list, in source
    /// order (FR-114 "Inputs").
    pub attempts: Vec<AttemptForm>,
    /// The protocol's `activation`: `on origin`, or `on each (p: T) [when
    /// (e)]` with its binder and optional guard (FR-308).
    pub activation: ActivationForm,
    /// The protocol's own captures, written before its roles, in source
    /// order (FR-308).
    pub captures: Vec<CaptureForm>,
    /// Every `relationship` member, in source order (FR-308).
    pub relationships: Vec<RelationshipForm>,
    /// Every `requires temporal` member, in source order (FR-308).
    pub requirements: Vec<RequirementForm>,
    /// Every `compensate` template, in source order (FR-308).
    pub compensations: Vec<CompensationForm>,
    /// Every `channel` member, in source order (FR-308).
    pub channels: Vec<ChannelForm>,
    /// Every `parallel` control of the `run` tree, in source order of the
    /// controls (FR-308).
    pub parallels: Vec<ParallelForm>,
    /// Every `fence` control of the `run` tree, in source order (FR-220).
    pub fences: Vec<crate::protocol_control::FenceForm>,
    /// Every `repeat` control of the `run` tree, in source order of the
    /// controls (FR-308).
    pub repeats: Vec<RepeatForm>,
    /// Every `await` control of the `run` tree, in source order of the
    /// controls (FR-308).
    pub awaits: Vec<AwaitForm>,
    /// Every `choice` control of the `run` tree, in source order of the
    /// controls (FR-308).
    pub choices: Vec<ChoiceForm>,
    /// Every `check` control of the `run` tree, in source order of the
    /// controls (FR-308).
    pub checks: Vec<CheckForm>,
    /// Every `terminal` and `scheduling` member, in source order (FR-308).
    pub members: Vec<ProtocolMemberForm>,
}

impl ProtocolDeclarationForm {
    /// The names of the named controls that make up `scope`, outermost
    /// first; empty for the top level (`None`).
    ///
    /// # Panics
    ///
    /// Panics if `scope` is not an index of this protocol's
    /// [`Self::scopes`].
    pub fn scope_names(&self, scope: Option<ScopeId>) -> Vec<&ScopeName> {
        let mut names = Vec::new();
        let mut current = scope;
        // Each entry's parent was entered before it, so the chain ends
        // within `scopes.len()` steps; the bound keeps a hand-built cycle
        // from looping.
        while let Some(id) = current.filter(|_| names.len() < self.scopes.len()) {
            let entry = &self.scopes[id.0];
            names.push(&entry.name);
            current = entry.parent;
        }
        names.reverse();
        names
    }
}

/// The upper bound of an [`IntervalForm`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntervalUpper {
    /// `[a, b]`: the bound `b`.
    Finite(u64),
    /// `[a, *]`.
    Open,
}

/// An operator's `[a, b]` or `[a, *]` interval, as written: S2 builds an
/// interval with `a > b` and refuses nothing about it, because whether an
/// interval is admitted, required or well-ordered is S3's decision
/// (FR-325, FR-326).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IntervalForm {
    /// The lower bound `a`.
    pub lower: u64,
    /// The upper bound.
    pub upper: IntervalUpper,
    /// The span of the whole bracketed interval.
    pub span: Span,
}

/// A `timed-interval` as written (FR-393): each end's quantity and whether
/// its bracket closes it. S2 checks neither its order, its punctuality nor
/// which profile admits it; S3 does (FR-234).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedIntervalForm {
    /// The lower end's quantity.
    pub lower: QuantityForm,
    /// Whether the lower end is closed: `[` (true) or `(` (false).
    pub lower_closed: bool,
    /// The upper end: a quantity, or `*` for `[q, *]`.
    pub upper: TimedUpper,
    /// Whether the upper end is closed: `]` (true) or `)` (false).
    pub upper_closed: bool,
    /// The span of the whole bracketed interval.
    pub span: Span,
}

/// The upper end of a [`TimedIntervalForm`] (FR-393, FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimedUpper {
    /// A quantity literal.
    Finite(Box<QuantityForm>),
    /// `*`: the interval has no upper bound.
    Open,
}

/// A temporal operator's interval (FR-325 as amended by FR-393): one member
/// that holds a step interval or a timed interval.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperatorInterval {
    /// FR-325's `[a, b]` or `[a, *]`.
    Steps(IntervalForm),
    /// FR-393's timed interval, boxed: it is several times a step
    /// interval's size.
    Timed(Box<TimedIntervalForm>),
}

impl OperatorInterval {
    /// The span of the whole bracketed interval.
    pub fn span(&self) -> Span {
        match self {
            Self::Steps(interval) => interval.span,
            Self::Timed(interval) => interval.span,
        }
    }
}

/// An expression with the span of each of its nodes: a `holds(e)` operand,
/// an activation's `when (e)` condition or a capture's value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpressionForm {
    /// The expression.
    pub expression: Expression,
    /// The span of each expression node.
    pub spans: ExpressionSpans,
}

impl ExpressionForm {
    /// The form under `root`, each node `leaves` names replaced, with its
    /// descendants, by its childless node, which keeps the replaced node's
    /// span. `None` when the spans do not fit the expression, a node is
    /// not of this tree, or a replacement has children.
    pub fn cut(&self, root: ExprId, leaves: &BTreeMap<ExprId, ExprNode>) -> Option<Self> {
        self.cut_removing(root, leaves, &BTreeSet::new())
    }

    /// [`Self::cut`], with each record-literal field value of `removed`
    /// dropped from its literal ([`Expression::cut_removing`]).
    pub fn cut_removing(
        &self,
        root: ExprId,
        leaves: &BTreeMap<ExprId, ExprNode>,
        removed: &BTreeSet<ExprId>,
    ) -> Option<Self> {
        let replaced = leaves.keys().copied().collect();
        Some(Self {
            expression: self.expression.cut_removing(root, leaves, removed)?,
            spans: self
                .spans
                .cut_removing(&self.expression, root, &replaced, removed)?,
        })
    }

    /// `not self`, spanned as `self` is.
    pub fn negated(self) -> Option<Self> {
        let span = self.spans.span(self.spans.root())?;
        let spans = ExpressionSpans::joined(span, &[self.spans]).ok()?;
        Some(Self {
            expression: Expression::logical_not(self.expression),
            spans,
        })
    }

    /// The left-nested conjunction of `operands`, each `and` spanned from
    /// its first operand's start to its last's end. The operands are
    /// disjoint parts of one source, in source order. `None` for no
    /// operand, or operands out of source order.
    pub fn conjunction(operands: Vec<Self>) -> Option<Self> {
        let mut operands = operands.into_iter();
        let mut joined = operands.next()?;
        for operand in operands {
            let left = joined.spans.span(joined.spans.root())?;
            let right = operand.spans.span(operand.spans.root())?;
            let span = Span {
                start: left.start,
                end: right.end.max(left.end),
            };
            let spans = ExpressionSpans::joined(span, &[joined.spans, operand.spans]).ok()?;
            joined = Self {
                expression: Expression::binary(
                    BinaryOperator::And,
                    joined.expression,
                    operand.expression,
                ),
                spans,
            };
        }
        Some(joined)
    }
}

/// One operator node of a temporal formula (FR-325 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalOperatorForm {
    /// Which operator.
    pub operator: TemporalOperator,
    /// The operator's interval; `None` when it is written with none.
    pub interval: Option<OperatorInterval>,
    /// The operands in source order: one for a unary operator, two for a
    /// binary one.
    pub operands: Vec<TemporalNodeId>,
    /// The span of the whole operator application, operands included.
    pub span: Span,
    /// The span of the operator's own token.
    pub operator_span: Span,
}

/// One aggregate kind used by a temporal window atom (FR-194).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AggregateKindForm {
    /// Number of positions admitted by the optional filter.
    Count,
    /// Exact sum of the values admitted by the optional filter.
    Sum,
    /// Least admitted value.
    Min,
    /// Greatest admitted value.
    Max,
    /// Share of admitted positions where the predicate holds.
    Fraction(ExpressionForm),
    /// Nearest-rank quantile level, as authored.
    Quantile(ExactValueForm),
}

/// A `past[a, b]` window, with each bound's written kind retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PastWindowForm {
    /// Nearest age or offset.
    pub lower: HorizonForm,
    /// Farthest age or offset.
    pub upper: HorizonForm,
    /// The whole window span.
    pub span: Span,
}

/// One aggregate term before profile, type, unit or range checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AggregateTermForm {
    /// The aggregate kind and any kind-specific authored expression.
    pub kind: AggregateKindForm,
    /// The optional `of` expression.
    pub value: Option<ExpressionForm>,
    /// The optional `where holds(...)` filter.
    pub filter: Option<ExpressionForm>,
    /// The past window.
    pub window: PastWindowForm,
    /// The optional `min_count` literal.
    pub min_count: Option<Spanned<u64>>,
    /// The complete term span.
    pub span: Span,
}

/// The comparison following a temporal aggregate term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AggregateComparison {
    /// `<`.
    Less,
    /// `<=`.
    LessEqual,
    /// `=`.
    Equal,
    /// `>=`.
    GreaterEqual,
    /// `>`.
    Greater,
}

/// An aggregate term compared with its threshold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AggregateAtomForm {
    /// The aggregate term.
    pub term: AggregateTermForm,
    /// The comparison operator.
    pub comparison: AggregateComparison,
    /// The threshold expression.
    pub threshold: ExpressionForm,
    /// The complete atom span.
    pub span: Span,
    /// The comparison token span.
    pub comparison_span: Span,
}

/// One node of a temporal formula.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalNodeForm {
    /// `true` or `false`.
    Constant {
        /// The constant.
        value: bool,
        /// The constant's span.
        span: Span,
    },
    /// `holds(e)`.
    Holds {
        /// The state condition.
        condition: ExpressionForm,
        /// The span of the whole `holds(e)`.
        span: Span,
    },
    /// A window aggregate atom.
    AggregateAtom(Box<AggregateAtomForm>),
    /// An operator applied to its operands.
    Operator(TemporalOperatorForm),
}

impl TemporalNodeForm {
    /// The node's whole source span: for an operator, the whole application.
    pub fn span(&self) -> Span {
        match self {
            Self::Constant { span, .. } | Self::Holds { span, .. } => *span,
            Self::AggregateAtom(atom) => atom.span,
            Self::Operator(operator) => operator.span,
        }
    }
}

/// A temporal formula: an arena of nodes naming their operands by id, so
/// building, comparing, cloning and dropping one never recurses however
/// deep the formula (ADR-030 D-4.2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalFormulaForm {
    nodes: Vec<TemporalNodeForm>,
    root: TemporalNodeId,
}

impl TemporalFormulaForm {
    pub(crate) fn new(nodes: Vec<TemporalNodeForm>, root: TemporalNodeId) -> Self {
        Self { nodes, root }
    }

    /// The formula's root node.
    pub fn root(&self) -> TemporalNodeId {
        self.root
    }

    /// The node `id` names, or `None` when `id` is not this arena's.
    pub fn node(&self, id: TemporalNodeId) -> Option<&TemporalNodeForm> {
        self.nodes.get(id.index())
    }

    /// Every node, in arena order.
    pub fn nodes(&self) -> &[TemporalNodeForm] {
        &self.nodes
    }

    /// Every node with its id, in arena order. An operator's operands
    /// follow it, so the root is first.
    pub fn iter(&self) -> impl Iterator<Item = (TemporalNodeId, &TemporalNodeForm)> {
        self.nodes
            .iter()
            .enumerate()
            .map(|(index, node)| (TemporalNodeId::from_index(index), node))
    }
}

/// A `( name : Type )` parameter as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParameterForm {
    /// The parameter name.
    pub name: DeclaredName,
    /// The declared type, as spelled.
    pub value_type: TypeForm,
}

/// A temporal clause's activation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ActivationForm {
    /// `on origin`.
    Origin,
    /// `on each (p: T) [when (e)]`.
    Each {
        /// The activation parameter, boxed to keep `Origin` compact.
        parameter: Box<ParameterForm>,
        /// The `when` condition, when written.
        when: Option<ExpressionForm>,
    },
}

/// One `fair [kind] [granularity] Operation;` constraint, as written
/// (FR-325 "Outputs"). The operation stays a spelled, unresolved name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FairnessConstraintForm {
    /// The constraint's kind; `None` when none is written.
    pub kind: Option<FairnessKind>,
    /// The operation name.
    pub operation: NameForm,
    /// The granularity; `None` when none is written.
    pub granularity: Option<FairnessGranularity>,
    /// The span of the whole constraint.
    pub span: Span,
}

/// One `capture name: Type = value;` of a temporal clause, as written
/// (FR-325 "Outputs"): S2 resolves neither the type nor the value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaptureForm {
    /// The captured name and its declared type.
    pub parameter: ParameterForm,
    /// The value expression.
    pub value: ExpressionForm,
    /// The span of the whole capture, `;` included.
    pub span: Span,
}

/// The `clock "<string>"` of a `temporal` clause (FR-325 "Outputs"): S2
/// selects no clock, it keeps the string and its span for the stages that
/// bind it (FR-233, FR-326).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockForm {
    /// The clock string's value: the JSON string literal decoded (quotes
    /// removed, escapes resolved).
    pub text: String,
    /// The span of the string literal.
    pub span: Span,
}

/// A `temporal` clause (FR-325, ADR-011 M-3b, ADR-012 TemporalTrace
/// family). S2 resolves nothing and selects no meaning: the profile alias,
/// the `over` type and each fairness operation stay spelled, and an
/// operator's interval is never judged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClauseForm {
    /// The declared clause name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `over (p: T)` parameter.
    pub over: ParameterForm,
    /// The `clock "<string>"` the clause is stepped by; `None` when no
    /// `clock` member is written (FSpec FR-252: S3 binds the subject's
    /// default clock).
    pub clock: Option<ClockForm>,
    /// The span of the whole `clock "..."` member, for refusals that belong
    /// to the clause rather than its string literal.
    pub clock_clause_span: Option<Span>,
    /// The activation.
    pub activation: ActivationForm,
    /// The fairness constraints in source order.
    pub fairness: Vec<FairnessConstraintForm>,
    /// The captures in source order.
    pub captures: Vec<CaptureForm>,
    /// The formula.
    pub formula: TemporalFormulaForm,
}

/// Which states a `terminal` declaration marks intended, as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TerminalDeclarationKind {
    /// `when { P }`: the states where the predicate holds.
    When(ExpressionForm),
    /// `any`: every terminal state.
    Any,
}

/// A `terminal Name using p on Model (when { P } | any);` declaration (FR-124,
/// FR-382). S2 resolves nothing: the `using` alias and the model alias stay
/// spelled and spanned, and the predicate is built as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TerminalDeclarationForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `on` model alias.
    pub model: DeclaredName,
    /// The `when` predicate or `any`.
    pub kind: TerminalDeclarationKind,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// How an [`ExactValueForm`] was spelled, which fixes what its two integers
/// hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactValueKind {
    /// A `uint`: `first` is the integer and `second` is 1.
    Natural,
    /// A `decimal-literal` such as `0.95`: `first` is the digits with the
    /// point removed (`95`) and `second` is the count of digits after the
    /// point (`2`).
    DecimalLiteral,
    /// `rational(n, d)`: `first` is `n` and `second` is `d`.
    Rational,
    /// `decimal(c, s)`: `first` is the coefficient and `second` is the scale.
    Decimal,
}

/// An `exact-value` as written (FSpec's shared grammar, FR-311, FR-393): a
/// `uint`, a `decimal-literal` or an exact number. S2 neither reduces it nor
/// raises ten to a scale, so a huge scale costs nothing here; S3 reduces it
/// under its own limits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExactValueForm {
    /// The spelling kind.
    pub kind: ExactValueKind,
    /// The numerator, the digits or the coefficient.
    pub first: IntegerLiteral,
    /// The denominator, the count of fraction digits or the scale.
    pub second: IntegerLiteral,
    /// The span of the whole value.
    pub span: Span,
}

/// A `quantity-literal` as written: an exact magnitude and the unit name
/// that follows it (FR-393). S2 resolves neither.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuantityForm {
    /// The magnitude.
    pub magnitude: ExactValueForm,
    /// The unit name, spelled.
    pub unit: NameForm,
    /// The span of the whole literal.
    pub span: Span,
}

/// One `expr : exact-value` of a `random` declaration's distribution.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedValueForm {
    /// The value.
    pub value: ExpressionForm,
    /// Its weight.
    pub weight: ExactValueForm,
    /// The span of the pair.
    pub span: Span,
}

/// A `random Op(p) ~ { value: weight, ... };` declaration (FR-311). The
/// support keeps declared order; S2 checks no type, weight or repeat.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RandomForm {
    /// The operation, spelled.
    pub operation: NameForm,
    /// The parameter name.
    pub parameter: DeclaredName,
    /// The weighted values, in declared order.
    pub support: Vec<WeightedValueForm>,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// A `reward name on Op = expr;` declaration (FR-311).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewardForm {
    /// The reward name.
    pub name: DeclaredName,
    /// The operation, spelled.
    pub operation: NameForm,
    /// The reward expression, as written.
    pub expression: ExpressionForm,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// One `quantity : exact-value` of a `discrete` delay distribution (FR-253).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightedDelayForm {
    /// The delay, as written.
    pub delay: QuantityForm,
    /// Its weight.
    pub weight: ExactValueForm,
    /// The span of the pair.
    pub span: Span,
}

/// The family of a `delay` declaration, as written (FR-253; FSpec
/// `delay-dist`). S2 checks no sign, order, repeat or unit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DelayDistributionForm {
    /// `uniform`, or `uniform[a, b]` when both bounds are written.
    Uniform {
        /// The bounds, in written order, or `None` for a bare `uniform`.
        range: Option<Box<(QuantityForm, QuantityForm)>>,
    },
    /// `exponential(rate)`.
    Exponential {
        /// The rate, as written.
        rate: ExactValueForm,
    },
    /// `discrete { delay: weight, ... }`, in declared order.
    Discrete {
        /// The weighted delays.
        delays: Vec<WeightedDelayForm>,
    },
}

/// A `delay Op ~ D;` declaration (FR-253; FSpec `delay-decl`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DelayForm {
    /// The operation, spelled.
    pub operation: NameForm,
    /// The distribution, as written.
    pub distribution: DelayDistributionForm,
    /// The span of the distribution.
    pub distribution_span: Span,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// One `weight Op = exact-value;` of a workload (FR-311).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WorkloadWeightForm {
    /// The operation, spelled.
    pub operation: NameForm,
    /// Its weight.
    pub weight: ExactValueForm,
    /// The span of the weight, `;` included.
    pub span: Span,
}

/// A `workload Name on Model { weight ...; }` declaration (FR-311).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WorkloadForm {
    /// The workload name.
    pub name: DeclaredName,
    /// The model alias, spelled.
    pub model: DeclaredName,
    /// The weights, in declared order.
    pub weights: Vec<WorkloadWeightForm>,
    /// The span of the whole declaration.
    pub span: Span,
}

/// `<=` or `>=` in a probabilistic claim (`bound-op`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundOp {
    /// `<=`.
    AtMost,
    /// `>=`.
    AtLeast,
}

/// A confidence parameter's name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConfidenceKey {
    /// `alpha`.
    Alpha,
    /// `beta`.
    Beta,
    /// `indifference`.
    Indifference,
}

/// One `alpha|beta|indifference exact-value` item, as written. A repeat
/// stays a second item (FR-392).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConfidenceItemForm {
    /// Which parameter.
    pub key: ConfidenceKey,
    /// The span of the parameter's name.
    pub key_span: Span,
    /// Its value.
    pub value: ExactValueForm,
}

/// A probabilistic claim's scheduler (`scheduler-clause`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SchedulerForm {
    /// `under W`: the workload, spelled.
    Workload(DeclaredName),
    /// `under every scheduler`, with its fairness items in declared order.
    Every {
        /// The `fair (weak | strong) [each] Op` items.
        fairness: Vec<FairnessConstraintForm>,
    },
}

/// A measure or event window: a `steps` count or a time quantity (`horizon`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HorizonForm {
    /// A step count.
    Steps(Spanned<u64>),
    /// A time quantity.
    Quantity(QuantityForm),
}

/// `weighted by name` (`weighting`). `delay` stays the spelled name `delay`;
/// S3 reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeightingForm {
    /// The reward, or `delay`, as written.
    pub name: DeclaredName,
    /// The span of `weighted by name`.
    pub span: Span,
}

/// `fraction holds(P) over [0, h] [weighted by R]` (`fraction`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FractionForm {
    /// The predicate.
    pub predicate: ExpressionForm,
    /// The window's upper end.
    pub horizon: HorizonForm,
    /// The weighting, when written.
    pub weighting: Option<WeightingForm>,
    /// The span of the whole fraction.
    pub span: Span,
}

/// The window of `from holds(A) until holds(B) within h`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MeasureWindowForm {
    /// `A`.
    pub from: ExpressionForm,
    /// `B`.
    pub until: ExpressionForm,
    /// `h`.
    pub within: HorizonForm,
}

/// A bounded measure (`measure`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MeasureForm {
    /// `accumulate R from ... until ... within h`.
    Accumulate {
        /// The reward, spelled.
        reward: DeclaredName,
        /// The window.
        window: MeasureWindowForm,
        /// The span of the measure.
        span: Span,
    },
    /// `steps from ... until ... within h`.
    Steps {
        /// The window.
        window: MeasureWindowForm,
        /// The span of the measure.
        span: Span,
    },
    /// `elapsed from ... until ... within h`.
    Elapsed {
        /// The window.
        window: MeasureWindowForm,
        /// The span of the measure.
        span: Span,
    },
    /// `fraction holds(P) over [0, h]`.
    Fraction(FractionForm),
}

/// A `probability` claim's event (`event`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EventForm {
    /// A temporal formula, built as FR-325's.
    Temporal(TemporalFormulaForm),
    /// `M <= c` or `M >= c`.
    Compare {
        /// The measure.
        measure: Box<MeasureForm>,
        /// The comparison.
        op: BoundOp,
        /// The threshold, as written.
        threshold: ExpressionForm,
    },
}

/// What an `expected` claim sums (`accumulate R` or `elapsed`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpectedQuantity {
    /// `accumulate R`, with the reward spelled.
    Accumulate(DeclaredName),
    /// `elapsed`.
    Elapsed,
}

/// The body of a `probabilistic` claim (`probabilistic-form`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProbabilisticBody {
    /// `probability op threshold [event]`.
    Probability {
        /// The comparison.
        op: BoundOp,
        /// The probability threshold.
        threshold: ExactValueForm,
        /// The event.
        event: EventForm,
    },
    /// `quantile q of (measure) op threshold`.
    Quantile {
        /// The level `q`.
        level: ExactValueForm,
        /// The measure.
        measure: Box<MeasureForm>,
        /// The comparison.
        op: BoundOp,
        /// The threshold, as written.
        threshold: ExpressionForm,
    },
    /// `mean of (fraction) op threshold`.
    MeanOfFraction {
        /// The fraction.
        fraction: Box<FractionForm>,
        /// The comparison.
        op: BoundOp,
        /// The threshold.
        threshold: ExactValueForm,
    },
    /// `long_run_fraction holds(P) [weighted by R] op threshold`.
    LongRunFraction {
        /// The predicate.
        predicate: ExpressionForm,
        /// The weighting, when written.
        weighting: Option<WeightingForm>,
        /// The comparison.
        op: BoundOp,
        /// The threshold.
        threshold: ExactValueForm,
    },
    /// `expected (accumulate R | elapsed) until holds(B) op threshold`.
    ExpectedUntil {
        /// What is summed.
        quantity: ExpectedQuantity,
        /// `B`.
        target: ExpressionForm,
        /// The comparison.
        op: BoundOp,
        /// The threshold, as written.
        threshold: ExpressionForm,
    },
}

/// A `probabilistic Name using p on Subject ... { form }` claim (FR-392). S2
/// resolves no name and fills no default: the profile, subject, workload,
/// rewards, predicates and fairness operations stay as written, and each
/// stated confidence item stays, in order, repeats included.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilisticForm {
    /// The claim name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `on` subject alias, spelled.
    pub subject: DeclaredName,
    /// The `over (p: T)` parameter, when written.
    pub over: Option<ParameterForm>,
    /// The scheduler.
    pub scheduler: SchedulerForm,
    /// The activation.
    pub activation: ActivationForm,
    /// The confidence items, in declared order.
    pub confidence: Vec<ConfidenceItemForm>,
    /// The claim body.
    pub body: ProbabilisticBody,
    /// The whole claim's written content, with no span or position: the
    /// producer ranks claims that share a name by it, so a claim's identity
    /// does not depend on where it is declared (FR-498).
    pub content: SignificantContent,
    /// The span of the whole claim, closing `}` included.
    pub span: Span,
}

/// One temporal operator written inside a state-graph claim's predicate. S1
/// admits the spelling so that S3 can refuse it at this span (FR-165).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TemporalOperatorUse {
    /// Which operator.
    pub operator: TemporalOperator,
    /// The span of the operator keyword.
    pub span: Span,
}

/// A state-graph claim's predicate as written: its expression operands in
/// source order and every temporal operator written around them. A
/// well-formed predicate has one operand and no operator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphPredicateForm {
    /// The expression operands, in source order.
    pub operands: Vec<ExpressionForm>,
    /// Every temporal operator written, in source order.
    pub temporal_operators: Vec<TemporalOperatorUse>,
    /// For each operand, index-aligned, the `let` bindings it sits under,
    /// outermost first: each name with the value form it is bound to.
    pub scopes: Vec<Vec<(String, ExpressionForm)>>,
}

/// Which of the three state-graph claim forms was written, with its
/// predicates (ADR-022 SG-1 to SG-3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StateGraphClaimKind {
    /// `possible Name using p over (x: T) { P }`.
    Possible {
        /// `P`.
        target: StateGraphPredicateForm,
    },
    /// `always possible Name using p over (x: T) [from (Q)] { P }`.
    AlwaysPossible {
        /// `Q`, when written.
        from: Option<StateGraphPredicateForm>,
        /// `P`.
        target: StateGraphPredicateForm,
    },
    /// `unique path Name using p over (x: T) from (X) to (Y)`.
    UniquePath {
        /// `X`.
        from: StateGraphPredicateForm,
        /// `Y`.
        to: StateGraphPredicateForm,
    },
}

/// A state-graph claim (FR-165, ADR-022 SG-1 to SG-4). S2 resolves nothing:
/// the `using` alias and the `over` type stay spelled and spanned, a
/// fairness constraint is kept for S3 to refuse, and each predicate is built
/// as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphClaimForm {
    /// The declared claim name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `over (x: T)` parameter, when written.
    pub over: Option<ParameterForm>,
    /// The fairness constraints written in the claim's braces, in source
    /// order.
    pub fairness: Vec<FairnessConstraintForm>,
    /// The form and its predicates.
    pub kind: StateGraphClaimKind,
    /// The span of the whole declaration.
    pub span: Span,
}

/// A `time-decl`'s time source as written (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimeSourceSyntax {
    /// `dense`: real-valued clocks.
    Dense,
    /// `tick O period p`: digital time counted by occurrences of `O`.
    Tick {
        /// The counted operation's qualified name.
        operation: NameForm,
        /// The period quantity, boxed so the variant stays near `Dense`'s size.
        period: Box<QuantityForm>,
    },
}

/// `time Model[::Owner] (dense | tick O period p) unit u;` (FR-393). S2 checks
/// neither uniqueness nor the unit's dimension (FR-230).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimeSourceForm {
    /// The model alias the declaration names.
    pub model: DeclaredName,
    /// The explicit object-type member, separately spanned for S3.
    pub owner: Option<DeclaredName>,
    /// The time source.
    pub source: TimeSourceSyntax,
    /// The unit's qualified name.
    pub unit: NameForm,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// One `clock-bound`, `clock (< | <=) quantity` (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockBoundForm {
    /// The clock operand as written (a `postfix` expression).
    pub clock: ExpressionForm,
    /// `<` (true) or `<=` (false).
    pub strict: bool,
    /// The bound.
    pub bound: QuantityForm,
    /// The span of the whole bound.
    pub span: Span,
}

/// One quantified upper clock bound in a time invariant (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuantifiedClockBoundForm {
    /// Universal or existential; S3 decides whether the source is admitted.
    pub quantifier: super::hyper_clause::QuantifierKind,
    /// The source element binder.
    pub binder: DeclaredName,
    /// The collection expression.
    pub collection: ExpressionForm,
    /// The bound element's clock expression.
    pub clock: ExpressionForm,
    /// `<` (true) or `<=` (false).
    pub strict: bool,
    /// The exact time quantity.
    pub bound: QuantityForm,
    /// The source span of this bound.
    pub span: Span,
}

/// One time invariant bound, preserving source order (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TimeInvariantBoundForm {
    /// An ordinary clock bound.
    Clock(ClockBoundForm),
    /// A quantified clock bound.
    Quantified(QuantifiedClockBoundForm),
}

/// `time invariant Name when { P } { bound (and bound)* }`, each bound
/// ordinary or quantified (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimeInvariantForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The `when` block's expression.
    pub guard: ExpressionForm,
    /// The clock bounds, in declared order.
    pub bounds: Vec<TimeInvariantBoundForm>,
    /// The span of the whole declaration.
    pub span: Span,
}

/// What an `urgent` declaration makes urgent (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UrgentTarget {
    /// `when { P }`: the states where the predicate holds.
    When(ExpressionForm),
    /// `O`: the states where operation `O` is enabled.
    Operation(NameForm),
}

/// `urgent Name (when { P } | O);` (FR-393).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UrgentForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The urgency target.
    pub target: UrgentTarget,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// A `signed-quantity` as written: an optional `-` and a `quantity-literal`.
/// S2 resolves neither the sign's admissibility nor the unit (FSpec FR-419).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignedQuantityForm {
    /// Whether a `-` precedes the quantity.
    pub negative: bool,
    /// The quantity.
    pub quantity: QuantityForm,
    /// The span of the whole value, the `-` included.
    pub span: Span,
}

/// How a task arrives (FSpec FR-419).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ArrivalForm {
    /// `periodic`: the value is the period.
    Periodic,
    /// `sporadic`: the value is the minimum inter-arrival time.
    Sporadic,
}

/// A task's criticality word (FSpec FR-419).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CriticalityForm {
    /// `lo`.
    Lo,
    /// `hi`.
    Hi,
}

/// A task's `priority` as written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PriorityForm {
    /// The natural number.
    pub value: IntegerLiteral,
    /// The span of the number.
    pub span: Span,
}

/// One `task` of a task set, every member as written and in the grammar's
/// fixed order (FSpec FR-419). A body the checker refuses, such as a `lo` task
/// with a `wcet_hi`, still builds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskForm {
    /// The task's name.
    pub name: DeclaredName,
    /// `periodic` or `sporadic`.
    pub arrival: ArrivalForm,
    /// The period or minimum inter-arrival time.
    pub interval: SignedQuantityForm,
    /// `deadline`.
    pub deadline: SignedQuantityForm,
    /// `bcet`, when written: a lower bound on actual job demand.
    pub bcet: Option<SignedQuantityForm>,
    /// `wcet`: `C`, or `C(LO)` for a `hi` task.
    pub wcet: SignedQuantityForm,
    /// `priority`, when written.
    pub priority: Option<PriorityForm>,
    /// `jitter`, when written.
    pub jitter: Option<SignedQuantityForm>,
    /// `blocking`, when written.
    pub blocking: Option<SignedQuantityForm>,
    /// `lo` or `hi`.
    pub criticality: CriticalityForm,
    /// `wcet_hi`, when written.
    pub wcet_hi: Option<SignedQuantityForm>,
    /// The span of the whole task, `;` included.
    pub span: Span,
}

/// `taskset Name { task* }` (FSpec FR-419): the tasks in source order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TasksetForm {
    /// The task set's name.
    pub name: DeclaredName,
    /// The tasks, in source order.
    pub tasks: Vec<TaskForm>,
    /// The span of the whole declaration.
    pub span: Span,
}

/// The policy word of a `schedulable` claim, as written.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PolicyForm {
    /// `fixed_priority`.
    FixedPriority,
    /// `edf`.
    Edf,
    /// `amc`.
    Amc,
}

/// `schedulable Name on TaskSet under policy;` (FSpec FR-419).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SchedulableForm {
    /// The claim's name.
    pub name: DeclaredName,
    /// The task set, spelled.
    pub task_set: DeclaredName,
    /// The policy.
    pub policy: PolicyForm,
    /// The span of the policy word.
    pub policy_span: Span,
    /// The span of the whole declaration.
    pub span: Span,
}

/// `response Name on TaskSet.task <= d under fixed_priority;` (FSpec FR-419).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResponseForm {
    /// The claim's name.
    pub name: DeclaredName,
    /// The task set, spelled.
    pub task_set: DeclaredName,
    /// The task, spelled.
    pub task: DeclaredName,
    /// The bound `d`.
    pub bound: QuantityForm,
    /// The span of the whole declaration.
    pub span: Span,
}

/// `release S.task on M::o;` (FSpec FR-419, FSL FR-249): each step of the
/// operation releases one job of the task. S2 resolves nothing: the task set,
/// the task and the operation stay spelled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReleaseForm {
    /// The task set, spelled.
    pub task_set: DeclaredName,
    /// The task, spelled.
    pub task: DeclaredName,
    /// The operation, spelled.
    pub operation: NameForm,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// `mode S hi on M::o;` (FSpec FR-419 "Criticality mode", FSL FR-249): a
/// step of the operation taken while the task product of `S` is in `LO` mode
/// switches it to `HI` mode. S2 resolves nothing: the task set and the
/// operation stay spelled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModeSwitchForm {
    /// The task set, spelled.
    pub task_set: DeclaredName,
    /// The operation, spelled.
    pub operation: NameForm,
    /// The span of the whole declaration, `;` included.
    pub span: Span,
}

/// `hybrid Name using p { [initial { entry+ }] mode+ }` (FR-447, FSpec FR-193
/// "Source form and the clock line"). S2 resolves nothing: the `using`
/// alias, the mode and transition names and every equation's left side stay
/// spelled and spanned, in declared order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridForm {
    /// The declared name.
    pub name: DeclaredName,
    /// The `using` alias.
    pub profile: UsingAlias,
    /// The `initial { ... }` clause, `None` when unwritten.
    pub initial: Option<HybridInitialForm>,
    /// The modes, in declared order.
    pub modes: Vec<HybridModeForm>,
    /// The span of the whole declaration.
    pub span: Span,
}

/// An `initial { mode M when { c }; ... }` clause (FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridInitialForm {
    /// The entries, in source order.
    pub entries: Vec<InitialEntryForm>,
    /// The span of the whole clause.
    pub span: Span,
}

/// One initial entry, `mode M when { c };` (FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InitialEntryForm {
    /// The mode the entry names.
    pub mode: DeclaredName,
    /// The `when` block's condition.
    pub condition: ExpressionForm,
    /// The span of the whole entry, `;` included.
    pub span: Span,
}

/// One `mode` of a `hybrid` declaration (FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridModeForm {
    /// The mode's name.
    pub name: DeclaredName,
    /// The `invariant` block's expression.
    pub invariant: ExpressionForm,
    /// The flow equations, in declared order.
    pub equations: Vec<EquationForm>,
    /// The transitions, in declared order.
    pub transitions: Vec<TransitionForm>,
    /// The span of the whole mode.
    pub span: Span,
}

/// One flow equation, `x' = e;` (FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EquationForm {
    /// The left side as written; S3 admits a single identifier only.
    pub variable: NameForm,
    /// The right side, the variable's rate in the mode.
    pub rate: ExpressionForm,
    /// The span of the whole equation, `;` included.
    pub span: Span,
}

/// One transition, `transition to T when { g } reset { r };` (FR-447).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionForm {
    /// The target mode's name.
    pub target: DeclaredName,
    /// The `when` block's guard.
    pub guard: ExpressionForm,
    /// The `reset` block's expression.
    pub reset: ExpressionForm,
    /// The span from the target's name to the end of the `reset` block.
    pub span: Span,
}

/// One clause of a selected extension's declaration form: `name: expr`
/// (FSpec FR-467 "Production").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExtensionClauseForm {
    /// The clause name as written, a name of the production's clauses.
    pub name: DeclaredName,
    /// The clause value as written; S3 checks it against the type or node
    /// kind the typed-node schema names for the clause.
    pub value: ExpressionForm,
}

/// A declaration form of a selected extension (FR-354; ADR-012 §5.1 row
/// S2): `keyword Name { clause: expr, ... }`. S2 reads only the shape FSpec
/// FR-467 fixes for every production; the leading keyword stays spelled and
/// S3 reads its meaning from the extension's definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExtensionForm {
    /// The leading keyword as written.
    pub keyword: DeclaredName,
    /// The declared name.
    pub name: DeclaredName,
    /// The clauses, in source order.
    pub clauses: Vec<ExtensionClauseForm>,
    /// The span of the whole form, from the leading keyword through the
    /// closing brace.
    pub span: Span,
}

/// One `Value` parsed declaration form (FR-091 "What a `Value` parsed form
/// carries").
#[derive(Clone, Debug)]
pub enum DeclarationForm {
    /// A declaration form of a selected extension (FR-354), boxed for the
    /// same reason as [`Self::Function`]. Every selected extension's forms
    /// are this one variant (ADR-012 §5.1 row S2).
    Extension(Box<ExtensionForm>),
    /// A `union` declaration (FR-313).
    Union(UnionForm),
    /// An `abstraction` declaration (FR-304), boxed for the same reason as
    /// [`Self::Function`].
    Abstraction(Box<super::abstraction_declaration::AbstractionDeclarationForm>),
    /// A `guarantee` declaration (FSpec FR-490), boxed like
    /// [`Self::Abstraction`].
    Guarantee(Box<super::guarantee_declaration::GuaranteeDeclarationForm>),
    /// An `induction` declaration (FR-1064), boxed like the others.
    Induction(Box<super::induction_declaration::InductionDeclarationForm>),
    /// A `compose` declaration (FSpec FR-491), boxed like
    /// [`Self::Guarantee`].
    Composition(Box<super::composition_declaration::CompositionDeclarationForm>),
    /// A `function` declaration, boxed: it is several times the size of
    /// the other forms.
    Function(Box<FunctionDeclaration>),
    /// A `type` alias declaration.
    Alias(AliasForm),
    /// A `record` declaration.
    Record(RecordForm),
    /// An `object` declaration (FR-569), boxed for the same reason as
    /// [`Self::Function`].
    Object(Box<ObjectForm>),
    /// A `tuple` declaration.
    Tuple(TupleForm),
    /// An `enum` or `ordered enum` declaration.
    Enum(EnumForm),
    /// A `dimension` declaration.
    Dimension(DimensionForm),
    /// A `dimension A ~ B by x U = y V;` declaration.
    DimensionEquivalence(Box<DimensionEquivalenceForm>),
    /// A `unit` declaration, boxed to keep the declaration sum compact.
    Unit(Box<UnitForm>),
    /// An `invariant`, `constraint`, `pre` or `post` state clause, boxed for the same
    /// reason as [`Self::Function`] (FR-102).
    StateClause(Box<StateClauseForm>),
    /// A `body` operation-body declaration, boxed for the same reason
    /// (FR-102).
    OperationBody(Box<OperationBodyForm>),
    /// A `bound` population-bound declaration (FR-380).
    PopulationBound(PopulationBoundForm),
    /// A `protocol` declaration (FR-112), boxed for the same reason as `Function`.
    Protocol(Box<ProtocolDeclarationForm>),
    /// A `temporal` clause (FR-325), boxed for the same reason as
    /// [`Self::Function`].
    Temporal(Box<TemporalClauseForm>),
    /// A `terminal` declaration (FR-382), boxed for the same reason as
    /// [`Self::Function`].
    Terminal(Box<TerminalDeclarationForm>),
    /// A `refinement` declaration (FR-310), boxed for the same reason as
    /// [`Self::Function`].
    Refinement(Box<super::refinement::RefinementForm>),
    /// A `hyper` clause over `behaviours` (FR-171), boxed for the same
    /// reason as [`Self::Function`].
    HyperBehaviours(Box<crate::hyper_clause::HyperBehavioursForm>),
    /// A `hyper` clause over a finite trace domain, boxed for the same
    /// reason as [`Self::Function`].
    HyperFinite(Box<crate::hyper_clause::HyperFiniteForm>),
    /// A `relation` clause (FR-171), boxed for the same reason as
    /// [`Self::Function`].
    ModelRelation(Box<crate::hyper_clause::ModelRelationForm>),
    /// A `random` declaration (FR-311), boxed for the same reason as
    /// [`Self::Function`].
    Random(Box<RandomForm>),
    /// A `reward` declaration (FR-311), boxed for the same reason.
    Reward(Box<RewardForm>),
    /// A `delay` declaration (FR-253), boxed for the same reason.
    Delay(Box<DelayForm>),
    /// A `workload` declaration (FR-311), boxed for the same reason.
    Workload(Box<WorkloadForm>),
    /// A `probabilistic` claim (FR-392), boxed for the same reason.
    Probabilistic(Box<ProbabilisticForm>),
    /// A `possible`, `always possible` or `unique path` claim (FR-165),
    /// boxed for the same reason as [`Self::Function`].
    StateGraphClaim(Box<StateGraphClaimForm>),
    /// A `time` declaration (FR-393).
    TimeSource(Box<TimeSourceForm>),
    /// A `time invariant` declaration (FR-393).
    TimeInvariant(Box<TimeInvariantForm>),
    /// An `urgent` declaration (FR-393).
    Urgent(Box<UrgentForm>),
    /// A `taskset` declaration (FSpec FR-419).
    Taskset(Box<TasksetForm>),
    /// A `schedulable` claim (FSpec FR-419).
    Schedulable(Box<SchedulableForm>),
    /// A `response` claim (FSpec FR-419).
    Response(Box<ResponseForm>),
    /// A `release` declaration (FSpec FR-419, FSL FR-249).
    Release(Box<ReleaseForm>),
    /// A `mode` switch declaration (FSpec FR-419, FSL FR-249).
    ModeSwitch(Box<ModeSwitchForm>),
    /// A `hybrid` declaration (FR-447), boxed for the same reason as
    /// [`Self::Function`].
    Hybrid(Box<HybridForm>),
    /// A bounded `synthesis` declaration (FR-754).
    Synthesis(Box<SynthesisForm>),
    /// A `verify` plan declaration (FR-753).
    VerificationPlan(Box<VerificationPlanForm>),
}

/// `minimize e` or `maximize e` on a synthesis declaration (FR-754).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SynthesisDirectionForm {
    /// Choose the least candidate in the domain's cost order.
    Minimize,
    /// Choose the greatest candidate in the domain's cost order.
    Maximize,
}

/// One explicit optimization objective on a synthesis declaration (FR-754).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SynthesisObjectiveForm {
    /// Whether the objective chooses the least or greatest value.
    pub direction: SynthesisDirectionForm,
    /// The objective expression and all of its source spans.
    pub expression: ExpressionForm,
    /// The expression's tokens from first to last joined by one space,
    /// comments and whitespace dropped (FSpec FR-322 objective `text`).
    pub text: String,
    /// The span from the direction word through the expression.
    pub span: Span,
}

/// One bounded synthesis declaration (FR-754), with each expression and
/// source name carried in the S2 form for checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SynthesisForm {
    /// The authored declaration name.
    pub name: DeclaredName,
    /// The selected profile alias.
    pub profile: UsingAlias,
    /// Candidate grammar type, as authored.
    pub grammar: NameForm,
    /// Finite candidate domain type, as authored.
    pub domain: NameForm,
    /// Optional `minimize` or `maximize` objective.
    pub objective: Option<SynthesisObjectiveForm>,
    /// The `satisfies` predicate and each of its source spans.
    pub satisfies: ExpressionForm,
    /// The source span of the `satisfies { ... }` block.
    pub satisfies_span: Span,
    /// The complete source spelling retained for later stages.
    pub source: String,
    /// The declaration's source span.
    pub span: Span,
}

/// The S2 source identity of a verification plan (FR-753).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerificationPlanForm {
    /// The authored declaration name.
    pub name: DeclaredName,
    /// The selected profile alias.
    pub profile: UsingAlias,
    /// The plan's checks, in source order.
    pub steps: Vec<VerificationStepForm>,
    /// The complete source spelling retained for later stages.
    pub source: String,
    /// The declaration's source span.
    pub span: Span,
}

/// One named verification step in a [`VerificationPlanForm`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerificationStepForm {
    /// The step's authored name.
    pub name: DeclaredName,
    /// The claim name.
    pub claim: NameForm,
    /// The evidence method name.
    pub method: NameForm,
    /// The verification domain name.
    pub domain: NameForm,
    /// Names of prerequisite steps, in source order.
    pub depends: Vec<DeclaredName>,
    /// Optional finite method bound.
    pub bound: Option<String>,
    /// The bound literal's span, when `bound` is present.
    pub bound_span: Option<Span>,
    /// The step's source span.
    pub span: Span,
}

/// The longest each explicit heap stack grew in this thread, by name, so a
/// test can show each stack grows by a constant per CST node S1 charged.
#[cfg(test)]
pub(crate) mod stack_peak {
    use std::cell::RefCell;
    use std::collections::BTreeMap;

    thread_local! {
        static PEAKS: RefCell<BTreeMap<&'static str, usize>> =
            const { RefCell::new(BTreeMap::new()) };
    }

    /// Record that `stack` holds `len` entries.
    pub(crate) fn note(stack: &'static str, len: usize) {
        PEAKS.with(|peaks| {
            let mut peaks = peaks.borrow_mut();
            let peak = peaks.entry(stack).or_insert(0);
            *peak = (*peak).max(len);
        });
    }

    /// Counts a `filament_walk` walk's task stack from the walker's side:
    /// entering a node trades its enter task for its frame and adds one
    /// task per child, and exiting drops the frame.
    pub(crate) struct Gauge {
        stack: &'static str,
        live: usize,
    }

    impl Gauge {
        /// A gauge for a walk that starts with its root's enter task.
        pub(crate) fn new(stack: &'static str) -> Self {
            Self { stack, live: 1 }
        }

        /// A node was entered and named `children` children.
        pub(crate) fn enter(&mut self, children: usize) {
            self.live += children;
            note(self.stack, self.live);
        }

        /// A node was exited.
        pub(crate) fn exit(&mut self) {
            self.live -= 1;
        }
    }

    /// The longest `stack` grew since the last call, which resets it.
    pub(crate) fn take(stack: &'static str) -> usize {
        PEAKS.with(|peaks| peaks.borrow_mut().remove(stack).unwrap_or(0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// Nesting depth for the deep-arena tests (ADR-030 D-6).
    const LEVELS: usize = 100_000;

    /// Run `run` on a thread with a 512 KiB stack.
    fn on_small_stack(run: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("spawn a 512 KiB thread")
            .join()
            .expect("the arena's traits do not overflow a 512 KiB stack");
    }

    /// The depth of the tree: one forward loop over the arena, each node's
    /// depth one more than its deepest child's.
    fn depth(tree: &Expression) -> usize {
        let mut depths: Vec<usize> = Vec::with_capacity(tree.len());
        for node in tree.iter() {
            let deepest = node
                .node()
                .children()
                .into_iter()
                .map(|child| depths[child.index()])
                .max()
                .unwrap_or(0);
            depths.push(deepest + 1);
        }
        depths.last().copied().unwrap_or(0)
    }

    /// FR-356-AC-8: a type form nested 1,000,000 deep drops, through
    /// `drop_children`, on a 512 KiB stack.
    #[trace("FR-356-AC-8")]
    #[test]
    fn deep_type_form_drops_through_drop_children_on_a_small_stack() {
        on_small_stack(|| {
            let span = Span { start: 0, end: 0 };
            let mut form = TypeForm::name("T", span);
            for _ in 0..1_000_000 {
                form = TypeForm::name("T", span).with_arguments(vec![form]);
            }
            drop(form);
        });
    }

    #[test]
    fn expression_tree_equality_ignores_field_token_locations() {
        let field_read = |start| {
            let member_span = Span {
                start,
                end: start + 2,
            };
            Expression::compose([Expression::name("got")], |[operand]| ExprNode::Field {
                operand,
                field: "ok".into(),
                member_span: Some(member_span),
            })
        };

        let listed = field_read(10);
        let guard = field_read(40);
        assert!(listed.root().same_tree(guard.root()));
        assert!(!listed
            .root()
            .same_tree(Expression::field(Expression::name("got"), "ready").root()));
    }

    /// A 100,000-deep tree, alternating single-, two- and many-operand
    /// forms, clones, compares equal to its clone, formats for debug and
    /// drops on a 512 KiB stack.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn a_deep_arena_clones_compares_formats_and_drops_on_a_small_stack() {
        on_small_stack(|| {
            let mut builder = ExpressionBuilder::new();
            let mut inner = builder.push(ExprNode::Name("bottom".into())).unwrap();
            for level in 1..LEVELS {
                let mut leaf = || builder.push(ExprNode::Name("x".into())).unwrap();
                let node = match level % 5 {
                    0 => ExprNode::Not(inner),
                    1 => ExprNode::Binary {
                        operator: BinaryOperator::Add,
                        left: inner,
                        right: leaf(),
                    },
                    2 => ExprNode::Let {
                        name: "v".to_owned(),
                        annotation: None,
                        value: leaf(),
                        body: inner,
                    },
                    3 => ExprNode::Call {
                        name: "f".into(),
                        arguments: vec![leaf(), inner],
                    },
                    _ => ExprNode::Record {
                        name: "R".into(),
                        fields: vec![
                            ("a".to_owned(), FieldInitializer::Null),
                            ("b".to_owned(), FieldInitializer::Value(inner)),
                        ],
                    },
                };
                inner = builder.push(node).unwrap();
            }
            let tree = builder.build().expect("the builder holds one tree");
            assert_eq!(depth(&tree), LEVELS);
            let copy = tree.clone();
            assert_eq!(copy, tree);
            let rendered = format!("{tree:?}");
            assert!(rendered.starts_with(&format!("#{} ", tree.len() - 1)));
            assert_eq!(
                rendered.matches("Name(NameForm { name: \"bottom\"").count(),
                1
            );
            drop(copy);
            drop(tree);
        });
    }

    #[trace("TC-3302", "FR-356-AC-13")]
    #[test]
    fn expression_fold_visits_ids_in_order_and_preserves_child_positions() {
        let mut builder = ExpressionBuilder::new();
        let condition = builder.push(ExprNode::Name("condition".into())).unwrap();
        let first_argument = builder.push(ExprNode::Name("first".into())).unwrap();
        let second_argument = builder.push(ExprNode::Name("second".into())).unwrap();
        let third_argument = builder.push(ExprNode::Name("third".into())).unwrap();
        let otherwise = builder.push(ExprNode::Name("otherwise".into())).unwrap();
        let call = builder
            .push(ExprNode::Call {
                name: "choose".into(),
                arguments: vec![first_argument, second_argument, third_argument],
            })
            .unwrap();
        builder
            .push(ExprNode::If {
                condition,
                then: call,
                otherwise,
            })
            .unwrap();
        let expression = builder.build().expect("the builder holds one expression");

        let mut visits = Vec::new();
        let root = expression.fold(|node, children| {
            let id = node.id().index();
            visits.push((id, children.to_vec()));
            id
        });

        assert_eq!(
            visits.iter().map(|(id, _)| *id).collect::<Vec<_>>(),
            (0..expression.len()).collect::<Vec<_>>()
        );
        assert_eq!(visits[5].1, [1, 2, 3], "call arguments keep their order");
        assert_eq!(
            visits[6].1,
            [0, 5, 4],
            "if children follow condition, then, else"
        );
        assert_eq!(root, expression.root_id().index());
    }

    #[trace("TC-3302", "FR-356-AC-13")]
    #[test]
    fn deep_expression_fold_runs_on_a_small_stack() {
        let mut builder = ExpressionBuilder::new();
        let mut child = builder
            .push(ExprNode::Name("leaf".into()))
            .expect("the leaf is accepted");
        for _ in 1..LEVELS {
            child = builder
                .push(ExprNode::Negate(child))
                .expect("each unary node names an earlier node");
        }
        let expression = builder.build().expect("the builder holds one expression");

        on_small_stack(move || {
            let count = expression.fold(|_, children| 1 + children.iter().copied().sum::<usize>());
            assert_eq!(count, LEVELS);
        });
    }

    /// Composing subtrees appends each one after the nodes already there and
    /// shifts its ids, so every child still names its own subtree.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn composed_subtrees_keep_their_children() {
        let left = Expression::binary(
            BinaryOperator::Subtract,
            Expression::name("a"),
            Expression::name("b"),
        );
        let tree = Expression::binary(
            BinaryOperator::Add,
            left,
            Expression::logical_not(Expression::name("c")),
        );
        assert_eq!(
            format!("{tree:?}"),
            "#5 Binary { operator: Add, left: #2, right: #4 } \
             [#2 Binary { operator: Subtract, left: #0, right: #1 } \
             [#0 Name(NameForm { name: \"a\", segments: [\"a\"], span: Span { start: 0, end: 0 } }), #1 Name(NameForm { name: \"b\", segments: [\"b\"], span: Span { start: 0, end: 0 } })], #4 Not(#3) [#3 Name(NameForm { name: \"c\", segments: [\"c\"], span: Span { start: 0, end: 0 } })]]"
        );
        let built = {
            let mut builder = ExpressionBuilder::new();
            let a = builder.push(ExprNode::Name("a".into())).unwrap();
            let b = builder.push(ExprNode::Name("b".into())).unwrap();
            let left = builder
                .push(ExprNode::Binary {
                    operator: BinaryOperator::Subtract,
                    left: a,
                    right: b,
                })
                .unwrap();
            let c = builder.graft(Expression::logical_not(Expression::name("c")));
            builder
                .push(ExprNode::Binary {
                    operator: BinaryOperator::Add,
                    left,
                    right: c,
                })
                .unwrap();
            builder.build().unwrap()
        };
        assert_eq!(built, tree);
    }

    /// A builder refuses a node that names a child it has not stored, so an
    /// arena never holds an id past its own nodes.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn a_builder_refuses_an_unknown_child() {
        let foreign = Expression::logical_not(Expression::name("x")).root_id();
        let mut builder = ExpressionBuilder::new();
        assert_eq!(
            builder.push(ExprNode::Not(foreign)),
            Err(TreeRefusal::UnknownChild(foreign))
        );
        assert_eq!(builder.build(), Err(TreeRefusal::Empty));
    }

    /// A builder refuses a child named by two parents, or twice by one, and
    /// a build that would leave a node other than the root with no parent:
    /// what it builds is always one tree.
    #[trace("TC-724", "FR-257-AC-1")]
    #[trace("TC-3302", "FR-356-AC-13")]
    #[test]
    fn a_builder_builds_only_one_tree() {
        let mut builder = ExpressionBuilder::new();
        let x = builder.push(ExprNode::Name("x".into())).unwrap();
        builder.push(ExprNode::Not(x)).unwrap();
        assert_eq!(
            builder.push(ExprNode::Negate(x)),
            Err(TreeRefusal::ClaimedTwice(x))
        );
        let y = builder.push(ExprNode::Name("y".into())).unwrap();
        assert_eq!(
            builder.push(ExprNode::Binary {
                operator: BinaryOperator::Add,
                left: y,
                right: y,
            }),
            Err(TreeRefusal::ClaimedTwice(y))
        );
        assert_eq!(builder.build(), Err(TreeRefusal::Unclaimed(ExprId(1))));
    }

    /// `respell_names` rewrites the names a tree reads and binds, in
    /// binding order, and keeps every child where it was.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn respell_names_rewrites_references_and_binders() {
        let tree = Expression::let_in(
            "v",
            Expression::name("x"),
            Expression::binary(
                BinaryOperator::Add,
                Expression::name("v"),
                Expression::integer(1_i64),
            ),
        );
        let renamed = tree.respell_names(|_, spellings| {
            if let Some(name) = spellings.reference {
                name.set_spelling(format!("{}1", name.name));
            }
            for binder in spellings.binders {
                binder.push('2');
            }
        });
        assert_eq!(
            renamed,
            Expression::let_in(
                "v2",
                Expression::name("x1"),
                Expression::binary(
                    BinaryOperator::Add,
                    Expression::name("v1"),
                    Expression::integer(1_i64)
                ),
            )
        );
        assert_eq!(renamed.root_node().binders(), ["v2"]);
    }

    /// `respelled` rewrites each node's payload in place and keeps the
    /// tree's shape: a rewrite that renames a name lands, and one that
    /// points a node at another child refuses the copy.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn respelled_rewrites_payloads_and_keeps_the_shape() {
        let tree = Expression::binary(
            BinaryOperator::Add,
            Expression::name("x"),
            Expression::name("y"),
        );
        let renamed = tree
            .respelled(|_, node| {
                if let ExprNode::Name(name) = node {
                    name.set_spelling(format!("{}1", name.name));
                }
            })
            .expect("a rename keeps the shape");
        assert_eq!(
            renamed,
            Expression::binary(
                BinaryOperator::Add,
                Expression::name("x1"),
                Expression::name("y1"),
            )
        );
        let rewired = tree.respelled(|_, node| {
            if let ExprNode::Binary { left, right, .. } = node {
                std::mem::swap(left, right);
            }
        });
        assert_eq!(rewired, Err(ShapeChanged(tree.root_id())));
    }
}

#[cfg(test)]
mod integer_literal_tests {
    use super::IntegerLiteral;
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

    #[test]
    fn a_literal_is_held_as_the_canonical_spelling_of_its_number() {
        for (written, canonical) in [
            ("0", "0"),
            ("-0", "0"),
            ("007", "7"),
            ("+12", "12"),
            ("-0042", "-42"),
        ] {
            assert_eq!(IntegerLiteral::parse(written).unwrap().as_str(), canonical);
        }
        for refused in ["", "-", "1_0", "0x10", "1.5", " 1"] {
            assert_eq!(IntegerLiteral::parse(refused), None, "{refused:?}");
        }
        assert_eq!(IntegerLiteral::from(i128::MIN).as_str().len(), 40);
    }

    #[test]
    fn the_kernel_integer_is_built_only_under_the_callers_bounds() {
        let limits = |integer_bits| ValueLimits {
            integer_bits,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 8,
            value_occurrences: 8,
        };
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 16);
        let literal = IntegerLiteral::parse("1000000000000000000000000000").unwrap();
        let roomy = Bounds::new(limits(128), Cancel::new());
        assert!(literal.to_integer(&roomy, &storage).is_ok());
        let tight = Bounds::new(limits(16), Cancel::new());
        assert!(literal.to_integer(&tight, &storage).is_err());
    }
}
