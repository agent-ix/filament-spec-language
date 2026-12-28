// SPDX-License-Identifier: AGPL-3.0-or-later
//! The typing loop: [`Typer::check_as`] and [`Typer::infer`] type
//! an expression on an explicit heap stack, not the host stack.
//!
//! A form whose operands are still to type is a [`Frame`] on that stack.
//! The loop either descends into the next operand ([`Goal`]) or hands the
//! node it just typed to the frame below, which types its next operand or
//! finishes its own node. The host stack a check needs is therefore the same
//! at every nesting depth, and an expression of any depth checks within the
//! node ceiling (FR-258). Each frame is pushed for a form whose node
//! `Typer::enter` has already charged against that ceiling, so the frame
//! stack grows by at most a constant per charged node.
//!
//! Operands are typed in the order the earlier recursive typer typed
//! them, and every node charge, binding, formed unit and refusal happens at
//! the same point of that order, so every checked tree, slot and refusal is
//! that typer's.

use filament_checked::model::timed::ClockPlaceStep;
use filament_checked::node::{
    CheckedLiteral, Connective, ConnectiveOrigin, IndexedKind, IntegerDivisionOperator, NodeKind,
    RecordSlot, Visit,
};
use filament_exact::StorageBox;

use super::native_literal::NativeConstructor;
use super::{
    catalogued_step, contains_pre_eligible_read, contextual, ineligible, is_integer, mismatch,
    node, refuse, LocalKind, Typer,
};
use crate::check::call_target::{resolve_target, ResolvedTarget};
use crate::check::family::Application;
use crate::check::ir::IntegerRange;
use crate::check::refusal::{
    CheckCause, IdentityForm, IdentityNode, KeyFault, Obligation, SemanticCheckRefusal,
};
use crate::check::source_facts::NodeDraft;
use crate::check::sum_case::{ArmHead, CaseBuilder, UnionMember, UnionRef};
use crate::check::type_form::{IntegerOutsideI128, IntegerSite};
use crate::model::state::MemberBound;
use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::node::NodeId;
use filament_checked::node::Slot;
use filament_checked::CheckedBody;
use filament_exact::{
    compare_keys, ArithmeticOperator, CollectionKind, CollectionType, DecimalType, FloatType,
    IeeeValue, IeeeWidth, IllTypedCause, Integer, IntegerInterval, MapType, NodeKey,
    OrderingOperator, Rational, RationalDomain, RoundingMode, Value, ValueType,
};
use filament_semantic_value::absence::AbsenceMode;
use filament_semantic_value::call::WrongSnapshotCause;
use filament_semantic_value::declaration::{
    CompositeShape, EqualityOperand, EqualityOperator, FieldDeclaration, FieldRef,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_forms::{
    Accumulation, BinaryOperator, BinderQuery, CaseForm, ClauseKind, ExprId, ExprNode, ExprRef,
    Expression, FieldInitializer, NameForm, PopulationForm, StringLiteral, TypeForm,
};
use fsl_foundation::Span;
use ix_trace_rs::{implements, string_edge};

/// An operand's expected type or hint: borrowed from the declarations or
/// the caller, or retained when an operand typed before it formed it. A
/// retained type's bytes are reserved from the pass's storage and released
/// when its last holder drops it.
#[derive(Clone, Debug)]
enum Want<'r> {
    Borrowed(&'r ValueType),
    Shared(StorageBox<ValueType>),
}

impl Want<'_> {
    /// `value_type` retained under `typer`'s bounds and storage, a stop
    /// refused at `location`.
    fn owned(
        value_type: ValueType,
        typer: &Typer<'_>,
        location: &Location,
    ) -> Result<Self, SemanticCheckRefusal> {
        StorageBox::admitted(value_type, typer.bounds(), typer.storage())
            .map(Self::Shared)
            .map_err(|stop| typer.stopped(location, &stop))
    }
}

impl std::ops::Deref for Want<'_> {
    type Target = ValueType;

    fn deref(&self) -> &ValueType {
        match self {
            Self::Borrowed(value_type) => value_type,
            Self::Shared(value_type) => value_type,
        }
    }
}

/// The type a condition, a connective's operand, a filter, a quantifier or
/// a count predicate is checked against.
static BOOLEAN: ValueType = ValueType::Boolean;
static INTEGER: ValueType = ValueType::Integer;

fn boolean<'r>() -> Want<'r> {
    Want::Borrowed(&BOOLEAN)
}

/// The type of the binder of `seq(i in low .. high: e)` and the declared
/// maximum length of the sequence, from the static bounds of `low` and
/// `high` (FR-139, FSpec FR-376): `i` is `Int[lo_min, hi_max]` and the
/// maximum is `max(0, hi_max - lo_min + 1)`. An operand with no static bound
/// leaves `i` an `Integer` and the sequence with no maximum.
fn seq_binder(
    typer: &Typer<'_>,
    (low, high): (Option<IntegerRange>, Option<IntegerRange>),
    location: &Location,
) -> Result<(ValueType, Option<u64>), SemanticCheckRefusal> {
    use filament_exact::{evaluate_integer_arithmetic, IntegerArithmetic};
    let (Some((lower, _)), Some((_, high_upper))) = (low, high) else {
        return Ok((ValueType::Integer, None));
    };
    let (bounds, storage) = (typer.bounds(), typer.storage());
    let span = typer.completed(
        evaluate_integer_arithmetic(
            IntegerArithmetic::Subtract(&high_upper, &lower),
            None,
            bounds,
            storage,
        ),
        location,
    )?;
    let length = typer.completed(
        evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&span, &Integer::one()),
            None,
            bounds,
            storage,
        ),
        location,
    )?;
    // An empty range (`high_upper < lower`, a length of at most zero) never
    // binds `i`; keep its interval well formed.
    let upper = if length.is_negative() || length.is_zero() {
        lower
            .checked_copy(bounds, storage)
            .map_err(|stop| typer.stopped(location, &stop))?
    } else {
        high_upper
    };
    let interval = IntegerInterval::construct(lower, upper, bounds, storage)
        .map_err(|stop| typer.stopped(location, &stop))?;
    let maximum = if length.is_negative() {
        0
    } else {
        length
            .to_u64()
            .ok_or_else(|| refuse(location, CheckCause::UnrepresentableBound))?
    };
    Ok((ValueType::Int(interval), Some(maximum)))
}

/// The population operand node of `population` at `location` (FR-391).
fn population_operand(population: &super::NamedPopulation, location: &Location) -> NodeDraft {
    node(
        NodeKind::NamedPopulation {
            population: population.key.clone(),
            members: population.members.clone(),
        },
        ValueType::Population(population.domain.maximum()),
        location,
    )
}

/// `Int[low, high]`.
fn int_type(
    typer: &Typer<'_>,
    low: Integer,
    high: Integer,
    location: &Location,
) -> Result<ValueType, SemanticCheckRefusal> {
    match IntegerInterval::construct(low, high, typer.bounds(), typer.storage()) {
        Ok(interval) => Ok(ValueType::Int(interval)),
        Err(filament_exact::Stop::Semantic(filament_exact::SemanticStop::EmptyIntegerInterval)) => {
            Err(refuse(location, CheckCause::UnrepresentableBound))
        }
        Err(stop) => Err(typer.stopped(location, &stop)),
    }
}

/// A two-segment name whose alias also names an enum of the unit (FR-391
/// "Resolution"): ambiguous, naming the alias, which the model selection and
/// the enum both declare. Neither declaration is a position of the checked
/// tree, so the one locus is the name.
fn qualified_name_refusal(refusal: SemanticCheckRefusal, name: &NameForm) -> SemanticCheckRefusal {
    if name.is_qualified()
        && matches!(refusal.cause.as_ref(), CheckCause::MissingName(missing) if missing == &name.name)
    {
        SemanticCheckRefusal {
            location: refusal.location,
            cause: Box::new(CheckCause::MissingQualifiedName(name.clone())),
        }
    } else {
        refusal
    }
}

fn ambiguous_alias(name: &str, location: &Location) -> SemanticCheckRefusal {
    let alias = name.split("::").next().unwrap_or(name);
    refuse(
        location,
        CheckCause::AmbiguousName {
            name: alias.to_owned(),
            loci: vec![location.clone()],
        },
    )
}

/// `ambiguous_declaration`/`ambiguous-name` for a source population named
/// like a binder or parameter in scope, at the use.
fn ambiguous_source_population(name: &str, location: &Location) -> SemanticCheckRefusal {
    refuse(
        location,
        CheckCause::AmbiguousName {
            name: name.to_owned(),
            loci: vec![location.clone(), location.child(0)],
        },
    )
}

/// `missing_declaration`/`missing-name` for a two-segment `M::P` name that
/// names no population here, located at its second segment (FR-391
/// "Resolution").
fn missing_segment(name: &str, location: &Location) -> SemanticCheckRefusal {
    missing_segment_at(name, location, None)
}

/// [`missing_segment`] for a name written at `span`, when its form records
/// one (an empty span is a form not read from a source unit).
fn missing_segment_at(name: &str, location: &Location, span: Option<Span>) -> SemanticCheckRefusal {
    let offset = name.rfind("::").map_or(0, |at| at + 2);
    refuse(
        location,
        CheckCause::MissingSegment {
            name: name.to_owned(),
            offset,
            span: span.filter(|span| span.start < span.end),
        },
    )
}

/// Where a typed operand is admitted.
enum Expected<'r> {
    /// Where this type is expected ([`Typer::check_as`]): an integer is
    /// coerced into it.
    Checked(Want<'r>),
    /// As a dispatch call's argument of this declared parameter type:
    /// identical, or a reference upcast.
    Argument(Want<'r>),
}

impl Expected<'_> {
    fn into_type(
        self,
        typer: &Typer<'_>,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        match self {
            Self::Checked(required) | Self::Argument(required) => {
                typer.copy_type(&required, location)
            }
        }
    }
}

/// How a conditional's branches or a `let`'s body is typed.
enum Branches<'r> {
    /// Admitted where expected, like the conditional or `let` itself.
    Expected(Expected<'r>),
    /// Inferred, with this hint for a contextual literal.
    Inferred(Option<Want<'r>>),
}

impl<'r> Branches<'r> {
    /// The goal of typing `expression`, a branch or body, at `location`.
    fn goal<'e>(&self, expression: ExprRef<'e>, location: Location) -> Goal<'e, 'r> {
        match self {
            Self::Expected(Expected::Checked(required)) => {
                Goal::Expect(expression, Expected::Checked(required.clone()), location)
            }
            Self::Expected(Expected::Argument(required)) => {
                Goal::Expect(expression, Expected::Argument(required.clone()), location)
            }
            Self::Inferred(hint) => Goal::Infer(expression, hint.clone(), location),
        }
    }
}

/// Typing one sub-expression.
enum Goal<'e, 'r> {
    /// Type it where a type is expected.
    Expect(ExprRef<'e>, Expected<'r>, Location),
    /// Infer its type ([`Typer::infer`]), with a hint for a contextual
    /// literal.
    Infer(ExprRef<'e>, Option<Want<'r>>, Location),
}

/// What the loop does next.
#[allow(
    clippy::large_enum_variant,
    reason = "Step is a per-iteration return value, never stored in a Vec; boxing its typed NodeDraft would add an allocation per checked node"
)]
enum Step<'e, 'r> {
    /// Type a sub-expression.
    Descend(Goal<'e, 'r>),
    /// Hand this typed node to the frame below.
    Typed(NodeDraft),
}

/// A `ref(p)` waiting on the owner of its place and the selectors on the way.
struct ClockRefFrame<'e> {
    /// The steps below the owner, outermost last.
    path: Vec<RefStep<'e>>,
    /// The `ref` node's location.
    location: Location,
    /// The typed owner, once seen.
    owner: Option<NodeDraft>,
    /// The selector nodes typed so far.
    selectors: Vec<NodeDraft>,
}

/// One step of the place `ref` names: a field, or a selector `[s]` with the
/// expression it holds and its location.
enum RefStep<'e> {
    Field(&'e str),
    Select(ExprRef<'e>, Location),
}

/// A form waiting on the node of one of its operands.
#[allow(clippy::large_enum_variant)] // a boxed ValueType would bypass the storage budget
enum Frame<'e, 'r> {
    /// Admit the typed node where this type is expected ([`coerce`]).
    Coerce(Want<'r>),
    /// Admit the typed node as a dispatch argument of this parameter type,
    /// refusing at this location.
    Upcast(Want<'r>, Location),
    If(Box<IfFrame<'e, 'r>>),
    Let(Box<LetFrame<'e, 'r>>),
    Case(Box<CaseFrame<'e, 'r>>),
    Connective(Box<ConnectiveFrame<'e>>),
    Peer(Box<PeerFrame<'e, 'r>>),
    Unary(Box<UnaryFrame<'r>>),
    BytesConcat(Box<BytesConcatFrame<'e>>),
    /// `e.f`: the field name and the form's location.
    Field(&'e str, Option<Span>, Location),
    /// `operand[index]` after its source expression is typed.
    Index(Box<IndexFrame<'e>>),
    /// The key type of a map index after its key expression is typed.
    IndexKey(Box<(NodeDraft, Location)>),
    /// The element-position obligation after the index has integer type.
    IndexPosition(
        NodeId,
        filament_checked::node::IndexedKind,
        ValueType,
        ExprRef<'e>,
        Location,
    ),
    /// `present(r.f)` or `present(r.f.c)` of a guarded clock place: the
    /// field's name, the union case, and the `present` node's location;
    /// admits the typed owner `r` (FR-230 "Presence is derived").
    PlacePresence(String, Option<String>, Location),
    /// `ref(r.f[s]...)` of a clock place: the path below the owner `r`, then
    /// each selector as typed; admits the typed owner and selectors in turn
    /// (FR-230 "Clock references", "Selection").
    ClockRef(Box<ClockRefFrame<'e>>),
    /// `forall(e in r.q: present(e))` (`true`) or `exists(..)` over a
    /// `Sequence<Option<Clock>>` place: the field, the quantifier and the
    /// query's location; admits the typed owner `r` (FR-415-AC-20).
    SlotPresence(&'e str, bool, Location),
    Attribute(Box<AttributeFrame<'e>>),
    Application(Box<ApplicationFrame<'e, 'r>>),
    MinMax(Box<MinMaxFrame<'e, 'r>>),
    Record(Box<RecordFrame<'e, 'r>>),
    Collection(Box<CollectionFrame<'e>>),
    /// An index interpretation admitted while resolving a same-spelled
    /// collection literal; retains the literal refusal if its static
    /// selector obligation cannot be proved.
    CollectionIndexFallback(SemanticCheckRefusal, u64),
    Map(Box<MapFrame<'e>>),
    Query(Box<QueryFrame<'e>>),
    Accumulate(Box<AccumulateFrame<'e>>),
    Tally(Box<TallyFrame<'e>>),
    Population(Box<PopulationFrame<'e>>),
    Seq(Box<SeqFrame<'e>>),
    Contains(Box<ContainsFrame<'e>>),
    Reaches(Box<ReachesFrame<'e>>),
    Lookup(Box<LookupFrame<'e>>),
    Dispatch(Box<DispatchFrame<'e>>),
    DispatchArguments(Box<DispatchArgumentsFrame<'e, 'r>>),
}

/// `if condition then then else otherwise`.
struct IfFrame<'e, 'r> {
    branches: Branches<'r>,
    location: Location,
    stage: IfStage<'e>,
}

/// A scalar `min(left, right)` or `max(left, right)` awaiting its operands.
struct MinMaxFrame<'e, 'r> {
    minimum: bool,
    second: ExprRef<'e>,
    location: Location,
    first: Option<NodeDraft>,
    value_hint: Option<Want<'r>>,
}

#[allow(
    clippy::large_enum_variant,
    reason = "this stage lives inside an already boxed Frame; boxing its NodeDraft payload would add a second allocation per node"
)]
enum IfStage<'e> {
    Condition {
        then: ExprRef<'e>,
        otherwise: ExprRef<'e>,
    },
    Then {
        condition: NodeDraft,
        otherwise: ExprRef<'e>,
    },
    Otherwise {
        condition: NodeDraft,
        then: NodeDraft,
    },
}

/// `let name [: type] = value in body`.
struct LetFrame<'e, 'r> {
    branches: Branches<'r>,
    name: &'e str,
    body: ExprRef<'e>,
    location: Location,
    /// The resolved declared binder type, when annotated.
    annotation: Option<ValueType>,
    /// The unit bounds of the model alias the annotation names.
    bounds: Vec<MemberBound>,
    /// The typed value and the slot it is bound to, once typed.
    value: Option<(NodeDraft, Slot)>,
}

/// `case scrutinee { arms }` (FR-318): the scrutinee first, then each arm
/// whose head resolved, in source order.
struct CaseFrame<'e, 'r> {
    branches: Branches<'r>,
    /// The `case` expression, whose arena holds its scrutinee and bodies.
    expression: ExprRef<'e>,
    case: &'e CaseForm,
    location: Location,
    stage: CaseStage<'r>,
}

enum CaseStage<'r> {
    /// The scrutinee is being typed.
    Scrutinee,
    /// The arms are being resolved and their bodies typed.
    Arms(Box<CaseArms<'r>>),
}

/// The arms of a `case` whose scrutinee is typed.
struct CaseArms<'r> {
    builder: CaseBuilder<'r>,
    /// The next arm to resolve.
    next: usize,
    /// The binders the arms before `next` declare, so a binder's position
    /// among the case's binder name tokens is a running offset.
    binders_before: usize,
    /// The arm whose body is being typed.
    open: Option<OpenArm>,
    /// The result type the arm bodies inferred so far.
    result: Option<ValueType>,
}

/// An arm whose binders are bound and whose body is being typed.
struct OpenArm {
    member: usize,
    binders: Vec<Slot>,
}

/// Which operand of a pair is being typed.
enum Pair<'e, T> {
    /// The first; the other is still to type, at this location.
    First(ExprRef<'e>, Location),
    /// The second; the first is typed.
    Second(T),
}

/// `left and right`, `left or right` or `left implies right`.
struct ConnectiveFrame<'e> {
    connective: Connective,
    location: Location,
    pair: Pair<'e, NodeDraft>,
}

struct BytesConcatFrame<'e> {
    location: Location,
    pair: Pair<'e, NodeDraft>,
}

/// An arithmetic, ordering or equality operator: the non-contextual
/// operand is typed first, so a literal can take its peer's type.
struct PeerFrame<'e, 'r> {
    form: PeerForm<'e, 'r>,
    /// Whether the right operand is typed first.
    right_first: bool,
    location: Location,
}

/// A binary operator typed as an operand pair.
enum PeerOperator {
    Arithmetic(ArithmeticOperator),
    IntegerDivision(IntegerDivisionOperator),
    Ordering(OrderingOperator),
    Equality(EqualityOperator),
}

#[allow(
    clippy::large_enum_variant,
    reason = "this stage lives inside an already boxed Frame; boxing its NodeDraft payload would add a second allocation per node"
)]
enum PeerForm<'e, 'r> {
    Arithmetic {
        operator: ArithmeticOperator,
        hint: Option<Want<'r>>,
        pair: Pair<'e, NodeDraft>,
    },
    IntegerDivision {
        operator: IntegerDivisionOperator,
        pair: Pair<'e, NodeDraft>,
    },
    Ordering {
        operator: OrderingOperator,
        pair: Pair<'e, NodeDraft>,
    },
    Equality {
        operator: EqualityOperator,
        pair: Pair<'e, TypedOperand>,
        /// The target and location of the operand being typed, when it is
        /// a non-collection `convert<T>(e)` compared as converted.
        converted: Option<(ValueType, Location)>,
    },
}

/// A typed `=` operand. The equality operand the pair is first checked with
/// (`checked`, which names a conversion), the one the stored equality
/// compares (`stored`, which compares an already converted operand as typed)
/// and the one authored are each built from copies of the operand's own
/// types when they are read.
pub(super) struct TypedOperand {
    pub(super) node: NodeDraft,
    /// The operand's source type before an explicit equality conversion;
    /// `None` when it is the node's own type.
    converted_from: Option<ValueType>,
    form: OperandForm,
    /// Whether the operand is checked and stored at the builtin `Integer`
    /// node (FR-495-AC-24) instead of its own form.
    as_integer: bool,
}

/// How a typed equality operand's authored, checked and stored operands
/// derive from its source type `S` and the type `T` of its node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OperandForm {
    /// No conversion: every operand is `S` as typed.
    Typed,
    /// A text or IEEE source converted by its own node: authored
    /// `convert<T>(S)`, checked and stored `T` as typed.
    Converted,
    /// An identity conversion: every operand is `convert<T>(S)`.
    Identity,
    /// An exact conversion that is its own `ConvertScalar` node: authored and
    /// checked `convert<T>(C)` for `S`'s compared source `C`, stored `T` as
    /// typed.
    Scalar,
}

/// One of a typed operand's equality operands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OperandRole {
    Authored,
    Checked,
    Stored,
}

impl TypedOperand {
    /// An operand compared as it is typed.
    fn typed(node: NodeDraft) -> Self {
        Self {
            node,
            converted_from: None,
            form: OperandForm::Typed,
            as_integer: false,
        }
    }

    /// An operand `convert<T>(e)` for `e` of type `source`, whose node has
    /// the type `T`.
    fn converting(node: NodeDraft, source: ValueType, form: OperandForm) -> Self {
        Self {
            node,
            converted_from: Some(source),
            form,
            as_integer: false,
        }
    }

    /// The operand's source type before an explicit equality conversion.
    pub(super) fn source_type(&self) -> &ValueType {
        self.converted_from.as_ref().unwrap_or(&self.node.value_type)
    }

    /// Whether the operand is an explicit conversion, an identity
    /// conversion included.
    pub(super) fn converts(&self) -> bool {
        self.form != OperandForm::Typed
    }

    /// The types that the equality decision owns after a separate conversion has run.
    pub(super) fn equality_type_facts(&self) -> (&ValueType, Option<&ValueType>) {
        if self.form == OperandForm::Converted {
            (&self.node.value_type, None)
        } else {
            (
                self.source_type(),
                self.converts().then_some(&self.node.value_type),
            )
        }
    }

    /// Check and store this operand at the builtin `Integer` node
    /// (FR-495-AC-24).
    pub(super) fn compare_as_integer(&mut self) {
        self.as_integer = true;
    }

    /// Whether the checked operand names a conversion.
    pub(super) fn checks_a_conversion(&self) -> bool {
        !self.as_integer && matches!(self.form, OperandForm::Identity | OperandForm::Scalar)
    }

    /// Whether the stored operand differs from the checked one.
    pub(super) fn stores_differently(&self) -> bool {
        !self.as_integer && self.form == OperandForm::Scalar
    }

    /// The equality operand of `role`, built from copies of this operand's
    /// types under `typer`'s bounds.
    pub(super) fn operand(
        &self,
        typer: &Typer<'_>,
        role: OperandRole,
    ) -> Result<EqualityOperand, SemanticCheckRefusal> {
        let location = &self.node.location;
        let source = || typer.copy_type(self.source_type(), location);
        let target = || typer.copy_type(&self.node.value_type, location);
        if self.as_integer && role != OperandRole::Authored {
            return Ok(EqualityOperand::typed(ValueType::Integer));
        }
        Ok(match (self.form, role) {
            (OperandForm::Typed, _) => EqualityOperand::typed(source()?),
            (OperandForm::Converted, OperandRole::Authored) | (OperandForm::Identity, _) => {
                EqualityOperand::converted(source()?, target()?)
            }
            (OperandForm::Converted, OperandRole::Checked | OperandRole::Stored)
            | (OperandForm::Scalar, OperandRole::Stored) => EqualityOperand::typed(target()?),
            (OperandForm::Scalar, OperandRole::Authored | OperandRole::Checked) => {
                EqualityOperand::converted(
                    typer.compared_source(self.source_type(), location)?,
                    target()?,
                )
            }
        })
    }
}

/// A form over one operand whose node it finishes once the operand is
/// typed.
struct UnaryFrame<'r> {
    form: Unary<'r>,
    location: Location,
}

/// A bracket read waiting on its source expression.
struct IndexFrame<'e> {
    index: ExprRef<'e>,
    location: Location,
}

enum Unary<'r> {
    Negate(Option<Want<'r>>),
    Power(Integer),
    Not,
    Present,
    Value,
    OptionSome(Option<Want<'r>>),
    Deref,
    Pre,
    Flatten,
    DropFirst,
    Size(Option<ValueType>),
    BytesLength,
    Convert(ValueType),
    AllInstances(ValueType),
}

/// Whether an HP-1 relation's `pre(...)` contains a receiver-state read.
/// Operation arguments and results are execution inputs, not model state, so
/// they do not by themselves make a pre-read meaningful.
#[string_edge]
fn relation_pre_eligible(expression: ExprRef<'_>, hyper: &super::HyperTyping) -> bool {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        if let ExprNode::Field { operand, field, .. } = expression.node() {
            if field == "self"
                && matches!(expression.at(*operand).node(), ExprNode::Name(name)
                    if hyper.executions.contains_key(&name.name))
            {
                return true;
            }
        }
        pending.extend(expression.children());
    }
    false
}

/// Whether an unqualified expression call names the built-in present-option
/// value constructor. This is a source-spelling intake point, like the native
/// literal classifier.
#[ix_trace_rs::string_edge]
pub(super) fn is_option_some_constructor(name: &str) -> bool {
    name == "Some"
}

/// `deref(r).f`, its `deref(r)` operand at `operand_location`.
struct AttributeFrame<'e> {
    field: &'e str,
    member_span: Option<Span>,
    operand_location: Location,
    location: Location,
}

/// What an [`ApplicationFrame`] applies: `Value`'s call target, or the
/// `SumCase` family's union member (FR-317).
enum Callee<'r> {
    Value(Application<'r>),
    Union(UnionMember<'r>),
}

impl<'r> Callee<'r> {
    /// The type the argument at `index` is checked against.
    fn parameter(
        &self,
        index: usize,
        typer: &Typer<'_>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        match self {
            Self::Value(application) => application.parameter(index, typer, location),
            Self::Union(member) => member
                .parameter(index)
                .map(|parameter| typer.copy_type(parameter, location))
                .transpose(),
        }
    }

    /// The declared parameter type at `index` of a function or imported
    /// call, or a union member's declared payload type (FR-317-AC-7), the
    /// positions whose argument type node FR-347 and FR-149-AC-30 compare.
    fn call_parameter(
        &self,
        index: usize,
        typer: &Typer<'_>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        match self {
            Self::Value(application) => application.call_parameter(index, typer, location),
            Self::Union(_) => self.parameter(index, typer, location),
        }
    }

    /// The expected type of an IEEE intrinsic's next argument.
    fn intrinsic_hint(&self, siblings: &[ValueType]) -> Option<Option<ValueType>> {
        match self {
            Self::Value(application) => application.intrinsic_hint(siblings),
            Self::Union(_) => None,
        }
    }

    /// The node over its checked `arguments`.
    fn finish(
        self,
        arguments: Vec<NodeId>,
        argument_types: Vec<ValueType>,
        location: &Location,
        typer: &Typer<'_>,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        match self {
            Self::Value(application) => {
                application.finish(arguments, argument_types, location, typer)
            }
            Self::Union(member) => Ok(member.finish(arguments, location)),
        }
    }
}

/// Whether an integer of type `source` is admitted where `target` is declared
/// by widening: a different integer type that contains it.
fn integer_widens(source: &ValueType, target: &ValueType) -> bool {
    match (source, target) {
        (ValueType::Integer | ValueType::Int(_), ValueType::Integer) => source != target,
        (ValueType::Int(from), ValueType::Int(to)) => {
            from != to && to.lower() <= from.lower() && from.upper() <= to.upper()
        }
        _ => false,
    }
}

/// A function, tuple-constructor or union-member call.
struct ApplicationFrame<'e, 'r> {
    application: Callee<'r>,
    arguments: Vec<ExprRef<'e>>,
    location: Location,
    /// The source index of each argument in the order they are checked: an
    /// IEEE intrinsic checks its contextual constants after the operands
    /// that type them.
    order: Vec<usize>,
    /// Checked in `order`.
    typed: Vec<NodeId>,
    argument_types: Vec<ValueType>,
    /// The unit bounds of the model alias each source parameter is typed by.
    bounds: Vec<Vec<MemberBound>>,
}

/// A record literal, admitting its initializers in source order.
struct RecordFrame<'e, 'r> {
    /// The record literal, whose arena holds its initializers' values.
    record: ExprRef<'e>,
    key: NodeKey,
    declared: &'r [FieldDeclaration],
    fields: &'e [(String, FieldInitializer)],
    /// The next initializer to admit.
    next: usize,
    /// The next value initializer's location child index.
    child: usize,
    supplied: Vec<Option<RecordSlot<NodeId>>>,
    /// The declared field the operand being typed fills.
    awaiting: Option<usize>,
    location: Location,
}

/// A collection literal, its elements checked against its element type.
struct CollectionFrame<'e> {
    collection_type: CollectionType,
    elements: Vec<ExprRef<'e>>,
    location: Location,
    typed: Vec<NodeId>,
}

/// A map literal whose key and value operands are checked against its
/// contextual map type in authored order.
struct MapFrame<'e> {
    map_type: MapType,
    operands: Vec<ExprRef<'e>>,
    location: Location,
    typed: Vec<NodeId>,
}

/// A one-binder query `q(binder in source: body)`.
struct QueryFrame<'e> {
    query: BinderQuery,
    binder: &'e str,
    body: ExprRef<'e>,
    location: Location,
    /// The typed source, the binder's slot and the source's collection
    /// type, once the source is typed.
    source: Option<(NodeDraft, Slot, StorageBox<CollectionType>)>,
}

#[implements("FSpec-FR-772-AC-5")]
fn clock_collection_consumer(frame: Option<&Frame<'_, '_>>) -> bool {
    match frame {
        Some(Frame::Unary(frame)) => matches!(frame.form, Unary::Size(_)),
        Some(Frame::Query(frame)) => {
            frame.source.is_none()
                && matches!(frame.query, BinderQuery::Forall | BinderQuery::Exists)
        }
        _ => false,
    }
}

/// `fold<A>(acc, x in c: step, identity: i)` or `reduce<A>(acc, x in c:
/// step)`.
struct AccumulateFrame<'e> {
    form: Accumulation,
    value_type: ValueType,
    type_argument: String,
    accumulator: &'e str,
    binder: &'e str,
    step: ExprRef<'e>,
    identity: Option<ExprRef<'e>>,
    location: Location,
    stage: AccumulateStage,
}

#[allow(
    clippy::large_enum_variant,
    reason = "this stage lives inside an already boxed Frame; boxing its NodeDraft payload would add a second allocation per node"
)]
enum AccumulateStage {
    Source,
    Step {
        source: NodeDraft,
        accumulator: Slot,
        binder: Slot,
        source_type: StorageBox<CollectionType>,
        previous_min_max_fold_step: bool,
    },
    Identity(Fold),
}

/// A `fold`/`reduce` whose source and step are typed.
struct Fold {
    source: NodeDraft,
    step: NodeDraft,
    accumulator: Slot,
    binder: Slot,
    source_type: StorageBox<CollectionType>,
    /// Whether the step is in the FR-145 set-and-bag catalog.
    catalogued: bool,
}

/// Whether a summand of type `summand` is of the numeric family of `total`,
/// the type `N` of `sum<N>` (FR-145): any integer for an integer total, any
/// rational for a rational total, any decimal for a decimal total (the
/// addition rounds into `N`, recording the loss), and the very float or unit of
/// a float or quantity total. A bounded quantity of the unit is a
/// quantity of it: its bounds restrict the members, not the sum.
fn summand_of_family(total: &ValueType, summand: &ValueType) -> bool {
    match (total, summand) {
        (ValueType::Integer | ValueType::Int(_), _) => is_integer(summand),
        (ValueType::Rational(_), ValueType::Rational(_)) => true,
        (ValueType::Decimal(_), ValueType::Decimal(_)) => true,
        (ValueType::Float(total), ValueType::Float(summand)) => total == summand,
        (ValueType::Quantity(total), ValueType::Quantity(summand)) => total == summand,
        (ValueType::Quantity(total), ValueType::BoundedQuantity(summand)) => {
            total == summand.unit()
        }
        // FSpec FR-142 "Carried quantity sum": the summand has the very
        // carried type `N` (unit, carrier bounds and mode); none is widened,
        // narrowed or converted implicitly.
        (ValueType::CarriedQuantity(total), ValueType::CarriedQuantity(summand)) => {
            total == summand
        }
        _ => false,
    }
}

/// The type of the total of a plan objective's `Reach.steps.sum(s => e)`,
/// given the complete summand type. Integer ranges total as `Integer`;
/// decimal and rational domains remain the domains the summand declares.
/// Resource limits belong to the evaluation meter, never invented domains.
fn step_sum_total(
    typer: &Typer<'_>,
    summand: &ValueType,
    location: &Location,
) -> Result<Option<ValueType>, SemanticCheckRefusal> {
    Ok(match summand {
        ValueType::Integer | ValueType::Int(_) => Some(ValueType::Integer),
        ValueType::BoundedQuantity(bounded) => Some(ValueType::Quantity(bounded.unit().clone())),
        ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Float(_)
        | ValueType::Quantity(_)
        | ValueType::CarriedQuantity(_) => Some(typer.copy_type(summand, location)?),
        _ => None,
    })
}

/// A counting or summing query.
#[derive(Clone, Copy)]
enum Tally {
    /// `count<N>(x in c: p)`.
    Count,
    /// `sum<N>(x in c: e)`.
    Sum,
}

/// `count<N>(x in c: p)` or `sum<N>(x in c: e)`.
struct TallyFrame<'e> {
    tally: Tally,
    value_type: Option<ValueType>,
    /// The written result type; `None` for a step sum, whose total follows
    /// its summand.
    type_argument: Option<String>,
    binder: &'e str,
    body: ExprRef<'e>,
    location: Location,
    /// The typed source and the binder's slot, once the source is typed.
    source: Option<(NodeDraft, Slot)>,
}

/// Which operand of a population-valued form is being typed.
enum PopulationAwait {
    /// The `where` condition.
    Condition,
    /// The body of `sum` and `only`.
    Body,
}

/// `count`, `sum`, `exists`, `all` or `only` over a concrete population
/// (FR-139).
struct PopulationFrame<'e> {
    form: PopulationForm,
    /// The population's objects, typed.
    source: NodeDraft,
    /// The slot the binder reads.
    slot: Slot,
    /// The body of `sum` and `only`.
    body: Option<ExprRef<'e>>,
    /// The typed condition, once typed.
    typed_condition: Option<NodeDraft>,
    awaiting: PopulationAwait,
    location: Location,
}

/// Which operand of `seq(i in lo .. hi: e)` is being typed.
enum SeqStage {
    Low,
    High {
        low: Box<NodeDraft>,
    },
    Body {
        low: Box<NodeDraft>,
        high: Box<NodeDraft>,
        slot: Slot,
        maximum: Option<u64>,
        binder_type: Box<ValueType>,
    },
}

/// `seq(i in lo .. hi: e)` (FR-139).
struct SeqFrame<'e> {
    binder: &'e str,
    high: ExprRef<'e>,
    body: ExprRef<'e>,
    location: Location,
    stage: SeqStage,
}

/// Which form a [`ContainsFrame`] types: both type `v` as the element type.
#[derive(Clone, Copy)]
enum ProbeForm {
    Contains,
    RemoveOne,
}

/// `contains(c, v)` or `removeOne(c, v)`.
struct ContainsFrame<'e> {
    form: ProbeForm,
    item: ExprRef<'e>,
    location: Location,
    /// The typed collection and its element type, once typed.
    collection: Option<(NodeDraft, ValueType)>,
}

/// `reaches(source, target, edge)` (FR-104): the source is typed first,
/// then the target.
struct ReachesFrame<'e> {
    edge: &'e str,
    location: Location,
    pair: Pair<'e, NodeDraft>,
}

/// `lookup<T>(p, r) absent m`.
struct LookupFrame<'e> {
    target: ValueType,
    reference: ExprRef<'e>,
    absence: AbsenceMode,
    location: Location,
    population: Option<NodeDraft>,
}

/// `receiver.member(args)`, its receiver being typed.
struct DispatchFrame<'e> {
    member: &'e str,
    arguments: Vec<ExprRef<'e>>,
    location: Location,
}

/// `receiver.member(args)`, its receiver typed and resolved to an
/// operation, its arguments being typed.
struct DispatchArgumentsFrame<'e, 'r> {
    receiver: NodeDraft,
    operation_index: usize,
    operation: &'r DispatchOperation,
    arguments: Vec<ExprRef<'e>>,
    location: Location,
    typed: Vec<NodeId>,
}

/// The result type the arm bodies infer once `body`, the next one in source
/// order, is typed (FSpec FR-146 "Case result type"): the type every body
/// shares, `Integer` when every body is `Integer` or an `Int[..]` type, and
/// otherwise a refusal at the first body that has neither.
fn case_result(
    typer: &Typer<'_>,
    result: Option<ValueType>,
    body: &NodeDraft,
) -> Result<ValueType, SemanticCheckRefusal> {
    match result {
        None => typer.copy_type(&body.value_type, &body.location),
        Some(result) if result == body.value_type => Ok(result),
        Some(result) if is_integer(&result) && is_integer(&body.value_type) => {
            Ok(ValueType::Integer)
        }
        Some(_) => Err(mismatch(&body.location)),
    }
}

/// A broken invariant of the `case` frame, never a refusal of the input.
fn case_fault(location: &Location, invariant: &'static str) -> SemanticCheckRefusal {
    refuse(
        location,
        CheckCause::InternalFault(Box::new(KeyFault::StageFault(
            filament_semantic_value::catalog::InternalFault::new("S3", invariant),
        ))),
    )
}

/// `(first, second)` in source order: `second` is the left operand when
/// the right one was typed first.
fn ordered<T>(right_first: bool, first: T, second: T) -> (T, T) {
    if right_first {
        (second, first)
    } else {
        (first, second)
    }
}

impl Typer<'_> {
    /// The value of a literal's kernel construction: a semantic stop is a
    /// literal that has no such value, any other stop a refusal at
    /// `location`.
    fn literal_value<T>(
        &self,
        result: Result<T, filament_exact::Stop>,
        location: &Location,
    ) -> Result<Option<T>, SemanticCheckRefusal> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(filament_exact::Stop::Semantic(_)) => Ok(None),
            Err(stop) => Err(self.stopped(location, &stop)),
        }
    }

    /// The singleton `Rational[..]` type of `value`.
    fn rational_singleton(
        &self,
        value: &Rational,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        let (bounds, storage) = (self.bounds(), self.storage());
        let singleton = |part: &Integer| {
            IntegerInterval::construct(
                part.checked_copy(bounds, storage)?,
                part.checked_copy(bounds, storage)?,
                bounds,
                storage,
            )
        };
        let domain = singleton(value.numerator()).and_then(|numerator| {
            RationalDomain::construct(numerator, singleton(value.denominator())?, bounds, storage)
        });
        Ok(self.literal_value(domain, location)?.map(ValueType::Rational))
    }

    /// The singleton type after a rational conversion under the stage cap.
    fn converted_rational_type(
        &self,
        value: Result<Rational, filament_exact::Stop>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        match value {
            Ok(value) => self.rational_singleton(&value, location),
            Err(filament_exact::Stop::Semantic(_)) => Ok(None),
            Err(stop) => Err(self.exec.rational_stop_refusal(location, &stop)),
        }
    }

    /// A decimal literal used as a quantity scale factor has no peer decimal
    /// type to supply its contextual domain. Give it the exact singleton
    /// domain of its written coefficient and scale; FR-142 scaling consumes
    /// only its exact value, not a widened carrier range.
    fn exact_decimal_literal_type(
        &self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        let ExprNode::DecimalValue {
            coefficient, scale, ..
        } = expression.node()
        else {
            return Ok(None);
        };
        let (bounds, storage) = (self.bounds(), self.storage());
        let domain = coefficient.to_integer(bounds, storage).and_then(|lower| {
            DecimalType::from_bounds(
                lower,
                coefficient.to_integer(bounds, storage)?,
                u64::from(*scale),
                u64::from(*scale),
                RoundingMode::Exact,
                bounds,
                storage,
            )
        });
        Ok(self
            .literal_value(domain, location)?
            .and_then(Result::ok)
            .map(ValueType::Decimal))
    }

    /// A rational literal used as a quantity scale factor has no peer
    /// rational type to supply its contextual range. Give it the singleton
    /// range of its reduced exact value; FR-142 scaling consumes only that
    /// value.
    fn exact_rational_literal_type(
        &self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        let ExprNode::Rational(numerator, denominator) = expression.node() else {
            return Ok(None);
        };
        let rational = self.exec.rational_bounds();
        let (bounds, storage) = (&rational, self.storage());
        let value = numerator.to_integer(bounds, storage).and_then(|numerator| {
            Rational::from_parts(
                &numerator,
                &denominator.to_integer(bounds, storage)?,
                bounds,
                storage,
            )
        });
        self.converted_rational_type(value, location)
    }

    /// The value of an exact integer literal under any number of negations.
    /// The negations are counted down the chain and applied once by parity,
    /// so the native stack does not grow with their number (FR-356 Behavior
    /// 5).
    fn integer_literal(
        &self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<Integer>, SemanticCheckRefusal> {
        let mut negations = 0_usize;
        let mut current = expression;
        let literal = loop {
            match current.node() {
                ExprNode::Integer(literal) => break literal,
                ExprNode::Negate(operand) => {
                    negations += 1;
                    current = current.at(*operand);
                }
                _ => return Ok(None),
            }
        };
        let ops = crate::check::exact_ops::Exact::new(self.bounds(), self.storage());
        let value = literal
            .to_integer(self.bounds(), self.storage())
            .and_then(|value| {
                if negations % 2 == 1 {
                    ops.neg(&value)
                } else {
                    Ok(value)
                }
            });
        self.literal_value(value, location)
    }

    /// The exact Rational range for an integer slash whose operands are
    /// exact integer literals.
    fn integer_slash_result_type(
        &self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        let ExprNode::Binary {
            operator: BinaryOperator::Divide,
            left,
            right,
        } = expression.node()
        else {
            return Ok(None);
        };
        let (Some(dividend), Some(divisor)) = (
            self.integer_literal(expression.at(*left), location)?,
            self.integer_literal(expression.at(*right), location)?,
        ) else {
            return Ok(None);
        };
        let rational = self.exec.rational_bounds();
        let value = Rational::from_parts(&dividend, &divisor, &rational, self.storage());
        self.converted_rational_type(value, location)
    }
}

impl<'a> Typer<'a> {
    /// The alias a type argument written as `written` names, when it names one.
    fn type_argument_alias(
        &self,
        written: &str,
    ) -> Option<crate::value::member::TypeArgumentAlias> {
        self.source_scope().alias_declaration(written)
    }

    /// The value type expected for one selector in a `ref` path, resolved
    /// from its typed owner and the admitted model/record declarations.
    fn clock_selector_type(
        &self,
        owner: &NodeDraft,
        path: &[RefStep<'_>],
        selector_index: usize,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        let location = &owner.location;
        let mut value_type = &owner.value_type;
        let mut selection = 0;
        for step in path {
            match step {
                RefStep::Field(name) => {
                    value_type = match value_type {
                        ValueType::Reference(object) => {
                            match self.scope.types.attribute(object.clone(), name) {
                                Some(attribute) => attribute.field().value_type(),
                                None => return Ok(None),
                            }
                        }
                        ValueType::Composite(declaration) => {
                            let declaration = self
                                .scope
                                .types()
                                .composite(declaration, self.bounds(), self.storage())
                                .map_err(|stop| self.stopped(location, &stop))?;
                            let Some(declaration) = declaration else {
                                return Ok(None);
                            };
                            let member = match declaration.shape() {
                                filament_semantic_value::declaration::CompositeShape::Record(
                                    fields,
                                ) => fields
                                    .iter()
                                    .find(|field| field.name() == *name)
                                    .map(FieldDeclaration::value_type),
                                filament_semantic_value::declaration::CompositeShape::Tuple(
                                    positions,
                                ) => name
                                    .parse::<usize>()
                                    .ok()
                                    .and_then(|position| positions.get(position)),
                                filament_semantic_value::declaration::CompositeShape::Union(_) => {
                                    None
                                }
                            };
                            match member {
                                Some(member) => member,
                                None => return Ok(None),
                            }
                        }
                        _ => return Ok(None),
                    };
                }
                RefStep::Select(_, _) => {
                    let (selector_type, element_type) = match value_type {
                        ValueType::Collection(collection) => (&INTEGER, collection.element()),
                        ValueType::Map(map) => (map.key(), map.values()),
                        _ => return Ok(None),
                    };
                    if selection == selector_index {
                        return self.copy_type(selector_type, location).map(Some);
                    }
                    selection += 1;
                    value_type = element_type;
                }
            }
        }
        Ok(None)
    }

    /// Whether an indexed clock-collection element is read as a clock place
    /// outside a timed state clause, and how many field steps lead back to
    /// its selector. Ordinary data fields of the same element remain value
    /// reads (FR-230).
    fn indexed_clock_place_selector_depth(
        &self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<usize>, SemanticCheckRefusal> {
        let mut current = expression;
        let mut suffix = Vec::new();
        loop {
            match current.node() {
                ExprNode::Field { operand, field, .. } => {
                    suffix.push(field.as_str());
                    current = current.at(*operand);
                }
                ExprNode::Index { operand, .. } => {
                    let collection = current.at(*operand);
                    let ExprNode::Field {
                        operand: receiver,
                        field,
                        ..
                    } = collection.node()
                    else {
                        return Ok(None);
                    };
                    let ExprNode::Name(name) = collection.at(*receiver).node() else {
                        return Ok(None);
                    };
                    if name.segments.len() != 1 {
                        return Ok(None);
                    }
                    let Some(local) = self.local(&name.name) else {
                        return Ok(None);
                    };
                    let ValueType::Reference(object) = &local.value_type else {
                        return Ok(None);
                    };
                    let suffix = suffix.iter().rev().copied().collect::<Vec<_>>();
                    for (owner, path, _) in &self.scope.clock_places {
                        let Some((ClockPlaceStep::Field(place_field), steps)) = path.split_first()
                        else {
                            continue;
                        };
                        let shaped = place_field == field
                            && matches!(steps.first(), Some(ClockPlaceStep::Slot(_)))
                            && steps.len() == suffix.len() + 1
                            && steps.iter().skip(1).zip(&suffix).all(|(step, field)| {
                                matches!(
                                    step,
                                    ClockPlaceStep::Field(place_field)
                                        if place_field.as_str() == *field
                                )
                            });
                        if shaped
                            && self
                                .scope
                                .types
                                .conforms(object, owner, self.bounds(), self.storage())
                                .map_err(|stop| self.stopped(location, &stop))?
                        {
                            return Ok(Some(suffix.len()));
                        }
                    }
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
    }

    /// Type `expression` where `required` is expected. A conditional or `let`
    /// passes the requirement into its branches or body.
    pub(crate) fn check_as(
        &mut self,
        expression: &Expression,
        required: &ValueType,
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        self.check_as_bounded(expression, required, &[], location)
    }

    /// [`Self::check_as`] where a constant the body ends in also satisfies
    /// `bounds`, the unit bounds of the model alias the result is typed by
    /// (FSpec FR-154-AC-31).
    #[implements("FSpec-FR-154-AC-31")]
    pub(crate) fn check_as_bounded(
        &mut self,
        expression: &Expression,
        required: &ValueType,
        bounds: &[MemberBound],
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Expect(
            expression.root(),
            Expected::Checked(Want::Borrowed(required)),
            location.clone(),
        ))?;
        let root = self.push(root);
        for bound in bounds {
            self.admit_written(Some(root), bound, bounds)?;
        }
        Ok(std::mem::take(&mut self.body).finish_pushed(&self.scope.facts))
    }

    /// Type `expression` and append an explicit quantity conversion to the
    /// caller-supplied checked target type. This is the programmatic route
    /// for compound-unit targets that source `TypeForm` cannot name.
    pub(crate) fn infer_conversion(
        &mut self,
        expression: &Expression,
        target: &ValueType,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let source = self.run(Goal::Infer(expression.root(), None, location.clone()))?;
        self.convert(target, source, location)
    }

    /// Finish the current body at `root` without consuming the typing state;
    /// the caller still reads its slots and retained formed units.
    pub(crate) fn finish_body(&mut self, root: NodeDraft) -> CheckedBody {
        std::mem::take(&mut self.body).finish(root, &self.scope.facts)
    }

    /// Type `expression`, with `hint` as the expected type of a contextual
    /// literal.
    pub(crate) fn infer(
        &mut self,
        expression: &Expression,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Infer(
            expression.root(),
            hint.map(Want::Borrowed),
            location.clone(),
        ))?;
        Ok(std::mem::take(&mut self.body).finish(root, &self.scope.facts))
    }

    /// [`Self::infer`] where a constant the body ends in also satisfies
    /// `bounds`, the unit bounds of the model alias the position is typed by
    /// (FSpec FR-154-AC-31's argument to an abstract operation's parameter).
    #[implements("FSpec-FR-154-AC-31")]
    pub(crate) fn infer_bounded(
        &mut self,
        expression: &Expression,
        hint: Option<&ValueType>,
        bounds: &[MemberBound],
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Infer(
            expression.root(),
            hint.map(Want::Borrowed),
            location.clone(),
        ))?;
        let root = self.push(root);
        for bound in bounds {
            self.admit_written(Some(root), bound, bounds)?;
        }
        Ok(std::mem::take(&mut self.body).finish_pushed(&self.scope.facts))
    }

    /// [`Self::infer`] where, in a postcondition, an equation `self.f = c` in
    /// a conjunct writes the field `f` of `assigned` (an operation's modified
    /// field with its unit bounds): a constant `c` satisfies them
    /// (FSpec FR-154-AC-31's postcondition assignment). Any other use of
    /// `self.f` is a comparison and is not refused.
    #[implements("FSpec-FR-154-AC-31")]
    pub(crate) fn infer_assigning(
        &mut self,
        expression: &Expression,
        hint: Option<&ValueType>,
        location: &Location,
        assigned: &[(FieldRef, Vec<MemberBound>)],
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Infer(
            expression.root(),
            hint.map(Want::Borrowed),
            location.clone(),
        ))?;
        let root = self.push(root);
        let self_slot = self.state.as_ref().map(|state| state.self_slot);
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            let Some(held) = self.body.get(id) else {
                continue;
            };
            match &held.kind {
                NodeKind::Connective(Connective::And, _, left, right) => {
                    pending.extend([*right, *left]);
                }
                NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                    for (field, written) in [(*left, *right), (*right, *left)] {
                        let Some(NodeKind::Attribute {
                            reference,
                            field: written_field,
                            ..
                        }) = self.body.get(field).map(|node| &node.kind)
                        else {
                            continue;
                        };
                        let is_self = matches!(
                            self.body.get(*reference).map(|node| &node.kind),
                            Some(NodeKind::Local(slot)) if Some(*slot) == self_slot
                        );
                        let Some((_, bounds)) =
                            assigned.iter().find(|(field, _)| field == written_field)
                        else {
                            continue;
                        };
                        if is_self {
                            for bound in bounds {
                                self.admit_written(Some(written), bound, bounds)?;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(std::mem::take(&mut self.body).finish_pushed(&self.scope.facts))
    }

    /// Type `expression`, then convert it to `unit_of` when both are
    /// quantities whose units convert into one another and differ (FR-337-AC-15's
    /// converted aggregate threshold). Any other type is returned unconverted
    /// for the caller to judge.
    pub(crate) fn infer_in_unit_of(
        &mut self,
        expression: &Expression,
        unit_of: &ValueType,
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Infer(expression.root(), None, location.clone()))?;
        let converts = match (&root.value_type, unit_of) {
            (ValueType::Quantity(source), ValueType::Quantity(target)) if source != target => {
                match (
                    self.units.get(source.clone()),
                    self.units.get(target.clone()),
                ) {
                    (Some(source), Some(target)) => source
                        .converts_to(target, self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(location, &stop))?,
                    _ => false,
                }
            }
            _ => false,
        };
        let root = if converts {
            self.convert(unit_of, root, location)?
        } else {
            root
        };
        Ok(std::mem::take(&mut self.body).finish(root, &self.scope.facts))
    }

    /// Type the subexpression of `expression` rooted at `root`, located at
    /// `location`: a `match` conjunct is one subtree of its block.
    pub(crate) fn infer_subtree(
        &mut self,
        expression: &Expression,
        root: fsl_forms::ExprId,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<CheckedBody, SemanticCheckRefusal> {
        let root = self.run(Goal::Infer(
            expression.at(root),
            hint.map(Want::Borrowed),
            location.clone(),
        ))?;
        Ok(std::mem::take(&mut self.body).finish(root, &self.scope.facts))
    }

    /// `size(r.q)` for a clock collection place is a proof about the place's
    /// slot domain. Type its field-shaped path only for this size operation;
    /// the underlying clock collection is not an ordinary value read.
    fn clock_collection_operand(
        &mut self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<NodeDraft>, SemanticCheckRefusal> {
        let ExprNode::Field { operand, field, .. } = expression.node() else {
            return Ok(None);
        };
        if !self.scope.clock_places.iter().any(|(_, path, _)| {
            matches!(path.as_slice(), [ClockPlaceStep::Field(name), ClockPlaceStep::Slot(_)] if name == field)
        }) {
            return Ok(None);
        }
        let owner_expression = expression.at(*operand);
        let owner = match owner_expression.node() {
            ExprNode::SelfRef => self.self_reference(location).ok(),
            ExprNode::Name(name) => self.name(&name.name, None, location).ok(),
            _ => None,
        };
        let Some(owner) = owner else {
            return Ok(None);
        };
        // The synthetic field of a clock collection is a field read through
        // a reference, so it follows the same family rule as any other.
        if !self.in_state_clause() && !self.model_family {
            return Ok(None);
        }
        self.clock_collection_field(owner, field, location)
    }

    /// The loop: descend into the next goal, or hand the node just typed to
    /// the frame below; the node no frame waits on is the root's.
    #[implements("FR-013-AC-3")]
    #[implements("FSpec-FR-006-AC-5", "FSpec-FR-772-AC-5")]
    fn run<'e, 'r>(&mut self, goal: Goal<'e, 'r>) -> Result<NodeDraft, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let mut frames: Vec<Frame<'e, 'r>> = Vec::new();
        let mut step = Step::Descend(goal);
        'driver: loop {
            step = match step {
                Step::Descend(goal) => {
                    let expression = match &goal {
                        Goal::Expect(expression, ..) | Goal::Infer(expression, ..) => *expression,
                    };
                    match self.descend(goal, &mut frames) {
                        Ok(step) => step,
                        Err(refusal)
                            if self.is_skipped_unknown_name(expression, &refusal, &frames) =>
                        {
                            return Err(SemanticCheckRefusal::ill_typed(
                                &refusal.location,
                                IllTypedCause::TypeMismatch,
                            ));
                        }
                        Err(refusal) => {
                            if let Some(position) = frames.iter().rposition(|frame| {
                                matches!(frame, Frame::CollectionIndexFallback(..))
                            }) {
                                let Frame::CollectionIndexFallback(literal_refusal, _) =
                                    frames.remove(position)
                                else {
                                    unreachable!();
                                };
                                return Err(literal_refusal);
                            }
                            if let Some(position) = frames.iter().rposition(|frame| {
                                matches!(frame, Frame::Collection(..))
                            }) {
                                let Frame::Collection(frame) = frames.remove(position) else {
                                    unreachable!();
                                };
                                if frame.typed.is_empty() && frame.elements.len() == 1 {
                                    let frame = *frame;
                                    frames.truncate(position);
                                    let expected = ValueType::collection(
                                        frame
                                            .collection_type
                                            .checked_copy(self.bounds(), self.storage())
                                            .map_err(|stop| {
                                                self.stopped(&frame.location, &stop)
                                            })?,
                                        self.bounds(),
                                        self.storage(),
                                    )
                                    .map_err(|stop| self.stopped(&frame.location, &stop))?;
                                    step = self.collection_index_fallback(
                                        frame.elements[0],
                                        frame.collection_type.kind(),
                                        Some(&expected),
                                        &frame.location,
                                        refusal,
                                        &mut frames,
                                    )?;
                                    continue 'driver;
                                }
                            }
                            return Err(refusal);
                        }
                    }
                }
                Step::Typed(typed) => {
                    if matches!(typed.kind, NodeKind::PlaceReference { .. })
                        && matches!(typed.value_type, ValueType::Collection(_))
                        && !clock_collection_consumer(frames.last())
                    {
                        return Err(ineligible(&typed.location));
                    }
                    self.admit_unit_bounds(&typed)?;
                    match frames.pop() {
                        None => return Ok(typed),
                        Some(frame) => match self.accept(frame, typed, &mut frames) {
                            Ok(step) => step,
                            Err(refusal) => {
                                let Some(position) = frames.iter().rposition(|frame| {
                                    matches!(frame, Frame::Collection(..))
                                }) else {
                                    return Err(refusal);
                                };
                                let Frame::Collection(frame) = frames.remove(position) else {
                                    unreachable!();
                                };
                                if !frame.typed.is_empty() || frame.elements.len() != 1 {
                                    return Err(refusal);
                                }
                                let frame = *frame;
                                frames.truncate(position);
                                let expected = ValueType::collection(
                                    frame
                                        .collection_type
                                        .checked_copy(self.bounds(), self.storage())
                                        .map_err(|stop| {
                                            self.stopped(&frame.location, &stop)
                                        })?,
                                    self.bounds(),
                                    self.storage(),
                                )
                                .map_err(|stop| self.stopped(&frame.location, &stop))?;
                                self.collection_index_fallback(
                                    frame.elements[0],
                                    frame.collection_type.kind(),
                                    Some(&expected),
                                    &frame.location,
                                    refusal,
                                    &mut frames,
                                )?
                            }
                        },
                    }
                }
            };
        }
    }

    /// FSpec FR-006-AC-5: an unresolved bare name in a Boolean operand that
    /// a literal left operand skips still refuses, as `ill_typed`. Name
    /// resolution is performed normally; only the diagnostic class follows
    /// the type-judgment oracle for this unreachable expression.
    #[implements("FR-013-AC-3")]
    #[implements("FSpec-FR-006-AC-5")]
    fn is_skipped_unknown_name(
        &self,
        expression: ExprRef<'_>,
        refusal: &SemanticCheckRefusal,
        frames: &[Frame<'_, '_>],
    ) -> bool {
        if !matches!(expression.node(), ExprNode::Name(_))
            || !matches!(refusal.cause.as_ref(), CheckCause::MissingName(_))
        {
            return false;
        }
        frames.iter().any(|frame| {
            let Frame::Connective(frame) = frame else {
                return false;
            };
            let Pair::Second(left) = &frame.pair else {
                return false;
            };
            let NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) = &left.kind else {
                return false;
            };
            matches!(
                (frame.connective, value),
                (Connective::And, false) | (Connective::Or, true) | (Connective::Implies, false)
            )
        })
    }

    /// FSpec FR-154 "Unit bounds": a constant written into a bounded slot of
    /// a record or tuple, as the value itself, an element, a present payload
    /// or a branch, satisfies every bound on the slot. A value that is not
    /// constant is left to the run-time invariant.
    #[implements("FR-056-AC-74")]
    fn admit_unit_bounds(&self, built: &NodeDraft) -> Result<(), SemanticCheckRefusal> {
        let declaration = match &built.kind {
            NodeKind::Record { declaration, .. } | NodeKind::Tuple { declaration, .. } => {
                declaration
            }
            _ => return Ok(()),
        };
        for bound in self.scope.slot_bounds(declaration) {
            let Some(slot) = bound.path.first() else {
                continue;
            };
            let written = match &built.kind {
                NodeKind::Record { slots, .. } => self
                    .scope
                    .types()
                    .composite(declaration, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&built.location, &stop))?
                    .and_then(|declared| match declared.shape() {
                        CompositeShape::Record(fields) => {
                            fields.iter().position(|field| field.name() == slot)
                        }
                        CompositeShape::Tuple(_) | CompositeShape::Union(_) => None,
                    })
                    .and_then(|position| match slots.get(position) {
                        Some(RecordSlot::<NodeId>::Present(value)) => Some(*value),
                        _ => None,
                    }),
                NodeKind::Tuple { arguments, .. } => slot
                    .parse::<usize>()
                    .ok()
                    .and_then(|position| arguments.get(position).copied()),
                _ => None,
            };
            let position: Vec<MemberBound> = self
                .scope
                .slot_bounds(declaration)
                .iter()
                .filter(|other| other.path == bound.path)
                .cloned()
                .collect();
            self.admit_written(written, bound, &position)?;
        }
        Ok(())
    }

    /// A constant written where `bound` applies, as the value itself, an
    /// element, a present payload or a branch, satisfies it; the refusal
    /// lands at the outermost constant expression.
    #[implements("FSpec-FR-154-AC-31")]
    fn admit_written(
        &self,
        written: Option<NodeId>,
        bound: &MemberBound,
        position: &[MemberBound],
    ) -> Result<(), SemanticCheckRefusal> {
        let mut pending: Vec<NodeId> = written.into_iter().collect();
        while let Some(id) = pending.pop() {
            let Some(held) = self.body.get(id) else {
                continue;
            };
            if let Some(magnitude) = self.constant_magnitude(id, &held.location)? {
                let stopped = |stop| self.stopped(&held.location, &stop);
                let admitted = bound
                    .admits_magnitude(&magnitude, self.bounds(), self.storage())
                    .map_err(stopped)?;
                if !admitted {
                    return Err(refuse(
                        &held.location,
                        CheckCause::UnitBound {
                            member: Box::new(bound.member.clone()),
                            constraint: Box::new(bound.constraint.clone()),
                            keyword: bound.keyword(),
                            bound: bound
                                .canonical_bound(self.bounds(), self.storage())
                                .map_err(stopped)?,
                            expected: self.expected_type(&held.value_type, position)
                                .map_err(stopped)?,
                        },
                    ));
                }
                continue;
            }
            match &held.kind {
                NodeKind::Collection { elements, .. } => {
                    pending.extend(elements.iter().rev().copied());
                }
                NodeKind::Map { entries, .. } => {
                    pending.extend(entries.iter().rev().map(|(_, value)| *value));
                }
                NodeKind::OptionSome(payload) => pending.push(*payload),
                NodeKind::ConvertCollection { operand, .. } => pending.push(*operand),
                NodeKind::If {
                    then, otherwise, ..
                } => pending.extend([*otherwise, *then]),
                NodeKind::Let { body, .. } => pending.push(*body),
                NodeKind::Case { arms, .. } => {
                    pending.extend(arms.iter().rev().map(|arm| arm.body));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// The bounded quantity type a position under `bounds` expects, spelled
    /// by the one bounded-quantity spelling (`Quantity<ms>[0 ms, 10 ms]`) from
    /// the unit of `written` and the tightest bound of each keyword, `*` for an
    /// absent one (FSpec FR-154-AC-31).
    #[implements("FSpec-FR-154-AC-31")]
    fn expected_type(
        &self,
        written: &ValueType,
        bounds: &[MemberBound],
    ) -> Result<String, filament_exact::Stop> {
        let (limits, storage) = (self.bounds(), self.storage());
        let types = self.scope.types();
        let name = |key: &filament_exact::NodeKey| match types.units().nominal_node(key) {
            Some(node) => Ok(node.declaration.qualified_declaration.join("::")),
            None => key
                .to_identity_text(limits, storage)
                .map(|text| text.as_str().to_owned()),
        };
        let unit = match written {
            ValueType::Quantity(unit) => {
                crate::model::spelling::unit_spelling_by(unit, &name, limits, storage)?
            }
            _ => String::new(),
        };
        let tightest = |upper: bool| -> Result<Option<&Rational>, filament_exact::Stop> {
            let mut kept: Option<&Rational> = None;
            for bound in bounds.iter().filter(|bound| bound.upper == upper) {
                let tighter = match kept {
                    None => true,
                    Some(current) => {
                        let operator = if upper {
                            OrderingOperator::Less
                        } else {
                            OrderingOperator::Greater
                        };
                        match filament_exact::order_numbers(
                            operator,
                            filament_exact::OrderedOperands::Rationals(&bound.bound, current),
                            limits,
                            storage,
                        ) {
                            filament_exact::Outcome::Completed(tighter) => tighter,
                            filament_exact::Outcome::Stopped(stop) => return Err(stop),
                        }
                    }
                };
                if tighter {
                    kept = Some(&bound.bound);
                }
            }
            Ok(kept)
        };
        crate::model::spelling::bounded_quantity_spelling(
            &unit,
            tightest(false)?,
            tightest(true)?,
            limits,
            storage,
        )
    }

    /// The magnitude of an exact constant quantity expression: literals under
    /// negation, addition, subtraction and scaling by a literal factor.
    /// `None` for any other expression. Walked on an explicit stack.
    fn constant_magnitude(
        &self,
        root: NodeId,
        location: &Location,
    ) -> Result<Option<Rational>, SemanticCheckRefusal> {
        use filament_exact::{evaluate_rational_arithmetic, RationalArithmetic};
        enum Fold {
            Visit(NodeId),
            Negate,
            Combine(ArithmeticOperator),
        }
        let (bounds, storage) = (self.bounds(), self.storage());
        let stopped = |stop| self.stopped(location, &stop);
        let mut pending = vec![Fold::Visit(root)];
        let mut held: Vec<Rational> = Vec::new();
        while let Some(step) = pending.pop() {
            match step {
                Fold::Visit(id) => {
                    let Some(node) = self.body.get(id) else {
                        return Ok(None);
                    };
                    match &node.kind {
                        NodeKind::Literal(CheckedLiteral(value)) => held.push(match value {
                            Value::Quantity(quantity) => quantity
                                .magnitude()
                                .checked_copy(bounds, storage)
                                .map_err(stopped)?,
                            Value::Integer(integer) => {
                                Rational::from_parts(integer, &Integer::one(), bounds, storage)
                                    .map_err(stopped)?
                            }
                            Value::Rational(rational) => {
                                rational.checked_copy(bounds, storage).map_err(stopped)?
                            }
                            _ => return Ok(None),
                        }),
                        NodeKind::QuantityNegate(operand) => {
                            pending.extend([Fold::Negate, Fold::Visit(*operand)]);
                        }
                        NodeKind::Quantity(
                            operator @ (ArithmeticOperator::Add | ArithmeticOperator::Subtract),
                            left,
                            right,
                        ) => pending.extend([
                            Fold::Combine(*operator),
                            Fold::Visit(*right),
                            Fold::Visit(*left),
                        ]),
                        NodeKind::QuantityScale { quantity, factor } => pending.extend([
                            Fold::Combine(ArithmeticOperator::Multiply),
                            Fold::Visit(*factor),
                            Fold::Visit(*quantity),
                        ]),
                        NodeKind::QuantityScaleDiv { quantity, factor } => pending.extend([
                            Fold::Combine(ArithmeticOperator::Divide),
                            Fold::Visit(*factor),
                            Fold::Visit(*quantity),
                        ]),
                        _ => return Ok(None),
                    }
                }
                Fold::Negate => {
                    let Some(operand) = held.pop() else {
                        return Ok(None);
                    };
                    let negated = evaluate_rational_arithmetic(
                        RationalArithmetic::Negate(&operand),
                        None,
                        bounds,
                        storage,
                    );
                    held.push(self.completed(negated, location)?);
                }
                Fold::Combine(operator) => {
                    let (Some(right), Some(left)) = (held.pop(), held.pop()) else {
                        return Ok(None);
                    };
                    let operation = match operator {
                        ArithmeticOperator::Add => RationalArithmetic::Add(&left, &right),
                        ArithmeticOperator::Subtract => RationalArithmetic::Subtract(&left, &right),
                        ArithmeticOperator::Multiply => RationalArithmetic::Multiply(&left, &right),
                        ArithmeticOperator::Divide => RationalArithmetic::Divide(&left, &right),
                    };
                    match evaluate_rational_arithmetic(operation, None, bounds, storage) {
                        filament_exact::Outcome::Completed(value) => held.push(value),
                        // A zero divisor gives the expression no constant
                        // magnitude.
                        filament_exact::Outcome::Stopped(filament_exact::Stop::Semantic(_)) => {
                            return Ok(None)
                        }
                        filament_exact::Outcome::Stopped(stop) => return Err(stopped(stop)),
                    }
                }
            }
        }
        Ok(held.pop())
    }

    /// Start `goal`: a form with no operand to type is typed now; any other
    /// pushes its frame and descends into its first operand.
    fn descend<'e, 'r>(
        &mut self,
        goal: Goal<'e, 'r>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        match goal {
            Goal::Expect(expression, expected, location) => {
                self.expect(expression, expected, location, frames)
            }
            Goal::Infer(expression, hint, location) => {
                self.enter(&location)?;
                self.infer_form(expression, hint, location, frames)
            }
        }
    }

    /// Start typing `expression` where `expected`: a conditional or `let`
    /// passes the expectation into its branches or body; any other form is
    /// inferred, hinted with the expected type, and then admitted.
    fn expect<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        expected: Expected<'r>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        match expression.node() {
            ExprNode::If {
                condition,
                then,
                otherwise,
            } => {
                self.enter(&location)?;
                Ok(Self::conditional(
                    Branches::Expected(expected),
                    (
                        expression.at(*condition),
                        expression.at(*then),
                        expression.at(*otherwise),
                    ),
                    location,
                    frames,
                ))
            }
            ExprNode::Let {
                name,
                annotation,
                value,
                body,
            } => {
                self.enter(&location)?;
                self.binding(
                    Branches::Expected(expected),
                    annotation.as_ref(),
                    (name, expression.at(*value), expression.at(*body)),
                    location,
                    frames,
                )
            }
            ExprNode::Case(case) => {
                self.enter(&location)?;
                Ok(Self::case(
                    Branches::Expected(expected),
                    (expression, case),
                    location,
                    frames,
                ))
            }
            _ => {
                let hint = match expected {
                    Expected::Checked(required) => {
                        frames.push(Frame::Coerce(required.clone()));
                        required
                    }
                    Expected::Argument(required) => {
                        frames.push(Frame::Upcast(required.clone(), location.clone()));
                        required
                    }
                };
                Ok(Step::Descend(Goal::Infer(expression, Some(hint), location)))
            }
        }
    }

    /// Start `if condition then then else otherwise`.
    fn conditional<'e, 'r>(
        branches: Branches<'r>,
        (condition, then, otherwise): (ExprRef<'e>, ExprRef<'e>, ExprRef<'e>),
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Step<'e, 'r> {
        let condition_location = location.child(0);
        frames.push(Frame::If(Box::new(IfFrame {
            branches,
            location,
            stage: IfStage::Condition { then, otherwise },
        })));
        Step::Descend(Goal::Expect(
            condition,
            Expected::Checked(boolean()),
            condition_location,
        ))
    }

    /// Start `let name [: type] = value in body`.
    #[implements("FR-980-AC-3")]
    fn binding<'e, 'r>(
        &mut self,
        branches: Branches<'r>,
        annotation: Option<&TypeForm>,
        (name, value, body): (&'e str, ExprRef<'e>, ExprRef<'e>),
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let value_location = location.child(0);
        let declared = annotation;
        let annotation = annotation
            .map(|form| self.resolve_type(form, &location))
            .transpose()?;
        if let Some(annotation) = &annotation {
            self.check_declared_type(annotation, &location)?;
        }
        let bounds = declared
            .map(|form| self.source_scope().form_bounds(form))
            .unwrap_or_default();
        let value_goal = match &annotation {
            Some(annotation) => Goal::Expect(
                value,
                Expected::Checked(Want::owned(
                    self.copy_type(annotation, &value_location)?,
                    self,
                    &value_location,
                )?),
                value_location,
            ),
            None => Goal::Infer(value, None, value_location),
        };
        frames.push(Frame::Let(Box::new(LetFrame {
            branches,
            name,
            body,
            location,
            annotation,
            bounds,
            value: None,
        })));
        Ok(Step::Descend(value_goal))
    }

    /// Start `case scrutinee { arms }` (FR-318): type the scrutinee first.
    fn case<'e, 'r>(
        branches: Branches<'r>,
        (expression, case): (ExprRef<'e>, &'e CaseForm),
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Step<'e, 'r> {
        let scrutinee = Goal::Infer(expression.at(case.scrutinee), None, location.child(0));
        frames.push(Frame::Case(Box::new(CaseFrame {
            branches,
            expression,
            case,
            location,
            stage: CaseStage::Scrutinee,
        })));
        Step::Descend(scrutinee)
    }

    /// Type the next selector of a `ref`'s place, or the `ref` itself once
    /// every selector is typed.
    fn next_selector<'e, 'r>(
        &mut self,
        frame: Box<ClockRefFrame<'e>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let next = frame
            .path
            .iter()
            .filter_map(|step| match step {
                RefStep::Select(selector, at) => Some((*selector, at.clone())),
                RefStep::Field(_) => None,
            })
            .nth(frame.selectors.len());
        if let Some((selector, at)) = next {
            let expected = match frame.owner.as_ref() {
                Some(owner) => self.clock_selector_type(owner, &frame.path, frame.selectors.len())?,
                None => None,
            };
            frames.push(Frame::ClockRef(frame));
            return Ok(Step::Descend(match expected {
                Some(expected) => Goal::Expect(
                    selector,
                    Expected::Checked(Want::owned(expected, self, &at)?),
                    at,
                ),
                None => Goal::Infer(selector, None, at),
            }));
        }
        let ClockRefFrame {
            path,
            location,
            owner,
            selectors,
        } = *frame;
        let owner = owner.ok_or_else(|| mismatch(&location))?;
        let steps: Vec<_> = path
            .iter()
            .map(|step| match step {
                RefStep::Field(name) => (Some(*name), None),
                RefStep::Select(_, at) => (None, Some(at.clone())),
            })
            .collect();
        self.clock_ref(owner, &steps, &selectors, &location)
            .map(Step::Typed)
    }

    /// Start a form over one operand, `goal`.
    fn unary<'e, 'r>(
        form: Unary<'r>,
        goal: Goal<'e, 'r>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Step<'e, 'r> {
        frames.push(Frame::Unary(Box::new(UnaryFrame { form, location })));
        Step::Descend(goal)
    }

    /// FR-065's dispatch seam over [`Expression`] (ADR-012 §4.3): start
    /// inferring `expression`'s type, its node already charged.
    ///
    /// **`Expression::Call` is thin (FR-065-CON-3).** Its arm makes one call
    /// into [`Application::resolve`] -- `Value`'s application check -- and
    /// holds no name, arity or argument-type logic of its own. Each argument
    /// is then checked against [`Application::parameter`] under this typer's
    /// clause kind, and the node is built by [`Application::finish`].
    /// FR-065-AC-4 states the verdicts that check gives; FR-065-AC-5 states
    /// that a call gets the same verdict from a declaration body, a
    /// `decreases` measure and a clause expression.
    ///
    /// `Expression::Call` is `Value`'s variant of the one [`Expression`]
    /// enum: its owning family is the family whose check its arm calls
    /// (ADR-012 §4.3).
    ///
    /// `#[deny(...)]` (FR-063's residual paragraph, carried into the
    /// QSL-25 implementation by owner ruling): a future change that wants
    /// to delete an arm from this `match` cannot restore exhaustiveness
    /// with a `_ => ...` catch-all -- that is the exact "escape hatch"
    /// closed here, not merely by convention; what this attribute forbids
    /// is silently absorbing a *future* removed arm behind a catch-all
    /// instead of deleting the corresponding variant.
    #[deny(clippy::wildcard_enum_match_arm)]
    #[deny(clippy::match_wildcard_for_single_variants)]
    #[implements("FR-063-AC-7")]
    #[implements("FR-104-AC-7", "FR-104-AC-8")]
    #[ix_trace_rs::string_edge]
    fn infer_form<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        hint: Option<Want<'r>>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        if self.scope.authoring.is_some() {
            self.observe_scope(expression.node(), &location);
        }
        let typed = match expression.node() {
            ExprNode::Boolean(value) => node(
                NodeKind::Literal(CheckedLiteral(Value::Boolean(*value))),
                ValueType::Boolean,
                &location,
            ),
            ExprNode::Integer(literal) => {
                if let Some(outside) = IntegerOutsideI128::of(IntegerSite::Literal, literal) {
                    return Err(SemanticCheckRefusal {
                        location,
                        cause: Box::new(CheckCause::IntegerOutsideI128(outside)),
                    });
                }
                let value = literal
                    .to_integer(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&location, &stop))?;
                node(
                    NodeKind::Literal(CheckedLiteral(Value::Integer(value))),
                    // Integer literals retain their unbounded Integer type.
                    // A bounded expected type is represented by the explicit
                    // `numeric.narrow` coercion in the checked graph (FR-093),
                    // which also carries the definedness condition consumed
                    // by temporal export (FSpec FR-812/FR-813).
                    ValueType::Integer,
                    &location,
                )
            }
            ExprNode::Float32(bits) => self.ieee_literal(
                IeeeWidth::Binary32,
                u64::from(*bits),
                hint.as_deref(),
                &location,
            )?,
            ExprNode::Float64(bits) => {
                self.ieee_literal(IeeeWidth::Binary64, *bits, hint.as_deref(), &location)?
            }
            ExprNode::String(text) => node(
                NodeKind::Literal(CheckedLiteral(
                    Value::string(text.text(), self.bounds(), self.storage())
                        .map_err(|stop| self.stopped(&location, &stop))?,
                )),
                ValueType::String,
                &location,
            ),
            ExprNode::ReferenceLiteral {
                type_name,
                key,
                key_span,
            } => return self.infer_reference_literal(location, type_name, key, key_span),
            ExprNode::Rational(numerator, denominator) => {
                self.rational_literal(numerator, denominator, hint.as_deref(), &location)?
            }
            ExprNode::DecimalValue {
                coefficient, scale, ..
            } => self.decimal_literal(coefficient, *scale, hint.as_deref(), &location)?,
            ExprNode::Absent => self.absent_literal(hint.as_deref(), &location)?,
            ExprNode::Null => {
                return Err(SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::NullExpression),
                });
            }
            // FR-185: a quantity literal is its magnitude, measured and
            // reduced as an exact value, in the unit its name declares.
            ExprNode::Quantity(quantity) => {
                let magnitude = super::super::probabilistic::quantity_magnitude(
                    &quantity.magnitude,
                    self.limits.rational_bits(),
                    &location,
                    crate::check::exact_ops::Exact::new(self.bounds(), self.storage()),
                )?;
                let names = self.source_scope();
                let Some(unit) = names.unit_named(&quantity.unit.name) else {
                    return Err(SemanticCheckRefusal {
                        location,
                        cause: Box::new(if quantity.unit.is_qualified() {
                            CheckCause::MissingQualifiedName(
                                self.missing_domain_qualifier(&quantity.unit)
                                    .unwrap_or_else(|| quantity.unit.clone()),
                            )
                        } else {
                            CheckCause::UnresolvedUnitName {
                                name: quantity.unit.name.clone(),
                                packages: names.unit_packages(&quantity.unit.name),
                            }
                        }),
                    });
                };
                node(
                    NodeKind::Literal(CheckedLiteral(Value::Quantity(
                        filament_exact::Quantity::new(magnitude, unit.clone()),
                    ))),
                    ValueType::Quantity(unit),
                    &location,
                )
            }
            // FR-487: inside a `hyper` clause a label constant is the text of
            // the operation it names, and `e @ t` types as `e`: the trace
            // variable chose the object parameter's slot before typing.
            ExprNode::Name(name)
                if self
                    .hyper
                    .as_ref()
                    .is_some_and(|hyper| hyper.labels.contains_key(&name.name)) =>
            {
                let text = self
                    .hyper
                    .as_ref()
                    .and_then(|hyper| hyper.labels.get(&name.name))
                    .map_or("", String::as_str);
                node(
                    NodeKind::Literal(CheckedLiteral(
                        Value::string(text, self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(&location, &stop))?,
                    )),
                    ValueType::String,
                    &location,
                )
            }
            ExprNode::Indexed { read, .. } if self.hyper.is_some() => {
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*read),
                    hint,
                    location.child(0),
                )));
            }
            ExprNode::StepLabel { trace, label } if self.hyper.is_some() => self.name(
                &crate::check::hyper_clause::lowering::step_slot_name(trace, label),
                hint.as_deref(),
                &location,
            )?,
            ExprNode::Stutter if self.hyper.is_some() => node(
                NodeKind::Literal(CheckedLiteral(
                    Value::string(
                        filament_checked::model::hyper::STUTTER_TEXT,
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| self.stopped(&location, &stop))?,
                )),
                ValueType::String,
                &location,
            ),
            ExprNode::Name(name)
                if self
                    .named
                    .as_ref()
                    .is_some_and(|named| named.is_ambiguous(&name.name)) =>
            {
                return Err(ambiguous_alias(&name.name, &location));
            }
            // FR-391: in a population position a population is no value;
            // anywhere else outside a refinement `M::P` names nothing.
            ExprNode::Name(name)
                if self.populations.is_none()
                    && self.invalid_domain_qualifier(&name.name).is_none()
                    && !self.population_hidden(&name.name)
                    && self
                        .scope
                        .known_populations
                        .iter()
                        .any(|known| known == &name.name) =>
            {
                return Err(if self.named.is_some() {
                    SemanticCheckRefusal::ill_typed(&location, IllTypedCause::OperatorIneligible)
                } else {
                    missing_segment(&name.name, &location)
                });
            }
            ExprNode::Name(name) if self.population_named(&name.name).is_some() => {
                self.population_objects(&name.name, &location)?
            }
            ExprNode::Name(name) => {
                let resolved = match resolve_target(self, &name.name, &location, || Ok(())) {
                    Ok(ResolvedTarget::UnionMember(member)) => member
                        .admit_shape(None, &location)
                        .map(|()| member.finish(Vec::new(), &location)),
                    Ok(ResolvedTarget::Value(())) => {
                        self.name(&name.name, hint.as_deref(), &location)
                    }
                    Err(refusal) => Err(refusal),
                };
                if self.scope.authoring.is_some() {
                    self.observe_name(name, &resolved);
                }
                // FR-391 "Resolution": in a population position an `M::X`
                // that names no population (a type such as `M::Counter`
                // included) is missing at its second segment.
                let under_alias = self
                    .named
                    .as_ref()
                    .is_some_and(|named| named.is_under_alias(&name.name));
                match resolved {
                    Err(refusal)
                        if under_alias
                            && matches!(refusal.cause.as_ref(), CheckCause::MissingName(_)) =>
                    {
                        return Err(missing_segment(&name.name, &location));
                    }
                    Err(refusal) => return Err(qualified_name_refusal(refusal, name)),
                    Ok(node) => node,
                }
            }
            ExprNode::ProtocolReference { target } => self.protocol_reference(target, &location)?,
            // A `hyper` clause's reads and labels have a meaning only inside
            // the clause; S2 builds them nowhere else.
            ExprNode::Indexed { .. } | ExprNode::StepLabel { .. } | ExprNode::Stutter => {
                return Err(SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::Hyper(Box::new(
                        crate::check::hyper_clause::HyperCause::OutsideHyperClause,
                    ))),
                });
            }
            ExprNode::Case(case) => {
                return Ok(Self::case(
                    Branches::Inferred(hint),
                    (expression, case),
                    location,
                    frames,
                ));
            }
            ExprNode::Let {
                name,
                annotation,
                value,
                body,
            } => {
                return self.binding(
                    Branches::Inferred(hint),
                    annotation.as_ref(),
                    (name, expression.at(*value), expression.at(*body)),
                    location,
                    frames,
                );
            }
            ExprNode::If {
                condition,
                then,
                otherwise,
            } => {
                return Ok(Self::conditional(
                    Branches::Inferred(hint),
                    (
                        expression.at(*condition),
                        expression.at(*then),
                        expression.at(*otherwise),
                    ),
                    location,
                    frames,
                ));
            }
            ExprNode::Binary {
                operator,
                left,
                right,
            } => {
                // `p != absent` and `p = absent` of a guarded clock place are
                // the place's presence and its negation (FR-230 "Presence and
                // element members", FSpec FR-322 `CW-05`).
                if let Some(comparison) = self.absent_comparison(expression, &location) {
                    if !comparison.present {
                        frames.push(Frame::Unary(Box::new(UnaryFrame {
                            form: Unary::Not,
                            location: location.clone(),
                        })));
                    }
                    frames.push(Frame::PlacePresence(
                        comparison.field,
                        comparison.case,
                        location,
                    ));
                    return Ok(Step::Descend(Goal::Infer(
                        comparison.owner,
                        None,
                        comparison.owner_location,
                    )));
                }
                return self.binary(
                    *operator,
                    (expression.at(*left), expression.at(*right)),
                    hint,
                    location,
                    frames,
                );
            }
            ExprNode::Negate(operand) => {
                // Negated decimal and IEEE literals take their operand type
                // from the expected result. IEEE rounding mode is contextual
                // (FR-397-AC-24), including when negation is the outer node.
                let operand = expression.at(*operand);
                let operand_hint =
                    hint.clone()
                        .filter(|each| match (&**each, operand.node()) {
                            (ValueType::Decimal(_), ExprNode::DecimalValue { .. }) => true,
                            (ValueType::Float(float), ExprNode::Float32(_)) => {
                                float.width() == filament_exact::IeeeWidth::Binary32
                            }
                            (ValueType::Float(float), ExprNode::Float64(_)) => {
                                float.width() == filament_exact::IeeeWidth::Binary64
                            }
                            (ValueType::Float(_), ExprNode::Negate(_)) => true,
                            _ => false,
                        });
                let goal = Goal::Infer(operand, operand_hint, location.child(0));
                return Ok(Self::unary(Unary::Negate(hint), goal, location, frames));
            }
            ExprNode::Power { base, exponent } => {
                if let Some(outside) = IntegerOutsideI128::of(IntegerSite::Literal, exponent) {
                    return Err(SemanticCheckRefusal {
                        location,
                        cause: Box::new(CheckCause::IntegerOutsideI128(outside)),
                    });
                }
                let exponent = exponent
                    .to_integer(self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&location, &stop))?;
                let goal = Goal::Infer(expression.at(*base), None, location.child(0));
                return Ok(Self::unary(
                    Unary::Power(exponent),
                    goal,
                    location,
                    frames,
                ));
            }
            ExprNode::Not(operand) => {
                // `not (p = absent)` is `present(p)`, located at the
                // negation, so its spellings type to one presence read.
                if let Some(comparison) = self
                    .absent_comparison(expression.at(*operand), &location.child(0))
                    .filter(|comparison| !comparison.present)
                {
                    frames.push(Frame::PlacePresence(
                        comparison.field,
                        comparison.case,
                        location,
                    ));
                    return Ok(Step::Descend(Goal::Infer(
                        comparison.owner,
                        None,
                        comparison.owner_location,
                    )));
                }
                let goal = Goal::Expect(
                    expression.at(*operand),
                    Expected::Checked(boolean()),
                    location.child(0),
                );
                return Ok(Self::unary(Unary::Not, goal, location, frames));
            }
            // FR-612: outside a `hyper` clause, `t.step.op` over a name `t`
            // that names nothing is a step label, refused at the form as
            // hyper-only rather than as a missing `t`.
            ExprNode::Field { operand, .. }
                if self.hyper.is_none() && self.unbound_step_label(expression.at(*operand)) =>
            {
                return Err(SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::Hyper(Box::new(
                        crate::check::hyper_clause::HyperCause::OutsideHyperClause,
                    ))),
                });
            }
            ExprNode::Field {
                operand,
                field,
                member_span,
            } => {
                return self.infer_field(expression, location, frames, operand, field, member_span)
            }
            ExprNode::Index { operand, index } => {
                let operand_location = location.child(0);
                frames.push(Frame::Index(Box::new(IndexFrame {
                    index: expression.at(*index),
                    location,
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*operand),
                    None,
                    operand_location,
                )));
            }
            ExprNode::Present(operand) => {
                // `present(r.f)` / `present(r.f.c)` of a guarded clock
                // place: its owner `r` is typed, the place is no value.
                if let Some((owner, field, case, depth)) =
                    self.place_operand(expression.at(*operand))
                {
                    let owner_location = (0..=depth).fold(location.clone(), |at, _| at.child(0));
                    frames.push(Frame::PlacePresence(field, case, location));
                    return Ok(Step::Descend(Goal::Infer(owner, None, owner_location)));
                }
                let goal = Goal::Infer(expression.at(*operand), None, location.child(0));
                return Ok(Self::unary(Unary::Present, goal, location, frames));
            }
            ExprNode::Value(operand) => {
                let goal = Goal::Infer(expression.at(*operand), None, location.child(0));
                return Ok(Self::unary(Unary::Value, goal, location, frames));
            }
            ExprNode::Deref(operand) => {
                // Only `deref(r).f` is a value.
                let goal = Goal::Infer(expression.at(*operand), None, location.child(0));
                return Ok(Self::unary(Unary::Deref, goal, location, frames));
            }
            ExprNode::Ref(operand) => {
                // `ref(p)`: `p` is a path of fields and selectors below a
                // typed owner.
                let mut path = Vec::new();
                let mut base = expression.at(*operand);
                let mut at = location.child(0);
                loop {
                    if let ExprNode::Field { operand, field, .. } = base.node() {
                        path.push(RefStep::Field(field.as_str()));
                        base = base.at(*operand);
                    } else if let ExprNode::Select { place, selector } = base.node() {
                        path.push(RefStep::Select(base.at(*selector), at.child(1)));
                        base = base.at(*place);
                    } else if let ExprNode::Index { operand, index } = base.node() {
                        path.push(RefStep::Select(base.at(*index), at.child(1)));
                        base = base.at(*operand);
                    } else {
                        break;
                    }
                    at = at.child(0);
                }
                path.reverse();
                if path.is_empty() {
                    return Err(mismatch(&location));
                }
                frames.push(Frame::ClockRef(Box::new(ClockRefFrame {
                    path,
                    location,
                    owner: None,
                    selectors: Vec::new(),
                })));
                return Ok(Step::Descend(Goal::Infer(base, None, at)));
            }
            ExprNode::Select { .. } => {
                // A selector is part of a clock place expression (FR-230
                // "Selection"); only `ref` checks one so far, and a place
                // read or reset by selection is not checked yet.
                let selector = location.child(1);
                return Err(refuse(
                    &selector,
                    CheckCause::UnsupportedFeature {
                        loci: vec![selector.clone()],
                    },
                ));
            }
            ExprNode::Pre(operand) => {
                return self.infer_pre(expression, hint, location, frames, operand)
            }
            // FR-104: `self` and `result` read the state clause's own
            // bindings; outside a state clause `self` names nothing
            // (`missing-name`) and `result` has no anchor (`wrong-anchor`).
            ExprNode::SelfRef => self.self_reference(&location)?,
            ExprNode::Result => self.operation_result(&location)?,
            ExprNode::Reaches {
                source,
                target,
                edge,
                ..
            } => {
                let (source, target) = (expression.at(*source), expression.at(*target));
                // FR-104 (ADR-012 §15.2): only a state clause has an
                // observation to traverse.
                self.model_check(
                    super::super::state_model::Form::ReachesContext(self.in_state_clause()),
                    &location,
                )?;
                let (source_location, target_location) = (location.child(0), location.child(1));
                frames.push(Frame::Reaches(Box::new(ReachesFrame {
                    edge,
                    location,
                    pair: Pair::First(target, target_location),
                })));
                return Ok(Step::Descend(Goal::Infer(source, None, source_location)));
            }
            ExprNode::Call { name, arguments } => {
                return self.infer_call(expression, hint, location, frames, name, arguments)
            }
            ExprNode::Record { name, fields } => {
                let (key, declared) = self
                    .record_declaration(&name.name, &location)
                    .map_err(|refusal| qualified_name_refusal(refusal, name))?;
                self.observe_record_constructor(name, &key, &location);
                return self.record_step(
                    Box::new(RecordFrame {
                        record: expression,
                        key,
                        declared,
                        fields,
                        next: 0,
                        child: 0,
                        supplied: declared.iter().map(|_| None).collect(),
                        awaiting: None,
                        location,
                    }),
                    frames,
                );
            }
            ExprNode::Collection { kind, elements } => {
                let collection_type = match self.collection_type(*kind, hint.as_deref(), &location)
                {
                    Ok(collection_type) => collection_type,
                    Err(refusal) => {
                        let [index] = elements.as_slice() else {
                            return Err(refusal);
                        };
                        return self.collection_index_fallback(
                            expression.at(*index),
                            *kind,
                            hint.as_deref(),
                            &location,
                            refusal,
                            frames,
                        );
                    }
                };
                return self.collection(
                    Box::new(CollectionFrame {
                        collection_type,
                        elements: elements.iter().map(|id| expression.at(*id)).collect(),
                        location,
                        typed: Vec::with_capacity(elements.len()),
                    }),
                    frames,
                );
            }
            ExprNode::Map { entries } => {
                let map_type = self.map_type(hint.as_deref(), &location)?;
                let operands = entries
                    .iter()
                    .flat_map(|(key, value)| [expression.at(*key), expression.at(*value)])
                    .collect::<Vec<_>>();
                return self.map(
                    Box::new(MapFrame {
                        map_type,
                        operands,
                        location,
                        typed: Vec::with_capacity(entries.len() * 2),
                    }),
                    frames,
                );
            }
            ExprNode::Convert { target, operand } => {
                return self.infer_convert(expression, location, frames, target, operand)
            }
            ExprNode::Query {
                query,
                binder,
                source,
                body,
            } => {
                // `forall(e in r.q: present(e))` over a
                // `Sequence<Option<Clock>>` place: its owner is typed, the
                // place is no value (FSpec FR-415-AC-20).
                if let Some((owner, field, all)) = self.slot_presence_operand(expression) {
                    let owner_location = location.child(0).child(0);
                    frames.push(Frame::SlotPresence(field, all, location));
                    return Ok(Step::Descend(Goal::Infer(owner, None, owner_location)));
                }
                let source_location = location.child(0);
                // FR-391: a quantifier ranges over a named population.
                let domain = match query {
                    BinderQuery::Forall | BinderQuery::Exists => {
                        self.named_domain(expression.at(*source), binder, &source_location)?
                    }
                    BinderQuery::Map
                    | BinderQuery::Filter
                    | BinderQuery::FlatMap
                    | BinderQuery::Only => None,
                };
                frames.push(Frame::Query(Box::new(QueryFrame {
                    query: *query,
                    binder,
                    body: expression.at(*body),
                    location,
                    source: None,
                })));
                return Ok(match domain {
                    Some(domain) => Step::Typed(domain),
                    None => {
                        Step::Descend(Goal::Infer(expression.at(*source), None, source_location))
                    }
                });
            }
            ExprNode::Flatten(source) => {
                let goal = Goal::Infer(expression.at(*source), None, location.child(0));
                return Ok(Self::unary(Unary::Flatten, goal, location, frames));
            }
            ExprNode::Accumulate {
                accumulator_type_span: _,
                form,
                accumulator_type,
                accumulator,
                binder,
                source,
                step,
                identity,
            } => {
                let value_type = self.type_named(accumulator_type, &location)?;
                let source_location = location.child(0);
                frames.push(Frame::Accumulate(Box::new(AccumulateFrame {
                    form: *form,
                    value_type,
                    type_argument: accumulator_type.clone(),
                    accumulator,
                    binder,
                    step: expression.at(*step),
                    identity: identity.map(|identity| expression.at(identity)),
                    location,
                    stage: AccumulateStage::Source,
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*source),
                    None,
                    source_location,
                )));
            }
            ExprNode::Count {
                result_type_span: _,
                result_type,
                binder,
                source,
                predicate,
            } => {
                return self.tally(
                    Tally::Count,
                    (Some(result_type.as_str()), binder),
                    (expression.at(*source), expression.at(*predicate)),
                    location,
                    frames,
                );
            }
            ExprNode::Sum {
                result_type_span: _,
                result_type,
                binder,
                source,
                summand,
            } => {
                return self.tally(
                    Tally::Sum,
                    (result_type.as_deref(), binder),
                    (expression.at(*source), expression.at(*summand)),
                    location,
                    frames,
                );
            }
            ExprNode::Population {
                form,
                binder,
                population,
                population_span,
                condition,
                body,
            } => {
                return self.population_form(
                    (*form, binder, population, *population_span),
                    (
                        condition.map(|id| expression.at(id)),
                        body.map(|id| expression.at(id)),
                    ),
                    location,
                    frames,
                );
            }
            ExprNode::Seq {
                binder,
                low,
                high,
                body,
            } => {
                if self.populations.is_none() && self.named.is_none() {
                    return Err(refuse(
                        &location,
                        CheckCause::PopulationFormOutsideRefinement,
                    ));
                }
                let low_location = location.child(0);
                frames.push(Frame::Seq(Box::new(SeqFrame {
                    binder,
                    high: expression.at(*high),
                    body: expression.at(*body),
                    location,
                    stage: SeqStage::Low,
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*low),
                    None,
                    low_location,
                )));
            }
            ExprNode::Size {
                operand,
                type_argument,
            } => {
                let target = type_argument
                    .as_ref()
                    .map(|form| self.declared_target(form, &location))
                    .transpose()?;
                if target
                    .as_ref()
                    .is_some_and(|value_type| !is_integer(value_type))
                {
                    return Err(mismatch(&location));
                }
                if let Some(operand) =
                    self.clock_collection_operand(expression.at(*operand), &location.child(0))?
                {
                    frames.push(Frame::Unary(Box::new(UnaryFrame {
                        form: Unary::Size(target),
                        location,
                    })));
                    return Ok(Step::Typed(operand));
                }
                let goal = Goal::Infer(expression.at(*operand), None, location.child(0));
                return Ok(Self::unary(Unary::Size(target), goal, location, frames));
            }
            ExprNode::DropFirst(operand) => {
                let goal = Goal::Infer(expression.at(*operand), None, location.child(0));
                return Ok(Self::unary(Unary::DropFirst, goal, location, frames));
            }
            ExprNode::Contains { collection, item } | ExprNode::RemoveOne { collection, item } => {
                let form = if matches!(expression.node(), ExprNode::Contains { .. }) {
                    ProbeForm::Contains
                } else {
                    ProbeForm::RemoveOne
                };
                let collection_location = location.child(0);
                frames.push(Frame::Contains(Box::new(ContainsFrame {
                    form,
                    item: expression.at(*item),
                    location,
                    collection: None,
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*collection),
                    None,
                    collection_location,
                )));
            }
            ExprNode::AllInstances { target, population } => {
                let target = self.population_target(target, &location)?;
                let population_location = location.child(0);
                let named = self.named_operand(expression.at(*population), &population_location)?;
                let goal = Goal::Infer(expression.at(*population), None, population_location);
                let step = Self::unary(Unary::AllInstances(target), goal, location, frames);
                return Ok(named.map_or(step, Step::Typed));
            }
            ExprNode::Lookup {
                target,
                population,
                reference,
                absence,
            } => {
                let target = self.population_target(target, &location)?;
                let population_location = location.child(0);
                let named = self.named_operand(expression.at(*population), &population_location)?;
                frames.push(Frame::Lookup(Box::new(LookupFrame {
                    target,
                    reference: expression.at(*reference),
                    absence: *absence,
                    location,
                    population: None,
                })));
                return Ok(match named {
                    Some(named) => Step::Typed(named),
                    None => Step::Descend(Goal::Infer(
                        expression.at(*population),
                        None,
                        population_location,
                    )),
                });
            }
            ExprNode::Dispatch {
                receiver,
                member,
                arguments,
            } => {
                return self
                    .infer_dispatch(expression, location, frames, receiver, member, arguments)
            }
            // FR-063/S2 seam: no arm for `ExprNode::__SeamProbe`
            // under `--cfg seam_probe` alone -- this match is deliberately
            // non-exhaustive (`E0004`) in `xtask seam-probe`'s build of
            // `fsl-semantics`, the seam probe's evidence for "the check seam
            // over the parsed form enum" (ADR-012 §5.1 row S2). Do not add a
            // catch-all to make it compile (this function's own
            // `#[deny(clippy::wildcard_enum_match_arm)]` already forbids
            // that for every other arm).
            //
            // The arm below exists only in the probe's build of the crates
            // that depend on this one (`--cfg seam_probe --cfg
            // seam_probe_downstream`), the same shape `FamilyKind::
            // catalog_code_prefix`'s own doc explains.
            #[cfg(seam_probe_downstream)]
            ExprNode::__SeamProbe => unreachable!("never constructed outside the probe build"),
        };
        Ok(Step::Typed(typed))
    }

    fn infer_reference_literal<'e, 'r>(
        &mut self,
        location: Location,
        type_name: &'e NameForm,
        key: &'e StringLiteral,
        key_span: &'e Span,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        if let Some(qualifier) = self.missing_domain_qualifier(type_name) {
            return Err(SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::MissingQualifiedName(qualifier)),
            });
        }
        let typed = {
            let declared = self.type_named(&type_name.name, &location)?;
            let Some(object_type) = self.source_scope().object_type_named(&type_name.name) else {
                return Err(SemanticCheckRefusal {
                    location,
                    cause: Box::new(CheckCause::ReferenceLiteralTypeMismatch {
                        name: type_name.clone(),
                        actual: Box::new(declared),
                    }),
                });
            };
            let identity = key.text().as_bytes().to_vec();
            let kind = match filament_checked::construct::reference_literal(
                object_type.clone(),
                identity.clone(),
            ) {
                Ok(_) => NodeKind::ReferenceLiteral {
                    object_type: object_type.clone(),
                    identity,
                },
                Err(filament_checked::construct::ReferenceLiteralError::EmptyIdentity) => {
                    return Err(SemanticCheckRefusal {
                        location,
                        cause: Box::new(CheckCause::EmptyReferenceLiteralKey { span: *key_span }),
                    });
                }
                Err(
                    filament_checked::construct::ReferenceLiteralError::InvalidIdentityEncoding,
                ) => {
                    // `key.text()` is a Rust string, so this branch can
                    // only mean the checked-node constructor violated its
                    // own UTF-8 contract.
                    return Err(SemanticCheckRefusal {
                        location,
                        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "FR-480",
                                "decoded-reference-key-is-valid-utf8",
                            ),
                        )))),
                    });
                }
            };
            let reference_type = ValueType::Reference(object_type);
            if let Some(refusal) = self.identity_observing(
                &location,
                IdentityNode::ReferenceLiteral,
                IdentityForm::KeyedReferenceLiteral,
                &reference_type,
            ) {
                return Err(refusal);
            }
            node(kind, reference_type, &location)
        };
        Ok(Step::Typed(typed))
    }

    #[implements("FSpec-FR-772-AC-5")]
    fn infer_field<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
        operand: &'e ExprId,
        field: &'e str,
        member_span: &'e Option<Span>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        if !clock_collection_consumer(frames.last())
            && self
                .clock_collection_operand(expression, &location)?
                .is_some()
        {
            return Err(ineligible(&location));
        }
        if !self.in_state_clause() {
            if let Some(depth) = self.indexed_clock_place_selector_depth(expression, &location)? {
                let selector = (0..depth)
                    .fold(location.clone(), |at, _| at.child(0))
                    .child(1);
                return Err(refuse(
                    &selector,
                    CheckCause::UnsupportedFeature {
                        loci: vec![selector.clone()],
                    },
                ));
            }
        }
        let operand = expression.at(*operand);
        let operand_location = location.child(0);
        // FR-180: an HP-1 execution variable is a typed root, not a
        // local value. Its `self`, `result` and operation-parameter
        // fields name the execution's own distinct binder slots.
        if let ExprNode::Name(execution) = operand.node() {
            if let Some((slot, value_type)) = self
                .hyper
                .as_ref()
                .and_then(|hyper| hyper.executions.get(&execution.name))
                .and_then(|fields| fields.get(field))
            {
                self.observe_execution_field(execution, *slot, *member_span, &location);
                return Ok(Step::Typed(node(
                    NodeKind::Local(*slot),
                    self.copy_type(value_type, &location)?,
                    &location,
                )));
            }
            // FR-898 finite trace bodies read a field from the
            // current position's record through `trace.field`.
            if let Some((slot, value_type)) = self
                .hyper
                .as_ref()
                .and_then(|hyper| hyper.finite_traces.get(&execution.name))
                .and_then(|fields| fields.get(field))
            {
                self.observe_finite_field(execution, field, *member_span, &location);
                return Ok(Step::Typed(node(
                    NodeKind::Local(*slot),
                    self.copy_type(value_type, &location)?,
                    &location,
                )));
            }
            if self.scope.authoring.is_some()
                && self.hyper.as_ref().is_some_and(|hyper| {
                    hyper.finite_traces.contains_key(&execution.name)
                        || hyper.executions.contains_key(&execution.name)
                })
            {
                self.observe_missing_record_field(*member_span);
            }
        }
        if let ExprNode::Deref(reference) = operand.node() {
            let reference = operand.at(*reference);
            self.enter(&operand_location)?;
            let reference_location = operand_location.child(0);
            frames.push(Frame::Attribute(Box::new(AttributeFrame {
                field,
                member_span: *member_span,
                operand_location,
                location,
            })));
            return Ok(Step::Descend(Goal::Infer(
                reference,
                None,
                reference_location,
            )));
        }
        frames.push(Frame::Field(field, *member_span, location));
        Ok(Step::Descend(Goal::Infer(operand, None, operand_location)))
    }

    fn infer_pre<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        hint: Option<Want<'r>>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
        operand: &'e ExprId,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let operand = expression.at(*operand);
        // An immediately enclosing `pre` checked this same subtree
        // before pushing its frame; no binding boundary has changed.
        let enclosing_pre_checked = matches!(
            frames.last(),
            Some(Frame::Unary(frame)) if matches!(&frame.form, Unary::Pre)
        );
        // FR-153/FR-042 (FR-208 applies FR-042 to invariants and
        // preconditions, naming this same cause explicitly): `pre(...)`
        // is legal only in an operation's postcondition -- every other
        // clause kind (a function body, its measure, an invariant, a
        // precondition, or a bare `check_expression` call) refuses it
        // here, before looking at `operand` at all, as
        // `wrong_snapshot`/`forbidden-pre-read`. `wrong-anchor` is a
        // different, catalogued cause for a different case this
        // checker cannot see: a postcondition it does admit, evaluated
        // at runtime over a population with no attached pre anchor
        // (`evaluate.rs`'s `select_anchor`) -- never a `pre(...)`
        // written in the wrong clause.
        let relation_body = self
            .hyper
            .as_ref()
            .is_some_and(|hyper| !hyper.executions.is_empty());
        if self.clause_kind != ClauseKind::Postcondition && !relation_body {
            return Err(refuse(
                &location,
                CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead),
            ));
        }
        // FR-042's Behavior clause: "Pre is refused ... on bare
        // parameters/constants/captures". `operand` must contain, in
        // its own syntax, at least one form `pre(...)`'s anchor can
        // actually act on -- see `contains_pre_eligible_read`'s own
        // doc for exactly which forms count and why a bare `Name`
        // (a parameter, or a `let` bound outside this very
        // `pre(...)`) never does.
        // FR-104: a state clause's `pre(e)` also reads `self` and
        // fields through `self` or a parameter reference.
        let eligible = if relation_body {
            enclosing_pre_checked
                || relation_pre_eligible(operand, self.hyper.as_ref().expect("relation body"))
        } else if matches!(operand.node(), ExprNode::Pre(_)) {
            true
        } else if self.in_state_clause() {
            self.state_pre_eligible(operand)
        } else {
            contains_pre_eligible_read(operand)
        };
        if !eligible {
            return Err(refuse(
                &location,
                CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead),
            ));
        }
        // FR-042-AC-3's `let s = self in pre(s.version)` analogue:
        // an eligible read this operand does contain must not take
        // its population operand from a `let` local captured before
        // this `pre(...)` was reached -- see
        // `contains_captured_pre_alias`'s own doc.
        if !enclosing_pre_checked && self.contains_captured_pre_alias(operand, self.slots) {
            return Err(refuse(
                &location,
                CheckCause::WrongSnapshot(WrongSnapshotCause::ForbiddenPreRead),
            ));
        }
        // FR-153: `pre(e)` is identity-typed; only the anchor that
        // `allInstances`/`lookup` read underneath it changes.
        let goal = Goal::Infer(operand, hint, location.child(0));
        Ok(Self::unary(Unary::Pre, goal, location, frames))
    }

    #[implements("FR-701-AC-2", "FR-701-AC-3")]
    fn infer_call<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        hint: Option<Want<'r>>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
        name: &'e NameForm,
        arguments: &'e [ExprId],
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let typed = {
            if name.segments.len() == 1 && name.name == "length" {
                self.single_candidate(&name.name, &location)?;
                let [argument] = arguments else {
                    return Err(mismatch(&location));
                };
                return Ok(Self::unary(
                    Unary::BytesLength,
                    Goal::Infer(expression.at(*argument), None, location.child(0)),
                    location,
                    frames,
                ));
            }
            if name.segments.len() == 1 && name.name == "concat" {
                self.single_candidate(&name.name, &location)?;
                let [left, right] = arguments else {
                    return Err(mismatch(&location));
                };
                frames.push(Frame::BytesConcat(Box::new(BytesConcatFrame {
                    location: location.clone(),
                    pair: Pair::First(expression.at(*right), location.child(1)),
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*left),
                    None,
                    location.child(0),
                )));
            }
            if self.min_max_fold_step && (name.name == "min" || name.name == "max") {
                self.single_candidate(&name.name, &location)?;
                let [first, second] = arguments else {
                    return Err(mismatch(&location));
                };
                frames.push(Frame::MinMax(Box::new(MinMaxFrame {
                    minimum: name.name == "min",
                    second: expression.at(*second),
                    location: location.clone(),
                    first: None,
                    value_hint: hint.clone(),
                })));
                return Ok(Step::Descend(Goal::Infer(
                    expression.at(*first),
                    hint,
                    location.child(0),
                )));
            }
            if is_option_some_constructor(&name.name) {
                let [argument] = arguments else {
                    return Err(mismatch(&location));
                };
                let payload_hint = match hint.as_deref() {
                    Some(ValueType::Option(payload)) => Some(Want::owned(
                        self.copy_type(payload, &location)?,
                        self,
                        &location,
                    )?),
                    _ => None,
                };
                let argument_location = location.child(0);
                return Ok(Self::unary(
                    Unary::OptionSome(payload_hint.clone()),
                    Goal::Infer(expression.at(*argument), payload_hint, argument_location),
                    location,
                    frames,
                ));
            }
            if let Some(constructor) = NativeConstructor::named(&name.name) {
                self.native_literal(
                    constructor,
                    &name.name,
                    expression,
                    arguments,
                    hint.as_deref(),
                    &location,
                )?
            } else if let Some(field) = crate::check::step_read::field_named(&name.name) {
                self.identity_read(field, expression, arguments, &location)?
            } else {
                let arity = arguments.len();
                let application = match resolve_target(self, &name.name, &location, || {
                    Application::resolve(self, &name.name, arity, hint.as_deref(), &location)
                })
                .map_err(|refusal| {
                    if self.scope.authoring.is_some() {
                        self.observe_missing_call(name, &refusal);
                    }
                    qualified_name_refusal(refusal, name)
                })? {
                    ResolvedTarget::UnionMember(member) => {
                        member.admit_shape(Some(arity), &location)?;
                        Callee::Union(member)
                    }
                    ResolvedTarget::Value(application) => Callee::Value(application),
                };
                if self.scope.authoring.is_some() {
                    self.observe_application(name, |state| match &application {
                        Callee::Union(member) => Some(member.authoring_target()),
                        Callee::Value(application) => {
                            application.authoring_target(self, &name.name, state)
                        }
                    });
                }
                if let Callee::Value(application) = &application {
                    if let Some(target) = application.pending_dependency_target() {
                        self.record_dependency_reference(
                            super::super::PendingDependencyReference {
                                name: name.name.clone(),
                                site: location.clone(),
                                target,
                            },
                        );
                    }
                }
                let arguments: Vec<_> = arguments.iter().map(|id| expression.at(*id)).collect();
                let count = arguments.len();
                let bounds = self
                    .scope
                    .signature_bounds(&name.name)
                    .map(|bounds| bounds.parameters.clone())
                    .unwrap_or_default();
                let mut order: Vec<usize> = (0..count).collect();
                if application.intrinsic_hint(&[]).is_some() {
                    order.sort_by_key(|index| contextual(arguments[*index]));
                }
                return self.application(
                    Box::new(ApplicationFrame {
                        application,
                        arguments,
                        order,
                        location,
                        typed: Vec::with_capacity(count),
                        argument_types: Vec::with_capacity(count),
                        bounds,
                    }),
                    frames,
                );
            }
        };
        Ok(Step::Typed(typed))
    }

    fn infer_convert<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
        target: &'e TypeForm,
        operand: &'e ExprId,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let target = self.declared_target(target, &location)?;
        let operand = expression.at(*operand);
        // A Decimal conversion target supplies a literal's complete
        // expected policy (FR-140). Other source expressions retain
        // their independently inferred type before conversion.
        let decimal_literal = match operand.node() {
            ExprNode::DecimalValue { .. } => true,
            ExprNode::Negate(inner) => {
                matches!(operand.at(*inner).node(), ExprNode::DecimalValue { .. })
            }
            ExprNode::Case(_)
            | ExprNode::Boolean(_)
            | ExprNode::Absent
            | ExprNode::Null
            | ExprNode::Integer(_)
            | ExprNode::Float32(_)
            | ExprNode::Float64(_)
            | ExprNode::Rational(..)
            | ExprNode::Quantity(_)
            | ExprNode::String(_)
            | ExprNode::ReferenceLiteral { .. }
            | ExprNode::Name(_)
            | ExprNode::Let { .. }
            | ExprNode::If { .. }
            | ExprNode::Binary { .. }
            | ExprNode::Power { .. }
            | ExprNode::Not(_)
            | ExprNode::Field { .. }
            | ExprNode::Index { .. }
            | ExprNode::Present(_)
            | ExprNode::Value(_)
            | ExprNode::Deref(_)
            | ExprNode::Ref(_)
            | ExprNode::Call { .. }
            | ExprNode::Record { .. }
            | ExprNode::Collection { .. }
            | ExprNode::Map { .. }
            | ExprNode::Convert { .. }
            | ExprNode::Query { .. }
            | ExprNode::Flatten(_)
            | ExprNode::DropFirst(_)
            | ExprNode::RemoveOne { .. }
            | ExprNode::Accumulate { .. }
            | ExprNode::Count { .. }
            | ExprNode::Sum { .. }
            | ExprNode::Population { .. }
            | ExprNode::Seq { .. }
            | ExprNode::Size { .. }
            | ExprNode::Contains { .. }
            | ExprNode::Select { .. }
            | ExprNode::AllInstances { .. }
            | ExprNode::Lookup { .. }
            | ExprNode::Dispatch { .. }
            | ExprNode::Pre(_)
            | ExprNode::SelfRef
            | ExprNode::Result
            | ExprNode::Reaches { .. }
            | ExprNode::ProtocolReference { .. }
            | ExprNode::Indexed { .. }
            | ExprNode::StepLabel { .. }
            | ExprNode::Stutter => false,
            // Not a seam: `infer_form`'s dispatch below holds
            // the one the probe reports.
            #[cfg(seam_probe)]
            ExprNode::__SeamProbe => false,
        };
        let operand_hint = match &target {
            ValueType::Decimal(_) if decimal_literal => Some(Want::owned(
                self.copy_type(&target, &location)?,
                self,
                &location,
            )?),
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::ClockReference
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Option(_)
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::Reference(_)
            | ValueType::Population(_) => None,
        };
        let goal = Goal::Infer(operand, operand_hint, location.child(0));
        Ok(Self::unary(Unary::Convert(target), goal, location, frames))
    }

    fn infer_dispatch<'e, 'r>(
        &mut self,
        expression: ExprRef<'e>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
        receiver: &'e ExprId,
        member: &'e str,
        arguments: &'e [ExprId],
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        self.dispatch_admitted(&location)?;
        let receiver_location = location.child(0);
        let frame = Frame::Dispatch(Box::new(DispatchFrame {
            member,
            arguments: arguments.iter().map(|id| expression.at(*id)).collect(),
            location,
        }));
        let receiver = expression.at(*receiver);
        if let ExprNode::Deref(inner) = receiver.node() {
            let inner = receiver.at(*inner);
            self.enter(&receiver_location)?;
            frames.push(frame);
            let inner_location = receiver_location.child(0);
            return Ok(Step::Descend(Goal::Infer(inner, None, inner_location)));
        }
        frames.push(frame);
        Ok(Step::Descend(Goal::Infer(
            receiver,
            None,
            receiver_location,
        )))
    }

    /// Start `left op right`: a connective checks both operands Boolean;
    /// any other operator types its operands as a pair.
    /// The bit-exact IEEE literal, using its same-width expected type's
    /// rounding mode and strict `exact` otherwise.
    fn ieee_literal(
        &self,
        width: IeeeWidth,
        bits: u64,
        hint: Option<&ValueType>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let rounding = match hint {
            Some(ValueType::Float(float)) if float.width() == width => float.rounding(),
            Some(_) => return Err(mismatch(location)),
            None => RoundingMode::Exact,
        };
        if self.scope.ieee_profile.is_none() {
            return Err(refuse(location, CheckCause::IeeeProfileNotAdmitted));
        }
        let value = match width {
            IeeeWidth::Binary32 => IeeeValue::binary32(bits as u32),
            IeeeWidth::Binary64 => IeeeValue::binary64(bits),
        };
        Ok(node(
            NodeKind::Literal(CheckedLiteral(Value::Float(value))),
            ValueType::Float(FloatType::new(width, rounding)),
            location,
        ))
    }

    #[implements("FR-381-AC-3")]
    fn binary<'e, 'r>(
        &mut self,
        operator: BinaryOperator,
        (left, right): (ExprRef<'e>, ExprRef<'e>),
        hint: Option<Want<'r>>,
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let (left_location, right_location) = (location.child(0), location.child(1));
        let peer = match operator {
            BinaryOperator::IntegerDiv
            | BinaryOperator::IntegerRem
            | BinaryOperator::IntegerMod => {
                if !self.complete_value && !self.protocol_capture_definedness {
                    return Err(refuse(
                        &location,
                        CheckCause::ProfileProhibitedOperator(operator),
                    ));
                }
                PeerOperator::IntegerDivision(match operator {
                    BinaryOperator::IntegerDiv => IntegerDivisionOperator::Div,
                    BinaryOperator::IntegerRem => IntegerDivisionOperator::Rem,
                    BinaryOperator::IntegerMod => IntegerDivisionOperator::Mod,
                    _ => return Err(ineligible(&location)),
                })
            }
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide => PeerOperator::Arithmetic(match operator {
                BinaryOperator::Add => ArithmeticOperator::Add,
                BinaryOperator::Subtract => ArithmeticOperator::Subtract,
                BinaryOperator::Multiply => ArithmeticOperator::Multiply,
                BinaryOperator::Divide => ArithmeticOperator::Divide,
                _ => return Err(ineligible(&location)),
            }),
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                PeerOperator::Equality(if operator == BinaryOperator::Equal {
                    EqualityOperator::Equal
                } else {
                    EqualityOperator::NotEqual
                })
            }
            BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => PeerOperator::Ordering(match operator {
                BinaryOperator::Less => OrderingOperator::Less,
                BinaryOperator::LessOrEqual => OrderingOperator::LessOrEqual,
                BinaryOperator::Greater => OrderingOperator::Greater,
                BinaryOperator::GreaterOrEqual => OrderingOperator::GreaterOrEqual,
                _ => return Err(ineligible(&location)),
            }),
            BinaryOperator::And | BinaryOperator::Or | BinaryOperator::Implies => {
                let connective = match operator {
                    BinaryOperator::And => Connective::And,
                    BinaryOperator::Or => Connective::Or,
                    BinaryOperator::Implies => Connective::Implies,
                    _ => return Err(ineligible(&location)),
                };
                frames.push(Frame::Connective(Box::new(ConnectiveFrame {
                    connective,
                    location,
                    pair: Pair::First(right, right_location),
                })));
                return Ok(Step::Descend(Goal::Expect(
                    left,
                    Expected::Checked(boolean()),
                    left_location,
                )));
            }
        };
        let right_first = contextual(left) && !contextual(right);
        let ((first, first_location), (second, second_location)) =
            ordered(right_first, (left, left_location), (right, right_location));
        let (form, goal) = match peer {
            PeerOperator::IntegerDivision(operator) => (
                PeerForm::IntegerDivision {
                    operator,
                    pair: Pair::First(second, second_location),
                },
                Goal::Infer(first, None, first_location),
            ),
            // A float result type is the rounding mode of a contextual
            // float literal operand (FR-397-AC-24): `float32(bits: ..) + x`
            // under a `Float32[nearest-even]` result rounds by it.
            // A `decimal(c, s)` literal with no typed peer takes the declared
            // `Decimal[..]` result type and its peer then takes the
            // literal's type (FR-104-AC-16).
            PeerOperator::Arithmetic(operator) => {
                let literal = matches!(first.node(), ExprNode::DecimalValue { .. });
                let first_hint = hint.clone().filter(|each| match **each {
                    ValueType::Float(_) => true,
                    ValueType::Decimal(_) => literal,
                    _ => false,
                });
                (
                    PeerForm::Arithmetic {
                        operator,
                        hint,
                        pair: Pair::First(second, second_location),
                    },
                    Goal::Infer(first, first_hint, first_location),
                )
            }
            PeerOperator::Ordering(operator) => (
                PeerForm::Ordering {
                    operator,
                    pair: Pair::First(second, second_location),
                },
                Goal::Infer(first, None, first_location),
            ),
            PeerOperator::Equality(operator) => {
                let mut converted = None;
                // A literal rational peer supplies the conservative domain
                // for an integer slash in complete-v1 (FR-495-AC-6). Keep the
                // normal left-to-right order so state.core refuses at `/`,
                // and two slash operands remain uncontextual (AC-9).
                let slash_peer = (self.complete_value
                    && matches!(
                        first.node(),
                        ExprNode::Binary {
                            operator: BinaryOperator::Divide,
                            ..
                        }
                    )
                    && matches!(second.node(), ExprNode::Rational(..)))
                .then(|| self.integer_slash_result_type(first, &first_location))
                .transpose()?
                .flatten()
                .map(|value_type| Want::owned(value_type, self, &first_location))
                .transpose()?;
                let goal =
                    self.equality_operand(&mut converted, first, slash_peer, first_location)?;
                (
                    PeerForm::Equality {
                        operator,
                        pair: Pair::First(second, second_location),
                        converted,
                    },
                    goal,
                )
            }
        };
        frames.push(Frame::Peer(Box::new(PeerFrame {
            form,
            right_first,
            location,
        })));
        Ok(Step::Descend(goal))
    }

    /// Start one equality operand, hinted with its typed peer's type: a
    /// non-collection `convert<T>(e)` is compared as converted, its own
    /// node charged here and `converted` set to its target; a
    /// contextual operand with a typed peer is checked as the peer's type;
    /// any other operand is inferred.
    fn equality_operand<'e, 'r>(
        &mut self,
        converted: &mut Option<(ValueType, Location)>,
        expression: ExprRef<'e>,
        peer: Option<Want<'r>>,
        location: Location,
    ) -> Result<Goal<'e, 'r>, SemanticCheckRefusal> {
        if let ExprNode::Convert { target, operand } = expression.node() {
            let operand = expression.at(*operand);
            let target = self.resolve_type(target, &location)?;
            if !matches!(target, ValueType::Collection(_)) {
                self.enter(&location)?;
                self.check_declared_type(&target, &location)?;
                let operand_location = location.child(0);
                *converted = Some((target, location));
                return Ok(Goal::Infer(operand, None, operand_location));
            }
        }
        Ok(match peer {
            Some(peer)
                if matches!(&*peer, ValueType::Float(_))
                    && matches!(expression.node(), ExprNode::Integer(_)) =>
            {
                // An exact integer literal is not a Float operand merely
                // because equality has a Float peer. Keep its admitted type
                // so the refusal can retain both operand types.
                Goal::Infer(expression, None, location)
            }
            Some(peer) if contextual(expression) => {
                Goal::Expect(expression, Expected::Checked(peer), location)
            }
            peer => Goal::Infer(expression, peer, location),
        })
    }

    /// The checker-visible result range of Euclidean `mod` (FR-495).
    fn modulo_result_type(
        &mut self,
        dividend: &ValueType,
        divisor: &ValueType,
        dividend_range: Option<&IntegerRange>,
        divisor_range: Option<&IntegerRange>,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        let result = super::modulo_interval::result_type(
            dividend,
            divisor,
            dividend_range,
            divisor_range,
            crate::check::exact_ops::Exact::new(self.exec.bounds(), self.exec.storage()),
            || super::poll_cancel(self.cancel, location),
        );

        match result {
            Ok(value_type) => Ok(value_type),
            Err(super::modulo_interval::ModuloRangeError::Refused(refusal)) => Err(refusal),
            Err(super::modulo_interval::ModuloRangeError::Stopped(stop)) => {
                Err(self.stopped(location, &stop))
            }
            Err(super::modulo_interval::ModuloRangeError::Invariant(_)) => {
                Err(SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "check.integer-modulo",
                            "range-invariant",
                        ),
                    )))),
                })
            }
        }
    }

    /// A typed equality operand and the type its peer is hinted with. A
    /// `convert<T>(e)` operand that changes the type is a `ConvertScalar`
    /// node of type `T`, which the stored equality compares as typed; the
    /// pair is first checked with the operand naming the conversion. IEEE
    /// conversion is its own checked operation rather than an exact equality
    /// coercion.
    fn equality_typed(
        &mut self,
        typed: NodeDraft,
        converted: Option<(ValueType, Location)>,
        operator: EqualityOperator,
    ) -> Result<(TypedOperand, ValueType), SemanticCheckRefusal> {
        match converted {
            Some((target, location)) => {
                if typed.value_type != target {
                    if let Some(refusal) = self.identity_observing(
                        &location,
                        IdentityNode::Convert,
                        IdentityForm::ReferenceConversion,
                        &typed.value_type,
                    ) {
                        return Err(refusal);
                    }
                }
                if matches!(&typed.value_type, ValueType::Text(_) | ValueType::String) {
                    let source = self.copy_type(&typed.value_type, &location)?;
                    let converted = self.convert(&target, typed, &location)?;
                    return Ok((
                        TypedOperand::converting(converted, source, OperandForm::Converted),
                        target,
                    ));
                }
                if matches!(&target, ValueType::Float(_))
                    && !super::admits_equality_conversion(
                        &typed.value_type,
                        &target,
                        &self.units,
                        self.bounds(),
                        self.storage(),
                    )
                    .map_err(|stop| self.stopped(&location, &stop))?
                {
                    return Err(super::operand_mismatch(
                        &location,
                        match operator {
                            EqualityOperator::Equal => BinaryOperator::Equal,
                            EqualityOperator::NotEqual => BinaryOperator::NotEqual,
                        },
                        typed.value_type,
                        target,
                    ));
                }
                if matches!(typed.value_type, ValueType::Float(_)) {
                    let source = self.copy_type(&typed.value_type, &location)?;
                    let converted = self.convert(&target, typed, &location)?;
                    return Ok((
                        TypedOperand::converting(converted, source, OperandForm::Converted),
                        target,
                    ));
                }
                let source = self.copy_type(&typed.value_type, &location)?;
                // A conversion that changes the type is its own typed node,
                // so FR-093 lowers it as a `numeric.convert` operand and
                // the equality compares at the converted type.
                if source == target {
                    return Ok((
                        TypedOperand::converting(typed, source, OperandForm::Identity),
                        target,
                    ));
                }
                let operand = self.converted(&source, &target, &location)?;
                let node = node(
                    NodeKind::ConvertScalar(operand, self.push(typed)),
                    self.copy_type(&target, &location)?,
                    &location,
                );
                Ok((
                    TypedOperand::converting(node, source, OperandForm::Scalar),
                    target,
                ))
            }
            None => {
                let value_type = self.copy_type(&typed.value_type, &typed.location)?;
                Ok((TypedOperand::typed(typed), value_type))
            }
        }
    }

    /// The source an exact equality conversion starts from: a carried
    /// quantity is the quantity of its unit with a restricted carrier
    /// (FR-497).
    pub(super) fn compared_source(
        &self,
        source: &ValueType,
        location: &Location,
    ) -> Result<ValueType, SemanticCheckRefusal> {
        match source {
            ValueType::CarriedQuantity(carried) => Ok(ValueType::Quantity(carried.unit().clone())),
            other => self.copy_type(other, location),
        }
    }

    /// Check a call's next argument, or build the call once every argument
    /// is checked.
    fn application<'e, 'r>(
        &self,
        frame: Box<ApplicationFrame<'e, 'r>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let position = frame.typed.len();
        match frame.order.get(position).copied() {
            Some(index) => {
                let argument = frame.arguments[index];
                let location = frame.location.child(index);
                if let Some(hint) = frame.application.intrinsic_hint(&frame.argument_types) {
                    frames.push(Frame::Application(frame));
                    return Ok(Step::Descend(Goal::Infer(
                        argument,
                        hint.map(|hint| Want::owned(hint, self, &location))
                            .transpose()?,
                        location,
                    )));
                }
                let expected = frame.application.parameter(index, self, &location)?;
                frames.push(Frame::Application(frame));
                match expected {
                    Some(parameter) => Ok(Step::Descend(Goal::Expect(
                        argument,
                        Expected::Checked(Want::owned(parameter, self, &location)?),
                        location,
                    ))),
                    None => Ok(Step::Descend(Goal::Infer(argument, None, location))),
                }
            }
            None => {
                let ApplicationFrame {
                    application,
                    location,
                    order,
                    typed,
                    argument_types,
                    bounds,
                    ..
                } = *frame;
                // Back to source order.
                let mut by_source: Vec<_> = order
                    .into_iter()
                    .zip(typed.into_iter().zip(argument_types))
                    .collect();
                by_source.sort_by_key(|(index, _)| *index);
                let (typed, argument_types): (Vec<_>, Vec<_>) =
                    by_source.into_iter().map(|(_, pair)| pair).unzip();
                for (argument, bounds) in typed.iter().zip(&bounds) {
                    for bound in bounds {
                        self.admit_written(Some(*argument), bound, bounds)?;
                    }
                }
                application
                    .finish(typed, argument_types, &location, self)
                    .map(Step::Typed)
            }
        }
    }

    /// Admit a record literal's initializers in source order up to the next
    /// value to check, or build the record once every initializer is
    /// admitted.
    fn record_step<'e, 'r>(
        &self,
        mut frame: Box<RecordFrame<'e, 'r>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let fields = frame.fields;
        while let Some((field, initializer)) = fields.get(frame.next) {
            let initializer = *initializer;
            frame.next += 1;
            let field_location = match initializer {
                FieldInitializer::Value(_) => {
                    let at = frame.location.child(frame.child);
                    frame.child += 1;
                    at
                }
                FieldInitializer::Null => frame.location.clone(),
            };
            let (index, value) = Self::record_field(
                frame.declared,
                &mut frame.supplied,
                field,
                initializer,
                &field_location,
            )?;
            if self.scope.authoring.is_some() {
                if let ExprNode::Record { name, .. } = frame.record.node() {
                    self.observe_record_initializer(
                        (name, &frame.key),
                        (frame.declared, fields),
                        (index, frame.next - 1, initializer),
                    );
                }
            }
            if let Some((value_type, value)) = value {
                let expression = frame.record.at(value);
                frame.awaiting = Some(index);
                frames.push(Frame::Record(frame));
                return Ok(Step::Descend(Goal::Expect(
                    expression,
                    Expected::Checked(Want::Borrowed(value_type)),
                    field_location,
                )));
            }
        }
        let RecordFrame {
            key,
            declared,
            supplied,
            location,
            ..
        } = *frame;
        Self::record(key, declared, supplied, &location).map(Step::Typed)
    }

    /// Check a collection literal's next element, or build the literal once
    /// every element is checked.
    fn collection<'e, 'r>(
        &self,
        frame: Box<CollectionFrame<'e>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let index = frame.typed.len();
        match frame.elements.get(index).copied() {
            Some(element) => {
                let location = frame.location.child(index);
                let element_type = self.copy_type(frame.collection_type.element(), &location)?;
                let expected = Want::owned(element_type, self, &location)?;
                frames.push(Frame::Collection(frame));
                Ok(Step::Descend(Goal::Expect(
                    element,
                    Expected::Checked(expected),
                    location,
                )))
            }
            None => {
                if self.collection_index_collision(&frame)? {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &frame.location,
                        IllTypedCause::AmbiguousLiteral,
                    ));
                }
                let CollectionFrame {
                    collection_type,
                    location,
                    typed,
                    ..
                } = *frame;
                let value_type = collection_type
                    .checked_copy(self.bounds(), self.storage())
                    .and_then(|copy| ValueType::collection(copy, self.bounds(), self.storage()))
                    .map_err(|stop| self.stopped(&location, &stop))?;
                Ok(Step::Typed(node(
                    NodeKind::Collection {
                        collection_type,
                        elements: typed,
                    },
                    value_type,
                    &location,
                )))
            }
        }
    }

    /// Whether a same-spelled visible collection binding makes this literal
    /// ambiguous with an in-range postfix index (FSpec FR-144-AC-36..40).
    #[implements(
        "FSpec-FR-144-AC-36",
        "FSpec-FR-144-AC-37",
        "FSpec-FR-144-AC-38",
        "FSpec-FR-144-AC-40"
    )]
    fn collection_index_collision(
        &self,
        frame: &CollectionFrame<'_>,
    ) -> Result<bool, SemanticCheckRefusal> {
        if frame.elements.len() != 1 {
            return Ok(false);
        }
        let name = match frame.collection_type.kind() {
            CollectionKind::Set => "set",
            CollectionKind::Bag => "bag",
            CollectionKind::OrderedSet => "orderedSet",
            CollectionKind::Sequence => return Ok(false),
        };
        let Some(local) = self.local(name) else {
            return Ok(false);
        };
        let ValueType::Collection(source) = &local.value_type else {
            return Ok(false);
        };
        if !matches!(source.kind(), CollectionKind::Sequence | CollectionKind::OrderedSet) {
            return Ok(false);
        }
        let ValueType::Collection(indexed_result) = source.element() else {
            return Ok(false);
        };
        if indexed_result.kind() != frame.collection_type.kind()
            || indexed_result.bound() != frame.collection_type.bound()
            || indexed_result.element() != frame.collection_type.element()
        {
            return Ok(false);
        }
        let Some(bound) = source.bound() else {
            return Ok(false);
        };
        let Some(index) = frame
            .typed
            .first()
            .and_then(|index| self.body.get(*index))
        else {
            return Ok(false);
        };
        if !is_integer(&index.value_type) {
            return Ok(false);
        }
        let Some((minimum, maximum)) = self.static_range(index, &index.location)? else {
            return Ok(false);
        };
        Ok(minimum >= Integer::zero() && Integer::from(bound.minimum()) > maximum)
    }

    /// Build the index interpretation when collection-literal typing fails
    /// and the same-spelled visible binding proves the selector in range.
    #[implements("FSpec-FR-144-AC-40")]
    fn collection_index_fallback<'e, 'r>(
        &mut self,
        index: ExprRef<'e>,
        kind: CollectionKind,
        expected: Option<&ValueType>,
        location: &Location,
        literal_refusal: SemanticCheckRefusal,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let name = match kind {
            CollectionKind::Set => "set",
            CollectionKind::Bag => "bag",
            CollectionKind::OrderedSet => "orderedSet",
            CollectionKind::Sequence => return Err(literal_refusal),
        };
        let (source, minimum) = {
            let Some(local) = self.local(name) else {
                return Err(literal_refusal);
            };
            let ValueType::Collection(collection) = &local.value_type else {
                return Err(literal_refusal);
            };
            if !matches!(
                collection.kind(),
                CollectionKind::Sequence | CollectionKind::OrderedSet
            ) || expected.is_some_and(|expected| collection.element() != expected)
            {
                return Err(literal_refusal);
            }
            let Some(bound) = collection.bound() else {
                return Err(literal_refusal);
            };
            (
                node(
                    NodeKind::Local(local.slot),
                    self.copy_type(&local.value_type, &location.child(0))?,
                    &location.child(0),
                ),
                bound.minimum(),
            )
        };
        frames.push(Frame::CollectionIndexFallback(literal_refusal, minimum));
        self.accept_index(
            IndexFrame {
                index,
                location: location.clone(),
            },
            source,
            frames,
        )
    }

    /// Check the next key or value, then build the checked map once every
    /// operand has the contextual map key or value type.
    #[implements("FSpec-FR-144-AC-35")]
    fn map<'e, 'r>(
        &self,
        frame: Box<MapFrame<'e>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let index = frame.typed.len();
        match frame.operands.get(index).copied() {
            Some(operand) => {
                let location = frame.location.child(index);
                let expected = if index.is_multiple_of(2) {
                    frame.map_type.key()
                } else {
                    frame.map_type.values()
                };
                let expected = Want::owned(self.copy_type(expected, &location)?, self, &location)?;
                frames.push(Frame::Map(frame));
                Ok(Step::Descend(Goal::Expect(
                    operand,
                    Expected::Checked(expected),
                    location,
                )))
            }
            None => {
                let MapFrame {
                    map_type,
                    location,
                    typed,
                    ..
                } = *frame;
                let entries = typed
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .map(|[key, value]| (*key, *value))
                    .collect();
                let value_type = map_type
                    .checked_copy(self.bounds(), self.storage())
                    .and_then(|copy| ValueType::map(copy, self.bounds(), self.storage()))
                    .map_err(|stop| self.stopped(&location, &stop))?;
                Ok(Step::Typed(node(
                    NodeKind::Map { map_type, entries },
                    value_type,
                    &location,
                )))
            }
        }
    }

    /// Start `count<N>(x in c: p)` or `sum<N>(x in c: e)`: `N` names an
    /// integer type.
    fn tally<'e, 'r>(
        &mut self,
        tally: Tally,
        (result_type, binder): (Option<&str>, &'e str),
        (source, body): (ExprRef<'e>, ExprRef<'e>),
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        // A sum with no written result type is a plan objective's
        // `Reach.steps.sum(s => e)`: its total is formed from the summand
        // once the summand is typed ([`step_sum_total`]).
        let value_type = result_type
            .map(|name| self.type_named(name, &location))
            .transpose()?;
        let admitted = value_type.as_ref().is_none_or(|value_type| match tally {
            Tally::Count => is_integer(value_type),
            // FR-145: a `sum` totals any numeric family a
            // `filament.op.collection.sum` identity exists for.
            Tally::Sum => matches!(
                value_type,
                ValueType::Integer
                    | ValueType::Int(_)
                    | ValueType::Rational(_)
                    | ValueType::Decimal(_)
                    | ValueType::Float(_)
                    | ValueType::Quantity(_)
                    | ValueType::CarriedQuantity(_)
            ),
        });
        if !admitted {
            return Err(mismatch(&location));
        }
        if matches!(tally, Tally::Sum)
            && matches!(value_type, Some(ValueType::Float(_)))
            && self.scope.ieee_profile.is_none()
        {
            return Err(refuse(&location, CheckCause::IeeeProfileNotAdmitted));
        }
        let source_location = location.child(0);
        let domain = self.named_domain(source, binder, &source_location)?;
        frames.push(Frame::Tally(Box::new(TallyFrame {
            tally,
            value_type,
            type_argument: result_type.map(str::to_owned),
            binder,
            body,
            location,
            source: None,
        })));
        Ok(match domain {
            Some(domain) => Step::Typed(domain),
            None => Step::Descend(Goal::Infer(source, None, source_location)),
        })
    }

    /// Check a dispatch call's next argument, or build the call once every
    /// argument is checked.
    fn dispatch_arguments<'e, 'r>(
        &mut self,
        frame: Box<DispatchArgumentsFrame<'e, 'r>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let index = frame.typed.len();
        let operation = frame.operation;
        match (
            frame.arguments.get(index).copied(),
            operation.parameters.get(index),
        ) {
            (Some(argument), Some(parameter)) => {
                let location = frame.location.child(index + 1);
                frames.push(Frame::DispatchArguments(frame));
                Ok(Step::Descend(Goal::Expect(
                    argument,
                    Expected::Argument(Want::Borrowed(parameter)),
                    location,
                )))
            }
            _ => {
                let DispatchArgumentsFrame {
                    receiver,
                    operation_index,
                    arguments,
                    location,
                    mut typed,
                    ..
                } = *frame;
                if index == arguments.len() {
                    for parameter in operation.parameters.iter().skip(index) {
                        // This `absent` is a synthetic argument: there is no
                        // source expression at the missing position. Attribute
                        // its checked literal to the call site so package
                        // emission can retain a source occurrence for it.
                        let at = location.clone();
                        let absent = self.absent_literal(Some(parameter), &at)?;
                        typed.push(self.push(absent));
                    }
                }
                let receiver = self.push(receiver);
                self.model_node(
                    super::super::state_model::Form::Dispatch {
                        receiver,
                        operation: operation_index,
                        arguments: typed,
                    },
                    &location,
                )
                .map(Step::Typed)
            }
        }
    }

    /// Type the index form's source and static selector constraints. Tuple
    /// projections require a literal in-range position; map and collection
    /// indexes are checked and lowered through their own forms.
    #[implements("FSpec-FR-322-AC-482")]
    fn accept_index<'e, 'r>(
        &mut self,
        frame: IndexFrame<'e>,
        source: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let IndexFrame { index, location } = frame;
        match &source.value_type {
            ValueType::Composite(declaration) => {
                if crate::check::step_read::identity_of_key(declaration).is_some() {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::OperatorIneligible,
                    ));
                }
                let positions = self
                    .scope
                    .types()
                    .composite(declaration, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&location, &stop))?
                    .and_then(|declaration| match declaration.shape() {
                            filament_semantic_value::declaration::CompositeShape::Tuple(
                                positions,
                            ) => Some(positions),
                            filament_semantic_value::declaration::CompositeShape::Record(_)
                            | filament_semantic_value::declaration::CompositeShape::Union(_) => {
                                None
                            }
                        });
                let Some(positions) = positions else {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::OperatorIneligible,
                    ));
                };
                let ExprNode::Integer(position) = index.node() else {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::OperatorIneligible,
                    ));
                };
                let position = position
                    .to_u64()
                    .and_then(|position| usize::try_from(position).ok())
                    .and_then(|position| self.scope.tuple_data_position(declaration, position));
                let Some(position) = position.filter(|position| positions.get(*position).is_some())
                else {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::OperatorIneligible,
                    ));
                };
                let value_type = self.copy_type(&positions[position], &location)?;
                let declaration = declaration.clone();
                Ok(Step::Typed(node(
                    NodeKind::TupleProject {
                        operand: self.push(source),
                        declaration,
                        position,
                    },
                    value_type,
                    &location,
                )))
            }
            ValueType::Map(map_type) => {
                let key_location = location.child(1);
                let key = self.copy_type(map_type.key(), &key_location)?;
                frames.push(Frame::IndexKey(Box::new((source, location))));
                Ok(Step::Descend(Goal::Expect(
                    index,
                    Expected::Checked(Want::owned(key, self, &key_location)?),
                    key_location,
                )))
            }
            ValueType::Collection(collection)
                if matches!(
                    collection.kind(),
                    CollectionKind::Sequence | CollectionKind::OrderedSet
                ) =>
            {
                let index_location = location.child(1);
                let kind = match collection.kind() {
                    CollectionKind::Sequence => filament_checked::node::IndexedKind::Sequence,
                    CollectionKind::OrderedSet => filament_checked::node::IndexedKind::OrderedSet,
                    _ => {
                        return Err(SemanticCheckRefusal::ill_typed(
                            &location,
                            IllTypedCause::OperatorIneligible,
                        ));
                    }
                };
                let value_type = self.copy_type(collection.element(), &location)?;
                let collection_id = self.push(source);
                frames.push(Frame::IndexPosition(
                    collection_id,
                    kind,
                    value_type,
                    index,
                    location,
                ));
                Ok(Step::Descend(Goal::Expect(
                    index,
                    Expected::Checked(Want::Borrowed(&INTEGER)),
                    index_location,
                )))
            }
            _ => Err(SemanticCheckRefusal::ill_typed(
                &location,
                IllTypedCause::OperatorIneligible,
            )),
        }
    }

    /// Hand the node `typed` to `frame`, which types its next operand or
    /// finishes its own node.
    #[implements("FSpec-FR-144-AC-35")]
    fn accept<'e, 'r>(
        &mut self,
        frame: Frame<'e, 'r>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        match frame {
            Frame::Coerce(required) => self.coerce(typed, &required).map(Step::Typed),
            Frame::Upcast(required, location) => {
                self.upcast(typed, &required, &location).map(Step::Typed)
            }
            Frame::If(frame) => self.accept_if(frame, typed, frames),
            Frame::MinMax(frame) => self.accept_min_max(frame, typed, frames),
            Frame::Let(frame) => self.accept_let(frame, typed, frames),
            Frame::Case(frame) => self.accept_case(frame, typed, frames),
            Frame::Connective(frame) => Ok(self.accept_connective(frame, typed, frames)),
            Frame::Peer(frame) => self.accept_peer(frame, typed, frames),
            Frame::Unary(frame) => self.accept_unary(*frame, typed).map(Step::Typed),
            Frame::BytesConcat(frame) => match frame.pair {
                Pair::First(right, right_location) => {
                    if typed.value_type == ValueType::JsonObject {
                        return Err(SemanticCheckRefusal::ill_typed(
                            &frame.location,
                            IllTypedCause::OperatorIneligible,
                        ));
                    }
                    if typed.value_type != ValueType::Bytes {
                        return Err(mismatch(&frame.location.child(0)));
                    }
                    frames.push(Frame::BytesConcat(Box::new(BytesConcatFrame {
                        location: frame.location,
                        pair: Pair::Second(typed),
                    })));
                    Ok(Step::Descend(Goal::Infer(right, None, right_location)))
                }
                Pair::Second(left) => {
                    if typed.value_type != ValueType::Bytes {
                        return Err(mismatch(&frame.location.child(1)));
                    }
                    Ok(Step::Typed(node(
                        NodeKind::BytesConcat(self.push(left), self.push(typed)),
                        ValueType::Bytes,
                        &frame.location,
                    )))
                }
            },
            // FR-104: in a state clause, a field read through a reference
            // (`self.f`, `s.f`) is the `Attribute` node `deref(r).f` gives.
            // FR-363: `r.name` over a relationship end of a reference is a
            // `Navigate` node. Only a receiver that can be a model receiver
            // reaches the `StateModel` hook; every other `x.f` is the record
            // field read it was.
            Frame::Field(field, member_span, location) => {
                if self.is_model_receiver(&typed.value_type, field, &location)? {
                    let operand_location = location.child(0);
                    self.attribute(
                        typed,
                        field,
                        member_span,
                        &operand_location,
                        &location,
                        false,
                    )
                    .map(Step::Typed)
                } else {
                    self.field(typed, field, member_span, &location)
                        .map(Step::Typed)
                }
            }
            Frame::Index(frame) => self.accept_index(*frame, typed, frames),
            Frame::IndexKey(frame) => {
                let (collection, location) = *frame;
                let ValueType::Map(map_type) = &collection.value_type else {
                    return Err(mismatch(&location));
                };
                let value_type = self.copy_type(map_type.values(), &location)?;
                Ok(Step::Typed(node(
                    NodeKind::Index {
                        collection: self.push(collection),
                        index: self.push(typed),
                        kind: IndexedKind::Map,
                    },
                    value_type,
                    &location,
                )))
            }
            Frame::IndexPosition(collection, kind, value_type, _index, location) => {
                Ok(Step::Typed(node(
                    NodeKind::Index {
                        collection,
                        index: self.push(typed),
                        kind,
                    },
                    value_type,
                    &location,
                )))
            }
            Frame::SlotPresence(field, all, location) => self
                .slot_presence(typed, field, all, &location)
                .map(Step::Typed),
            Frame::ClockRef(mut frame) => {
                let Some(owner) = frame.owner.take() else {
                    frame.owner = Some(typed);
                    return self.next_selector(frame, frames);
                };
                frame.owner = Some(owner);
                frame.selectors.push(typed);
                self.next_selector(frame, frames)
            }
            Frame::PlacePresence(field, case, location) => self
                .place_presence(typed, &field, case.as_deref(), &location)
                .map(Step::Typed),
            Frame::Reaches(frame) => {
                let ReachesFrame {
                    edge,
                    location,
                    pair,
                } = *frame;
                match pair {
                    Pair::First(target, target_location) => {
                        frames.push(Frame::Reaches(Box::new(ReachesFrame {
                            edge,
                            location,
                            pair: Pair::Second(typed),
                        })));
                        Ok(Step::Descend(Goal::Infer(target, None, target_location)))
                    }
                    Pair::Second(source) => self
                        .reaches(source, typed, edge, &location)
                        .map(Step::Typed),
                }
            }
            Frame::Attribute(frame) => self
                .attribute(
                    typed,
                    frame.field,
                    frame.member_span,
                    &frame.operand_location,
                    &frame.location,
                    true,
                )
                .map(Step::Typed),
            Frame::Application(mut frame) => {
                // FR-347 "Function-call arguments" (QSL-1824): an integer
                // argument whose type differs from a declared function
                // parameter's is made explicit as the exact integer
                // conversion, so the argument's type node is the
                // parameter's.
                let parameter = match frame.order.get(frame.typed.len()) {
                    Some(index) => {
                        frame
                            .application
                            .call_parameter(*index, self, &typed.location)?
                    }
                    None => None,
                };
                let typed = match parameter {
                    Some(parameter)
                        if integer_widens(&typed.value_type, &parameter)
                            && !(parameter == ValueType::Integer
                                && self.lowers_as_integer(&typed)) =>
                    {
                        let location = typed.location.clone();
                        self.convert(&parameter, typed, &location)?
                    }
                    _ => typed,
                };
                frame
                    .argument_types
                    .push(self.copy_type(&typed.value_type, &typed.location)?);
                frame.typed.push(self.push(typed));
                self.application(frame, frames)
            }
            Frame::Record(mut frame) => {
                if let Some(index) = frame.awaiting.take() {
                    if let Some(slot) = frame.supplied.get_mut(index) {
                        *slot = Some(RecordSlot::<NodeId>::Present(self.push(typed)));
                    }
                }
                self.record_step(frame, frames)
            }
            Frame::CollectionIndexFallback(literal_refusal, minimum) => {
                let NodeKind::Index { index, .. } = &typed.kind else {
                    return Err(literal_refusal);
                };
                let Some(selector) = self.body.get(*index) else {
                    return Err(literal_refusal);
                };
                let Some((lower, upper)) = self.static_range(selector, &selector.location)? else {
                    return Err(literal_refusal);
                };
                if lower < Integer::zero() || Integer::from(minimum) <= upper {
                    return Err(literal_refusal);
                }
                Ok(Step::Typed(typed))
            }
            Frame::Collection(mut frame) => {
                frame.typed.push(self.push(typed));
                self.collection(frame, frames)
            }
            Frame::Map(mut frame) => {
                let index = frame.typed.len();
                if index % 2 == 0 {
                    if let NodeKind::Literal(CheckedLiteral(value)) = &typed.kind {
                        for previous in frame.typed.iter().step_by(2) {
                            let Some(NodeDraft {
                                kind: NodeKind::Literal(CheckedLiteral(previous_value)),
                                ..
                            }) = self.body.get(*previous)
                            else {
                                continue;
                            };
                            let order =
                                compare_keys(value, previous_value, self.bounds(), self.storage())
                                    .map_err(|stop| self.stopped(&typed.location, &stop))?;
                            if order == Some(std::cmp::Ordering::Equal) {
                                return Err(refuse(
                                    &frame.location.child(index),
                                    CheckCause::DuplicateMapKey,
                                ));
                            }
                        }
                    }
                }
                frame.typed.push(self.push(typed));
                self.map(frame, frames)
            }
            Frame::Query(frame) => self.accept_query(frame, typed, frames),
            Frame::Accumulate(frame) => self.accept_accumulate(frame, typed, frames),
            Frame::Tally(frame) => self.accept_tally(frame, typed, frames),
            Frame::Population(frame) => self.accept_population(frame, typed, frames),
            Frame::Seq(frame) => self.accept_seq(frame, typed, frames),
            Frame::Contains(frame) => self.accept_contains(frame, typed, frames),
            Frame::Lookup(mut frame) => match frame.population.take() {
                None => {
                    self.lookup_population(&typed)?;
                    let reference_location = frame.location.child(1);
                    let reference = frame.reference;
                    frame.population = Some(typed);
                    frames.push(Frame::Lookup(frame));
                    Ok(Step::Descend(Goal::Infer(
                        reference,
                        None,
                        reference_location,
                    )))
                }
                Some(population) => self
                    .lookup(
                        &frame.target,
                        population,
                        typed,
                        frame.absence,
                        &frame.location,
                    )
                    .map(Step::Typed),
            },
            Frame::Dispatch(frame) => {
                let DispatchFrame {
                    member,
                    arguments,
                    location,
                } = *frame;
                let (operation_index, operation) =
                    self.dispatch_operation(&typed, member, arguments.len(), &location)?;
                self.observe_dispatch(&typed.value_type, operation, arguments.len(), &location);
                let count = arguments.len();
                self.dispatch_arguments(
                    Box::new(DispatchArgumentsFrame {
                        receiver: typed,
                        operation_index,
                        operation,
                        arguments,
                        location,
                        typed: Vec::with_capacity(count),
                    }),
                    frames,
                )
            }
            Frame::DispatchArguments(mut frame) => {
                frame.typed.push(self.push(typed));
                self.dispatch_arguments(frame, frames)
            }
        }
    }

    fn accept_if<'e, 'r>(
        &mut self,
        frame: Box<IfFrame<'e, 'r>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let IfFrame {
            branches,
            location,
            stage,
        } = *frame;
        match stage {
            IfStage::Condition { then, otherwise } => {
                let goal = branches.goal(then, location.child(1));
                frames.push(Frame::If(Box::new(IfFrame {
                    branches,
                    location,
                    stage: IfStage::Then {
                        condition: typed,
                        otherwise,
                    },
                })));
                Ok(Step::Descend(goal))
            }
            IfStage::Then {
                condition,
                otherwise,
            } => {
                let goal = branches.goal(otherwise, location.child(2));
                frames.push(Frame::If(Box::new(IfFrame {
                    branches,
                    location,
                    stage: IfStage::Otherwise {
                        condition,
                        then: typed,
                    },
                })));
                Ok(Step::Descend(goal))
            }
            IfStage::Otherwise { condition, then } => {
                let otherwise = typed;
                let value_type = match branches {
                    Branches::Expected(expected) => expected.into_type(self, &location)?,
                    Branches::Inferred(_) => {
                        if then.value_type == otherwise.value_type {
                            self.copy_type(&then.value_type, &location)?
                        } else if is_integer(&then.value_type) && is_integer(&otherwise.value_type)
                        {
                            match (self.static_range(&then, &then.location)?, self.static_range(&otherwise, &otherwise.location)?) {
                                (
                                    Some((then_lower, then_upper)),
                                    Some((else_lower, else_upper)),
                                ) => int_type(
                                    self,
                                    then_lower.min(else_lower),
                                    then_upper.max(else_upper),
                                    &location,
                                )?,
                                _ => ValueType::Integer,
                            }
                        } else {
                            return Err(mismatch(&otherwise.location));
                        }
                    }
                };
                Ok(Step::Typed(node(
                    NodeKind::If {
                        condition: self.push(condition),
                        then: self.push(then),
                        otherwise: self.push(otherwise),
                    },
                    value_type,
                    &location,
                )))
            }
        }
    }

    fn accept_min_max<'e, 'r>(
        &mut self,
        mut frame: Box<MinMaxFrame<'e, 'r>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let Some(first) = frame.first.take() else {
            frame.first = Some(typed);
            let second = frame.second;
            let location = frame.location.child(1);
            let value_hint = frame.value_hint.clone();
            frames.push(Frame::MinMax(frame));
            return Ok(Step::Descend(Goal::Infer(
                second,
                value_hint,
                location,
            )));
        };
        let (left, right) = match frame.value_hint.as_deref() {
            Some(value_type) => (
                self.coerce(first, value_type)?,
                self.coerce(typed, value_type)?,
            ),
            None => (first, typed),
        };
        if left.value_type != right.value_type {
            return Err(mismatch(&right.location));
        }
        let exact = crate::check::exact_ops::Exact::new(self.bounds(), self.storage());
        let copy = |draft: &NodeDraft| {
            draft
                .checked_copy(exact)
                .map_err(|stop| self.stopped(&frame.location, &stop))
        };
        let (left_operand, right_operand) = (copy(&left)?, copy(&right)?);
        let condition = self.ordering(
            OrderingOperator::Less,
            left_operand,
            right_operand,
            &frame.location,
        )?;
        let value_type = self.copy_type(&left.value_type, &frame.location)?;
        let (then, otherwise) = if frame.minimum {
            (left, right)
        } else {
            (right, left)
        };
        Ok(Step::Typed(node(
            NodeKind::If {
                condition: self.push(condition),
                then: self.push(then),
                otherwise: self.push(otherwise),
            },
            value_type,
            &frame.location,
        )))
    }

    #[implements("FR-980-AC-3")]
    fn accept_let<'e, 'r>(
        &mut self,
        mut frame: Box<LetFrame<'e, 'r>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match frame.value.take() {
            None => {
                let slot = self.bind_declared(
                    frame.name,
                    self.copy_type(
                        frame.annotation.as_ref().unwrap_or(&typed.value_type),
                        &typed.location,
                    )?,
                    &frame.location,
                    LocalKind::Bound,
                    Some((&frame.location, 0)),
                )?;
                if self.lowers_as_integer(&typed) {
                    self.integer_lowered_locals.insert(slot);
                }
                let goal = frame.branches.goal(frame.body, frame.location.child(1));
                frame.value = Some((typed, slot));
                frames.push(Frame::Let(frame));
                Ok(Step::Descend(goal))
            }
            Some((value, slot)) => {
                self.unbind(1);
                let LetFrame {
                    branches,
                    location,
                    annotation,
                    bounds,
                    ..
                } = *frame;
                let body = typed;
                let value = self.push(value);
                for bound in &bounds {
                    self.admit_written(Some(value), bound, &bounds)?;
                }
                let value_type = match branches {
                    Branches::Expected(expected) => expected.into_type(self, &body.location)?,
                    Branches::Inferred(_) => self.copy_type(&body.value_type, &body.location)?,
                };
                let annotation = annotation
                    .map(|annotation| {
                        crate::check::exact_ops::Exact::new(self.bounds(), self.storage())
                            .retain(annotation)
                    })
                    .transpose()
                    .map_err(|stop| self.stopped(&location, &stop))?;
                Ok(Step::Typed(
                    node(
                        NodeKind::Let {
                            slot,
                            name: self.slot_name(slot, &location)?,
                            value,
                            body: self.push(body),
                        },
                        value_type,
                        &location,
                    )
                    .with_binder_annotation(annotation),
                ))
            }
        }
    }

    /// Hand `typed` to a `case`: its scrutinee, or the body of its open arm.
    fn accept_case<'e, 'r>(
        &mut self,
        mut frame: Box<CaseFrame<'e, 'r>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        let arms = match std::mem::replace(&mut frame.stage, CaseStage::Scrutinee) {
            CaseStage::Scrutinee => {
                // A scrutinee refusal, including a type that is no declared
                // union, ends the case before any arm is resolved.
                let scope: &'a super::Scope = self.scope;
                let exact = super::super::exact_ops::Exact::new(self.bounds(), self.storage());
                let union = UnionRef::of(scope.types(), &typed.value_type, exact)
                    .map_err(|stop| self.stopped(&typed.location, &stop))?
                    .ok_or_else(|| mismatch(&typed.location))?;
                let scrutinee = self.push(typed);
                Box::new(CaseArms {
                    builder: CaseBuilder::new(union, scrutinee),
                    next: 0,
                    binders_before: 0,
                    open: None,
                    result: None,
                })
            }
            CaseStage::Arms(mut arms) => {
                let open = arms
                    .open
                    .take()
                    .ok_or_else(|| case_fault(&frame.location, "case-arm-body-unexpected"))?;
                self.unbind(open.binders.len());
                if matches!(frame.branches, Branches::Inferred(_)) {
                    arms.result = Some(case_result(self, arms.result.take(), &typed)?);
                }
                let body = self.push(typed);
                let names = open
                    .binders
                    .iter()
                    .map(|slot| self.slot_name(*slot, &frame.location))
                    .collect::<Result<Vec<_>, _>>()?;
                arms.builder.arm(open.member, open.binders, names, body);
                arms
            }
        };
        self.next_arm(frame, arms, frames)
    }

    /// Resolve arm heads in source order until one whose binders are typed
    /// has a body to check, or every arm is resolved and the `case`
    /// finishes. Recording a head refuses nothing.
    fn next_arm<'e, 'r>(
        &mut self,
        mut frame: Box<CaseFrame<'e, 'r>>,
        mut arms: Box<CaseArms<'r>>,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal>
    where
        'a: 'r,
    {
        while let Some(arm) = frame.case.arms.get(arms.next) {
            let at = frame.location.child(1 + arms.next);
            let first_binder = arms.binders_before;
            arms.next += 1;
            arms.binders_before += arm.binders.len();
            let ArmHead::Resolved(member) = arms.builder.head(&arm.member.name, arm.binders.len())
            else {
                continue;
            };
            let mut binders = Vec::with_capacity(arm.binders.len());
            for (binder, value_type) in arm.binders.iter().zip(arms.builder.payload(member)) {
                let ordinal = first_binder + binders.len();
                let value_type = self.copy_type(value_type, &at)?;
                binders.push(self.bind_declared(
                    &binder.name,
                    value_type,
                    &at,
                    LocalKind::Bound,
                    Some((&frame.location, ordinal)),
                )?);
            }
            let goal = frame.branches.goal(frame.expression.at(arm.body), at);
            arms.open = Some(OpenArm { member, binders });
            frame.stage = CaseStage::Arms(arms);
            frames.push(Frame::Case(frame));
            return Ok(Step::Descend(goal));
        }
        let CaseFrame {
            branches, location, ..
        } = *frame;
        let CaseArms {
            builder, result, ..
        } = *arms;
        let (scrutinee, declaration, arms) = builder.finish(&location)?;
        let value_type = match branches {
            Branches::Expected(expected) => expected.into_type(self, &location)?,
            // Only a union with no member has no arm body to infer from.
            Branches::Inferred(_) => result.ok_or_else(|| {
                SemanticCheckRefusal::ill_typed(&location, IllTypedCause::AmbiguousLiteral)
            })?,
        };
        Ok(Step::Typed(node(
            NodeKind::Case {
                scrutinee,
                declaration,
                arms,
            },
            value_type,
            &location,
        )))
    }

    fn accept_connective<'e, 'r>(
        &mut self,
        frame: Box<ConnectiveFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Step<'e, 'r> {
        let ConnectiveFrame {
            connective,
            location,
            pair,
        } = *frame;
        match pair {
            Pair::First(right, right_location) => {
                frames.push(Frame::Connective(Box::new(ConnectiveFrame {
                    connective,
                    location,
                    pair: Pair::Second(typed),
                })));
                Step::Descend(Goal::Expect(
                    right,
                    Expected::Checked(boolean()),
                    right_location,
                ))
            }
            Pair::Second(left) => Step::Typed(node(
                NodeKind::Connective(
                    connective,
                    ConnectiveOrigin::Authored,
                    self.push(left),
                    self.push(typed),
                ),
                ValueType::Boolean,
                &location,
            )),
        }
    }

    #[implements("FR-381-AC-3")]
    fn accept_peer<'e, 'r>(
        &mut self,
        frame: Box<PeerFrame<'e, 'r>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        let PeerFrame {
            form,
            right_first,
            location,
        } = *frame;
        match form {
            PeerForm::IntegerDivision { operator, pair } => match pair {
                Pair::First(second, second_location) => {
                    let peer = self.copy_type(&typed.value_type, &typed.location)?;
                    frames.push(Frame::Peer(Box::new(PeerFrame {
                        form: PeerForm::IntegerDivision {
                            operator,
                            pair: Pair::Second(typed),
                        },
                        right_first,
                        location,
                    })));
                    Ok(Step::Descend(Goal::Infer(
                        second,
                        Some(Want::owned(peer, self, &second_location)?),
                        second_location,
                    )))
                }
                Pair::Second(first) => {
                    let (left, right) = ordered(right_first, first, typed);
                    if !is_integer(&left.value_type) || !is_integer(&right.value_type) {
                        return Err(mismatch(&location));
                    }
                    let excludes_zero = self.static_range(&right, &right.location)?.is_some_and(|(lower, upper)| {
                        lower > Integer::zero() || upper < Integer::zero()
                    });
                    if self.protocol_capture_definedness && !excludes_zero {
                        return Err(refuse(&location, CheckCause::Unproved(Obligation::Nonzero)));
                    }
                    if !self.complete_value {
                        let prohibited = match operator {
                            IntegerDivisionOperator::Div => BinaryOperator::IntegerDiv,
                            IntegerDivisionOperator::Rem => BinaryOperator::IntegerRem,
                            IntegerDivisionOperator::Mod => BinaryOperator::IntegerMod,
                        };
                        return Err(refuse(
                            &location,
                            CheckCause::ProfileProhibitedOperator(prohibited),
                        ));
                    }
                    let selection = match operator {
                        IntegerDivisionOperator::Div | IntegerDivisionOperator::Rem => {
                            Some(self.scope.integer_division.ok_or_else(|| {
                                refuse(
                                    &location,
                                    CheckCause::MissingSelection {
                                        role: crate::check::node_key::LawRole::IntegerDivision,
                                    },
                                )
                            })?)
                        }
                        IntegerDivisionOperator::Mod => None,
                    };
                    let value_type = match operator {
                        IntegerDivisionOperator::Mod => {
                            let left_range = self.static_range(&left, &left.location)?;
                            let right_range = self.static_range(&right, &right.location)?;
                            self.modulo_result_type(
                                &left.value_type,
                                &right.value_type,
                                left_range.as_ref(),
                                right_range.as_ref(),
                                &location,
                            )?
                        }
                        IntegerDivisionOperator::Div | IntegerDivisionOperator::Rem => {
                            let range = if let Some(selection) = selection {
                                let dividend = self.static_range(&left, &left.location)?;
                                let divisor = self.static_range(&right, &right.location)?;
                                let mut charge = || super::poll_cancel(self.cancel, &location);
                                super::integer_division_range::infer(
                                    operator,
                                    selection.profile(),
                                    dividend,
                                    divisor,
                                    crate::check::exact_ops::Exact::new(
                                        self.exec.bounds(),
                                        self.exec.storage(),
                                    ),
                                    &mut charge,
                                    &location,
                                )?
                            } else {
                                None
                            };
                            match range {
                                Some((lo, hi)) => int_type(self, lo, hi, &location)?,
                                None => ValueType::Integer,
                            }
                        }
                    };
                    let left = self.push(left);
                    let right = self.push(right);
                    Ok(Step::Typed(node(
                        NodeKind::IntegerDivision {
                            operator,
                            selection,
                            left,
                            right,
                        },
                        value_type,
                        &location,
                    )))
                }
            },
            PeerForm::Arithmetic {
                operator,
                hint,
                pair,
            } => match pair {
                Pair::First(second, second_location) => {
                    let peer = self.copy_type(&typed.value_type, &typed.location)?;
                    // Only a literal takes its peer's domain (FR-495-AC-27): a nested
                    // Rational `+`, `-` or `*` keeps the domain its own operands give it.
                    let nested_rational = matches!(&peer, ValueType::Rational(_))
                        && matches!(
                            second.node(),
                            ExprNode::Binary {
                                operator: BinaryOperator::Add
                                    | BinaryOperator::Subtract
                                    | BinaryOperator::Multiply,
                                ..
                            }
                        );
                    let second_hint = if nested_rational {
                        None
                    } else if matches!(
                        operator,
                        ArithmeticOperator::Multiply | ArithmeticOperator::Divide
                    ) && matches!(&peer, ValueType::Quantity(_))
                    {
                        let literal = match self.exact_rational_literal_type(second, &second_location)? {
                            Some(literal) => Some(literal),
                            None => self.exact_decimal_literal_type(second, &second_location)?,
                        };
                        Some(Want::owned(
                            literal.unwrap_or(peer),
                            self,
                            &second_location,
                        )?)
                    } else {
                        Some(Want::owned(peer, self, &second_location)?)
                    };
                    frames.push(Frame::Peer(Box::new(PeerFrame {
                        form: PeerForm::Arithmetic {
                            operator,
                            hint,
                            pair: Pair::Second(typed),
                        },
                        right_first,
                        location,
                    })));
                    Ok(Step::Descend(Goal::Infer(
                        second,
                        second_hint,
                        second_location,
                    )))
                }
                Pair::Second(first) => {
                    let (left, right) = ordered(right_first, first, typed);
                    self.arithmetic(operator, left, right, hint.as_deref(), &location)
                        .map(Step::Typed)
                }
            },
            PeerForm::Ordering { operator, pair } => match pair {
                Pair::First(second, second_location) => {
                    let peer = self.copy_type(&typed.value_type, &typed.location)?;
                    frames.push(Frame::Peer(Box::new(PeerFrame {
                        form: PeerForm::Ordering {
                            operator,
                            pair: Pair::Second(typed),
                        },
                        right_first,
                        location,
                    })));
                    Ok(Step::Descend(Goal::Infer(
                        second,
                        Some(Want::owned(peer, self, &second_location)?),
                        second_location,
                    )))
                }
                Pair::Second(first) => {
                    let (left, right) = ordered(right_first, first, typed);
                    self.ordering(operator, left, right, &location)
                        .map(Step::Typed)
                }
            },
            PeerForm::Equality {
                operator,
                pair,
                converted,
            } => {
                let (typed, peer) = self.equality_typed(typed, converted, operator)?;
                match pair {
                    Pair::First(second, second_location) => {
                        let mut converted = None;
                        let goal = self.equality_operand(
                            &mut converted,
                            second,
                            Some(Want::owned(peer, self, &second_location)?),
                            second_location,
                        )?;
                        frames.push(Frame::Peer(Box::new(PeerFrame {
                            form: PeerForm::Equality {
                                operator,
                                pair: Pair::Second(typed),
                                converted,
                            },
                            right_first,
                            location,
                        })));
                        Ok(Step::Descend(goal))
                    }
                    Pair::Second(first) => {
                        let (mut left, mut right) = ordered(right_first, first, typed);
                        (left, right) = self.admit_sum_into_peer(left, right)?;
                        self.annotate_equality_range_context(&mut left, &mut right)?;
                        self.equality(operator, left, right, &location)
                            .map(Step::Typed)
                    }
                }
            }
        }
    }

    /// FR-381-AC-10: an `Integer`-typed arithmetic operand of `=` against an
    /// unconverted `Int[..]` operand is admitted into that interval through
    /// a range-obligated coercion, so `x = y + 1` over `Int[0, 3]` operands
    /// proves `y + 1` a member or refuses `unproved-range`. Any other
    /// `Int[..]`-against-`Integer` pair is left for the equality matrix.
    fn admit_sum_into_peer(
        &mut self,
        left: TypedOperand,
        right: TypedOperand,
    ) -> Result<(TypedOperand, TypedOperand), SemanticCheckRefusal> {
        let is_sum = |part: &TypedOperand| {
            part.node.value_type == ValueType::Integer
                && matches!(part.node.kind, NodeKind::Arithmetic(..))
                && !part.checks_a_conversion()
        };
        let interval = |typer: &Self, part: &TypedOperand| match &part.node.value_type {
            ValueType::Int(_) if !part.checks_a_conversion() => typer
                .copy_type(&part.node.value_type, &part.node.location)
                .map(Some),
            _ => Ok(None),
        };
        let admit = |typer: &mut Self, sum: TypedOperand, into: &ValueType| {
            typer.coerce(sum.node, into).map(TypedOperand::typed)
        };
        if is_sum(&right) {
            if let Some(into) = interval(self, &left)? {
                let right = admit(self, right, &into)?;
                return Ok((left, right));
            }
        }
        if is_sum(&left) {
            if let Some(into) = interval(self, &right)? {
                let left = admit(self, left, &into)?;
                return Ok((left, right));
            }
        }
        Ok((left, right))
    }

    fn annotate_equality_range_context(
        &self,
        left: &mut TypedOperand,
        right: &mut TypedOperand,
    ) -> Result<(), SemanticCheckRefusal> {
        if let Some(context) = self.equality_range_context(left, right)? {
            left.node.equality_range_context = Some(context);
        } else if let Some(context) = self.equality_range_context(right, left)? {
            right.node.equality_range_context = Some(context);
        }
        Ok(())
    }

    fn equality_range_context(
        &self,
        arithmetic: &TypedOperand,
        peer: &TypedOperand,
    ) -> Result<Option<super::super::ir::EqualityRangeContext>, SemanticCheckRefusal> {
        let NodeKind::Coerce(operand, _) = &arithmetic.node.kind else {
            return Ok(None);
        };
        let Some(NodeKind::Arithmetic(..)) = self.body.get(*operand).map(|node| &node.kind) else {
            return Ok(None);
        };
        let NodeKind::Local(slot) = &peer.node.kind else {
            return Ok(None);
        };
        let ValueType::Int(interval) = &peer.node.value_type else {
            return Ok(None);
        };
        let Some(operand) = self.slot_names.get(*slot) else {
            return Ok(None);
        };
        let location = &peer.node.location;
        let render = |value: &Integer| {
            value
                .to_decimal_text(self.bounds(), self.storage())
                .map_err(|stop| self.stopped(location, &stop))
        };
        Ok(Some(super::super::ir::EqualityRangeContext {
            expected: format!(
                "Int[{}, {}]",
                render(interval.lower())?,
                render(interval.upper())?
            ),
            operand: operand.clone(),
        }))
    }

    fn accept_unary(
        &mut self,
        frame: UnaryFrame<'_>,
        operand: NodeDraft,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let UnaryFrame { form, location } = frame;
        match form {
            Unary::Negate(hint) => self.negate(operand, hint.as_deref(), &location),
            Unary::Power(exponent) => self.power(operand, exponent, &location),
            Unary::Not => Ok(node(
                NodeKind::Not(self.push(operand)),
                ValueType::Boolean,
                &location,
            )),
            Unary::Present => {
                if !matches!(operand.value_type, ValueType::Option(_)) {
                    return Err(mismatch(&location));
                }
                Ok(node(
                    NodeKind::Present(self.push(operand)),
                    ValueType::Boolean,
                    &location,
                ))
            }
            Unary::Value => {
                let ValueType::Option(payload) = &operand.value_type else {
                    return Err(mismatch(&location));
                };
                let payload = self.copy_type(payload.payload(), &location)?;
                Ok(node(
                    NodeKind::Value(self.push(operand)),
                    payload,
                    &location,
                ))
            }
            Unary::OptionSome(payload_hint) => {
                let operand = if let Some(ref expected) = payload_hint {
                    if operand.value_type == **expected {
                        operand
                    } else if let (
                        NodeKind::Literal(CheckedLiteral(Value::Integer(value))),
                        ValueType::Int(interval),
                    ) = (&operand.kind, &**expected)
                    {
                        let member = crate::check::exact_ops::Exact::new(self.bounds(), self.storage())
                            .contains(interval, value)
                            .map_err(|stop| self.stopped(&location, &stop))?;
                        if !member {
                            return Err(mismatch(&location));
                        }
                        self.coerce(operand, expected)?
                    } else {
                        return Err(mismatch(&location));
                    }
                } else {
                    operand
                };
                let payload =
                    self.copy_type(payload_hint.as_deref().unwrap_or(&operand.value_type), &location)?;
                let value_type = ValueType::option(payload, self.bounds(), self.storage())
                    .map_err(|stop| self.stopped(&location, &stop))?;
                Ok(node(
                    NodeKind::OptionSome(self.push(operand)),
                    value_type,
                    &location,
                ))
            }
            Unary::Deref => Err(mismatch(&location)),
            Unary::Pre => {
                let value_type = self.copy_type(&operand.value_type, &location)?;
                Ok(node(
                    NodeKind::Pre(self.push(operand)),
                    value_type,
                    &location,
                ))
            }
            Unary::Flatten => self.flatten(operand, &location),
            Unary::DropFirst => self.drop_first(operand, &location),
            Unary::Size(target) => {
                // FR-093-AC-63: a Text operand's size is its profile length,
                // bounded by the text type's own bounds.
                let value_type = if let ValueType::Text(text) = &operand.value_type {
                    int_type(
                        self,
                        Integer::from(text.min()),
                        Integer::from(text.max()),
                        &location,
                    )?
                } else {
                    if !matches!(operand.value_type, ValueType::Map(_)) {
                        self.element_type(&operand)?;
                    }
                    ValueType::Integer
                };
                let sized = node(NodeKind::Size(self.push(operand)), value_type, &location);
                match target {
                    Some(target @ ValueType::Int(_)) => {
                        let ValueType::Int(interval) = &target else {
                            return Err(mismatch(&location));
                        };
                        let coerced = interval
                            .checked_copy(self.bounds(), self.storage())
                            .map_err(|stop| self.stopped(&location, &stop))?;
                        Ok(node(
                            NodeKind::Coerce(self.push(sized), coerced),
                            target,
                            &location,
                        ))
                    }
                    Some(ValueType::Integer) | None => Ok(sized),
                    Some(_) => Err(mismatch(&location)),
                }
            }
            Unary::BytesLength => {
                if operand.value_type == ValueType::JsonObject {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::OperatorIneligible,
                    ));
                }
                if operand.value_type != ValueType::Bytes {
                    return Err(mismatch(&location));
                }
                Ok(node(
                    NodeKind::BytesLength(self.push(operand)),
                    ValueType::Integer,
                    &location,
                ))
            }
            Unary::Convert(target) => self.convert(&target, operand, &location),
            Unary::AllInstances(target) => self.all_instances(&target, operand, &location),
        }
    }

    fn accept_query<'e, 'r>(
        &mut self,
        mut frame: Box<QueryFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match frame.source.take() {
            None => {
                let (slot, source_type) =
                    self.bind_element(&typed, frame.binder, &frame.location)?;
                let body_location = frame.location.child(1);
                let goal = match frame.query {
                    BinderQuery::Map | BinderQuery::FlatMap | BinderQuery::Only => {
                        Goal::Infer(frame.body, None, body_location)
                    }
                    BinderQuery::Filter | BinderQuery::Forall | BinderQuery::Exists => {
                        Goal::Expect(frame.body, Expected::Checked(boolean()), body_location)
                    }
                };
                frame.source = Some((typed, slot, source_type));
                frames.push(Frame::Query(frame));
                Ok(Step::Descend(goal))
            }
            Some((source, slot, source_type)) => self
                .query(
                    frame.query,
                    (slot, source_type),
                    source,
                    typed,
                    &frame.location,
                )
                .map(Step::Typed),
        }
    }

    fn accept_accumulate<'e, 'r>(
        &mut self,
        mut frame: Box<AccumulateFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match std::mem::replace(&mut frame.stage, AccumulateStage::Source) {
            AccumulateStage::Source => {
                let (accumulator, binder, source_type) = self.bind_accumulation(
                    (frame.form, frame.identity.is_some()),
                    &frame.value_type,
                    (frame.accumulator, frame.binder),
                    &typed,
                    &frame.location,
                )?;
                let previous_min_max_fold_step = self.min_max_fold_step;
                self.min_max_fold_step = !source_type.kind().is_ordered();
                let goal = Goal::Infer(
                    frame.step,
                    Some(Want::owned(
                        self.copy_type(&frame.value_type, &frame.location)?,
                        self,
                        &frame.location,
                    )?),
                    frame.location.child(1),
                );
                frame.stage = AccumulateStage::Step {
                    source: typed,
                    accumulator,
                    binder,
                    source_type,
                    previous_min_max_fold_step,
                };
                frames.push(Frame::Accumulate(frame));
                Ok(Step::Descend(goal))
            }
            AccumulateStage::Step {
                source,
                accumulator,
                binder,
                source_type,
                previous_min_max_fold_step,
            } => {
                self.min_max_fold_step = previous_min_max_fold_step;
                let raw = typed;
                self.unbind(2);
                let catalogued = catalogued_step(&self.body, &raw, accumulator, &frame.value_type);
                let step = self.coerce(raw, &frame.value_type)?;
                let fold = Fold {
                    source,
                    step,
                    accumulator,
                    binder,
                    source_type,
                    catalogued,
                };
                match frame.identity {
                    Some(identity) => {
                        let goal = Goal::Expect(
                            identity,
                            Expected::Checked(Want::owned(
                                self.copy_type(&frame.value_type, &frame.location)?,
                                self,
                                &frame.location,
                            )?),
                            frame.location.child(2),
                        );
                        frame.stage = AccumulateStage::Identity(fold);
                        frames.push(Frame::Accumulate(frame));
                        Ok(Step::Descend(goal))
                    }
                    None => self.fold(*frame, fold, None).map(Step::Typed),
                }
            }
            AccumulateStage::Identity(fold) => {
                self.fold(*frame, fold, Some(typed)).map(Step::Typed)
            }
        }
    }

    /// A `fold`/`reduce` node over its typed source, step and identity: an
    /// unordered source needs a catalogued step.
    fn fold(
        &mut self,
        frame: AccumulateFrame<'_>,
        fold: Fold,
        identity: Option<NodeDraft>,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        if !fold.source_type.kind().is_ordered() && !fold.catalogued {
            let node = match frame.form {
                Accumulation::Fold => IdentityNode::Fold,
                Accumulation::Reduce => IdentityNode::Reduce,
            };
            return Err(self
                .identity_observing(
                    &frame.location,
                    node,
                    IdentityForm::OrderSensitiveTraversal,
                    &fold.source.value_type,
                )
                .unwrap_or_else(|| ineligible(&frame.location)));
        }
        Ok(node(
            NodeKind::Fold {
                accumulator: fold.accumulator,
                binder: fold.binder,
                accumulator_name: self.slot_name(fold.accumulator, &frame.location)?,
                binder_name: self.slot_name(fold.binder, &frame.location)?,
                source: self.push(fold.source),
                step: self.push(fold.step),
                identity: identity.map(|identity| self.push(identity)),
            },
            frame.value_type,
            &frame.location,
        )
        .with_type_argument(self.type_argument_alias(&frame.type_argument)))
    }

    fn accept_tally<'e, 'r>(
        &mut self,
        mut frame: Box<TallyFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match frame.source.take() {
            None => {
                let element = self.element_type(&typed)?;
                let slot = self.bind_declared(
                    frame.binder,
                    element,
                    &frame.location,
                    LocalKind::Bound,
                    Some((&frame.location, 0)),
                )?;
                let body_location = frame.location.child(1);
                let goal = match frame.tally {
                    Tally::Count => {
                        Goal::Expect(frame.body, Expected::Checked(boolean()), body_location)
                    }
                    Tally::Sum => Goal::Infer(frame.body, None, body_location),
                };
                frame.source = Some((typed, slot));
                frames.push(Frame::Tally(frame));
                Ok(Step::Descend(goal))
            }
            Some((source, slot)) => {
                self.unbind(1);
                let body = typed;
                let visit = match frame.tally {
                    Tally::Count => Visit::Count,
                    Tally::Sum => Visit::Sum,
                };
                let TallyFrame {
                    value_type,
                    type_argument,
                    location,
                    ..
                } = *frame;
                let value_type = match value_type {
                    Some(value_type) => value_type,
                    None => {
                        step_sum_total(self, &body.value_type, &body.location)?
                            .ok_or_else(|| mismatch(&body.location))?
                    }
                };
                if matches!(value_type, ValueType::Float(_)) && self.scope.ieee_profile.is_none() {
                    return Err(refuse(&location, CheckCause::IeeeProfileNotAdmitted));
                }
                if matches!(visit, Visit::Sum) && !summand_of_family(&value_type, &body.value_type)
                {
                    return Err(mismatch(&body.location));
                }
                Ok(Step::Typed(
                    node(
                        NodeKind::Query {
                            visit,
                            slot,
                            name: self.slot_name(slot, &location)?,
                            source: self.push(source),
                            body: self.push(body),
                        },
                        value_type,
                        &location,
                    )
                    .with_type_argument(
                        type_argument
                            .as_deref()
                            .and_then(|written| self.type_argument_alias(written)),
                    ),
                ))
            }
        }
    }

    /// The population a refinement row names `name`, when this pass reads
    /// one (FR-139).
    fn population_named(&self, name: &str) -> Option<&super::ScopedPopulation> {
        self.populations
            .as_ref()?
            .populations
            .iter()
            .find(|population| population.name == name)
    }

    /// A concrete population name: the objects of the population in the
    /// observed state, `Set<Reference<T>>` with the universe size left
    /// symbolic (FR-139).
    fn population_objects(
        &self,
        name: &str,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        let population = self
            .population_named(name)
            .ok_or_else(|| refuse(location, CheckCause::MissingName(name.to_owned())))?;
        let value_type = ValueType::collection(
            CollectionType::new(
                CollectionKind::Set,
                ValueType::Reference(population.member.clone()),
                None,
            ),
            self.bounds(),
            self.storage(),
        )
        .map_err(|stop| self.stopped(location, &stop))?;
        Ok(node(
            NodeKind::PopulationObjects {
                population: population.key.clone(),
            },
            value_type,
            location,
        ))
    }

    /// Whether `name` is an unqualified population this clause's unit does
    /// not see: a source population of another unit.
    fn population_hidden(&self, name: &str) -> bool {
        crate::check::source_model::is_unqualified(name)
            && self
                .named
                .as_ref()
                .is_some_and(|named| named.named(name).is_none())
    }

    /// Whether `name`, an unqualified source population, is also a local
    /// binder in scope or the `binder` the form itself introduces.
    fn shadows_source_population(&self, name: &str, binder: Option<&str>) -> bool {
        crate::check::source_model::is_unqualified(name)
            && (binder == Some(name) || self.local(name).is_some())
    }

    /// The population `expression` names in a population position (FR-391),
    /// when it is a `M::P` name of one; a two-segment name under an alias
    /// that is also an enum refuses as ambiguous.
    fn named_population(
        &self,
        expression: ExprRef<'_>,
        binder: Option<&str>,
        location: &Location,
    ) -> Result<Option<super::NamedPopulation>, SemanticCheckRefusal> {
        let (Some(named), ExprNode::Name(name)) = (&self.named, expression.node()) else {
            return Ok(None);
        };
        if named.is_ambiguous(&name.name) {
            return Err(ambiguous_alias(&name.name, location));
        }
        match named.named(&name.name) {
            Some(_) if self.shadows_source_population(&name.name, binder) => {
                Err(ambiguous_source_population(&name.name, location))
            }
            Some(population) => Ok(Some(population.clone())),
            None if named.is_under_alias(&name.name) => Err(missing_segment(&name.name, location)),
            None => Ok(None),
        }
    }

    /// The population operand `expression` of `allInstances` or `lookup`,
    /// when it names a population in a population position (FR-391):
    /// `Population<U>[N]`, carrying the population's declaration key.
    fn named_operand(
        &mut self,
        expression: ExprRef<'_>,
        location: &Location,
    ) -> Result<Option<NodeDraft>, SemanticCheckRefusal> {
        let Some(population) = self.named_population(expression, None, location)? else {
            return Ok(None);
        };
        self.enter(location)?;
        Ok(Some(population_operand(&population, location)))
    }

    /// The domain `expression` of a quantifier or tally, when it names a
    /// population in a population position (FR-391).
    fn named_domain(
        &mut self,
        expression: ExprRef<'_>,
        binder: &str,
        location: &Location,
    ) -> Result<Option<NodeDraft>, SemanticCheckRefusal> {
        let Some(population) = self.named_population(expression, Some(binder), location)? else {
            return Ok(None);
        };
        self.population_domain(&population, location).map(Some)
    }

    /// A named population read as a domain (FR-391 "Lowering"):
    /// `allInstances<U>(M::P)` for its canonical member type `U`, typed
    /// `Set<Reference<U>>[0,N]`.
    fn population_domain(
        &mut self,
        population: &super::NamedPopulation,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        self.enter(location)?;
        let operand = population_operand(population, &location.child(0));
        self.all_instances(
            &ValueType::Reference(population.domain.object().clone()),
            operand,
            location,
        )
    }

    /// Start `form(binder in population where c [: e])` (FR-139).
    #[implements("FR-139-AC-1")]
    #[implements("FR-139-AC-2")]
    #[implements("FR-391-AC-7")]
    fn population_form<'e, 'r>(
        &mut self,
        (form, binder, population, population_span): (PopulationForm, &'e str, &str, Span),
        (condition, body): (Option<ExprRef<'e>>, Option<ExprRef<'e>>),
        location: Location,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        // FR-139 in a refinement row; FR-391 in a population position;
        // anywhere else `M::P` names no population.
        let source = match (&self.populations, &self.named) {
            (Some(_), _) => self.population_objects(population, &location)?,
            (None, Some(named)) => {
                if named.is_ambiguous(population) {
                    return Err(ambiguous_alias(population, &location));
                }
                match named.named(population).cloned() {
                    Some(_) if self.shadows_source_population(population, Some(binder)) => {
                        return Err(ambiguous_source_population(population, &location));
                    }
                    Some(named) => self.population_domain(&named, &location)?,
                    None if named.is_under_alias(population) => {
                        return Err(missing_segment_at(
                            population,
                            &location,
                            Some(population_span),
                        ));
                    }
                    None => {
                        return Err(refuse(
                            &location,
                            CheckCause::PopulationFormOutsideRefinement,
                        ));
                    }
                }
            }
            // A function body or type-level invariant: `M::P` names nothing
            // there (FR-391); any other domain is FR-139's expression form.
            (None, None) => {
                return Err(refuse(
                    &location,
                    if self
                        .scope
                        .known_populations
                        .iter()
                        .any(|known| known == population)
                    {
                        return Err(missing_segment_at(
                            population,
                            &location,
                            Some(population_span),
                        ));
                    } else {
                        CheckCause::PopulationFormOutsideRefinement
                    },
                ));
            }
        };
        let element = self.element_type(&source)?;
        let slot = self.bind_declared(
            binder,
            element,
            &location,
            LocalKind::Bound,
            Some((&location, 0)),
        )?;
        let (awaiting, first) = match (condition, body) {
            (Some(condition), _) => (
                PopulationAwait::Condition,
                Goal::Expect(condition, Expected::Checked(boolean()), location.child(0)),
            ),
            (None, Some(body)) => (
                PopulationAwait::Body,
                Goal::Infer(body, None, location.child(0)),
            ),
            (None, None) => {
                return self
                    .finish_population(form, source, slot, None, None, &location)
                    .map(Step::Typed);
            }
        };
        frames.push(Frame::Population(Box::new(PopulationFrame {
            form,
            source,
            slot,
            body,
            typed_condition: None,
            awaiting,
            location,
        })));
        Ok(Step::Descend(first))
    }

    #[implements("FR-139-AC-1")]
    #[implements("FR-139-AC-2")]
    #[implements("FR-391-AC-7")]
    fn accept_population<'e, 'r>(
        &mut self,
        mut frame: Box<PopulationFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match frame.awaiting {
            PopulationAwait::Condition => match frame.body {
                Some(body) => {
                    let body_location = frame.location.child(1);
                    frame.typed_condition = Some(typed);
                    frame.awaiting = PopulationAwait::Body;
                    frames.push(Frame::Population(frame));
                    Ok(Step::Descend(Goal::Infer(body, None, body_location)))
                }
                None => {
                    let PopulationFrame {
                        form,
                        source,
                        slot,
                        location,
                        ..
                    } = *frame;
                    self.finish_population(form, source, slot, Some(typed), None, &location)
                        .map(Step::Typed)
                }
            },
            PopulationAwait::Body => {
                let PopulationFrame {
                    form,
                    source,
                    slot,
                    typed_condition,
                    location,
                    ..
                } = *frame;
                self.finish_population(form, source, slot, typed_condition, Some(typed), &location)
                    .map(Step::Typed)
            }
        }
    }

    /// The node of a population-valued form over its typed operands
    /// (FR-139). `count` and `sum` types leave the universe size symbolic:
    /// they are `Integer` here, and the bound `Int[0, n]` is checked against
    /// the type of the form's use when a subject admits its universes.
    #[implements("FR-139-AC-1")]
    #[implements("FR-139-AC-2")]
    #[implements("FR-391-AC-7")]
    fn finish_population(
        &mut self,
        form: PopulationForm,
        source: NodeDraft,
        slot: Slot,
        condition: Option<NodeDraft>,
        body: Option<NodeDraft>,
        location: &Location,
    ) -> Result<NodeDraft, SemanticCheckRefusal> {
        self.unbind(1);
        let truth = |location: &Location| {
            node(
                NodeKind::Literal(CheckedLiteral(Value::Boolean(true))),
                ValueType::Boolean,
                location,
            )
        };
        let query = |typer: &mut Self, visit, source: NodeDraft, body: NodeDraft, value_type| {
            Ok::<_, SemanticCheckRefusal>(node(
                NodeKind::Query {
                    visit,
                    slot,
                    name: typer.slot_name(slot, location)?,
                    source: typer.push(source),
                    body: typer.push(body),
                },
                value_type,
                location,
            ))
        };
        let tally = |typer: &mut Self,
                     visit,
                     value_type,
                     source: NodeDraft,
                     condition: Option<NodeDraft>| {
            let body = condition.unwrap_or_else(|| truth(location));
            query(typer, visit, source, body, value_type)
        };
        // FR-391: over a named population with an authored maximum `N` the
        // bounds are `N`'s, not the universe size's.
        let maximum = match &source.value_type {
            ValueType::Collection(collection) => collection.bound().map(|bound| bound.maximum()),
            _ => None,
        };
        let named = matches!(source.kind, NodeKind::AllInstances { .. });
        match form {
            PopulationForm::Count => {
                let value_type = match (named, maximum) {
                    (true, Some(maximum)) => {
                        int_type(self, Integer::zero(), Integer::from(maximum), location)?
                    }
                    _ => ValueType::Integer,
                };
                tally(self, Visit::Count, value_type, source, condition)
            }
            PopulationForm::Exists => {
                tally(self, Visit::Exists, ValueType::Boolean, source, condition)
            }
            PopulationForm::All => {
                tally(self, Visit::Forall, ValueType::Boolean, source, condition)
            }
            PopulationForm::Sum | PopulationForm::Only => {
                let body = body.ok_or_else(|| mismatch(location))?;
                // A `sum` folds its condition into the summand, so each object
                // is visited once; an `only` filters, and visits only the one
                // object that passes again without a charge.
                let (source, body) = match (condition, form) {
                    (Some(condition), PopulationForm::Sum) if is_integer(&body.value_type) => {
                        let zero = node(
                            NodeKind::Literal(CheckedLiteral(Value::Integer(Integer::zero()))),
                            ValueType::Integer,
                            location,
                        );
                        let guarded = node(
                            NodeKind::If {
                                condition: self.push(condition),
                                then: self.push(body),
                                otherwise: self.push(zero),
                            },
                            ValueType::Integer,
                            location,
                        );
                        (source, guarded)
                    }
                    (Some(condition), _) => {
                        let filtered = self.copy_type(&source.value_type, location)?;
                        (
                            query(self, Visit::Filter, source, condition, filtered)?,
                            body,
                        )
                    }
                    (None, _) => (source, body),
                };
                if form == PopulationForm::Sum {
                    if !summand_of_family(&body.value_type, &body.value_type) {
                        return Err(refuse(
                            &body.location,
                            CheckCause::IllTyped(IllTypedCause::TypeMismatch),
                        ));
                    }
                    let value_type = if is_integer(&body.value_type) {
                        match (named, maximum, self.static_range(&body, &body.location)?) {
                            (true, Some(maximum), Some((low, high))) => {
                                let ops = crate::check::exact_ops::Exact::new(self.bounds(), self.storage());
                                let stopped = |stop| self.stopped(location, &stop);
                                let count = Integer::from(maximum);
                                let zero = Integer::zero();
                                let product_low = ops.mul(&count, &low).map_err(stopped)?;
                                let product_high = ops.mul(&count, &high).map_err(stopped)?;
                                int_type(
                                    self,
                                    ops.min_copy(&product_low, &zero).map_err(stopped)?,
                                    ops.max_copy(&product_high, &zero).map_err(stopped)?,
                                    location,
                                )?
                            }
                            _ => ValueType::Integer,
                        }
                    } else {
                        self.copy_type(&body.value_type, location)?
                    };
                    query(self, Visit::Sum, source, body, value_type)
                } else {
                    let value_type = self.copy_type(&body.value_type, location)?;
                    query(self, Visit::Only, source, body, value_type)
                }
            }
        }
    }

    fn accept_seq<'e, 'r>(
        &mut self,
        mut frame: Box<SeqFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match std::mem::replace(&mut frame.stage, SeqStage::Low) {
            SeqStage::Low => {
                if !is_integer(&typed.value_type) {
                    return Err(mismatch(&typed.location));
                }
                let high = frame.high;
                let high_location = frame.location.child(1);
                frame.stage = SeqStage::High {
                    low: Box::new(typed),
                };
                frames.push(Frame::Seq(frame));
                Ok(Step::Descend(Goal::Infer(high, None, high_location)))
            }
            SeqStage::High { low } => {
                if !is_integer(&typed.value_type) {
                    return Err(mismatch(&typed.location));
                }
                let (binder_type, maximum) = seq_binder(
                    self,
                    (self.static_range(&low, &low.location)?, self.static_range(&typed, &typed.location)?),
                    &frame.location,
                )?;
                let slot = self.bind_declared(
                    frame.binder,
                    self.copy_type(&binder_type, &frame.location)?,
                    &frame.location,
                    LocalKind::Bound,
                    Some((&frame.location, 0)),
                )?;
                let body = frame.body;
                let body_location = frame.location.child(2);
                frame.stage = SeqStage::Body {
                    low,
                    high: Box::new(typed),
                    slot,
                    maximum,
                    binder_type: Box::new(binder_type),
                };
                frames.push(Frame::Seq(frame));
                Ok(Step::Descend(Goal::Infer(body, None, body_location)))
            }
            SeqStage::Body {
                low,
                high,
                slot,
                maximum,
                binder_type,
            } => {
                self.unbind(1);
                let location = frame.location.clone();
                let bound = maximum
                    .map(|maximum| super::bound(0, maximum, &location))
                    .transpose()?;
                let value_type = ValueType::collection(
                    CollectionType::new(
                        CollectionKind::Sequence,
                        self.copy_type(&typed.value_type, &location)?,
                        bound,
                    ),
                    self.bounds(),
                    self.storage(),
                )
                .map_err(|stop| self.stopped(&location, &stop))?;
                self.check_declared_type(&value_type, &location)?;
                let binder_annotation =
                    crate::check::exact_ops::Exact::new(self.bounds(), self.storage())
                        .retain(*binder_type)
                        .map_err(|stop| self.stopped(&location, &stop))?;
                Ok(Step::Typed(
                    node(
                        NodeKind::Seq {
                            slot,
                            name: self.slot_name(slot, &location)?,
                            low: self.push(*low),
                            high: self.push(*high),
                            body: self.push(typed),
                        },
                        value_type,
                        &location,
                    )
                    .with_binder_annotation(Some(binder_annotation)),
                ))
            }
        }
    }

    fn accept_contains<'e, 'r>(
        &mut self,
        mut frame: Box<ContainsFrame<'e>>,
        typed: NodeDraft,
        frames: &mut Vec<Frame<'e, 'r>>,
    ) -> Result<Step<'e, 'r>, SemanticCheckRefusal> {
        match frame.collection.take() {
            None => {
                // `contains(m, k)` on a map tests keys only (FSpec FR-144 "Map
                // values"): its probe type is the key type.
                let element = match (&typed.value_type, frame.form) {
                    (ValueType::Map(map_type), ProbeForm::Contains) => {
                        self.copy_type(map_type.key(), &frame.location)?
                    }
                    _ => self.element_type(&typed)?,
                };
                let goal = Goal::Expect(
                    frame.item,
                    Expected::Checked(Want::owned(
                        self.copy_type(&element, &frame.location)?,
                        self,
                        &frame.location,
                    )?),
                    frame.location.child(1),
                );
                frame.collection = Some((typed, element));
                frames.push(Frame::Contains(frame));
                Ok(Step::Descend(goal))
            }
            Some((collection, element)) => match frame.form {
                ProbeForm::Contains => self.contains(collection, typed, element, &frame.location),
                ProbeForm::RemoveOne => {
                    self.remove_one(collection, typed, element, &frame.location)
                }
            }
            .map(Step::Typed),
        }
    }
}

#[cfg(test)]
mod stack_safe_integer_literal_tests;

#[cfg(test)]
mod integer_widens_tests;
