// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-447: the S3 check of a `hybrid` declaration into a
//! [`CheckedHybridModel`] (FSpec FR-193 "Source form and the clock line",
//! "Initial states", "Continuous values and expressions", "Resets").
//!
//! The checked model is the one form the request writer and an in-process
//! hybrid provider read, and the form S4 emits as FSpec FR-481's `hybrid`
//! nodes; none re-reads source. It records each mode's rate of each
//! continuous variable and classifies each variable as a clock or as hybrid
//! dynamics, which is ADR-026 HY-1's line between EN-6 and an external
//! solver.

use filament_exact::{Bounds, Identifier, Rational, Stop, StorageBudget, ValueType};

use super::exact_ops::Exact;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};

use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

use filament_checked::model::temporal::TemporalProfile;

mod callee;
mod cause;
mod claim;
mod model;
mod term;

pub(super) use callee::Callees;
pub use cause::{HybridCause, MalformedReason};
pub(super) use claim::{check_claims, ClaimInputs};
pub use claim::{hybrid_horizon, HorizonOutOfRange, HybridClaimDeclaration};
pub(super) use model::check_models;
pub use model::HybridDeclaration;

/// A mode of a [`CheckedHybridModel`], by its position in
/// [`CheckedHybridModel::modes`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModeIndex(usize);

impl ModeIndex {
    /// The mode at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in [`CheckedHybridModel::modes`].
    pub fn get(self) -> usize {
        self.0
    }
}

/// A continuous variable of a [`CheckedHybridModel`], by its position in
/// [`CheckedHybridModel::variables`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct VariableIndex(usize);

impl VariableIndex {
    /// The variable at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in [`CheckedHybridModel::variables`].
    pub fn get(self) -> usize {
        self.0
    }
}

/// A transition of a [`CheckedMode`], by its position in
/// [`CheckedMode::transitions`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TransitionIndex(usize);

impl TransitionIndex {
    /// The transition at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in [`CheckedMode::transitions`].
    pub fn get(self) -> usize {
        self.0
    }
}

/// A hybrid model of the package, by its position in
/// `SourceCheckedGraph::hybrid_models`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct HybridModelIndex(usize);

impl HybridModelIndex {
    /// The model at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in `SourceCheckedGraph::hybrid_models`.
    pub fn get(self) -> usize {
        self.0
    }
}

/// A pure function a term calls, by its position in the package's function
/// list (FR-062). S4 emits the call as an application of that function's
/// node.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CheckedFunctionRef(usize);

impl CheckedFunctionRef {
    /// The function at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in the package's function list.
    pub fn get(self) -> usize {
        self.0
    }
}

/// A capture of a hybrid claim, by its position in the claim's captures.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CaptureIndex(usize);

impl CaptureIndex {
    /// The capture at position `index`.
    pub fn new(index: usize) -> Self {
        Self(index)
    }

    /// The position in the claim's captures.
    pub fn get(self) -> usize {
        self.0
    }
}

/// One checked `hybrid` declaration (FR-447 "Outputs").
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedHybridModel {
    /// The declared name.
    pub name: Identifier,
    /// The continuous variables, in order of first appearance as an
    /// equation's left side.
    pub variables: Vec<ContinuousVariable>,
    /// The initial entries, in source order;
    /// `[InitialEntry { mode: 0, condition: Boolean(true) }]` when the
    /// declaration writes no `initial` clause.
    pub initial: Vec<InitialEntry>,
    /// The modes, in declared order.
    pub modes: Vec<CheckedMode>,
}

/// One initial entry, `mode M when { c };`.
#[derive(Debug, Eq, PartialEq)]
pub struct InitialEntry {
    /// The mode the entry names.
    pub mode: ModeIndex,
    /// The Boolean condition over the continuous variables.
    pub condition: HybridTerm,
}

/// One continuous variable and its class.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContinuousVariable {
    /// The variable's name.
    pub name: Identifier,
    /// Its class (ADR-026 HY-1).
    pub class: VariableClass,
}

/// Whether a continuous variable is a clock or hybrid dynamics.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum VariableClass {
    /// The rate is the numeric literal `1` in every mode.
    Clock,
    /// Any other variable.
    Hybrid,
}

/// One checked mode.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedMode {
    /// The mode's name.
    pub name: Identifier,
    /// The Boolean invariant.
    pub invariant: HybridTerm,
    /// `rates[i]` is the rate of `variables[i]` in this mode.
    pub rates: Vec<HybridTerm>,
    /// The transitions, in declared order.
    pub transitions: Vec<CheckedTransition>,
}

/// One checked transition.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedTransition {
    /// The mode the transition jumps to.
    pub target: ModeIndex,
    /// The Boolean guard.
    pub guard: HybridTerm,
    /// The reset's conjuncts, in declared order; empty for `reset { true }`.
    pub resets: Vec<ResetConstraint>,
}

/// One reset conjunct `x ~ e`: the post-jump `x` against `e` over the
/// pre-jump state.
#[derive(Debug, Eq, PartialEq)]
pub struct ResetConstraint {
    /// The variable whose post-jump value the conjunct constrains.
    pub variable: VariableIndex,
    /// The relation `~`.
    pub relation: CompareOp,
    /// The right side, read over the pre-jump state.
    pub value: HybridTerm,
}

/// A comparison operator.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompareOp {
    /// `=`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>=`.
    Ge,
    /// `>`.
    Gt,
}

/// An arithmetic operator over the reals.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ArithmeticOp {
    /// `+`.
    Add,
    /// `-`.
    Sub,
    /// `*`.
    Mul,
    /// `/`.
    Div,
}

/// A binary Boolean connective.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LogicOp {
    /// `and`.
    And,
    /// `or`.
    Or,
    /// `implies`.
    Implies,
}

/// A checked expression of a hybrid declaration or claim, over the reals and
/// Booleans. S3 folds no constant and expands no call.
#[derive(Eq)]
pub enum HybridTerm {
    /// A continuous variable at the current position; in a reset, its
    /// pre-jump value.
    Variable(VariableIndex),
    /// `q.x` of an `on each (q: D)` activation: the value of `x` at the
    /// activation position.
    ActivationVariable(VariableIndex),
    /// A capture's value, read throughout its obligation.
    Capture(CaptureIndex),
    /// A numeric constant, exact.
    Constant(Rational),
    /// `true` or `false`.
    Boolean(bool),
    /// Unary `-`.
    Negate(Box<HybridTerm>),
    /// `+`, `-`, `*` or `/`.
    Arithmetic(ArithmeticOp, Box<HybridTerm>, Box<HybridTerm>),
    /// `=`, `!=`, `<`, `<=`, `>=` or `>`.
    Compare(CompareOp, Box<HybridTerm>, Box<HybridTerm>),
    /// `not`.
    Not(Box<HybridTerm>),
    /// `and`, `or` or `implies`.
    Logic(LogicOp, Box<HybridTerm>, Box<HybridTerm>),
    /// `if c then a else b`.
    Conditional(Box<HybridTerm>, Box<HybridTerm>, Box<HybridTerm>),
    /// A call of a pure function whose parameters and result are `Boolean`
    /// or numeric, arguments in order. S3 expands no call.
    Call(CheckedFunctionRef, Vec<HybridTerm>),
}

impl Drop for HybridTerm {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        filament_walk::drop_children(self, Self::take_children);
    }
}

impl HybridTerm {
    /// Move the terms nested directly under `self` onto `out`, leaving a
    /// constant in their place (the iterative drop of FR-356-AC-8).
    #[implements("FR-356-AC-8")]
    fn take_children(&mut self, out: &mut Vec<Self>) {
        let mut take = |child: &mut Box<Self>| {
            out.push(core::mem::replace(&mut **child, Self::Boolean(false)))
        };
        match self {
            Self::Variable(_)
            | Self::ActivationVariable(_)
            | Self::Capture(_)
            | Self::Constant(_)
            | Self::Boolean(_) => {}
            Self::Negate(a) | Self::Not(a) => take(a),
            Self::Arithmetic(_, a, b) | Self::Compare(_, a, b) | Self::Logic(_, a, b) => {
                take(a);
                take(b);
            }
            Self::Conditional(a, b, c) => {
                take(a);
                take(b);
                take(c);
            }
            Self::Call(_, arguments) => out.append(arguments),
        }
    }
}

/// One checked hybrid claim: a `temporal` clause whose `over` parameter is
/// typed by a `hybrid` declaration (FR-447 "Hybrid claims").
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedHybridClaim {
    /// The model the `over` parameter's type names.
    pub model: HybridModelIndex,
    /// The temporal profile the claim's `using` alias selects.
    pub profile: TemporalProfile,
    /// The `over` parameter's name.
    pub over: Identifier,
    /// The clock the claim is stepped by.
    pub clock: HybridClock,
    /// The activation.
    pub activation: HybridActivation,
    /// The captures, in source order.
    pub captures: Vec<HybridCapture>,
    /// The fairness constraints, in source order of first occurrence.
    pub fairness: Vec<HybridFairness>,
    /// The formula.
    pub formula: HybridFormula,
    /// The reach of the formula; `None` for an unbounded claim.
    pub horizon: Option<HybridHorizon>,
}

/// The clock a hybrid claim is bound to (FSpec FR-252).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum HybridClock {
    /// `model-time`: positions are instants, intervals count seconds.
    ModelTime,
    /// `model-steps`: positions are the start state and each jump's state,
    /// intervals count positions.
    ModelSteps,
}

/// A hybrid claim's activation.
#[derive(Debug, Eq, PartialEq)]
pub enum HybridActivation {
    /// `on origin`: one obligation, at the first position.
    Origin,
    /// `on each (q: D) [when (g)]`: one obligation at every position, or at
    /// every position where the guard holds.
    Each {
        /// The `on each` parameter's name.
        parameter: Identifier,
        /// The guard, when written.
        guard: Option<HybridTerm>,
    },
}

/// One checked capture, `capture n: T = e;`.
#[derive(Debug, Eq, PartialEq)]
pub struct HybridCapture {
    /// The capture's name.
    pub name: Identifier,
    /// Its declared type: `Boolean` or numeric.
    pub ty: ValueType,
    /// The initializer, evaluated once at the activation position.
    pub value: HybridTerm,
}

/// One checked fairness constraint over hybrid transitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HybridFairness {
    /// Weak or strong.
    pub kind: FairnessKind,
    /// One constraint over the named transitions, or one per transition.
    pub granularity: FairnessGranularity,
    /// The target after `::` when the source writes `fair S::T`; absent for
    /// `fair S`, even if all of S's transitions have the same target.
    pub named_target: Option<ModeIndex>,
    /// The named transitions, in source order.
    pub transitions: Vec<(ModeIndex, TransitionIndex)>,
}

/// The reach of a claim's formula (FR-447 "Horizon").
#[derive(Debug, Eq, PartialEq)]
pub enum HybridHorizon {
    /// Seconds after the activation position, under `model-time`.
    Seconds(Rational),
    /// Positions after the activation position, under `model-steps`.
    Positions(u64),
}

/// A hybrid claim's formula.
#[derive(Eq)]
pub enum HybridFormula {
    /// `holds(e)`, and `true` and `false`.
    Holds(HybridTerm),
    /// `not`.
    Not(Box<HybridFormula>),
    /// `and`, `or` or `implies`.
    Logic(LogicOp, Box<HybridFormula>, Box<HybridFormula>),
    /// `always`.
    Always(Option<HybridInterval>, Box<HybridFormula>),
    /// `eventually`.
    Eventually(Option<HybridInterval>, Box<HybridFormula>),
    /// `until`.
    Until(
        Option<HybridInterval>,
        Box<HybridFormula>,
        Box<HybridFormula>,
    ),
    /// `release`.
    Release(
        Option<HybridInterval>,
        Box<HybridFormula>,
        Box<HybridFormula>,
    ),
    /// `historically`.
    Historically(Option<HybridInterval>, Box<HybridFormula>),
    /// `once`.
    Once(Option<HybridInterval>, Box<HybridFormula>),
    /// `since`.
    Since(
        Option<HybridInterval>,
        Box<HybridFormula>,
        Box<HybridFormula>,
    ),
    /// `triggered`.
    Triggered(
        Option<HybridInterval>,
        Box<HybridFormula>,
        Box<HybridFormula>,
    ),
}

impl Drop for HybridFormula {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        filament_walk::drop_children(self, Self::take_children);
    }
}

impl HybridFormula {
    /// Move the formulas nested directly under `self` onto `out`, leaving
    /// an atom in their place (the iterative drop of FR-356-AC-8). A term
    /// under `Holds` drops through its own iterative drop.
    #[implements("FR-356-AC-8")]
    fn take_children(&mut self, out: &mut Vec<Self>) {
        let mut take = |child: &mut Box<Self>| {
            out.push(core::mem::replace(
                &mut **child,
                Self::Holds(HybridTerm::Boolean(false)),
            ))
        };
        match self {
            Self::Holds(_) => {}
            Self::Not(a)
            | Self::Always(_, a)
            | Self::Eventually(_, a)
            | Self::Historically(_, a)
            | Self::Once(_, a) => take(a),
            Self::Logic(_, a, b)
            | Self::Until(_, a, b)
            | Self::Release(_, a, b)
            | Self::Since(_, a, b)
            | Self::Triggered(_, a, b) => {
                take(a);
                take(b);
            }
        }
    }
}

impl HybridTerm {
    /// A copy of this term under `bounds` and `storage`, from a heap stack,
    /// so a term nested any deep costs no native stack.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of copying a constant.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        fold(
            &mut CopyTerm {
                exact: Exact::new(bounds, storage),
                term: core::marker::PhantomData,
            },
            self,
        )
    }
}

/// [`HybridTerm::checked_copy`]'s walk: a leaf copies, an operator rebuilds
/// from its copied operands, which `exit` takes in the order `enter` named
/// them.
struct CopyTerm<'a, 'x> {
    exact: Exact<'x>,
    term: core::marker::PhantomData<&'a ()>,
}

impl HybridTerm {
    /// The terms nested directly under `self`, in order.
    fn operands(&self) -> Vec<&Self> {
        match self {
            Self::Variable(_)
            | Self::ActivationVariable(_)
            | Self::Capture(_)
            | Self::Constant(_)
            | Self::Boolean(_) => Vec::new(),
            Self::Negate(a) | Self::Not(a) => vec![&**a],
            Self::Arithmetic(_, a, b) | Self::Compare(_, a, b) | Self::Logic(_, a, b) => {
                vec![&**a, &**b]
            }
            Self::Conditional(a, b, c) => vec![&**a, &**b, &**c],
            Self::Call(_, arguments) => arguments.iter().collect(),
        }
    }
}

impl<'a> Fold for CopyTerm<'a, '_> {
    type Node = &'a HybridTerm;
    type Frame = &'a HybridTerm;
    type Out = HybridTerm;
    type Err = Stop;

    fn enter(
        &mut self,
        node: &'a HybridTerm,
        kids: &mut Kids<'_, '_, &'a HybridTerm>,
    ) -> Result<Entered<&'a HybridTerm, HybridTerm>, Self::Err> {
        Ok(match node {
            HybridTerm::Variable(index) => Entered::Done(HybridTerm::Variable(*index)),
            HybridTerm::ActivationVariable(index) => {
                Entered::Done(HybridTerm::ActivationVariable(*index))
            }
            HybridTerm::Capture(index) => Entered::Done(HybridTerm::Capture(*index)),
            HybridTerm::Constant(value) => {
                Entered::Done(HybridTerm::Constant(self.exact.copy_rational(value)?))
            }
            HybridTerm::Boolean(value) => Entered::Done(HybridTerm::Boolean(*value)),
            _ => {
                kids.extend(node.operands());
                Entered::Open(node)
            }
        })
    }

    #[implements("FR-356-AC-11")]
    fn exit(
        &mut self,
        node: &'a HybridTerm,
        kids: &mut [HybridTerm],
    ) -> Result<HybridTerm, Self::Err> {
        let mut next = kids
            .iter_mut()
            .map(|kid| core::mem::replace(kid, HybridTerm::Boolean(false)));
        let mut operand = || Box::new(next.next().expect("an operator copies each operand"));
        Ok(match node {
            HybridTerm::Negate(_) => HybridTerm::Negate(operand()),
            HybridTerm::Not(_) => HybridTerm::Not(operand()),
            HybridTerm::Arithmetic(op, ..) => HybridTerm::Arithmetic(*op, operand(), operand()),
            HybridTerm::Compare(op, ..) => HybridTerm::Compare(*op, operand(), operand()),
            HybridTerm::Logic(op, ..) => HybridTerm::Logic(*op, operand(), operand()),
            HybridTerm::Conditional(..) => HybridTerm::Conditional(operand(), operand(), operand()),
            HybridTerm::Call(function, _) => HybridTerm::Call(*function, next.collect()),
            HybridTerm::Variable(_)
            | HybridTerm::ActivationVariable(_)
            | HybridTerm::Capture(_)
            | HybridTerm::Constant(_)
            | HybridTerm::Boolean(_) => unreachable!("a leaf is copied in `enter`"),
        })
    }
}

/// A node of the derived-form walks of a hybrid term or formula.
#[derive(Clone, Copy)]
enum Shown<'a> {
    Term(&'a HybridTerm),
    Formula(&'a HybridFormula),
}

impl PartialEq for HybridTerm {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        hybrid_equal(Shown::Term(self), Shown::Term(other))
    }
}

impl PartialEq for HybridFormula {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        hybrid_equal(Shown::Formula(self), Shown::Formula(other))
    }
}

/// Compare formula and term children in one ordered walk, including Holds.
#[implements("FR-356-AC-14")]
fn hybrid_equal(left: Shown<'_>, right: Shown<'_>) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        match (left, right) {
            (Shown::Term(left), Shown::Term(right)) => {
                use HybridTerm as T;
                let mut pair = |left, right| pending.push((Shown::Term(left), Shown::Term(right)));
                match (left, right) {
                    (T::Variable(left), T::Variable(right))
                    | (T::ActivationVariable(left), T::ActivationVariable(right))
                        if left == right => {}
                    (T::Capture(left), T::Capture(right)) if left == right => {}
                    (T::Constant(left), T::Constant(right)) if left == right => {}
                    (T::Boolean(left), T::Boolean(right)) if left == right => {}
                    (T::Negate(left), T::Negate(right)) | (T::Not(left), T::Not(right)) => {
                        pair(left, right)
                    }
                    (
                        T::Arithmetic(left_op, left_a, left_b),
                        T::Arithmetic(right_op, right_a, right_b),
                    ) if left_op == right_op => {
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    (
                        T::Compare(left_op, left_a, left_b),
                        T::Compare(right_op, right_a, right_b),
                    ) if left_op == right_op => {
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    (T::Logic(left_op, left_a, left_b), T::Logic(right_op, right_a, right_b))
                        if left_op == right_op =>
                    {
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    (
                        T::Conditional(left_a, left_b, left_c),
                        T::Conditional(right_a, right_b, right_c),
                    ) => {
                        pair(left_c, right_c);
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    (T::Call(left_function, left), T::Call(right_function, right))
                        if left_function == right_function && left.len() == right.len() =>
                    {
                        for (left, right) in left.iter().zip(right).rev() {
                            pair(left, right);
                        }
                    }
                    _ => return false,
                }
            }
            (Shown::Formula(left), Shown::Formula(right)) => {
                use HybridFormula as F;
                let mut pair =
                    |left, right| pending.push((Shown::Formula(left), Shown::Formula(right)));
                match (left, right) {
                    (F::Holds(left), F::Holds(right)) => {
                        pending.push((Shown::Term(left), Shown::Term(right)))
                    }
                    (F::Not(left), F::Not(right)) => pair(left, right),
                    (F::Logic(left_op, left_a, left_b), F::Logic(right_op, right_a, right_b))
                        if left_op == right_op =>
                    {
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    (F::Always(left_i, left), F::Always(right_i, right))
                    | (F::Eventually(left_i, left), F::Eventually(right_i, right))
                    | (F::Historically(left_i, left), F::Historically(right_i, right))
                    | (F::Once(left_i, left), F::Once(right_i, right))
                        if left_i == right_i =>
                    {
                        pair(left, right)
                    }
                    (F::Until(left_i, left_a, left_b), F::Until(right_i, right_a, right_b))
                    | (F::Release(left_i, left_a, left_b), F::Release(right_i, right_a, right_b))
                    | (F::Since(left_i, left_a, left_b), F::Since(right_i, right_a, right_b))
                    | (
                        F::Triggered(left_i, left_a, left_b),
                        F::Triggered(right_i, right_a, right_b),
                    ) if left_i == right_i => {
                        pair(left_b, right_b);
                        pair(left_a, right_a);
                    }
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    true
}

#[cfg(test)]
mod owned_equality_tests;

impl core::fmt::Debug for HybridTerm {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        debug_tree(f, Shown::Term(self), describe)
    }
}

impl core::fmt::Debug for HybridFormula {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        debug_tree(f, Shown::Formula(self), describe)
    }
}

/// One node of a hybrid term or formula as its derived `Debug` writes it.
fn describe(node: Shown<'_>) -> DebugNode<'_, Shown<'_>> {
    use DebugField::{Nodes, Value};
    match node {
        Shown::Term(term_node) => match term_node {
            HybridTerm::Variable(index) => DebugNode::tuple("Variable", [Value(index)]),
            HybridTerm::ActivationVariable(index) => {
                DebugNode::tuple("ActivationVariable", [Value(index)])
            }
            HybridTerm::Capture(index) => DebugNode::tuple("Capture", [Value(index)]),
            HybridTerm::Constant(value) => DebugNode::tuple("Constant", [Value(value)]),
            HybridTerm::Boolean(value) => DebugNode::tuple("Boolean", [Value(value)]),
            HybridTerm::Negate(a) => DebugNode::tuple("Negate", [term(a)]),
            HybridTerm::Arithmetic(op, a, b) => {
                DebugNode::tuple("Arithmetic", [Value(op), term(a), term(b)])
            }
            HybridTerm::Compare(op, a, b) => {
                DebugNode::tuple("Compare", [Value(op), term(a), term(b)])
            }
            HybridTerm::Not(a) => DebugNode::tuple("Not", [term(a)]),
            HybridTerm::Logic(op, a, b) => DebugNode::tuple("Logic", [Value(op), term(a), term(b)]),
            HybridTerm::Conditional(a, b, c) => {
                DebugNode::tuple("Conditional", [term(a), term(b), term(c)])
            }
            HybridTerm::Call(function, arguments) => DebugNode::tuple(
                "Call",
                [
                    Value(function),
                    Nodes(arguments.iter().map(Shown::Term).collect()),
                ],
            ),
        },
        Shown::Formula(formula_node) => match formula_node {
            HybridFormula::Holds(term_node) => DebugNode::tuple("Holds", [term(term_node)]),
            HybridFormula::Not(a) => DebugNode::tuple("Not", [formula(a)]),
            HybridFormula::Logic(op, a, b) => {
                DebugNode::tuple("Logic", [Value(op), formula(a), formula(b)])
            }
            HybridFormula::Always(i, a) => DebugNode::tuple("Always", [interval(i), formula(a)]),
            HybridFormula::Eventually(i, a) => {
                DebugNode::tuple("Eventually", [interval(i), formula(a)])
            }
            HybridFormula::Until(i, a, b) => {
                DebugNode::tuple("Until", [interval(i), formula(a), formula(b)])
            }
            HybridFormula::Release(i, a, b) => {
                DebugNode::tuple("Release", [interval(i), formula(a), formula(b)])
            }
            HybridFormula::Historically(i, a) => {
                DebugNode::tuple("Historically", [interval(i), formula(a)])
            }
            HybridFormula::Once(i, a) => DebugNode::tuple("Once", [interval(i), formula(a)]),
            HybridFormula::Since(i, a, b) => {
                DebugNode::tuple("Since", [interval(i), formula(a), formula(b)])
            }
            HybridFormula::Triggered(i, a, b) => {
                DebugNode::tuple("Triggered", [interval(i), formula(a), formula(b)])
            }
        },
    }
}

impl HybridFormula {
    /// A copy of this formula under `bounds` and `storage`, from a heap
    /// stack, so a formula nested any deep costs no native stack. A term
    /// under `Holds` copies through its own walk.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of copying a constant or an interval bound.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        fold(
            &mut CopyFormula {
                exact: Exact::new(bounds, storage),
                formula: core::marker::PhantomData,
            },
            self,
        )
    }
}

/// [`HybridFormula::checked_copy`]'s walk.
struct CopyFormula<'a, 'x> {
    exact: Exact<'x>,
    formula: core::marker::PhantomData<&'a ()>,
}

impl CopyFormula<'_, '_> {
    fn interval(&self, interval: &Option<HybridInterval>) -> Result<Option<HybridInterval>, Stop> {
        interval
            .as_ref()
            .map(|interval| interval.checked_copy(self.exact.bounds(), self.exact.storage()))
            .transpose()
    }
}

impl<'a> Fold for CopyFormula<'a, '_> {
    type Node = &'a HybridFormula;
    type Frame = &'a HybridFormula;
    type Out = HybridFormula;
    type Err = Stop;

    fn enter(
        &mut self,
        node: &'a HybridFormula,
        kids: &mut Kids<'_, '_, &'a HybridFormula>,
    ) -> Result<Entered<&'a HybridFormula, HybridFormula>, Self::Err> {
        Ok(match node {
            HybridFormula::Holds(term) => Entered::Done(HybridFormula::Holds(
                term.checked_copy(self.exact.bounds(), self.exact.storage())?,
            )),
            HybridFormula::Not(a)
            | HybridFormula::Always(_, a)
            | HybridFormula::Eventually(_, a)
            | HybridFormula::Historically(_, a)
            | HybridFormula::Once(_, a) => {
                kids.push(&**a);
                Entered::Open(node)
            }
            HybridFormula::Logic(_, a, b)
            | HybridFormula::Until(_, a, b)
            | HybridFormula::Release(_, a, b)
            | HybridFormula::Since(_, a, b)
            | HybridFormula::Triggered(_, a, b) => {
                kids.push(&**a);
                kids.push(&**b);
                Entered::Open(node)
            }
        })
    }

    fn exit(
        &mut self,
        node: &'a HybridFormula,
        kids: &mut [HybridFormula],
    ) -> Result<HybridFormula, Self::Err> {
        let mut next = kids
            .iter_mut()
            .map(|kid| core::mem::replace(kid, HybridFormula::Holds(HybridTerm::Boolean(false))));
        let mut operand = || Box::new(next.next().expect("an operator copies each operand"));
        Ok(match node {
            HybridFormula::Not(_) => HybridFormula::Not(operand()),
            HybridFormula::Logic(op, ..) => HybridFormula::Logic(*op, operand(), operand()),
            HybridFormula::Always(i, _) => HybridFormula::Always(self.interval(i)?, operand()),
            HybridFormula::Eventually(i, _) => {
                HybridFormula::Eventually(self.interval(i)?, operand())
            }
            HybridFormula::Until(i, ..) => {
                HybridFormula::Until(self.interval(i)?, operand(), operand())
            }
            HybridFormula::Release(i, ..) => {
                HybridFormula::Release(self.interval(i)?, operand(), operand())
            }
            HybridFormula::Historically(i, _) => {
                HybridFormula::Historically(self.interval(i)?, operand())
            }
            HybridFormula::Once(i, _) => HybridFormula::Once(self.interval(i)?, operand()),
            HybridFormula::Since(i, ..) => {
                HybridFormula::Since(self.interval(i)?, operand(), operand())
            }
            HybridFormula::Triggered(i, ..) => {
                HybridFormula::Triggered(self.interval(i)?, operand(), operand())
            }
            HybridFormula::Holds(_) => unreachable!("a `Holds` is copied in `enter`"),
        })
    }
}

fn term<'a>(child: &'a HybridTerm) -> DebugField<'a, Shown<'a>> {
    DebugField::Node(Shown::Term(child))
}

fn formula<'a>(child: &'a HybridFormula) -> DebugField<'a, Shown<'a>> {
    DebugField::Node(Shown::Formula(child))
}

fn interval(interval: &Option<HybridInterval>) -> DebugField<'_, Shown<'_>> {
    DebugField::Value(interval)
}

/// An operator's interval: seconds under `model-time`, positions under
/// `model-steps`, every bound an exact rational.
#[derive(Eq)]
pub struct HybridInterval {
    /// The lower bound.
    pub lower: Rational,
    /// Whether the lower end is open.
    pub lower_open: bool,
    /// The upper bound; `None` for `*`.
    pub upper: Option<Rational>,
    /// Whether the upper end is open.
    pub upper_open: bool,
    /// Where the interval was written, when it was read from source.
    pub source: Option<IntervalSource>,
}

impl HybridInterval {
    /// A copy of this interval, its bounds copied under `bounds` and
    /// `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of copying a bound.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let exact = Exact::new(bounds, storage);
        Ok(Self {
            lower: exact.copy_rational(&self.lower)?,
            lower_open: self.lower_open,
            upper: self
                .upper
                .as_ref()
                .map(|upper| exact.copy_rational(upper))
                .transpose()?,
            upper_open: self.upper_open,
            source: self.source,
        })
    }
}

impl CheckedHybridModel {
    /// A copy of this model, its terms copied under `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of copying a term.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let term = |term: &HybridTerm| term.checked_copy(bounds, storage);
        Ok(Self {
            name: self.name.clone(),
            variables: self.variables.clone(),
            initial: self
                .initial
                .iter()
                .map(|entry| {
                    Ok(InitialEntry {
                        mode: entry.mode,
                        condition: term(&entry.condition)?,
                    })
                })
                .collect::<Result<_, Stop>>()?,
            modes: self
                .modes
                .iter()
                .map(|mode| {
                    Ok(CheckedMode {
                        name: mode.name.clone(),
                        invariant: term(&mode.invariant)?,
                        rates: mode.rates.iter().map(term).collect::<Result<_, _>>()?,
                        transitions: mode
                            .transitions
                            .iter()
                            .map(|transition| {
                                Ok(CheckedTransition {
                                    target: transition.target,
                                    guard: term(&transition.guard)?,
                                    resets: transition
                                        .resets
                                        .iter()
                                        .map(|reset| {
                                            Ok(ResetConstraint {
                                                variable: reset.variable,
                                                relation: reset.relation,
                                                value: term(&reset.value)?,
                                            })
                                        })
                                        .collect::<Result<_, Stop>>()?,
                                })
                            })
                            .collect::<Result<_, Stop>>()?,
                    })
                })
                .collect::<Result<_, Stop>>()?,
        })
    }
}

impl CheckedHybridClaim {
    /// A copy of this claim, its terms, types and bounds copied under
    /// `bounds` and `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] of copying a part.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let exact = Exact::new(bounds, storage);
        Ok(Self {
            model: self.model,
            profile: self.profile,
            over: self.over.clone(),
            clock: self.clock,
            activation: match &self.activation {
                HybridActivation::Origin => HybridActivation::Origin,
                HybridActivation::Each { parameter, guard } => HybridActivation::Each {
                    parameter: parameter.clone(),
                    guard: guard
                        .as_ref()
                        .map(|guard| guard.checked_copy(bounds, storage))
                        .transpose()?,
                },
            },
            captures: self
                .captures
                .iter()
                .map(|capture| {
                    Ok(HybridCapture {
                        name: capture.name.clone(),
                        ty: capture.ty.checked_copy(bounds, storage)?,
                        value: capture.value.checked_copy(bounds, storage)?,
                    })
                })
                .collect::<Result<_, Stop>>()?,
            fairness: self.fairness.clone(),
            formula: self.formula.checked_copy(bounds, storage)?,
            horizon: match &self.horizon {
                None => None,
                Some(HybridHorizon::Seconds(seconds)) => {
                    Some(HybridHorizon::Seconds(exact.copy_rational(seconds)?))
                }
                Some(HybridHorizon::Positions(positions)) => {
                    Some(HybridHorizon::Positions(*positions))
                }
            },
        })
    }
}

impl PartialEq for HybridInterval {
    // The source ordinal is provenance, never part of the interval's value.
    fn eq(&self, other: &Self) -> bool {
        self.lower == other.lower
            && self.lower_open == other.lower_open
            && self.upper == other.upper
            && self.upper_open == other.upper_open
    }
}

impl std::fmt::Debug for HybridInterval {
    // The source ordinal is provenance and is not part of the interval's
    // shown form, which formula equality compares.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HybridInterval")
            .field("lower", &self.lower)
            .field("lower_open", &self.lower_open)
            .field("upper", &self.upper)
            .field("upper_open", &self.upper_open)
            .finish()
    }
}

/// The source-arena ordinal of the operator that wrote an interval (FSpec
/// FR-322 "Authored temporal interval members"); provenance, not value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IntervalSource {
    /// The operator's index in the claim's source formula arena.
    pub ordinal: usize,
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;
