// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-186: a `probabilistic` claim resolved, typed and recorded.
//!
//! A claim that passes the form checks of [`super`] (thresholds, confidence
//! parameters, a quantile over a fraction) is resolved against the unit: its
//! subject is a `model` alias, its profile a temporal profile, its scheduler
//! a workload of the subject's model or `every scheduler` with a fairness
//! set, its `over` parameter a resolved type. Its event or measure is then
//! typed: each state predicate is a Boolean clause over the `over` parameter,
//! checked as an invariant body is; a temporal event is built and bounded as
//! a bounded-profile `temporal` clause is (FR-326); a reward names a reward
//! of the subject's model; a threshold has the type of the measure it bounds,
//! and a threshold in another unit of the reward's dimension converts exactly
//! (FSpec FR-142).
//!
//! The result is a [`CheckedProbabilisticClaim`] with its normal form
//! (ADR-024 PM-8, PF-10): the normal-form bytes of everything the claim
//! asserts and nothing of how a run meets it, from which S4 and CG derive the
//! ADR-013 O-09 obligation identity. It is not that identity. FR-125's model subject is
//! a request input; this check names it by the `model` alias and the domain
//! package the alias selects.
//!
//! The four forms FR-186 lists are typed, and the two forms only exact
//! evidence decides (FR-195): an unbounded `eventually`, `until` or `always`
//! event under the infinite-trace profile, and an `expected accumulate ...
//! until` claim. Timed elapsed measures are admitted for timed statistical
//! sampling; unsupported time windows and activation forms remain refused.

use crate::check::Edge;
use filament_checked::model::probabilistic::Confidence;
use filament_checked::model::probabilistic::Weighting;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    DecimalType, EffectiveId, Identifier, IllTypedCause, Integer, IntegerInterval, Meter, NodeKey,
    Quantity, Rational, RationalDomain, RoundingMode, UnitId, Value, ValueType,
};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::quantity::{
    convert_quantity, ConvertedValue, QuantityTarget, QuantityUnit, UnitQuantity,
};
use filament_semantic_value::selection::DefinitionRef;
use filament_semantic_value::temporal::{StateClauseKind, TemporalNodeId, TemporalOperator};
use filament_walk::drop_children;
use fsl_forms::{
    ActivationForm, BoundOp, ClauseKind, EventForm, ExactValueForm, ExactValueKind,
    ExpectedQuantity, ExprNode, ExpressionForm, FractionForm, HorizonForm, MeasureForm,
    MeasureWindowForm, ProbabilisticBody, ProbabilisticForm, SchedulerForm, TemporalFormulaForm,
    TemporalNodeForm, TemporalOperatorForm, WeightingForm,
};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::super::check::{bind_parameters, NamedScope, Scope, StateContext, Typer};
use super::super::facts::Definedness;
use super::super::hyper_clause::{encode_event, encode_predicate, node_bytes};
use super::super::observation::observations_of;
use super::super::profile::CLAUSE_PROFILE_AUTHORITY;
use super::super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal, TemporalCause};
use filament_checked::model::state_graph::StatePredicate;
use super::super::temporal_clause::{
    build_formula, checked_constraint, checked_operators, horizon, HorizonFault, IntervalReading,
};
use filament_checked::model::temporal::{CheckedFormula, FormulaNode};
use super::super::timed_model::{claim_clock_parts, ClaimClockInput, ClaimPartDraft};
use super::model::{literal, site_location, Pass, Site};
use super::{exact, exact_refusal, refusal, ProbabilisticCause, TimeTypeMismatchReason};
use crate::family::CheckContext;
use crate::family::{ClaimEvidence, ClaimExtent, Requirements};
use filament_checked::model::capability::Capability;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::observation::Observation;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

/// A slot no local carries: a predicate has no `self`.
const NO_SLOT: usize = usize::MAX;

mod owned_operations;
#[cfg(test)]
mod package_formula_tests;

/// The model a claim is over: the `model` alias it names, and the domain
/// package the alias selects (FR-125). The subject is part of every claim's
/// normal form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelSubjectRef {
    /// The `model` alias, as written.
    pub alias: String,
    /// The domain package the alias selects.
    pub package: DomainPackageRef,
}

impl ModelSubjectRef {
    /// Whether the operation of `model` with the declaration key `key` is an
    /// operation of this subject's model: the subject's alias on the subject's
    /// package. Two units may bind one
    /// alias to two packages (FR-480 "Selections and imports"), so the alias
    /// alone does not name the model.
    #[implements("FR-480-AC-20")]
    pub fn owns_operation(&self, model: &str, key: &DeclarationKey) -> bool {
        self.owns(model, &key.package)
    }

    /// Whether `workload` is declared on this subject's model.
    #[implements("FR-480-AC-20")]
    pub fn owns_workload(&self, workload: &super::model::Workload) -> bool {
        self.owns(workload.model(), workload.package())
    }

    /// Whether the model `alias` on the package `package` is this subject's
    /// model, for a record that carries the two as its own parts.
    #[implements("FR-480-AC-20")]
    pub fn owns(&self, alias: &str, package: &str) -> bool {
        alias == self.alias && package == self.package.identity
    }
}

/// The scheduler a claim is stated under (ADR-024 PM-8).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProbScheduler {
    /// `under W`: the workload, by its package-wide name. A workload has no
    /// checked node to identify it by (FR-185 "Package emission"), so the
    /// name stands for it.
    Workload(String),
    /// `under every scheduler`; the claim's fairness set is
    /// [`CheckedProbabilisticClaim::fairness`].
    Every,
}

/// A claim's checked scheduler, its fairness set and the declaring type of each
/// fairness operation.
type SchedulerCheck = (
    ProbScheduler,
    Vec<FairnessConstraint>,
    Vec<Option<DeclarationKey>>,
);

/// A probability or measure bound, `>= c` or `<= c`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Bound {
    /// `>= c`.
    AtLeast(Rational),
    /// `<= c`.
    AtMost(Rational),
}

impl Bound {
    fn new(op: BoundOp, value: Rational) -> Self {
        match op {
            BoundOp::AtLeast => Self::AtLeast(value),
            BoundOp::AtMost => Self::AtMost(value),
        }
    }

    fn bytes(&self) -> Vec<u8> {
        let (tag, value): (&[u8], _) = match self {
            Self::AtLeast(value) => (b"at-least", value),
            Self::AtMost(value) => (b"at-most", value),
        };
        node_bytes(tag, &[rational_bytes(value)])
    }
}

/// A Boolean state predicate of a claim, typed over the claim's `over`
/// parameter as an invariant body is (FR-104).
pub struct CheckedPredicate {
    body: PredicateBody,
    slots: usize,
    /// The name each evaluation slot was bound under.
    slot_names: Vec<String>,
    /// The predicate's normal form (FR-174), which the claim's normal form
    /// binds.
    normal_form: Option<Vec<u8>>,
    /// The convex parts of a predicate that reads a clock of the `over`
    /// object (FSpec FR-420 "Windows on an idle tail"), `None` for one that
    /// reads the discrete state only.
    clock: Option<Vec<ClaimClockPart>>,
}

/// One convex part of a claim predicate that reads a clock (FR-230 "Clock
/// constraints and guards"): a data predicate over the claim's `over`
/// parameter, `None` for `true`, and a conjunction of atomic clock
/// constraints over the `over` object's clocks. The predicate holds at a
/// timed state where some part's data holds and its constraints hold at the
/// state's clocks.
pub struct ClaimClockPart {
    data: Option<Box<CheckedPredicate>>,
    clocks: Vec<(filament_checked::model::timed::CheckedClockConstraint, crate::check::TimedSite)>,
}

impl ClaimClockPart {
    /// The part's data predicate; `None` when it reads no data.
    pub fn data(&self) -> Option<&CheckedPredicate> {
        self.data.as_deref()
    }

    /// The part's clock constraints, each over a clock of the `over` object.
    pub fn clocks(
        &self,
    ) -> &[(filament_checked::model::timed::CheckedClockConstraint, crate::check::TimedSite)] {
        &self.clocks
    }
}

impl Drop for CheckedPredicate {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // A clock part's data predicate is itself a predicate with clock
        // parts: drop the nest from an explicit stack, not one native frame
        // per level.
        drop_children(self, |predicate, pending| {
            for part in predicate.clock.take().into_iter().flatten() {
                if let Some(data) = part.data {
                    pending.push(*data);
                }
            }
        });
    }
}

#[derive(Debug)]
enum PredicateBody {
    Source(CheckedBody),
    Package {
        claim: OccurrenceKey,
        node: NodeKey,
    },
    /// A clock-reading predicate, read only through its clock parts.
    Clocked,
}

impl CheckedPredicate {
    /// A predicate over the source-checked Boolean `body`, for tests of the
    /// lowering of a claim predicate: no claim checker is run, so it has no
    /// slot names and no normal form.
    #[cfg(test)]
    pub(crate) fn of_source_body(body: CheckedBody, slots: usize) -> Self {
        Self {
            body: PredicateBody::Source(body),
            slots,
            slot_names: Vec::new(),
            normal_form: None,
            clock: None,
        }
    }

    /// Retain an already typed package predicate and its owning claim.
    /// No source body or source normal form is reconstructed.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    pub fn of_package(claim: OccurrenceKey, node: NodeKey, slots: usize) -> Self {
        Self {
            body: PredicateBody::Package { claim, node },
            slots,
            slot_names: Vec::new(),
            normal_form: None,
            clock: None,
        }
    }

    /// The source-checked Boolean body, absent for an admitted package predicate.
    pub fn body(&self) -> Option<CheckedNode<'_>> {
        match &self.body {
            PredicateBody::Source(body) => Some(body.root()),
            PredicateBody::Package { .. } => None,
            PredicateBody::Clocked => None,
        }
    }

    /// The admitted node of a package predicate, absent for a source body.
    pub fn package_node(&self) -> Option<&NodeKey> {
        match &self.body {
            PredicateBody::Package { node, .. } => Some(node),
            PredicateBody::Source(_) => None,
            PredicateBody::Clocked => None,
        }
    }

    /// The admitted occurrence that owns a package predicate.
    pub fn package_claim(&self) -> Option<&OccurrenceKey> {
        match &self.body {
            PredicateBody::Package { claim, .. } => Some(claim),
            PredicateBody::Source(_) => None,
            PredicateBody::Clocked => None,
        }
    }

    /// Source-free checked body used by evaluator claim projections.
    pub fn evaluator_body(&self) -> Option<&filament_checked::CheckedBody> {
        match &self.body {
            PredicateBody::Source(body) => Some(body),
            PredicateBody::Package { .. } => None,
            PredicateBody::Clocked => None,
        }
    }

    /// The evaluation slot count: the `over` parameter's slot and every
    /// local the predicate binds.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The convex parts of a predicate that reads a clock; `None` for one
    /// that reads the discrete state only, and for a predicate admitted from
    /// a package, which no route evaluates from its clock parts.
    pub fn clock_parts(&self) -> Option<&[ClaimClockPart]> {
        self.clock.as_deref()
    }

    /// Whether the predicate reads a clock, so that it is read at a timed
    /// state's clocks and never at its discrete state alone.
    pub fn reads_clock(&self) -> bool {
        self.clock.is_some()
    }

    /// The name each evaluation slot was bound under.
    pub(crate) fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    fn normal_form_bytes(&self) -> Result<Vec<u8>, SemanticCheckRefusal> {
        self.normal_form
            .clone()
            .ok_or_else(|| broken("a-package-predicate-has-no-source-normal-form"))
    }
}

/// Test support for the sampled route's clock-reading readers (FSpec FR-420
/// "Windows on an idle tail"): copies of checked claims, and clock-reading
/// predicates built from checked data predicates and FR-230 clock
/// constraints. No production route builds one this way.
#[cfg(any(test, feature = "test-support"))]
impl CheckedPredicate {
    /// A copy of a source-checked predicate; `None` for a package or a
    /// clock-reading one.
    pub fn copied(&self) -> Option<Self> {
        let PredicateBody::Source(body) = &self.body else {
            return None;
        };
        Some(Self {
            body: PredicateBody::Source(body.clone()),
            slots: self.slots,
            slot_names: self.slot_names.clone(),
            normal_form: self.normal_form.clone(),
            clock: None,
        })
    }

    /// The clock-reading predicate whose convex parts are `parts`, each a
    /// data predicate over the claim's `over` parameter (`None` for `true`)
    /// and atomic clock constraints over the `over` object's clocks.
    pub fn clocked(
        slots: usize,
        parts: Vec<(
            Option<CheckedPredicate>,
            Vec<filament_checked::model::timed::CheckedClockConstraint>,
        )>,
    ) -> Self {
        Self {
            body: PredicateBody::Clocked,
            slots,
            slot_names: Vec::new(),
            normal_form: None,
            clock: Some(
                parts
                    .into_iter()
                    .map(|(data, clocks)| ClaimClockPart {
                        data: data.map(Box::new),
                        clocks: clocks
                            .into_iter()
                            .map(|constraint| (constraint, crate::check::TimedSite::Source(Span { start: 0, end: 0 })))
                            .collect(),
                    })
                    .collect(),
            ),
        }
    }
}

#[cfg(feature = "test-support")]
impl CheckedTemporalFormula {
    /// The formula with the `holds` atom at each arena index of `conditions`
    /// read by that predicate, every other atom by its own.
    pub fn with_conditions(&self, mut conditions: BTreeMap<usize, CheckedPredicate>) -> Self {
        let conditions = self
            .conditions
            .iter()
            .filter_map(|(node, own)| {
                Some((*node, conditions.remove(node).or_else(|| own.copied())?))
            })
            .collect();
        Self {
            formula: self.formula.clone(),
            conditions,
            normal_form: self.normal_form.clone(),
        }
    }
}

#[cfg(feature = "test-support")]
impl CheckedProbabilisticClaim {
    /// The `on origin` claim with `form` in place of its own; `None` for an
    /// `on each` claim.
    pub fn with_form(&self, form: ProbForm) -> Option<Self> {
        let ClaimActivation::Origin = self.activation else {
            return None;
        };
        Some(Self {
            name: self.name.clone(),
            span: self.span,
            subject: self.subject.clone(),
            profile: self.profile.clone(),
            scheduler: self.scheduler.clone(),
            fairness: self.fairness.clone(),
            fairness_declaring: self.fairness_declaring.clone(),
            activation: ClaimActivation::Origin,
            form,
            confidence: self.confidence.clone(),
            over: self.over.clone(),
            normal_form: self.normal_form.clone(),
            declared: self.declared,
            content: self.content.clone(),
            occurrence: self.occurrence.clone(),
            time_unit: self.time_unit.clone(),
            statement: self.statement.clone(),
        })
    }
}

impl StatePredicate for CheckedPredicate {
    fn body(&self) -> Option<CheckedNode<'_>> {
        Self::body(self)
    }

    fn package_claim(&self) -> Option<&OccurrenceKey> {
        Self::package_claim(self)
    }

    fn package_predicate_node(&self) -> Option<&NodeKey> {
        Self::package_node(self)
    }

    fn slots(&self) -> usize {
        Self::slots(self)
    }
}

/// A claim's temporal event: a bounded formula and the predicate of each of
/// its `holds` atoms.
#[derive(Debug)]
pub struct CheckedTemporalFormula {
    formula: CheckedFormula,
    conditions: BTreeMap<usize, CheckedPredicate>,
    normal_form: Option<Vec<u8>>,
}

impl CheckedTemporalFormula {
    /// Rebuild the shared formula arena with its package-owned predicates.
    /// The complete atom map belongs to `claim`; no source body is retained.
    /// Returns the formula and its checked step horizon.
    ///
    /// # Errors
    ///
    /// The package arena/horizon refusal, or `Shape` for a missing, extra,
    /// source-backed or foreign-claim predicate.
    #[implements("FR-940-AC-39", "FR-940-AC-58")]
    pub fn of_package_form(
        claim: &OccurrenceKey,
        nodes: &[super::super::temporal_clause::PackageFormulaNode],
        conditions: BTreeMap<usize, CheckedPredicate>,
    ) -> Result<(Self, u64), super::super::temporal_clause::PackageClauseRefusal> {
        use super::super::temporal_clause::{package_horizon, PackageClauseRefusal};
        let (formula, _) = super::super::temporal_clause::package::package_formula(nodes)?;
        let atoms = formula
            .nodes()
            .iter()
            .enumerate()
            .filter_map(|(index, node)| matches!(node, FormulaNode::Holds { .. }).then_some(index))
            .collect::<Vec<_>>();
        if atoms.len() != conditions.len()
            || atoms.iter().any(|index| {
                conditions
                    .get(index)
                    .is_none_or(|predicate| predicate.package_claim() != Some(claim))
            })
        {
            return Err(PackageClauseRefusal::Shape);
        }
        let horizon = package_horizon(formula.nodes())?;
        Ok((
            Self {
                formula,
                conditions,
                normal_form: None,
            },
            horizon,
        ))
    }

    /// The checked formula.
    pub fn formula(&self) -> &CheckedFormula {
        &self.formula
    }

    /// The predicate of the `holds` atom at arena index `node`.
    pub fn condition(&self, node: usize) -> Option<&CheckedPredicate> {
        self.conditions.get(&node)
    }

    /// Every `holds` condition by its formula node's arena index.
    pub(crate) fn conditions(&self) -> &BTreeMap<usize, CheckedPredicate> {
        &self.conditions
    }
}

/// A claim's event (ADR-024 PF-1 to PF-4).
#[derive(Debug)]
pub enum Event {
    /// A formula under a bounded profile with only interval operators, and
    /// its horizon (ADR-014 TR-4).
    Formula {
        /// The formula.
        formula: CheckedTemporalFormula,
        /// The greatest sum of interval upper bounds along a path.
        horizon: u64,
        /// Time horizon in the timed model's declared unit; `None` for a
        /// step-profile claim (FR-254).
        timed_horizon: Option<Rational>,
    },
    /// `M <= c` or `M >= c`.
    Compare {
        /// The measure.
        measure: BoundedMeasure,
        /// The comparison, `c` in the measure's own unit.
        bound: Bound,
    },
}

/// A fraction of the first `window` positions satisfying a predicate
/// (ADR-024 PF-5).
#[derive(Debug)]
pub struct FractionMeasure {
    /// The predicate.
    pub predicate: CheckedPredicate,
    /// The window's upper end: the fraction is over `[0, window]`.
    pub window: u64,
    /// Time upper bound for a timed subject's quantity-valued window.
    pub timed_window: Option<Rational>,
    /// The reward or elapsed time each position is weighted by, when written.
    pub weight: Option<Weighting>,
}

/// Admit stated confidence parameters as the checked record. The one
/// constructor the package route and the checker share, so no consumer
/// reaches the provider's sealed constructors.
#[must_use]
pub fn admit_confidence(alpha: Rational, beta: Rational, indifference: Rational) -> Confidence {
    filament_checked::construct::confidence(alpha, beta, indifference)
}

/// The reward `weighting` reads, `None` for [`Weighting::Delay`].
#[must_use]
pub fn weighting_reward(weighting: &Weighting) -> Option<&Identifier> {
    match weighting {
        Weighting::Delay => None,
        Weighting::Reward(name) => Some(name),
    }
}

/// The name of the reward `weighting` reads.
#[must_use]
pub fn weighting_reward_name(weighting: &Weighting) -> Option<&str> {
    weighting_reward(weighting).map(Identifier::as_str)
}

/// A bounded measure (ADR-024 PF-3, PF-4).
#[derive(Debug)]
pub enum BoundedMeasure {
    /// `accumulate R from holds(A) until holds(B) within h`.
    Accumulate {
        /// The reward.
        reward: Identifier,
        /// `A`.
        from: Box<CheckedPredicate>,
        /// `B`.
        until: Box<CheckedPredicate>,
        /// `h`.
        within: u64,
        /// Time upper bound for a timed subject's quantity-valued horizon.
        timed_within: Option<Rational>,
    },
    /// `steps from holds(A) until holds(B) within h`.
    Steps {
        /// `A`.
        from: Box<CheckedPredicate>,
        /// `B`.
        until: Box<CheckedPredicate>,
        /// `h`.
        within: u64,
        /// Time upper bound for a timed subject's quantity-valued horizon.
        timed_within: Option<Rational>,
    },
    /// `elapsed from holds(A) until holds(B) within h` on a timed subject.
    Elapsed {
        /// The source span of the measure.
        span: Span,
        /// `A`.
        from: Box<CheckedPredicate>,
        /// `B`.
        until: Box<CheckedPredicate>,
        /// `h`, in the subject's declared time unit.
        within: Rational,
    },
    /// `fraction holds(P) over [0, h]`.
    Fraction(FractionMeasure),
}

/// What an unbounded reachability claim asks of its state predicates
/// (ADR-028 XF-4): each is a state predicate over the `over` parameter, with
/// no temporal operator inside.
#[derive(Debug)]
pub enum ReachTarget {
    /// `eventually holds(P)`.
    Eventually(CheckedPredicate),
    /// `holds(A) until holds(B)`.
    Until(CheckedPredicate, CheckedPredicate),
    /// `always holds(P)`.
    Always(CheckedPredicate),
}

/// A claim's form (ADR-024 PF-2 to PF-6, ADR-028 XF-4, XF-5).
#[derive(Debug)]
pub enum ProbForm {
    /// `probability op θ [event]`.
    Probability {
        /// The probability bound `θ`.
        bound: Bound,
        /// The event.
        event: Event,
    },
    /// `quantile q of (measure) op c`.
    Quantile {
        /// The level `q`.
        q: Rational,
        /// The measure: an `accumulate` or a `steps`.
        measure: BoundedMeasure,
        /// The threshold `c`, in the reward's own unit for an `accumulate`.
        threshold: Bound,
    },
    /// `mean of (fraction) op θ`.
    MeanOfFraction {
        /// The bound `θ`.
        bound: Bound,
        /// The fraction.
        fraction: FractionMeasure,
    },
    /// `long_run_fraction holds(P) [weighted by R or delay] op θ`.
    LongRunFraction {
        /// The bound `θ`.
        bound: Bound,
        /// `P`.
        predicate: CheckedPredicate,
        /// The reward or elapsed time positions are weighted by, when written.
        weight: Option<Weighting>,
    },
    /// `probability op θ [eventually | until | always]` over the
    /// infinite-trace profile, which only exact evidence decides.
    Reach {
        /// The probability bound `θ`.
        bound: Bound,
        /// The reachability target.
        target: ReachTarget,
    },
    /// `expected accumulate R until holds(B) op c`, which only exact
    /// evidence decides.
    ExpectedReward {
        /// The bound `c` on the expected reward, in the reward's own unit.
        bound: Bound,
        /// The reward `R`.
        reward: Identifier,
        /// `B`.
        until: CheckedPredicate,
    },
    /// `expected elapsed until holds(B) op c`, on a timed subject.
    MeanTime {
        /// The bound in the model's declared time unit.
        bound: Bound,
        /// The target predicate.
        until: CheckedPredicate,
    },
}

/// A claim's `over (p: T)` parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OverBinding {
    /// The parameter's name.
    pub name: String,
    /// Its resolved type.
    pub value_type: ValueType,
    /// The real S3 `value`/`parameter` node, once this claim is assembled.
    pub(crate) node: Option<NodeKey>,
}

impl OverBinding {
    /// The checked parameter identity produced by S3 lowering. A claim
    /// checked outside an assembled package has no node yet.
    pub fn node(&self) -> Option<&NodeKey> {
        self.node.as_ref()
    }
}

/// The normal form of a claim: the content its S4 claim node will be keyed
/// over, from which S4 and CG derive the ADR-013 O-09 obligation identity. It
/// is not an identity (R-04): it carries no occurrence key and no digest.
/// It is the length-prefixed normal-form bytes of the subject, profile,
/// form, scheduler, fairness set, `over` type and stated confidence
/// parameters, and binds no source span, no `over` binder name, no method and
/// no budget. Two claims have equal normal forms exactly when they assert the
/// same content.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ClaimNormalForm(Vec<u8>);

impl ClaimNormalForm {
    /// The normal form's bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }
}

/// A `probabilistic` claim, checked (FR-186 "Outputs").
#[derive(Debug)]
pub struct CheckedProbabilisticClaim {
    /// The claim's name.
    pub name: String,
    /// The span of the whole claim.
    pub span: Span,
    /// The model the claim is over (FR-125).
    pub subject: ModelSubjectRef,
    /// The temporal profile the claim is checked under (FR-123).
    pub profile: DefinitionRef,
    /// The scheduler.
    pub scheduler: ProbScheduler,
    /// The fairness set of a claim `under every scheduler`; empty under a
    /// workload (ADR-024 PM-7).
    pub fairness: Vec<FairnessConstraint>,
    /// The declaring type of each of [`Self::fairness`]'s operations, in the
    /// same order: the identity of its `model` node, `None` when the type has
    /// none (FSpec FR-640 "Probabilistic claim node").
    pub(crate) fairness_declaring: Vec<Option<DeclarationKey>>,
    /// The activation, including the trigger binder and its checked guard.
    pub activation: ClaimActivation,
    /// The form.
    pub form: ProbForm,
    /// The confidence parameters, when the claim states them.
    pub confidence: Option<Confidence>,
    /// The `over` binding, when the claim states one.
    pub over: Option<OverBinding>,
    /// The source claim's normal form. An admitted package claim retains its
    /// structural occurrence instead of fabricating source-only content.
    pub normal_form: Option<ClaimNormalForm>,
    /// The declaration's source order, as [`Reward`](super::Reward)'s.
    pub(super) declared: usize,
    /// The claim's written content, which ranks claims sharing its name
    /// (FR-498).
    pub(crate) content: Option<fsl_forms::SignificantContent>,
    /// The `claim` occurrence of the claim's `claim`/`probabilistic_claim`
    /// node, set when a package is assembled (FR-498 "Outputs").
    pub(crate) occurrence: Option<OccurrenceKey>,
    /// The nominal node of the subject's model time unit, when the subject
    /// is timed (FSpec FR-640 rule 7).
    pub(crate) time_unit: Option<NodeKey>,
    /// What the claim states, as lowering wrote it into the claim node's
    /// `form`, `over`, `activation` and `confidence` bindings.
    pub(crate) statement: Option<super::node_key::Statement>,
}

/// How a probabilistic claim is instantiated (FR-186).
#[derive(Debug)]
pub enum ClaimActivation {
    /// `on origin`: one claim instance at the first position.
    Origin,
    /// `on each`: one instance for every value of the admitted population.
    #[non_exhaustive]
    Each {
        /// The activation binder's name.
        binder: String,
        /// The object type whose population supplies instances.
        value_type: Box<ValueType>,
        /// The checked activation guard, when written.
        guard: Option<Box<CheckedBody>>,
        /// The guard's evaluation slot count.
        guard_slots: usize,
        /// The name each slot of the guard was bound under.
        guard_slot_names: Vec<String>,
        /// The guard's stable normal-form encoding.
        guard_normal_form: Option<Vec<u8>>,
        /// The admitted package guard node, when the claim was read from a
        /// checked package: its source body is then absent.
        package_guard: Option<Box<PackageGuard>>,
    },
}

/// An `on each` guard read from an admitted package: the owning claim and
/// the predicate node, evaluated by its package projection.
#[derive(Debug)]
pub struct PackageGuard {
    claim: OccurrenceKey,
    node: NodeKey,
}

/// The admitted `on each` activation of a package claim.
#[derive(Debug)]
pub struct PackageEachActivation {
    /// The activation binder's name.
    pub binder: String,
    /// The binder's admitted object type.
    pub value_type: ValueType,
    /// The binder's admitted `parameter` node.
    pub trigger: NodeKey,
    /// The guard predicate node and its evaluation slots, when written.
    pub guard: Option<(NodeKey, usize)>,
}

impl ClaimActivation {
    /// The object type whose population supplies the instances of an
    /// `on each` activation, absent for `on origin`.
    pub fn instance_type(&self) -> Option<&ValueType> {
        match self {
            Self::Origin => None,
            Self::Each { value_type, .. } => Some(value_type),
        }
    }

    /// The checked `when` guard of an `on each` activation as a state
    /// predicate, absent for `on origin` and for an unguarded `on each`.
    pub fn guard(&self) -> Option<ActivationGuard<'_>> {
        match self {
            Self::Each {
                guard: Some(body),
                guard_slots,
                ..
            } => Some(ActivationGuard {
                body: Some(body),
                package: None,
                slots: *guard_slots,
            }),
            Self::Each {
                package_guard: Some(package),
                guard_slots,
                ..
            } => Some(ActivationGuard {
                body: None,
                package: Some(package),
                slots: *guard_slots,
            }),
            Self::Origin | Self::Each { .. } => None,
        }
    }
}

/// An `on each` activation guard read as a state predicate: its slots are
/// the claim's `over` parameter, when it has one, and the activation binder.
#[derive(Clone, Copy, Debug)]
pub struct ActivationGuard<'a> {
    body: Option<&'a CheckedBody>,
    package: Option<&'a PackageGuard>,
    slots: usize,
}

impl StatePredicate for ActivationGuard<'_> {
    fn body(&self) -> Option<CheckedNode<'_>> {
        self.body.map(CheckedBody::root)
    }

    fn package_claim(&self) -> Option<&OccurrenceKey> {
        self.package.map(|package| &package.claim)
    }

    fn package_predicate_node(&self) -> Option<&NodeKey> {
        self.package.map(|package| &package.node)
    }

    fn slots(&self) -> usize {
        self.slots
    }
}

/// The admitted facts of an origin-activated exact package claim. Its
/// predicates are identified by package nodes and the owning claim, not by
/// reconstructed source bodies.
#[derive(Debug)]
pub struct PackageProbabilityClaimForm {
    /// The owning claim's recorded occurrence.
    pub occurrence: OccurrenceKey,
    /// The recorded declaration name.
    pub name: String,
    /// The recorded declaration region.
    pub span: Span,
    /// Its position among all probabilistic declarations in source order.
    pub declaration_index: usize,
    /// The model alias and selected domain package.
    pub subject: ModelSubjectRef,
    /// The selected temporal profile, retaining bounded event semantics.
    pub profile: DefinitionRef,
    /// The selected scheduler.
    pub scheduler: ProbScheduler,
    /// The authenticated fairness constraints for an every-scheduler claim.
    pub fairness: Vec<FairnessConstraint>,
    /// The admitted declaration key for each fairness operation.
    pub fairness_declaring: Vec<Option<DeclarationKey>>,
    /// The over binder and its admitted effective object type.
    pub over: Option<(String, EffectiveId)>,
    /// The admitted parameter node that declares the over binder.
    pub over_node: Option<NodeKey>,
    /// The timed subject's nominal unit, when the form measures elapsed time.
    pub time_unit: Option<NodeKey>,
    /// The admitted `on each` activation, absent for `on origin`.
    pub activation: Option<PackageEachActivation>,
    /// The confidence parameters the claim states, absent when it states none.
    pub confidence: Option<Confidence>,
    /// The admitted claim form and its already typed package predicates.
    pub form: PackageProbabilityClaimBody,
}

/// One package claim body, retaining package predicate identities until the
/// checked claim is built. New arms follow the same `ProbForm` consumed by
/// both package and source analysis.
#[derive(Debug)]
pub enum PackageProbabilityClaimBody {
    /// An admitted exact form whose predicates already name package nodes.
    Projected {
        /// The existing shared claim data, without a reconstructed source body.
        form: Box<ProbForm>,
    },
    /// A bounded step formula whose atoms evaluate from admitted package nodes.
    Formula {
        /// The shared checked formula and its package predicate handles.
        formula: CheckedTemporalFormula,
        /// The independently read closed-interval horizon.
        horizon: u64,
        /// The exact probability comparison.
        bound: Bound,
    },
    /// `probability op θ [eventually holds(P)]`.
    Eventually {
        /// The admitted predicate node.
        predicate: NodeKey,
        /// The predicate's evaluation slots.
        slots: usize,
        /// The exact probability comparison.
        bound: Bound,
    },
    /// `quantile q of (elapsed from holds(A) until holds(B) within h) op c`.
    ElapsedQuantile {
        /// The quantile level.
        q: Rational,
        /// The admitted source predicate node.
        from: NodeKey,
        /// The source predicate's evaluation slots.
        from_slots: usize,
        /// The admitted target predicate node.
        until: NodeKey,
        /// The target predicate's evaluation slots.
        until_slots: usize,
        /// The source span of the measure.
        span: Span,
        /// The horizon in the subject's declared time unit.
        within: Rational,
        /// The threshold in the subject's declared time unit.
        threshold: Box<Bound>,
    },
    /// `expected elapsed until holds(B) op c`.
    MeanTime {
        /// The admitted target predicate node.
        until: NodeKey,
        /// The predicate's evaluation slots.
        slots: usize,
        /// The bound converted to the selected model's time unit.
        bound: Bound,
    },
}

impl CheckedProbabilisticClaim {
    /// Read an admitted exact claim without constructing a source body or
    /// checked graph. The caller supplies facts from the strict package
    /// reader and retains this claim in its owning probabilistic model.
    #[implements("FR-940-AC-39", "FR-940-AC-58", "FR-531-AC-80")]
    pub fn of_package_claim(form: PackageProbabilityClaimForm) -> Self {
        let PackageProbabilityClaimForm {
            occurrence,
            name,
            span,
            declaration_index,
            subject,
            profile,
            scheduler,
            fairness,
            fairness_declaring,
            over,
            over_node,
            time_unit,
            activation: package_activation,
            confidence,
            form,
        } = form;
        let package_predicate =
            |node, slots| CheckedPredicate::of_package(occurrence.clone(), node, slots);
        let form = match form {
            PackageProbabilityClaimBody::Projected { form } => *form,
            PackageProbabilityClaimBody::Formula {
                formula,
                horizon,
                bound,
            } => ProbForm::Probability {
                bound,
                event: Event::Formula {
                    formula,
                    horizon,
                    timed_horizon: None,
                },
            },
            PackageProbabilityClaimBody::Eventually {
                predicate,
                slots,
                bound,
            } => ProbForm::Reach {
                bound,
                target: ReachTarget::Eventually(package_predicate(predicate, slots)),
            },
            PackageProbabilityClaimBody::MeanTime {
                until,
                slots,
                bound,
            } => ProbForm::MeanTime {
                bound,
                until: package_predicate(until, slots),
            },
            PackageProbabilityClaimBody::ElapsedQuantile {
                q,
                from,
                from_slots,
                until,
                until_slots,
                span,
                within,
                threshold,
            } => ProbForm::Quantile {
                q,
                measure: BoundedMeasure::Elapsed {
                    span,
                    from: Box::new(package_predicate(from, from_slots)),
                    until: Box::new(package_predicate(until, until_slots)),
                    within,
                },
                threshold: *threshold,
            },
        };
        Self {
            name,
            span,
            subject,
            profile,
            scheduler,
            fairness,
            fairness_declaring,
            activation: match package_activation {
                None => ClaimActivation::Origin,
                Some(each) => ClaimActivation::Each {
                    binder: each.binder,
                    value_type: Box::new(each.value_type),
                    guard: None,
                    guard_slots: each.guard.as_ref().map_or(0, |(_, slots)| *slots),
                    guard_slot_names: Vec::new(),
                    guard_normal_form: None,
                    package_guard: each.guard.map(|(node, _)| {
                        Box::new(PackageGuard {
                            claim: occurrence.clone(),
                            node,
                        })
                    }),
                },
            },
            form,
            confidence,
            over: over.map(|(name, object)| OverBinding {
                name,
                value_type: ValueType::Reference(object),
                node: over_node,
            }),
            normal_form: None,
            declared: declaration_index,
            content: None,
            occurrence: Some(occurrence),
            time_unit,
            statement: None,
        }
    }

    /// Whether the claim consumes the shared bounded measure/fraction control.
    pub fn bounded_measure(&self) -> bool {
        matches!(
            &self.form,
            ProbForm::Quantile { .. }
                | ProbForm::MeanOfFraction { .. }
                | ProbForm::Probability {
                    event: Event::Compare { .. },
                    ..
                }
        )
    }

    /// The claim's producer-owned checked-package identity: the `claim`
    /// occurrence `[node, "claim", ordinal]` of its
    /// `claim`/`probabilistic_claim` node, whose `node` is the declaration's
    /// structural `NodeRef` (FR-498). `None` for a claim checked outside an
    /// assembled package, whose causes keep their span locus.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    /// Whether only exact evidence decides the claim (ADR-028 XF-7): an
    /// unbounded reachability or expected-reward form, a claim `under every
    /// scheduler`, or a claim that states no confidence parameters
    /// (ADR-024 PF-10). Statistical evidence for such a claim is refused at
    /// negotiation.
    pub fn exact_only(&self) -> bool {
        self.exact_only_form()
            || self.scheduler == ProbScheduler::Every
            || self.confidence.is_none()
    }

    /// The claim's requirement record content (FR-195 "Requirement
    /// record"): `probabilistic-satisfaction` over an unbounded extent whose
    /// one domain names the claim's node, as FR-165 names a state-graph
    /// claim's, with the evidence kind S3 records: `exact` when
    /// [`Self::exact_only`], `statistical` otherwise. The evidence kind
    /// enters neither the normal form nor the obligation identity.
    pub fn requirements(&self, claim: NodeKey) -> Requirements {
        let domains = BTreeMap::from([(
            DomainKey::Node {
                node: claim,
                path: Vec::new(),
            },
            DomainKind::InfiniteTrace,
        )]);
        let evidence = if self.exact_only() {
            ClaimEvidence::Exact
        } else {
            ClaimEvidence::Statistical
        };
        Requirements::new(
            Capability::ProbabilisticSatisfaction,
            ClaimExtent::from_domains(domains),
        )
        .with_evidence(evidence)
    }

    /// What the claim states in its `form`, `over`, `activation` and
    /// `confidence` bindings, once lowered.
    #[must_use]
    pub fn statement(&self) -> Option<&super::node_key::Statement> {
        self.statement.as_ref()
    }

    /// The location of the whole claim declaration: its `claim`
    /// occurrence's site.
    pub fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    pub(crate) fn over_location(&self) -> Location {
        site_location(self.declared, Site::Over)
    }

    /// The whole application of the interval-bearing operator at arena
    /// `node` of the claim's temporal event.
    pub(crate) fn application_location(&self, node: usize) -> Location {
        site_location(self.declared, Site::Application(node))
    }

    /// The written interval of the operator at arena `node`.
    pub(crate) fn interval_location(&self, node: usize) -> Location {
        site_location(self.declared, Site::Interval(node))
    }

    /// Every state predicate of the claim's form, in no order.
    fn predicates(&self) -> Vec<&CheckedPredicate> {
        match &self.form {
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            } => formula.conditions.values().collect(),
            ProbForm::Probability {
                event: Event::Compare { measure: m, .. },
                ..
            }
            | ProbForm::Quantile { measure: m, .. } => measure_predicates(m),
            ProbForm::MeanOfFraction { fraction, .. } => vec![&fraction.predicate],
            ProbForm::LongRunFraction { predicate, .. } => vec![predicate],
            ProbForm::Reach { target, .. } => match target {
                ReachTarget::Eventually(predicate) | ReachTarget::Always(predicate) => {
                    vec![predicate]
                }
                ReachTarget::Until(left, right) => vec![left, right],
            },
            ProbForm::ExpectedReward { until, .. } | ProbForm::MeanTime { until, .. } => {
                vec![until]
            }
        }
    }

    /// Whether a state predicate of the claim reads a clock (FSpec FR-420
    /// "Windows on an idle tail"), which only the sampled route reads.
    pub fn reads_clock(&self) -> bool {
        self.predicates()
            .into_iter()
            .any(CheckedPredicate::reads_clock)
    }

    /// Whether the claim's form is one only exact evidence decides: an
    /// unbounded reachability or expected-reward form.
    pub fn exact_only_form(&self) -> bool {
        matches!(
            self.form,
            ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. } | ProbForm::MeanTime { .. }
        )
    }
}

/// The state predicates of a bounded measure.
fn measure_predicates(measure: &BoundedMeasure) -> Vec<&CheckedPredicate> {
    match measure {
        BoundedMeasure::Accumulate { from, until, .. }
        | BoundedMeasure::Steps { from, until, .. }
        | BoundedMeasure::Elapsed { from, until, .. } => vec![&**from, &**until],
        BoundedMeasure::Fraction(fraction) => vec![&fraction.predicate],
    }
}

/// Every expression a claim's checked parts are typed from, in the order
/// [`site_expressions`] numbers them: a site names an expression by its
/// position in this list.
pub(super) fn claim_expressions(form: &ProbabilisticForm) -> Vec<&ExpressionForm> {
    let mut expressions = Vec::new();
    if let ActivationForm::Each {
        when: Some(guard), ..
    } = &form.activation
    {
        expressions.push(guard);
    }
    match &form.body {
        ProbabilisticBody::Probability { event, .. } => match event {
            EventForm::Temporal(formula) => {
                for (_, node) in formula.iter() {
                    if let TemporalNodeForm::Holds { condition, .. } = node {
                        expressions.push(condition);
                    }
                }
            }
            EventForm::Compare {
                measure, threshold, ..
            } => {
                measure_expressions(measure, &mut expressions);
                expressions.push(threshold);
            }
        },
        ProbabilisticBody::Quantile {
            measure, threshold, ..
        } => {
            measure_expressions(measure, &mut expressions);
            expressions.push(threshold);
        }
        ProbabilisticBody::MeanOfFraction { fraction, .. } => {
            expressions.push(&fraction.predicate);
        }
        ProbabilisticBody::LongRunFraction { predicate, .. } => expressions.push(predicate),
        ProbabilisticBody::ExpectedUntil {
            target, threshold, ..
        } => {
            expressions.push(target);
            expressions.push(threshold);
        }
    }
    expressions
}

/// The threshold expressions of a claim's measures: a bound the measure is
/// compared with, never a predicate or guard.
fn claim_thresholds(form: &ProbabilisticForm) -> Vec<&ExpressionForm> {
    match &form.body {
        ProbabilisticBody::Probability {
            event: EventForm::Compare { threshold, .. },
            ..
        }
        | ProbabilisticBody::Quantile { threshold, .. }
        | ProbabilisticBody::ExpectedUntil { threshold, .. } => vec![threshold],
        ProbabilisticBody::Probability { .. }
        | ProbabilisticBody::MeanOfFraction { .. }
        | ProbabilisticBody::LongRunFraction { .. } => Vec::new(),
    }
}

/// Every exact value a claim states -- its threshold or level, then each
/// confidence item -- in the order a site names them.
pub(super) fn claim_exact_values(form: &ProbabilisticForm) -> Vec<&ExactValueForm> {
    let mut values = Vec::new();
    match &form.body {
        ProbabilisticBody::Probability { threshold, .. }
        | ProbabilisticBody::MeanOfFraction { threshold, .. }
        | ProbabilisticBody::LongRunFraction { threshold, .. } => values.push(threshold),
        ProbabilisticBody::Quantile { level, .. } => values.push(level),
        ProbabilisticBody::ExpectedUntil { .. } => {}
    }
    values.extend(form.confidence.iter().map(|item| &item.value));
    values
}

fn measure_expressions<'f>(measure: &'f MeasureForm, expressions: &mut Vec<&'f ExpressionForm>) {
    match measure {
        MeasureForm::Accumulate { window, .. }
        | MeasureForm::Steps { window, .. }
        | MeasureForm::Elapsed { window, .. } => {
            expressions.push(&window.from);
            expressions.push(&window.until);
        }
        MeasureForm::Fraction(fraction) => expressions.push(&fraction.predicate),
    }
}

/// What a threshold of a measure is measured in.
#[derive(Clone)]
enum Measured {
    /// A step count: a natural number.
    Steps,
    /// A dense-time elapsed value in the subject's declared time unit.
    Elapsed(UnitId),
    /// A fraction: an exact rational in `(0, 1)`.
    Fraction,
    /// A reward's value: an integer or a quantity in the reward's unit.
    Reward(RewardValue),
    /// The expectation of a reward: an exact rational, or a quantity in the
    /// reward's unit, since a mean of integers is not an integer.
    Expectation(RewardValue),
}

/// A reward's value type, as a threshold must match it.
#[derive(Clone, PartialEq)]
enum RewardValue {
    Integer,
    Quantity(UnitId),
}

/// What the check of one claim reads of it, resolved.
struct ClaimCx<'c> {
    index: usize,
    form: &'c ProbabilisticForm,
    subject: &'c ModelSubjectRef,
    over: Option<&'c OverBinding>,
    activation: Option<&'c ClaimActivation>,
    expressions: Vec<&'c ExpressionForm>,
    exact_values: Vec<&'c ExactValueForm>,
}

impl ClaimCx<'_> {
    fn claim(&self) -> &str {
        &self.form.name.name
    }

    /// The location of `expression`, one of this claim's own.
    fn location(&self, expression: &ExpressionForm) -> Result<Location, SemanticCheckRefusal> {
        let position = self
            .expressions
            .iter()
            .position(|candidate| std::ptr::eq(*candidate, expression))
            .ok_or_else(|| broken("claim-expression-has-a-site"))?;
        Ok(site_location(self.index, Site::Expression(position)))
    }

    /// The location of `value`, one of this claim's own exact values.
    fn exact_location(&self, value: &ExactValueForm) -> Result<Location, SemanticCheckRefusal> {
        let position = self
            .exact_values
            .iter()
            .position(|candidate| std::ptr::eq(*candidate, value))
            .ok_or_else(|| broken("claim-exact-value-has-a-site"))?;
        Ok(site_location(self.index, Site::Exact(position)))
    }

    /// The `over` binder's name, which is not content.
    fn binder(&self) -> Option<&str> {
        self.over.map(|over| over.name.as_str())
    }
}

/// The binders a claim predicate is typed over: the `over` parameter, then
/// the `on each` binder.
fn predicate_binders(claim: &ClaimCx<'_>) -> Vec<(String, ValueType)> {
    let mut bound: Vec<(String, ValueType)> = claim
        .over
        .map(|over| (over.name.clone(), over.value_type.clone()))
        .into_iter()
        .collect();
    if let Some(ClaimActivation::Each {
        binder, value_type, ..
    }) = claim.activation
    {
        bound.push((binder.clone(), (**value_type).clone()));
    }
    bound
}

/// `result`'s value, recording its refusal on `refusals`.
fn keep<T>(
    refusals: &mut Vec<SemanticCheckRefusal>,
    result: Result<T, SemanticCheckRefusal>,
) -> Option<T> {
    result.map_err(|refused| refusals.push(refused)).ok()
}

/// A refusal that is a broken invariant of this check, never of the input.
fn broken(invariant: &'static str) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: Location::root(filament_semantic_value::location::ExpressionOwner::Expression),
        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
            filament_semantic_value::catalog::InternalFault::new("S3", invariant),
        )))),
    }
}

fn temporal_refusal(cause: TemporalCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: Location::root(filament_semantic_value::location::ExpressionOwner::Expression),
        cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
    }
}

fn rational_bytes(value: &Rational) -> Vec<u8> {
    value.to_string().into_bytes()
}

/// The type a fraction threshold is written at: a rational whose written
/// parts are within the ceiling of an exact value (FR-185 "Exact values"), so
/// its range is checked as a threshold (`0 < x < 1`), not as a type.
fn fraction_type(ceiling: u64) -> Option<ValueType> {
    let bound = Integer::one().shifted_left(ceiling);
    let numerator = IntegerInterval::new(bound.neg(), bound.clone()).ok()?;
    let denominator = IntegerInterval::new(Integer::one(), bound).ok()?;
    Some(ValueType::Rational(
        RationalDomain::new(numerator, denominator).ok()?,
    ))
}

/// Whether the profile a claim's `using` alias selected is the infinite-trace
/// profile; a claim whose profile was refused is not.
fn is_infinite(profile: Option<&DefinitionRef>) -> bool {
    profile.and_then(|profile| crate::check::temporal_profile_from_identity(profile.identity()))
        == Some(TemporalProfile::InfiniteTrace)
}

/// Which unbounded reachability operator a formula is.
#[derive(Clone, Copy)]
enum ReachKind {
    Eventually,
    Until,
    Always,
}

/// An event that is exactly one `eventually`, `until` or `always` written
/// with no interval, and its operands in source order.
struct ReachShape<'f> {
    kind: ReachKind,
    operands: &'f [TemporalNodeId],
}

/// `formula`'s [`ReachShape`], when it has one: its root is one of the three
/// operators with no interval and the operator's arity of operands. What the
/// operands are is for [`Pass::reach`] to judge.
fn reach_shape(formula: &TemporalFormulaForm) -> Option<ReachShape<'_>> {
    let Some(TemporalNodeForm::Operator(operator)) = formula.node(formula.root()) else {
        return None;
    };
    let (kind, arity) = match operator.operator {
        TemporalOperator::Eventually => (ReachKind::Eventually, 1),
        TemporalOperator::Always => (ReachKind::Always, 1),
        TemporalOperator::Until => (ReachKind::Until, 2),
        _ => return None,
    };
    (operator.interval.is_none() && operator.operands.len() == arity).then_some(ReachShape {
        kind,
        operands: &operator.operands,
    })
}

/// The span of an expression's root.
fn root_span(expression: &ExpressionForm, fallback: Span) -> Span {
    expression.spans.at(&[]).unwrap_or(fallback)
}

impl Pass<'_, '_> {
    /// A claim: its form checks (thresholds, confidence parameters), then,
    /// when it is well formed, its resolution and typing. A claim that
    /// checks is recorded on the model; one that does not records its
    /// refusals.
    pub(super) fn claim(
        &mut self,
        index: usize,
        form: &ProbabilisticForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) {
        let causes = super::claim(form);
        if !causes.is_empty() {
            self.refusals.extend(causes.into_iter().map(refusal));
            return;
        }
        let mut refusals = Vec::new();
        match self.resolve_claim(index, form, cx, nodes, &mut refusals) {
            Some(checked) => {
                // FR-940-AC-9: a claim name names one declaration, so a
                // second probabilistic claim with an earlier one's name is
                // refused at the second, naming both.
                if let Some(earlier) = self
                    .model
                    .claims
                    .iter()
                    .find(|earlier| earlier.name == checked.name)
                {
                    self.refusals.push(SemanticCheckRefusal {
                        location: checked.declaration_location(),
                        cause: Box::new(CheckCause::AmbiguousName {
                            name: checked.name.clone(),
                            loci: vec![
                                earlier.declaration_location(),
                                checked.declaration_location(),
                            ],
                        }),
                    });
                    return;
                }
                self.model.claims.push(checked);
            }
            None => self.refusals.extend(refusals),
        }
    }

    fn resolve_claim(
        &mut self,
        index: usize,
        form: &ProbabilisticForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) -> Option<CheckedProbabilisticClaim> {
        let subject = keep(refusals, self.subject(form));
        let profile = keep(refusals, self.profile(form));
        let subject = subject?;
        if profile.as_ref().is_some_and(|profile| {
            crate::check::temporal_profile_from_identity(profile.identity())
                == Some(TemporalProfile::Timed)
        }) && self
            .input
            .time_source(&subject.alias, &subject.package.identity)
            .is_none()
        {
            refusals.push(temporal_refusal(TemporalCause::ModelTimeOnUntimedModel {
                model: subject.alias.clone(),
                span: form.profile.span,
            }));
        }
        let scheduler = keep(refusals, self.scheduler(index, form, &subject));
        let over = keep(refusals, self.over(form))?;
        let mut claim = ClaimCx {
            index,
            form,
            subject: &subject,
            over: over.as_ref(),
            activation: None,
            expressions: claim_expressions(form),
            exact_values: claim_exact_values(form),
        };
        if let Some(refused) = self.clock_reading_predicate(&claim) {
            refusals.push(refused);
            return None;
        }
        let activation = keep(
            refusals,
            self.activation(&claim, &form.activation, cx, nodes),
        );
        claim.activation = activation.as_ref();
        let confidence = keep(refusals, self.confidence(&claim));
        let body = self.form(&claim, profile.as_ref(), cx, nodes, refusals);
        let (scheduler, fairness, fairness_declaring) = scheduler?;
        let (profile, form_checked) = (profile?, body?);
        let confidence = confidence?;
        if !refusals.is_empty() {
            return None;
        }
        let normal_form = keep(
            refusals,
            self.normal_form(
                &claim,
                &profile,
                &scheduler,
                (&fairness, activation.as_ref()?),
                &form_checked,
                confidence.as_ref(),
            ),
        )?;
        let time_unit = self
            .input
            .time_source(&subject.alias, &subject.package.identity)
            .and_then(|source| self.input.time_units.target(&source.unit).ok().flatten())
            .map(|target| target.unit());
        Some(CheckedProbabilisticClaim {
            name: form.name.name.clone(),
            span: form.span,
            subject,
            profile,
            scheduler,
            fairness,
            fairness_declaring,
            activation: activation?,
            form: form_checked,
            confidence,
            over,
            normal_form: Some(normal_form),
            declared: index,
            content: Some(form.content.clone()),
            occurrence: None,
            time_unit,
            statement: None,
        })
    }

    /// The refusals of a clock read no claim position admits, checked before
    /// the claim is typed: an `on each` guard that reads a clock (QSL-3703),
    /// a predicate of a claim without an `over` binder, which has no object
    /// whose clocks a `clock_predicate` constrains, and a clock read in a
    /// measure's threshold, `invalid_timed_model`/
    /// `clock-read-outside-constraint` (FR-230).
    #[implements("FR-254-AC-13")]
    #[implements("FR-254-AC-15")]
    fn clock_reading_predicate(&self, claim: &ClaimCx<'_>) -> Option<SemanticCheckRefusal> {
        let thresholds = claim_thresholds(claim.form);
        let guard = match &claim.form.activation {
            ActivationForm::Each { when, .. } => when.as_ref(),
            ActivationForm::Origin => None,
        };
        let predicate = claim
            .expressions
            .iter()
            .filter(|expression| {
                !thresholds
                    .iter()
                    .any(|threshold| std::ptr::eq(*threshold, **expression))
            })
            .filter(|expression| {
                !matches!(
                    claim.over.map(|over| &over.value_type),
                    Some(ValueType::Reference(_))
                ) || guard.is_some_and(|guard| std::ptr::eq(guard, **expression))
            })
            .find_map(|expression| self.unadmitted_clock_read(claim, expression));
        // FR-230 "Clock constraints and guards": a threshold is a value the
        // measure is compared with, never an atomic clock constraint, so a
        // clock read there, through any binder a predicate reads one by, is
        // a read outside a constraint.
        predicate.or_else(|| {
            thresholds.iter().find_map(|threshold| {
                let span = self.clock_read(claim, threshold)?;
                Some(SemanticCheckRefusal {
                    location: claim.location(threshold).ok()?,
                    cause: Box::new(CheckCause::Temporal(Edge::new(
                        TemporalCause::ClockReadOutsideConstraint { span },
                    ))),
                })
            })
        })
    }

    /// `unsupported_construct`/`not-yet-implemented` at the first clock read
    /// of `expression`, at a position that admits none.
    #[implements("FR-254-AC-15")]
    fn unadmitted_clock_read(
        &self,
        claim: &ClaimCx<'_>,
        expression: &ExpressionForm,
    ) -> Option<SemanticCheckRefusal> {
        let span = self.clock_read(claim, expression)?;
        Some(SemanticCheckRefusal {
            location: claim.location(expression).ok()?,
            cause: Box::new(CheckCause::TimedNotChecked {
                construct: super::super::refusal::TimedConstruct::ClockReadingPredicate,
                span,
            }),
        })
    }

    /// The span of the first clock read of `expression`, through the claim's
    /// `over` binder, its `on each` binder or a population binder.
    fn clock_read(&self, claim: &ClaimCx<'_>, expression: &ExpressionForm) -> Option<Span> {
        let subject = claim.subject;
        let model = self.input.models.iter().find(|model| {
            model.alias() == Some(subject.alias.as_str())
                && model.selection().identity == subject.package.identity
        })?;
        let object_of = |value_type: &ValueType| match value_type {
            ValueType::Reference(object) => Some(object.clone()),
            _ => None,
        };
        let mut binders: Vec<(String, EffectiveId)> = claim
            .over
            .and_then(|over| Some((over.name.clone(), object_of(&over.value_type)?)))
            .into_iter()
            .collect();
        // The `on each` binder is read by the guard and by a threshold.
        if let ActivationForm::Each { parameter, when } = &claim.form.activation {
            let guards = when
                .as_ref()
                .is_some_and(|guard| std::ptr::eq(guard, expression));
            let threshold = claim_thresholds(claim.form)
                .iter()
                .any(|threshold| std::ptr::eq(*threshold, expression));
            if guards || threshold {
                binders.extend(
                    super::super::type_form::resolve_form(
                        &self.input.scope.for_declaration(claim.claim()),
                        &parameter.value_type,
                    )
                    .ok()
                    .and_then(|value_type| {
                        Some((parameter.name.name.clone(), object_of(&value_type)?))
                    }),
                );
            }
        }
        // Without an `over` binder a claim reads objects only through a
        // population binder (`exists d in M::calls: d.x >= 2 ms`), which the
        // detector reads against any object type of the model.
        let population = model
            .named_populations()
            .find_map(|population| population.members.first().cloned());
        let read = |binder: Option<&str>, object: &EffectiveId| {
            super::super::timed_model::first_clock_read_of_binder(
                expression,
                binder,
                model,
                self.input.models,
                self.input.clock_reading,
                self.input.scope,
                object,
            )
        };
        binders
            .iter()
            .find_map(|(binder, object)| read(Some(binder), object))
            .or_else(|| read(None, population.as_ref()?))
    }

    /// Resolve and type an `on each` trigger and its optional Boolean guard.
    fn activation(
        &mut self,
        claim: &ClaimCx<'_>,
        form: &ActivationForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<ClaimActivation, SemanticCheckRefusal> {
        let ActivationForm::Each { parameter, when } = form else {
            return Ok(ClaimActivation::Origin);
        };
        let value_type = super::super::type_form::resolve_form(
            &self.input.scope.for_declaration(claim.claim()),
            &parameter.value_type,
        )
        .map_err(|error| {
            temporal_refusal(TemporalCause::ParameterType {
                parameter: parameter.name.name.clone(),
                fault: error.fault,
                span: error.span,
            })
        })?;
        let ValueType::Reference(object) = &value_type else {
            return Err(refusal(ProbabilisticCause::OverNotObjectType {
                claim: claim.claim().to_owned(),
                parameter: parameter.name.name.clone(),
                span: parameter.name.span,
            }));
        };
        let admitted = self.input.models.iter().any(|model| {
            model.alias() == Some(claim.subject.alias.as_str())
                && model.selection() == &claim.subject.package
                && model
                    .named_populations()
                    .any(|population| population.members.contains(object))
        });
        if !admitted {
            return Err(refusal(ProbabilisticCause::OverNotObjectType {
                claim: claim.claim().to_owned(),
                parameter: parameter.name.name.clone(),
                span: parameter.name.span,
            }));
        }
        let Some(guard) = when else {
            return Ok(ClaimActivation::Each {
                binder: parameter.name.name.clone(),
                value_type: Box::new(value_type),
                guard: None,
                guard_slots: 0,
                guard_slot_names: Vec::new(),
                guard_normal_form: None,
                package_guard: None,
            });
        };
        let location = claim.location(guard)?;
        let mut bound: Vec<(String, ValueType)> = claim
            .over
            .map(|over| (over.name.clone(), over.value_type.clone()))
            .into_iter()
            .collect();
        bound.push((parameter.name.name.clone(), value_type.clone()));
        let input = self.input;
        let mut typer = Typer::new(
            input.scope,
            input.signatures,
            input.limits,
            nodes,
            ClauseKind::Invariant,
        )
        .with_cancel(Some(input.cancel))
        .with_context(cx.reborrow(input.scope));
        bind_parameters(&mut typer, &bound, &location)?;
        typer.enter_state_clause(StateContext {
            parent_projections: BTreeMap::new(),
            kind: StateClauseKind::Invariant,
            operation: None,
            authored_operation: None,
            self_slot: NO_SLOT,
            result_slot: None,
        });
        let body = typer.infer(&guard.expression, Some(&ValueType::Boolean), &location)?;
        if body.root().value_type() != &ValueType::Boolean {
            return Err(SemanticCheckRefusal::ill_typed(
                &location,
                IllTypedCause::TypeMismatch,
            ));
        }
        let slots = typer.slots();
        let guard_slot_names = typer.slot_names().to_vec();
        let observations = observations_of(body.root(), Observation::Current, bound.len());
        Definedness::new(
            bound.len(),
            input.dispatch_tables,
            &input.scope.dispatch_operations,
        )
        .with_observations(&observations)
        .check(body.root())?;
        Ok(ClaimActivation::Each {
            binder: parameter.name.name.clone(),
            value_type: Box::new(value_type),
            guard_normal_form: Some(encode_predicate(
                &guard.expression,
                Some(parameter.name.name.as_str()),
            )),
            guard: Some(Box::new(body)),
            guard_slots: slots,
            guard_slot_names,
            package_guard: None,
        })
    }

    /// The model the claim is over (FR-186 "Kind and subject"). A name that
    /// is no `model` alias but declares a type is a trace subject, whose
    /// observed statistics are window aggregates (FR-194).
    fn subject(&self, form: &ProbabilisticForm) -> Result<ModelSubjectRef, SemanticCheckRefusal> {
        let alias = form.subject.name.as_str();
        let claim = form.name.name.clone();
        let span = form.subject.span;
        // The model the claim's own unit binds the alias to (FR-480
        // "Selections and imports").
        match self
            .input
            .scope
            .declared_model(self.input.models, &form.name.name, alias)
        {
            Some(model) => Ok(ModelSubjectRef {
                alias: alias.to_owned(),
                package: model.selection().clone(),
            }),
            None if self.input.scope.declares_type(alias) => {
                Err(refusal(ProbabilisticCause::TraceSubject {
                    claim,
                    subject: alias.to_owned(),
                    span,
                }))
            }
            None => Err(refusal(ProbabilisticCause::UnresolvedSubject {
                claim,
                subject: alias.to_owned(),
                span,
            })),
        }
    }

    /// The temporal profile the claim's `using` alias selects.
    fn profile(&self, form: &ProbabilisticForm) -> Result<DefinitionRef, SemanticCheckRefusal> {
        let claim = form.name.name.clone();
        let span = form.profile.span;
        let selection = self
            .input
            .profiles
            .iter()
            .find(|selection| selection.selection.alias == form.profile.alias)
            .ok_or_else(|| {
                refusal(ProbabilisticCause::UnresolvedProfile {
                    claim: claim.clone(),
                    alias: form.profile.alias.clone(),
                    span,
                })
            })?;
        let profile = crate::check::temporal_profile_from_identity(&selection.selection.identity)
            .ok_or_else(|| {
            refusal(ProbabilisticCause::NotTemporalProfile {
                claim: claim.clone(),
                profile: selection.selection.identity.clone(),
                span,
            })
        })?;
        DefinitionRef::new(CLAUSE_PROFILE_AUTHORITY, profile.identity())
            .map_err(|_| broken("profile-identity-valid"))
    }

    /// The claim's scheduler (FR-186 "Kind and subject"): a workload of the
    /// subject's model, or `every scheduler` with its fairness set.
    fn scheduler(
        &self,
        index: usize,
        form: &ProbabilisticForm,
        subject: &ModelSubjectRef,
    ) -> Result<SchedulerCheck, SemanticCheckRefusal> {
        let claim = form.name.name.clone();
        match &form.scheduler {
            SchedulerForm::Workload(name) => {
                let workload = self.model.workload(&name.name).ok_or_else(|| {
                    refusal(ProbabilisticCause::UnresolvedWorkload {
                        claim: claim.clone(),
                        workload: name.name.clone(),
                        span: name.span,
                    })
                })?;
                if !subject.owns_workload(workload) {
                    return Err(refusal(ProbabilisticCause::ForeignWorkload {
                        claim,
                        workload: name.name.clone(),
                        model: workload.model().to_owned(),
                        span: name.span,
                    }));
                }
                Ok((
                    ProbScheduler::Workload(name.name.clone()),
                    Vec::new(),
                    Vec::new(),
                ))
            }
            SchedulerForm::Every { fairness } => {
                let mut set: Vec<FairnessConstraint> = Vec::new();
                let mut declaring: Vec<Option<DeclarationKey>> = Vec::new();
                let mut refused = None;
                for written in fairness {
                    match self.input.operation(
                        &written.operation,
                        Some(&subject.alias),
                        self.input.seen_by(index),
                    ) {
                        Ok((operation, _)) => {
                            let constraint = checked_constraint(
                                written,
                                FairnessOperation::new(
                                    operation.declaring(),
                                    operation.name().to_owned(),
                                ),
                            );
                            if !set.contains(&constraint) {
                                set.push(constraint);
                                declaring.push(operation.declaring_key().cloned());
                            }
                        }
                        Err(fault) => {
                            refused.get_or_insert(refusal(super::model::unresolved(
                                fault,
                                &written.operation,
                            )));
                        }
                    }
                }
                match refused {
                    Some(refused) => Err(refused),
                    None => Ok((ProbScheduler::Every, set, declaring)),
                }
            }
        }
    }

    /// The claim's `over` binding, its type resolved.
    fn over(&self, form: &ProbabilisticForm) -> Result<Option<OverBinding>, SemanticCheckRefusal> {
        let Some(parameter) = &form.over else {
            return Ok(None);
        };
        let value_type = super::super::type_form::resolve_form(
            &self.input.scope.for_declaration(&form.name.name),
            &parameter.value_type,
        )
        .map_err(|error| {
            temporal_refusal(TemporalCause::ParameterType {
                parameter: parameter.name.name.clone(),
                fault: error.fault,
                span: error.span,
            })
        })?;
        if !matches!(value_type, ValueType::Reference(_)) {
            return Err(refusal(ProbabilisticCause::OverNotObjectType {
                claim: form.name.name.clone(),
                parameter: parameter.name.name.clone(),
                span: parameter.name.span,
            }));
        }
        Ok(Some(OverBinding {
            name: parameter.name.name.clone(),
            value_type,
            node: None,
        }))
    }

    /// The confidence parameters the claim states, each an exact rational
    /// under the written-value bound; their ranges were checked with the
    /// form.
    fn confidence(&self, claim: &ClaimCx<'_>) -> Result<Option<Confidence>, SemanticCheckRefusal> {
        use fsl_forms::ConfidenceKey::{Alpha, Beta, Indifference};
        let form = claim.form;
        if form.confidence.is_empty() {
            return Ok(None);
        }
        let value = |key| {
            let item = form
                .confidence
                .iter()
                .find(|item| item.key == key)
                .ok_or_else(|| broken("confidence-states-every-parameter"))?;
            self.exact(claim, &item.value)
        };
        Ok(Some(admit_confidence(
            value(Alpha)?,
            value(Beta)?,
            value(Indifference)?,
        )))
    }

    /// `value` reduced under the written-value bound (FR-185 "Exact values").
    fn exact(
        &self,
        claim: &ClaimCx<'_>,
        value: &ExactValueForm,
    ) -> Result<Rational, SemanticCheckRefusal> {
        let location = claim.exact_location(value)?;
        let ceiling = self.input.limits.rational_bits();
        exact::value(value, ceiling)
            .map_err(|fault| exact_refusal(fault, ceiling, value.span, location))
    }

    /// The claim's form, typed. Every refusal goes onto `refusals`.
    fn form(
        &mut self,
        claim: &ClaimCx<'_>,
        profile: Option<&DefinitionRef>,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) -> Option<ProbForm> {
        match &claim.form.body {
            ProbabilisticBody::Probability {
                op,
                threshold,
                event,
            } => {
                let bound = keep(refusals, self.exact(claim, threshold))
                    .map(|bound| Bound::new(*op, bound));
                if let (EventForm::Temporal(formula), true) = (event, is_infinite(profile)) {
                    if let Some(shape) = reach_shape(formula) {
                        let target = self.reach(claim, formula, shape, cx, nodes, refusals);
                        return Some(ProbForm::Reach {
                            bound: bound?,
                            target: target?,
                        });
                    }
                }
                let event = self.event(claim, profile, event, cx, nodes, refusals);
                Some(ProbForm::Probability {
                    bound: bound?,
                    event: event?,
                })
            }
            ProbabilisticBody::Quantile {
                level,
                measure,
                op,
                threshold,
            } => {
                let q = keep(refusals, self.exact(claim, level));
                let measured = keep(refusals, self.measure(claim, measure, cx, nodes));
                let (measure, measured) = measured?;
                let threshold = keep(
                    refusals,
                    self.threshold(claim, threshold, measured, cx, nodes),
                )
                .map(|value| Bound::new(*op, value));
                Some(ProbForm::Quantile {
                    q: q?,
                    measure,
                    threshold: threshold?,
                })
            }
            ProbabilisticBody::MeanOfFraction {
                fraction,
                op,
                threshold,
            } => {
                let bound = keep(refusals, self.exact(claim, threshold))
                    .map(|bound| Bound::new(*op, bound));
                let fraction = keep(refusals, self.fraction(claim, fraction, cx, nodes));
                Some(ProbForm::MeanOfFraction {
                    bound: bound?,
                    fraction: fraction?,
                })
            }
            ProbabilisticBody::LongRunFraction {
                predicate,
                weighting,
                op,
                threshold,
            } => {
                let bound = keep(refusals, self.exact(claim, threshold))
                    .map(|bound| Bound::new(*op, bound));
                let predicate = keep(refusals, self.predicate(claim, predicate, cx, nodes));
                let weight = keep(refusals, self.weight(claim, weighting.as_ref()));
                Some(ProbForm::LongRunFraction {
                    bound: bound?,
                    predicate: predicate?,
                    weight: weight?,
                })
            }
            ProbabilisticBody::ExpectedUntil {
                quantity,
                target,
                op,
                threshold,
            } => match quantity {
                ExpectedQuantity::Elapsed => {
                    let source = self
                        .input
                        .time_source(&claim.subject.alias, &claim.subject.package.identity)
                        .ok_or_else(|| {
                            refusal(ProbabilisticCause::TimeTypeMismatch {
                                claim: claim.claim().to_owned(),
                                span: root_span(threshold, claim.form.span),
                                reason: TimeTypeMismatchReason::MissingTimeBinding,
                            })
                        });
                    let source = keep(refusals, source);
                    let unit = source.and_then(|source| {
                        match self.input.time_units.target(&source.unit) {
                            Ok(Some(target)) => Some(UnitId::declared(target.unit())),
                            Ok(None) => {
                                refusals.push(broken("expected-elapsed-has-time-unit"));
                                None
                            }
                            Err(_) => {
                                refusals.push(broken("expected-elapsed-time-unit-is-valid"));
                                None
                            }
                        }
                    });
                    let unit = unit?;
                    let until = keep(refusals, self.predicate(claim, target, cx, nodes));
                    let bound = keep(
                        refusals,
                        self.threshold(claim, threshold, Measured::Elapsed(unit), cx, nodes),
                    )
                    .map(|value| Bound::new(*op, value));
                    Some(ProbForm::MeanTime {
                        bound: bound?,
                        until: until?,
                    })
                }
                ExpectedQuantity::Accumulate(name) => {
                    let measured = keep(refusals, self.reward_named(claim, &name.name, name.span));
                    let until = keep(refusals, self.predicate(claim, target, cx, nodes));
                    let (reward, value) = measured?;
                    let bound = keep(
                        refusals,
                        self.threshold(claim, threshold, Measured::Expectation(value), cx, nodes),
                    )
                    .map(|value| Bound::new(*op, value));
                    Some(ProbForm::ExpectedReward {
                        bound: bound?,
                        reward,
                        until: until?,
                    })
                }
            },
        }
    }

    /// An unbounded reachability claim's state predicates (ADR-028 XF-4):
    /// each operand of the one operator is a `holds(P)`. A nested temporal
    /// operator is not a state predicate (FR-195). A constant (`eventually
    /// true`) is refused too, which FR-195 does not say: it has no checked
    /// predicate to label the states with. A judgment call, open for the spec.
    fn reach(
        &mut self,
        claim: &ClaimCx<'_>,
        formula: &TemporalFormulaForm,
        shape: ReachShape,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) -> Option<ReachTarget> {
        let mut predicates = Vec::with_capacity(shape.operands.len());
        for operand in shape.operands {
            match formula.node(*operand) {
                Some(TemporalNodeForm::Holds { condition, .. }) => {
                    predicates.push(keep(refusals, self.predicate(claim, condition, cx, nodes)));
                }
                Some(
                    TemporalNodeForm::Operator(TemporalOperatorForm { span, .. })
                    | TemporalNodeForm::Constant { span, .. },
                ) => {
                    predicates.push(None);
                    refusals.push(refusal(ProbabilisticCause::NotStatePredicate {
                        claim: claim.claim().to_owned(),
                        span: *span,
                    }));
                }
                Some(TemporalNodeForm::AggregateAtom(atom)) => {
                    predicates.push(None);
                    refusals.push(refusal(ProbabilisticCause::NotStatePredicate {
                        claim: claim.claim().to_owned(),
                        span: atom.span,
                    }));
                }
                None => {
                    refusals.push(broken("reach-operand-is-in-the-formula"));
                    return None;
                }
            }
        }
        let mut predicates = predicates.into_iter();
        match (shape.kind, predicates.next()?, predicates.next()) {
            (ReachKind::Eventually, Some(target), None) => Some(ReachTarget::Eventually(target)),
            (ReachKind::Always, Some(target), None) => Some(ReachTarget::Always(target)),
            (ReachKind::Until, Some(left), Some(Some(right))) => {
                Some(ReachTarget::Until(left, right))
            }
            _ => None,
        }
    }

    /// A claim's event (FR-186 "Events and measures").
    fn event(
        &mut self,
        claim: &ClaimCx<'_>,
        profile: Option<&DefinitionRef>,
        event: &EventForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) -> Option<Event> {
        match event {
            EventForm::Temporal(formula) => {
                // A claim whose profile was refused is refused for that alone.
                let timed = profile.and_then(|profile| {
                    (crate::check::temporal_profile_from_identity(profile.identity())
                        == Some(TemporalProfile::Timed))
                    .then_some(())
                });
                let bounded = timed.is_some()
                    || profile.is_none_or(|profile| {
                        crate::check::temporal_profile_from_identity(profile.identity())
                            .is_some_and(TemporalProfile::is_bounded)
                    });
                let reader = if timed.is_some() {
                    let Some(source) = self
                        .input
                        .time_source(&claim.subject.alias, &claim.subject.package.identity)
                    else {
                        // `resolve_claim` already located the timed profile's
                        // missing model-time source at the profile alias.
                        return None;
                    };
                    let target = match self.input.time_units.target(&source.unit) {
                        Ok(Some(target)) => target,
                        _ => {
                            refusals.push(broken("timed-claim-source-has-time-unit"));
                            return None;
                        }
                    };
                    Some(super::super::temporal_clause::timed::TimedReader {
                        declarations: None,
                        units: self.input.time_units,
                        rational_bits: self.input.limits.rational_bits(),
                        target,
                        unit_free: false,
                    })
                } else {
                    None
                };
                let (formula, horizon, timed_horizon) = self.formula(
                    claim,
                    formula,
                    bounded,
                    reader.as_ref(),
                    cx,
                    nodes,
                    refusals,
                )?;
                Some(Event::Formula {
                    formula,
                    horizon,
                    timed_horizon,
                })
            }
            EventForm::Compare {
                measure,
                op,
                threshold,
            } => {
                let measured = keep(refusals, self.measure(claim, measure, cx, nodes));
                let (measure, measured) = measured?;
                let value = keep(
                    refusals,
                    self.threshold(claim, threshold, measured, cx, nodes),
                )?;
                Some(Event::Compare {
                    measure,
                    bound: Bound::new(*op, value),
                })
            }
        }
    }

    /// A temporal event: bounded, with only interval operators (ADR-018
    /// TP-2), its horizon and the predicate of each `holds` atom.
    #[allow(clippy::too_many_arguments)] // these are the checker inputs and output accumulators
    #[implements("FR-194-AC-4")]
    fn formula(
        &mut self,
        claim: &ClaimCx<'_>,
        formula: &TemporalFormulaForm,
        bounded: bool,
        timed_reader: Option<&super::super::temporal_clause::timed::TimedReader<'_>>,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
        refusals: &mut Vec<SemanticCheckRefusal>,
    ) -> Option<(CheckedTemporalFormula, u64, Option<Rational>)> {
        let mut causes: Vec<TemporalCause> = Vec::new();
        if timed_reader.is_some() {
            for (_, node) in formula.iter() {
                let fsl_forms::TemporalNodeForm::Operator(operator) = node else {
                    continue;
                };
                if !super::super::temporal_clause::is_temporal(operator.operator) {
                    continue;
                }
                match &operator.interval {
                    None => causes.push(TemporalCause::MissingInterval {
                        span: operator.operator_span,
                    }),
                    Some(fsl_forms::OperatorInterval::Timed(interval))
                        if matches!(&interval.upper, fsl_forms::TimedUpper::Open) =>
                    {
                        causes.push(TemporalCause::OpenInterval {
                            span: interval.span,
                        })
                    }
                    _ => {}
                }
            }
            if !causes.is_empty() {
                refusals.extend(causes.into_iter().map(temporal_refusal));
                return None;
            }
        }
        let reading = match timed_reader {
            Some(reader) => IntervalReading::Timed(reader),
            None => IntervalReading::Steps { bounded: true },
        };
        let operators = match checked_operators(formula, &reading, &mut causes) {
            Ok((operators, _)) => operators,
            Err(_) => {
                refusals.push(broken("event-operators-checked"));
                return None;
            }
        };
        for (_, node) in formula.iter() {
            if let TemporalNodeForm::AggregateAtom(atom) = node {
                // A probabilistic event is checked over its model subject.
                // Aggregates over that subject have no checked aggregate
                // payload for package emission; refuse them here instead of
                // letting the lowerer report a missing typed term.
                causes.push(TemporalCause::AggregateModelSubject {
                    span: atom.term.span,
                });
            }
        }
        if timed_reader.is_some() && formula.iter().any(|(_, node)| {
            matches!(
                node,
                TemporalNodeForm::Operator(operator)
                    if matches!(operator.operator, TemporalOperator::Eventually
                        | TemporalOperator::Always
                        | TemporalOperator::Until
                        | TemporalOperator::Since
                        | TemporalOperator::Release
                        | TemporalOperator::Triggered
                        | TemporalOperator::Once
                        | TemporalOperator::Historically)
                        && !matches!(operator.interval, Some(fsl_forms::OperatorInterval::Timed(_)))
            )
        }) {
            let span = formula
                .iter()
                .find_map(|(_, node)| match node {
                    TemporalNodeForm::Operator(operator)
                        if matches!(
                            operator.operator,
                            TemporalOperator::Eventually
                                | TemporalOperator::Always
                                | TemporalOperator::Until
                                | TemporalOperator::Since
                                | TemporalOperator::Release
                                | TemporalOperator::Triggered
                                | TemporalOperator::Once
                                | TemporalOperator::Historically
                        ) && !matches!(
                            operator.interval,
                            Some(fsl_forms::OperatorInterval::Timed(_))
                        ) =>
                    {
                        Some(operator.span)
                    }
                    _ => None,
                })
                .unwrap_or(claim.form.span);
            refusals.push(refusal(ProbabilisticCause::UnboundedEvent {
                claim: claim.claim().to_owned(),
                span,
            }));
            return None;
        }
        let root = match formula.node(formula.root()) {
            Some(TemporalNodeForm::Operator(operator)) => operator.span,
            Some(
                TemporalNodeForm::Holds { span, .. } | TemporalNodeForm::Constant { span, .. },
            ) => *span,
            Some(TemporalNodeForm::AggregateAtom(atom)) => atom.span,
            None => claim.form.span,
        };
        if !bounded {
            refusals.push(refusal(ProbabilisticCause::UnboundedEvent {
                claim: claim.claim().to_owned(),
                span: root,
            }));
        }
        let before = refusals.len();
        for cause in causes {
            if !bounded
                && matches!(
                    cause,
                    TemporalCause::MissingInterval { .. } | TemporalCause::OpenInterval { .. }
                )
            {
                // The infinite-profile refusal above already names the whole
                // unbounded event; do not add a duplicate interval refusal.
                continue;
            }
            // Bounded and timed profiles own operator-form admission.
            // Match temporal-clause diagnostics before probabilistic
            // event boundedness is considered.
            refusals.push(temporal_refusal(cause));
        }
        let mut conditions = BTreeMap::new();
        for (id, node) in formula.iter() {
            let TemporalNodeForm::Holds { condition, .. } = node else {
                continue;
            };
            // A formula's atom is a term of the `temporal` node, which has no
            // package form for a clock read (FSpec FR-640 admits a
            // `clock_predicate` at its claim body positions alone).
            if let Some(refused) = self.unadmitted_clock_read(claim, condition) {
                refusals.push(refused);
                continue;
            }
            if let Some(predicate) = keep(refusals, self.predicate(claim, condition, cx, nodes)) {
                conditions.insert(id.index(), predicate);
            }
        }
        if refusals.len() > before || !bounded {
            return None;
        }
        let intervals = operators
            .iter()
            .map(|operator| (operator.node, operator.interval.clone()))
            .collect();
        let checked = match build_formula(formula, &intervals) {
            Ok(checked) => checked,
            Err(_) => {
                refusals.push(broken("event-formula-built"));
                return None;
            }
        };
        let horizon = if timed_reader.is_some() {
            0
        } else {
            match horizon(formula) {
                Ok(horizon) => horizon,
                Err(HorizonFault::Overflow { span, deepest, own }) => {
                    let operator = formula.iter().find_map(|(id, node)| match node {
                        TemporalNodeForm::Operator(operator) if operator.operator_span == span => {
                            Some(id.index())
                        }
                        _ => None,
                    });
                    refusals.push(match operator {
                        Some(operator) => super::horizon_refusal(
                            u128::from(deepest) + u128::from(own),
                            site_location(claim.index, Site::Operator(operator)),
                        ),
                        None => broken("overflowing-operator-is-in-the-event"),
                    });
                    return None;
                }
                Err(HorizonFault::Broken(invariant)) => {
                    refusals.push(broken(invariant));
                    return None;
                }
            }
        };
        let timed_horizon = if timed_reader.is_some() {
            match Self::timed_formula_horizon(&checked) {
                Some(horizon) => Some(horizon),
                None => {
                    refusals.push(broken("timed-formula-horizon-is-in-the-formula"));
                    return None;
                }
            }
        } else {
            None
        };
        Some((
            CheckedTemporalFormula {
                formula: checked,
                conditions,
                normal_form: Some(encode_event(formula, claim.binder())),
            },
            horizon,
            timed_horizon,
        ))
    }

    /// A timed formula's greatest reachable timestamp: the maximum sum of
    /// interval upper bounds along one root-to-leaf operand path. Boolean
    /// branches contribute their furthest path, not the sum of sibling paths.
    fn timed_formula_horizon(formula: &CheckedFormula) -> Option<Rational> {
        let nodes = formula.nodes();
        let mut reach = vec![Rational::from_integer(Integer::zero()); nodes.len()];
        for (index, node) in nodes.iter().enumerate().rev() {
            let own = match node {
                FormulaNode::Unary {
                    interval: Some(CheckedInterval::Timed(interval)),
                    ..
                }
                | FormulaNode::Binary {
                    interval: Some(CheckedInterval::Timed(interval)),
                    ..
                } => interval.upper().unwrap_or(interval.lower()).clone(),
                _ => Rational::from_integer(Integer::zero()),
            };
            let deepest = node
                .operands()
                .map(|operand| reach.get(operand.index()).cloned())
                .collect::<Option<Vec<_>>>()?
                .into_iter()
                .max()
                .unwrap_or_else(|| Rational::from_integer(Integer::zero()));
            *reach.get_mut(index)? = deepest.add(&own);
        }
        reach.get(formula.root().index()).cloned()
    }

    /// A bounded measure, and what its threshold is measured in.
    fn measure(
        &mut self,
        claim: &ClaimCx<'_>,
        measure: &MeasureForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<(BoundedMeasure, Measured), SemanticCheckRefusal> {
        match measure {
            MeasureForm::Accumulate {
                reward,
                window,
                span: _,
            } => {
                let (name, value) = self.reward_named(claim, &reward.name, reward.span)?;
                let (from, until, within, timed_within) = self.window(claim, window, cx, nodes)?;
                Ok((
                    BoundedMeasure::Accumulate {
                        reward: name,
                        from: Box::new(from),
                        until: Box::new(until),
                        within,
                        timed_within,
                    },
                    Measured::Reward(value),
                ))
            }
            MeasureForm::Steps { window, span: _ } => {
                let (from, until, within, timed_within) = self.window(claim, window, cx, nodes)?;
                Ok((
                    BoundedMeasure::Steps {
                        from: Box::new(from),
                        until: Box::new(until),
                        within,
                        timed_within,
                    },
                    Measured::Steps,
                ))
            }
            MeasureForm::Elapsed { window, span } => {
                let source = self
                    .input
                    .time_source(&claim.subject.alias, &claim.subject.package.identity)
                    .ok_or_else(|| {
                        refusal(ProbabilisticCause::TimeTypeMismatch {
                            claim: claim.claim().to_owned(),
                            span: *span,
                            reason: TimeTypeMismatchReason::MissingTimeBinding,
                        })
                    })?;
                let target = self
                    .input
                    .time_units
                    .target(&source.unit)
                    .map_err(|cause| {
                        temporal_refusal(TemporalCause::TimeQuantity {
                            cause: Box::new(cause),
                            span: *span,
                        })
                    })?
                    .ok_or_else(|| broken("elapsed-time-source-has-time-unit"))?;
                let within = match &window.within {
                    HorizonForm::Quantity(quantity) => {
                        let magnitude = super::exact_value(
                            &quantity.magnitude,
                            self.input.limits.rational_bits(),
                        )
                        .map_err(|_| broken("elapsed-horizon-is-within-rational-limit"))?;
                        self.input
                            .time_units
                            .convert(&magnitude, &quantity.unit.name, &target)
                            .map_err(|cause| {
                                temporal_refusal(TemporalCause::TimeQuantity {
                                    cause: Box::new(cause),
                                    span: quantity.unit.span,
                                })
                            })?
                    }
                    HorizonForm::Steps(steps) => {
                        return Err(refusal(ProbabilisticCause::TimeTypeMismatch {
                            claim: claim.claim().to_owned(),
                            span: steps.span,
                            reason: TimeTypeMismatchReason::IncompatiblePosition,
                        }));
                    }
                };
                let from = self.predicate(claim, &window.from, cx, nodes)?;
                let until = self.predicate(claim, &window.until, cx, nodes)?;
                Ok((
                    BoundedMeasure::Elapsed {
                        span: *span,
                        from: Box::new(from),
                        until: Box::new(until),
                        within,
                    },
                    Measured::Elapsed(UnitId::declared(target.unit())),
                ))
            }
            MeasureForm::Fraction(fraction) => Ok((
                BoundedMeasure::Fraction(self.fraction(claim, fraction, cx, nodes)?),
                Measured::Fraction,
            )),
        }
    }

    /// `from holds(A) until holds(B) within h`.
    fn window(
        &mut self,
        claim: &ClaimCx<'_>,
        window: &MeasureWindowForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<(CheckedPredicate, CheckedPredicate, u64, Option<Rational>), SemanticCheckRefusal>
    {
        let from = self.predicate(claim, &window.from, cx, nodes);
        let until = self.predicate(claim, &window.until, cx, nodes);
        let within = self.steps(claim, &window.within);
        let (within, timed_within) = within?;
        Ok((from?, until?, within, timed_within))
    }

    /// `fraction holds(P) over [0, h] [weighted by R]`.
    fn fraction(
        &mut self,
        claim: &ClaimCx<'_>,
        fraction: &FractionForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<FractionMeasure, SemanticCheckRefusal> {
        let predicate = self.predicate(claim, &fraction.predicate, cx, nodes);
        let window = self.steps(claim, &fraction.horizon);
        let weight = self.weight(claim, fraction.weighting.as_ref());
        let (window, timed_window) = window?;
        Ok(FractionMeasure {
            predicate: predicate?,
            window,
            timed_window,
            weight: weight?,
        })
    }

    /// A window's upper end: a step count or a time duration on a timed model.
    fn steps(
        &self,
        claim: &ClaimCx<'_>,
        horizon: &HorizonForm,
    ) -> Result<(u64, Option<Rational>), SemanticCheckRefusal> {
        match horizon {
            // FSpec FR-640 rule 7.3: a window over a timed subject is a time
            // quantity, so a step count there has no spelling.
            HorizonForm::Steps(steps) => {
                if self
                    .input
                    .time_source(&claim.subject.alias, &claim.subject.package.identity)
                    .is_some()
                {
                    return Err(refusal(ProbabilisticCause::TimeTypeMismatch {
                        claim: claim.claim().to_owned(),
                        span: steps.span,
                        reason: TimeTypeMismatchReason::IncompatiblePosition,
                    }));
                }
                Ok((steps.value, None))
            }
            HorizonForm::Quantity(quantity) => {
                let source = self
                    .input
                    .time_source(&claim.subject.alias, &claim.subject.package.identity)
                    .ok_or_else(|| {
                        refusal(ProbabilisticCause::TimeTypeMismatch {
                            claim: claim.claim().to_owned(),
                            span: quantity.span,
                            reason: TimeTypeMismatchReason::MissingTimeBinding,
                        })
                    })?;
                let target = self
                    .input
                    .time_units
                    .target(&source.unit)
                    .map_err(|cause| {
                        temporal_refusal(TemporalCause::TimeQuantity {
                            cause: Box::new(cause),
                            span: quantity.unit.span,
                        })
                    })?
                    .ok_or_else(|| broken("timed-window-source-has-time-unit"))?;
                let magnitude =
                    super::exact_value(&quantity.magnitude, self.input.limits.rational_bits())
                        .map_err(|_| broken("timed-window-magnitude-is-within-rational-limit"))?;
                let duration = self
                    .input
                    .time_units
                    .convert(&magnitude, &quantity.unit.name, &target)
                    .map_err(|cause| {
                        temporal_refusal(TemporalCause::TimeQuantity {
                            cause: Box::new(cause),
                            span: quantity.unit.span,
                        })
                    })?;
                Ok((0, Some(duration)))
            }
        }
    }

    /// Resolve a `weighted by R` or `weighted by delay` clause.
    ///
    /// `delay` is a time weighting only for a subject with a model-time
    /// binding; resolve it before looking for a reward with that name.
    #[ix_trace_rs::string_edge]
    fn weight(
        &self,
        claim: &ClaimCx<'_>,
        weighting: Option<&WeightingForm>,
    ) -> Result<Option<Weighting>, SemanticCheckRefusal> {
        weighting
            .map(|weighting| {
                if weighting.name.name == "delay" {
                    self.input
                        .time_source(&claim.subject.alias, &claim.subject.package.identity)
                        .ok_or_else(|| {
                            refusal(ProbabilisticCause::TimeTypeMismatch {
                                claim: claim.claim().to_owned(),
                                span: weighting.name.span,
                                reason: TimeTypeMismatchReason::MissingTimeBinding,
                            })
                        })?;
                    Ok(Weighting::Delay)
                } else {
                    self.reward_named(claim, &weighting.name.name, weighting.name.span)
                        .map(|(name, _)| Weighting::Reward(name))
                }
            })
            .transpose()
    }

    /// The reward `name`: one the subject's model declares on at least one
    /// operation. Every declaration of it has one value type.
    fn reward_named(
        &self,
        claim: &ClaimCx<'_>,
        name: &str,
        span: Span,
    ) -> Result<(Identifier, RewardValue), SemanticCheckRefusal> {
        let mut declared = self
            .model
            .rewards
            .iter()
            .filter(|reward| {
                reward.name() == name
                    && claim
                        .subject
                        .owns_operation(reward.operation().model(), reward.operation().key())
            })
            .map(|reward| match reward.value_type() {
                ValueType::Quantity(unit) => RewardValue::Quantity(unit.clone()),
                _ => RewardValue::Integer,
            });
        let Some(value) = declared.next() else {
            return Err(refusal(ProbabilisticCause::UnresolvedReward {
                claim: claim.claim().to_owned(),
                reward: name.to_owned(),
                span,
            }));
        };
        if declared.any(|other| other != value) {
            return Err(refusal(ProbabilisticCause::AmbiguousReward {
                claim: claim.claim().to_owned(),
                reward: name.to_owned(),
                span,
            }));
        }
        let identifier = Identifier::new(name).map_err(|_| broken("reward-name-is-identifier"))?;
        Ok((identifier, value))
    }

    /// A state predicate, `holds(P)`'s `P`: a Boolean clause over the claim's
    /// `over` parameter, typed as an invariant body is, reading no `self`.
    #[implements("FR-204-AC-19")]
    #[implements("FR-254-AC-14")]
    fn predicate(
        &mut self,
        claim: &ClaimCx<'_>,
        expression: &ExpressionForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<CheckedPredicate, SemanticCheckRefusal> {
        let location = claim.location(expression)?;
        let bound = predicate_binders(claim);
        if let Some(parts) = self.clock_parts(claim, expression, cx)? {
            let mut checked = Vec::with_capacity(parts.len());
            for part in parts {
                let data = match &part.data {
                    None => None,
                    Some(data) => Some(Box::new(self.data_predicate(
                        claim,
                        data,
                        location.clone(),
                        cx,
                        nodes,
                    )?)),
                };
                checked.push(ClaimClockPart {
                    data,
                    clocks: part
                        .clocks
                        .into_iter()
                        .map(super::super::timed_model::ClockConstraintDraft::into_pair)
                        .collect(),
                });
            }
            return Ok(CheckedPredicate {
                body: PredicateBody::Clocked,
                slots: bound.len(),
                slot_names: bound.into_iter().map(|(name, _)| name).collect(),
                normal_form: Some(encode_predicate(&expression.expression, claim.binder())),
                clock: Some(checked),
            });
        }
        self.data_predicate(claim, expression, location, cx, nodes)
    }

    /// The disjunctive form of `expression` over the `over` object's clocks
    /// when it reads a clock, `None` when it reads none.
    #[implements("FR-254-AC-14")]
    fn clock_parts(
        &mut self,
        claim: &ClaimCx<'_>,
        expression: &ExpressionForm,
        cx: &mut CheckContext<'_, Scope>,
    ) -> Result<Option<Vec<ClaimPartDraft>>, SemanticCheckRefusal> {
        let input = self.input;
        let Some(over) = claim.over else {
            return Ok(None);
        };
        let ValueType::Reference(context) = &over.value_type else {
            return Ok(None);
        };
        let Some(model) = input.models.iter().find(|model| {
            model.alias() == Some(claim.subject.alias.as_str())
                && model.selection().identity == claim.subject.package.identity
        }) else {
            return Ok(None);
        };
        let request = ClaimClockInput {
            form: expression,
            binder: &over.name,
            context,
            alias: &claim.subject.alias,
            model,
            models: input.models,
            clock_reading: input.clock_reading,
            scope: input.scope,
            units: input.time_units,
            source: input.time_source(&claim.subject.alias, &claim.subject.package.identity),
            rational_bits: input.limits.rational_bits(),
            nodes: input.limits.nodes(),
            locate: &|_| None,
        };
        let location = claim.location(expression)?;
        claim_clock_parts(&request, cx.meter).map_err(|cause| SemanticCheckRefusal {
            location,
            cause: Box::new(cause),
        })
    }

    /// The Boolean predicate `form` over the claim's binders, typed at
    /// `location`.
    fn data_predicate(
        &mut self,
        claim: &ClaimCx<'_>,
        form: &ExpressionForm,
        location: Location,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<CheckedPredicate, SemanticCheckRefusal> {
        let bound = predicate_binders(claim);
        let input = self.input;
        let named = NamedScope::of(
            input.models,
            input.scope,
            input.seen_by(claim.index).source(),
        )
        .of_alias(&claim.subject.alias);
        let mut typer = Typer::new(
            input.scope,
            input.signatures,
            input.limits,
            nodes,
            ClauseKind::Invariant,
        )
        .with_cancel(Some(input.cancel))
        .with_context(cx.reborrow(input.scope))
        .with_named_populations(named);
        bind_parameters(&mut typer, &bound, &location)?;
        typer.enter_state_clause(StateContext {
            parent_projections: BTreeMap::new(),
            kind: StateClauseKind::Invariant,
            operation: None,
            authored_operation: None,
            self_slot: NO_SLOT,
            result_slot: None,
        });
        let body = typer.infer(&form.expression, Some(&ValueType::Boolean), &location)?;
        if body.root().value_type() != &ValueType::Boolean {
            return Err(SemanticCheckRefusal {
                location,
                cause: Box::new(CheckCause::NonBooleanRoot),
            });
        }
        let slots = typer.slots();
        let slot_names = typer.slot_names().to_vec();
        let observations = observations_of(body.root(), Observation::Current, bound.len());
        Definedness::new(
            bound.len(),
            input.dispatch_tables,
            &input.scope.dispatch_operations,
        )
        .with_observations(&observations)
        .check(body.root())?;
        Ok(CheckedPredicate {
            body: PredicateBody::Source(body),
            slots,
            slot_names,
            normal_form: Some(encode_predicate(&form.expression, claim.binder())),
            clock: None,
        })
    }

    /// A comparison's threshold, a literal of the type of what it bounds
    /// (FR-186 "Events and measures", "Thresholds and units"). A quantity in
    /// another unit of the reward's dimension converts exactly (FSpec
    /// FR-142); one of another dimension refuses.
    #[implements("FR-480-AC-20")]
    fn threshold(
        &mut self,
        claim: &ClaimCx<'_>,
        expression: &ExpressionForm,
        measured: Measured,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<Rational, SemanticCheckRefusal> {
        let location = claim.location(expression)?;
        let span = root_span(expression, claim.form.span);
        let input = self.input;
        let decimal_hint = match (&measured, expression.expression.root_node()) {
            (
                Measured::Expectation(_),
                ExprNode::DecimalValue {
                    coefficient, scale, ..
                },
            ) => Some(ValueType::Decimal(
                DecimalType::new(
                    coefficient.clone(),
                    coefficient.clone(),
                    u64::from(*scale),
                    u64::from(*scale),
                    RoundingMode::Exact,
                )
                .map_err(|_| broken("expected-decimal-domain-is-valid"))?,
            )),
            _ => None,
        };
        let hint = match decimal_hint {
            Some(hint) => Some(hint),
            None => match measured {
                Measured::Fraction | Measured::Expectation(_) => Some(
                    fraction_type(self.input.limits.rational_bits())
                        .ok_or_else(|| broken("fraction-type-valid"))?,
                ),
                Measured::Steps | Measured::Elapsed(_) | Measured::Reward(_) => None,
            },
        };
        let body = input
            .typer(nodes, cx, input.seen_by(claim.index))
            .infer(&expression.expression, hint.as_ref(), &location)
            // A `rational(n, d)` has no type to take where the measure is
            // not a fraction: that is a threshold of the wrong type.
            .map_err(|refused| match refused.cause.as_ref() {
                CheckCause::IllTyped(IllTypedCause::AmbiguousLiteral) => {
                    SemanticCheckRefusal::ill_typed(&location, IllTypedCause::TypeMismatch)
                }
                _ => refused,
            })?;
        let mismatch = || SemanticCheckRefusal::ill_typed(&location, IllTypedCause::TypeMismatch);
        let Some(literal) = literal(body.root()) else {
            return Err(refusal(ProbabilisticCause::ThresholdNotLiteral {
                claim: claim.claim().to_owned(),
                span,
            }));
        };
        match (measured, literal.0) {
            (Measured::Steps | Measured::Reward(RewardValue::Integer), Value::Integer(steps))
                if !steps.is_negative() =>
            {
                Ok(Rational::from_integer(steps))
            }
            (Measured::Fraction, value) => {
                let rational = match value {
                    Value::Rational(rational) => rational,
                    Value::Decimal(decimal) => decimal.representation().to_rational(),
                    Value::Integer(integer) => Rational::from_integer(integer),
                    _ => return Err(mismatch()),
                };
                let above_zero = !rational.is_zero() && !rational.numerator().is_negative();
                if above_zero && rational.numerator() < rational.denominator() {
                    Ok(rational)
                } else {
                    Err(refusal(ProbabilisticCause::FractionBound {
                        claim: claim.claim().to_owned(),
                        span,
                    }))
                }
            }
            (Measured::Expectation(RewardValue::Integer), value) => match value {
                Value::Rational(rational) => Ok(rational),
                Value::Decimal(_) => {
                    let ExprNode::DecimalValue {
                        coefficient, scale, ..
                    } = expression.expression.root_node()
                    else {
                        return Err(broken("decimal-threshold-is-a-decimal-literal"));
                    };
                    let value = ExactValueForm {
                        kind: ExactValueKind::Decimal,
                        first: coefficient.clone(),
                        second: Integer::from(u64::from(*scale)),
                        span,
                    };
                    exact::value(&value, self.input.limits.rational_bits()).map_err(|fault| {
                        exact_refusal(
                            fault,
                            self.input.limits.rational_bits(),
                            span,
                            location.clone(),
                        )
                    })
                }
                Value::Integer(integer) => Ok(Rational::from_integer(integer)),
                Value::Quantity(quantity) => {
                    Err(self.unit_mismatch(claim, quantity.unit().clone(), None, span))
                }
                _ => Err(mismatch()),
            },
            (
                Measured::Reward(RewardValue::Quantity(unit))
                | Measured::Expectation(RewardValue::Quantity(unit)),
                Value::Quantity(quantity),
            ) => self.convert(claim, &quantity, unit, span, cx, &location),
            (Measured::Elapsed(unit), Value::Quantity(quantity)) => {
                self.convert(claim, &quantity, unit, span, cx, &location)
            }
            (Measured::Reward(RewardValue::Integer), Value::Quantity(quantity)) => {
                Err(self.unit_mismatch(claim, quantity.unit().clone(), None, span))
            }
            _ => Err(mismatch()),
        }
    }

    /// `quantity` in the reward's `unit`, exactly.
    fn convert(
        &self,
        claim: &ClaimCx<'_>,
        quantity: &Quantity,
        unit: UnitId,
        span: Span,
        cx: &mut CheckContext<'_, Scope>,
        location: &Location,
    ) -> Result<Rational, SemanticCheckRefusal> {
        let units = self.input.scope.types().units();
        let (Some(from), Some(target)) = (units.resolve(quantity), units.get(unit.clone())) else {
            return Err(broken("threshold-units-declared"));
        };
        if !from.unit().converts_to(target) {
            return Err(self.unit_mismatch(claim, quantity.unit().clone(), Some(unit), span));
        }
        normalized_quantity_threshold(from, target, cx.meter, location)
    }

    /// A threshold whose dimension is not the reward's, naming both.
    fn unit_mismatch(
        &self,
        claim: &ClaimCx<'_>,
        threshold: UnitId,
        reward: Option<UnitId>,
        span: Span,
    ) -> SemanticCheckRefusal {
        refusal(ProbabilisticCause::UnitMismatch {
            claim: claim.claim().to_owned(),
            threshold: self.dimension_name(Some(threshold)),
            reward: self.dimension_name(reward),
            span,
        })
    }

    /// The name of `unit`'s dimension, or `dimensionless`.
    fn dimension_name(&self, unit: Option<UnitId>) -> String {
        let units = self.input.scope.types().units();
        unit.and_then(|unit| match units.get(unit)? {
            filament_semantic_value::quantity::QuantityUnit::Declared(declared) => {
                let node = units.nominal_node(&declared.dimension_node())?;
                node.declaration.qualified_declaration.last().cloned()
            }
            filament_semantic_value::quantity::QuantityUnit::Compound(_) => None,
        })
        .unwrap_or_else(|| "dimensionless".to_owned())
    }

    /// The claim's normal form: what its S4 claim node will be keyed over.
    fn normal_form(
        &self,
        claim: &ClaimCx<'_>,
        profile: &DefinitionRef,
        scheduler: &ProbScheduler,
        (fairness, activation): (&[FairnessConstraint], &ClaimActivation),
        form: &ProbForm,
        confidence: Option<&Confidence>,
    ) -> Result<ClaimNormalForm, SemanticCheckRefusal> {
        let subject = &claim.subject.package;
        let text = |text: &str| text.as_bytes().to_vec();
        let subject = node_bytes(
            b"subject",
            &[text(&claim.subject.alias), text(&subject.identity)],
        );
        let profile = node_bytes(
            b"profile",
            &[text(profile.authority()), text(profile.identity())],
        );
        let scheduler = match scheduler {
            ProbScheduler::Workload(name) => self.workload_bytes(name)?,
            ProbScheduler::Every => node_bytes(b"every", &[]),
        };
        let mut fairness: Vec<Vec<u8>> = fairness
            .iter()
            .map(|constraint| self.fairness_bytes(claim.subject, constraint))
            .collect::<Result<_, _>>()?;
        fairness.sort();
        // The binder's name is not content: the predicates encode it as a
        // binder, and only its type is bound here.
        let over = match claim.over {
            None => node_bytes(b"no-over", &[]),
            Some(over) => node_bytes(b"over", &[self.type_bytes(&over.value_type)?]),
        };
        let activation = match activation {
            ClaimActivation::Origin => node_bytes(b"origin", &[]),
            ClaimActivation::Each {
                value_type,
                guard_normal_form,
                ..
            } => node_bytes(
                b"each",
                &[
                    self.type_bytes(value_type)?,
                    guard_normal_form
                        .clone()
                        .unwrap_or_else(|| node_bytes(b"no-guard", &[])),
                ],
            ),
        };
        let confidence = confidence.map_or_else(
            || node_bytes(b"no-confidence", &[]),
            |confidence| {
                node_bytes(
                    b"confidence",
                    &[
                        rational_bytes(&confidence.alpha()),
                        rational_bytes(&confidence.beta()),
                        rational_bytes(&confidence.indifference()),
                    ],
                )
            },
        );
        Ok(ClaimNormalForm(node_bytes(
            b"probabilistic-satisfaction",
            &[
                subject,
                profile,
                scheduler,
                node_bytes(b"fairness", &fairness),
                over,
                activation,
                self.form_bytes(claim.subject, form)?,
                confidence,
            ],
        )))
    }

    /// A workload's content: its name, its model and each weight, the
    /// weights in operation order (the order they are written in is not
    /// content).
    fn workload_bytes(&self, name: &str) -> Result<Vec<u8>, SemanticCheckRefusal> {
        let workload = self
            .model
            .workload(name)
            .ok_or_else(|| broken("claim-workload-is-recorded"))?;
        let mut weights: Vec<Vec<u8>> = workload
            .weights()
            .iter()
            .map(|(operation, weight)| {
                node_bytes(
                    b"weight",
                    &[
                        operation.key().node.as_bytes().to_vec(),
                        rational_bytes(weight),
                    ],
                )
            })
            .collect();
        weights.sort();
        Ok(node_bytes(
            b"workload",
            &[
                name.as_bytes().to_vec(),
                workload.model().as_bytes().to_vec(),
                node_bytes(b"weights", &weights),
            ],
        ))
    }

    fn fairness_bytes(
        &self,
        subject: &ModelSubjectRef,
        constraint: &FairnessConstraint,
    ) -> Result<Vec<u8>, SemanticCheckRefusal> {
        let operation = constraint.operation();
        let declaring = self
            .input
            .models
            .iter()
            .filter(|model| {
                model.alias() == Some(subject.alias.as_str())
                    && *model.selection() == subject.package
            })
            .find_map(|model| model.declaration_key(operation.declaring_type()))
            .ok_or_else(|| broken("fairness-operation-is-declared"))?;
        let kind: &[u8] = match constraint.kind() {
            FairnessKind::Weak => b"weak",
            FairnessKind::Strong => b"strong",
        };
        let granularity: &[u8] = match constraint.granularity() {
            FairnessGranularity::Whole => b"whole",
            FairnessGranularity::Each => b"each",
        };
        Ok(node_bytes(
            b"constraint",
            &[
                kind.to_vec(),
                granularity.to_vec(),
                declaring.node.as_bytes().to_vec(),
                operation.name().as_bytes().to_vec(),
            ],
        ))
    }

    /// An `over` type's content: an object type, by its declaration in its
    /// model. No other type has an encoding ([`Self::over`] refuses it).
    fn type_bytes(&self, value_type: &ValueType) -> Result<Vec<u8>, SemanticCheckRefusal> {
        let ValueType::Reference(object) = value_type else {
            return Err(broken("over-type-is-an-object-type"));
        };
        let key = self
            .input
            .models
            .iter()
            .find_map(|model| model.declaration_key(object.clone()))
            .ok_or_else(|| broken("over-type-is-declared"))?;
        Ok(node_bytes(b"reference", &[key.node.as_bytes().to_vec()]))
    }

    fn reward_bytes(&self, subject: &ModelSubjectRef, name: &Identifier) -> Vec<u8> {
        let mut operations: Vec<Vec<u8>> = self
            .model
            .rewards
            .iter()
            .filter(|reward| {
                reward.name() == name.as_str()
                    && subject.owns_operation(reward.operation().model(), reward.operation().key())
            })
            .map(|reward| reward.operation().key().node.as_bytes().to_vec())
            .collect();
        operations.sort();
        node_bytes(
            b"reward",
            &[
                name.as_str().as_bytes().to_vec(),
                node_bytes(b"on", &operations),
            ],
        )
    }

    fn weight_bytes(&self, subject: &ModelSubjectRef, weight: Option<&Weighting>) -> Vec<u8> {
        match weight {
            None => node_bytes(b"unweighted", &[]),
            Some(Weighting::Delay) => node_bytes(b"delay", &[]),
            Some(Weighting::Reward(name)) => self.reward_bytes(subject, name),
        }
    }

    fn fraction_bytes(
        &self,
        subject: &ModelSubjectRef,
        fraction: &FractionMeasure,
    ) -> Result<Vec<u8>, SemanticCheckRefusal> {
        let window = fraction.timed_window.as_ref().map_or_else(
            || node_bytes(b"steps", &[fraction.window.to_be_bytes().to_vec()]),
            |time| node_bytes(b"time", &[rational_bytes(time)]),
        );
        Ok(node_bytes(
            b"fraction",
            &[
                fraction.predicate.normal_form_bytes()?,
                window,
                self.weight_bytes(subject, fraction.weight.as_ref()),
            ],
        ))
    }

    fn measure_bytes(
        &self,
        subject: &ModelSubjectRef,
        measure: &BoundedMeasure,
    ) -> Result<Vec<u8>, SemanticCheckRefusal> {
        Ok(match measure {
            BoundedMeasure::Accumulate {
                reward,
                from,
                until,
                within,
                timed_within,
            } => node_bytes(
                b"accumulate",
                &[
                    self.reward_bytes(subject, reward),
                    from.normal_form_bytes()?,
                    until.normal_form_bytes()?,
                    timed_within.as_ref().map_or_else(
                        || node_bytes(b"steps", &[within.to_be_bytes().to_vec()]),
                        |time| node_bytes(b"time", &[rational_bytes(time)]),
                    ),
                ],
            ),
            BoundedMeasure::Steps {
                from,
                until,
                within,
                timed_within,
            } => node_bytes(
                b"steps",
                &[
                    from.normal_form_bytes()?,
                    until.normal_form_bytes()?,
                    timed_within.as_ref().map_or_else(
                        || node_bytes(b"steps", &[within.to_be_bytes().to_vec()]),
                        |time| node_bytes(b"time", &[rational_bytes(time)]),
                    ),
                ],
            ),
            BoundedMeasure::Elapsed {
                from,
                until,
                within,
                ..
            } => node_bytes(
                b"elapsed",
                &[
                    from.normal_form_bytes()?,
                    until.normal_form_bytes()?,
                    rational_bytes(within),
                ],
            ),
            BoundedMeasure::Fraction(fraction) => self.fraction_bytes(subject, fraction)?,
        })
    }

    #[implements("FR-186-AC-4")]
    fn form_bytes(
        &self,
        subject: &ModelSubjectRef,
        form: &ProbForm,
    ) -> Result<Vec<u8>, SemanticCheckRefusal> {
        Ok(match form {
            ProbForm::Probability { bound, event } => {
                let event = match event {
                    Event::Formula {
                        formula, horizon, ..
                    } => node_bytes(
                        b"formula",
                        &[
                            formula.normal_form.clone().ok_or_else(|| {
                                broken("a-package-formula-has-no-source-normal-form")
                            })?,
                            horizon.to_be_bytes().to_vec(),
                        ],
                    ),
                    Event::Compare { measure, bound } => node_bytes(
                        b"compare",
                        &[self.measure_bytes(subject, measure)?, bound.bytes()],
                    ),
                };
                node_bytes(b"probability", &[bound.bytes(), event])
            }
            ProbForm::Quantile {
                q,
                measure,
                threshold,
            } => node_bytes(
                b"quantile",
                &[
                    rational_bytes(q),
                    self.measure_bytes(subject, measure)?,
                    threshold.bytes(),
                ],
            ),
            ProbForm::MeanOfFraction { bound, fraction } => node_bytes(
                b"mean-of-fraction",
                &[bound.bytes(), self.fraction_bytes(subject, fraction)?],
            ),
            ProbForm::LongRunFraction {
                bound,
                predicate,
                weight,
            } => node_bytes(
                b"long-run-fraction",
                &[
                    bound.bytes(),
                    predicate.normal_form_bytes()?,
                    self.weight_bytes(subject, weight.as_ref()),
                ],
            ),
            ProbForm::Reach { bound, target } => {
                let target = match target {
                    ReachTarget::Eventually(target) => {
                        node_bytes(b"eventually", &[target.normal_form_bytes()?])
                    }
                    ReachTarget::Until(left, right) => node_bytes(
                        b"until",
                        &[left.normal_form_bytes()?, right.normal_form_bytes()?],
                    ),
                    ReachTarget::Always(target) => {
                        node_bytes(b"always", &[target.normal_form_bytes()?])
                    }
                };
                node_bytes(b"reach", &[bound.bytes(), target])
            }
            ProbForm::ExpectedReward {
                bound,
                reward,
                until,
            } => node_bytes(
                b"expected-reward",
                &[
                    bound.bytes(),
                    self.reward_bytes(subject, reward),
                    until.normal_form_bytes()?,
                ],
            ),
            ProbForm::MeanTime { bound, until } => {
                node_bytes(b"mean-time", &[bound.bytes(), until.normal_form_bytes()?])
            }
        })
    }
}

fn normalized_quantity_threshold(
    from: UnitQuantity<'_>,
    target: &QuantityUnit,
    meter: &mut Meter,
    location: &Location,
) -> Result<Rational, SemanticCheckRefusal> {
    let outcome = convert_quantity(from, target, &QuantityTarget::Exact, meter)
        .map_err(|_| broken("threshold-converts-within-its-dimension"))?;
    match outcome {
        filament_exact::Outcome::Completed(conversion) => match conversion.value() {
            ConvertedValue::Exact(value) => Ok(value.clone()),
            _ => Err(broken("exact-conversion-is-exact")),
        },
        filament_exact::Outcome::Incomplete(incomplete) => {
            if meter
                .cancel()
                .is_some_and(|cancel| cancel.tripped().is_some())
            {
                return Err(super::super::check::cancelled_refusal(location));
            }
            Err(conversion_limit(location, &incomplete))
        }
        _ => Err(broken("exact-conversion-completes")),
    }
}

fn conversion_limit(
    location: &Location,
    incomplete: &filament_exact::Incomplete,
) -> SemanticCheckRefusal {
    use super::super::refusal::{CheckingLimitKind, CheckingStage, StageLimitCause};
    let kind = match incomplete.limit_kind {
        filament_exact::LimitKind::IntegerBits => CheckingLimitKind::RationalBits,
        filament_exact::LimitKind::WorkUnits => CheckingLimitKind::WorkBudget,
        _ => return broken("threshold-conversion-denies-a-configured-counter"),
    };
    let next = incomplete.next_charge.to_u64().map(u128::from).or_else(|| {
        incomplete
            .next_charge
            .try_to_decimal_string(u128::MAX.to_string().len())
            .ok()?
            .parse::<u128>()
            .ok()
    });
    let Some(next) = next else {
        return broken("threshold-conversion-denial-is-representable");
    };
    let actual = match incomplete.limit_kind {
        filament_exact::LimitKind::IntegerBits => Some(next),
        filament_exact::LimitKind::WorkUnits => u128::from(incomplete.consumed).checked_add(next),
        _ => None,
    };
    let Some(actual) = actual else {
        return broken("threshold-conversion-denial-is-representable");
    };
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
            stage: CheckingStage::Typing,
            kind,
            limit: incomplete.limit,
            actual,
            region: None,
        }))),
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod conversion_budget_tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause, ScalarLimits};
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::location::ExpressionOwner;
    use ix_trace_rs::trace;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::{Arc, OnceLock};

    fn units() -> super::super::super::FslCheckedGraph {
        let text = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\ndimension Time;\nunit ms : Time = rational(1,1);\nunit s : Time = rational(2,1) * ms;\n";
        declarations(text)
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap()
    }

    fn declarations(text: &str) -> super::super::super::PackageDeclarations {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "conversion-budget"),
            "conversion.native",
            text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .unwrap();
        let built = fsl_forms::build_unit(&parsed).unwrap();
        let packages = crate::test_package_input(std::iter::empty::<&[u8]>()).unwrap();
        let models = crate::model::intake::admit_unit(
            &built.selections().models,
            &packages,
            crate::model::accounting::ModelNormalizationLimits::default(),
        )
        .unwrap();
        super::super::super::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "conversion-budget".to_owned(),
            built,
            models,
            Vec::new(),
        )
        .unwrap()
    }

    #[trace("TC-636", "FR-201-AC-22")]
    #[test]
    fn the_conversion_cap_preserves_nonreward_integer_checking() {
        for function in [
            "function keep using v(): Integer pure { 65536 }",
            "function keep using v(x: Int[0,65536]): Integer pure { x }",
            "function keep using v(x: Int[0,65536]): Integer pure { x + 1 }",
        ] {
            let text = format!(
                "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{function}\n"
            );
            declarations(&text)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default().with_rational_bits(2),
                    &crate::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the rational conversion ceiling must preserve nonreward Integer checking");
        }
    }

    #[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
    #[test]
    fn actual_quantity_conversion_obeys_representation_work_and_mid_conversion_cancel() {
        let graph = units();
        let source = graph.scope().unit_named(None, "s").unwrap();
        let target = graph.scope().unit_named(None, "ms").unwrap();
        let quantity = Quantity::new(Rational::from_integer(Integer::from(2_i64)), source);
        let units = graph.scope().types().units();
        let from = units.resolve(&quantity).unwrap();
        let to = units.get(target).unwrap();
        let location = Location::root(ExpressionOwner::Expression);
        let limits = ScalarLimits {
            integer_bits: 128,
            work_units: 100_000,
            ..super::super::super::family::SCALAR_LIMITS_UNLIMITED
        };
        assert_eq!(
            normalized_quantity_threshold(from, to, &mut Meter::new(limits), &location).unwrap(),
            Rational::from_integer(Integer::from(4_i64))
        );
        for (limits, kind, bound) in [
            (
                ScalarLimits {
                    integer_bits: 2,
                    ..limits
                },
                super::super::super::refusal::CheckingLimitKind::RationalBits,
                2,
            ),
            (
                ScalarLimits {
                    work_units: 0,
                    ..limits
                },
                super::super::super::refusal::CheckingLimitKind::WorkBudget,
                0,
            ),
        ] {
            let error = normalized_quantity_threshold(from, to, &mut Meter::new(limits), &location)
                .expect_err(
                    "actual quantity conversion must enforce its representation and work ceilings",
                );
            let CheckCause::ResourceExhausted(cause) = *error.cause else {
                panic!("actual conversion must retain its meter denial");
            };
            assert_eq!(cause.kind, kind);
            assert_eq!(cause.limit, bound);
            assert!(cause.actual > u128::from(bound));
            assert_eq!(error.location, location);
        }
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let slot = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&slot);
            let observed = Arc::new(AtomicBool::new(false));
            let seen = Arc::clone(&observed);
            let cancel = Cancel::observing(move || {
                seen.store(true, Ordering::Relaxed);
                weak.upgrade().unwrap().get().unwrap().cancel(cause);
            });
            slot.set(cancel.clone()).unwrap();
            let mut meter = Meter::new(limits).with_cancel(cancel.clone());
            assert!(
                normalized_quantity_threshold(from, to, &mut meter, &location).is_err(),
                "actual quantity conversion must stop during its own cancelled meter charge"
            );
            assert_eq!(cancel.tripped(), Some(cause));
            assert!(
                observed.load(Ordering::Relaxed),
                "conversion entered its own qualified meter"
            );
        }
    }
}

/// FSL FR-498 "Outputs": the member path of a `TimedFormShape` or
/// `PunctualInterval` cause of a claim with an identity, naming the part of
/// the claim that is unsupported. The FSpec FR-331 cause wire keeps its
/// `{node, occurrence}` locus; this path is FSL's own and rides on the cause
/// value and its diagnostic.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ClaimMemberPath {
    /// The FSpec FR-640 binding names from the claim node's body to the
    /// binding that holds the unsupported part: `[form]`, `[form, measure]`,
    /// `[form, event, measure]` or `[form, event, formula]`.
    pub body: Vec<&'static str>,
    /// Empty unless `body` ends in `formula`; then the `temporal`/`formula`
    /// node keys from the one the `formula` binding references down to the
    /// node whose interval operator is unsupported, outermost first.
    pub formulas: Vec<NodeKey>,
}

impl CheckedProbabilisticClaim {
    /// The member path of a timed form this claim's exact product does not
    /// admit, other than an event formula: `[form]`, or the `measure` the form
    /// holds (`[form, measure]`, `[form, event, measure]`). `None` for a claim
    /// with no identity.
    #[must_use]
    pub fn timed_form_member_path(&self) -> Option<ClaimMemberPath> {
        self.occurrence.as_ref()?;
        let body = match &self.form {
            ProbForm::Probability {
                event: Event::Compare { .. },
                ..
            } => vec!["form", "event", "measure"],
            ProbForm::Probability {
                event: Event::Formula { .. },
                ..
            } => vec!["form", "event", "formula"],
            ProbForm::Quantile { .. } | ProbForm::MeanOfFraction { .. } => {
                vec!["form", "measure"]
            }
            ProbForm::LongRunFraction { .. }
            | ProbForm::Reach { .. }
            | ProbForm::ExpectedReward { .. }
            | ProbForm::MeanTime { .. } => vec!["form"],
        };
        Some(ClaimMemberPath {
            body,
            formulas: Vec::new(),
        })
    }

    /// The member path of the event formula node reached from the root by
    /// `chain`, the `FormulaNodeId` indices outermost first (the root's own
    /// index first). `None` for a claim with no identity, no lowered formula
    /// or an index the formula does not hold.
    #[must_use]
    pub fn formula_member_path(&self, chain: &[usize]) -> Option<ClaimMemberPath> {
        self.occurrence.as_ref()?;
        let super::node_key::Statement::Aggregate(members) = self.statement.as_ref()? else {
            return None;
        };
        let member = |members: &'_ [(&'static str, super::node_key::Statement)], name: &str| {
            members
                .iter()
                .find(|(held, _)| *held == name)
                .map(|(_, v)| v.clone())
        };
        let form = member(members, "form")?;
        let super::node_key::Statement::Aggregate(form) = &form else {
            return None;
        };
        let event = member(form, "event")?;
        let super::node_key::Statement::Aggregate(event) = &event else {
            return None;
        };
        let formula = member(event, "formula")?;
        let super::node_key::Statement::Formula { nodes, .. } = &formula else {
            return None;
        };
        let formulas = chain
            .iter()
            .map(|index| nodes.get(*index).cloned())
            .collect::<Option<Vec<_>>>()?;
        Some(ClaimMemberPath {
            body: vec!["form", "event", "formula"],
            formulas,
        })
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use ix_trace_rs::trace;

    use super::{CheckedPredicate, ClaimClockPart, PredicateBody};
    use crate::small_stack::on_small_stack;

    fn predicate(data: Option<CheckedPredicate>) -> CheckedPredicate {
        CheckedPredicate {
            body: PredicateBody::Clocked,
            slots: 0,
            slot_names: Vec::new(),
            normal_form: None,
            clock: Some(vec![ClaimClockPart {
                data: data.map(Box::new),
                clocks: Vec::new(),
            }]),
        }
    }

    /// FR-356-AC-8: a predicate whose clock parts nest 1,000,000 predicates
    /// deep drops on a 512 KiB stack. `ClaimClockPart` has no drop of its
    /// own: its data is a predicate, which does.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_checked_predicate() {
        on_small_stack(|| {
            let mut nested = predicate(None);
            for _ in 0..1_000_000 {
                nested = predicate(Some(nested));
            }
            drop(nested);
        });
    }
}
