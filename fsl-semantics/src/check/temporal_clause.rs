// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-326: the `TemporalTrace` family's S3 check of one `temporal` clause
//! (ADR-012 §12.2 Check row; ADR-014 §3 TR-3 and TR-4, §5 A-2 and A-3).
//!
//! A clause is checked under the one temporal profile its unit selects
//! (`profile.rs`'s [`TemporalProfile`] catalog). Each temporal operator's
//! interval is built into a validated [`TemporalInterval`]:
//!
//! - under a bounded profile every operator needs a closed interval, so an
//!   operator with none refuses `unsupported_construct`/`expression-form`
//!   at the operator and an `[a,*]` interval refuses the same way at the
//!   interval; the clause then has a horizon, the greatest sum of interval
//!   upper bounds along a path of the formula, computed with checked
//!   arithmetic;
//! - under `filament.temporal.infinite-trace/v1` an operator with no interval is
//!   unbounded (`None`), a closed or `[a,*]` interval is admitted, and the
//!   clause has no horizon;
//! - under every profile `a > b` refuses `ill_typed`/`type-mismatch` at the
//!   interval.
//!
//! The clause's requirement record is `temporal-satisfaction` over its
//! extent: the `over` parameter's, each `on each` parameter's and each
//! capture's type positions, plus, under infinite-trace, the formula itself
//! as one infinite-trace domain no finite bound can stand for. A clause
//! over a model object type also carries that type's population as a
//! `DomainKey::Population` domain unless the unit bounds it (FR-336-AC-1);
//! the record is computed from checked types alone, so no universe a
//! request supplies reaches it.
//!
//! FR-123 adds the fairness set and the property form. Each fairness
//! constraint is checked into one shared `FairnessConstraint` (kind,
//! resolved operation, granularity); a constraint under a bounded profile
//! refuses `unsupported_construct`/`expression-form`, and one naming no
//! operation of an admitted model, and no protocol target in FSpec FR-430's
//! spelling (FR-212 "Targets at S3": a protocol's root, attempt node or
//! `parallel` branch), refuses `missing_declaration`/`missing-name`. A
//! constraint that names a protocol target is kept apart from the shared
//! operation set and retained with exact protocol node identities for S4's
//! typed FR-370 target member. A clause over a model subject is classified into one
//! `PropertyForm`.
//!
//! FR-234 adds the timed profile (`timed`): a clause under it binds
//! `model-time`, its timed intervals are checked in exact rational time,
//! and it is classified into one `TimedPropertyForm`.
//!
//! The activation's `when` guard, each capture's initializer and each
//! `holds` condition are typed by [`condition::check_conditions`] once the
//! package's signatures are known, and the clause is emitted as FR-337's
//! v2 temporal clause node.

use crate::check::Edge;
use fsl_foundation::source::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use std::collections::{BTreeMap, BTreeSet};

use crate::fault::temporal_clause as fault;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::NodeKey;
use filament_exact::{Integer, Rational, ValueType};
use filament_semantic_value::bound::{DomainKey, TemporalInterval, TemporalUpper, TimedInterval};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation, PropertyForm,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::selection::DefinitionRef;
use filament_semantic_value::temporal::{TemporalNodeId, TemporalOperator};
use fsl_forms::{
    ActivationForm, FairnessConstraintForm, IntervalForm, IntervalUpper, OperatorInterval,
    ParameterForm, TemporalClauseForm, TemporalFormulaForm, TemporalNodeForm,
};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{IntervalKey, TimedIntervalKey};
use fsl_foundation::diagnostic::{LimitExceeded, Locus, StageFailure, Staged};
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::source_map::SourceMap;
use fsl_foundation::{Setting, Span};
use ix_trace_rs::implements;

use super::check::SourceScope;
use super::lowering::AdmittedModel;
use super::profile::TemporalProfile;
use super::refusal::{CheckCause, SemanticCheckRefusal, TemporalCause, TimeUnitCause};
use super::state_clause::{populations_overlapping, PopulationDomain};
use super::Scope;
use crate::check::Capability;
use crate::family::requirements::{classify_domains, ClassifyFailure};
use crate::family::requirements::{ClaimExtent, Requirements, UnsupportedItem};
use crate::family::{CheckContext, CheckOutcome, FamilyContract};
use crate::model::operation::OperationLookup;

pub(crate) mod condition;
pub(crate) mod timed;

pub use timed::{
    ModelTimeBinding, ModelTimeSource, TimeNominalForm, TimeNominalNode, TimeNominalOrigin,
    TimeSourceKind, TimedPropertyForm,
};

/// The stage name this module's faults report.
const STAGE: &str = "check.temporal";

/// One header `profile` selection as the `TemporalTrace` check reads it
/// (FR-110): its identity, and the temporal profile it is when the catalog
/// holds one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalSelection {
    /// The temporal profile the header selected; `None` for a selection with
    /// no temporal facet.
    pub profile: Option<TemporalProfile>,
    /// The selected definition identity, as written.
    pub identity: String,
    /// The alias the `profile` declaration binds, which a clause names in
    /// its `using`.
    pub alias: String,
    /// The span of the whole `profile` declaration.
    pub span: Span,
}

/// The clock configuration selected for one `temporal` clause, joined to the
/// clause by its declaration span as the emitter joins a clock selection.
/// A timestamped-event clock's `timestamp_unit` is the unit a `duration`
/// window converts both bounds to (FR-337 "Aggregate formula emission",
/// FSpec FR-370); a `timed` clock's `unit` is a role-clock timed clause's
/// binding unit (FR-933).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockUnitSelection {
    /// The span of the whole clause declaration.
    pub declaration_span: Span,
    /// The selected clock configuration.
    pub clock: filament_contract_model::ClockConfiguration,
}

/// A `temporal` clause as the assembler hands it to the check: its form and
/// the span of the whole declaration, which a clause-level refusal names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalDeclaration {
    /// The clause as S2 built it.
    pub form: TemporalClauseForm,
    /// The span of the whole declaration.
    pub span: Span,
}

impl TemporalDeclaration {
    /// Whether any condition, capture or guard the clause writes holds an
    /// IEEE literal, which selects the IEEE profile like a function body's.
    pub(super) fn has_ieee_literal(&self) -> bool {
        let form = &self.form;
        let guard = match &form.activation {
            fsl_forms::ActivationForm::Origin => false,
            fsl_forms::ActivationForm::Each { when, .. } => when
                .as_ref()
                .is_some_and(|guard| guard.expression.contains_ieee_literal()),
        };
        guard
            || form
                .captures
                .iter()
                .any(|capture| capture.value.expression.contains_ieee_literal())
            || nodes_have_ieee_literal(form.formula.nodes())
    }
}

/// Whether any atom of a temporal formula's nodes holds an IEEE literal.
pub(super) fn nodes_have_ieee_literal(nodes: &[fsl_forms::TemporalNodeForm]) -> bool {
    nodes.iter().any(|node| match node {
        fsl_forms::TemporalNodeForm::Holds { condition, .. } => {
            condition.expression.contains_ieee_literal()
        }
        fsl_forms::TemporalNodeForm::AggregateAtom(atom) => {
            atom.term
                .value
                .as_ref()
                .is_some_and(|value| value.expression.contains_ieee_literal())
                || atom
                    .term
                    .filter
                    .as_ref()
                    .is_some_and(|filter| filter.expression.contains_ieee_literal())
                || atom.threshold.expression.contains_ieee_literal()
        }
        fsl_forms::TemporalNodeForm::Constant { .. } | fsl_forms::TemporalNodeForm::Operator(_) => {
            false
        }
    })
}

/// What [`TemporalTraceFamily::check`] reads of its unit (ADR-012 §2
/// `Declarations`): the type scope, the unit's temporal profile selections
/// and the source its regions resolve in.
pub struct TemporalDeclarations<'a> {
    pub(crate) scope: &'a Scope,
    pub(crate) selections: &'a [TemporalSelection],
    pub(crate) source: &'a RawSourceRef,
    /// The checked package's name, the `package` of every node key a
    /// clause mints (FR-322).
    pub(crate) package_name: &'a str,
    pub(crate) embedding: Option<&'a SourceMap>,
    /// The type positions a requirement's extent walk may visit.
    pub(crate) position_limit: u64,
    /// The admitted models whose populations the `over` object type's
    /// population is found in (FR-336-AC-1).
    pub(crate) models: &'a [AdmittedModel],
    /// The unit's checked protocol clauses, whose attempt nodes, branches
    /// and roots a fairness constraint may name (FR-212 "Targets at S3").
    pub(crate) protocols: &'a [super::CheckedProtocol],
    /// What a clause under the timed profile reads (FR-234).
    pub(crate) timed: TimedContext<'a>,
}

/// What a clause under the timed profile reads of its package (FR-233,
/// FR-234): the package's time units, the timed models' time sources and
/// the `s3.rational_bits` ceiling an interval bound is reduced under.
pub(crate) struct TimedContext<'a> {
    pub(crate) units: &'a super::time_units::TimeUnits,
    pub(crate) time_sources: &'a [ModelTimeSource],
    pub(crate) rational_bits: u64,
    /// The selected clock unit of each clause whose clock is known at S3.
    pub(crate) clock_units: &'a [ClockUnitSelection],
}

/// The `TemporalTrace` family's `temporal` clause production (ADR-012
/// §15.2, FR-326).
pub struct TemporalTraceFamily;

/// A checked operator's interval: a step interval (FR-326, ADR-014 TR-3)
/// or, under the timed profile, a timed interval (FR-234). The two never
/// share a representation, and a clause holds only one kind.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CheckedInterval {
    /// A step interval `[a, b]` or `[a, *]`.
    Steps(TemporalInterval),
    /// A timed interval in the clause binding's time unit.
    Timed(TimedInterval),
}

fn evaluator_interval(
    interval: &CheckedInterval,
) -> filament_checked::model::temporal::CheckedInterval {
    use filament_semantic_value::bound::{
        TemporalUpper as EvaluatorUpper, TimedInterval as EvaluatorTimedInterval,
    };

    match interval {
        CheckedInterval::Steps(steps) => {
            let upper = match steps.upper() {
                TemporalUpper::Finite(value) => EvaluatorUpper::Finite(value),
                TemporalUpper::Open => EvaluatorUpper::Open,
            };
            let steps = filament_semantic_value::bound::TemporalInterval::new(steps.lower(), upper)
                .expect("checked FSL temporal interval remains valid in evaluator representation");
            filament_checked::model::temporal::CheckedInterval::Steps(steps)
        }
        CheckedInterval::Timed(timed) => {
            let timed = match timed.upper() {
                Some(upper) => EvaluatorTimedInterval::new(
                    timed.lower().clone(),
                    timed.lower_closed(),
                    upper.clone(),
                    timed.upper_closed(),
                ),
                None => {
                    EvaluatorTimedInterval::unbounded(timed.lower().clone(), timed.lower_closed())
                }
            }
            .expect("checked FSL timed interval remains valid in evaluator representation");
            filament_checked::model::temporal::CheckedInterval::Timed(timed)
        }
    }
}

fn evaluator_domain_kind(kind: DomainKind) -> filament_semantic_value::bound::DomainKind {
    use filament_semantic_value::bound::DomainKind as EvaluatorDomainKind;

    match kind {
        DomainKind::Collection => EvaluatorDomainKind::Collection,
        DomainKind::Population => EvaluatorDomainKind::Population,
        DomainKind::Integer => EvaluatorDomainKind::Integer,
        DomainKind::Recursive => EvaluatorDomainKind::Recursive,
        DomainKind::Loop => EvaluatorDomainKind::Loop,
        DomainKind::InfiniteTrace => EvaluatorDomainKind::InfiniteTrace,
        DomainKind::Quantity => EvaluatorDomainKind::Quantity,
    }
}

/// One temporal operator of a checked formula.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperator {
    /// The operator's node in the clause's formula.
    pub node: TemporalNodeId,
    /// Which operator.
    pub operator: TemporalOperator,
    /// Its interval: `Some` under a bounded profile and on an interval
    /// operator under infinite-trace or the timed profile, `None` on an
    /// unbounded operator and on a connective (ADR-014 TR-3, FR-234).
    pub interval: Option<CheckedInterval>,
    /// Whether the source wrote an interval on this operator, including a
    /// `[0, *]` that normalizes to `None` (FSpec FR-322 "Authored temporal
    /// interval members", AC-664).
    pub written_interval: bool,
}

/// A node of a [`CheckedFormula`], by its index in the formula's arena.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FormulaNodeId(usize);

impl FormulaNodeId {
    /// The id of the node at `index` in an arena a caller built from a
    /// checked package's `formula_graph()` (FR-532): such an arena is no
    /// [`CheckedFormula`], so its nodes are named by position.
    pub const fn from_arena_index(index: usize) -> Self {
        Self(index)
    }

    /// The node's index in the formula's arena.
    pub fn index(self) -> usize {
        self.0
    }
}

/// A unary temporal operator (ADR-014 TR-3).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnaryTemporal {
    /// `eventually`.
    Eventually,
    /// `always`.
    Always,
    /// `once`.
    Once,
    /// `historically`.
    Historically,
}

/// A binary temporal operator (ADR-014 TR-3).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BinaryTemporal {
    /// `until`.
    Until,
    /// `release`.
    Release,
    /// `since`.
    Since,
    /// `triggered`.
    Triggered,
}

/// One node of a [`CheckedFormula`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FormulaNode {
    /// `true` or `false`.
    Constant(bool),
    /// A `holds(e)` atom; its condition is FR-123's, so the node keeps the
    /// span of the whole `holds(e)`.
    Holds {
        /// The span of the whole `holds(e)`.
        span: Span,
    },
    /// A window aggregate atom (FR-194); its checked term is the clause's
    /// aggregate at this node's arena index.
    Aggregate {
        /// The complete aggregate atom's source span.
        span: Span,
    },
    /// `not`.
    Not(FormulaNodeId),
    /// `and`.
    And(FormulaNodeId, FormulaNodeId),
    /// `or`.
    Or(FormulaNodeId, FormulaNodeId),
    /// `implies`.
    Implies(FormulaNodeId, FormulaNodeId),
    /// A unary temporal operator.
    Unary {
        /// Which operator.
        operator: UnaryTemporal,
        /// Its interval; `None` on an unbounded operator.
        interval: Option<CheckedInterval>,
        /// Its operand.
        operand: FormulaNodeId,
    },
    /// A binary temporal operator.
    Binary {
        /// Which operator.
        operator: BinaryTemporal,
        /// Its interval; `None` on an unbounded operator.
        interval: Option<CheckedInterval>,
        /// Its left operand.
        left: FormulaNodeId,
        /// Its right operand.
        right: FormulaNodeId,
    },
}

/// A checked aggregate kind (FR-194 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AggregateKind {
    /// `count`.
    Count,
    /// `sum`.
    Sum,
    /// `min`.
    Min,
    /// `max`.
    Max,
    /// `fraction holds(P)`.
    Fraction,
    /// `quantile q`, with its exact level `0 < q < 1`.
    Quantile(Rational),
}

impl AggregateKind {
    /// The kind's FR-337 wire spelling.
    pub(crate) const fn spelling(&self) -> &'static str {
        match self {
            Self::Count => "count",
            Self::Sum => "sum",
            Self::Min => "min",
            Self::Max => "max",
            Self::Fraction => "fraction",
            Self::Quantile(_) => "quantile",
        }
    }
}

/// A checked `past[a, b]` window (FR-194 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AggregateWindow {
    /// Position offsets, under the event-position profile.
    Positions {
        /// The nearest offset `a`.
        lower: u64,
        /// The farthest offset `b`.
        upper: u64,
    },
    /// Durations, under the timestamped-event profile.
    Duration(Box<DurationWindow>),
}

/// A checked `duration` window: both bounds converted exactly to the
/// clause's selected clock unit, or to the lower bound's written time unit
/// when S3 was given no clock for the clause; the emitter requires the unit
/// to be the clause's clock unit (FR-337 "Aggregate formula emission").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DurationWindow {
    /// The nearest age `a`.
    pub lower: Rational,
    /// The farthest age `b`.
    pub upper: Rational,
    /// The node of the time unit both bounds are expressed in.
    pub(crate) unit: NodeKey,
    /// The unit's nominal dimension and unit nodes, its dependency closure:
    /// a model-owned unit's nodes are written by the emitter.
    pub(crate) nominal_nodes: Vec<TimeNominalNode>,
}

impl DurationWindow {
    /// A window read from a package: its bounds and the unit node they are
    /// written in. The model-owned nominal closure is the emitter's, so a
    /// read window holds none.
    pub fn of_package(lower: Rational, upper: Rational, unit: NodeKey) -> Self {
        Self {
            lower,
            upper,
            unit,
            nominal_nodes: Vec::new(),
        }
    }

    /// The actual selected clock unit to which both bounds were normalized.
    pub fn unit(&self) -> &NodeKey {
        &self.unit
    }
}

/// The checked term of one window aggregate atom, beside its typed value,
/// filter, predicate and threshold expressions (FR-194, FR-337-AC-15).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedAggregate {
    /// The aggregate kind.
    pub kind: AggregateKind,
    /// The past window.
    pub window: AggregateWindow,
    /// The normalized `min_count`: 1 when the source omits it.
    pub min_count: u64,
    /// The comparison with the threshold.
    pub comparison: fsl_forms::AggregateComparison,
}

impl FormulaNode {
    /// The node's operands in source order.
    pub fn operands(&self) -> impl Iterator<Item = FormulaNodeId> {
        let (first, second) = match self {
            Self::Constant(_) | Self::Holds { .. } | Self::Aggregate { .. } => (None, None),
            Self::Not(only) | Self::Unary { operand: only, .. } => (Some(*only), None),
            Self::And(left, right)
            | Self::Or(left, right)
            | Self::Implies(left, right)
            | Self::Binary { left, right, .. } => (Some(*left), Some(*right)),
        };
        first.into_iter().chain(second)
    }
}

/// A checked temporal formula: an arena in which an operator precedes its
/// operands, so no walk of it recurses (ADR-030 D-4.2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedFormula {
    nodes: Vec<FormulaNode>,
    root: FormulaNodeId,
}

impl CheckedFormula {
    /// Build the source-free formula consumed by evaluator model views.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::temporal::CheckedFormula {
        use filament_checked::model::temporal::FormulaNode as EvaluatorFormulaNode;

        let id = |node: FormulaNodeId| {
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(node.index())
        };
        let nodes = self
            .nodes
            .iter()
            .map(|node| match node {
                FormulaNode::Constant(value) => EvaluatorFormulaNode::Constant(*value),
                FormulaNode::Holds { .. } => EvaluatorFormulaNode::Holds,
                FormulaNode::Aggregate { .. } => EvaluatorFormulaNode::Aggregate,
                FormulaNode::Not(operand) => EvaluatorFormulaNode::Not(id(*operand)),
                FormulaNode::And(left, right) => EvaluatorFormulaNode::And(id(*left), id(*right)),
                FormulaNode::Or(left, right) => EvaluatorFormulaNode::Or(id(*left), id(*right)),
                FormulaNode::Implies(left, right) => {
                    EvaluatorFormulaNode::Implies(id(*left), id(*right))
                }
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => EvaluatorFormulaNode::Unary {
                    operator: match operator {
                        UnaryTemporal::Eventually => {
                            filament_checked::model::temporal::UnaryTemporal::Eventually
                        }
                        UnaryTemporal::Always => {
                            filament_checked::model::temporal::UnaryTemporal::Always
                        }
                        UnaryTemporal::Once => {
                            filament_checked::model::temporal::UnaryTemporal::Once
                        }
                        UnaryTemporal::Historically => {
                            filament_checked::model::temporal::UnaryTemporal::Historically
                        }
                    },
                    interval: interval.as_ref().map(evaluator_interval),
                    operand: id(*operand),
                },
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => EvaluatorFormulaNode::Binary {
                    operator: match operator {
                        BinaryTemporal::Until => {
                            filament_checked::model::temporal::BinaryTemporal::Until
                        }
                        BinaryTemporal::Release => {
                            filament_checked::model::temporal::BinaryTemporal::Release
                        }
                        BinaryTemporal::Since => {
                            filament_checked::model::temporal::BinaryTemporal::Since
                        }
                        BinaryTemporal::Triggered => {
                            filament_checked::model::temporal::BinaryTemporal::Triggered
                        }
                    },
                    interval: interval.as_ref().map(evaluator_interval),
                    left: id(*left),
                    right: id(*right),
                },
            })
            .collect();
        filament_checked::construct::checked_formula(nodes, id(self.root))
    }

    /// Whether the formula is in the safety fragment (ADR-018 SM-6), whose
    /// violations a finite prefix shows.
    pub fn is_safety(&self) -> bool {
        in_safety_fragment(self)
    }

    /// The formula's root node.
    pub fn root(&self) -> FormulaNodeId {
        self.root
    }

    /// Every node, in arena order.
    pub fn nodes(&self) -> &[FormulaNode] {
        &self.nodes
    }

    /// The id of the node at arena `index`, when the arena has one.
    pub fn node_id(&self, index: usize) -> Option<FormulaNodeId> {
        (index < self.nodes.len()).then_some(FormulaNodeId(index))
    }
}

/// Where a clause fixes its captures (FR-337 "Capture observation").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CaptureSite {
    /// The clause declares no capture.
    Never,
    /// An `on origin` clause: at position 0.
    Origin,
    /// An `on each` clause: at each position its guard admits.
    Activations,
}

/// How a clause activates (FR-325 "Outputs").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Activation {
    /// `on origin`: the clause is evaluated at position 0.
    Origin,
    /// `on each`: the clause is evaluated at every activating position.
    Each {
        /// Whether the activation has a `when` condition.
        guarded: bool,
    },
}

/// The `temporal-satisfaction` claim of a clause (ADR-014 §4), before the
/// checked nodes it is keyed by exist.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClaim {
    kind: Capability,
    /// The unbounded type positions of the clause's parameters, by the
    /// parameter's index (`over` first) and the child-index path.
    parameter_domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
    /// Whether the formula is itself an infinite-trace domain.
    infinite_trace: bool,
    /// The population of the `over` object type when the unit declares no
    /// maximum for it: an unbounded domain of the record (FR-336-AC-1).
    populations: Vec<PopulationDomain>,
    /// The fairness kinds the clause's fairness set uses (FR-134): the
    /// backend must decide each of them.
    fairness: BTreeSet<FairnessKind>,
    /// The span of the punctual interval of a timed clause DF-5 does not
    /// admit over a timed subject (FR-234 "Punctuality"): the request writer
    /// disposes its item `Unsupported`, `PunctualInterval`.
    punctual: Option<Span>,
    /// Whether the clause is over a model subject: its `over` binding is a
    /// model reference (FR-331, FR-368).
    model_subject: bool,
}

impl TemporalClaim {
    /// Build the span-free claim consumed by evaluator model views.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::temporal::TemporalClaim {
        let populations = self
            .populations
            .iter()
            .map(|population| {
                filament_checked::construct::population_domain(
                    population.object(),
                    population.ordinal,
                    population.maximum(),
                )
            })
            .collect();
        let parameter_domains = self
            .parameter_domains
            .iter()
            .map(|(key, kind)| (key.clone(), evaluator_domain_kind(*kind)))
            .collect();
        filament_checked::construct::temporal_claim(
            parameter_domains,
            self.infinite_trace,
            populations,
            self.fairness.clone(),
            self.model_subject,
        )
    }

    /// A `temporal-satisfaction` claim over the unbounded type positions
    /// `parameter_domains` of its parameters, and over its formula when
    /// `infinite_trace`.
    pub(crate) fn new(
        parameter_domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
        infinite_trace: bool,
        model_subject: bool,
    ) -> Self {
        Self {
            kind: Capability::TemporalSatisfaction,
            parameter_domains,
            infinite_trace,
            populations: Vec::new(),
            fairness: BTreeSet::new(),
            punctual: None,
            model_subject,
        }
    }

    /// The capability kind the claim requests.
    pub fn kind(&self) -> Capability {
        self.kind
    }

    /// The unbounded populations the clause ranges over: each population that
    /// covers the `over` object type and for which the unit declares no
    /// maximum, in ascending declaration order (FR-125 Instancing: several may
    /// cover the type). The key of each is
    /// [`FslCheckedGraph::population_key`](crate::check::FslCheckedGraph::population_key).
    ///
    /// A population whose member type is a subtype of the `over` type
    /// overlaps it but is not listed here (QSL-1051 owns that gap).
    pub fn populations(&self) -> &[PopulationDomain] {
        &self.populations
    }

    /// The claim's requirement record (FR-326 "Requirement record"), keyed
    /// by the clause's checked node and each parameter's, in the order the
    /// clause declares them. `populations` are the keys of
    /// [`Self::populations`], in its order; the record takes no universe (FR-336-AC-1).
    ///
    /// `named` are the keys of the unbounded populations the clause's
    /// `holds` atoms name (FR-391 "Requirements"), each a population domain
    /// of the record.
    pub fn requirements(
        &self,
        clause: NodeKey,
        parameters: &[NodeKey],
        populations: &[DomainKey],
        named: &[DomainKey],
    ) -> Result<Requirements, InternalFault> {
        let mut domains = BTreeMap::new();
        for ((index, path), kind) in &self.parameter_domains {
            let node = parameters
                .get(*index)
                .ok_or_else(|| InternalFault::new(STAGE, "parameter-node-keyed"))?;
            domains.insert(
                DomainKey::Node {
                    node: node.clone(),
                    path: path.clone(),
                },
                *kind,
            );
        }
        if self.infinite_trace {
            domains.insert(
                DomainKey::Node {
                    node: clause,
                    path: Vec::new(),
                },
                DomainKind::InfiniteTrace,
            );
        }
        if populations.len() != self.populations.len() {
            return Err(InternalFault::new(STAGE, "population-domain-keyed"));
        }
        for key in populations {
            domains.insert(key.clone(), DomainKind::Population);
        }
        for key in named {
            domains.insert(key.clone(), DomainKind::Population);
        }
        Ok(self.requirements_over(ClaimExtent::from_domains(domains)))
    }

    /// The claim's requirements over `extent`: its kind, fairness kinds,
    /// model subject and punctual disposition, as [`Self::requirements`]
    /// writes them around the extent it keys.
    pub fn requirements_over(&self, extent: ClaimExtent) -> Requirements {
        let requirements =
            Requirements::new(self.kind, extent).with_fairness(self.fairness.iter().copied());
        let requirements = if self.model_subject {
            requirements.over_model_subject()
        } else {
            requirements
        };
        match self.punctual {
            Some(span) => requirements.with_unsupported(UnsupportedItem::PunctualInterval { span }),
            None => requirements,
        }
    }

    /// The kinds of the domains [`Self::requirements`] keys before the
    /// populations its `holds` atoms name: each parameter's unbounded type
    /// position, the formula's infinite trace and each unbounded population
    /// of the `over` type (FR-290 reads an extent's classification from these
    /// kinds alone).
    pub fn domain_kinds(&self) -> Vec<DomainKind> {
        let mut kinds: Vec<DomainKind> = self.parameter_domains.values().copied().collect();
        if self.infinite_trace {
            kinds.push(DomainKind::InfiniteTrace);
        }
        kinds.extend(self.populations.iter().map(|_| DomainKind::Population));
        kinds
    }
}

/// The source positions of a clause's written parts that a package keeps none
/// of: the span of each formula node, in arena order, and of the first `fair`
/// constraint. The digital-clock route names the part it declines with them
/// (FR-243). They say where the form was written and are no part of it, so
/// two clauses that differ only here are equal: a clause rebuilt from a
/// package equals its source form.
#[derive(Clone, Default)]
struct SourceParts {
    formula_spans: Vec<Span>,
    first_fairness_span: Option<Span>,
}

impl PartialEq for SourceParts {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for SourceParts {}

/// A temporal clause checked by [`TemporalTraceFamily::check`] (FR-326
/// "Outputs").
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedTemporalClause {
    name: String,
    span: Span,
    profile: TemporalProfile,
    profile_ref: DefinitionRef,
    /// The `over` parameter's name and resolved type.
    over: (String, ValueType),
    /// The clock role, as written.
    clock: String,
    clock_binding: NodeKey,
    operators: Vec<CheckedOperator>,
    horizon: Option<u64>,
    claim: TemporalClaim,
    formula: CheckedFormula,
    source_parts: SourceParts,
    activation: Activation,
    /// An `on each` activation's trigger binder: its name and resolved type,
    /// which is the `over` parameter's type (FR-337).
    trigger: Option<(String, ValueType)>,
    /// The clause's captures in source order: each name and resolved
    /// declared type (FR-337 "Captures at S3").
    captures: Vec<(String, ValueType)>,
    fairness: Vec<FairnessConstraint>,
    /// The index among written constraints of each operation fairness
    /// member's first occurrence, in operation-set order.
    fairness_sources: Vec<usize>,
    /// The unified first-occurrence order of operation and protocol-target
    /// fairness members, expressed as indices into their respective sets.
    fairness_order: Vec<CheckedFairnessMember>,
    /// The constraints that name a protocol target, each once, in source
    /// order of first occurrence (FR-212 "Targets at S3"), each with the
    /// span of its first occurrence's name.
    protocol_fairness: Vec<(CheckedProtocolFairness, Span)>,
    /// The checked term of each window aggregate atom, by its formula
    /// node's arena index (FR-337-AC-15).
    aggregates: BTreeMap<usize, CheckedAggregate>,
    property_form: Option<PropertyForm>,
    /// Under the timed profile: the clause's `model-time` binding.
    time_binding: Option<ModelTimeBinding>,
    /// Under the timed profile over a record trace subject: the declared
    /// unit its clock role's `timed` configuration names, the binding unit
    /// of every interval (FR-933).
    role_unit: Option<String>,
    /// Under the timed profile: the clause's timed property form.
    timed_form: Option<TimedPropertyForm>,
    /// Whether the clause's subject is a model that is timed (dense or tick)
    /// (FR-243).
    timed: bool,
}

impl DebugWith for CheckedTemporalClause {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            span,
            profile,
            profile_ref,
            over,
            clock,
            clock_binding,
            operators,
            horizon,
            claim,
            formula,
            // Not part of the form: see [`SourceParts`].
            source_parts: _,
            activation,
            trigger,
            captures,
            fairness,
            fairness_sources,
            fairness_order,
            protocol_fairness,
            aggregates,
            property_form,
            time_binding,
            role_unit,
            timed_form,
            timed,
        } = self;
        f.debug_struct("CheckedTemporalClause")
            .field("name", &name)
            .field("span", &span)
            .field("profile", &profile)
            .field("profile_ref", &profile_ref)
            .field("over", &over)
            .field("clock", &clock)
            .field("clock_binding", &NodeKeyDebug(clock_binding, table))
            .field("operators", &operators)
            .field("horizon", &horizon)
            .field("claim", &claim)
            .field("formula", &formula)
            .field("activation", &activation)
            .field("trigger", &trigger)
            .field("captures", &captures)
            .field("fairness", &fairness)
            .field("fairness_sources", &fairness_sources)
            .field("fairness_order", &fairness_order)
            .field("protocol_fairness", &protocol_fairness)
            .field("aggregates", &aggregates)
            .field("property_form", &property_form)
            .field("time_binding", &time_binding)
            .field("role_unit", &role_unit)
            .field("timed_form", &timed_form)
            .field("timed", &timed)
            .finish()
    }
}

impl std::fmt::Debug for CheckedTemporalClause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// An entry in the clause's unified source-ordered fairness set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckedFairnessMember {
    /// An operation constraint, indexed in [`CheckedTemporalClause::fairness`].
    Operation(usize),
    /// A protocol target, indexed in [`CheckedTemporalClause::protocol_fairness`].
    Protocol {
        /// The unique protocol target's index in `protocol_fairness`.
        member: usize,
        /// The first written occurrence's index in the source fairness list.
        source: usize,
    },
}

/// The fairness sets and their unified first-occurrence order after S3.
struct CheckedFairness {
    operations: Vec<FairnessConstraint>,
    operation_sources: Vec<usize>,
    protocols: Vec<(CheckedProtocolFairness, Span)>,
    order: Vec<CheckedFairnessMember>,
}

/// What a fairness constraint over a protocol names beside an operation
/// (FR-212 "Targets at S3", ADR-027 PA-1), in FSpec FR-430's spelling:
/// `<protocol>::<node>` an attempt or compensation template,
/// `<protocol>::<parallel>::<branch>` a branch, and `<protocol>` the root.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CheckedProtocolTarget {
    /// An attempt node, by its checked control identity.
    AttemptNode {
        /// The node's checked declaration identity.
        node: super::ProtocolNodeId,
    },
    /// The protocol's root thread.
    Root,
    /// A branch of a `parallel`.
    Branch {
        /// The `parallel` node's checked declaration identity.
        parallel: super::ProtocolNodeId,
        /// The branch label.
        branch: String,
    },
    /// A compensation template, by its declaration index.
    CompensationTemplate {
        /// The template's checked declaration index.
        index: usize,
    },
}

/// A checked fairness constraint whose target is a protocol's (FR-212).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CheckedProtocolFairness {
    /// The constraint's strength.
    pub kind: FairnessKind,
    /// The protocol whose target it names.
    pub protocol: String,
    /// The target.
    pub target: CheckedProtocolTarget,
    /// The constraint's granularity.
    pub granularity: FairnessGranularity,
}

impl CheckedTemporalClause {
    /// Project evaluator-readable temporal data while keeping declaration
    /// spans, source parts, and aggregate condition maps on the FSL value.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::temporal::CheckedTemporalClause {
        let activation = match self.activation {
            Activation::Origin => filament_checked::model::temporal::Activation::Origin,
            Activation::Each { guarded } => {
                filament_checked::model::temporal::Activation::Each { guarded }
            }
        };
        let protocol_fairness = self
            .protocol_fairness
            .iter()
            .map(|(fairness, _span)| {
                use filament_checked::model::protocol::CheckedProtocolTarget as EvaluatorTarget;
                let target = match &fairness.target {
                    CheckedProtocolTarget::Root => EvaluatorTarget::Root,
                    CheckedProtocolTarget::AttemptNode { node } => EvaluatorTarget::AttemptNode {
                        node: filament_checked::construct::protocol_node_id(node.0),
                    },
                    CheckedProtocolTarget::Branch { parallel, branch } => EvaluatorTarget::Branch {
                        parallel: filament_checked::construct::protocol_node_id(parallel.0),
                        branch: branch.clone(),
                    },
                    CheckedProtocolTarget::CompensationTemplate { index } => {
                        EvaluatorTarget::CompensationTemplate { index: *index }
                    }
                };
                filament_checked::construct::checked_protocol_fairness(
                    fairness.protocol.clone(),
                    target,
                    fairness.kind,
                    fairness.granularity,
                )
            })
            .collect();
        let capture_site = match self.capture_site() {
            CaptureSite::Never => filament_checked::model::temporal::CaptureSite::Never,
            CaptureSite::Origin => filament_checked::model::temporal::CaptureSite::Origin,
            CaptureSite::Activations => filament_checked::model::temporal::CaptureSite::Activations,
        };
        filament_checked::construct::checked_temporal_clause(
            self.name.clone(),
            self.profile.evaluator_view(),
            self.over.clone(),
            self.clock.clone(),
            self.clock_binding.clone(),
            self.horizon,
            self.formula.evaluator_view(),
            activation,
            self.trigger.clone(),
            self.captures.clone(),
            self.fairness.clone(),
            protocol_fairness,
            self.claim.evaluator_view(),
            capture_site,
        )
    }

    /// The declared clause name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The span of the clause's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The one profile the clause was checked under.
    pub fn profile(&self) -> TemporalProfile {
        self.profile
    }

    /// The `over` parameter's name and resolved type.
    pub fn over(&self) -> &(String, ValueType) {
        &self.over
    }

    /// The clock role, as written (`clock "model-steps"` is `model-steps`).
    pub fn clock(&self) -> &str {
        &self.clock
    }

    /// The index among written constraints of each operation fairness
    /// member's first occurrence, in operation-set order.
    pub(crate) fn fairness_sources(&self) -> &[usize] {
        &self.fairness_sources
    }

    /// The first-occurrence order shared by operation and protocol targets.
    pub(crate) fn fairness_order(&self) -> &[CheckedFairnessMember] {
        &self.fairness_order
    }

    /// Every operator node of the formula (connectives included), in arena
    /// order, each with its interval when it is a temporal operator.
    pub fn operators(&self) -> &[CheckedOperator] {
        &self.operators
    }

    /// The first operator that counts trace positions, in formula order, as
    /// the source spells its operator and bounds: `previous` and every
    /// interval that is not the whole future (`[0,*]`). `None` means every
    /// temporal operator preserves the positions of an infinite trace, so an
    /// unbounded `once` or `historically` is not named.
    pub fn position_counting_operator(&self) -> Option<String> {
        use filament_semantic_value::bound::TemporalUpper;

        self.operators.iter().find_map(|operator| {
            let interval = match &operator.interval {
                Some(CheckedInterval::Steps(interval)) => {
                    match (interval.lower(), interval.upper()) {
                        (0, TemporalUpper::Open) => None,
                        (lower, TemporalUpper::Finite(upper)) => Some(format!("[{lower},{upper}]")),
                        (lower, TemporalUpper::Open) => Some(format!("[{lower},*]")),
                    }
                }
                Some(CheckedInterval::Timed(_)) => Some("[time]".to_owned()),
                None => None,
            }?;
            let name = match operator.operator {
                TemporalOperator::Eventually => "eventually",
                TemporalOperator::Always => "always",
                TemporalOperator::Once => "once",
                TemporalOperator::Historically => "historically",
                TemporalOperator::Until => "until",
                TemporalOperator::Release => "release",
                TemporalOperator::Since => "since",
                TemporalOperator::Triggered => "triggered",
                TemporalOperator::Not
                | TemporalOperator::And
                | TemporalOperator::Or
                | TemporalOperator::Implies => "",
            };
            Some(format!("{name}{interval}"))
        })
    }

    /// The formula's horizon (ADR-014 TR-4): `Some` under a bounded
    /// profile, `None` under infinite-trace.
    pub fn horizon(&self) -> Option<u64> {
        self.horizon
    }

    /// The checked formula: its nodes in arena order (an operator precedes
    /// its operands), each temporal operator holding its validated interval.
    pub fn formula(&self) -> &CheckedFormula {
        &self.formula
    }

    /// The checked term of each window aggregate atom, by its formula
    /// node's arena index.
    pub fn aggregates(&self) -> &BTreeMap<usize, CheckedAggregate> {
        &self.aggregates
    }

    /// The time unit node of each `duration` window of the clause's window
    /// aggregate atoms, which FSpec FR-370 requires to be the clause's clock
    /// unit (FR-337 "Aggregate formula emission").
    pub fn duration_window_units(&self) -> impl Iterator<Item = &NodeKey> {
        self.aggregates
            .values()
            .filter_map(|aggregate| match &aggregate.window {
                AggregateWindow::Duration(window) => Some(&window.unit),
                AggregateWindow::Positions { .. } => None,
            })
    }

    /// The model-owned nominal nodes the clause's `duration` windows are
    /// typed by, each window's dimension and unit closure in dependency
    /// order. S3 does not lower them; the emitter writes them (FR-322
    /// "Model-owned members").
    pub fn duration_window_model_nodes(&self) -> impl Iterator<Item = &TimeNominalNode> {
        self.aggregates
            .values()
            .filter_map(|aggregate| match &aggregate.window {
                AggregateWindow::Duration(window) => Some(&window.nominal_nodes),
                AggregateWindow::Positions { .. } => None,
            })
            .flatten()
            .filter(|node| matches!(node.origin, TimeNominalOrigin::Model(_)))
    }

    /// How the clause activates (FR-325 "Outputs").
    pub fn activation(&self) -> Activation {
        self.activation
    }

    /// An `on each` activation's trigger binder, by name and type (FR-337).
    /// `None` for an `on origin` clause.
    pub fn trigger(&self) -> Option<(&str, &ValueType)> {
        self.trigger
            .as_ref()
            .map(|(name, value_type)| (name.as_str(), value_type))
    }

    /// The clause's captures in source order, each by name and declared type
    /// (FR-337 "Captures at S3").
    pub fn captures(&self) -> impl ExactSizeIterator<Item = (&str, &ValueType)> {
        self.captures
            .iter()
            .map(|(name, value_type)| (name.as_str(), value_type))
    }

    /// Where the clause fixes its captures (FR-337 "Capture observation").
    pub fn capture_site(&self) -> CaptureSite {
        if self.captures.is_empty() {
            CaptureSite::Never
        } else if matches!(self.activation, Activation::Origin) {
            CaptureSite::Origin
        } else {
            CaptureSite::Activations
        }
    }

    /// Whether the activation reads the state beyond the trigger: it has a
    /// `when` guard or the clause declares a capture (FR-337).
    pub fn reads_at_activation(&self) -> bool {
        matches!(self.activation, Activation::Each { guarded: true }) || !self.captures.is_empty()
    }

    /// The source span of the formula node `id`, `None` for a clause rebuilt
    /// from a package.
    pub fn formula_span(&self, id: FormulaNodeId) -> Option<Span> {
        self.source_parts.formula_spans.get(id.index()).copied()
    }

    /// The source span of the first `fair` constraint the clause writes,
    /// `None` when it writes none or was rebuilt from a package.
    pub fn first_fairness_span(&self) -> Option<Span> {
        self.source_parts.first_fairness_span
    }

    /// The clause's fairness set, each constraint once, in source order of
    /// first occurrence (FR-123).
    pub fn fairness(&self) -> &[FairnessConstraint] {
        &self.fairness
    }

    /// The clause's constraints whose targets are a protocol's (FR-212),
    /// each once, in source order of first occurrence.
    pub fn protocol_fairness(&self) -> impl Iterator<Item = (&CheckedProtocolFairness, Span)> {
        self.protocol_fairness
            .iter()
            .map(|(constraint, span)| (constraint, *span))
    }

    /// The clause's property form (FR-123 "Property form"); `None` for a
    /// clause that is not over a model subject, or that selects the
    /// fixed-sample or timestamped-event profile.
    pub fn property_form(&self) -> Option<PropertyForm> {
        self.property_form
    }

    /// The FSpec FR-255 key of the step interval `node` carries, under the
    /// clause's profile and clock binding; `None` when `node` carries no
    /// finite step interval.
    pub fn interval_key(&self, node: TemporalNodeId) -> Option<IntervalKey> {
        match self.interval_of(node)? {
            CheckedInterval::Steps(interval) => fsl_foundation::bound::IntervalKey::of(
                interval,
                self.profile_ref.clone(),
                self.clock_binding.clone(),
            ),
            CheckedInterval::Timed(_) => None,
        }
    }

    /// The FSpec FR-255 key of the timed interval `node` carries, under the
    /// clause's profile and clock binding, with each end's openness
    /// (FR-234-AC-2); `None` when `node` carries no timed interval.
    pub fn timed_interval_key(&self, node: TemporalNodeId) -> Option<TimedIntervalKey> {
        match self.interval_of(node)? {
            CheckedInterval::Timed(interval) => Some(fsl_foundation::bound::TimedIntervalKey::new(
                interval.clone(),
                self.profile_ref.clone(),
                self.clock_binding.clone(),
            )),
            CheckedInterval::Steps(_) => None,
        }
    }

    fn interval_of(&self, node: TemporalNodeId) -> Option<&CheckedInterval> {
        self.operators
            .iter()
            .find(|operator| operator.node == node)?
            .interval
            .as_ref()
    }

    /// The clause's `model-time` binding (FR-233), under the timed profile
    /// only.
    pub fn time_binding(&self) -> Option<&ModelTimeBinding> {
        self.time_binding.as_ref()
    }

    /// The clause's binding unit under the timed profile (FR-933): the
    /// `model-time` binding's unit over a model, or the unit of the clock
    /// role's `timed` configuration over a record trace subject. Every timed
    /// interval's bounds are magnitudes in it.
    pub fn binding_unit(&self) -> Option<&str> {
        self.time_binding
            .as_ref()
            .map(|binding| binding.unit.as_str())
            .or(self.role_unit.as_deref())
    }

    /// FR-243: whether the clause's subject is a timed model, of a `dense`
    /// or a `tick` source, under any profile, so its item routes to EN-6.
    pub fn timed(&self) -> bool {
        self.timed
    }

    /// The clause's timed property form (FR-234 "Forms"), under the timed
    /// profile only.
    pub fn timed_form(&self) -> Option<&TimedPropertyForm> {
        self.timed_form.as_ref()
    }

    /// The span of the punctual interval for which the request writer
    /// disposes the clause's item `Unsupported`, `PunctualInterval`
    /// (FR-234 "Punctuality"); `None` when the clause holds none, or is a
    /// `BoundedWindow`, which admits punctual intervals.
    pub fn unsupported_punctual(&self) -> Option<Span> {
        self.claim.punctual
    }

    /// The clause's `temporal-satisfaction` claim (ADR-014 §4).
    pub fn claim(&self) -> &TemporalClaim {
        &self.claim
    }
}

impl FamilyContract for TemporalTraceFamily {
    type Form = TemporalDeclaration;
    type Checked = CheckedTemporalClause;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = TemporalDeclarations<'a>;
    type Claim = TemporalClaim;

    fn check<'a>(
        form: &TemporalDeclaration,
        cx: &mut CheckContext<'a, TemporalDeclarations<'a>>,
    ) -> CheckOutcome<CheckedTemporalClause, SemanticCheckRefusal> {
        check_clause(form, cx.declarations()).map(Staged::new)
    }

    fn requirements(checked: &CheckedTemporalClause) -> Vec<TemporalClaim> {
        vec![checked.claim.clone()]
    }
}

fn refuse(cause: TemporalCause) -> StageFailure<SemanticCheckRefusal> {
    StageFailure::Refused(refusal(cause))
}

fn refusal(cause: TemporalCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        // A clause has no expression tree for a `Location` path to walk;
        // `region::DeclarationRegions::refusal_region` reads a `Temporal`
        // cause's own span directly, so this `Location` is never resolved.
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::Temporal(Edge::new(cause))),
    }
}

/// Whether `operator` is a temporal operator, which an interval may
/// qualify, rather than a connective.
pub(super) const fn is_temporal(operator: TemporalOperator) -> bool {
    match operator {
        TemporalOperator::Eventually
        | TemporalOperator::Always
        | TemporalOperator::Once
        | TemporalOperator::Historically
        | TemporalOperator::Until
        | TemporalOperator::Release
        | TemporalOperator::Since
        | TemporalOperator::Triggered => true,
        TemporalOperator::Not
        | TemporalOperator::And
        | TemporalOperator::Or
        | TemporalOperator::Implies => false,
    }
}

/// The clock binding's node id (FSpec FR-255's structural clock-binding
/// node): package `package`, path `["clock-binding", form, clock]` with the
/// clock name as written, then the binding unit for a timed binding, and
/// ordinal 0. `form` is `model-time` under a timed profile's model clock,
/// `role-clock` under a timed profile's clock role over a record trace
/// subject (FR-642), and `model-steps` otherwise (FR-233). The unit is a
/// key component of a timed binding (FSpec FR-252), so equal bounds under two
/// binding units have unequal FR-255 keys (FR-933).
fn clock_binding(
    package: &str,
    clock: &str,
    form: &str,
    unit: Option<&str>,
) -> Result<NodeKey, filament_exact::InvalidNodeKey> {
    super::node_path::node_key(
        package,
        super::node_path::clock_binding_path(form, clock, unit)?,
        0,
    )
}

/// A temporal operator's interval built from its form: the validated
/// interval, or the refusal that `a > b` gives under every profile.
fn build_interval(interval: &IntervalForm) -> Result<TemporalInterval, TemporalCause> {
    let upper = match interval.upper {
        IntervalUpper::Finite(upper) => TemporalUpper::Finite(upper),
        IntervalUpper::Open => TemporalUpper::Open,
    };
    TemporalInterval::new(interval.lower, upper).map_err(|inverted| {
        TemporalCause::InvertedInterval {
            lower: inverted.lower,
            upper: inverted.upper,
            span: interval.span,
        }
    })
}

/// How a clause's operators read their intervals: by step count under the
/// untimed profiles, `bounded` or not, or in the `model-time` binding's unit
/// under the timed profile (FR-234).
pub(crate) enum IntervalReading<'r> {
    /// Step intervals; `bounded` under a bounded profile. The finite-window
    /// profile reads its tick bounds as these (FR-326).
    Steps {
        /// Whether the profile is bounded.
        bounded: bool,
    },
    /// Timed intervals in the binding's unit.
    Timed(&'r timed::TimedReader<'r>),
    /// The timed profile in a clause that has no timed reading, a hyper
    /// clause: a step interval refuses as under [`Self::Timed`] and a timed
    /// interval is not checked.
    TimedUnread,
}

/// The checked operators of `formula`, connectives included, in arena
/// order, and the span of each punctual timed interval in arena order.
/// Under a bounded profile every temporal operator needs a closed interval;
/// under every step profile an interval with `a > b` refuses; under the
/// timed profile a step interval refuses and a timed interval is checked
/// (FR-234). Each refusal goes onto `refusals` and the operator keeps no
/// interval.
pub(crate) fn checked_operators(
    formula: &TemporalFormulaForm,
    reading: &IntervalReading<'_>,
    refusals: &mut Vec<TemporalCause>,
) -> Result<(Vec<CheckedOperator>, Vec<Span>), StageFailure<SemanticCheckRefusal>> {
    let bounded = matches!(reading, IntervalReading::Steps { bounded: true });
    let mut operators = Vec::new();
    let mut punctual = Vec::new();
    for (id, node) in formula.iter() {
        let TemporalNodeForm::Operator(operator) = node else {
            continue;
        };
        let interval = match (&operator.interval, is_temporal(operator.operator), reading) {
            (Some(_), false, _) => return Err(fault("connective-carries-no-interval")),
            (None, true, _) if bounded => {
                refusals.push(TemporalCause::MissingInterval {
                    span: operator.operator_span,
                });
                None
            }
            (None, _, _) => None,
            (Some(OperatorInterval::Timed(written)), true, IntervalReading::Timed(reader)) => {
                match reader.interval(written) {
                    Ok(interval) => {
                        if interval.is_punctual() {
                            punctual.push(written.span);
                        }
                        // `[0, *]` denotes the operator written with no interval.
                        (!interval.is_whole()).then_some(CheckedInterval::Timed(interval))
                    }
                    Err(timed::IntervalFailure::Cause(cause)) => {
                        refusals.push(cause);
                        None
                    }
                    Err(timed::IntervalFailure::Stop(failure)) => return Err(failure),
                }
            }
            (Some(OperatorInterval::Timed(timed)), true, IntervalReading::Steps { .. }) => {
                refusals.push(TemporalCause::TimedIntervalUnderStepCount { span: timed.span });
                None
            }
            (Some(OperatorInterval::Timed(timed)), true, IntervalReading::TimedUnread) => {
                refusals.push(TemporalCause::TimedIntervalNotChecked { span: timed.span });
                None
            }
            (Some(OperatorInterval::Steps(written)), true, IntervalReading::Timed(reader))
                if reader.unit_free =>
            {
                // FR-933 "Bounds": under a role clock a unit-free bound is a
                // magnitude in the binding unit.
                match timed::TimedReader::unit_free_interval(written) {
                    Ok(interval) => {
                        if interval.is_punctual() {
                            punctual.push(written.span);
                        }
                        (!interval.is_whole()).then_some(CheckedInterval::Timed(interval))
                    }
                    Err(cause) => {
                        refusals.push(cause);
                        None
                    }
                }
            }
            (Some(OperatorInterval::Steps(written)), true, IntervalReading::Timed(_)) => {
                // A closed step interval's bounds have no unit (FR-233
                // "Intervals"); `[a, *]` is no exception (FR-943-AC-1).
                refusals.push(TemporalCause::UnitlessTimedBound { span: written.span });
                None
            }
            (Some(OperatorInterval::Steps(written)), true, IntervalReading::TimedUnread) => {
                refusals.push(match written.upper {
                    IntervalUpper::Open => TemporalCause::OpenInterval { span: written.span },
                    IntervalUpper::Finite(_) => {
                        TemporalCause::UnitlessTimedBound { span: written.span }
                    }
                });
                None
            }
            (Some(OperatorInterval::Steps(written)), true, IntervalReading::Steps { .. }) => {
                match build_interval(written) {
                    Err(cause) => {
                        refusals.push(cause);
                        None
                    }
                    Ok(interval) => {
                        if bounded && interval.upper() == TemporalUpper::Open {
                            refusals.push(TemporalCause::OpenInterval { span: written.span });
                        }
                        Some(CheckedInterval::Steps(interval))
                    }
                }
            }
        };
        operators.push(CheckedOperator {
            node: id,
            operator: operator.operator,
            interval,
            written_interval: operator.interval.is_some(),
        });
    }
    Ok((operators, punctual))
}

/// The parameters whose types the clause's extent ranges over: `over`, the
/// `on each` parameter and each capture, in that order.
fn parameters(form: &TemporalClauseForm) -> Vec<&ParameterForm> {
    let mut parameters = vec![&form.over];
    if let ActivationForm::Each { parameter, .. } = &form.activation {
        parameters.push(parameter);
    }
    parameters.extend(form.captures.iter().map(|capture| &capture.parameter));
    parameters
}

/// A timestamped-event aggregate bound converted exactly into `target`, the
/// selected clock unit (or, with no clock selected, the lower bound's time
/// unit), with `s3.rational_bits` charged on the written magnitude and again
/// on the converted value.
fn aggregate_duration_bound(
    quantity: &fsl_forms::QuantityForm,
    target: &super::time_units::TimeScale,
    declarations: &TemporalDeclarations<'_>,
) -> Result<Rational, StageFailure<SemanticCheckRefusal>> {
    let ceiling = declarations.timed.rational_bits;
    let magnitude = super::probabilistic::exact_value(&quantity.magnitude, ceiling).map_err(
        |fault| match fault {
            super::probabilistic::ExactFault::ZeroDenominator => {
                refuse(TemporalCause::ZeroDenominator {
                    span: quantity.magnitude.span,
                })
            }
            super::probabilistic::ExactFault::AboveCeiling { bits } => located(
                LimitExceeded::new(Setting::S3RationalBits, ceiling, u128::from(bits)),
                declarations,
                quantity.magnitude.span,
            ),
        },
    )?;
    let converted = declarations
        .timed
        .units
        .convert(&magnitude, &quantity.unit.name, target)
        .map_err(|cause| window_bound_refusal(cause, quantity.unit.span))?;
    // The converted value is the emitted literal: the ceiling bounds it too.
    let bits = converted
        .numerator()
        .magnitude_bits()
        .max(converted.denominator().magnitude_bits());
    if bits > ceiling {
        return Err(located(
            LimitExceeded::new(Setting::S3RationalBits, ceiling, u128::from(bits)),
            declarations,
            quantity.span,
        ));
    }
    Ok(converted)
}

/// FR-194: a `duration` bound whose unit is no time unit, or a time unit
/// that does not convert to the window's unit, is not a duration of the
/// clause's clock and refuses `ill_typed`/`unit-mismatch` at the bound's
/// unit; an unknown unit stays a missing name.
fn window_bound_refusal(cause: TimeUnitCause, span: Span) -> StageFailure<SemanticCheckRefusal> {
    match cause {
        TimeUnitCause::NotTimeDimension { .. } | TimeUnitCause::OtherTimeDimension { .. } => {
            refuse(TemporalCause::AggregateWindowKindMismatch { span })
        }
        TimeUnitCause::NoTimeDimension { .. }
        | TimeUnitCause::UnknownUnit { .. }
        | TimeUnitCause::AffineUnit { .. } => refuse(TemporalCause::TimeQuantity {
            cause: Box::new(cause),
            span,
        }),
    }
}

/// The region of `span` as a located stage limit.
pub(crate) fn located(
    limit: LimitExceeded,
    declarations: &TemporalDeclarations<'_>,
    span: Span,
) -> StageFailure<SemanticCheckRefusal> {
    let region = super::region::region(declarations.source, declarations.embedding, span);
    StageFailure::Limit(limit.at(region.map(Locus::Region)))
}

/// FR-326 "Profile identity": the temporal profile a clause's own `using`
/// alias selects. A unit may select several temporal profiles; the alias,
/// not the unit, names the clause's profile. An alias that resolves to no
/// temporal profile, or to more than one, refuses at the clause's `span`,
/// naming the alias, the selection identities it resolved to and the
/// temporal profiles among them.
pub(crate) fn clause_profile(
    selections: &[TemporalSelection],
    using: &fsl_forms::UsingAlias,
    span: Span,
) -> Result<TemporalProfile, TemporalCause> {
    let aliased = || {
        selections
            .iter()
            .filter(|selection| selection.alias == using.alias)
    };
    let mut temporal = aliased().filter_map(|selection| selection.profile);
    match (temporal.next(), temporal.next()) {
        (Some(only), None) => Ok(only),
        _ => Err(TemporalCause::ProfileSelection {
            alias: using.alias.clone(),
            selected: aliased()
                .map(|selection| selection.identity.clone())
                .collect(),
            found: aliased()
                .filter_map(|selection| selection.profile)
                .map(TemporalProfile::identity)
                .collect(),
            span,
        }),
    }
}

fn check_clause(
    declaration: &TemporalDeclaration,
    declarations: &TemporalDeclarations<'_>,
) -> Result<CheckedTemporalClause, StageFailure<SemanticCheckRefusal>> {
    let form = &declaration.form;
    let profile =
        clause_profile(declarations.selections, &form.profile, declaration.span).map_err(refuse)?;
    let profile_ref =
        DefinitionRef::new(super::profile::CLAUSE_PROFILE_AUTHORITY, profile.identity())
            .map_err(|_| fault("profile-identity-valid"))?;

    let mut types: Vec<ValueType> = Vec::new();
    let mut trigger = None;
    let mut captures = Vec::with_capacity(form.captures.len());
    // The parameters before the first capture: `over`, and the trigger
    // binder of an `on each` activation.
    let binders = 1 + usize::from(matches!(form.activation, ActivationForm::Each { .. }));
    // Every parameter's type is resolved in this pass, before any initializer
    // is typed, because `types` is the extent every later stage binds. A
    // capture whose declared type does not resolve is therefore reported
    // before an earlier capture's ill-typed initializer; both are single
    // refusals with their own code, and AC-8's vectors hold.
    for (position, parameter) in parameters(form).into_iter().enumerate() {
        let names = declarations.scope.for_declaration(&form.name.name);
        // FSpec FR-828: the step identity types are admitted as a capture's
        // declared type only.
        let resolved = if position >= binders {
            super::type_form::resolve_form(
                &super::type_form::CaptureTypeNames::new(names, declarations.package_name),
                &parameter.value_type,
            )
        } else {
            super::type_form::resolve_form(&names, &parameter.value_type)
        }
        .map_err(|error| {
            refuse(TemporalCause::ParameterType {
                parameter: parameter.name.name.clone(),
                fault: error.fault,
                span: error.span,
            })
        })?;
        // FR-337 "`on each` activation at S3": the activation is checked
        // before the captures, its binder typed as the `over` parameter is
        // and named otherwise.
        if let (1, ActivationForm::Each { .. }, Some(over)) =
            (position, &form.activation, types.first())
        {
            if &resolved != over {
                return Err(refuse(TemporalCause::TriggerType {
                    parameter: parameter.name.name.clone(),
                    span: parameter.value_type.span,
                }));
            }
            if parameter.name.name == form.over.name.name {
                return Err(refuse(TemporalCause::DuplicateTrigger {
                    name: parameter.name.name.clone(),
                    first: form.over.name.span,
                    span: parameter.name.span,
                }));
            }
            trigger = Some((parameter.name.name.clone(), resolved.clone()));
        } else if position >= binders {
            // FR-337 "Captures at S3": a capture's name is new among the
            // `over` parameter, the trigger binder and the earlier captures.
            let first = parameters(form)
                .into_iter()
                .take(position)
                .find(|earlier| earlier.name.name == parameter.name.name);
            if let Some(first) = first {
                return Err(refuse(TemporalCause::DuplicateCapture {
                    name: parameter.name.name.clone(),
                    first: first.name.span,
                    span: parameter.name.span,
                }));
            }
            captures.push((parameter.name.name.clone(), resolved.clone()));
        }
        types.push(resolved);
    }
    let bounded = profile.is_bounded();
    let timed = types
        .first()
        .is_some_and(|over| timed::over_timed(over, declarations));
    let clock = types
        .first()
        .ok_or_else(|| fault("over-type-resolved"))
        .and_then(|over| {
            clause_clock(
                form.clock.as_ref(),
                profile,
                over,
                declarations,
                form.profile.span,
                declaration.span,
            )
            .map_err(refuse)
        })?;
    // FR-234: the timed profile reads its intervals in the clause's binding
    // unit, so the binding comes first: `model-time`'s over a model, the
    // role's `timed` configuration over a record trace subject (FR-933).
    let timed_binding = match profile {
        TemporalProfile::Timed => {
            let over = types.first().ok_or_else(|| fault("over-type-resolved"))?;
            Some(
                timed::binding(
                    &clock,
                    over,
                    declarations,
                    &form.name.name,
                    declaration.span,
                )
                .map_err(refuse)?,
            )
        }
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow
        | TemporalProfile::InfiniteTrace => None,
    };
    let reader = match &timed_binding {
        Some(binding) => Some(timed::TimedReader {
            declarations: Some(declarations),
            units: declarations.timed.units,
            rational_bits: declarations.timed.rational_bits,
            target: declarations
                .timed
                .units
                .target(binding.unit())
                .map_err(|_| fault("time-source-unit-is-a-time-unit"))?
                .ok_or_else(|| fault("time-unit-scale-nonzero"))?,
            unit_free: matches!(binding, timed::TimedBinding::Role { .. }),
        }),
        None => None,
    };
    let (time_binding, role_unit) = match timed_binding {
        Some(timed::TimedBinding::Model(binding)) => (Some(binding), None),
        Some(timed::TimedBinding::Role { unit }) => (None, Some(unit)),
        None => (None, None),
    };
    let reading = match (&reader, profile) {
        (Some(reader), _) => IntervalReading::Timed(reader),
        (None, _) => IntervalReading::Steps { bounded },
    };
    let mut refusals: Vec<TemporalCause> = Vec::new();
    let (operators, punctual) = checked_operators(&form.formula, &reading, &mut refusals)?;
    let model_subject = matches!(types.first(), Some(ValueType::Reference(_)));
    let mut aggregates = BTreeMap::new();
    for (id, node) in form.formula.iter() {
        let TemporalNodeForm::AggregateAtom(atom) = node else {
            continue;
        };
        let mut window = None;
        if model_subject {
            refusals.push(TemporalCause::AggregateModelSubject {
                span: atom.term.span,
            });
        } else {
            let expected_steps = match profile {
                TemporalProfile::EventPositionFalseExtension => Some(true),
                TemporalProfile::TimestampedEventFiniteWindow => Some(false),
                _ => None,
            };
            match expected_steps {
                None => refusals.push(TemporalCause::AggregateProfileUnsupported {
                    span: atom.term.span,
                }),
                Some(steps) => {
                    let bounds = [&atom.term.window.lower, &atom.term.window.upper];
                    if let Some(bound) = bounds
                        .iter()
                        .find(|bound| matches!(bound, fsl_forms::HorizonForm::Steps(_)) != steps)
                    {
                        let span = match bound {
                            fsl_forms::HorizonForm::Steps(value) => value.span,
                            fsl_forms::HorizonForm::Quantity(value) => value.span,
                        };
                        refusals.push(TemporalCause::AggregateWindowKindMismatch { span });
                    } else if steps {
                        let (
                            fsl_forms::HorizonForm::Steps(lower),
                            fsl_forms::HorizonForm::Steps(upper),
                        ) = (&atom.term.window.lower, &atom.term.window.upper)
                        else {
                            return Err(fault("aggregate-step-window-bounds"));
                        };
                        if lower.value > upper.value {
                            refusals.push(TemporalCause::InvalidAggregateWindow {
                                span: atom.term.window.span,
                            });
                        } else {
                            window = Some(AggregateWindow::Positions {
                                lower: lower.value,
                                upper: upper.value,
                            });
                        }
                    } else {
                        let (
                            fsl_forms::HorizonForm::Quantity(lower),
                            fsl_forms::HorizonForm::Quantity(upper),
                        ) = (&atom.term.window.lower, &atom.term.window.upper)
                        else {
                            return Err(fault("aggregate-duration-window-bounds"));
                        };
                        // FSpec FR-370, FR-965: both bounds are quantities
                        // of the clause's clock unit node, a source-declared
                        // or a model-owned unit; with no clock selected yet,
                        // of the lower bound's written unit.
                        let units = declarations.timed.units;
                        let selected = declarations
                            .timed
                            .clock_units
                            .iter()
                            .find(|selected| selected.declaration_span == declaration.span)
                            .and_then(|selected| match &selected.clock {
                                filament_contract_model::ClockConfiguration::TimestampedEvent {
                                    timestamp_unit,
                                } => Some(timestamp_unit.to_string()),
                                _ => None,
                            });
                        let target = match selected {
                            Some(timestamp_unit) => units.clock_unit(&timestamp_unit).map_err(
                                |refusal| match refusal {
                                    super::time_units::ClockUnitRefusal::Fault(fault) => {
                                        refuse(TemporalCause::ClockSelection {
                                            fault,
                                            clock: clock.text.clone(),
                                            declaration: form.name.name.clone(),
                                            profile,
                                            span: clock.span,
                                        })
                                    }
                                    super::time_units::ClockUnitRefusal::Unit(cause) => {
                                        window_bound_refusal(*cause, clock.span)
                                    }
                                },
                            )?,
                            None => units
                                .target(&lower.unit.name)
                                .map_err(|cause| window_bound_refusal(cause, lower.unit.span))?
                                .ok_or_else(|| fault("aggregate-time-unit-scale-nonzero"))?,
                        };
                        let lower_value = aggregate_duration_bound(lower, &target, declarations)?;
                        let upper_value = aggregate_duration_bound(upper, &target, declarations)?;
                        if lower_value > upper_value {
                            refusals.push(TemporalCause::InvalidAggregateWindow {
                                span: atom.term.window.span,
                            });
                        } else {
                            window = Some(AggregateWindow::Duration(Box::new(DurationWindow {
                                lower: lower_value,
                                upper: upper_value,
                                unit: target.unit(),
                                nominal_nodes: target.nominal_nodes().to_vec(),
                            })));
                        }
                    }
                }
            }
        }
        if let Some(min_count) = &atom.term.min_count {
            if min_count.value == 0
                && !matches!(
                    atom.term.kind,
                    fsl_forms::AggregateKindForm::Count | fsl_forms::AggregateKindForm::Sum
                )
            {
                refusals.push(TemporalCause::InvalidAggregateValue {
                    span: min_count.span,
                });
            }
        }
        let needs_value = matches!(
            atom.term.kind,
            fsl_forms::AggregateKindForm::Sum
                | fsl_forms::AggregateKindForm::Min
                | fsl_forms::AggregateKindForm::Max
                | fsl_forms::AggregateKindForm::Quantile(_)
        );
        if atom.term.value.is_some() != needs_value {
            refusals.push(TemporalCause::InvalidAggregateValue {
                span: atom.term.span,
            });
        }
        let kind = match &atom.term.kind {
            fsl_forms::AggregateKindForm::Count => Some(AggregateKind::Count),
            fsl_forms::AggregateKindForm::Sum => Some(AggregateKind::Sum),
            fsl_forms::AggregateKindForm::Min => Some(AggregateKind::Min),
            fsl_forms::AggregateKindForm::Max => Some(AggregateKind::Max),
            fsl_forms::AggregateKindForm::Fraction(_) => Some(AggregateKind::Fraction),
            fsl_forms::AggregateKindForm::Quantile(level) => {
                match super::probabilistic::exact_value(level, declarations.timed.rational_bits) {
                    Ok(value)
                        if value > Rational::from_integer(Integer::zero())
                            && value < Rational::from_integer(Integer::one()) =>
                    {
                        Some(AggregateKind::Quantile(value))
                    }
                    Ok(_) | Err(super::probabilistic::ExactFault::ZeroDenominator) => {
                        refusals.push(TemporalCause::InvalidAggregateValue { span: level.span });
                        None
                    }
                    Err(super::probabilistic::ExactFault::AboveCeiling { bits }) => {
                        return Err(located(
                            LimitExceeded::new(
                                Setting::S3RationalBits,
                                declarations.timed.rational_bits,
                                u128::from(bits),
                            ),
                            declarations,
                            level.span,
                        ));
                    }
                }
            }
        };
        // FR-194: an omitted `min_count` is the term written `min_count 1`.
        if let (Some(kind), Some(window)) = (kind, window) {
            aggregates.insert(
                id.index(),
                CheckedAggregate {
                    kind,
                    window,
                    min_count: atom.term.min_count.as_ref().map_or(1, |count| count.value),
                    comparison: atom.comparison,
                },
            );
        }
    }
    let CheckedFairness {
        operations: fairness,
        operation_sources: fairness_sources,
        protocols: protocol_fairness,
        order: fairness_order,
    } = checked_fairness(form, bounded, declarations, types.first(), &mut refusals);
    if refusals.len() > 1
        && form
            .formula
            .nodes()
            .iter()
            .any(|node| matches!(node, TemporalNodeForm::AggregateAtom(_)))
    {
        refusals.sort_by_key(|cause| cause.span().start);
        return Err(refuse(TemporalCause::Multiple { causes: refusals }));
    }
    if let Some(first) = refusals.into_iter().min_by_key(|cause| cause.span().start) {
        return Err(refuse(first));
    }

    let horizon = if bounded {
        Some(formula_horizon(declaration, declarations)?)
    } else {
        None
    };

    let roots: Vec<&ValueType> = types.iter().collect();
    let parameter_domains = classify_domains(
        &roots,
        declarations.scope.types(),
        declarations.position_limit,
    )
    .map_err(|failure| match failure {
        ClassifyFailure::Limit(limit) => located(limit, declarations, declaration.span),
        ClassifyFailure::Fault(fault) => StageFailure::Fault(fault),
    })?;

    let intervals: BTreeMap<TemporalNodeId, Option<CheckedInterval>> = operators
        .iter()
        .map(|operator| (operator.node, operator.interval.clone()))
        .collect();
    let formula = build_formula(&form.formula, &intervals)?;
    let populations: Vec<PopulationDomain> = match types.first() {
        Some(ValueType::Reference(object)) => populations_overlapping(
            declarations.models,
            object.clone(),
            declarations.scope.types(),
        )
        .into_iter()
        .filter(|domain| domain.maximum.is_none())
        .collect(),
        _ => Vec::new(),
    };
    let property_form = property_form(profile, model_subject, &formula);
    let activation = match &form.activation {
        ActivationForm::Origin => Activation::Origin,
        ActivationForm::Each { when, .. } => Activation::Each {
            guarded: when.is_some(),
        },
    };
    let timed_form = (time_binding.is_some() || role_unit.is_some())
        .then(|| timed::property_form(&formula, activation));
    let unsupported_punctual = timed_form
        .as_ref()
        .and_then(|form| timed::unsupported_punctual(form, &punctual));
    let over_type = types
        .into_iter()
        .next()
        .ok_or_else(|| fault("over-type-resolved"))?;

    let (time_binding_form, binding_unit) = match (&time_binding, &role_unit) {
        (Some(binding), _) => (timed::MODEL_TIME, Some(binding.unit.as_str())),
        (None, Some(unit)) => ("role-clock", Some(unit.as_str())),
        (None, None) => (MODEL_STEPS, None),
    };
    Ok(CheckedTemporalClause {
        name: form.name.name.clone(),
        span: declaration.span,
        profile,
        profile_ref,
        over: (form.over.name.name.clone(), over_type),
        clock_binding: clock_binding(
            declarations.package_name,
            &clock.text,
            time_binding_form,
            binding_unit,
        )
        .map_err(|_| fault("clock-binding-keyed"))?,
        clock: clock.text,
        operators,
        horizon,
        claim: TemporalClaim {
            kind: Capability::TemporalSatisfaction,
            parameter_domains,
            infinite_trace: !bounded,
            populations,
            fairness: fairness.iter().map(FairnessConstraint::kind).collect(),
            punctual: unsupported_punctual,
            model_subject,
        },
        formula,
        source_parts: SourceParts {
            formula_spans: form
                .formula
                .nodes()
                .iter()
                .map(TemporalNodeForm::span)
                .collect(),
            first_fairness_span: form.fairness.first().map(|constraint| constraint.span),
        },
        activation,
        trigger,
        captures,
        fairness,
        fairness_sources,
        fairness_order,
        protocol_fairness,
        aggregates,
        property_form,
        time_binding,
        role_unit,
        timed_form,
        timed,
    })
}

/// The clock role a trace-subject clause reads when it writes no `clock`
/// (FR-610 "Unwritten clock").
pub const DEFAULT_CLOCK_ROLE: &str = "default";

/// The time-unit spellings FR-610 "Unit-spelled role" reserves whether or
/// not the unit declares them.
const UNIT_SPELLINGS: [&str; 9] = ["ps", "ns", "us", "µs", "ms", "s", "min", "h", "d"];

/// The clause's clock, as the check reads it: the written clock string, or
/// the default an unwritten one stands for, with the span a refusal about it
/// names.
///
/// - Over a model subject (FR-233) the name is `model-steps` or `model-time`
///   under every profile ("Other names"); `model-steps` under the timed
///   profile contradicts it ("The timed profile reads model time"); an
///   unwritten clock is its profile's default (FR-942): `model-time` under
///   the timed profile and `model-steps` under every other, written out so
///   its binding key equals the written form's. An unwritten `model-time`
///   is located at the `using` alias, so [`timed::binding`] refuses it there
///   over an untimed model.
/// - Over a trace subject (FR-610) the name is a free role; one that spells a
///   time unit or a model binding name refuses under the four step-counting
///   profiles, and an unwritten clock is the role `default`. A timed clause
///   over a trace subject is [`timed::binding`]'s.
#[ix_trace_rs::string_edge]
fn clause_clock(
    written: Option<&fsl_forms::ClockForm>,
    profile: TemporalProfile,
    over: &ValueType,
    declarations: &TemporalDeclarations<'_>,
    alias: Span,
    clause: Span,
) -> Result<fsl_forms::ClockForm, TemporalCause> {
    let default = |text: &str| fsl_forms::ClockForm {
        text: text.to_owned(),
        span: clause,
    };
    let timed_profile = profile == TemporalProfile::Timed;
    if !matches!(over, ValueType::Reference(_)) {
        let Some(written) = written else {
            return Ok(default(DEFAULT_CLOCK_ROLE));
        };
        let role = written.text.as_str();
        let spells_unit = UNIT_SPELLINGS.contains(&role)
            || matches!(
                declarations.timed.units.scale(role),
                Ok(_) | Err(TimeUnitCause::AffineUnit { .. })
            );
        // FR-610 "Unit-spelled role" refuses under every profile; under the
        // timed profile the model binding names are `role_binding`'s to refuse.
        let model_name = role == MODEL_STEPS || role == timed::MODEL_TIME;
        if spells_unit || (!timed_profile && model_name) {
            return Err(TemporalCause::ClockRoleSpellsTick {
                role: role.to_owned(),
                profile,
                span: written.span,
            });
        }
        return Ok(written.clone());
    }
    match written {
        Some(written) if written.text != MODEL_STEPS && written.text != timed::MODEL_TIME => {
            Err(TemporalCause::ModelClockName {
                clock: written.text.clone(),
                span: written.span,
            })
        }
        Some(written) if timed_profile && written.text == MODEL_STEPS => {
            Err(TemporalCause::TimedProfileModelSteps { span: written.span })
        }
        Some(written) => Ok(written.clone()),
        None if timed_profile => Ok(fsl_forms::ClockForm {
            text: timed::MODEL_TIME.to_owned(),
            span: alias,
        }),
        None => Ok(default(MODEL_STEPS)),
    }
}

/// The clock name that binds a model subject's steps (FR-233, ADR-026 CB-1).
const MODEL_STEPS: &str = "model-steps";

/// The checked fairness set (FR-123, FR-129, FR-212): each constraint
/// once, in source order of first occurrence. An unmarked kind is `weak`
/// and an unmarked granularity is `whole` (ADR-018 FA-6). A name that is no
/// operation of an admitted model is read as a protocol target (FR-212
/// "Targets at S3"); one that is neither, or a constraint under a bounded
/// profile, pushes its refusal onto `refusals` and joins no set. Each
/// operation member comes with the index of the written constraint it was
/// first read from.
#[implements("FR-212-AC-3")]
fn checked_fairness(
    form: &TemporalClauseForm,
    bounded: bool,
    declarations: &TemporalDeclarations<'_>,
    over: Option<&ValueType>,
    refusals: &mut Vec<TemporalCause>,
) -> CheckedFairness {
    let mut set: Vec<FairnessConstraint> = Vec::new();
    let mut sources = Vec::new();
    let mut protocol_set: Vec<(CheckedProtocolFairness, Span)> = Vec::new();
    let mut order = Vec::new();
    for (index, written) in form.fairness.iter().enumerate() {
        if bounded {
            refusals.push(TemporalCause::FairnessUnderBoundedProfile { span: written.span });
            continue;
        }
        let operation = match resolve_fairness_operation(
            written,
            declarations.scope.for_declaration(&form.name.name),
            over,
        ) {
            Ok(operation) => operation,
            Err(mut refusal @ TemporalCause::UnresolvedFairnessOperation { .. }) => {
                let TemporalCause::UnresolvedFairnessOperation { name, span } = &mut refusal else {
                    unreachable!("the unresolved operation branch retains its variant");
                };
                let name = std::mem::take(name);
                let span = *span;
                match resolve_protocol_target(&name, declarations.protocols) {
                    TargetLookup::Found(protocol, target) => {
                        let constraint = CheckedProtocolFairness {
                            kind: checked_kind(written),
                            protocol,
                            target,
                            granularity: checked_granularity(written),
                        };
                        if !protocol_set.iter().any(|(known, _)| *known == constraint) {
                            order.push(CheckedFairnessMember::Protocol {
                                member: protocol_set.len(),
                                source: index,
                            });
                            protocol_set.push((constraint, span));
                        }
                    }
                    TargetLookup::Missing => {
                        refusals.push(TemporalCause::UnresolvedFairnessOperation { name, span });
                    }
                    TargetLookup::Ambiguous => {
                        refusals.push(TemporalCause::AmbiguousFairnessOperation { name, span });
                    }
                }
                continue;
            }
            Err(cause) => {
                refusals.push(cause);
                continue;
            }
        };
        let constraint = checked_constraint(written, operation);
        if !set.contains(&constraint) {
            order.push(CheckedFairnessMember::Operation(set.len()));
            set.push(constraint);
            sources.push(index);
        }
    }
    CheckedFairness {
        operations: set,
        operation_sources: sources,
        protocols: protocol_set,
        order,
    }
}

/// What a fairness constraint's name resolves to among the unit's
/// protocols.
enum TargetLookup {
    /// One target, of the named protocol.
    Found(String, CheckedProtocolTarget),
    /// No protocol target.
    Missing,
    /// Two or more attempt nodes or branches.
    Ambiguous,
}

/// FR-212 "Targets at S3": the protocol target `name` spells in FSpec
/// FR-430's form, with the protocol it names: `<protocol>` the root,
/// `<protocol>::<node>` an attempt or compensation template and
/// `<protocol>::<parallel>::<branch>` a branch.
fn resolve_protocol_target(name: &str, protocols: &[super::CheckedProtocol]) -> TargetLookup {
    let segments: Vec<&str> = name.split("::").collect();
    let Some((first, rest)) = segments.split_first() else {
        return TargetLookup::Missing;
    };
    let Some(protocol) = protocols.iter().find(|protocol| protocol.name == *first) else {
        return TargetLookup::Missing;
    };
    let tree = &protocol.controls;
    let found: Vec<CheckedProtocolTarget> = match rest {
        [] => vec![CheckedProtocolTarget::Root],
        [node] => {
            let attempts = tree
                .controls
                .iter()
                .filter(|control| {
                    control.step() == super::ControlStep::Attempt && control.name == *node
                })
                .map(|control| CheckedProtocolTarget::AttemptNode { node: control.node });
            let compensations = protocol
                .obligations
                .compensations
                .iter()
                .enumerate()
                .filter(|(_, compensation)| compensation.name == *node)
                .map(|(index, _)| CheckedProtocolTarget::CompensationTemplate { index });
            attempts.chain(compensations).collect()
        }
        [parallel, branch] => tree
            .controls
            .iter()
            .filter(|control| {
                control.step() == super::ControlStep::Parallel && control.name == *parallel
            })
            .flat_map(|control| {
                control
                    .children
                    .iter()
                    .filter_map(|child| tree.control(*child))
                    .filter(|child| {
                        child.step() == super::ControlStep::Branch && child.name == *branch
                    })
                    .map(|_| CheckedProtocolTarget::Branch {
                        parallel: control.node,
                        branch: (*branch).to_owned(),
                    })
            })
            .collect(),
        _ => Vec::new(),
    };
    match found.as_slice() {
        [] => TargetLookup::Missing,
        [target] => TargetLookup::Found(protocol.name.clone(), target.clone()),
        _ => TargetLookup::Ambiguous,
    }
}

/// `written` with its resolved `operation`: an unmarked kind is `weak` and an
/// unmarked granularity is `whole` (ADR-018 FA-6).
pub(crate) fn checked_constraint(
    written: &FairnessConstraintForm,
    operation: FairnessOperation,
) -> FairnessConstraint {
    FairnessConstraint::new(
        checked_kind(written),
        operation,
        checked_granularity(written),
    )
}

/// `written`'s kind: an unmarked kind is `weak` (ADR-018 FA-6).
#[implements("FR-129-AC-1")]
pub(crate) fn checked_kind(written: &FairnessConstraintForm) -> FairnessKind {
    written.kind.unwrap_or(FairnessKind::Weak)
}

/// `written`'s granularity: an unmarked granularity is `whole` (FA-6).
#[implements("FR-123-AC-1", "FR-129-AC-1")]
pub(crate) fn checked_granularity(written: &FairnessConstraintForm) -> FairnessGranularity {
    written.granularity.unwrap_or(FairnessGranularity::Whole)
}

/// The operation a fairness constraint names, resolved in an admitted
/// model object type's effective view (FR-103): `Model::Type::operation`
/// names the type, and an operation written alone is read in the view of the
/// clause's `over` object type. The operation keeps its declaring type, so
/// same-named operations of different types stay distinct.
fn resolve_fairness_operation(
    written: &FairnessConstraintForm,
    scope: SourceScope<'_>,
    over: Option<&ValueType>,
) -> Result<FairnessOperation, TemporalCause> {
    let name = &written.operation;
    let (object, operation) = match name.name.rsplit_once("::") {
        Some((object, operation)) => (scope.object_type_named(object), operation),
        None => (
            match over {
                Some(ValueType::Reference(object)) => Some(object.clone()),
                _ => None,
            },
            name.name.as_str(),
        ),
    };
    let unresolved = || TemporalCause::UnresolvedFairnessOperation {
        name: name.name.clone(),
        span: name.span,
    };
    let object = object.ok_or_else(unresolved)?;
    match scope
        .scope
        .operations()
        .resolve(scope.scope.types(), object, operation)
    {
        OperationLookup::Declared {
            declaring,
            operation,
        } => Ok(FairnessOperation::new(
            declaring,
            operation.name().to_owned(),
        )),
        OperationLookup::Missing => Err(unresolved()),
        OperationLookup::Ambiguous(_) => Err(TemporalCause::AmbiguousFairnessOperation {
            name: name.name.clone(),
            span: name.span,
        }),
    }
}

/// The clause's property form (FR-123 "Property form", ADR-018 TP-1 to
/// TP-4), in the order the requirement states; `None` for a clause that is
/// not over a model subject and for the fixed-sample and timestamped-event
/// profiles, which negotiation settles unsupported.
fn property_form(
    profile: TemporalProfile,
    model_subject: bool,
    formula: &CheckedFormula,
) -> Option<PropertyForm> {
    property_form_with_provision(profile, model_subject, formula, &mut UnmeteredProperty)
        .expect("unmetered property classification cannot refuse")
}

fn property_form_with_provision<P: PropertyProvision>(
    profile: TemporalProfile,
    model_subject: bool,
    formula: &CheckedFormula,
    provision: &mut P,
) -> Result<Option<PropertyForm>, P::Error> {
    provision.work(None)?;
    if !model_subject {
        return Ok(None);
    }
    match profile {
        // The timed profile's forms are FR-234's `TimedPropertyForm`.
        TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow
        | TemporalProfile::Timed => return Ok(None),
        TemporalProfile::EventPositionFalseExtension | TemporalProfile::InfiniteTrace => {}
    }
    if is_reachable_invariant(formula, provision)? {
        Ok(Some(PropertyForm::ReachableInvariant))
    } else if profile == TemporalProfile::EventPositionFalseExtension {
        Ok(Some(PropertyForm::BoundedMltl))
    } else if in_safety_fragment_with_provision(formula, provision)? {
        Ok(Some(PropertyForm::Safety))
    } else {
        Ok(Some(PropertyForm::Liveness))
    }
}

/// Whether the formula is `always holds(I)` with no interval (TP-1).
fn is_reachable_invariant<P: PropertyProvision>(
    formula: &CheckedFormula,
    provision: &mut P,
) -> Result<bool, P::Error> {
    let nodes = formula.nodes();
    provision.work(Some(formula.root().index()))?;
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: None,
        operand,
    }) = nodes.get(formula.root().index())
    else {
        return Ok(false);
    };
    provision.work(Some(operand.index()))?;
    Ok(matches!(
        nodes.get(operand.index()),
        Some(FormulaNode::Holds { .. })
    ))
}

/// Whether the interval is closed: the one an interval operator needs to
/// stay within the safety fragment when its operator is `eventually` or
/// `until` (ADR-018 IV-4). A timed interval always has a finite upper bound
/// (ADR-026 DF-2).
fn is_closed(interval: Option<&CheckedInterval>) -> bool {
    match interval {
        Some(CheckedInterval::Steps(interval)) => {
            matches!(interval.upper(), TemporalUpper::Finite(_))
        }
        Some(CheckedInterval::Timed(_)) => true,
        None => false,
    }
}

/// Whether `node` is a temporal operator rather than a connective or atom.
fn is_temporal_node(node: &FormulaNode) -> bool {
    match node {
        FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => true,
        FormulaNode::Constant(_)
        | FormulaNode::Holds { .. }
        | FormulaNode::Aggregate { .. }
        | FormulaNode::Not(_)
        | FormulaNode::And(..)
        | FormulaNode::Or(..)
        | FormulaNode::Implies(..) => false,
    }
}

/// Whether the formula, in negation normal form, is in ADR-014 A-4's safety
/// fragment as ADR-018 IV-4 amends it (TP-3): atoms, `and`, `or`, `always`,
/// `release`, the past operators, and `eventually` and `until` only with a
/// closed interval. A top-down pass tracks each node's polarity, so `not`
/// and `implies` are read as negation normal form would write them: a
/// negated `eventually` is an `always`, a negated `until` a `release`, and
/// the reverse. The arena puts an operator before its operands, so one pass
/// reaches every node after its parent.
pub(crate) fn in_safety_fragment(formula: &CheckedFormula) -> bool {
    in_safety_fragment_with_provision(formula, &mut UnmeteredProperty)
        .expect("unmetered safety classification cannot refuse")
}

fn in_safety_fragment_with_provision<P: PropertyProvision>(
    formula: &CheckedFormula,
    provision: &mut P,
) -> Result<bool, P::Error> {
    let nodes = formula.nodes();
    let mut negated = Vec::new();
    provision.room(&mut negated, nodes.len(), None)?;
    negated.resize(nodes.len(), false);
    for (index, node) in nodes.iter().enumerate() {
        provision.work(Some(index))?;
        let here = negated.get(index).copied().unwrap_or(false);
        let (admitted, first, second) = match node {
            FormulaNode::Constant(_)
            | FormulaNode::Holds { .. }
            | FormulaNode::Aggregate { .. }
            | FormulaNode::And(..)
            | FormulaNode::Or(..) => (true, here, here),
            FormulaNode::Not(_) | FormulaNode::Implies(..) => (true, !here, here),
            FormulaNode::Unary {
                operator, interval, ..
            } => {
                let admitted = match operator {
                    UnaryTemporal::Once | UnaryTemporal::Historically => true,
                    UnaryTemporal::Always => !here || is_closed(interval.as_ref()),
                    UnaryTemporal::Eventually => here || is_closed(interval.as_ref()),
                };
                (admitted, here, here)
            }
            FormulaNode::Binary {
                operator, interval, ..
            } => {
                let admitted = match operator {
                    BinaryTemporal::Since | BinaryTemporal::Triggered => true,
                    BinaryTemporal::Release => !here || is_closed(interval.as_ref()),
                    BinaryTemporal::Until => here || is_closed(interval.as_ref()),
                };
                (admitted, here, here)
            }
        };
        if !admitted {
            return Ok(false);
        }
        for (operand, polarity) in node.operands().zip([first, second]) {
            provision.work(Some(index))?;
            if let Some(slot) = negated.get_mut(operand.index()) {
                *slot = polarity;
            }
        }
    }
    Ok(true)
}

/// The checked formula of `form`: the arena order is kept, so an operator
/// still precedes its operands.
pub(crate) fn build_formula(
    form: &TemporalFormulaForm,
    intervals: &BTreeMap<TemporalNodeId, Option<CheckedInterval>>,
) -> Result<CheckedFormula, StageFailure<SemanticCheckRefusal>> {
    let node = |id: &TemporalNodeId| FormulaNodeId(id.index());
    let mut nodes = Vec::with_capacity(form.nodes().len());
    for (id, written) in form.iter() {
        let checked = match written {
            TemporalNodeForm::Constant { value, .. } => FormulaNode::Constant(*value),
            TemporalNodeForm::Holds { span, .. } => FormulaNode::Holds { span: *span },
            TemporalNodeForm::AggregateAtom(atom) => FormulaNode::Aggregate { span: atom.span },
            TemporalNodeForm::Operator(operator) => {
                let interval = intervals
                    .get(&id)
                    .cloned()
                    .ok_or_else(|| fault("operator-has-checked-interval"))?;
                match (operator.operator, operator.operands.as_slice()) {
                    (TemporalOperator::Not, [only]) => FormulaNode::Not(node(only)),
                    (TemporalOperator::And, [left, right]) => {
                        FormulaNode::And(node(left), node(right))
                    }
                    (TemporalOperator::Or, [left, right]) => {
                        FormulaNode::Or(node(left), node(right))
                    }
                    (TemporalOperator::Implies, [left, right]) => {
                        FormulaNode::Implies(node(left), node(right))
                    }
                    (TemporalOperator::Eventually, [operand]) => {
                        unary(UnaryTemporal::Eventually, interval, node(operand))
                    }
                    (TemporalOperator::Always, [operand]) => {
                        unary(UnaryTemporal::Always, interval, node(operand))
                    }
                    (TemporalOperator::Once, [operand]) => {
                        unary(UnaryTemporal::Once, interval, node(operand))
                    }
                    (TemporalOperator::Historically, [operand]) => {
                        unary(UnaryTemporal::Historically, interval, node(operand))
                    }
                    (TemporalOperator::Until, [left, right]) => {
                        binary(BinaryTemporal::Until, interval, node(left), node(right))
                    }
                    (TemporalOperator::Release, [left, right]) => {
                        binary(BinaryTemporal::Release, interval, node(left), node(right))
                    }
                    (TemporalOperator::Since, [left, right]) => {
                        binary(BinaryTemporal::Since, interval, node(left), node(right))
                    }
                    (TemporalOperator::Triggered, [left, right]) => {
                        binary(BinaryTemporal::Triggered, interval, node(left), node(right))
                    }
                    (
                        TemporalOperator::Not
                        | TemporalOperator::And
                        | TemporalOperator::Or
                        | TemporalOperator::Implies
                        | TemporalOperator::Eventually
                        | TemporalOperator::Always
                        | TemporalOperator::Once
                        | TemporalOperator::Historically
                        | TemporalOperator::Until
                        | TemporalOperator::Release
                        | TemporalOperator::Since
                        | TemporalOperator::Triggered,
                        _,
                    ) => return Err(fault("operator-arity")),
                }
            }
        };
        nodes.push(checked);
    }
    let root = FormulaNodeId(form.root().index());
    for (index, node) in nodes.iter().enumerate() {
        if node
            .operands()
            .any(|operand| operand.0 <= index || operand.0 >= nodes.len())
        {
            return Err(fault("operands-follow-operator"));
        }
    }
    if root.0 >= nodes.len() {
        return Err(fault("root-in-arena"));
    }
    Ok(CheckedFormula { nodes, root })
}

fn unary(
    operator: UnaryTemporal,
    interval: Option<CheckedInterval>,
    operand: FormulaNodeId,
) -> FormulaNode {
    FormulaNode::Unary {
        operator,
        interval,
        operand,
    }
}

fn binary(
    operator: BinaryTemporal,
    interval: Option<CheckedInterval>,
    left: FormulaNodeId,
    right: FormulaNodeId,
) -> FormulaNode {
    FormulaNode::Binary {
        operator,
        interval,
        left,
        right,
    }
}

/// Why a formula's horizon could not be computed.
pub(crate) enum HorizonFault {
    /// A sum of interval upper bounds past `u64`, at the operator whose
    /// interval overflowed.
    Overflow {
        /// The operator's span.
        span: Span,
        /// The greatest reach of its operands.
        deepest: u64,
        /// Its own interval's upper bound.
        own: u64,
    },
    /// A broken invariant of the formula's arena.
    Broken(&'static str),
}

/// A bounded formula's horizon (ADR-014 TR-4): the greatest sum of interval
/// upper bounds along a path from the root. Each node's operands follow it
/// in the arena, so one reverse pass computes every reach from its
/// operands'. A timed interval never reaches here: its caller refuses it
/// before the horizon is computed.
pub(crate) fn horizon(formula: &TemporalFormulaForm) -> Result<u64, HorizonFault> {
    let nodes = formula.nodes();
    let rows = nodes.iter().enumerate().filter_map(|(index, node)| {
        let TemporalNodeForm::Operator(operator) = node else {
            return None;
        };
        let own = match &operator.interval {
            Some(OperatorInterval::Steps(IntervalForm {
                upper: IntervalUpper::Finite(upper),
                ..
            })) => *upper,
            Some(OperatorInterval::Steps(_) | OperatorInterval::Timed(_)) | None => 0,
        };
        Some(ReachRow {
            index,
            operands: operator
                .operands
                .iter()
                .map(|operand| operand.index())
                .collect(),
            own,
        })
    });
    greatest_reach(nodes.len(), formula.root().index(), rows).map_err(|fault| match fault {
        ReachFault::Overflow {
            index,
            deepest,
            own,
        } => match nodes.get(index) {
            Some(TemporalNodeForm::Operator(operator)) => HorizonFault::Overflow {
                span: operator.operator_span,
                deepest,
                own,
            },
            Some(_) | None => HorizonFault::Broken("operator-in-arena"),
        },
        ReachFault::Broken(invariant) => HorizonFault::Broken(invariant),
    })
}

/// One operator of a formula arena, as the horizon reads it.
struct ReachRow {
    /// The operator's arena index.
    index: usize,
    /// Its operands' arena indices, each after `index`.
    operands: Vec<usize>,
    /// Its own interval's finite upper bound; 0 for none.
    own: u64,
}

/// Why [`greatest_reach`] found no horizon.
enum ReachFault {
    /// The sum of interval upper bounds at the operator `index` passed `u64`.
    Overflow {
        index: usize,
        deepest: u64,
        own: u64,
    },
    /// A broken invariant of the formula's arena.
    Broken(&'static str),
}

/// The greatest sum of interval upper bounds along a path from `root` of an
/// arena of `len` nodes: each operator's `rows` entry, in arena order, reads
/// its operands' reaches, which a reverse pass has already computed. The one
/// computation behind both the source form's [`horizon`] and the package
/// form's.
fn greatest_reach(
    len: usize,
    root: usize,
    rows: impl DoubleEndedIterator<Item = ReachRow>,
) -> Result<u64, ReachFault> {
    let mut reach = vec![0_u64; len];
    for row in rows.rev() {
        let mut deepest = 0_u64;
        for operand in &row.operands {
            if *operand <= row.index {
                return Err(ReachFault::Broken("operands-follow-operator"));
            }
            deepest = deepest.max(
                *reach
                    .get(*operand)
                    .ok_or(ReachFault::Broken("operand-in-arena"))?,
            );
        }
        let Some(total) = deepest.checked_add(row.own) else {
            return Err(ReachFault::Overflow {
                index: row.index,
                deepest,
                own: row.own,
            });
        };
        *reach
            .get_mut(row.index)
            .ok_or(ReachFault::Broken("operator-in-arena"))? = total;
    }
    reach
        .get(root)
        .copied()
        .ok_or(ReachFault::Broken("root-in-arena"))
}

/// The horizon of the clause `declaration`: a sum past `u64` is a work-budget
/// stage limit located at the operator whose interval overflowed.
fn formula_horizon(
    declaration: &TemporalDeclaration,
    declarations: &TemporalDeclarations<'_>,
) -> Result<u64, StageFailure<SemanticCheckRefusal>> {
    horizon(&declaration.form.formula).map_err(|fault| match fault {
        HorizonFault::Overflow { span, deepest, own } => {
            let limit = LimitExceeded::new(
                Setting::S3WorkUnits,
                u64::MAX,
                u128::from(deepest) + u128::from(own),
            );
            located(limit, declarations, span)
        }
        HorizonFault::Broken(invariant) => self::fault(invariant),
    })
}

/// Whether `refusal` of the clause `form` is located after its `on each`
/// activation's binder, in the guard or the body, so that the guard is checked
/// first (FR-337 "`on each` activation at S3").
pub(crate) fn refuses_after_activation(
    form: &TemporalClauseForm,
    refusal: &SemanticCheckRefusal,
) -> bool {
    let ActivationForm::Each { parameter, .. } = &form.activation else {
        return false;
    };
    let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        return false;
    };
    cause.span().start > parameter.name.span.end
}

#[cfg(any(test, feature = "test-support"))]
impl CheckedTemporalClause {
    /// The clause with its profile replaced after S3 (test-support only): a
    /// clause no well-formed request carries.
    #[must_use]
    pub fn with_profile_after_s3(mut self, profile: TemporalProfile) -> Self {
        self.profile = profile;
        self
    }

    /// The clause with its property form replaced after S3 (test-support
    /// only): a clause no well-formed request carries.
    #[must_use]
    pub fn with_property_form_after_s3(mut self, form: Option<PropertyForm>) -> Self {
        self.property_form = form;
        self
    }
}

/// Every `temporal` clause of `package`, checked by the family alone, as
/// the package check runs it before its `holds` conditions are typed
/// (test-support only).
#[cfg(any(test, feature = "test-support"))]
pub fn check_clauses(
    package: &crate::check::PackageDeclarations,
) -> Vec<Result<CheckedTemporalClause, StageFailure<SemanticCheckRefusal>>> {
    let scope = Scope::new(
        package.types.clone(),
        package.operations.clone(),
        package.enums.clone(),
        package.aliases.clone(),
        Vec::new(),
        None,
        Vec::new(),
    );
    let units = super::time_units::TimeUnits::new(
        &package.units,
        &package.nominal_spans,
        &package.models,
        &package.dimension_equivalences,
        &package.source,
        &package.package_name,
    );
    let declarations = TemporalDeclarations {
        scope: &scope,
        selections: &package.temporal_selections,
        source: &package.source,
        package_name: &package.package_name,
        embedding: None,
        position_limit: 10_000,
        models: &package.models,
        protocols: &[],
        timed: TimedContext {
            units: &units,
            time_sources: &package.time_sources,
            rational_bits: filament_semantic_value::checking::CheckingLimits::default()
                .rational_bits(),
            clock_units: &package.clock_units,
        },
    };
    package
        .temporal_clauses
        .iter()
        .map(|clause| {
            let mut meter =
                filament_exact::Meter::new(crate::check::family::SCALAR_LIMITS_UNLIMITED);
            let mut diagnostics = crate::family::DiagnosticSink::default();
            let mut scopes = crate::family::ScopeStack::default();
            let mut cx = CheckContext::new(
                &declarations,
                crate::family::StageLimits {
                    input_bytes: u64::MAX,
                    node_count: u64::MAX,
                },
                &mut meter,
                &mut diagnostics,
                &mut scopes,
            );
            TemporalTraceFamily::check(clause, &mut cx).map(Staged::into_value)
        })
        .collect()
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests;

/// One formula node of a temporal clause as a checked package carries it
/// (FR-940 "Package forms of the source-checked evaluators"): the node's
/// operation and the arena positions of its operands, in the arena order the
/// source form gives its nodes (an operator before its operands).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageFormulaNode {
    /// `true` or `false`.
    Constant(bool),
    /// A `holds(e)` atom, with the span of the whole atom.
    Holds {
        /// The span of the whole `holds(e)`.
        span: Span,
    },
    /// A window aggregate atom. Its checked arguments and consuming uses
    /// remain on the admitted package owner read by the window evaluator.
    Aggregate {
        /// The span of the whole aggregate atom.
        span: Span,
        /// The admitted aggregate's checked window and comparison facts.
        aggregate: Box<CheckedAggregate>,
    },
    /// `not`.
    Not(usize),
    /// `and`.
    And(usize, usize),
    /// `or`.
    Or(usize, usize),
    /// `implies`.
    Implies(usize, usize),
    /// A unary temporal operator.
    Unary {
        /// Which operator.
        operator: UnaryTemporal,
        /// Its step interval, when it has one.
        interval: Option<CheckedInterval>,
        /// Its operand.
        operand: usize,
    },
    /// A binary temporal operator.
    Binary {
        /// Which operator.
        operator: BinaryTemporal,
        /// Its step interval, when it has one.
        interval: Option<CheckedInterval>,
        /// Its left operand.
        left: usize,
        /// Its right operand.
        right: usize,
    },
}

/// What a checked package carries of one temporal clause (FR-940): the
/// facts [`CheckedTemporalClause::of_package_form`] rebuilds the clause's
/// model-check form from, each read from the package's admitted nodes,
/// source map and identity rows.
#[derive(Clone, Debug)]
pub struct PackageClauseForm {
    /// The clause's declared name, from its `temporal_clause_names` row.
    pub name: String,
    /// The clause's source span: the whole declaration, from its name
    /// row's `declaration_region` (FSpec FR-322 "Clause declaration regions").
    pub span: Span,
    /// The clause's temporal profile, from its profile law.
    pub profile: TemporalProfile,
    /// The name of the package that declares the clause.
    pub package_name: String,
    /// The `over` parameter's name and type.
    pub over: (String, ValueType),
    /// The clock role, as the clause node spells it.
    pub clock: String,
    /// How the clause activates.
    pub activation: Activation,
    /// An `on each` activation's trigger binder.
    pub trigger: Option<(String, ValueType)>,
    /// The captures in source order.
    pub captures: Vec<(String, ValueType)>,
    /// The formula's nodes in arena order; the root is the first.
    pub formula: Vec<PackageFormulaNode>,
    /// Exact authored interval members, indexed by the admitted Formula visit.
    /// The shared pair retains its original source-arena ordinal separately.
    pub temporal_intervals: Vec<Option<filament_contract_model::CheckedTemporalIntervalSource>>,
    /// The admitted model-operation fairness constraints, in first-occurrence
    /// order, with their authenticated effective declaring identities.
    pub fairness: Vec<FairnessConstraint>,
    /// Admitted protocol fairness targets, in first-occurrence order.
    pub protocol_fairness: Vec<(CheckedProtocolFairness, Span)>,
    /// Unified authored order of operation and protocol fairness members.
    pub fairness_order: Vec<PackageFairnessMember>,
    /// The populations of the `over` type with no authored maximum.
    pub populations: Vec<PopulationDomain>,
}

/// A first-occurrence entry in [`PackageClauseForm`]'s fairness sets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackageFairnessMember {
    /// An index into `PackageClauseForm::fairness`.
    Operation(usize),
    /// A protocol fairness index and its source member index.
    Protocol {
        /// An index into `PackageClauseForm::protocol_fairness`.
        member: usize,
        /// The first written occurrence's index in the clause fairness set.
        source: usize,
    },
}

/// Why no package form of a temporal clause was built (FR-940): a fact the
/// package route does not read yet, never a clause built without it.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageClauseRefusal {
    /// The selected package execution form does not admit the clause's
    /// profile, or the profile does not admit the supplied fairness.
    #[error("the package form does not read the {0:?} profile yet")]
    Profile(TemporalProfile),
    /// The formula's arena does not place each operator before its operands.
    #[error("the package formula is not an arena in operator order")]
    Arena,
    /// The formula's horizon passes `u64`: the work-budget stage limit the
    /// source form raises at the same sum.
    #[error("the package formula's horizon exceeds the work-unit limit")]
    Horizon(LimitExceeded),
    /// The parameter types do not classify within the position limit.
    #[error("the clause's parameter domains do not classify: {0:?}")]
    Domains(crate::family::ClassifyFailure),
    /// The package form's predicates or admitted source facts do not fit its clause.
    #[error("the package state-graph predicates do not fit the claim form")]
    Shape,
    /// The clause's clock binding key is not a node key.
    #[error("the clause's clock binding is not keyed")]
    ClockBinding,
}

/// Why the facts-only package property classification stopped.
#[derive(Debug, thiserror::Error)]
pub enum PackagePropertyRefusal {
    /// The original package formula refusal, without changing its condition.
    #[error(transparent)]
    Form(#[from] PackageClauseRefusal),
    /// The caller's original native ledger denied a charge before its operation.
    #[error(
        "native property charge denied: {denied:?} (bound {configured_bound}, locus {locus:?})"
    )]
    Native {
        /// Original first unpaid resource and attempted amount.
        denied: NativeJoinDeniedCharge,
        /// Original non-owning denial locus, including an earlier caller phase.
        locus: Option<NativeJoinLocus>,
        /// Original configured ceiling for the denied resource.
        configured_bound: u64,
    },
    /// A prepaid working vector could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

impl PackageClauseForm {
    /// Classify the package formula with the source property's classifier.
    ///
    /// Arena conversion, interval copies, classification visits and polarity
    /// storage use the caller's cumulative native ledger. This reads no type
    /// environment, domains, horizon, clock binding, or executable clause.
    /// After the existing profile/fairness check, non-model subjects and
    /// fixed-sample, timestamped and timed profiles retain the classifier's
    /// `None`; this grants no full-clause admission.
    ///
    /// # Errors
    ///
    /// The original profile/fairness or arena refusal, native denial, or paid
    /// reservation failure.
    /// The ledger is never resumed or replaced, including after an earlier denial.
    pub fn property_form_with_budget(
        &self,
        budget: &mut NativeJoinBudget,
    ) -> Result<Option<PropertyForm>, PackagePropertyRefusal> {
        let mut provision = MeteredProperty { budget };
        provision.work(None)?;
        check_package_fairness(self.profile, &self.fairness)?;
        let (formula, _) =
            CheckedFormula::of_package_nodes_with_provision(&self.formula, &mut provision)?;
        property_form_with_provision(
            self.profile,
            matches!(self.over.1, ValueType::Reference(_)),
            &formula,
            &mut provision,
        )
    }
}

fn check_package_fairness(
    profile: TemporalProfile,
    fairness: &[FairnessConstraint],
) -> Result<(), PackageClauseRefusal> {
    if profile.is_bounded() && !fairness.is_empty() {
        return Err(PackageClauseRefusal::Profile(profile));
    }
    Ok(())
}

trait PropertyProvision {
    type Error: From<PackageClauseRefusal>;

    fn work(&mut self, row: Option<usize>) -> Result<(), Self::Error>;
    fn room<T>(
        &mut self,
        list: &mut Vec<T>,
        additional: usize,
        row: Option<usize>,
    ) -> Result<(), Self::Error>;
    fn interval(
        &mut self,
        interval: &Option<CheckedInterval>,
        row: usize,
    ) -> Result<Option<CheckedInterval>, Self::Error>;
}

struct UnmeteredProperty;

impl PropertyProvision for UnmeteredProperty {
    type Error = PackageClauseRefusal;

    fn work(&mut self, _: Option<usize>) -> Result<(), Self::Error> {
        Ok(())
    }
    fn room<T>(
        &mut self,
        list: &mut Vec<T>,
        additional: usize,
        _: Option<usize>,
    ) -> Result<(), Self::Error> {
        list.reserve(additional);
        Ok(())
    }
    fn interval(
        &mut self,
        interval: &Option<CheckedInterval>,
        _: usize,
    ) -> Result<Option<CheckedInterval>, Self::Error> {
        Ok(interval.clone())
    }
}

struct MeteredProperty<'a> {
    budget: &'a mut NativeJoinBudget,
}

impl MeteredProperty<'_> {
    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
        row: Option<usize>,
    ) -> Result<(), PackagePropertyRefusal> {
        let locus = NativeJoinLocus {
            source: row.map_or(
                NativeJoinLocusSource::Package,
                NativeJoinLocusSource::AdapterRow,
            ),
            form: "package_clause_property",
        };
        self.budget
            .accounted_charge(kind, amount, locus)
            .map_err(|denied| PackagePropertyRefusal::Native {
                denied,
                locus: self.budget.first_unpaid_locus(),
                configured_bound: match denied.kind {
                    NativeJoinChargeKind::Work => self.budget.work_limit(),
                    NativeJoinChargeKind::Storage => self.budget.storage_limit(),
                },
            })
    }

    fn integer(&mut self, integer: &Integer, row: usize) -> Result<(), PackagePropertyRefusal> {
        self.work(Some(row))?;
        let footprint = integer.copy_footprint();
        if footprint.bytes != 0 {
            self.charge(
                NativeJoinChargeKind::Storage,
                1 + footprint.bytes as u128,
                Some(row),
            )?;
        }
        Ok(())
    }
}

impl PropertyProvision for MeteredProperty<'_> {
    type Error = PackagePropertyRefusal;

    fn work(&mut self, row: Option<usize>) -> Result<(), Self::Error> {
        self.charge(NativeJoinChargeKind::Work, 1, row)
    }
    fn room<T>(
        &mut self,
        list: &mut Vec<T>,
        additional: usize,
        row: Option<usize>,
    ) -> Result<(), Self::Error> {
        let needed = list.len() as u128 + additional as u128;
        if needed > list.capacity() as u128 {
            let target = needed.max(list.capacity().saturating_mul(2) as u128);
            self.charge(NativeJoinChargeKind::Storage, 1 + target, row)?;
            list.try_reserve_exact(usize::try_from(target).unwrap_or(usize::MAX) - list.len())?;
        }
        Ok(())
    }
    fn interval(
        &mut self,
        interval: &Option<CheckedInterval>,
        row: usize,
    ) -> Result<Option<CheckedInterval>, Self::Error> {
        if let Some(CheckedInterval::Timed(timed)) = interval {
            for rational in std::iter::once(timed.lower()).chain(timed.upper()) {
                self.integer(rational.numerator(), row)?;
                self.integer(rational.denominator(), row)?;
            }
        }
        Ok(interval.clone())
    }
}

impl CheckedFormula {
    /// Rebuild the shared package formula arena without retaining source bodies.
    pub(crate) fn of_package_nodes(
        formula: &[PackageFormulaNode],
    ) -> Result<(Self, Vec<CheckedOperator>), PackageClauseRefusal> {
        Self::of_package_nodes_with_provision(formula, &mut UnmeteredProperty)
    }

    #[implements("FR-531-AC-76")]
    fn of_package_nodes_with_provision<P: PropertyProvision>(
        formula: &[PackageFormulaNode],
        provision: &mut P,
    ) -> Result<(Self, Vec<CheckedOperator>), P::Error> {
        // Preserve an earlier denial even for an empty formula, before reserving.
        provision.work(None)?;
        let mut nodes = Vec::new();
        provision.room(&mut nodes, formula.len(), None)?;
        let mut operators = Vec::new();
        for (index, node) in formula.iter().enumerate() {
            provision.work(Some(index))?;
            let id = |operand: &usize| FormulaNodeId(*operand);
            let (checked, operator) = match node {
                PackageFormulaNode::Constant(value) => (FormulaNode::Constant(*value), None),
                PackageFormulaNode::Holds { span } => (FormulaNode::Holds { span: *span }, None),
                PackageFormulaNode::Aggregate { span, .. } => {
                    (FormulaNode::Aggregate { span: *span }, None)
                }
                PackageFormulaNode::Not(only) => {
                    (FormulaNode::Not(id(only)), Some(TemporalOperator::Not))
                }
                PackageFormulaNode::And(left, right) => (
                    FormulaNode::And(id(left), id(right)),
                    Some(TemporalOperator::And),
                ),
                PackageFormulaNode::Or(left, right) => (
                    FormulaNode::Or(id(left), id(right)),
                    Some(TemporalOperator::Or),
                ),
                PackageFormulaNode::Implies(left, right) => (
                    FormulaNode::Implies(id(left), id(right)),
                    Some(TemporalOperator::Implies),
                ),
                PackageFormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => (
                    FormulaNode::Unary {
                        operator: *operator,
                        interval: provision.interval(interval, index)?,
                        operand: id(operand),
                    },
                    Some(match operator {
                        UnaryTemporal::Eventually => TemporalOperator::Eventually,
                        UnaryTemporal::Always => TemporalOperator::Always,
                        UnaryTemporal::Once => TemporalOperator::Once,
                        UnaryTemporal::Historically => TemporalOperator::Historically,
                    }),
                ),
                PackageFormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => (
                    FormulaNode::Binary {
                        operator: *operator,
                        interval: provision.interval(interval, index)?,
                        left: id(left),
                        right: id(right),
                    },
                    Some(match operator {
                        BinaryTemporal::Until => TemporalOperator::Until,
                        BinaryTemporal::Release => TemporalOperator::Release,
                        BinaryTemporal::Since => TemporalOperator::Since,
                        BinaryTemporal::Triggered => TemporalOperator::Triggered,
                    }),
                ),
            };
            for operand in checked.operands() {
                provision.work(Some(index))?;
                if operand.0 <= index || operand.0 >= formula.len() {
                    return Err(PackageClauseRefusal::Arena.into());
                }
            }
            if let Some(operator) = operator {
                provision.room(&mut operators, 1, Some(index))?;
                let interval = match &checked {
                    FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                        provision.interval(interval, index)?
                    }
                    _ => None,
                };
                operators.push(CheckedOperator {
                    node: TemporalNodeId::from_index(index),
                    operator,
                    written_interval: interval.is_some(),
                    interval,
                });
            }
            nodes.push(checked);
        }
        if nodes.is_empty() {
            return Err(PackageClauseRefusal::Arena.into());
        }
        Ok((
            Self {
                nodes,
                root: FormulaNodeId(0),
            },
            operators,
        ))
    }
}

/// A bounded package formula's horizon, as [`horizon`] reads it from the
/// source form. Each operator precedes its operands in the arena; a sum past
/// `u64` is the work-budget stage limit the source form raises.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
pub(crate) fn package_horizon(nodes: &[FormulaNode]) -> Result<u64, PackageClauseRefusal> {
    let rows = nodes.iter().enumerate().filter_map(|(index, node)| {
        let (operands, interval) = match node {
            FormulaNode::Constant(_)
            | FormulaNode::Holds { .. }
            | FormulaNode::Aggregate { .. } => return None,
            FormulaNode::Not(operand) => (vec![operand.0], None),
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => (vec![left.0, right.0], None),
            FormulaNode::Unary {
                interval, operand, ..
            } => (vec![operand.0], interval.as_ref()),
            FormulaNode::Binary {
                interval,
                left,
                right,
                ..
            } => (vec![left.0, right.0], interval.as_ref()),
        };
        let own = match interval {
            Some(CheckedInterval::Steps(steps)) => match steps.upper() {
                TemporalUpper::Finite(upper) => upper,
                TemporalUpper::Open => 0,
            },
            Some(CheckedInterval::Timed(_)) | None => 0,
        };
        Some(ReachRow {
            index,
            operands,
            own,
        })
    });
    greatest_reach(nodes.len(), 0, rows).map_err(|fault| match fault {
        ReachFault::Overflow { deepest, own, .. } => {
            PackageClauseRefusal::Horizon(LimitExceeded::new(
                Setting::S3WorkUnits,
                u64::MAX,
                u128::from(deepest) + u128::from(own),
            ))
        }
        ReachFault::Broken(_) => PackageClauseRefusal::Arena,
    })
}

impl CheckedTemporalClause {
    /// Rebuild a timed model clause using its admitted model-time binding.
    /// Trace-run forms remain independent of the model's clock selection.
    ///
    /// # Errors
    /// Returns the ordinary package-form refusal for malformed facts, a
    /// mismatched profile or clock, or an unavailable punctual source span.
    #[implements("FR-234-AC-1", "FR-234-AC-3", "FR-940-AC-6", "FSpec-FR-322-AC-664")]
    pub fn of_package_model_time_form(
        form: PackageClauseForm,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        position_limit: u64,
        binding: ModelTimeBinding,
    ) -> Result<Self, PackageClauseRefusal> {
        if form.profile != TemporalProfile::Timed {
            return Err(PackageClauseRefusal::Profile(form.profile));
        }
        if form.clock != timed::MODEL_TIME || !matches!(form.over.1, ValueType::Reference(_)) {
            return Err(PackageClauseRefusal::ClockBinding);
        }
        let mut first_punctual = None;
        for (position, node) in form.formula.iter().enumerate() {
            let interval = match node {
                PackageFormulaNode::Unary { interval, .. }
                | PackageFormulaNode::Binary { interval, .. } => interval.as_ref(),
                _ => None,
            };
            if matches!(interval, Some(CheckedInterval::Timed(interval)) if interval.is_punctual())
            {
                let source = form
                    .temporal_intervals
                    .get(position)
                    .and_then(Option::as_ref)
                    .ok_or(PackageClauseRefusal::Shape)?;
                if first_punctual
                    .as_ref()
                    .is_none_or(|(ordinal, _)| source.source_ordinal < *ordinal)
                {
                    let span = Span {
                        start: usize::try_from(source.region.start)
                            .map_err(|_| PackageClauseRefusal::Shape)?,
                        end: usize::try_from(source.region.end)
                            .map_err(|_| PackageClauseRefusal::Shape)?,
                    };
                    first_punctual = Some((source.source_ordinal, span));
                }
            }
        }
        let mut clause = Self::of_package_run_form(form, types, position_limit)?;
        let property = timed::property_form(&clause.formula, clause.activation);
        let punctual = clause.operators.iter().any(|operator| {
            matches!(&operator.interval, Some(CheckedInterval::Timed(interval)) if interval.is_punctual())
        });
        if punctual && !matches!(property, TimedPropertyForm::BoundedWindow { .. }) {
            clause.claim.punctual = first_punctual.map(|(_, span)| span);
        }
        clause.clock_binding = clock_binding(
            clause.clock_binding.package(),
            &clause.clock,
            timed::MODEL_TIME,
            Some(&binding.unit),
        )
        .map_err(|_| PackageClauseRefusal::ClockBinding)?;
        clause.time_binding = Some(binding);
        clause.timed_form = Some(property);
        clause.timed = true;
        Ok(clause)
    }

    /// FR-940: the model-check form of a temporal clause a checked package
    /// carries, rebuilt from `form` as S3 builds it from source: the same
    /// operators, formula, claim, property form and clock binding, so the
    /// model checker reads an equal clause on both routes. `types` is the
    /// package's type environment and `position_limit` S3's domain limit.
    ///
    /// Untimed formulas retain their step intervals and bounded horizon.
    /// Record-trace aggregate atoms retain their formula uses; their admitted
    /// arguments are read by the existing package window evaluator.
    ///
    /// # Errors
    ///
    /// [`PackageClauseRefusal`] as above.
    pub fn of_package_form(
        form: PackageClauseForm,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        position_limit: u64,
    ) -> Result<Self, PackageClauseRefusal> {
        if form.profile == TemporalProfile::Timed {
            return Err(PackageClauseRefusal::Profile(form.profile));
        }
        Self::of_package_run_form(form, types, position_limit)
    }

    /// Rebuild a clause for reference evaluation over supplied traces.
    /// Timed intervals are admitted here; lowering keeps its untimed restriction.
    ///
    /// # Errors
    ///
    /// Returns the same malformed-arena and domain refusals as [`Self::of_package_form`].
    #[implements("FR-531-AC-76", "FR-212-AC-3")]
    pub fn of_package_run_form(
        form: PackageClauseForm,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        position_limit: u64,
    ) -> Result<Self, PackageClauseRefusal> {
        let bounded = form.profile.is_bounded();
        check_package_fairness(form.profile, &form.fairness)?;
        let (formula, operators) = CheckedFormula::of_package_nodes(&form.formula)?;
        let aggregates = form
            .formula
            .into_iter()
            .enumerate()
            .filter_map(|(position, node)| match node {
                PackageFormulaNode::Aggregate { aggregate, .. } => Some((position, *aggregate)),
                _ => None,
            })
            .collect();
        let horizon = bounded
            .then(|| package_horizon(&formula.nodes))
            .transpose()?;
        let mut roots: Vec<&ValueType> = vec![&form.over.1];
        roots.extend(form.trigger.iter().map(|(_, value_type)| value_type));
        roots.extend(form.captures.iter().map(|(_, value_type)| value_type));
        let parameter_domains = classify_domains(&roots, types, position_limit)
            .map_err(PackageClauseRefusal::Domains)?;
        let model_subject = matches!(form.over.1, ValueType::Reference(_));
        if model_subject
            && formula
                .nodes()
                .iter()
                .any(|node| matches!(node, FormulaNode::Aggregate { .. }))
        {
            return Err(PackageClauseRefusal::Shape);
        }
        let property_form = property_form(form.profile, model_subject, &formula);
        let clock_binding = clock_binding(&form.package_name, &form.clock, MODEL_STEPS, None)
            .map_err(|_| PackageClauseRefusal::ClockBinding)?;
        let profile_ref = DefinitionRef::new(
            super::profile::CLAUSE_PROFILE_AUTHORITY,
            form.profile.identity(),
        )
        .map_err(|_| PackageClauseRefusal::Profile(form.profile))?;
        Ok(Self {
            name: form.name,
            span: form.span,
            profile: form.profile,
            profile_ref,
            over: form.over,
            clock: form.clock,
            clock_binding,
            operators,
            horizon,
            claim: TemporalClaim {
                kind: Capability::TemporalSatisfaction,
                parameter_domains,
                infinite_trace: !bounded,
                populations: form
                    .populations
                    .into_iter()
                    .filter(|domain| domain.maximum.is_none())
                    .collect(),
                fairness: form.fairness.iter().map(FairnessConstraint::kind).collect(),
                punctual: None,
                model_subject,
            },
            formula,
            source_parts: SourceParts::default(),
            activation: form.activation,
            trigger: form.trigger,
            captures: form.captures,
            fairness_order: form
                .fairness_order
                .into_iter()
                .map(|member| match member {
                    PackageFairnessMember::Operation(member) => {
                        CheckedFairnessMember::Operation(member)
                    }
                    PackageFairnessMember::Protocol { member, source } => {
                        CheckedFairnessMember::Protocol { member, source }
                    }
                })
                .collect(),
            fairness: form.fairness,
            fairness_sources: Vec::new(),
            protocol_fairness: form.protocol_fairness,
            aggregates,
            property_form,
            time_binding: None,
            role_unit: None,
            timed_form: None,
            timed: false,
        })
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod package_property_budget_tests {
    use super::*;

    fn ledger(work: u64, storage: u64) -> NativeJoinBudget {
        let mut ledger = NativeJoinBudget::new(work, storage);
        ledger.resume();
        ledger
    }

    fn form(formula: Vec<PackageFormulaNode>) -> PackageClauseForm {
        PackageClauseForm {
            name: "Property".into(),
            span: Span { start: 0, end: 1 },
            profile: TemporalProfile::InfiniteTrace,
            package_name: "property-test".into(),
            over: (
                "subject".into(),
                ValueType::Reference(filament_exact::EffectiveId::new(
                    None,
                    filament_exact::OriginalDeclarationKey::new("property-test", "Subject"),
                )),
            ),
            clock: "model-steps".into(),
            activation: Activation::Origin,
            trigger: None,
            captures: vec![],
            formula,
            temporal_intervals: vec![],
            fairness: vec![],
            protocol_fairness: vec![],
            fairness_order: vec![],
            populations: vec![],
        }
    }

    fn holds() -> PackageFormulaNode {
        PackageFormulaNode::Holds {
            span: Span { start: 0, end: 1 },
        }
    }

    fn eventually(interval: Option<CheckedInterval>, operand: usize) -> PackageFormulaNode {
        PackageFormulaNode::Unary {
            operator: UnaryTemporal::Eventually,
            interval,
            operand,
        }
    }

    fn closed() -> CheckedInterval {
        CheckedInterval::Steps(TemporalInterval::new(0, TemporalUpper::Finite(5)).unwrap())
    }

    fn nested() -> PackageClauseForm {
        form(vec![
            PackageFormulaNode::Unary {
                operator: UnaryTemporal::Always,
                interval: None,
                operand: 1,
            },
            PackageFormulaNode::Implies(2, 3),
            holds(),
            eventually(Some(closed()), 4),
            holds(),
        ])
    }

    /// Trace: FR-123-AC-4, FR-1044-AC-1
    #[test]
    fn property_budget_matches_source_classifier_and_independent_property_forms() {
        let source = CheckedFormula {
            root: FormulaNodeId(0),
            nodes: vec![
                FormulaNode::Unary {
                    operator: UnaryTemporal::Always,
                    interval: None,
                    operand: FormulaNodeId(1),
                },
                FormulaNode::Implies(FormulaNodeId(2), FormulaNodeId(3)),
                FormulaNode::Holds {
                    span: Span { start: 0, end: 1 },
                },
                FormulaNode::Unary {
                    operator: UnaryTemporal::Eventually,
                    interval: Some(closed()),
                    operand: FormulaNodeId(4),
                },
                FormulaNode::Holds {
                    span: Span { start: 0, end: 1 },
                },
            ],
        };
        assert_eq!(
            property_form(TemporalProfile::InfiniteTrace, true, &source),
            Some(PropertyForm::Safety)
        );
        assert_eq!(
            CheckedFormula::of_package_nodes(&nested().formula)
                .unwrap()
                .0,
            source
        );

        let invariant = form(vec![
            PackageFormulaNode::Unary {
                operator: UnaryTemporal::Always,
                interval: None,
                operand: 1,
            },
            holds(),
        ]);
        let mut bounded = form(vec![eventually(Some(closed()), 1), holds()]);
        bounded.profile = TemporalProfile::EventPositionFalseExtension;
        let cases = [
            (nested(), PropertyForm::Safety),
            (invariant, PropertyForm::ReachableInvariant),
            (bounded, PropertyForm::BoundedMltl),
            (
                form(vec![eventually(None, 1), holds()]),
                PropertyForm::Liveness,
            ),
            (
                form(vec![
                    PackageFormulaNode::Not(1),
                    eventually(None, 2),
                    holds(),
                ]),
                PropertyForm::Safety,
            ),
            (
                form(vec![
                    PackageFormulaNode::Binary {
                        operator: BinaryTemporal::Until,
                        interval: Some(closed()),
                        left: 1,
                        right: 2,
                    },
                    holds(),
                    holds(),
                ]),
                PropertyForm::Safety,
            ),
            (
                form(vec![
                    PackageFormulaNode::Binary {
                        operator: BinaryTemporal::Until,
                        interval: None,
                        left: 1,
                        right: 2,
                    },
                    holds(),
                    holds(),
                ]),
                PropertyForm::Liveness,
            ),
            (
                form(vec![
                    PackageFormulaNode::Binary {
                        operator: BinaryTemporal::Since,
                        interval: None,
                        left: 1,
                        right: 2,
                    },
                    holds(),
                    holds(),
                ]),
                PropertyForm::Safety,
            ),
        ];
        for (form, expected) in cases {
            let mut budget = ledger(10_000, 10_000);
            assert_eq!(
                form.property_form_with_budget(&mut budget).unwrap(),
                Some(expected)
            );
            let (checked, _) = CheckedFormula::of_package_nodes(&form.formula).unwrap();
            assert_eq!(property_form(form.profile, true, &checked), Some(expected));
        }
    }

    /// Trace: FR-123-AC-4, FR-940-AC-1
    #[test]
    fn property_none_does_not_grant_full_timed_clause_admission() {
        for profile in [
            TemporalProfile::FixedSampleFalseExtension,
            TemporalProfile::TimestampedEventFiniteWindow,
            TemporalProfile::Timed,
        ] {
            let mut form = nested();
            form.profile = profile;
            assert_eq!(
                form.property_form_with_budget(&mut ledger(10_000, 10_000))
                    .unwrap(),
                None
            );
            let (checked, _) = CheckedFormula::of_package_nodes(&form.formula).unwrap();
            assert_eq!(property_form(profile, true, &checked), None);
            if profile == TemporalProfile::Timed {
                let types =
                    filament_semantic_value::declaration::TypeEnvironment::new([], []).unwrap();
                assert_eq!(
                    CheckedTemporalClause::of_package_form(form, &types, 10_000),
                    Err(PackageClauseRefusal::Profile(TemporalProfile::Timed))
                );
            }
        }
        let mut non_model = nested();
        non_model.over.1 = ValueType::Boolean;
        non_model.activation = Activation::Each { guarded: true };
        non_model.trigger = Some(("event".into(), ValueType::Boolean));
        non_model
            .captures
            .push(("captured".into(), ValueType::Integer));
        assert_eq!(
            non_model
                .property_form_with_budget(&mut ledger(10_000, 10_000))
                .unwrap(),
            None
        );
    }

    /// Trace: FR-940-AC-1
    #[test]
    fn property_budget_preserves_arena_refusals_even_for_inapplicable_profiles() {
        for formula in [
            vec![],
            vec![PackageFormulaNode::Not(0)],
            vec![PackageFormulaNode::And(1, usize::MAX), holds()],
        ] {
            let mut form = form(formula);
            form.profile = TemporalProfile::Timed;
            assert_eq!(
                CheckedFormula::of_package_nodes(&form.formula),
                Err(PackageClauseRefusal::Arena)
            );
            assert!(matches!(
                form.property_form_with_budget(&mut ledger(10_000, 10_000)),
                Err(PackagePropertyRefusal::Form(PackageClauseRefusal::Arena))
            ));
        }
    }

    /// Trace: FR-123-AC-4, FR-940-AC-1
    #[test]
    fn property_fairness_guard_keeps_its_original_precedence_over_bad_arenas() {
        let mut form = form(vec![PackageFormulaNode::Not(0)]);
        form.fairness.push(FairnessConstraint::new(
            FairnessKind::Weak,
            FairnessOperation::new(
                filament_exact::EffectiveId::new(
                    None,
                    filament_exact::OriginalDeclarationKey::new("property-test", "Subject"),
                ),
                "advance".into(),
            ),
            FairnessGranularity::Whole,
        ));
        let types = filament_semantic_value::declaration::TypeEnvironment::new([], []).unwrap();
        for profile in [
            TemporalProfile::EventPositionFalseExtension,
            TemporalProfile::FixedSampleFalseExtension,
            TemporalProfile::TimestampedEventFiniteWindow,
        ] {
            form.profile = profile;
            assert!(
                matches!(form.property_form_with_budget(&mut ledger(10_000, 10_000)),
                Err(PackagePropertyRefusal::Form(PackageClauseRefusal::Profile(actual))) if actual == profile)
            );
            assert_eq!(
                CheckedTemporalClause::of_package_run_form(form.clone(), &types, 10_000),
                Err(PackageClauseRefusal::Profile(profile))
            );
        }
        form.profile = TemporalProfile::InfiniteTrace;
        assert!(matches!(
            form.property_form_with_budget(&mut ledger(10_000, 10_000)),
            Err(PackagePropertyRefusal::Form(PackageClauseRefusal::Arena))
        ));
        assert_eq!(
            CheckedTemporalClause::of_package_run_form(form.clone(), &types, 10_000),
            Err(PackageClauseRefusal::Arena)
        );
        form.formula = nested().formula;
        assert_eq!(
            form.property_form_with_budget(&mut ledger(10_000, 10_000))
                .unwrap(),
            Some(PropertyForm::Safety)
        );
    }

    /// Trace: FR-1044-AC-1, FR-940-AC-1
    #[test]
    fn property_budget_exact_short_and_zero_limits_retain_native_denial_data() {
        let form = nested();
        let mut measured = ledger(10_000, 10_000);
        assert_eq!(
            form.property_form_with_budget(&mut measured).unwrap(),
            Some(PropertyForm::Safety)
        );
        let paid = measured.consumed();
        let mut exact = ledger(paid.work, paid.storage);
        assert_eq!(
            form.property_form_with_budget(&mut exact).unwrap(),
            Some(PropertyForm::Safety)
        );
        assert_eq!(exact.consumed(), paid);
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            for bound in [
                0,
                match kind {
                    NativeJoinChargeKind::Work => paid.work - 1,
                    NativeJoinChargeKind::Storage => paid.storage - 1,
                },
            ] {
                let mut short = ledger(
                    if kind == NativeJoinChargeKind::Work {
                        bound
                    } else {
                        paid.work
                    },
                    if kind == NativeJoinChargeKind::Storage {
                        bound
                    } else {
                        paid.storage
                    },
                );
                let refusal = form.property_form_with_budget(&mut short).unwrap_err();
                let PackagePropertyRefusal::Native {
                    denied,
                    locus,
                    configured_bound,
                } = refusal
                else {
                    panic!("the native owner must retain its typed refusal");
                };
                assert_eq!(denied.kind, kind);
                assert_eq!(Some(denied), short.first_unpaid());
                assert_eq!(configured_bound, bound);
                assert_eq!(locus, short.first_unpaid_locus());
                assert_eq!(locus.unwrap().form, "package_clause_property");
                assert!(denied.amount > 0);
                if kind == NativeJoinChargeKind::Work && bound == 0 {
                    assert_eq!(short.consumed().storage, 0);
                    assert_eq!(denied.amount, 1);
                }
            }
        }
        let mut reused = ledger(paid.work * 2, paid.storage * 2 - 1);
        form.property_form_with_budget(&mut reused).unwrap();
        assert!(matches!(
            form.property_form_with_budget(&mut reused),
            Err(PackagePropertyRefusal::Native {
                denied: NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Storage,
                    ..
                },
                ..
            })
        ));
    }

    /// Trace: FR-940-AC-1
    #[test]
    fn property_budget_pays_each_actual_rational_interval_copy() {
        let large: Integer = "680564733841876926926749214863536422912".parse().unwrap();
        let bytes = large.copy_footprint().bytes as u64;
        assert!(bytes > 0);
        let timed = |integer: Integer| {
            CheckedInterval::Timed(
                TimedInterval::new(
                    Rational::from_integer(integer.clone()),
                    true,
                    Rational::from_integer(integer),
                    true,
                )
                .unwrap(),
            )
        };
        let small_form = form(vec![eventually(Some(timed(Integer::one())), 1), holds()]);
        let large_form = form(vec![eventually(Some(timed(large)), 1), holds()]);
        let mut small = ledger(10_000, 10_000);
        let mut big = ledger(10_000, 10_000);
        assert_eq!(
            small_form.property_form_with_budget(&mut small).unwrap(),
            Some(PropertyForm::Safety)
        );
        assert_eq!(
            large_form.property_form_with_budget(&mut big).unwrap(),
            Some(PropertyForm::Safety)
        );
        // Two owned integer numerators per interval; the arena and operator
        // list each retain their own interval copy. Inline denominators allocate nothing.
        assert_eq!(
            big.consumed().storage - small.consumed().storage,
            4 * (1 + bytes)
        );
        assert_eq!(big.consumed().work, small.consumed().work);
        let (checked, operators) = CheckedFormula::of_package_nodes(&large_form.formula).unwrap();
        assert_eq!(
            operators[0].interval,
            match &checked.nodes()[0] {
                FormulaNode::Unary { interval, .. } => interval.clone(),
                _ => panic!("unary interval"),
            }
        );
        let total = big.consumed();
        assert_eq!(
            large_form
                .property_form_with_budget(&mut ledger(total.work, total.storage))
                .unwrap(),
            Some(PropertyForm::Safety)
        );
        assert!(matches!(
            large_form.property_form_with_budget(&mut ledger(total.work, total.storage - 1)),
            Err(PackagePropertyRefusal::Native {
                denied: NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Storage,
                    ..
                },
                ..
            })
        ));
    }

    /// Trace: FR-940-AC-1
    #[test]
    fn property_denial_precedes_allocation_and_keeps_an_earlier_locus() {
        let form = nested();
        let mut zero = ledger(10_000, 0);
        fsv_failing_allocator::arm(0);
        let refusal = form.property_form_with_budget(&mut zero);
        let denied_allocation = fsv_failing_allocator::disarm();
        assert_eq!(denied_allocation, None);
        assert!(matches!(
            refusal,
            Err(PackagePropertyRefusal::Native {
                denied: NativeJoinDeniedCharge {
                    kind: NativeJoinChargeKind::Storage,
                    ..
                },
                ..
            })
        ));

        let mut paid = ledger(10_000, 10_000);
        fsv_failing_allocator::arm(0);
        let refusal = form.property_form_with_budget(&mut paid);
        let denied_allocation = fsv_failing_allocator::disarm();
        assert!(denied_allocation.is_some());
        assert!(matches!(
            refusal,
            Err(PackagePropertyRefusal::Allocation(_))
        ));
        assert!(paid.consumed().storage > 0);
        assert_eq!(paid.first_unpaid(), None);

        let mut prior = ledger(0, 0);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::ReachedRow(37),
            form: "composition_owner",
        };
        let original = prior
            .accounted_charge(NativeJoinChargeKind::Storage, 19, locus)
            .unwrap_err();
        let before = prior.consumed();
        let refusal = form.property_form_with_budget(&mut prior).unwrap_err();
        assert!(matches!(refusal, PackagePropertyRefusal::Native {
            denied, locus: Some(actual), configured_bound: 0,
        } if denied == original && actual == locus));
        assert_eq!(prior.consumed(), before);
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod evaluator_projection_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-400-AC-2")]
    fn evaluator_interval_and_domain_projection_preserves_checked_fields() {
        use filament_semantic_value::bound::{
            DomainKind as EvaluatorDomainKind, TemporalInterval as EvaluatorTemporalInterval,
            TemporalUpper as EvaluatorUpper, TimedInterval as EvaluatorTimedInterval,
        };

        let steps = TemporalInterval::new(3, TemporalUpper::Finite(8)).unwrap();
        assert_eq!(
            evaluator_interval(&CheckedInterval::Steps(steps)),
            filament_checked::model::temporal::CheckedInterval::Steps(
                EvaluatorTemporalInterval::new(3, EvaluatorUpper::Finite(8)).unwrap()
            )
        );

        let lower = Rational::new(Integer::from(1_i64), Integer::from(2_i64)).unwrap();
        let upper = Rational::new(Integer::from(7_i64), Integer::from(3_i64)).unwrap();
        let bounded = TimedInterval::new(lower.clone(), false, upper.clone(), true).unwrap();
        assert_eq!(
            evaluator_interval(&CheckedInterval::Timed(bounded)),
            filament_checked::model::temporal::CheckedInterval::Timed(
                EvaluatorTimedInterval::new(lower.clone(), false, upper.clone(), true).unwrap()
            )
        );

        let open = TimedInterval::unbounded(lower.clone(), false).unwrap();
        assert_eq!(
            evaluator_interval(&CheckedInterval::Timed(open)),
            filament_checked::model::temporal::CheckedInterval::Timed(
                EvaluatorTimedInterval::unbounded(lower, false).unwrap()
            )
        );

        for (fsl, evaluator) in [
            (DomainKind::Collection, EvaluatorDomainKind::Collection),
            (DomainKind::Population, EvaluatorDomainKind::Population),
            (DomainKind::Integer, EvaluatorDomainKind::Integer),
            (DomainKind::Recursive, EvaluatorDomainKind::Recursive),
            (DomainKind::Loop, EvaluatorDomainKind::Loop),
            (
                DomainKind::InfiniteTrace,
                EvaluatorDomainKind::InfiniteTrace,
            ),
            (DomainKind::Quantity, EvaluatorDomainKind::Quantity),
        ] {
            assert_eq!(evaluator_domain_kind(fsl), evaluator);
        }
    }
}
