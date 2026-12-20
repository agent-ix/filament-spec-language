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

use crate::check::source_facts::TemporalClauseFacts;
use crate::check::Edge;
use filament_checked::model::protocol::{CheckedProtocolFairness, CheckedProtocolTarget};
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::AggregateKind;
use filament_checked::model::temporal::AggregateWindow;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CaptureSite;
use filament_checked::model::temporal::CheckedAggregate;
use filament_checked::model::temporal::CheckedFormula;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalClaim;
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::model::temporal::TimedPropertyForm;
use filament_checked::model::temporal::UnaryTemporal;
use std::collections::{BTreeMap, BTreeSet};

use crate::check::fault::temporal_clause as fault;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::NodeKey;
use filament_exact::{Integer, Needed, Rational, Stop, StorageLease, ValueType};
use filament_semantic_value::bound::{
    DomainKey, TemporalInterval, TemporalUpper, TimedInterval, TimedIntervalError,
};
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
use super::exact_ops::Exact;
use super::lowering::AdmittedModel;
use super::refusal::{CheckCause, SemanticCheckRefusal, TemporalCause, TimeUnitCause};
use super::state_clause::populations_overlapping;
use super::Scope;
use crate::family::requirements::{classify_domains, ClassifyFailure};
use crate::family::requirements::{ClaimExtent, Requirements, UnsupportedItem};
use crate::family::{CheckContext, CheckOutcome, FamilyContract};
use filament_checked::model::operation::OperationLookup;
use filament_checked::model::population::PopulationDomain;
use filament_checked::model::temporal::TemporalProfile;

pub(crate) mod condition;
pub(crate) mod package;
pub(crate) mod timed;
pub(crate) mod view;

pub use package::{
    model_time_binding, package_clause, package_model_time_clause, package_run_clause,
};
pub use timed::{ModelTimeSource, TimeNominalForm, TimeNominalNode, TimeNominalOrigin};
pub use view::{
    claim_domain_kinds, claim_requirements, claim_requirements_over, duration_window_model_nodes,
    duration_window_units, fsl_population, interval_key, position_counting_operator,
    reads_at_activation, timed_interval_key,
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
    /// What the selected clock configuration says.
    pub clock: crate::model::carried::ClockFact,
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
    pub(crate) protocols: &'a [super::protocol_clause::ProtocolDraft],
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

/// A checked temporal clause with its FSL-only facts (FR-400): the
/// provider's record, and the facts the checker keeps beside it.
pub type ClauseCheck = (CheckedTemporalClause, TemporalClauseFacts);

/// One temporal operator of a checked formula.
#[derive(Debug, Eq, PartialEq)]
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

/// The kind's FR-337 wire spelling.
pub(crate) const fn aggregate_spelling(kind: &AggregateKind) -> &'static str {
    match kind {
        AggregateKind::Count => "count",
        AggregateKind::Sum => "sum",
        AggregateKind::Min => "min",
        AggregateKind::Max => "max",
        AggregateKind::Fraction => "fraction",
        AggregateKind::Quantile(_) => "quantile",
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

impl FamilyContract for TemporalTraceFamily {
    type Form = TemporalDeclaration;
    type Checked = ClauseCheck;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = TemporalDeclarations<'a>;
    type Claim = TemporalClaim;

    fn check<'a>(
        form: &TemporalDeclaration,
        cx: &mut CheckContext<'a, TemporalDeclarations<'a>>,
    ) -> CheckOutcome<ClauseCheck, SemanticCheckRefusal> {
        let exact = Exact::new(cx.exec.bounds(), cx.exec.storage());
        check_clause(form, cx.declarations(), exact).map(Staged::new)
    }

    fn requirements(checked: &ClauseCheck) -> Vec<TemporalClaim> {
        vec![checked.0.claim().clone()]
    }
}

fn refuse(cause: TemporalCause) -> StageFailure<SemanticCheckRefusal> {
    StageFailure::Refused(refusal(cause))
}

/// The failure of a stop met while checking a clause.
fn stopped(stop: Stop) -> StageFailure<SemanticCheckRefusal> {
    refuse(TemporalCause::Stopped(stop))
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
    exact: Exact<'_>,
) -> Result<NodeKey, Stop> {
    crate::value::node_path::node_key(
        package,
        crate::value::node_path::clock_binding_path(form, clock, unit, exact.bounds())?,
        0,
        exact.bounds(),
        exact.storage(),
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
                match reader.unit_free_interval(written) {
                    Ok(interval) => {
                        if interval.is_punctual() {
                            punctual.push(written.span);
                        }
                        (!interval.is_whole()).then_some(CheckedInterval::Timed(interval))
                    }
                    Err(timed::IntervalFailure::Cause(cause)) => {
                        refusals.push(cause);
                        None
                    }
                    Err(timed::IntervalFailure::Stop(failure)) => return Err(failure),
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

/// The aggregate kind `kind` names, refusing a quantile level outside `(0, 1)`
/// (FR-194).
fn aggregate_kind(
    kind: &fsl_forms::AggregateKindForm,
    declarations: &TemporalDeclarations<'_>,
    refusals: &mut Vec<TemporalCause>,
    exact: Exact<'_>,
) -> Result<Option<AggregateKind>, StageFailure<SemanticCheckRefusal>> {
    Ok(match kind {
        fsl_forms::AggregateKindForm::Count => Some(AggregateKind::Count),
        fsl_forms::AggregateKindForm::Sum => Some(AggregateKind::Sum),
        fsl_forms::AggregateKindForm::Min => Some(AggregateKind::Min),
        fsl_forms::AggregateKindForm::Max => Some(AggregateKind::Max),
        fsl_forms::AggregateKindForm::Fraction(_) => Some(AggregateKind::Fraction),
        fsl_forms::AggregateKindForm::Quantile(level) => {
            match super::probabilistic::exact_value(level, declarations.timed.rational_bits, exact)
            {
                Ok(value) => {
                    let zero = exact.of_integer(&Integer::zero()).map_err(stopped)?;
                    let one = exact.rational_one().map_err(stopped)?;
                    if exact.rational_less(&zero, &value).map_err(stopped)?
                        && exact.rational_less(&value, &one).map_err(stopped)?
                    {
                        Some(AggregateKind::Quantile(value))
                    } else {
                        refusals.push(TemporalCause::InvalidAggregateValue { span: level.span });
                        None
                    }
                }
                Err(super::probabilistic::ExactFault::Stopped(stop)) => return Err(stopped(stop)),
                Err(super::probabilistic::ExactFault::ZeroDenominator) => {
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
    })
}

/// A timestamped-event aggregate bound converted exactly into `target`, the
/// selected clock unit (or, with no clock selected, the lower bound's time
/// unit), with `s3.rational_bits` charged on the written magnitude and again
/// on the converted value.
fn aggregate_duration_bound(
    quantity: &fsl_forms::QuantityForm,
    target: &super::time_units::TimeScale,
    declarations: &TemporalDeclarations<'_>,
    exact: Exact<'_>,
) -> Result<Rational, StageFailure<SemanticCheckRefusal>> {
    let ceiling = declarations.timed.rational_bits;
    let magnitude = super::probabilistic::exact_value(&quantity.magnitude, ceiling, exact)
        .map_err(|fault| match fault {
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
            super::probabilistic::ExactFault::Stopped(stop) => stopped(stop),
        })?;
    let converted = declarations
        .timed
        .units
        .convert(&magnitude, &quantity.unit.name, target, exact)
        .map_err(|cause| match cause {
            // The kernel's integer-size limit is `s3.rational_bits`.
            TimeUnitCause::Stopped(Stop::ValueLimit {
                limit: filament_exact::LimitKind::IntegerBits,
                bound,
                needed: Needed::Exact(size) | Needed::AtLeast(size),
            }) => located(
                LimitExceeded::new(Setting::S3RationalBits, bound, u128::from(size)),
                declarations,
                quantity.span,
            ),
            cause => window_bound_refusal(cause, quantity.unit.span),
        })?;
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
        TimeUnitCause::Stopped(stop) => stopped(stop),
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
    exact: Exact<'_>,
) -> Result<ClauseCheck, StageFailure<SemanticCheckRefusal>> {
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
        let names = declarations.scope.for_declaration(&form.name.name, exact);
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
            trigger = Some((
                parameter.name.name.clone(),
                resolved
                    .checked_copy(exact.bounds(), exact.storage())
                    .map_err(stopped)?,
            ));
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
            captures.push((
                parameter.name.name.clone(),
                resolved
                    .checked_copy(exact.bounds(), exact.storage())
                    .map_err(stopped)?,
            ));
        }
        types.push(resolved);
    }
    let bounded = profile.is_bounded();
    let timed = match types.first() {
        Some(over) => timed::over_timed(over, declarations, exact).map_err(stopped)?,
        None => false,
    };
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
                exact,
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
                    exact,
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
                .target(binding.unit(), exact)
                .map_err(|cause| match cause {
                    TimeUnitCause::Stopped(stop) => stopped(stop),
                    _ => fault("time-source-unit-is-a-time-unit"),
                })?
                .ok_or_else(|| fault("time-unit-scale-nonzero"))?,
            unit_free: matches!(binding, timed::TimedBinding::Role { .. }),
            exact,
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
    let mut window_nominal_nodes = BTreeMap::new();
    for (id, node) in form.formula.iter() {
        let TemporalNodeForm::AggregateAtom(atom) = node else {
            continue;
        };
        let mut window = None;
        let mut nominal_nodes = None;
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
                                crate::model::carried::ClockFact::TimestampedEvent { unit } => {
                                    Some(unit.clone())
                                }
                                _ => None,
                            });
                        let target = match selected {
                            Some(timestamp_unit) => units
                                .clock_unit(&timestamp_unit, exact)
                                .map_err(|refusal| match refusal {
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
                                    super::time_units::ClockUnitRefusal::Stopped(stop) => {
                                        stopped(stop)
                                    }
                                })?,
                            None => units
                                .target(&lower.unit.name, exact)
                                .map_err(|cause| window_bound_refusal(cause, lower.unit.span))?
                                .ok_or_else(|| fault("aggregate-time-unit-scale-nonzero"))?,
                        };
                        let lower_value =
                            aggregate_duration_bound(lower, &target, declarations, exact)?;
                        let upper_value =
                            aggregate_duration_bound(upper, &target, declarations, exact)?;
                        if exact
                            .rational_less(&upper_value, &lower_value)
                            .map_err(stopped)?
                        {
                            refusals.push(TemporalCause::InvalidAggregateWindow {
                                span: atom.term.window.span,
                            });
                        } else {
                            nominal_nodes = Some(target.nominal_nodes().to_vec());
                            window = Some(AggregateWindow::Duration(Box::new(
                                filament_checked::construct::duration_window(
                                    lower_value,
                                    upper_value,
                                    target.unit(),
                                ),
                            )));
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
        let kind = aggregate_kind(&atom.term.kind, declarations, &mut refusals, exact)?;
        // FR-194: an omitted `min_count` is the term written `min_count 1`.
        if let (Some(kind), Some(window)) = (kind, window) {
            if let Some(nodes) = nominal_nodes {
                window_nominal_nodes.insert(id.index(), nodes);
            }
            aggregates.insert(
                id.index(),
                filament_checked::construct::checked_aggregate(
                    kind,
                    window,
                    atom.term.min_count.as_ref().map_or(1, |count| count.value),
                    view::clock_op(atom.comparison),
                ),
            );
        }
    }
    let CheckedFairness {
        operations: fairness,
        operation_sources: fairness_sources,
        protocols: protocol_fairness,
        order: fairness_order,
    } = checked_fairness(
        form,
        bounded,
        declarations,
        types.first(),
        &mut refusals,
        exact,
    )
    .map_err(stopped)?;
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
        exact.bounds(),
        exact.storage(),
    )
    .map_err(|failure| match failure {
        ClassifyFailure::Limit(limit) => located(limit, declarations, declaration.span),
        ClassifyFailure::Fault(fault) => StageFailure::Fault(fault),
        ClassifyFailure::Stopped(stop) => stopped(stop),
    })?;

    let formula = build_formula(&form.formula, &operators, exact)?;
    let populations: Vec<PopulationDomain> = match types.first() {
        Some(ValueType::Reference(object)) => populations_overlapping(
            declarations.models,
            object.clone(),
            declarations.scope.types(),
            exact,
        )
        .map_err(stopped)?
        .into_iter()
        .filter(|domain| domain.maximum().is_none())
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
    let timed_form = if time_binding.is_some() || role_unit.is_some() {
        Some(
            TimedPropertyForm::of(&formula, activation, exact.bounds(), exact.storage())
                .map_err(stopped)?,
        )
    } else {
        None
    };
    let unsupported_punctual = timed_form
        .as_ref()
        .and_then(|form| timed::unsupported_punctual(form, &punctual));
    let over_type = types
        .into_iter()
        .next()
        .ok_or_else(|| fault("over-type-resolved"))?;

    let (time_binding_form, binding_unit) = match (&time_binding, &role_unit) {
        (Some(binding), _) => (timed::MODEL_TIME, Some(binding.unit())),
        (None, Some(unit)) => ("role-clock", Some(unit.as_str())),
        (None, None) => (MODEL_STEPS, None),
    };
    let clock_binding = clock_binding(
        declarations.package_name,
        &clock.text,
        time_binding_form,
        binding_unit,
        exact,
    )
    .map_err(stopped)?;
    let claim = filament_checked::construct::temporal_claim(
        view::domain_kinds_to_provider(parameter_domains),
        !bounded,
        populations.iter().map(view::provider_population).collect(),
        fairness.iter().map(FairnessConstraint::kind).collect(),
        model_subject,
    );
    let facts = TemporalClauseFacts {
        span: declaration.span,
        profile_ref,
        operators,
        formula_spans: form
            .formula
            .nodes()
            .iter()
            .map(TemporalNodeForm::span)
            .collect(),
        atom_spans: atom_spans(&form.formula),
        first_fairness_span: form.fairness.first().map(|constraint| constraint.span),
        fairness_sources,
        fairness_order,
        protocol_fairness_spans: protocol_fairness.iter().map(|(_, span)| *span).collect(),
        time_binding,
        role_unit,
        timed,
        punctual: unsupported_punctual,
        window_nominal_nodes,
        capture_parameters: Vec::new(),
    };
    let clause = filament_checked::construct::checked_temporal_clause(
        form.name.name.clone(),
        profile,
        (form.over.name.name.clone(), over_type),
        clock.text,
        clock_binding,
        horizon,
        formula,
        activation,
        trigger,
        captures,
        fairness,
        protocol_fairness
            .into_iter()
            .map(|(constraint, _)| constraint)
            .collect(),
        claim,
        capture_site(activation, form.captures.len()),
        aggregates,
        property_form,
        facts.time_binding.is_some() || facts.role_unit.is_some(),
        exact.bounds(),
        exact.storage(),
    )
    .map_err(stopped)?;
    Ok((clause, facts))
}

/// The span of each `holds` and aggregate atom of `formula`, by arena index.
pub(crate) fn atom_spans(formula: &TemporalFormulaForm) -> BTreeMap<usize, Span> {
    formula
        .iter()
        .filter_map(|(id, node)| match node {
            TemporalNodeForm::Holds { span, .. } => Some((id.index(), *span)),
            TemporalNodeForm::AggregateAtom(atom) => Some((id.index(), atom.span)),
            TemporalNodeForm::Constant { .. } | TemporalNodeForm::Operator(_) => None,
        })
        .collect()
}

/// Where a clause with `captures` captures under `activation` fixes them
/// (FR-337 "Capture observation").
pub(crate) fn capture_site(activation: Activation, captures: usize) -> CaptureSite {
    if captures == 0 {
        CaptureSite::Never
    } else if matches!(activation, Activation::Origin) {
        CaptureSite::Origin
    } else {
        CaptureSite::Activations
    }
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
    exact: Exact<'_>,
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
            || match declarations.timed.units.scale(role, exact) {
                Ok(_) | Err(TimeUnitCause::AffineUnit { .. }) => true,
                Err(TimeUnitCause::Stopped(stop)) => return Err(TemporalCause::Stopped(stop)),
                Err(_) => false,
            };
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
    exact: Exact<'_>,
) -> Result<CheckedFairness, Stop> {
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
            declarations.scope.for_declaration(&form.name.name, exact),
            over,
            exact,
        )? {
            Ok(operation) => operation,
            Err(mut refusal @ TemporalCause::UnresolvedFairnessOperation { .. }) => {
                let TemporalCause::UnresolvedFairnessOperation { name, span } = &mut refusal else {
                    unreachable!("the unresolved operation branch retains its variant");
                };
                let name = std::mem::take(name);
                let span = *span;
                match resolve_protocol_target(&name, declarations.protocols) {
                    TargetLookup::Found(protocol, target) => {
                        let constraint = filament_checked::construct::checked_protocol_fairness(
                            protocol,
                            target,
                            checked_kind(written),
                            checked_granularity(written),
                        );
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
    Ok(CheckedFairness {
        operations: set,
        operation_sources: sources,
        protocols: protocol_set,
        order,
    })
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
fn resolve_protocol_target(
    name: &str,
    protocols: &[super::protocol_clause::ProtocolDraft],
) -> TargetLookup {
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
                .controls()
                .iter()
                .filter(|control| {
                    control.step() == filament_checked::model::protocol::ControlStep::Attempt
                        && control.name() == *node
                })
                .map(|control| CheckedProtocolTarget::AttemptNode {
                    node: control.node(),
                });
            let compensations = protocol
                .obligations
                .compensations()
                .iter()
                .enumerate()
                .filter(|(_, compensation)| compensation.name() == *node)
                .map(|(index, _)| CheckedProtocolTarget::CompensationTemplate { index });
            attempts.chain(compensations).collect()
        }
        [parallel, branch] => tree
            .controls()
            .iter()
            .filter(|control| {
                control.step() == filament_checked::model::protocol::ControlStep::Parallel
                    && control.name() == *parallel
            })
            .flat_map(|control| {
                control
                    .children()
                    .iter()
                    .filter_map(|child| tree.control(*child))
                    .filter(|child| {
                        child.step() == filament_checked::model::protocol::ControlStep::Branch
                            && child.name() == *branch
                    })
                    .map(|_| CheckedProtocolTarget::Branch {
                        parallel: control.node(),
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
    exact: Exact<'_>,
) -> Result<Result<FairnessOperation, TemporalCause>, Stop> {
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
    let Some(object) = object else {
        return Ok(Err(unresolved()));
    };
    Ok(
        match scope.scope.operations().resolve(
            scope.scope.types(),
            object,
            operation,
            exact.bounds(),
            exact.storage(),
        )? {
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
        },
    )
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
        Some(FormulaNode::Holds)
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
            | FormulaNode::Holds
            | FormulaNode::Aggregate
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

/// A copy of the admitted `interval`, its timed bounds copied under `exact`.
///
/// # Errors
///
/// The kernel's stop copying or re-admitting a timed bound.
pub(crate) fn copy_interval(
    interval: &CheckedInterval,
    exact: Exact<'_>,
) -> Result<CheckedInterval, TimedIntervalError> {
    Ok(match interval {
        CheckedInterval::Steps(steps) => CheckedInterval::Steps(*steps),
        CheckedInterval::Timed(timed) => CheckedInterval::Timed(copy_timed_interval(timed, exact)?),
    })
}

/// A copy of the admitted timed `interval`, its bounds copied under `exact`.
///
/// # Errors
///
/// The kernel's stop copying or re-admitting a bound.
pub(crate) fn copy_timed_interval(
    interval: &TimedInterval,
    exact: Exact<'_>,
) -> Result<TimedInterval, TimedIntervalError> {
    let lower = exact.copy_rational(interval.lower())?;
    match interval.upper() {
        None => TimedInterval::unbounded(lower, interval.lower_closed(), exact.bounds()),
        Some(upper) => TimedInterval::new(
            lower,
            interval.lower_closed(),
            exact.copy_rational(upper)?,
            interval.upper_closed(),
            exact.bounds(),
            exact.storage(),
        ),
    }
}

/// The failure of copying an admitted interval: its stop, or the fault of
/// an admitted interval no longer admitted.
fn interval_copy_failure(error: TimedIntervalError) -> StageFailure<SemanticCheckRefusal> {
    match error {
        TimedIntervalError::Stopped(stop) => stopped(stop),
        TimedIntervalError::Invalid(_) => fault("admitted-interval-readmits"),
    }
}

/// The checked formula of `form` over its checked `operators`: the arena
/// order is kept, so an operator still precedes its operands. Each
/// operator's interval is copied under `exact`.
pub(crate) fn build_formula(
    form: &TemporalFormulaForm,
    operators: &[CheckedOperator],
    exact: Exact<'_>,
) -> Result<CheckedFormula, StageFailure<SemanticCheckRefusal>> {
    let intervals: BTreeMap<TemporalNodeId, Option<&CheckedInterval>> = operators
        .iter()
        .map(|operator| (operator.node, operator.interval.as_ref()))
        .collect();
    let node = |id: &TemporalNodeId| FormulaNodeId::from_arena_index(id.index());
    let mut nodes = Vec::with_capacity(form.nodes().len());
    for (id, written) in form.iter() {
        let checked = match written {
            TemporalNodeForm::Constant { value, .. } => FormulaNode::Constant(*value),
            TemporalNodeForm::Holds { .. } => FormulaNode::Holds,
            TemporalNodeForm::AggregateAtom(_) => FormulaNode::Aggregate,
            TemporalNodeForm::Operator(operator) => {
                let interval = match intervals
                    .get(&id)
                    .ok_or_else(|| fault("operator-has-checked-interval"))?
                {
                    Some(interval) => {
                        Some(copy_interval(interval, exact).map_err(interval_copy_failure)?)
                    }
                    None => None,
                };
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
    let root = FormulaNodeId::from_arena_index(form.root().index());
    for (index, node) in nodes.iter().enumerate() {
        if node
            .operands()
            .any(|operand| operand.index() <= index || operand.index() >= nodes.len())
        {
            return Err(fault("operands-follow-operator"));
        }
    }
    if root.index() >= nodes.len() {
        return Err(fault("root-in-arena"));
    }
    Ok(filament_checked::construct::checked_formula(nodes, root))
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

/// Every `temporal` clause of `package`, checked by the family alone, as
/// the package check runs it before its `holds` conditions are typed
/// (test-support only).
#[cfg(any(test, feature = "test-support"))]
pub fn check_clauses(
    package: &crate::check::PackageDeclarations,
) -> Vec<Result<ClauseCheck, StageFailure<SemanticCheckRefusal>>> {
    let scope_exec = crate::check::stage_exec::StageExec::roomy();
    let (bounds, storage) = (scope_exec.bounds(), scope_exec.storage());
    let types = package
        .types
        .extended(
            [],
            [],
            filament_semantic_value::quantity::UnitTable::default(),
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            bounds,
            storage,
        )
        .expect("the package's own environment is admitted again");
    let aliases = package
        .aliases
        .iter()
        .map(|(name, value_type)| {
            let value_type = value_type
                .checked_copy(bounds, storage)
                .expect("a roomy context copies an alias type");
            (name.clone(), value_type)
        })
        .collect();
    let scope = Scope::new(
        types,
        package
            .operations
            .checked_copy(bounds, storage)
            .expect("a roomy context copies the operation table"),
        package.enums.clone(),
        aliases,
        Vec::new(),
        None,
        Vec::new(),
        bounds,
        storage,
    )
    .expect("a roomy context indexes the scope");
    let units = super::time_units::TimeUnits::new(
        &package.units,
        &package.nominal_spans,
        &package.models,
        &package.dimension_equivalences,
        &package.source,
        &package.package_name,
        Exact::new(bounds, storage),
    )
    .expect("a roomy context reads the package's time units");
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
            let mut exec = crate::check::stage_exec::StageExec::roomy();
            let mut diagnostics = crate::family::DiagnosticSink::default();
            let mut scopes = crate::family::ScopeStack::default();
            let mut cx = CheckContext::new(
                &declarations,
                crate::family::FamilyContractStageLimits {
                    input_bytes: u64::MAX,
                    node_count: u64::MAX,
                },
                &mut exec,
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
#[derive(Debug, Eq, PartialEq)]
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
/// facts [`package_clause`] rebuilds the clause's
/// model-check form from, each read from the package's admitted nodes,
/// source map and identity rows.
#[derive(Debug)]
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
    pub temporal_intervals: Vec<Option<crate::model::carried::CarriedIntervalSource>>,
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
    /// The kernel stopped rebuilding the clause under the caller's bounds
    /// or storage.
    #[error("rebuilding the package clause stopped: {0:?}")]
    Stopped(Stop),
}

/// Why the facts-only package property classification stopped.
#[derive(Debug, thiserror::Error)]
pub enum PackagePropertyRefusal {
    /// The original package formula refusal, without changing its condition.
    #[error(transparent)]
    Form(#[from] PackageClauseRefusal),
    /// The caller's discrete visit limit was exhausted.
    #[error("native property visit limit {limit} exhausted at {locus:?}")]
    Visits {
        /// The caller's configured visit limit.
        limit: u64,
        /// The step that needed the refused visit.
        locus: NativeJoinLocus,
    },
    /// The caller's live storage owner refused a reservation.
    #[error("native property storage refused: {stop:?} at {locus:?}")]
    Storage {
        /// The owner's refusal.
        stop: Stop,
        /// The step that needed the refused storage.
        locus: NativeJoinLocus,
    },
    /// A prepaid working vector could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
    /// The kernel stopped copying an interval bound under the ledger's
    /// bounds and storage.
    #[error("native property copy stopped: {stop:?} at {locus:?}")]
    Stopped {
        /// The kernel's stop.
        stop: Stop,
        /// The step whose copy stopped.
        locus: NativeJoinLocus,
    },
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
        let mut provision = MeteredProperty::new(budget);
        provision.work(None)?;
        check_package_fairness(self.profile, &self.fairness)?;
        let (formula, _) = package::package_formula_with_provision(&self.formula, &mut provision)?;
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
}

/// A provision that also copies a package formula's intervals.
trait FormulaProvision: PropertyProvision {
    fn interval(
        &mut self,
        interval: Option<&CheckedInterval>,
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
}

/// The unmetered provision of a package formula, its intervals copied under
/// `exact`.
struct UnmeteredFormula<'a> {
    exact: Exact<'a>,
}

impl PropertyProvision for UnmeteredFormula<'_> {
    type Error = PackageClauseRefusal;

    fn work(&mut self, row: Option<usize>) -> Result<(), Self::Error> {
        UnmeteredProperty.work(row)
    }
    fn room<T>(
        &mut self,
        list: &mut Vec<T>,
        additional: usize,
        row: Option<usize>,
    ) -> Result<(), Self::Error> {
        UnmeteredProperty.room(list, additional, row)
    }
}

impl FormulaProvision for UnmeteredFormula<'_> {
    fn interval(
        &mut self,
        interval: Option<&CheckedInterval>,
        _: usize,
    ) -> Result<Option<CheckedInterval>, Self::Error> {
        interval
            .map(|interval| copy_interval(interval, self.exact))
            .transpose()
            .map_err(PackageClauseRefusal::from)
    }
}

impl From<TimedIntervalError> for PackageClauseRefusal {
    /// A stop copying an admitted interval is the clause's stop; an
    /// admitted interval that no longer admits is a malformed fact.
    fn from(error: TimedIntervalError) -> Self {
        match error {
            TimedIntervalError::Stopped(stop) => Self::Stopped(stop),
            TimedIntervalError::Invalid(_) => Self::Shape,
        }
    }
}

struct MeteredProperty<'a> {
    budget: &'a mut NativeJoinBudget,
    visits: u64,
    storage: Option<StorageLease>,
}

impl<'a> MeteredProperty<'a> {
    fn new(budget: &'a mut NativeJoinBudget) -> Self {
        Self {
            budget,
            visits: 0,
            storage: None,
        }
    }

    fn locus(row: Option<usize>) -> NativeJoinLocus {
        NativeJoinLocus {
            source: row.map_or(
                NativeJoinLocusSource::Package,
                NativeJoinLocusSource::AdapterRow,
            ),
            form: "package_clause_property",
        }
    }

    fn reserve(&mut self, bytes: u128, row: Option<usize>) -> Result<(), PackagePropertyRefusal> {
        let bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        let lease = self.budget.storage().reserve(bytes).map_err(|stop| {
            PackagePropertyRefusal::Storage {
                stop,
                locus: Self::locus(row),
            }
        })?;
        match &mut self.storage {
            Some(held) => held
                .merge(lease)
                .expect("one storage owner backs the property walk"),
            None => self.storage = Some(lease),
        }
        Ok(())
    }

}

impl PropertyProvision for MeteredProperty<'_> {
    type Error = PackagePropertyRefusal;

    fn work(&mut self, row: Option<usize>) -> Result<(), Self::Error> {
        let limit = self.budget.visit_limit();
        match self.visits.checked_add(1).filter(|visits| *visits <= limit) {
            Some(visits) => {
                self.visits = visits;
                Ok(())
            }
            None => Err(PackagePropertyRefusal::Visits {
                limit,
                locus: Self::locus(row),
            }),
        }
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
            self.reserve(target.saturating_mul(std::mem::size_of::<T>() as u128), row)?;
            list.try_reserve_exact(usize::try_from(target).unwrap_or(usize::MAX) - list.len())?;
        }
        Ok(())
    }
}

impl FormulaProvision for MeteredProperty<'_> {
    /// A copy of `interval`, charged to the caller's ledger: a visit per
    /// timed bound, and the bounds' storage to the ledger's own owner.
    fn interval(
        &mut self,
        interval: Option<&CheckedInterval>,
        row: usize,
    ) -> Result<Option<CheckedInterval>, Self::Error> {
        let Some(interval) = interval else {
            return Ok(None);
        };
        if let CheckedInterval::Timed(timed) = interval {
            for _ in std::iter::once(timed.lower()).chain(timed.upper()) {
                self.work(Some(row))?;
            }
        }
        let exact = Exact::new(self.budget.bounds(), self.budget.storage());
        copy_interval(interval, exact)
            .map(Some)
            .map_err(|error| match error {
                TimedIntervalError::Stopped(stop) => PackagePropertyRefusal::Stopped {
                    stop,
                    locus: Self::locus(Some(row)),
                },
                TimedIntervalError::Invalid(_) => PackageClauseRefusal::Shape.into(),
            })
    }
}

/// A bounded package formula's horizon, as [`horizon`] reads it from the
/// source form. Each operator precedes its operands in the arena; a sum past
/// `u64` is the work-budget stage limit the source form raises.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
pub(crate) fn package_horizon(nodes: &[FormulaNode]) -> Result<u64, PackageClauseRefusal> {
    let rows = nodes.iter().enumerate().filter_map(|(index, node)| {
        let (operands, interval) = match node {
            FormulaNode::Constant(_) | FormulaNode::Holds | FormulaNode::Aggregate => return None,
            FormulaNode::Not(operand) => (vec![operand.index()], None),
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => (vec![left.index(), right.index()], None),
            FormulaNode::Unary {
                interval, operand, ..
            } => (vec![operand.index()], interval.as_ref()),
            FormulaNode::Binary {
                interval,
                left,
                right,
                ..
            } => (vec![left.index(), right.index()], interval.as_ref()),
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

#[cfg(all(test, not(feature = "test-heavy")))]
mod package_property_budget_tests {
    use super::*;

    fn ledger(visits: u64, storage: u64) -> NativeJoinBudget {
        NativeJoinBudget::new(visits, storage)
    }

    /// The least limit under which `form` still classifies.
    fn least_limit(form: &PackageClauseForm, ledger_for: impl Fn(u64) -> NativeJoinBudget) -> u64 {
        (0..100_000u64)
            .find(|limit| {
                form.property_form_with_budget(&mut ledger_for(*limit))
                    .is_ok()
            })
            .expect("a finite limit admits the property read")
    }

    fn form(formula: Vec<PackageFormulaNode>) -> PackageClauseForm {
        PackageClauseForm {
            name: "Property".into(),
            span: Span { start: 0, end: 1 },
            profile: TemporalProfile::InfiniteTrace,
            package_name: "property-test".into(),
            over: (
                "subject".into(),
                ValueType::Reference(crate::check::test_exact::effective_id(None, "property-test", "Subject")),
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
        let source = filament_checked::construct::checked_formula(
            vec![
                FormulaNode::Unary {
                    operator: UnaryTemporal::Always,
                    interval: None,
                    operand: FormulaNodeId::from_arena_index(1),
                },
                FormulaNode::Implies(
                    FormulaNodeId::from_arena_index(2),
                    FormulaNodeId::from_arena_index(3),
                ),
                FormulaNode::Holds,
                FormulaNode::Unary {
                    operator: UnaryTemporal::Eventually,
                    interval: Some(closed()),
                    operand: FormulaNodeId::from_arena_index(4),
                },
                FormulaNode::Holds,
            ],
            FormulaNodeId::from_arena_index(0),
        );
        assert_eq!(
            property_form(TemporalProfile::InfiniteTrace, true, &source),
            Some(PropertyForm::Safety)
        );
        assert_eq!(
            package::package_formula(&nested().formula, crate::check::test_exact::exact()).unwrap().0,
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
            let (checked, _) = package::package_formula(&form.formula, crate::check::test_exact::exact()).unwrap();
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
            let (checked, _) = package::package_formula(&form.formula, crate::check::test_exact::exact()).unwrap();
            assert_eq!(property_form(profile, true, &checked), None);
            if profile == TemporalProfile::Timed {
                let types =
                    crate::check::test_exact::type_environment([], []);
                assert_eq!(
                    package_clause(
                        form,
                        &types,
                        10_000,
                        crate::check::test_exact::bounds(),
                        crate::check::test_exact::storage(),
                    ),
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
                package::package_formula(&form.formula, crate::check::test_exact::exact()),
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
        let fresh = |profile: TemporalProfile| {
            let mut form = form(vec![PackageFormulaNode::Not(0)]);
            form.fairness.push(FairnessConstraint::new(
                FairnessKind::Weak,
                FairnessOperation::new(
                    crate::check::test_exact::effective_id(None, "property-test", "Subject"),
                    "advance".into(),
                ),
                FairnessGranularity::Whole,
            ));
            form.profile = profile;
            form
        };
        let mut form = fresh(TemporalProfile::InfiniteTrace);
        let types = crate::check::test_exact::type_environment([], []);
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
                package_run_clause(
                    fresh(form.profile),
                    &types,
                    10_000,
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                ),
                Err(PackageClauseRefusal::Profile(profile))
            );
        }
        form.profile = TemporalProfile::InfiniteTrace;
        assert!(matches!(
            form.property_form_with_budget(&mut ledger(10_000, 10_000)),
            Err(PackagePropertyRefusal::Form(PackageClauseRefusal::Arena))
        ));
        assert_eq!(
            package_run_clause(
                    fresh(form.profile),
                    &types,
                    10_000,
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                ),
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
    fn property_budget_exact_and_short_limits_retain_typed_denials() {
        let form = nested();
        let visits = least_limit(&form, |limit| ledger(limit, 10_000));
        let bytes = least_limit(&form, |limit| ledger(10_000, limit));
        assert!(visits > 0 && bytes > 0);
        assert_eq!(
            form.property_form_with_budget(&mut ledger(visits, bytes))
                .unwrap(),
            Some(PropertyForm::Safety)
        );
        for limit in [0, visits - 1] {
            let refusal = form
                .property_form_with_budget(&mut ledger(limit, 10_000))
                .unwrap_err();
            assert!(matches!(
                refusal,
                PackagePropertyRefusal::Visits { limit: bound, locus }
                    if bound == limit && locus.form == "package_clause_property"
            ));
        }
        for limit in [0, bytes - 1] {
            let refusal = form
                .property_form_with_budget(&mut ledger(10_000, limit))
                .unwrap_err();
            assert!(matches!(
                refusal,
                PackagePropertyRefusal::Storage { stop: Stop::Physical(_), locus }
                    if locus.form == "package_clause_property"
            ));
        }
    }

    /// Trace: FR-940-AC-1
    #[test]
    fn property_budget_reserves_each_actual_rational_interval_copy() {
        let large = Integer::parse_canonical(
            "680564733841876926926749214863536422912",
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .unwrap();
        let bytes = large.copy_footprint().bytes as u64;
        assert!(bytes > 0);
        let timed = |integer: &Integer| {
            CheckedInterval::Timed(
                TimedInterval::new(
                    crate::check::test_exact::exact()
                        .of_integer(integer)
                        .unwrap(),
                    true,
                    crate::check::test_exact::exact()
                        .of_integer(integer)
                        .unwrap(),
                    true,
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                )
                .unwrap(),
            )
        };
        let small_form = form(vec![eventually(Some(timed(&Integer::one())), 1), holds()]);
        let large_form = form(vec![eventually(Some(timed(&large)), 1), holds()]);
        let small = least_limit(&small_form, |limit| ledger(10_000, limit));
        let big = least_limit(&large_form, |limit| ledger(10_000, limit));
        // Two owned integer numerators per interval; the arena and operator
        // list each retain their own interval copy, so each large interval
        // reserves at least four large-integer footprints beyond a small
        // one. The kernel's lease sizes around those copies are its own.
        let copies = 4 * bytes;
        assert!(
            big - small >= copies,
            "one large interval: {big} - {small} >= {copies}"
        );
        // A second large interval reserves its own copies again: the
        // difference grows with each copy.
        let small_two = least_limit(
            &form(vec![
                eventually(Some(timed(&Integer::one())), 1),
                eventually(Some(timed(&Integer::one())), 2),
                holds(),
            ]),
            |limit| ledger(10_000, limit),
        );
        let big_two = least_limit(
            &form(vec![
                eventually(Some(timed(&large)), 1),
                eventually(Some(timed(&large)), 2),
                holds(),
            ]),
            |limit| ledger(10_000, limit),
        );
        assert!(
            big_two - small_two >= 2 * copies && big_two - small_two > big - small,
            "two large intervals: {big_two} - {small_two} >= 2 * {copies} and > {big} - {small}"
        );
        let (checked, operators) = package::package_formula(&large_form.formula, crate::check::test_exact::exact()).unwrap();
        assert_eq!(
            operators[0].interval,
            match &checked.nodes()[0] {
                FormulaNode::Unary { interval, .. } => interval.as_ref().map(|interval| {
                    copy_interval(interval, crate::check::test_exact::exact())
                        .expect("within the fixture limits")
                }),
                _ => panic!("unary interval"),
            }
        );
        assert_eq!(
            large_form
                .property_form_with_budget(&mut ledger(10_000, big))
                .unwrap(),
            Some(PropertyForm::Safety)
        );
        // One byte less is refused for storage: by the ledger, or by the
        // kernel's own lease of an interval copy under it.
        let short = large_form.property_form_with_budget(&mut ledger(10_000, big - 1));
        assert!(
            matches!(
                short,
                Err(PackagePropertyRefusal::Storage { .. }
                    | PackagePropertyRefusal::Stopped {
                        stop: Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }),
                        ..
                    })
            ),
            "{short:?}"
        );
    }

    /// Trace: FR-940-AC-1
    #[test]
    fn property_denial_precedes_allocation() {
        let form = nested();
        let mut zero = ledger(10_000, 0);
        fsv_failing_allocator::arm(0);
        let refusal = form.property_form_with_budget(&mut zero);
        let denied_allocation = fsv_failing_allocator::disarm();
        assert_eq!(denied_allocation, None);
        assert!(matches!(
            refusal,
            Err(PackagePropertyRefusal::Storage { .. })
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
    }
}
