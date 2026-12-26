// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251/FR-252 tick-monitor plan production.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::{Bounds, Cancel, OrderingOperator, Stop, StorageBudget, StorageClass};
use filament_exact::{Integer as ExactInteger, NodeKey, Rational};
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive};

use fsl_eval::temporal::{TickBound, TickShape};

use crate::monitor_entries::spec_from_plan;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::CheckedPackage;
use fsl_replay::{
    AtomId, ClockBindingKey, MonitorAtom, MonitorPlanRefusal, MonitorProgram, MonitorSubject,
    MonitorTarget, PlanId, SubformulaId, TickInterval, TimedMonitorPlan,
};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::FormulaNode;
use filament_checked::node::NodeKind;

use crate::exact::ExactContext;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::CheckedBody;
use filament_semantic_value::bound::TemporalUpper;
use fsl_semantics::check::CheckedOperator;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// The FR-251 default event rate, `one event / microsecond`, expressed per
/// target unit whose exact duration is `unit_seconds`.
fn default_event_rate(unit_seconds: &Rational, exact: &ExactContext<'_>) -> Result<Rational, Stop> {
    exact.multiply(unit_seconds, &exact.integer(1_000_000)?)
}

/// FR-251's per-window capacity: `ceil(rate * window) + 1`.
fn buffer_capacity(
    rate: &Rational,
    window: &Rational,
    exact: &ExactContext<'_>,
) -> Result<u64, MonitorPlanError> {
    let zero = exact.integer(0).map_err(MonitorPlanError::Stopped)?;
    if !exact
        .compare(rate, &zero, OrderingOperator::Greater)
        .map_err(MonitorPlanError::Stopped)?
        || exact
            .compare(window, &zero, OrderingOperator::Less)
            .map_err(MonitorPlanError::Stopped)?
    {
        return Err(MonitorPlanRefusal::InvalidBufferInputs.into());
    }
    let product = exact
        .multiply(rate, window)
        .map_err(MonitorPlanError::Stopped)?;
    let numerator_text = product
        .numerator()
        .to_decimal_text(exact.bounds(), exact.storage())
        .map_err(MonitorPlanError::Stopped)?;
    let denominator_text = product
        .denominator()
        .to_decimal_text(exact.bounds(), exact.storage())
        .map_err(MonitorPlanError::Stopped)?;
    let numerator: BigInt = numerator_text
        .as_str()
        .parse()
        .map_err(|_| MonitorPlanError::Refused(MonitorPlanRefusal::BufferCapacityOverflow))?;
    let denominator: BigInt = denominator_text
        .as_str()
        .parse()
        .map_err(|_| MonitorPlanError::Refused(MonitorPlanRefusal::BufferCapacityOverflow))?;
    let capacity: BigInt = numerator.div_ceil(&denominator) + BigInt::one();
    capacity
        .to_u64()
        .ok_or(MonitorPlanRefusal::BufferCapacityOverflow.into())
}

/// Refuse a target whose maximum reading gap could span a full counter wrap.
fn validate_reading_gap(max_reading_gap: u64, width_bits: u32) -> Result<(), MonitorPlanRefusal> {
    if width_bits == 0 {
        return Err(MonitorPlanRefusal::ZeroCounterWidth);
    }
    let wrap = BigInt::one() << usize::try_from(width_bits).unwrap_or(usize::MAX);
    if BigInt::from(max_reading_gap) >= wrap {
        return Err(MonitorPlanRefusal::GapExceedsWidth {
            max_reading_gap,
            width_bits,
        });
    }
    Ok(())
}

fn one(exact: &ExactContext<'_>) -> Result<Rational, Stop> {
    exact.integer(1)
}

/// What one tick of a clause's plan counts (FR-251 "Non-timed clauses").
enum Ticks<'a> {
    /// Model time: interval bounds convert from the binding's unit to the
    /// target's.
    Time {
        source_scale: &'a Rational,
        target_scale: &'a Rational,
    },
    /// A position counter: one tick is one position, and bounds are
    /// position counts read without conversion.
    Positions,
}

impl<'a> Ticks<'a> {
    /// The ticks of `clause` under `target`. A clause with a model-time
    /// binding counts time; an event-position, fixed-sample or
    /// infinite-trace clause, or a `model-steps` clause, counts positions,
    /// and `target` must then name the position counter's unit with
    /// uncertainty 0, rate 1 and reading gap 1.
    fn of(
        package: &'a CheckedPackage,
        (clause, facts): (
            &CheckedTemporalClause,
            &fsl_semantics::source::TemporalClauseFacts,
        ),
        target: &MonitorTarget,
        exact: &ExactContext<'_>,
    ) -> Result<Self, MonitorPlanError> {
        if let Some(binding) = facts.time_binding() {
            let source_scale = package
                .checker_record()
                .time_unit_scale(binding.unit(), exact.bounds(), exact.storage())
                .map_err(|_| MonitorPlanRefusal::InvalidTimeUnit {
                    unit: binding.unit().to_owned(),
                })?;
            let target_scale = package
                .checker_record()
                .time_unit_scale(&target.unit, exact.bounds(), exact.storage())
                .map_err(|_| MonitorPlanRefusal::InvalidTimeUnit {
                    unit: target.unit.clone(),
                })?;
            return Ok(Self::Time {
                source_scale,
                target_scale,
            });
        }
        let expected = position_unit(clause).ok_or(MonitorPlanRefusal::NotTimedClause)?;
        if target.unit != expected {
            return Err(MonitorPlanRefusal::PositionCounterUnit {
                expected: expected.to_owned(),
                unit: target.unit.clone(),
            }
            .into());
        }
        let zero = exact.integer(0).map_err(MonitorPlanError::Stopped)?;
        let unit = one(exact).map_err(MonitorPlanError::Stopped)?;
        let rate_is_one = match target.max_event_rate.as_ref() {
            Some(rate) => exact
                .equal(rate, &unit)
                .map_err(MonitorPlanError::Stopped)?,
            None => true,
        };
        let uncertainty_is_zero = exact
            .equal(&target.uncertainty, &zero)
            .map_err(MonitorPlanError::Stopped)?;
        if !uncertainty_is_zero || !rate_is_one || target.max_reading_gap != 1 {
            return Err(MonitorPlanRefusal::PositionCounterPremise.into());
        }
        Ok(Self::Positions)
    }

    /// The exact duration of one counter tick in seconds; a position
    /// counter's tick is one position, scaled 1.
    fn unit_seconds(&self, exact: &ExactContext<'_>) -> Result<Rational, Stop> {
        match self {
            Self::Time { target_scale, .. } => exact.copy(target_scale),
            Self::Positions => one(exact),
        }
    }

    /// The tick bound of `operator`'s interval, or `None` for an operator
    /// with no bounded interval (a connective, an unbounded operator, or
    /// an interval of the other kind of tick).
    fn bound(
        &self,
        operator: &CheckedOperator,
        exact: &ExactContext<'_>,
    ) -> Result<Option<TickBound>, MonitorPlanError> {
        match (self, &operator.interval) {
            (
                Self::Time {
                    source_scale,
                    target_scale,
                },
                Some(CheckedInterval::Timed(interval)),
            ) => {
                let convert = |value: &Rational| -> Result<_, MonitorPlanError> {
                    let product = exact
                        .multiply(value, source_scale)
                        .map_err(MonitorPlanError::Stopped)?;
                    exact
                        .divide(&product, target_scale)
                        .map_err(MonitorPlanError::Stopped)
                };
                Ok(Some(TickBound {
                    lower: exact
                        .boxed(convert(interval.lower())?)
                        .map_err(MonitorPlanError::Stopped)?,
                    lower_closed: interval.lower_closed(),
                    upper: interval
                        .upper()
                        .map(|value| {
                            convert(value).and_then(|value| {
                                exact.boxed(value).map_err(MonitorPlanError::Stopped)
                            })
                        })
                        .transpose()?,
                    upper_closed: interval.upper_closed(),
                }))
            }
            (Self::Positions, Some(CheckedInterval::Steps(interval))) => {
                let count = |value: u64| -> Result<_, MonitorPlanError> {
                    let integer = ExactInteger::from(value);
                    exact
                        .from_integer(&integer)
                        .map_err(MonitorPlanError::Stopped)
                        .and_then(|r| exact.boxed(r).map_err(MonitorPlanError::Stopped))
                };
                match interval.upper() {
                    TemporalUpper::Finite(upper) => Ok(Some(TickBound {
                        lower: count(interval.lower())?,
                        lower_closed: true,
                        upper: Some(count(upper)?),
                        upper_closed: true,
                    })),
                    // `[0, *]` is the operator written with no interval.
                    TemporalUpper::Open if interval.lower() == 0 => Ok(None),
                    // `[a, *]` with `a > 0` has a least distance and no upper
                    // end (FR-251 "Unbounded past operators", FR-943).
                    TemporalUpper::Open => Ok(Some(TickBound {
                        lower: count(interval.lower())?,
                        lower_closed: true,
                        upper: None,
                        upper_closed: false,
                    })),
                }
            }
            _ => Ok(None),
        }
    }
}

/// The position-counter unit of a clause whose ticks count positions
/// (FR-251 "Non-timed clauses", FR-233): `step` for a `model-steps` clause,
/// otherwise `event`, `sample` or `position` by its profile. `None` for a
/// timestamped-event clause, whose ticks are time stamps.
#[ix_trace_rs::string_edge]
fn position_unit(clause: &CheckedTemporalClause) -> Option<&'static str> {
    if clause.clock() == "model-steps" {
        return Some("step");
    }
    match clause.profile() {
        TemporalProfile::EventPositionFalseExtension => Some("event"),
        TemporalProfile::FixedSampleFalseExtension => Some("sample"),
        TemporalProfile::InfiniteTrace => Some("position"),
        TemporalProfile::TimestampedEventFiniteWindow | TemporalProfile::Timed => None,
    }
}

/// A refusal or bounded stop while deriving a monitor plan.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MonitorPlanError {
    /// A model premise refuses the requested plan.
    #[error(transparent)]
    Refused(#[from] MonitorPlanRefusal),
    /// A bounded exact operation stopped while deriving the plan.
    #[error("bounded exact operation stopped: {0:?}")]
    Stopped(Stop),
}

impl From<crate::monitor_entries::EntryError> for MonitorPlanError {
    fn from(error: crate::monitor_entries::EntryError) -> Self {
        match error {
            crate::monitor_entries::EntryError::Refused(refusal) => Self::Refused(refusal.into()),
            crate::monitor_entries::EntryError::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// Derive FR-251's tick plan from a clause in its checked package and target premise.
#[implements("FSpec-FR-828-AC-7")]
pub fn produce(
    package: &CheckedPackage,
    library: LibraryName,
    clause: &CheckedTemporalClause,
    target: &MonitorTarget,
    cancel: &Cancel,
) -> Result<TimedMonitorPlan, MonitorPlanError> {
    let bounds =
        fsl_replay_spine::route::route_bounds(fsl_foundation::default_value_limits(), cancel);
    let storage = StorageBudget::new(
        StorageClass::Pending,
        fsl_foundation::Setting::StorageSessionBytes
            .default_bound()
            .unwrap_or(0),
    );
    let exact = ExactContext::new(&bounds, &storage);
    validate_reading_gap(target.max_reading_gap, target.width_bits)?;
    let zero = exact.integer(0).map_err(MonitorPlanError::Stopped)?;
    if exact
        .compare(&target.uncertainty, &zero, OrderingOperator::Less)
        .map_err(MonitorPlanError::Stopped)?
    {
        return Err(MonitorPlanRefusal::InvalidBufferInputs.into());
    }

    let mut selected = None;
    for (candidate, facts) in package
        .checked()
        .temporal_clauses()
        .iter()
        .zip(package.checker_record().temporal_clause_facts())
    {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        if candidate.clause() == clause {
            selected = Some((candidate, facts));
            break;
        }
    }
    let Some((node, facts)) = selected else {
        return Err(MonitorPlanRefusal::ClauseNotInPackage.into());
    };
    let ticks = Ticks::of(package, (clause, facts), target, &exact)?;
    let rate_limit = match &ticks {
        Ticks::Time { target_scale, .. } => match target.max_event_rate.as_ref() {
            Some(rate) => exact.copy(rate).map_err(MonitorPlanError::Stopped)?,
            None => default_event_rate(target_scale, &exact).map_err(MonitorPlanError::Stopped)?,
        },
        Ticks::Positions => one(&exact).map_err(MonitorPlanError::Stopped)?,
    };
    if !exact
        .compare(&rate_limit, &zero, OrderingOperator::Greater)
        .map_err(MonitorPlanError::Stopped)?
    {
        return Err(MonitorPlanRefusal::InvalidBufferInputs.into());
    }

    let clause_node = node.identity().clone();
    let subject = MonitorSubject::new(
        library,
        clause_node.clone(),
        OccurrenceKey::new(clause_node, node.claim().clone()),
        clause.name(),
    );
    let clock_binding = ClockBindingKey::new(
        target.counter.clone(),
        target.unit.clone(),
        ticks
            .unit_seconds(&exact)
            .map_err(MonitorPlanError::Stopped)?,
        target.width_bits,
    );

    let mut intervals = Vec::new();
    let mut buffers = Vec::new();
    let mut tick_bounds = std::collections::BTreeMap::new();
    for operator in facts.operators() {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        let Some(bound) = ticks.bound(operator, &exact)? else {
            continue;
        };
        let id = SubformulaId::new(operator.node.index());
        let tick_interval = match bound.upper.as_ref() {
            Some(upper) => TickInterval::new(
                exact
                    .copy(&bound.lower)
                    .map_err(MonitorPlanError::Stopped)?,
                bound.lower_closed,
                exact.copy(upper).map_err(MonitorPlanError::Stopped)?,
                bound.upper_closed,
            ),
            None => TickInterval::unbounded(
                exact
                    .copy(&bound.lower)
                    .map_err(MonitorPlanError::Stopped)?,
                bound.lower_closed,
            ),
        };
        tick_bounds.insert(operator.node.index(), bound);
        intervals.push((id, tick_interval));
    }
    let evaluator_clause = clause;
    let shape = TickShape::of(
        evaluator_clause.formula(),
        &tick_bounds,
        &target.uncertainty,
        &bounds,
        &storage,
    )
    .map_err(MonitorPlanError::Stopped)?;
    // Every interval operator with an upper bound and every past operator
    // keeps a buffer (FR-251 "Buffers", "Unbounded past operators").
    for (index, node) in shape.nodes() {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        if node.buffered {
            buffers.push((
                SubformulaId::new(*index),
                buffer_capacity(&rate_limit, &node.retention, &exact)?,
            ));
        }
    }

    let formula = evaluator_clause.formula();
    let mut atoms = Vec::new();
    for (index, formula_node) in formula.nodes().iter().enumerate() {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        if matches!(formula_node, FormulaNode::Holds) {
            let id = filament_checked::model::temporal::FormulaNodeId::from_arena_index(index);
            let (body, slots) = node
                .conditions()
                .get(&id.index())
                .ok_or(MonitorPlanRefusal::MissingAtomBody { index })?;
            atoms.push(MonitorAtom::new(
                AtomId::new(index),
                body.checked_copy(&bounds, &storage)
                    .map_err(MonitorPlanError::Stopped)?,
                *slots,
            ));
        }
    }
    let guard = node
        .guard()
        .map(|(body, slots)| {
            body.checked_copy(&bounds, &storage)
                .map(|body| (body, slots))
                .map_err(MonitorPlanError::Stopped)
        })
        .transpose()?;
    let helpers = call_closure(
        package,
        atoms
            .iter()
            .map(MonitorAtom::body)
            .chain(guard.as_ref().map(|(body, _)| body)),
        &bounds,
        &storage,
    )?;
    let source_clause = node
        .clause()
        .checked_copy(&bounds, &storage)
        .map_err(MonitorPlanError::Stopped)?;
    let root = SubformulaId::new(source_clause.formula().root().index());
    let activation = source_clause.activation();
    let program = MonitorProgram::from_clause(root, source_clause, activation, atoms, guard)
        .with_helpers(helpers);
    let exact_positions = matches!(ticks, Ticks::Positions);
    let plan = TimedMonitorPlan::new(
        subject,
        clock_binding,
        exact
            .copy(&target.uncertainty)
            .map_err(MonitorPlanError::Stopped)?,
        target.max_reading_gap,
        program,
        intervals,
        buffers,
        rate_limit,
        target.max_activations,
    )
    .with_exact_positions(exact_positions)
    .with_step_reads({
        let reads: fsl_eval::simulation::protocol::ClauseStepReads =
            fsl_eval::simulation::protocol::clause_step_reads(node);
        if reads.message.is_empty() && reads.delivery.is_empty() && reads.effect.is_empty() {
            fsl_eval::simulation::protocol::StepReads::Unread
        } else {
            fsl_eval::simulation::protocol::StepReads::Source(reads)
        }
    });
    plan.root_premises()
        .validate()
        .map_err(MonitorPlanRefusal::Premise)?;
    // FR-251 "Fault boundary": a clause with no complete program derives no
    // plan, so the shape the entries are generated from is checked here.
    spec_from_plan(&plan, &bounds, &storage)?;
    Ok(plan)
}

/// The checked body of every declared function `roots` call, directly or
/// through another called function (FSpec FR-487-AC-13's call closure),
/// keyed by the function's structural identity. A dispatched call reaches
/// every candidate body and every precondition its table links, not only the
/// one a receiver selects at run time; an imported call reaches the callee's
/// body in the admitted dependency's own graph, whose calls and dispatch
/// tables are then read from that graph (FR-251 "Build inputs and identity").
#[implements("FR-251-AC-38")]
fn call_closure<'b>(
    package: &CheckedPackage,
    roots: impl Iterator<Item = &'b CheckedBody>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BTreeMap<NodeKey, CheckedBody>, MonitorPlanError> {
    let mut helpers = BTreeMap::new();
    let mut pending: Vec<(&SourceCheckedGraph, CheckedBody)> = Vec::new();
    for body in roots {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        pending.push((
            package.checker_record(),
            body.checked_copy(bounds, storage)
                .map_err(MonitorPlanError::Stopped)?,
        ));
    }
    while let Some((graph, body)) = pending.pop() {
        bounds.poll().map_err(MonitorPlanError::Stopped)?;
        // Only the nodes the root reaches are ever read (`CheckedBody`).
        let mut seen = BTreeSet::new();
        let mut walk = vec![body.root()];
        while let Some(node) = walk.pop() {
            bounds.poll().map_err(MonitorPlanError::Stopped)?;
            if !seen.insert(node.id().index()) {
                continue;
            }
            for child in node.children() {
                bounds.poll().map_err(MonitorPlanError::Stopped)?;
                walk.push(child);
            }
            let mut callees: Vec<(&SourceCheckedGraph, usize)> = Vec::new();
            match node.kind() {
                NodeKind::Call { function, .. } => callees.push((graph, *function)),
                NodeKind::ImportedCall {
                    callee, function, ..
                } => {
                    let library = graph.scope().imported_graph(callee).ok_or(
                        MonitorPlanRefusal::UnresolvedImportedCall {
                            function: *function,
                        },
                    )?;
                    callees.push((library, *function));
                }
                NodeKind::Dispatch { table, .. } => {
                    let linked = graph
                        .checked()
                        .dispatch_tables()
                        .get(*table)
                        .ok_or(MonitorPlanRefusal::MissingDispatchTable { table: *table })?;
                    for (_, candidate) in linked.entries() {
                        bounds.poll().map_err(MonitorPlanError::Stopped)?;
                        callees.push((graph, candidate.body()));
                        if let Some(index) = candidate.precondition() {
                            callees.push((graph, index));
                        }
                        for index in candidate.precondition_clauses() {
                            bounds.poll().map_err(MonitorPlanError::Stopped)?;
                            callees.push((graph, *index));
                        }
                    }
                }
                _ => {}
            }
            for (owner, index) in callees {
                bounds.poll().map_err(MonitorPlanError::Stopped)?;
                let missing = MonitorPlanRefusal::MissingHelperBody { index };
                let identity = owner.function_identity_at(index).ok_or(missing.clone())?;
                if helpers.contains_key(&identity) {
                    continue;
                }
                let callee = owner
                    .checked()
                    .functions()
                    .function_state(index)
                    .ok_or(missing)?
                    .body()
                    .body()
                    .checked_copy(bounds, storage)
                    .map_err(MonitorPlanError::Stopped)?;
                let pending_copy = callee
                    .checked_copy(bounds, storage)
                    .map_err(MonitorPlanError::Stopped)?;
                helpers.insert(identity, callee);
                pending.push((owner, pending_copy));
            }
        }
    }
    Ok(helpers)
}

/// Why admission refused a candidate plan.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PlanAdmissionRefusal {
    /// The selected clause and target yield no plan.
    #[error("the selection derives no plan: {0}")]
    Underivable(MonitorPlanError),
    /// The candidate is not the plan derived from the selected clause and
    /// target (an altered atom, operand, interval, buffer, activation or
    /// target premise).
    #[error("the candidate is not the plan derived from the selection")]
    NotDerivedFromSelection,
}

/// Driver admission (FR-251 "Build inputs and identity"): re-derive the
/// plan from the independently selected checked clause and target and admit
/// `candidate` only when it equals the derived plan in every field. Matching
/// subformula numbers of another subject never alias, because the subject is
/// part of the compared plan. Returns the admitted plan's identity.
pub fn admit<'p>(
    package: &CheckedPackage,
    library: LibraryName,
    clause: &CheckedTemporalClause,
    target: &MonitorTarget,
    candidate: &'p TimedMonitorPlan,
    cancel: &Cancel,
) -> Result<PlanId<'p>, PlanAdmissionRefusal> {
    let derived = produce(package, library, clause, target, cancel)
        .map_err(PlanAdmissionRefusal::Underivable)?;
    let bounds =
        fsl_replay_spine::route::route_bounds(fsl_foundation::default_value_limits(), cancel);
    let storage = StorageBudget::new(
        StorageClass::Pending,
        fsl_foundation::Setting::StorageSessionBytes
            .default_bound()
            .unwrap_or(0),
    );
    if derived
        .id()
        .same(&candidate.id(), &bounds, &storage)
        .map_err(|stop| PlanAdmissionRefusal::Underivable(MonitorPlanError::Stopped(stop)))?
    {
        Ok(candidate.id())
    } else {
        Err(PlanAdmissionRefusal::NotDerivedFromSelection)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Rational;
    use fsl_replay::TimingObligationSettings;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_rational, fixture_storage};
    use ix_trace_rs::trace;

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    #[test]
    fn default_event_rate_is_one_event_per_microsecond_in_target_units() {
        // A target unit is measured in seconds. One event per microsecond
        // therefore becomes 1,000 events per millisecond.
        let exact = ExactContext::new(fixture_bounds(), fixture_storage());
        assert!(exact
            .equal(
                &default_event_rate(&ratio(1, 1_000), &exact).unwrap(),
                &ratio(1_000, 1)
            )
            .unwrap());
        assert!(exact
            .equal(
                &default_event_rate(&ratio(1, 1), &exact).unwrap(),
                &ratio(1_000_000, 1)
            )
            .unwrap());
    }

    #[test]
    fn event_buffer_capacity_rounds_up_then_adds_one() {
        let exact = ExactContext::new(fixture_bounds(), fixture_storage());
        assert_eq!(
            buffer_capacity(&ratio(2, 1), &ratio(10, 1), &exact).map_err(|_| ()),
            Ok(21)
        );
        // FR-251-AC-2 and AC-13: 1 MHz ticks, 2 events per ms.
        let window = ratio(10_001, 1);
        assert_eq!(
            buffer_capacity(&ratio(2, 1000), &window, &exact).map_err(|_| ()),
            Ok(22)
        );
        assert_eq!(
            buffer_capacity(&ratio(1, 3), &ratio(10, 1), &exact).map_err(|_| ()),
            Ok(5)
        );
    }

    #[test]
    fn event_buffer_capacity_rejects_negative_values_and_overflow() {
        let exact = ExactContext::new(fixture_bounds(), fixture_storage());
        assert!(buffer_capacity(&ratio(-1, 1), &ratio(10, 1), &exact).is_err());
        assert!(buffer_capacity(&ratio(1, 1), &ratio(-1, 1), &exact).is_err());
        assert!(buffer_capacity(&ratio(i64::MAX, 1), &ratio(i64::MAX, 1), &exact).is_err());
    }

    #[test]
    #[trace("FR-277-AC-4", "FR-276-AC-5")]
    fn buffer_capacity_preserves_physical_and_cancellation_stops() {
        use filament_exact::{
            Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass,
        };

        let storage = StorageBudget::new(StorageClass::Workspace, 0);
        let exact = ExactContext::new(fixture_bounds(), &storage);
        assert!(matches!(
            buffer_capacity(&ratio(2, 1), &ratio(10, 1), &exact),
            Err(MonitorPlanError::Stopped(Stop::Physical(
                PhysicalStop::WorkspaceLimit {
                    class: StorageClass::Workspace,
                    bound: 0,
                    ..
                }
            )))
        ));

        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let bounds =
            fsl_replay_spine::route::route_bounds(fsl_foundation::default_value_limits(), &cancel);
        let exact = ExactContext::new(&bounds, fixture_storage());
        assert!(matches!(
            buffer_capacity(&ratio(2, 1), &ratio(10, 1), &exact),
            Err(MonitorPlanError::Stopped(Stop::Cancelled {
                cause: CancelCause::Deadline
            }))
        ));
    }

    #[test]
    fn counter_gap_must_be_decidable_from_the_counter_width() {
        assert_eq!(validate_reading_gap(100, 16), Ok(()));
        assert_eq!(
            validate_reading_gap(65_536, 16),
            Err(MonitorPlanRefusal::GapExceedsWidth {
                max_reading_gap: 65_536,
                width_bits: 16,
            })
        );
    }

    #[test]
    fn timing_obligation_settings_use_fr252_defaults() {
        let settings = TimingObligationSettings::default();
        assert_eq!(settings.agreement_horizon, 8);
        assert!(settings.timestamp_parameters.is_empty());
    }

    const CONFIG: &str = "example/config-version";
    const EXAMPLE: &str = include_str!("../../examples/config-version/model.semantic-ir.json");

    /// The config-version domain with `ConfigVersion` declaring the queries
    /// `size` and `probe`.
    fn dispatch_document() -> Vec<u8> {
        let query = |name: &str| {
            let identity = format!("ix://{CONFIG}/ConfigVersion/{name}");
            serde_json::json!({
                "identity": identity,
                "name": name,
                "params": [],
                "returns": {
                    "typeRef": "ix://filament/native/Integer",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                    "nullable": false,
                },
                "pre": [],
                "post": [],
                "origin": {"source": {
                    "sourceIdentity": format!("ix://{CONFIG}/spec"),
                    "path": "spec.fspec",
                    "startLine": 1,
                    "startColumn": 1,
                }},
                "frame": {"modifies": [], "creates": [], "deletes": []},
            })
        };
        let mut document: serde_json::Value = serde_json::from_str(EXAMPLE).unwrap();
        let config = document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|node| node["identity"] == format!("ix://{CONFIG}/ConfigVersion"))
            .expect("ConfigVersion");
        config["operations"] = serde_json::json!([query("size"), query("probe")]);
        serde_json::to_vec(&document).unwrap()
    }

    /// The call closure of the precondition `c` of `probe`, which
    /// dispatches `self.size()`, when `size`'s body returns `size` and its
    /// precondition is `self.versionNumber >= gate`.
    fn dispatch_closure(size: i64, gate: i64) -> BTreeMap<NodeKey, CheckedBody> {
        use fsl_replay::spine::{self, ParseRequest, SpineLimits};
        fn fail<T>(failure: spine::FrontEndFailure) -> T {
            panic!("the unit compiles: {:?}", spine::refusal_or_fault(failure))
        }
        let document = dispatch_document();
        let packages = fsl_model_intake::package_input(
            [document.as_slice()],
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model Config = {CONFIG:?};\n\
             body sizeA using v on Config::ConfigVersion::size() {{ {size} }}\n\
             pre g using v on Config::ConfigVersion::size {{ self.versionNumber >= {gate} }}\n\
             pre c using v on Config::ConfigVersion::probe {{ self.size() > 0 }}\n"
        );
        let source = fsl_foundation::SourceIdentity::new("agent-ix", "dispatch-closure");
        let cancel = filament_exact::Cancel::new();
        let limits = SpineLimits::default();
        let parsed = spine::parse(
            &ParseRequest {
                source: &source,
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .unwrap_or_else(fail)
        .into_value();
        let models = spine::select(
            &parsed,
            &packages,
            limits.model,
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap_or_else(fail)
        .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &fsl_replay::DependencyInput::default(),
                limits,
                fixture_bounds(),
                fixture_storage(),
            ),
        )
        .unwrap_or_else(fail)
        .into_value();
        let package = checked.package();
        assert_eq!(package.checked().dispatch_tables().len(), 1);
        let root = package.checked().state_clause("c").expect("c").body();
        call_closure(
            package,
            std::iter::once(root),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the closure")
    }

    fn dispatched_body(closure: &BTreeMap<NodeKey, CheckedBody>) -> &CheckedBody {
        closure
            .values()
            .find(|body| matches!(body.root().kind(), NodeKind::Literal(_)))
            .expect("the dispatched candidate body")
    }

    fn dispatched_precondition(closure: &BTreeMap<NodeKey, CheckedBody>) -> &CheckedBody {
        closure
            .values()
            .find(|body| matches!(body.root().kind(), NodeKind::Order(..)))
            .expect("the dispatched candidate precondition")
    }

    fn root_literal(body: &CheckedBody) -> &filament_checked::node::CheckedLiteral {
        match body.root().kind() {
            NodeKind::Literal(literal) => literal,
            other => panic!("a literal body root, got {other:?}"),
        }
    }

    fn precondition_literal(body: &CheckedBody) -> &filament_checked::node::CheckedLiteral {
        body.root()
            .children()
            .into_iter()
            .find_map(|child| match child.kind() {
                NodeKind::Literal(literal) => Some(literal),
                _ => None,
            })
            .expect("the precondition's gate literal")
    }

    fn assert_same_precondition_shape(left: &CheckedBody, right: &CheckedBody) {
        let left_root = left.root();
        let right_root = right.root();
        match (left_root.kind(), right_root.kind()) {
            (
                NodeKind::Order(left_operator, left_kind, left_a, left_b),
                NodeKind::Order(right_operator, right_kind, right_a, right_b),
            ) => {
                assert_eq!(left_operator, right_operator);
                assert_eq!(left_kind, right_kind);
                assert_eq!(left_a, right_a);
                assert_eq!(left_b, right_b);
            }
            (left, right) => panic!("matching Order roots, got {left:?} and {right:?}"),
        }
        let left_children = left_root.children();
        let right_children = right_root.children();
        assert_eq!(left_children.len(), 2);
        assert_eq!(right_children.len(), 2);
        assert_eq!(
            left_children[0].value_type(),
            right_children[0].value_type()
        );
        assert_eq!(
            left_children[1].value_type(),
            right_children[1].value_type()
        );
        match (left_children[0].kind(), right_children[0].kind()) {
            (
                NodeKind::Attribute {
                    reference: left_reference,
                    field: left_field,
                    optional: left_optional,
                    derefed: left_derefed,
                },
                NodeKind::Attribute {
                    reference: right_reference,
                    field: right_field,
                    optional: right_optional,
                    derefed: right_derefed,
                },
            ) => {
                assert_eq!(left_reference, right_reference);
                assert_eq!(left_field, right_field);
                assert_eq!(left_optional, right_optional);
                assert_eq!(left_derefed, right_derefed);
            }
            (left, right) => panic!("matching attribute children, got {left:?} and {right:?}"),
        }
        assert!(matches!(left_children[1].kind(), NodeKind::Literal(_)));
        assert!(matches!(right_children[1].kind(), NodeKind::Literal(_)));
    }

    /// FR-251 "Build inputs and identity" and FR-251-AC-38 (TC-1081): a
    /// dispatched call reaches the linked candidate's body and its
    /// precondition, so swapping either changes the helper bodies the
    /// `PlanId` holds; equal bodies give an equal closure.
    #[ix_trace_rs::trace("TC-1081", "FR-251-AC-38")]
    #[test]
    fn a_dispatched_call_reaches_every_candidate_body_and_precondition() {
        let base = dispatch_closure(1, 0);
        let repeated = dispatch_closure(1, 0);
        assert_eq!(
            base.keys().collect::<Vec<_>>(),
            repeated.keys().collect::<Vec<_>>()
        );
        assert!(
            base.len() == 2,
            "the body and precondition: {:?}",
            base.keys()
        );
        let bounds = fixture_bounds();
        let storage = fixture_storage();
        assert!(
            root_literal(dispatched_body(&base))
                .equals(root_literal(dispatched_body(&repeated)), &bounds, &storage)
                .expect("compare equal candidate body literals"),
            "equal candidate body literals, equal closure"
        );
        assert_same_precondition_shape(
            dispatched_precondition(&base),
            dispatched_precondition(&repeated),
        );
        assert!(
            precondition_literal(dispatched_precondition(&base))
                .equals(
                    precondition_literal(dispatched_precondition(&repeated)),
                    &bounds,
                    &storage,
                )
                .expect("compare equal candidate precondition literals"),
            "equal candidate precondition literals, equal closure"
        );
        let body = dispatch_closure(5, 0);
        assert_eq!(
            body.keys().collect::<Vec<_>>(),
            base.keys().collect::<Vec<_>>()
        );
        assert!(
            !root_literal(dispatched_body(&body))
                .equals(root_literal(dispatched_body(&base)), &bounds, &storage)
                .expect("compare changed candidate body literals"),
            "a changed candidate body changes the closure"
        );
        let precondition = dispatch_closure(1, 3);
        assert!(
            !precondition_literal(dispatched_precondition(&precondition))
                .equals(
                    precondition_literal(dispatched_precondition(&base)),
                    &bounds,
                    &storage,
                )
                .expect("compare changed candidate precondition literals"),
            "a changed candidate precondition changes the closure"
        );
    }
}
