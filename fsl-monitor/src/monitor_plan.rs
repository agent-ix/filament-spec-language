// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251/FR-252 tick-monitor plan production.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::CheckedBody;
use filament_exact::{Integer as ExactInteger, NodeKey, Rational};
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive};

use fsl_eval::temporal::{TickBound, TickShape};

use crate::monitor_entries::spec_from_plan;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::CheckedPackage;
use fsl_replay::{
    plan_obligations, AtomId, ClockBindingKey, MonitorAtom, MonitorPlanRefusal, MonitorProgram,
    MonitorSubject, MonitorTarget, PlanId, SubformulaId, TickInterval, TimedMonitorPlan,
    TimingObligation, TimingObligationSettings,
};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::temporal::FormulaNode;
use filament_checked::node::NodeKind;

use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_semantic_value::bound::TemporalUpper;
use fsl_semantics::check::CheckedOperator;
use fsl_semantics::library::LibraryName;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;

/// The FR-251 default event rate, `one event / microsecond`, expressed per
/// target unit whose exact duration is `unit_seconds`.
fn default_event_rate(unit_seconds: &Rational) -> Rational {
    unit_seconds.mul(&Rational::from_integer(ExactInteger::from(1_000_000_i64)))
}

/// FR-251's per-window capacity: `ceil(rate * window) + 1`.
fn buffer_capacity(rate: &Rational, window: &Rational) -> Result<u64, MonitorPlanRefusal> {
    let zero = Rational::from_integer(ExactInteger::from(0_i64));
    if rate <= &zero || window < &zero {
        return Err(MonitorPlanRefusal::InvalidBufferInputs);
    }
    let product = rate.mul(window);
    let numerator = product.numerator().as_big();
    let denominator = product.denominator().as_big();
    let capacity: BigInt = numerator.div_ceil(denominator) + BigInt::one();
    capacity
        .to_u64()
        .ok_or(MonitorPlanRefusal::BufferCapacityOverflow)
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

fn one() -> Rational {
    Rational::from_integer(ExactInteger::from(1_i64))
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
        (clause, facts): (&CheckedTemporalClause, &fsl_semantics::source::TemporalClauseFacts),
        target: &MonitorTarget,
    ) -> Result<Self, MonitorPlanRefusal> {
        if let Some(binding) = facts.time_binding() {
            let source_scale = package
                .checker_record()
                .time_unit_scale(binding.unit())
                .map_err(|_| MonitorPlanRefusal::InvalidTimeUnit {
                    unit: binding.unit().to_owned(),
                })?;
            let target_scale = package
                .checker_record()
                .time_unit_scale(&target.unit)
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
            });
        }
        let zero = Rational::from_integer(ExactInteger::from(0_i64));
        let rate_is_one = target
            .max_event_rate
            .as_ref()
            .is_none_or(|rate| *rate == one());
        if target.uncertainty != zero || !rate_is_one || target.max_reading_gap != 1 {
            return Err(MonitorPlanRefusal::PositionCounterPremise);
        }
        Ok(Self::Positions)
    }

    /// The exact duration of one counter tick in seconds; a position
    /// counter's tick is one position, scaled 1.
    fn unit_seconds(&self) -> Rational {
        match self {
            Self::Time { target_scale, .. } => (*target_scale).clone(),
            Self::Positions => one(),
        }
    }

    /// The tick bound of `operator`'s interval, or `None` for an operator
    /// with no bounded interval (a connective, an unbounded operator, or
    /// an interval of the other kind of tick).
    fn bound(&self, operator: &CheckedOperator) -> Result<Option<TickBound>, MonitorPlanRefusal> {
        match (self, &operator.interval) {
            (
                Self::Time {
                    source_scale,
                    target_scale,
                },
                Some(CheckedInterval::Timed(interval)),
            ) => {
                let convert = |value: &Rational| {
                    value
                        .mul(source_scale)
                        .div(target_scale)
                        .ok_or(MonitorPlanRefusal::IntervalConversion)
                };
                Ok(Some(TickBound {
                    lower: convert(interval.lower())?,
                    lower_closed: interval.lower_closed(),
                    upper: interval.upper().map(convert).transpose()?,
                    upper_closed: interval.upper_closed(),
                }))
            }
            (Self::Positions, Some(CheckedInterval::Steps(interval))) => {
                let count = |value: u64| Rational::from_integer(ExactInteger::from(value));
                match interval.upper() {
                    TemporalUpper::Finite(upper) => Ok(Some(TickBound {
                        lower: count(interval.lower()),
                        lower_closed: true,
                        upper: Some(count(upper)),
                        upper_closed: true,
                    })),
                    // `[0, *]` is the operator written with no interval.
                    TemporalUpper::Open if interval.lower() == 0 => Ok(None),
                    // `[a, *]` with `a > 0` has a least distance and no upper
                    // end (FR-251 "Unbounded past operators", FR-943).
                    TemporalUpper::Open => Ok(Some(TickBound {
                        lower: count(interval.lower()),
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

/// Derive FR-251's tick plan and FR-252's per-plan timing obligations from a
/// clause in its checked package and a target premise.
#[implements("FSpec-FR-828-AC-7")]
pub fn produce(
    package: &CheckedPackage,
    library: LibraryName,
    clause: &CheckedTemporalClause,
    target: &MonitorTarget,
    settings: &TimingObligationSettings,
) -> Result<(TimedMonitorPlan, [TimingObligation; 2]), MonitorPlanRefusal> {
    validate_reading_gap(target.max_reading_gap, target.width_bits)?;
    let zero = Rational::from_integer(ExactInteger::from(0_i64));
    if target.uncertainty < zero {
        return Err(MonitorPlanRefusal::InvalidBufferInputs);
    }

    let (node, facts) = package
        .checked()
        .temporal_clauses()
        .iter()
        .zip(package.checker_record().temporal_clause_facts())
        .find(|(node, _)| node.clause() == clause)
        .ok_or(MonitorPlanRefusal::ClauseNotInPackage)?;
    let ticks = Ticks::of(package, (clause, facts), target)?;
    let rate_limit = match &ticks {
        Ticks::Time { target_scale, .. } => target
            .max_event_rate
            .clone()
            .unwrap_or_else(|| default_event_rate(target_scale)),
        Ticks::Positions => one(),
    };
    if rate_limit <= zero {
        return Err(MonitorPlanRefusal::InvalidBufferInputs);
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
        ticks.unit_seconds(),
        target.width_bits,
    );

    let mut intervals = Vec::new();
    let mut buffers = Vec::new();
    let mut tick_bounds = std::collections::BTreeMap::new();
    for operator in facts.operators() {
        let Some(bound) = ticks.bound(operator)? else {
            continue;
        };
        let id = SubformulaId::new(operator.node.index());
        let tick_interval = match bound.upper.clone() {
            Some(upper) => TickInterval::new(
                bound.lower.clone(),
                bound.lower_closed,
                upper,
                bound.upper_closed,
            ),
            None => TickInterval::unbounded(bound.lower.clone(), bound.lower_closed),
        };
        tick_bounds.insert(operator.node.index(), bound);
        intervals.push((id, tick_interval));
    }
    let source_formula = clause.formula();
    let evaluator_clause = clause;
    let shape = TickShape::of(
        evaluator_clause.formula(),
        &tick_bounds,
        &target.uncertainty,
    );
    // Every interval operator with an upper bound and every past operator
    // keeps a buffer (FR-251 "Buffers", "Unbounded past operators").
    for (index, node) in shape.nodes() {
        if node.buffered {
            buffers.push((
                SubformulaId::new(*index),
                buffer_capacity(&rate_limit, &node.retention)?,
            ));
        }
    }

    let formula = evaluator_clause.formula();
    let mut atoms = Vec::new();
    for (index, formula_node) in formula.nodes().iter().enumerate() {
        if matches!(formula_node, FormulaNode::Holds) {
            let id = filament_checked::model::temporal::FormulaNodeId::from_arena_index(index);
            let (body, slots) = node
                .conditions()
                .get(&id.index())
                .ok_or(MonitorPlanRefusal::MissingAtomBody { index })?;
            atoms.push(MonitorAtom::new(
                AtomId::new(index),
                body.clone(),
                *slots,
            ));
        }
    }
    let guard = node
        .guard()
        .map(|(body, slots)| (body.clone(), slots));
    let helpers = call_closure(
        package,
        atoms
            .iter()
            .map(MonitorAtom::body)
            .chain(guard.as_ref().map(|(body, _)| body)),
    )?;
    let program = MonitorProgram::new(
        SubformulaId::new(formula.root().index()),
        source_formula.clone(),
        formula.clone(),
        evaluator_clause.activation(),
        atoms,
        guard,
    )
    .with_helpers(helpers);
    let exact_positions = matches!(ticks, Ticks::Positions);
    let plan = TimedMonitorPlan::new(
        subject,
        clock_binding,
        target.uncertainty.clone(),
        target.max_reading_gap,
        program,
        intervals,
        buffers,
        rate_limit,
        target.max_activations,
    )
    .with_exact_positions(exact_positions)
    .with_step_reads(
        {
            let reads = fsl_eval::simulation::protocol::clause_step_reads(node);
            if reads.message.is_empty() && reads.delivery.is_empty() && reads.effect.is_empty() {
                fsl_eval::simulation::protocol::StepReads::Unread
            } else {
                fsl_eval::simulation::protocol::StepReads::Source(reads)
            }
        },
    );
    plan.root_premises()
        .validate()
        .map_err(MonitorPlanRefusal::Premise)?;
    // FR-251 "Fault boundary": a clause with no complete program derives no
    // plan, so the shape the entries are generated from is checked here.
    spec_from_plan(&plan)?;
    let obligations = plan_obligations(&plan, settings);
    Ok((plan, obligations))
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
) -> Result<BTreeMap<NodeKey, CheckedBody>, MonitorPlanRefusal> {
    let mut helpers = BTreeMap::new();
    let mut pending: Vec<(&CheckedGraph, CheckedBody)> =
        roots
            .map(|body| (package.checker_record(), body.clone()))
            .collect();
    while let Some((graph, body)) = pending.pop() {
        // Only the nodes the root reaches are ever read (`CheckedBody`).
        let mut seen = BTreeSet::new();
        let mut walk = vec![body.root()];
        while let Some(node) = walk.pop() {
            if !seen.insert(node.id().index()) {
                continue;
            }
            walk.extend(node.children());
            let mut callees: Vec<(&CheckedGraph, usize)> = Vec::new();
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
                        callees.push((graph, candidate.body()));
                        callees.extend(candidate.precondition().map(|index| (graph, index)));
                        callees.extend(
                            candidate
                                .precondition_clauses()
                                .iter()
                                .map(|index| (graph, *index)),
                        );
                    }
                }
                _ => {}
            }
            for (owner, index) in callees {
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
                    .clone();
                helpers.insert(identity, callee.clone());
                pending.push((owner, callee));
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
    Underivable(MonitorPlanRefusal),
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
pub fn admit(
    package: &CheckedPackage,
    library: LibraryName,
    clause: &CheckedTemporalClause,
    target: &MonitorTarget,
    candidate: &TimedMonitorPlan,
) -> Result<PlanId, PlanAdmissionRefusal> {
    let (derived, _) = produce(
        package,
        library,
        clause,
        target,
        &TimingObligationSettings::default(),
    )
    .map_err(PlanAdmissionRefusal::Underivable)?;
    if &derived == candidate && derived.id() == candidate.id() {
        Ok(derived.id())
    } else {
        Err(PlanAdmissionRefusal::NotDerivedFromSelection)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Integer, Rational};

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero denominator")
    }

    #[test]
    fn default_event_rate_is_one_event_per_microsecond_in_target_units() {
        // A target unit is measured in seconds. One event per microsecond
        // therefore becomes 1,000 events per millisecond.
        assert_eq!(default_event_rate(&ratio(1, 1_000)), ratio(1_000, 1));
        assert_eq!(default_event_rate(&ratio(1, 1)), ratio(1_000_000, 1));
    }

    #[test]
    fn event_buffer_capacity_rounds_up_then_adds_one() {
        assert_eq!(buffer_capacity(&ratio(2, 1), &ratio(10, 1)), Ok(21));
        // FR-251-AC-2 and AC-13: 1 MHz ticks, 2 events per ms.
        let window = ratio(10_001, 1);
        assert_eq!(buffer_capacity(&ratio(2, 1000), &window), Ok(22));
        assert_eq!(buffer_capacity(&ratio(1, 3), &ratio(10, 1)), Ok(5));
    }

    #[test]
    fn event_buffer_capacity_rejects_negative_values_and_overflow() {
        assert!(buffer_capacity(&ratio(-1, 1), &ratio(10, 1)).is_err());
        assert!(buffer_capacity(&ratio(1, 1), &ratio(-1, 1)).is_err());
        assert!(buffer_capacity(&ratio(i64::MAX, 1), &ratio(i64::MAX, 1)).is_err());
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
        let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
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
        let models = spine::select(&parsed, &packages, limits.model, &cancel)
            .unwrap_or_else(fail)
            .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &fsl_replay::DependencyInput::default(),
                limits,
                &cancel,
            ),
        )
        .unwrap_or_else(fail)
        .into_value();
        let package = checked.package();
        assert_eq!(package.checked().dispatch_tables().len(), 1);
        let root = package.checked().state_clause("c").expect("c").body();
        call_closure(package, std::iter::once(root)).expect("the closure")
    }

    /// FR-251 "Build inputs and identity" and FR-251-AC-38 (TC-1081): a
    /// dispatched call reaches the linked candidate's body and its
    /// precondition, so swapping either changes the helper bodies the
    /// `PlanId` holds; equal bodies give an equal closure.
    #[ix_trace_rs::trace("TC-1081", "FR-251-AC-38")]
    #[test]
    fn a_dispatched_call_reaches_every_candidate_body_and_precondition() {
        let base = dispatch_closure(1, 0);
        assert_eq!(base, dispatch_closure(1, 0), "equal bodies, equal closure");
        assert!(
            base.len() >= 2,
            "the body and precondition: {:?}",
            base.keys()
        );
        let body = dispatch_closure(5, 0);
        assert_eq!(
            body.keys().collect::<Vec<_>>(),
            base.keys().collect::<Vec<_>>()
        );
        assert_ne!(body, base, "a swapped candidate body changes the closure");
        let precondition = dispatch_closure(1, 3);
        assert_ne!(
            precondition, base,
            "a swapped candidate precondition changes the closure"
        );
    }
}
