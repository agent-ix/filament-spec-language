// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251/FR-252 monitor plan producer tests over QSL-580's checked timed
//! front end.

use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::{model::temporal::CheckedTemporalClause, CheckedBody};
use filament_exact::Rational;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::monitor_plan::produce;
use fsl_foundation::{SourceIdentity, Span};
use fsl_package::CheckedPackage;
use fsl_replay::{MonitorPlanRefusal, MonitorTarget, TimingObligation, TimingObligationSettings};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::source::ModelTimeSource;
use ix_trace_rs::trace;

use crate::units::Domain;

mod behavior_boundaries;

pub(crate) const TIME_UNITS: &str = "dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    unit ms : Time = rational(1, 1000) * s;\n\
    unit us : Time = rational(1, 1000000) * s;\n\
    unit step : Time = rational(1, 1) * s;\n";

pub(crate) fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn same_plan_id(left: fsl_replay::PlanId<'_>, right: fsl_replay::PlanId<'_>) -> bool {
    left.same(&right, fixture_bounds(), fixture_storage())
        .expect("fixture plan comparison fits")
}

fn copy_body(body: &CheckedBody) -> CheckedBody {
    body.checked_copy(fixture_bounds(), fixture_storage())
        .expect("fixture body fits")
}

fn copy_atoms(atoms: &[fsl_replay::MonitorAtom]) -> Vec<fsl_replay::MonitorAtom> {
    atoms
        .iter()
        .map(|atom| fsl_replay::MonitorAtom::new(atom.id(), copy_body(atom.body()), atom.slots()))
        .collect()
}

fn copy_binding(binding: &fsl_replay::ClockBindingKey) -> fsl_replay::ClockBindingKey {
    fsl_replay::ClockBindingKey::new(
        binding.counter(),
        binding.unit(),
        binding.unit_seconds().fixture_copy(),
        binding.width_bits(),
    )
}

fn copy_intervals(
    intervals: &[(fsl_replay::SubformulaId, fsl_replay::TickInterval)],
) -> Vec<(fsl_replay::SubformulaId, fsl_replay::TickInterval)> {
    intervals
        .iter()
        .map(|(id, interval)| {
            let lower = interval.lower().fixture_copy();
            let copied = match interval.upper() {
                Some(upper) => fsl_replay::TickInterval::new(
                    lower,
                    interval.lower_closed(),
                    upper.fixture_copy(),
                    interval.upper_closed(),
                ),
                None => fsl_replay::TickInterval::unbounded(lower, interval.lower_closed()),
            };
            (*id, copied)
        })
        .collect()
}

fn copy_program(
    program: &fsl_replay::MonitorProgram,
    clause: &CheckedTemporalClause,
) -> fsl_replay::MonitorProgram {
    fsl_replay::MonitorProgram::from_clause(
        program.root(),
        clause
            .checked_copy(fixture_bounds(), fixture_storage())
            .expect("fixture clause fits"),
        program.activation(),
        copy_atoms(program.atoms()),
        program
            .guard()
            .map(|(body, slots)| (copy_body(body), slots)),
    )
    .with_helpers(
        program
            .helpers()
            .iter()
            .map(|(key, body)| (key.clone(), copy_body(body)))
            .collect(),
    )
}

fn copy_plan(
    plan: &fsl_replay::TimedMonitorPlan,
    clause: &CheckedTemporalClause,
) -> fsl_replay::TimedMonitorPlan {
    fsl_replay::TimedMonitorPlan::new(
        plan.subject().clone(),
        copy_binding(plan.binding()),
        plan.uncertainty().fixture_copy(),
        plan.max_reading_gap(),
        copy_program(plan.program(), clause),
        copy_intervals(plan.intervals()),
        plan.buffers().to_vec(),
        plan.rate_limit().fixture_copy(),
        plan.activation_capacity(),
    )
    .with_exact_positions(plan.exact_positions())
    .with_step_reads(plan.step_reads().clone())
}

/// The text of a unit holding one timed clause `C` over a `ConfigVersion`,
/// its time source declared in the unit when `real_time` (so the package
/// emits), and `extra` declarations appended.
pub(crate) fn unit_source(formula: &str, extra: &str, real_time: bool, activation: &str) -> String {
    let domain = Domain::config_version();
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timed/v1\";\n\
         {complete}\
         model M = \"{}\";\n\
         {TIME_UNITS}\
         {time_decl}\
         temporal C using t over (c: M::ConfigVersion) clock \"model-time\" {activation} {{ {formula} }}\n\
         {extra}\n",
        domain.package,
        complete = if real_time {
            "profile tc = \"filament.temporal.complete/v1\";\n"
        } else {
            ""
        },
        time_decl = if real_time { "time M dense unit ms;\n" } else { "" },
    )
}

pub(crate) fn checked_clause(formula: &str) -> (CheckedPackage, usize) {
    checked_clause_with(formula, "")
}

/// [`checked_clause`] with `extra` declarations appended to the unit.
pub(crate) fn checked_clause_with(formula: &str, extra: &str) -> (CheckedPackage, usize) {
    checked_clause_in(formula, extra, false)
}

/// [`checked_clause_with`], the model's time source declared in the unit
/// (`time M dense unit ms`) when `real_time`, so the package emits.
pub(crate) fn checked_clause_in(
    formula: &str,
    extra: &str,
    real_time: bool,
) -> (CheckedPackage, usize) {
    checked_clause_on(formula, extra, real_time, "on origin")
}

/// [`checked_clause_in`] with the clause's `activation` spelled out.
pub(crate) fn checked_clause_on(
    formula: &str,
    extra: &str,
    real_time: bool,
    activation: &str,
) -> (CheckedPackage, usize) {
    let domain = Domain::config_version();
    let packages = fsl_model_intake::package_input(
        [domain.document.as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let source = SourceIdentity::new("agent-ix", "monitor-plan");
    let unit = unit_source(formula, extra, real_time, activation);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        "monitor.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("model admission")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("operation clauses parse");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("S3 assembly");
    if !real_time {
        declarations.time_sources.push(ModelTimeSource {
            model: "M".to_owned(),
            span: Span { start: 0, end: 1 },
            declared_in: None,
            // The model node of `M`'s state object, which names the timed
            // model's package.
            model_node: fsl_semantics::model::key::object_type_node_key(
                &filament_checked::key::DeclarationKey {
                    package: "example/config-version".to_owned(),
                    node: "ix://example/config-version/ConfigVersion".to_owned(),
                },
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("a model node key"),
            tick_operation_key: None,
            tick_operation_span: None,
            tick_operation_anchor: None,
            source: TimeSourceKind::Dense,
            unit: "ms".to_owned(),
            unit_node: crate::fixture_ids::node_key([0]),
            time_dimension: crate::fixture_ids::node_key([0]),
            nominal_nodes: Vec::new(),
        });
    }
    let graph = declarations
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("S3: {refusals:?}"));
    assert_eq!(graph.checked().temporal_clauses().len(), 1);
    let atom_count = graph.checked().temporal_clauses()[0]
        .clause()
        .formula()
        .nodes()
        .iter()
        .filter(|node| {
            matches!(
                node,
                filament_checked::model::temporal::FormulaNode::Holds { .. }
            )
        })
        .count();
    (CheckedPackage::link(graph), atom_count)
}

#[trace("TC-706", "FSpec-FR-828-AC-7")]
#[test]
fn producer_keeps_checked_formula_atoms_and_converts_intervals_to_ticks() {
    let (package, atom_count) = checked_clause(
        "always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))",
    );
    assert_eq!(atom_count, 2);
    let clause = package.checked().temporal_clauses()[0].clause();
    assert_eq!(clause.profile(), TemporalProfile::Timed);
    let target = MonitorTarget {
        counter: "counter".to_owned(),
        unit: "ms".to_owned(),
        width_bits: 20,
        uncertainty: ratio(0, 1),
        max_event_rate: Some(ratio(2, 1)),
        max_reading_gap: 100,
        max_activations: 8,
    };
    let plan = produce(
        &package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        clause,
        &target,
        &filament_exact::Cancel::new(),
    )
    .expect("checked timed clause derives a plan");
    let obligations = fsl_replay::plan_obligations(&plan, &TimingObligationSettings::default());

    assert_eq!(plan.program().atoms().len(), 2);
    assert_eq!(
        plan.step_reads(),
        &fsl_eval::simulation::protocol::StepReads::Unread,
        "a clause with no identity reads has the canonical unread plan"
    );
    assert!(
        same_plan_id(
            plan.id(),
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Unread)
                .id()
        ),
        "producer and constructor agree on the no-read identity"
    );
    let reads = fsl_eval::simulation::protocol::ClauseStepReads {
        message: std::collections::BTreeSet::from([
            filament_checked::model::protocol::ProtocolNodeId::new(1),
        ]),
        ..Default::default()
    };
    let other_reads = fsl_eval::simulation::protocol::ClauseStepReads {
        message: std::collections::BTreeSet::from([
            filament_checked::model::protocol::ProtocolNodeId::new(2),
        ]),
        ..Default::default()
    };
    assert!(
        !same_plan_id(
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Source(
                    reads.clone()
                ))
                .id(),
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Source(
                    other_reads
                ))
                .id()
        ),
        "distinct non-empty read sets change the immutable plan identity"
    );
    assert!(
        same_plan_id(
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Source(
                    reads.clone()
                ))
                .id(),
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Source(reads))
                .id()
        ),
        "equal read sets preserve the immutable plan identity"
    );
    assert!(
        !same_plan_id(
            plan.id(),
            copy_plan(&plan, clause)
                .with_step_reads(fsl_eval::simulation::protocol::StepReads::Unknown)
                .id()
        ),
        "unknown reads differ from the canonical no-read identity"
    );
    assert_eq!(plan.intervals().len(), 1);
    assert_eq!(plan.intervals()[0].1.lower(), &ratio(0, 1));
    assert_eq!(plan.intervals()[0].1.upper(), Some(&ratio(3, 1)));
    assert_eq!(plan.buffers(), &[(plan.intervals()[0].0, 9)]);
    assert!(matches!(
        obligations[0],
        TimingObligation::MonitorAgreement { events: 8, .. }
    ));
    assert!(matches!(
        &obligations[1],
        TimingObligation::TickArithmetic { width_bits: 20, rate, .. } if *rate == &ratio(2, 1)
    ));
}

#[trace("TC-706")]
#[test]
fn producer_sizes_the_ten_millisecond_past_window_as_twenty_one_events() {
    let (package, _) = checked_clause("once[0 ms, 10 ms] holds(c.versionNumber = 2)");
    let clause = package.checked().temporal_clauses()[0].clause();
    let target = MonitorTarget {
        counter: "counter".to_owned(),
        unit: "ms".to_owned(),
        width_bits: 16,
        uncertainty: ratio(0, 1),
        max_event_rate: Some(ratio(2, 1)),
        max_reading_gap: 100,
        max_activations: 8,
    };
    let plan = produce(
        &package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        clause,
        &target,
        &filament_exact::Cancel::new(),
    )
    .expect("checked timed clause derives a plan");
    assert_eq!(plan.buffers().len(), 1);
    assert_eq!(plan.buffers()[0].1, 23);
}

#[trace("TC-706")]
#[test]
fn producer_converts_the_default_one_per_microsecond_rate_to_target_units() {
    let (package, _) = checked_clause("once[0 ms, 1 ms] holds(c.versionNumber = 2)");
    let clause = package.checked().temporal_clauses()[0].clause();
    let target = MonitorTarget {
        counter: "counter".to_owned(),
        unit: "ms".to_owned(),
        width_bits: 16,
        uncertainty: ratio(0, 1),
        max_event_rate: None,
        max_reading_gap: 100,
        max_activations: 8,
    };
    let plan = produce(
        &package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        clause,
        &target,
        &filament_exact::Cancel::new(),
    )
    .expect("checked timed clause derives a plan");
    assert_eq!(plan.rate_limit(), &ratio(1_000, 1));
    assert_eq!(plan.buffers()[0].1, 2_001);
}

#[trace("TC-706")]
#[test]
fn producer_refuses_a_gap_at_least_one_full_counter_wrap() {
    let (package, _) = checked_clause("always holds(c.versionNumber = 2)");
    let clause = package.checked().temporal_clauses()[0].clause();
    let target = MonitorTarget {
        counter: "counter".to_owned(),
        unit: "ms".to_owned(),
        width_bits: 16,
        uncertainty: ratio(0, 1),
        max_event_rate: None,
        max_reading_gap: 65_536,
        max_activations: 8,
    };
    assert_eq!(
        produce(
            &package,
            fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
            clause,
            &target,
            &filament_exact::Cancel::new()
        )
        .map(|_| ()),
        Err(MonitorPlanRefusal::GapExceedsWidth {
            max_reading_gap: 65_536,
            width_bits: 16,
        }
        .into())
    );
}

pub(crate) fn premise_plan(formula: &str, target: &MonitorTarget) -> fsl_replay::TimedMonitorPlan {
    premise_plan_on(formula, "on origin", target)
}

/// [`premise_plan`] for a clause activated by `activation`.
pub(crate) fn premise_plan_on(
    formula: &str,
    activation: &str,
    target: &MonitorTarget,
) -> fsl_replay::TimedMonitorPlan {
    let (package, _) = checked_clause_on(formula, "", false, activation);
    let clause = package.checked().temporal_clauses()[0].clause();
    produce(
        &package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        clause,
        target,
        &filament_exact::Cancel::new(),
    )
    .expect("plan")
}

pub(crate) fn base_target() -> MonitorTarget {
    MonitorTarget {
        counter: "counter".to_owned(),
        unit: "ms".to_owned(),
        width_bits: 20,
        uncertainty: ratio(0, 1),
        max_event_rate: Some(ratio(2, 1)),
        max_reading_gap: 100,
        max_activations: 8,
    }
}

/// FR-487-AC-6 (MP-02, MP-33, MP-43, MP-44): each identity-bearing premise
/// alone changes the plan identity, and so does the formula's interval.
#[trace("TC-1081", "FR-251-AC-5")]
#[test]
fn each_premise_alone_changes_the_complete_plan_identity() {
    let formula = "always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))";
    let base = premise_plan(formula, &base_target());
    assert!(same_plan_id(
        base.id(),
        premise_plan(formula, &base_target()).id()
    ));
    let changed: Vec<MonitorTarget> = vec![
        MonitorTarget {
            counter: "counter2".to_owned(),
            ..base_target()
        },
        MonitorTarget {
            width_bits: 24,
            ..base_target()
        },
        MonitorTarget {
            uncertainty: ratio(1, 2),
            ..base_target()
        },
        MonitorTarget {
            max_event_rate: Some(ratio(1, 10)),
            ..base_target()
        },
        MonitorTarget {
            max_reading_gap: 101,
            ..base_target()
        },
        MonitorTarget {
            max_event_rate: Some(ratio(3, 1)),
            ..base_target()
        },
    ];
    for target in changed {
        assert!(
            !same_plan_id(base.id(), premise_plan(formula, &target).id()),
            "{target:?}"
        );
    }
    let other = premise_plan(
        "always (holds(c.versionNumber = 2) implies eventually[0 ms, 4 ms] holds(c.versionNumber = 3))",
        &base_target(),
    );
    assert!(!same_plan_id(base.id(), other.id()));
    let swapped = premise_plan(
        "always (eventually[0 ms, 3 ms] holds(c.versionNumber = 3) implies holds(c.versionNumber = 2))",
        &base_target(),
    );
    assert!(!same_plan_id(base.id(), swapped.id()));
}

/// FR-251-AC-2 and AC-13: on a 1 MHz counter `once[0 ms, 10 ms]` and
/// `once[5 ms, 10 ms]` both get capacity 22 (upper bound, not width).
#[trace("TC-706", "FR-251-AC-13")]
#[test]
fn capacity_uses_the_upper_bound_plus_the_tick_cover() {
    for formula in [
        "once[0 ms, 10 ms] holds(c.versionNumber = 2)",
        "once[5 ms, 10 ms] holds(c.versionNumber = 2)",
    ] {
        let target = MonitorTarget {
            unit: "us".to_owned(),
            max_event_rate: Some(ratio(2, 1000)),
            ..base_target()
        };
        assert_eq!(
            premise_plan(formula, &target).buffers()[0].1,
            22,
            "{formula}"
        );
    }
}

/// FR-487-AC-4 premise ranges (MP-18, MP-21, MP-34, MP-36, MP-38): the
/// producer refuses what the reader would.
#[trace("TC-978", "FR-487-AC-4")]
#[test]
fn producer_premises_meet_the_plan_root_reader_ranges() {
    let plan = premise_plan(
        "once[0 ms, 10 ms] holds(c.versionNumber = 2)",
        &base_target(),
    );
    let premises = plan.root_premises();
    assert_eq!(premises.validate(), Ok(()));
    assert_eq!(
        fsl_replay::canonical_rational(
            premises.max_event_rate,
            fixture_bounds(),
            fixture_storage()
        )
        .expect("fixture rational spelling fits"),
        "2"
    );
    assert_eq!(
        fsl_replay::canonical_rational(&ratio(1, 10), fixture_bounds(), fixture_storage())
            .expect("fixture rational spelling fits"),
        "1/10"
    );
    for (edit, defect) in [
        (
            fsl_replay::PlanRootPremises {
                counter_width_bits: 0,
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::CounterWidth,
        ),
        (
            fsl_replay::PlanRootPremises {
                counter_width_bits: 65,
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::CounterWidth,
        ),
        (
            fsl_replay::PlanRootPremises {
                max_reading_gap: 1 << 20,
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::MaxReadingGap,
        ),
        (
            fsl_replay::PlanRootPremises {
                max_event_rate: &ratio(0, 1),
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::MaxEventRate,
        ),
        (
            fsl_replay::PlanRootPremises {
                max_event_rate: &ratio(-1, 2),
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::MaxEventRate,
        ),
        (
            fsl_replay::PlanRootPremises {
                counter: String::new(),
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::Counter,
        ),
        (
            fsl_replay::PlanRootPremises {
                uncertainty: &ratio(-1, 2),
                ..premises.clone()
            },
            fsl_replay::PremiseDefect::Uncertainty,
        ),
    ] {
        assert_eq!(edit.validate(), Err(defect));
    }
}

/// FR-251-AC-5 (TC-1081 step 2): a plan with any one component replaced is
/// refused at admission, and the plan for another target is a distinct,
/// admitted plan.
#[trace("TC-1081", "FR-251-AC-5")]
#[test]
fn admission_refuses_a_plan_with_one_component_replaced() {
    use fsl_analyze::monitor_plan::{admit, PlanAdmissionRefusal};
    use fsl_replay::TimedMonitorPlan;
    let formula = "always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))";
    let (package, _) = checked_clause(formula);
    let clause = package.checked().temporal_clauses()[0].clause();
    let library = || fsl_semantics::library::LibraryName::new("fixture").expect("a library name");
    let target = base_target();
    let plan = premise_plan(formula, &target);
    let id = admit(
        &package,
        library(),
        clause,
        &target,
        &plan,
        &filament_exact::Cancel::new(),
    )
    .expect("derived plan admits");
    assert!(same_plan_id(id, plan.id()));

    let rebuild = |buffers: Option<Vec<_>>, gap: Option<u64>, unc: Option<Rational>| {
        TimedMonitorPlan::new(
            plan.subject().clone(),
            copy_binding(plan.binding()),
            unc.unwrap_or_else(|| plan.uncertainty().fixture_copy()),
            gap.unwrap_or(plan.max_reading_gap()),
            copy_program(plan.program(), clause),
            copy_intervals(plan.intervals()),
            buffers.unwrap_or_else(|| plan.buffers().to_vec()),
            plan.rate_limit().fixture_copy(),
            plan.activation_capacity(),
        )
    };
    let tampered = [
        rebuild(Some(vec![(plan.buffers()[0].0, 99)]), None, None),
        rebuild(None, Some(7), None),
        rebuild(None, None, Some(ratio(3, 1))),
    ];
    for candidate in &tampered {
        assert!(!same_plan_id(candidate.id(), plan.id()));
        assert_eq!(
            admit(
                &package,
                library(),
                clause,
                &target,
                candidate,
                &filament_exact::Cancel::new()
            )
            .map(|_| ()),
            Err(PlanAdmissionRefusal::NotDerivedFromSelection)
        );
    }
    let other_target = MonitorTarget {
        max_reading_gap: 7,
        ..base_target()
    };
    let other = premise_plan(formula, &other_target);
    assert!(!same_plan_id(other.id(), plan.id()));
    assert!(admit(
        &package,
        library(),
        clause,
        &other_target,
        &other,
        &filament_exact::Cancel::new()
    )
    .is_ok());
}

/// FR-251-AC-5 (TC-1081 step 2), every component a plan holds: an atom, an
/// operand reference, an interval association, a buffer owner, the activation
/// binding, the counter, the tick unit, the event rate and the activation
/// capacity are each replaced alone with one the selection does not derive,
/// and each candidate is refused at admission. The entry and init bodies are
/// not part of a `TimedMonitorPlan`; the plan-root content key carries them
/// (`changing_any_one_entry_body_changes_the_plan_root_key`).
#[trace("TC-1081", "FR-251-AC-5")]
#[test]
fn admission_refuses_each_component_replaced_alone() {
    use filament_checked::model::temporal::Activation;
    use fsl_analyze::monitor_plan::{admit, PlanAdmissionRefusal};
    use fsl_replay::{
        ClockBindingKey, MonitorAtom, MonitorProgram, SubformulaId, TickInterval, TimedMonitorPlan,
    };
    let formula = "always (holds(c.versionNumber = 2) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))";
    let (package, _) = checked_clause(formula);
    let clause = package.checked().temporal_clauses()[0].clause();
    let library = || fsl_semantics::library::LibraryName::new("fixture").expect("a library name");
    let target = base_target();
    let plan = premise_plan(formula, &target);
    assert!(admit(
        &package,
        library(),
        clause,
        &target,
        &plan,
        &filament_exact::Cancel::new()
    )
    .is_ok());
    let program = plan.program();
    let atoms = program.atoms();
    assert_eq!(atoms.len(), 2);
    let interval = plan.intervals()[0].0;
    let other_node = (0..program.formula().nodes().len())
        .find(|index| *index != program.root().index() && *index != interval.index())
        .expect("another formula node");
    let with_program = |root: SubformulaId, atoms: Vec<MonitorAtom>, activation: Activation| {
        MonitorProgram::from_clause(
            root,
            clause
                .checked_copy(fixture_bounds(), fixture_storage())
                .expect("fixture clause fits"),
            activation,
            atoms,
            program
                .guard()
                .map(|(body, slots)| (copy_body(body), slots)),
        )
    };
    let rebuild = |program: MonitorProgram,
                   binding: ClockBindingKey,
                   intervals: Vec<(SubformulaId, TickInterval)>,
                   buffers: Vec<(SubformulaId, u64)>,
                   rate: Rational,
                   activations: u64| {
        TimedMonitorPlan::new(
            plan.subject().clone(),
            binding,
            plan.uncertainty().fixture_copy(),
            plan.max_reading_gap(),
            program,
            intervals,
            buffers,
            rate,
            activations,
        )
    };
    let same = |program: MonitorProgram| {
        rebuild(
            program,
            copy_binding(plan.binding()),
            copy_intervals(plan.intervals()),
            plan.buffers().to_vec(),
            plan.rate_limit().fixture_copy(),
            plan.activation_capacity(),
        )
    };
    let swapped_atoms = vec![
        MonitorAtom::new(atoms[0].id(), copy_body(atoms[1].body()), atoms[0].slots()),
        fsl_replay::MonitorAtom::new(atoms[1].id(), copy_body(atoms[1].body()), atoms[1].slots()),
    ];
    let binding = plan.binding();
    let candidates: Vec<(&str, TimedMonitorPlan)> = vec![
        (
            "atom",
            same(with_program(
                program.root(),
                swapped_atoms,
                program.activation(),
            )),
        ),
        (
            "operand reference",
            same(with_program(
                SubformulaId::new(other_node),
                copy_atoms(atoms),
                program.activation(),
            )),
        ),
        (
            "activation binding",
            same(with_program(
                program.root(),
                copy_atoms(atoms),
                Activation::Each { guarded: false },
            )),
        ),
        (
            "interval association",
            rebuild(
                copy_program(program, clause),
                copy_binding(binding),
                vec![(
                    interval,
                    TickInterval::new(ratio(0, 1), true, ratio(4, 1), true),
                )],
                plan.buffers().to_vec(),
                plan.rate_limit().fixture_copy(),
                plan.activation_capacity(),
            ),
        ),
        (
            "buffer owner",
            rebuild(
                copy_program(program, clause),
                copy_binding(binding),
                copy_intervals(plan.intervals()),
                vec![(SubformulaId::new(other_node), plan.buffers()[0].1)],
                plan.rate_limit().fixture_copy(),
                plan.activation_capacity(),
            ),
        ),
        (
            "counter",
            rebuild(
                copy_program(program, clause),
                ClockBindingKey::new(
                    "other".to_owned(),
                    binding.unit().to_owned(),
                    binding.unit_seconds().fixture_copy(),
                    binding.width_bits(),
                ),
                copy_intervals(plan.intervals()),
                plan.buffers().to_vec(),
                plan.rate_limit().fixture_copy(),
                plan.activation_capacity(),
            ),
        ),
        (
            "tick unit",
            rebuild(
                copy_program(program, clause),
                ClockBindingKey::new(
                    binding.counter().to_owned(),
                    "us".to_owned(),
                    ratio(1, 1_000_000),
                    binding.width_bits(),
                ),
                copy_intervals(plan.intervals()),
                plan.buffers().to_vec(),
                plan.rate_limit().fixture_copy(),
                plan.activation_capacity(),
            ),
        ),
        (
            "event rate",
            rebuild(
                copy_program(program, clause),
                copy_binding(binding),
                copy_intervals(plan.intervals()),
                plan.buffers().to_vec(),
                ratio(3, 1),
                plan.activation_capacity(),
            ),
        ),
        (
            "activation capacity",
            rebuild(
                copy_program(program, clause),
                copy_binding(binding),
                copy_intervals(plan.intervals()),
                plan.buffers().to_vec(),
                plan.rate_limit().fixture_copy(),
                plan.activation_capacity() + 1,
            ),
        ),
    ];
    for (what, candidate) in &candidates {
        assert!(
            !same_plan_id(candidate.id(), plan.id()),
            "{what} makes a different plan"
        );
        assert_eq!(
            admit(
                &package,
                library(),
                clause,
                &target,
                candidate,
                &filament_exact::Cancel::new()
            )
            .map(|_| ()),
            Err(PlanAdmissionRefusal::NotDerivedFromSelection),
            "{what}"
        );
    }
}

/// "Fault boundary": production and admission both refuse a clause
/// whose program cannot be generated, so no plan is derived or admitted for
/// it.
#[trace("TC-706")]
#[test]
fn production_and_admission_refuse_a_clause_with_no_complete_program() {
    use fsl_analyze::monitor_plan::{admit, PlanAdmissionRefusal};
    let library = || fsl_semantics::library::LibraryName::new("fixture").expect("a library name");
    let target = base_target();
    let shape = "always eventually holds(c.versionNumber = 2)";
    {
        let (package, _) = checked_clause(shape);
        let clause = package.checked().temporal_clauses()[0].clause();
        let produced = produce(
            &package,
            library(),
            clause,
            &target,
            &filament_exact::Cancel::new(),
        )
        .map(|_| ())
        .unwrap_err();
        let admitted = admit(
            &package,
            library(),
            clause,
            &target,
            &premise_plan("holds(c.versionNumber = 2)", &target),
            &filament_exact::Cancel::new(),
        )
        .map(|_| ());
        assert_eq!(
            admitted,
            Err(PlanAdmissionRefusal::Underivable(produced.clone())),
            "{shape}"
        );
        assert!(
            matches!(
                produced,
                fsl_analyze::monitor_plan::MonitorPlanError::Refused(
                    MonitorPlanRefusal::UnboundedOverUnbounded { .. }
                )
            ),
            "{produced:?}"
        );
    }
}

/// FR-251-AC-37 and AC-39 (TC-1081): two plans of one clause, built through
/// `TimedMonitorPlan`'s public constructor with the subject unchanged, that
/// differ only in the checked body of one atom, or only in the checked body
/// of the activation guard, have different `PlanId`s; rebuilt with equal
/// bodies throughout, the `PlanId` is equal.
#[trace("TC-1081", "FR-251-AC-37", "FR-251-AC-39")]
#[test]
fn a_swapped_atom_or_guard_body_changes_the_plan_id() {
    use fsl_replay::{MonitorAtom, MonitorProgram, TimedMonitorPlan};
    let guarded =
        |gate: i64| format!("on each (q: M::ConfigVersion) when (q.versionNumber = {gate})");
    let formula = |value: i64| {
        format!(
            "always (holds(c.versionNumber = {value}) implies eventually[0 ms, 3 ms] holds(c.versionNumber = 3))"
        )
    };
    let plan = premise_plan_on(&formula(2), &guarded(1), &base_target());
    let (package, _) = checked_clause_on(&formula(2), "", false, &guarded(1));
    let clause = package.checked().temporal_clauses()[0].clause();
    let other_atom = premise_plan_on(&formula(5), &guarded(1), &base_target());
    let other_guard = premise_plan_on(&formula(2), &guarded(7), &base_target());
    let program = plan.program();
    let (guard, guard_slots) = program.guard().expect("a guarded clause");
    let rebuild = |atoms: Vec<MonitorAtom>, guard: &filament_checked::CheckedBody| {
        TimedMonitorPlan::new(
            plan.subject().clone(),
            copy_binding(plan.binding()),
            plan.uncertainty().fixture_copy(),
            plan.max_reading_gap(),
            MonitorProgram::from_clause(
                program.root(),
                clause
                    .checked_copy(fixture_bounds(), fixture_storage())
                    .expect("fixture clause fits"),
                program.activation(),
                atoms,
                Some((copy_body(guard), guard_slots)),
            ),
            copy_intervals(plan.intervals()),
            plan.buffers().to_vec(),
            plan.rate_limit().fixture_copy(),
            plan.activation_capacity(),
        )
    };

    let equal = rebuild(copy_atoms(program.atoms()), guard);
    assert!(
        same_plan_id(equal.id(), plan.id()),
        "equal bodies give an equal PlanId"
    );

    let first = &program.atoms()[0];
    let swapped_body = other_atom.program().atoms()[0].body();
    assert!(
        !MonitorAtom::new(first.id(), copy_body(swapped_body), first.slots())
            .same(first, fixture_bounds(), fixture_storage())
            .expect("fixture atoms compare"),
        "the fixture's atom bodies differ"
    );
    let mut atoms = copy_atoms(program.atoms());
    atoms[0] = MonitorAtom::new(first.id(), copy_body(swapped_body), first.slots());
    let atom_swapped = rebuild(atoms, guard);
    assert_eq!(atom_swapped.subject(), plan.subject());
    assert!(
        !same_plan_id(atom_swapped.id(), plan.id()),
        "a swapped atom body changes the PlanId"
    );

    let (swapped_guard, slots) = other_guard.program().guard().expect("a guarded clause");
    assert_eq!(slots, guard_slots);
    let guard_swapped = rebuild(copy_atoms(program.atoms()), swapped_guard);
    assert!(
        !same_plan_id(guard_swapped.id(), plan.id()),
        "a swapped guard body changes the PlanId"
    );
    assert!(!same_plan_id(guard_swapped.id(), atom_swapped.id()));
}

/// The plan of clause `C` in `unit`, compiled through the spine against the
/// domain `document` and the supplied `dependencies`.
fn spine_plan(
    document: &[u8],
    unit: &str,
    dependencies: &fsl_replay::DependencyInput,
) -> Result<fsl_replay::TimedMonitorPlan, fsl_analyze::monitor_plan::MonitorPlanError> {
    use fsl_replay::spine::{self, ParseRequest, SpineLimits};
    let packages =
        fsl_model_intake::package_input([document], fixture_bounds(), fixture_storage()).unwrap();
    let source = SourceIdentity::new("agent-ix", "monitor-plan");
    let cancel = filament_exact::Cancel::new();
    let limits = SpineLimits::default();
    fn fail<T>(failure: spine::FrontEndFailure) -> T {
        panic!("the unit compiles: {:?}", spine::refusal_or_fault(failure))
    }
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: "monitor.native",
            bytes: unit.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .unwrap_or_else(fail)
    .into_value();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap_or_else(fail)
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            dependencies,
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .unwrap_or_else(fail)
    .into_value();
    let package = checked.package();
    let clause = package.checked().temporal_clauses()[0].clause();
    produce(
        package,
        fsl_semantics::library::LibraryName::new("fixture").unwrap(),
        clause,
        &base_target(),
        &filament_exact::Cancel::new(),
    )
}

/// [`unit_source`] with `prelude` (profiles, imports) declared after the
/// unit's own profiles and before its model selection, where the grammar
/// takes them.
fn unit_with_prelude(prelude: &str, formula: &str, extra: &str) -> String {
    let unit = unit_source(formula, extra, true, "on origin");
    let (head, rest) = unit.split_once("model M").expect("a model selection");
    format!("{head}{prelude}model M{rest}")
}

/// FR-251 "Build inputs and identity" and FR-251-AC-38 (TC-1081): an atom
/// that calls a function of an admitted dependency reaches that function's
/// body in the dependency, so two plans that differ only in the imported
/// body have different `PlanId`s while the atom body is equal; an equal
/// imported body gives an equal `PlanId`.
#[trace("TC-1081", "FR-251-AC-38")]
#[test]
fn a_swapped_imported_callee_body_changes_the_plan_id() {
    let domain = Domain::config_version();
    let unit = unit_with_prelude(
        "import \"test/geometry\" as g;\n",
        "always holds(g::bump(c.versionNumber) = 3)",
        "",
    );
    let library = |step: i64| {
        fsl_replay::DependencyInput::new([fsl_replay::SuppliedLibrary {
            identity: "test/geometry".to_owned(),
            source: SourceIdentity::new("agent-ix", "geometry"),
            path: "geometry.native".to_owned(),
            bytes: format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.value.complete/v1\";\n\
                 function bump using v(x: Int[0, 1000]): Integer pure {{ x + {step} }}\n"
            )
            .into_bytes(),
        }])
        .expect("an admissible dependency input")
    };
    let plan = spine_plan(&domain.document, &unit, &library(1)).expect("the base plan");
    let again = spine_plan(&domain.document, &unit, &library(1)).expect("the base plan again");
    assert!(
        same_plan_id(plan.id(), again.id()),
        "equal imported bodies, equal PlanId"
    );
    let other = spine_plan(&domain.document, &unit, &library(2)).expect("a swapped body plan");
    assert_eq!(other.program().atoms().len(), plan.program().atoms().len());
    assert!(
        other
            .program()
            .atoms()
            .iter()
            .zip(plan.program().atoms())
            .all(|(left, right)| left
                .same(right, fixture_bounds(), fixture_storage())
                .expect("fixture atoms compare")),
        "the swapped case keeps the atom body"
    );
    assert!(
        !same_plan_id(other.id(), plan.id()),
        "a swapped imported body changes the PlanId"
    );
}

/// The checked package of [`unit_source`]'s untimed form with the clause `C`
/// under `profile` and `clock "model-steps"`, activated at every position.
fn position_counted(profile: &str, formula: &str) -> CheckedPackage {
    let domain = Domain::config_version();
    let packages = fsl_model_intake::package_input(
        [domain.document.as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let source = SourceIdentity::new("agent-ix", "monitor-plan-positions");
    let unit = unit_source(formula, "", false, EACH)
        .replace("filament.temporal.timed/v1", profile)
        .replace("clock \"model-time\"", "clock \"model-steps\"");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        source,
        "monitor.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("model admission")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("operation clauses parse");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("S3 assembly")
    .check(
        CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("S3: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// A position counter of unit `step`: uncertainty 0, rate 1, gap 1.
fn step_target() -> MonitorTarget {
    MonitorTarget {
        counter: "steps".to_owned(),
        unit: "step".to_owned(),
        width_bits: 20,
        uncertainty: ratio(0, 1),
        max_event_rate: Some(ratio(1, 1)),
        max_reading_gap: 1,
        max_activations: 8,
    }
}

fn plan_of(package: &CheckedPackage) -> fsl_replay::TimedMonitorPlan {
    let clause = package.checked().temporal_clauses()[0].clause();
    produce(
        package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        clause,
        &step_target(),
        &filament_exact::Cancel::new(),
    )
    .unwrap_or_else(|refusal| panic!("a non-timed clause is planned: {refusal:?}"))
}

/// FR-251-AC-52's `always (p implies eventually[0, 3] q)`, its outer `always`
/// written as the activation at every position: a bounded profile refuses an
/// operator with no interval (FR-326 "Bounded profiles").
const STEP_DEADLINE: &str =
    "holds(c.versionNumber = 2) implies eventually[0, 3] holds(c.versionNumber = 3)";

const EACH: &str = "on each (q: M::ConfigVersion)";

/// FR-251-AC-52: an event-position `model-steps` clause is planned with a
/// position counter.
#[trace("TC-2385", "FR-251-AC-52")]
#[test]
fn a_non_timed_clause_is_planned_with_a_position_counter() {
    let plan = plan_of(&position_counted(
        "filament.temporal.event-position.false-extension/v1",
        STEP_DEADLINE,
    ));
    assert_eq!(plan.intervals().len(), 1);
    assert_eq!(plan.intervals()[0].1.lower(), &ratio(0, 1));
    assert_eq!(plan.intervals()[0].1.upper(), Some(&ratio(3, 1)));
    assert_eq!(plan.buffers(), &[(plan.intervals()[0].0, 5)]);
}

/// FR-251-AC-53: fixed-sample and infinite-trace `model-steps` clauses are
/// planned too.
#[trace("TC-2386", "FR-251-AC-53")]
#[test]
fn fixed_sample_and_infinite_trace_clauses_are_planned() {
    let fixed = plan_of(&position_counted(
        "filament.temporal.fixed-sample.false-extension/v1",
        STEP_DEADLINE,
    ));
    assert_eq!(fixed.intervals()[0].1.upper(), Some(&ratio(3, 1)));
    assert_eq!(fixed.buffers(), &[(fixed.intervals()[0].0, 5)]);
    let _ = plan_of(&position_counted(
        "filament.temporal.infinite-trace/v1",
        "holds(c.versionNumber = 2) implies eventually holds(c.versionNumber = 3)",
    ));
}

/// FR-943-AC-2 (FR-251-AC-34): on a 1 MHz counter at 0.002 events per tick,
/// the timed `once[5 ms, *]` checks and is planned with capacity 12, not
/// refused at check (`OpenInterval`) or at planning.
#[trace("TC-2623", "FR-943-AC-2")]
#[test]
fn a_timed_open_past_interval_is_planned() {
    let target = MonitorTarget {
        unit: "us".to_owned(),
        max_event_rate: Some(ratio(2, 1000)),
        ..base_target()
    };
    let plan = premise_plan("once[5 ms, *] holds(c.versionNumber = 2)", &target);
    assert_eq!(plan.buffers()[0].1, 12);
}

/// FR-943-AC-3: under infinite-trace the step `once[3,*]` is planned on the
/// position counter with retention 4 and capacity 5, never refused
/// `OpenIntervalLowerBound`; the future `eventually[2,*]` is planned too.
#[trace("TC-2623", "FR-943-AC-3")]
#[test]
fn a_step_open_interval_is_planned_on_the_position_counter() {
    let past = position_counted(
        "filament.temporal.infinite-trace/v1",
        "once[3,*] holds(c.versionNumber = 2)",
    );
    let plan = plan_of(&past);
    assert_eq!(plan.buffers()[0].1, 5);
    let _ = plan_of(&position_counted(
        "filament.temporal.infinite-trace/v1",
        "eventually[2,*] holds(c.versionNumber = 2)",
    ));
}

/// FR-943-AC-3, the monitor half (FR-251-AC-54): `once[3,*]` is `true` at
/// position 3 and `eventually[2,*]` is discharged by `p` at position 2.
#[trace("TC-2623", "FR-943-AC-3")]
#[test]
fn a_step_open_interval_decides_at_the_lower_bound_itself() {
    use crate::monitor_entries::{run_reference, Input};
    let profile = "filament.temporal.infinite-trace/v1";
    let past = plan_of(&position_counted(
        profile,
        "once[3,*] holds(c.versionNumber = 2)",
    ));
    let atom = *crate::monitor_entries::atoms_of(&past)
        .first()
        .expect("the clause holds one atom");
    let node = i128::try_from(past.buffers()[0].0.index()).expect("a node index");
    let inputs: Vec<Input> = (0..5)
        .map(|tick| Input::Reading(tick, vec![(atom, tick == 0)]))
        .collect();
    let entries = run_reference(&past, &inputs);
    let at_three = entries[3].iter().find(|(key, _)| *key == 3 * 1000 + node);
    assert_eq!(at_three.map(|(_, code)| *code), Some(1));

    let future = plan_of(&position_counted(
        profile,
        "eventually[2,*] holds(c.versionNumber = 2)",
    ));
    let atom = *crate::monitor_entries::atoms_of(&future)
        .first()
        .expect("the clause holds one atom");
    let root = i128::try_from(future.program().root().index()).expect("a node index");
    let inputs: Vec<Input> = (0..3)
        .map(|tick| Input::Reading(tick, vec![(atom, tick == 2)]))
        .collect();
    let entries = run_reference(&future, &inputs);
    let found = entries[2].iter().find(|(key, _)| *key == root);
    assert_eq!(found.map(|(_, code)| *code), Some(1));
}

/// The generated entries of `formula` (a position-counted clause under
/// `profile`) run over one reading per position, each atom of the clause
/// taking the truth `truths[position][atom]`; per position, the
/// `(origin, subformula, code)` results.
fn position_outcomes(
    profile: &str,
    formula: &str,
    truths: &[&[bool]],
) -> Vec<Vec<(i128, i128, i64)>> {
    let plan = plan_of(&position_counted(profile, formula));
    let spec =
        fsl_analyze::monitor_entries::spec_from_plan(&plan, fixture_bounds(), fixture_storage())
            .expect("the plan is in the generated fragment");
    let inputs: Vec<crate::monitor_entries::Input> = truths
        .iter()
        .enumerate()
        .map(|(position, row)| {
            crate::monitor_entries::Input::Reading(
                u64::try_from(position).unwrap(),
                spec.atoms
                    .iter()
                    .copied()
                    .zip(row.iter().copied())
                    .collect(),
            )
        })
        .collect();
    crate::monitor_entries::run_entries(&plan, &inputs)
        .into_iter()
        .map(|step| {
            step.into_iter()
                .map(|(key, code)| (key / 1000, key % 1000, code))
                .collect()
        })
        .collect()
}

/// FR-251-AC-54: a position reading is exact, so a witness at a distance
/// equal to the lower bound decides: `once[3,*]` with `p` at position 0 is
/// `indeterminate` at 2 and `true` at 3, and `eventually[2,*]` from origin 0
/// is discharged `true` by `p` at position 2, not at 1.
#[trace("TC-2968", "FR-251-AC-54")]
#[test]
fn a_position_witness_at_the_lower_bound_decides() {
    let once = position_outcomes(
        "filament.temporal.infinite-trace/v1",
        "once[3,*] holds(c.versionNumber = 2)",
        &[&[true], &[false], &[false], &[false]],
    );
    assert!(
        once[2]
            .iter()
            .any(|&(origin, _, code)| origin == 2 && code == 4),
        "indeterminate at position 2: {once:?}"
    );
    assert!(
        once[3]
            .iter()
            .any(|&(origin, _, code)| origin == 3 && code == 1),
        "true at position 3, the lower bound itself: {once:?}"
    );
    let eventually = position_outcomes(
        "filament.temporal.infinite-trace/v1",
        "eventually[2,*] holds(c.versionNumber = 2)",
        &[&[false], &[true], &[true]],
    );
    assert!(
        !eventually[1]
            .iter()
            .any(|&(origin, _, code)| origin == 0 && code == 1),
        "a witness nearer than the lower bound does not discharge: {eventually:?}"
    );
    assert!(
        eventually[2]
            .iter()
            .any(|&(origin, _, code)| origin == 0 && code == 1),
        "a witness at the lower bound discharges true: {eventually:?}"
    );
}

/// FR-251-AC-54: AC-52's event-position `eventually[0, 3]` from an
/// activation at step 0 is discharged `true` by `c.versionNumber = 3` first
/// at step 3, the upper bound itself, not left `indeterminate`.
#[trace("TC-2968", "FR-251-AC-54")]
#[test]
fn a_position_witness_at_the_upper_bound_decides() {
    let steps = position_outcomes(
        "filament.temporal.event-position.false-extension/v1",
        STEP_DEADLINE,
        &[
            &[true, false],
            &[false, false],
            &[false, false],
            &[false, true],
        ],
    );
    assert!(
        steps[3]
            .iter()
            .any(|&(origin, _, code)| origin == 0 && code == 1),
        "the step-0 obligation settles true at step 3: {steps:?}"
    );
    assert!(
        !steps
            .iter()
            .flatten()
            .any(|&(origin, _, code)| origin == 0 && code == 4),
        "never indeterminate at the bound: {steps:?}"
    );
}
