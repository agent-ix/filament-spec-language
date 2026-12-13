// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use crate::exact_probabilistic::{
    product_construction_counts, reset_product_construction_counts, ProductConstructionCounts,
    ProductStop,
};
use filament_exact::{CancelCause, Charge, ChargePoint, Integer, LimitKind};
use ix_trace_rs::trace;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "source_constructor_preserves_consumed_storage_before_graph_allocation" => {
            source_constructor_preserves_consumed_storage_before_graph_allocation(scenario)
        }
        "source_constructor_cannot_reset_spent_original_work" => {
            source_constructor_cannot_reset_spent_original_work(scenario)
        }
        "source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion" => {
            source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion(
                scenario,
            )
        }
        "source_constructor_keeps_both_stricter_storage_ceilings" => {
            source_constructor_keeps_both_stricter_storage_ceilings(scenario)
        }
        "source_constructor_preserves_original_cancellation_before_allocation" => {
            source_constructor_preserves_original_cancellation_before_allocation(scenario)
        }
        "source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes" => {
            source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes(scenario)
        }
        "admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence" => {
            admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence(scenario)
        }
        "a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary" => {
            a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary(scenario)
        }
        "a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due" => {
            a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due(scenario)
        }
        _ => return false,
    }
    true
}

fn limits(mut limits: ExactProbLimits) -> ExactProbLimits {
    limits.document.storage_bytes = 1 << 26;
    limits
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_constructor_preserves_consumed_storage_before_graph_allocation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let work = WorkScope::new(system.meter_limits());
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let mut storage = limits.document.storage_bytes;
    reset_product_construction_counts();
    let result = SourceGraph::build_admitted(
        &system,
        claim,
        &limits,
        &work,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
        scenario.operations(),
    );
    assert!(
        matches!(result, Err(ProductRefusal::Stopped(ProductStop::Limit {
        limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::CertificateMaxWorkingBytes, value,
    })) if value == limits.document.storage_bytes)
    );
    assert_eq!(storage, limits.document.storage_bytes);
    assert_eq!(
        product_construction_counts(),
        ProductConstructionCounts::default()
    );
    assert_eq!(work.consumed_work(), 1);
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_constructor_cannot_reset_spent_original_work<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let mut accounting = system.meter_limits();
    accounting.work_units = 5;
    let work = WorkScope::new(accounting);
    work.meter()
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
        .expect("the caller's earlier phase spent its original allowance");
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let mut storage = 17;
    reset_product_construction_counts();
    let result = SourceGraph::build_admitted(
        &system,
        claim,
        &limits,
        &work,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
        scenario.operations(),
    );
    assert!(
        matches!(result, Err(ProductRefusal::PredicateRefused(outcome))
        if matches!(outcome.as_ref(), fsl_eval::simulation::model::ClauseOutcome::Incomplete(error)
            if error.limit_kind == LimitKind::WorkUnits))
    );
    assert_eq!(work.consumed_work(), 5);
    assert_eq!(storage, 17);
    assert_eq!(
        product_construction_counts(),
        ProductConstructionCounts::default()
    );
}

#[trace("FR-204-AC-45")]
fn source_constructor_retains_the_original_scalar_refusal_before_undecided_conversion<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let mut accounting = system.meter_limits();
    accounting.integer_bits = 3;
    let work = WorkScope::new(accounting);
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let mut storage = 0;
    let result = SourceGraph::build_admitted(
        &system,
        claim,
        &limits,
        &work,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
        scenario.operations(),
    );
    assert!(
        matches!(
            &result,
            Err(ProductRefusal::Expansion(
                fsl_eval::simulation::ExpansionStop {
                    limit: Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(
                        LimitKind::IntegerBits,
                    )),
                    ..
                }
            ))
        ),
        "the original guard expansion must retain its scalar stop: {:?}",
        result.as_ref().err(),
    );
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_constructor_keeps_both_stricter_storage_ceilings<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let work = WorkScope::new(system.meter_limits());
    let cancel = Cancel::new();
    for (caller_bound, operation_bound) in [(1, 1 << 26), (1 << 26, 1)] {
        let mut limits = limits(scenario.exact_limits());
        limits.document.storage_bytes = operation_bound;
        let mut storage = 0;
        reset_product_construction_counts();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            caller_bound,
            &cancel,
            scenario.operations(),
        );
        assert!(matches!(
            result,
            Err(ProductRefusal::Stopped(ProductStop::Limit {
                limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::CertificateMaxWorkingBytes,
                value: 1,
            }))
        ));
        assert_eq!(storage, 0);
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
    }
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
fn source_constructor_preserves_original_cancellation_before_allocation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let work = WorkScope::new(system.meter_limits());
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let limits = limits(scenario.exact_limits());
    let mut storage = 29;
    reset_product_construction_counts();
    let result = SourceGraph::build_admitted(
        &system,
        claim,
        &limits,
        &work,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
        scenario.operations(),
    );
    assert!(matches!(
        result,
        Err(ProductRefusal::Stopped(ProductStop::Cancelled(
            CancelCause::Deadline
        )))
    ));
    assert_eq!(storage, 29);
    assert_eq!(work.consumed_work(), 0);
    assert_eq!(
        product_construction_counts(),
        ProductConstructionCounts::default()
    );
}

#[trace("FR-877-AC-7", "FR-877-AC-10", "FR-204-AC-45")]
fn source_constructor_refuses_unqualified_given_carry_and_clock_identity_shapes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for (index, carries) in [false, true, false].into_iter().enumerate() {
        let (request, claim, _) = scenario.fixture(index);
        let system = ModelSystem::new(request).expect("the system admits");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        assert_eq!(timed.carries_clocks(), carries);
        let work = WorkScope::new(system.meter_limits());
        let cancel = Cancel::new();
        let limits = limits(scenario.exact_limits());
        let mut storage = 0;
        reset_product_construction_counts();
        let result = SourceGraph::build_admitted(
            &system,
            claim,
            &limits,
            &work,
            &mut storage,
            limits.document.storage_bytes,
            &cancel,
            scenario.operations(),
        );
        assert!(matches!(result, Err(ProductRefusal::TimedFormShape { .. })));
        assert_eq!(
            product_construction_counts(),
            ProductConstructionCounts::default()
        );
    }
}

#[trace("FR-196-AC-6", "FR-877-AC-12", "FR-877-AC-17", "FR-204-AC-45")]
fn admitted_source_constructor_preserves_actual_legacy_source_keys_and_divergence<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let work = WorkScope::new(system.meter_limits());
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    let mut legacy = SourceGraph::build(&builder).unwrap_or_else(|_| panic!("tiny source builds"));
    let mut storage = 37;
    let mut admitted = SourceGraph::build_admitted(
        &system,
        claim,
        &limits,
        &work,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
        scenario.operations(),
    )
    .unwrap();
    assert_eq!(admitted.keys, legacy.keys);
    assert_eq!(admitted.fresh, legacy.fresh);
    assert_eq!(admitted.ticks, legacy.ticks);
    assert_eq!(admitted.divergent, legacy.divergent);
    assert_eq!(admitted.choices.len(), legacy.choices.len());
    for (paid, original) in admitted.choices.iter().zip(&legacy.choices) {
        assert_eq!(
            paid.len(),
            original.len(),
            "grouping order survives requested-layout admission"
        );
        for (paid, original) in paid.iter().zip(original) {
            assert!(super::super::same_action(&paid.action, &original.action));
            assert_eq!(
                paid.edges, original.edges,
                "exact positive draw probabilities are unchanged"
            );
        }
    }
    assert!(
        !admitted.divergent.is_empty(),
        "the actual pulse source diverges"
    );
    assert!(storage > 37 && work.consumed_work() > 0);
    builder
        .explore()
        .unwrap_or_else(|_| panic!("tiny objective builds"));
    let mut meter = work.meter();
    let mut admission = scenario.operations().admission(
        &mut meter,
        &mut storage,
        limits.document.storage_bytes,
        &cancel,
    );
    for node in &builder.nodes {
        assert_eq!(
            project_admitted(&node.key, &mut admission).unwrap(),
            project(&node.key).unwrap()
        );
        assert_eq!(
            admitted
                .is_locked_admitted(&node.key, &mut admission)
                .unwrap(),
            legacy.is_locked(&node.key).unwrap()
        );
    }
    let mut unknown = builder.nodes[0].key.clone();
    let mut wire: JsonValue =
        serde_json::from_slice(unknown.certificate_state.as_ref().unwrap().as_bytes()).unwrap();
    wire[4][1][3] = json!("999");
    unknown.certificate_state = Some(
        fsl_replay_base::product_action::ProbabilityProductKey::from_canonical_bytes(
            serde_json::to_vec(&wire).unwrap(),
        ),
    );
    assert_eq!(
        admitted
            .is_locked_admitted(&unknown, &mut admission)
            .unwrap(),
        None
    );
    assert_eq!(legacy.is_locked(&unknown).unwrap(), None);
    legacy.fresh.fill(false);
    assert_eq!(legacy.is_locked(&builder.nodes[0].key).unwrap(), None);
    admitted.fresh.fill(false);
    assert_eq!(
        admitted
            .is_locked_admitted(&builder.nodes[0].key, &mut admission)
            .unwrap(),
        None,
        "a known projection without a fresh source member is unavailable"
    );
    builder.source_graph = Some(Rc::new(legacy));
    assert!(matches!(
        builder.moves(0),
        Err(Halt::Refusal(ProductRefusal::Internal(cause)))
            if cause.invariant() == "elapsed-source-lock-requires-fresh-source-member"
    ));
}

#[trace("FR-204-AC-35", "FR-877-AC-12", "FR-877-AC-17")]
fn a_real_mixed_tie_keeps_due_dispatch_without_an_idle_summary<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    let source = SourceGraph::build(&builder).unwrap_or_else(|halt| match halt {
        Halt::Refusal(cause) => panic!("native source: {cause:?}"),
        Halt::Undefined(_) => panic!("model-only source has no predicate"),
    });
    builder.source_graph = Some(Rc::new(source));
    builder.explore().unwrap_or_else(|halt| match halt {
        Halt::Refusal(cause) => panic!("native objective: {cause:?}"),
        Halt::Undefined(_) => panic!("the original Boolean observation is defined"),
    });
    let mut ties = 0;
    for (at, node) in builder.nodes.iter().enumerate() {
        if node.state.tied.is_empty() {
            continue;
        }
        ties += 1;
        let edges = builder
            .edges
            .iter()
            .filter(|edge| edge.from.index() == at)
            .collect::<Vec<_>>();
        assert_eq!(
            edges.len(),
            node.state.tied.len(),
            "both native due choices remain"
        );
        for edge in edges {
            assert!(matches!(edge.choice, ProductAction::Identity(_)));
            assert!(edge
                .action
                .as_ref()
                .is_some_and(|identity| node.state.tied.contains(identity)));
            assert!(
                edge.elapsed.is_zero(),
                "a due choice stays at the same instant"
            );
        }
    }
    assert!(
        ties > 0,
        "the unchanged public mixed fixture reaches a real tie"
    );
}

#[trace("FR-877-AC-10", "FR-877-AC-12", "FR-877-AC-17")]
fn a_fresh_native_source_lock_still_offers_its_idle_summary_without_pending_due<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let system = ModelSystem::new(request).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let limits = limits(scenario.exact_limits());
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        scenario.operations(),
    )
    .unwrap();
    let source = SourceGraph::build(&builder).unwrap_or_else(|halt| match halt {
        Halt::Refusal(cause) => panic!("native source: {cause:?}"),
        Halt::Undefined(_) => panic!("model-only source has no predicate"),
    });
    builder.source_graph = Some(Rc::new(source));
    builder.explore().unwrap_or_else(|halt| match halt {
        Halt::Refusal(cause) => panic!("native objective: {cause:?}"),
        Halt::Undefined(_) => panic!("the original Boolean observation is defined"),
    });
    let source = builder.source_graph.as_ref().unwrap();
    let mut locks = 0;
    for (at, node) in builder.nodes.iter().enumerate() {
        if node.state.tail != super::super::Tail::Running || !node.state.tied.is_empty() {
            continue;
        }
        if source.is_locked(&node.key).unwrap() == Some(true) {
            locks += 1;
            assert!(builder.edges.iter().any(|edge| {
                edge.from.index() == at && matches!(edge.choice, ProductAction::EnterIdleTail)
            }));
        }
    }
    assert!(
        locks > 0,
        "Given2 has no support in the native x=1 firing window"
    );
}
