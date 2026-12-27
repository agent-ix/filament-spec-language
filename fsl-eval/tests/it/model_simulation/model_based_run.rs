// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-752 model-based run record over a checked counter invariant.

use super::*;
use crate::support::route;
#[path = "model_based_run/frame_authority.rs"]
mod frame_authority;
use filament_exact::ValueType;
use unicode_normalization::UnicodeNormalization;

use fsl_eval::simulation::model::{
    run_model_based_state_invariant, run_model_based_state_invariant_with_value_bits,
    run_model_based_test_with_system as run_model_based_test, run_model_based_test_with_value_bits,
    ModelBasedCounterexample, ModelBasedTestCause, ModelBasedTestDiscardCount,
    ModelBasedTestDiscardReason, ModelBasedTestError, ModelBasedTestEvidence,
    ModelBasedTestRequest, ModelBasedTestSubject, ModelOperationCoverageReason,
    ModelOperationCoverageReasonKind, ModelOperationCoverageStatus,
    ModelOperationCoverageSummaryStatus, NativeAdmission, RootAdmission,
};

/// Every state `stream` generates under a fresh test route, in order.
fn generated_states(
    mut stream: fsl_eval::simulation::model::GeneratedInitial<'_, '_>,
) -> Vec<Result<fsl_eval::simulation::model::ModelSimState, fsl_eval::simulation::ExpansionFailure>>
{
    let bounds = route::bounds();
    let ctx = route::root(&bounds);
    std::iter::from_fn(|| stream.pull(&ctx)).collect()
}

const INC: &str = "pre CanInc using v on M::Counter::inc { self.value < 5 }\n\
                   post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }";
const RESET: &str = "pre CanReset using v on M::Counter::reset { self.value = 5 }\n\
                     post Reset using v on M::Counter::reset { self.value = 0 }";
const JAM: &str = "pre CanJam using v on M::Counter::jam { self.value > 5 }\n\
                   post Jam using v on M::Counter::jam { self.value = 0 }";

#[trace("FR-752-AC-24")]
#[test]
fn source_model_input_refuses_foreign_authority_before_root_admission() {
    use fsl_eval::simulation::model::{ModelBasedTestInput, ModelCheckInput};
    struct CountAdmission(std::cell::Cell<u64>);
    impl RootAdmission for CountAdmission {
        fn parameter(
            &self,
            value_type: &ValueType,
            value: &Value,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            self.0.set(self.0.get() + 1);
            NativeAdmission.parameter(value_type, value, bounds, storage)
        }
        fn value(
            &self,
            value_type: &ValueType,
            value: &Value,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            self.0.set(self.0.get() + 1);
            NativeAdmission.value(value_type, value, bounds, storage)
        }
    }
    let make = || {
        world_with_level_bound(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            "function Bounded using v(x: Int[0, 5]): Boolean pure { x <= 5 }",
            5,
        )
    };
    let world = make();
    let foreign = make();
    let request = ModelBasedTestRequest {
        clause: Some(
            world
                .package
                .checker_record()
                .function_identity("Bounded")
                .unwrap(),
        ),
        profile: sampler(),
        seed: 7,
        max_cases: 8,
        max_trace_length: None,
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let admission = CountAdmission(std::cell::Cell::new(0));
    for mutation in 0..4 {
        let mut input = ModelCheckInput::source(&world.package);
        match mutation {
            0 => input.source = None,
            1 => input.source = Some(&foreign.package),
            2 => input.types = foreign.package.checked().scope().types(),
            3 => input.evaluator = &foreign.package,
            _ => unreachable!(),
        }
        let refusal = fsl_eval::simulation::model::run_model_based_test(
            ModelBasedTestInput::Source(Box::new(input)),
            &request,
            &admission,
            &mut route::root(&route::bounds()),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("foreign authority refuses before generation");
        assert_eq!(
            (refusal.code, refusal.cause, refusal.member),
            ("invalid_model_binding", "malformed-declaration", "package")
        );
        assert_eq!(admission.0.get(), 0);
    }
    let input = ModelCheckInput::source(&world.package);
    assert!(input.reference_budget().is_none());
    let result = fsl_eval::simulation::model::run_model_based_test(
        ModelBasedTestInput::Source(Box::new(input)),
        &request,
        &admission,
        &mut route::root(&route::bounds()),
    )
    .expect("the genuine source remains eligible");
    assert_eq!(result.result, ModelBasedTestEvidence::Tested);
    assert_eq!(result.counts.generated, 8);
    assert!(admission.0.get() > 0);
}

/// FSpec FR-190's typed evidence retains FR-301's exit code for every result
/// category, including unsupported and internal-failure outcomes.
#[test]
fn model_based_test_evidence_preserves_fr301_exit_codes() {
    use ModelBasedTestEvidence::{Failed, Incomplete, Inconclusive, Refuted, Tested, Unsupported};

    for (evidence, expected) in [
        (Tested, 0),
        (Refuted, 10),
        (Inconclusive, 22),
        (Incomplete, 22),
        (Failed, 30),
        (Unsupported, 21),
    ] {
        assert_eq!(evidence.exit_code(), expected, "{evidence:?}");
    }
}

fn counter_run_world(invariant: &str, expression: &str) -> World {
    let clauses = format!(
        "{INC}\n{RESET}\n{JAM}\ninvariant {invariant} using v on M::Counter at current {{ {expression} }}"
    );
    world_with_level_bound(
        vec![
            operation("inc", &[], None, frame(&["value"], false, false)),
            operation("reset", &[], None, frame(&["value"], false, false)),
            operation("jam", &[], None, frame(&["value"], false, false)),
        ],
        &clauses,
        5,
    )
}

fn counter_temporal_world(formula: &str) -> World {
    let clauses = format!(
        "{INC}\n{RESET}\n{JAM}\n\
         temporal ModelProperty using ep over (c: M::Counter) clock \"model-steps\" on origin {{ {formula} }}"
    );
    let mut document: Json = serde_json::from_slice(&counters_document(
        vec![
            operation("inc", &[], None, frame(&["value"], false, false)),
            operation("reset", &[], None, frame(&["value"], false, false)),
            operation("jam", &[], None, frame(&["value"], false, false)),
        ],
        false,
    ))
    .expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", 5);
    build_world_document_with_header(
        serde_json::to_vec(&document).expect("fixture serializes"),
        &clauses,
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        false,
    )
    .expect("the temporal fixture checks")
}

/// FR-752-AC-4 / FSpec FR-190-AC-11: passing cases cover enabled operations,
/// while exhaustive graph reachability proves jam unreachable.
#[trace("TC-2956", "FR-752-AC-4")]
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-11")]
#[test]
fn passing_run_reports_native_operation_coverage() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the checked invariant and bounded model run");
    let repeated = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the same model-based request is reproducible");

    assert_eq!(result.counts.passing, 100);
    assert_eq!(result.counts.generated, 100);
    assert_eq!(result.counts.failing, 0);
    assert_eq!(result.counts.discarded, 0);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested,);
    assert_eq!(result.profile, sampler());
    assert_eq!(result.provenance.len(), 100);
    let first_sample = result.provenance[0]
        .sample
        .as_ref()
        .expect("model cases retain sampled-trace provenance");
    assert_eq!(first_sample.seed, 7);
    assert_eq!(first_sample.trace, 0);
    assert_eq!(result.provenance[0].max_value_bits, None);
    assert_eq!(result.partitions, repeated.partitions);
    assert_eq!(result.operations, repeated.operations);
    let counter_domain = IntegerInterval::construct(
        0_i64.into(),
        5_i64.into(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the fixture's counter domain is finite");
    let counter_partitions: Vec<_> = result
        .partitions
        .iter()
        .filter(|partition| *partition.domain == counter_domain)
        .map(|partition| {
            (
                partition.kind,
                crate::kernel::integer_text(&partition.value),
            )
        })
        .collect();
    assert_eq!(
        counter_partitions,
        [
            (ModelBoundaryKind::LowerRefusal, "-1".to_owned()),
            (ModelBoundaryKind::LowerEndpoint, "0".to_owned()),
            (ModelBoundaryKind::UpperEndpoint, "5".to_owned()),
            (ModelBoundaryKind::UpperRefusal, "6".to_owned()),
        ]
    );
    assert!(result.counterexample.is_none());
    let operations = result
        .operations
        .as_ref()
        .expect("state runs carry operation coverage");
    assert_eq!(operations.len(), 3);
    assert_eq!(
        operations
            .iter()
            .map(|entry| entry.operation.name.as_str())
            .collect::<Vec<_>>(),
        ["inc", "jam", "reset"]
    );
    assert_eq!(
        operations[0].status,
        ModelOperationCoverageStatus::Covered { first_case: 0 }
    );
    assert_eq!(
        operations[2].status,
        ModelOperationCoverageStatus::Covered { first_case: 0 }
    );
    assert_eq!(
        operations[1].status,
        fsl_eval::simulation::model::ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::Unreachable,
        }
    );
    assert_eq!(
        result.coverage.as_ref().expect("coverage summary").status,
        ModelOperationCoverageSummaryStatus::Partial
    );
    assert_eq!(
        result
            .coverage
            .as_ref()
            .expect("coverage summary")
            .uncovered
            .get(&ModelOperationCoverageReasonKind::Unreachable),
        Some(&1)
    );
}

/// FR-752-AC-4 / FSpec FR-190-AC-12: the bounded graph never turns a missing
/// sampled invocation into an unreachable claim.
#[trace("TC-2956", "FR-752-AC-4")]
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-12")]
#[test]
fn bounded_run_reports_unreachable_within_bound() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        3,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the bounded reachability run");
    assert_eq!(result.counts.passing, 100);
    assert_eq!(
        result.operations.as_ref().unwrap()[2].status,
        fsl_eval::simulation::model::ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::UnreachableWithinBound {
                bounds: vec!["max_trace_length".to_owned()],
            },
        }
    );
}

fn add_big_world() -> World {
    let clauses = "pre CanAdd using v on M::Counter::add { true }\n\
                   post Add using v on M::Counter::add { self.value = pre(self.value) + amount }\n\
                   pre CanBig using v on M::Counter::big { self.value >= 300 }\n\
                   post Big using v on M::Counter::big { true }\n\
                   invariant Safe using v on M::Counter at current { true }";
    let mut amount_type = bound_type("Amount", 100);
    amount_type["constraints"][0]["operands"]["value"] = json!("1");
    let mut document: Json = serde_json::from_slice(&counters_document(
        vec![
            operation(
                "add",
                &[("amount", &ident("Amount"))],
                None,
                frame(&["value"], false, false),
            ),
            operation("big", &[], None, frame(&[], false, false)),
        ],
        false,
    ))
    .expect("fixture JSON");
    let counter = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .expect("Counter declaration");
    counter["fields"] = json!([wire_field(
        "value",
        "ix://filament/native/Integer",
        "required"
    )]);
    document["types"]
        .as_array_mut()
        .expect("types array")
        .push(amount_type);
    build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        false,
        false,
    )
    .expect("unbounded integer model and clauses check")
}

fn add_big_run(bits: u64, max_cases: u64) -> fsl_eval::simulation::model::ModelBasedTestResult {
    let limits = ExplorationLimits::default()
        .with_max_states(1_000)
        .with_max_transitions(50_000);
    add_big_run_within(bits, max_cases, limits)
}

fn add_big_run_within(
    bits: u64,
    max_cases: u64,
    limits: ExplorationLimits,
) -> fsl_eval::simulation::model::ModelBasedTestResult {
    let mut world = add_big_world();
    let bytes = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current",
        "model": world.header.clone(),
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": ident("counters"), "complete": true,
            "objects": [{"key": "c1", "type": ident("Counter"),
                "fields": {"value": {"integer": "0"}}}]}],
    })
    .to_string()
    .into_bytes();
    let reference = fsl_semantics::model::observation::document_reference(&bytes)
        .expect("a document names itself");
    world.snapshots.insert(reference, bytes);
    let initial = DocumentRef {
        authority: "test".to_owned(),
        identity: "s0".to_owned(),
    };
    let system = system(&world, vec![initial], &["c1"]);
    run_model_based_state_invariant_with_value_bits(
        &system,
        "Safe",
        &sampler(),
        7,
        max_cases,
        8,
        Some(bits),
        10_000,
        limits,
        &mut route::root(&route::bounds()),
    )
    .expect("the size-bounded native model run")
}

/// FR-752-AC-6: size-bounded operation results stop at a value cut and keep
/// the corresponding operation unreachable only within that bound.
#[trace("TC-2956", "FR-752-AC-6")]
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-12")]
#[test]
fn unbounded_model_roots_report_value_bound_cuts_in_operation_coverage() {
    let narrow = add_big_run(8, 100);
    assert_eq!(narrow.evidence, ModelBasedTestEvidence::Tested);
    assert!(narrow.provenance.value_bound_cuts.count >= 1);
    assert_eq!(narrow.provenance.max_value_bits, Some(8));
    let big = narrow
        .operations
        .as_ref()
        .expect("state clauses carry operation coverage")
        .iter()
        .find(|entry| entry.operation.name == "big")
        .expect("big is declared");
    assert_eq!(
        big.status,
        ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::UnreachableWithinBound {
                bounds: vec!["max_value_bits".to_owned()],
            },
        }
    );

    let wide = add_big_run(10, 100);
    assert_eq!(wide.evidence, ModelBasedTestEvidence::Tested);
    let big = wide
        .operations
        .as_ref()
        .expect("state clauses carry operation coverage")
        .iter()
        .find(|entry| entry.operation.name == "big")
        .expect("big is declared");
    match &big.status {
        ModelOperationCoverageStatus::Covered { .. } => {}
        ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::NotGenerated { enabled_at },
        } => {
            assert_eq!(enabled_at.initial_state, 0);
            assert_eq!(
                enabled_at.prefix.len(),
                3,
                "three additions are the shortest enabling prefix"
            );
            let add = wide
                .operations
                .as_ref()
                .expect("operations")
                .iter()
                .find(|entry| entry.operation.name == "add")
                .expect("add is declared");
            let mut total = 0_u64;
            for invocation in &enabled_at.prefix {
                let value: Json =
                    serde_json::from_str(invocation).expect("canonical invocation identity");
                assert_eq!(value["type"], "transition");
                assert_eq!(value["operation"], add.operation.identity);
                let arguments = value["arguments"].as_array().expect("ordered arguments");
                assert_eq!(arguments.len(), 1);
                assert_eq!(arguments[0]["type"], "integer");
                let amount: u64 = arguments[0]["value"]
                    .as_str()
                    .expect("exact integer")
                    .parse()
                    .expect("a positive bounded amount");
                assert!((1..=100).contains(&amount));
                total += amount;
                let receiver =
                    (!value["receiver"].is_null()).then(|| value["receiver"].to_string());
                let transition = filament_semantic_value::model_transition::ModelTransition::new(
                    value["operation"]
                        .as_str()
                        .expect("operation identity")
                        .to_owned(),
                    receiver,
                    arguments.iter().map(Json::to_string).collect(),
                    filament_canonical::Limits::new(1 << 20),
                )
                .expect("the native transition reader admits the witness");
                assert_eq!(
                    transition
                        .canonical_bytes(filament_canonical::Limits::new(1 << 20))
                        .expect("native canonical transition"),
                    invocation.as_bytes()
                );
            }
            assert!(total >= 300, "the recorded arguments must enable big");
        }
        other => panic!("wide-bound big needs coverage or a replayed enabling prefix: {other:?}"),
    }
}

/// FR-752-AC-4 / FSpec FR-190-AC-13: a passing run stays tested; a failing
/// case is minimized and retained beside operation coverage.
#[trace("TC-2956", "FR-752-AC-4")]
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-13")]
#[test]
fn failing_run_retains_replayable_counterexample_without_losing_coverage() {
    let mut world = counter_run_world("Low", "self.value <= 3");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Low",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the failing invariant run and native shrink");

    assert_eq!(result.counts.failing, 1);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let ModelBasedCounterexample::Trace(counterexample) =
        result.counterexample.expect("a replayed failure")
    else {
        panic!("a state failure retains a trace counterexample");
    };
    assert_eq!(counterexample.trace.steps.len(), 4);
    assert_eq!(
        result.operations.as_ref().unwrap()[1].status,
        fsl_eval::simulation::model::ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::Unreachable,
        }
    );
}

#[trace("TC-2956", "FR-752-AC-4")]
#[test]
fn missing_clause_is_rejected_instead_of_reported_tested() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Missing",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    );

    assert!(matches!(
        result,
        Err(ModelBasedTestError::InvalidClause { clause }) if clause == "Missing"
    ));
}

/// FR-190-AC-9: zero case and trace limits refuse before sampling.
#[trace("TC-2102", "FR-752-AC-1")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
#[test]
fn zero_model_based_limits_are_rejected_before_sampling() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    for (max_cases, max_trace_length, member) in [(0, 8, "max_cases"), (1, 0, "max_trace_length")] {
        assert!(matches!(
            run_model_based_state_invariant(
                &system,
                "Safe",
                &sampler(),
                7,
                max_cases,
                max_trace_length,
                10_000,
                ExplorationLimits::default()
                    .with_max_states(100)
                    .with_max_transitions(1_000),
                &mut route::root(&route::bounds()),
            ),
            Err(ModelBasedTestError::InvalidLimit { member: found }) if found == member
        ));
    }
}

/// FR-752-AC-5: `max_value_bits` is constrained to 1..=64 and is unknown
/// when every generation root already has a finite declared domain.
#[trace("TC-2102", "FR-752-AC-5")]
#[test]
fn max_value_bits_rejects_invalid_ranges_and_finite_only_models() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    for bits in [0, 65] {
        assert!(matches!(
            run_model_based_state_invariant_with_value_bits(
                &system,
                "Safe",
                &sampler(),
                7,
                20,
                8,
                Some(bits),
                10_000,
                ExplorationLimits::default()
                    .with_max_states(100)
                    .with_max_transitions(1_000),
                &mut route::root(&route::bounds()),
            ),
            Err(ModelBasedTestError::InvalidLimit {
                member: "max_value_bits"
            })
        ));
    }
    assert!(matches!(
        run_model_based_state_invariant_with_value_bits(
            &system,
            "Safe",
            &sampler(),
            7,
            20,
            8,
            Some(8),
            10_000,
            ExplorationLimits::default()
                .with_max_states(100)
                .with_max_transitions(1_000),
            &mut route::root(&route::bounds()),
        ),
        Err(ModelBasedTestError::UnknownValueBits)
    ));
}

/// FR-752-AC-5 / FSpec FR-190-AC-8: an unbounded operation parameter requires
/// the requested size limit, which appears in every sampled-case provenance.
#[trace("TC-2102", "FR-752-AC-5")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-8")]
#[test]
fn an_unbounded_integer_parameter_uses_and_records_max_value_bits() {
    let mut world = world_with_level_bound(
        vec![operation(
            "observe",
            &[("sample", "ix://filament/native/Integer")],
            None,
            frame(&[], false, false),
        )],
        "invariant Safe using v on M::Counter at current { self.value <= 5 }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    assert!(matches!(
        run_model_based_state_invariant_with_value_bits(
            &system,
            "Safe",
            &sampler(),
            7,
            8,
            2,
            None,
            10_000,
            ExplorationLimits::default()
                .with_max_states(100)
                .with_max_transitions(1_000),
            &mut route::root(&route::bounds()),
        ),
        Err(ModelBasedTestError::MissingValueBits)
    ));

    let result = run_model_based_state_invariant_with_value_bits(
        &system,
        "Safe",
        &sampler(),
        7,
        8,
        2,
        Some(3),
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the bounded integer operation input");
    assert_eq!(result.max_value_bits, Some(3));
    assert_eq!(result.provenance.max_value_bits, Some(3));
    assert_eq!(result.provenance.size_bounded.len(), 1);
    assert_eq!(result.provenance.size_bounded[0].values, "15");
    assert_eq!(result.provenance.len(), 8);
    assert!(result
        .provenance
        .iter()
        .all(|case| case.max_value_bits == Some(3)));
    let bounded_domain = IntegerInterval::construct(
        (-7_i64).into(),
        7_i64.into(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("three size bits bound the parameter to [-7, 7]");
    let partitions: Vec<_> = result
        .partitions
        .iter()
        .filter(|partition| *partition.domain == bounded_domain)
        .map(|partition| {
            (
                partition.kind,
                crate::kernel::integer_text(&partition.value),
            )
        })
        .collect();
    assert_eq!(
        partitions,
        [
            (ModelBoundaryKind::LowerRefusal, "-8".to_owned()),
            (ModelBoundaryKind::LowerEndpoint, "-7".to_owned()),
            (ModelBoundaryKind::UpperEndpoint, "7".to_owned()),
            (ModelBoundaryKind::UpperRefusal, "8".to_owned()),
        ]
    );
}

/// FR-752-AC-7: the deterministic domain-boundary prefix is ordered by
/// parameter declaration, before any seeded assignments, and consumes the
/// generated-case limit (including refusal discards).
#[trace("TC-2102", "FR-752-AC-7")]
#[test]
fn value_function_boundaries_precede_seeded_cases_in_declared_parameter_order() {
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Limit using v(x: Int[0,5], delta: Int[1,6]): Boolean pure { x + delta <= 11 }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("Limit")
        .expect("checked value function");

    let result = run_model_based_test_with_value_bits(
        &system,
        &identity,
        &sampler(),
        7,
        8,
        8,
        None,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native value-function oracle and deterministic boundary prefix");

    let assignments: Vec<Vec<String>> = result
        .provenance
        .iter()
        .map(|case| {
            case.assignment
                .as_ref()
                .expect("value cases retain their typed assignments")
                .iter()
                .map(|value| match value {
                    filament_exact::Value::Integer(value) => crate::kernel::integer_text(value),
                    other => panic!("expected integer boundary value, got {other:?}"),
                })
                .collect()
        })
        .collect();
    assert_eq!(
        assignments,
        [
            vec!["-1", "1"],
            vec!["0", "1"],
            vec!["5", "1"],
            vec!["6", "1"],
            vec!["0", "0"],
            vec!["0", "1"],
            vec!["0", "6"],
            vec!["0", "7"],
        ]
    );
    assert_eq!(result.counts.generated, 8);
    assert_eq!(result.counts.discarded, 4);
    assert_eq!(result.counts.passing, 4);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(result.operations, None);
    assert_eq!(result.coverage, None);
}

/// FSpec FR-190-AC-14 / FR-752-AC-5: an unbounded integer root uses the
/// request's size domain and emits its pinned size partitions before draws.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-14")]
#[trace("TC-2102", "FR-752-AC-5")]
#[test]
fn unbounded_value_function_uses_size_order_partitions_before_seeded_draws() {
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Square using v(x: Integer): Boolean pure { x * x >= 0 }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("Square")
        .expect("checked value function");

    let result = run_model_based_test_with_value_bits(
        &system,
        &identity,
        &sampler(),
        7,
        20,
        8,
        Some(8),
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native predicate evaluation over the size-bounded root");

    let values: Vec<String> = result
        .provenance
        .iter()
        .take(5)
        .map(|case| {
            let [filament_exact::Value::Integer(value)] = case
                .assignment
                .as_ref()
                .expect("value case assignment")
                .as_slice()
            else {
                panic!("expected one integer parameter")
            };
            crate::kernel::integer_text(value)
        })
        .collect();
    assert_eq!(values, ["0", "-1", "1", "-255", "255"]);
    assert_eq!(result.max_value_bits, Some(8));
    assert_eq!(result.provenance.max_value_bits, Some(8));
    assert_eq!(result.provenance.size_bounded.len(), 1);
    assert_eq!(result.provenance.size_bounded[0].values, "511");
    assert_eq!(result.provenance.value_bound_cuts.count, 0);
    assert_eq!(result.counts.generated, 20);
    assert_eq!(result.counts.passing, 20);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(result.checks.evaluated, 20);
    assert_eq!(result.discarded_by.len(), 4);
    assert_eq!(
        result.partition_coverage.status,
        ModelOperationCoverageSummaryStatus::Complete
    );
    let limited = run_model_based_test_with_value_bits(
        &system,
        &identity,
        &sampler(),
        7,
        1,
        8,
        Some(8),
        10_000,
        ExplorationLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a case budget may end within the partition prefix");
    assert_eq!(limited.counts.generated, 1);
    assert_eq!(limited.counts.passing, 1);
    assert_eq!(limited.partitions.len(), 5);
    assert_eq!(limited.partition_coverage.uncovered["not-generated"], 4);
    assert!(result.partitions.iter().all(|partition| {
        !matches!(
            partition.kind,
            ModelBoundaryKind::LowerRefusal | ModelBoundaryKind::UpperRefusal
        )
    }));
}

/// FR-190-AC-21: Text normalization witnesses consume the deterministic
/// partition prefix before a sampler-indexed exact-domain draw.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-21")]
#[test]
fn text_value_draw_uses_the_exact_unicode_scalar_domain_index() {
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function TextValue using v(t: Text[0,2; unicode-scalars]): Boolean pure { true }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("TextValue")
        .expect("checked Text value function");
    let result = run_model_based_test(
        &system,
        &identity,
        &sampler(),
        7,
        11,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native Text value evaluation");

    let [filament_exact::Value::Text(value)] = result.provenance.cases[10]
        .assignment
        .as_ref()
        .expect("seeded Text assignment")
        .as_slice()
    else {
        panic!("expected a Text value");
    };
    assert_eq!(value.retained(), "\u{d51a9}\u{87ac9}");
    assert_eq!(result.counts.generated, 11);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
}

/// FR-190-AC-14: Text partitions retain the declared domain regardless of
/// the optional integer size bound.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-14")]
#[test]
fn text_partitions_are_independent_of_max_value_bits() {
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function TextValue using v(x: Integer, t: Text[0,4; unicode-scalars]): Boolean pure { true }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("TextValue")
        .expect("checked value function");
    let run = |bits| {
        run_model_based_test_with_value_bits(
            &system,
            &identity,
            &sampler(),
            7,
            30,
            8,
            Some(bits),
            10_000,
            ExplorationLimits::default()
                .with_max_states(100)
                .with_max_transitions(1_000),
            &mut route::root(&route::bounds()),
        )
        .expect("native bounded value function")
    };
    let wide = run(8);
    let narrow = run(1);
    for result in [&wide, &narrow] {
        let empty = result
            .partitions
            .iter()
            .find(|partition| partition.path == [1] && partition.kind == ModelBoundaryKind::Empty)
            .expect("the text root has an empty partition");
        assert_eq!(
            empty.status,
            Some(fsl_eval::simulation::model::ModelPartitionStatus::Covered { first_case: 0 })
        );
    }
    let text_partitions = |result: &fsl_eval::simulation::model::ModelBasedTestResult| {
        result
            .partitions
            .iter()
            .filter(|partition| partition.path == [1])
            .map(|partition| {
                (
                    partition.kind,
                    crate::kernel::integer_text(&partition.value),
                    partition.text_value.clone(),
                )
            })
            .collect::<Vec<_>>()
    };
    let text = text_partitions(&wide);
    assert_eq!(text, text_partitions(&narrow));
    assert_eq!(text.len(), 12);
    assert_eq!(
        text.iter().map(|(kind, _, _)| *kind).collect::<Vec<_>>(),
        [
            ModelBoundaryKind::Empty,
            ModelBoundaryKind::Singleton,
            ModelBoundaryKind::UpperEndpoint,
            ModelBoundaryKind::UpperRefusal,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
        ]
    );
    assert_eq!(wide.provenance.size_bounded.len(), 1);
    assert_eq!(wide.provenance.size_bounded[0].values, "511");
    assert_eq!(narrow.provenance.size_bounded[0].values, "3");
    assert_eq!(wide.counts.generated, 30);
    assert_eq!(wide.counts.passing, 29);
    assert_eq!(wide.counts.discarded, 1);
    assert_eq!(wide.evidence, ModelBasedTestEvidence::Tested);
}

/// Text boundaries precede normalized seeded
/// draws, while the unicode-scalars profile keeps all witness spellings.
#[trace("TC-2102", "FR-752-AC-9")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-19")]
#[test]
fn text_value_cases_keep_normalization_partitions_and_seeded_members() {
    let mut nfc_world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Label using v(t: Text[0,4; nfc]): Boolean pure { size(t) <= 4 }",
        5,
    );
    let initial = nfc_world.start("s0", &[Obj("c1", 0, 0, None)]);
    let nfc_system = system(&nfc_world, vec![initial], &["c1"]);
    let identity = nfc_world
        .package
        .checker_record()
        .function_identity("Label")
        .expect("checked NFC value function");
    let nfc_result = run_model_based_test(
        &nfc_system,
        &identity,
        &sampler(),
        7,
        30,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native NFC Text value evaluation");

    assert_eq!(nfc_result.counts.generated, 30);
    assert_eq!(nfc_result.counts.discarded, 1);
    assert_eq!(nfc_result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(
        nfc_result
            .partitions
            .iter()
            .map(|partition| partition.kind)
            .collect::<Vec<_>>(),
        [
            ModelBoundaryKind::Empty,
            ModelBoundaryKind::Singleton,
            ModelBoundaryKind::UpperEndpoint,
            ModelBoundaryKind::UpperRefusal,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
            ModelBoundaryKind::Normalization,
        ]
    );
    for case in &nfc_result.provenance.cases[9..] {
        let [Value::Text(text)] = case
            .assignment
            .as_ref()
            .expect("a seeded Text case has its assignment")
            .as_slice()
        else {
            panic!("expected a Text assignment");
        };
        assert!(text.retained().chars().eq(text.retained().chars().nfc()));
        assert!(text.retained().chars().count() <= 4);
    }

    let mut scalar_world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function ScalarLabel using v(t: Text[0,4; unicode-scalars]): Boolean pure { true }",
        5,
    );
    let initial = scalar_world.start("s0", &[Obj("c1", 0, 0, None)]);
    let scalar_system = system(&scalar_world, vec![initial], &["c1"]);
    let identity = scalar_world
        .package
        .checker_record()
        .function_identity("ScalarLabel")
        .expect("checked scalar Text value function");
    let scalar_result = run_model_based_test(
        &scalar_system,
        &identity,
        &sampler(),
        7,
        12,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native unicode-scalars Text value evaluation");
    let witnesses: Vec<String> = scalar_result.provenance.cases[4..12]
        .iter()
        .map(|case| {
            let [Value::Text(text)] = case
                .assignment
                .as_ref()
                .expect("a witness has its assignment")
                .as_slice()
            else {
                panic!("expected a Text assignment");
            };
            text.retained().to_owned()
        })
        .collect();
    assert_eq!(
        witnesses,
        [
            "\u{e9}",
            "e\u{301}",
            "d\u{307}\u{323}",
            "d\u{323}\u{307}",
            "\u{ac00}",
            "\u{1100}\u{1161}",
            "\u{212b}",
            "\u{fb01}",
        ]
    );
}

/// FR-752-AC-5: size-domain shrinking walks in size order and native
/// re-evaluation retains the least failing value.
#[trace("TC-2102", "FR-752-AC-5")]
#[test]
fn unbounded_value_failure_shrinks_to_the_least_failing_integer() {
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Below using v(x: Integer): Boolean pure { x < 200 }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("Below")
        .expect("checked value function");

    let result = run_model_based_test_with_value_bits(
        &system,
        &identity,
        &sampler(),
        7,
        20,
        8,
        Some(8),
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native value evaluation and size-ordered shrinking");

    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let ModelBasedCounterexample::ValueAssignment(counterexample) = result
        .counterexample
        .expect("native-replayed value counterexample")
    else {
        panic!("a value clause retains its parameter assignment");
    };
    let [filament_exact::Value::Integer(value)] = counterexample.as_slice() else {
        panic!("expected one integer parameter");
    };
    assert_eq!(crate::kernel::integer_text(value), "200");
}

/// A later decrease can enable another decrease of an earlier root.
#[trace("TC-2102", "FR-752-AC-2")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-5")]
#[test]
fn value_shrinking_revisits_earlier_parameters_until_one_minimal() {
    use fsl_eval::value::CheckedPackageEvaluation;
    let mut world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Coupled using v(x: Int[0,3], y: Int[0,3]): Boolean pure { not ((x >= 2 and y >= 1) or (x >= 1 and y = 1)) }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checker_record()
        .function_identity("Coupled")
        .expect("checked value clause");
    for seed in 0..12 {
        let result = run_model_based_test(
            &system,
            &identity,
            &sampler(),
            seed,
            100,
            8,
            10_000,
            ExplorationLimits::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("the seeded value run");
        let Some(ModelBasedCounterexample::ValueAssignment(assignment)) = result.counterexample
        else {
            panic!("the seeded suite must find the coupled failure for seed {seed}");
        };
        let values: Vec<_> = assignment
            .iter()
            .map(|value| {
                let filament_exact::Value::Integer(value) = value else {
                    panic!("integer parameters");
                };
                crate::kernel::integer_text(value)
            })
            .collect();
        assert_eq!(values, ["1", "1"], "one-minimal assignment for seed {seed}");
        let replay = world
            .package
            .call(
                &fsl_foundation::QualifiedName::unqualified(
                    "Coupled",
                    &route::bounds(),
                    &route::builder(route::STORAGE_BYTES),
                )
                .expect("function name"),
                crate::RouteCopy::route_copy(&*assignment),
                &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("native replay");
        assert!(matches!(
            replay.outcome,
            filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                filament_exact::Value::Boolean(false)
            ))
        ));
    }
}

/// FR-752-AC-7: native contract dispatch evaluates a selected precondition
/// independently, and a false precondition remains a passing check point.
#[trace("TC-2102", "FR-752-AC-7")]
#[test]
fn a_model_based_precondition_treats_false_as_a_passing_point() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checked()
        .state_clause("CanReset")
        .expect("checked precondition")
        .identity();
    let result = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        40,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native precondition oracle");

    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(result.counts.generated, 40);
    assert!(result.counts.passing > 0);
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::PreconditionFalse].count,
        0
    );
}

/// FR-752-AC-6: a completed run with no evaluated check point is inconclusive
/// and retains every generated discard in its result and exit category.
#[trace("TC-2102", "FR-752-AC-6")]
#[test]
fn a_run_with_only_no_check_point_discards_is_inconclusive_exit_22() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checked()
        .state_clause("Jam")
        .expect("checked postcondition")
        .identity();
    let result = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        20,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the native precondition oracle");

    assert_eq!(result.counts.generated, 20);
    assert_eq!(result.counts.passing, 0);
    assert_eq!(result.counts.failing, 0);
    assert_eq!(result.counts.discarded, 20);
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::DomainRefusal].count,
        2
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::NoCheckPoint].count,
        18
    );
    assert_eq!(result.evidence, ModelBasedTestEvidence::Inconclusive);
    assert_eq!(result.cause, Some(ModelBasedTestCause::NoEvaluatedCase));
    assert_eq!(result.exit_code(), 22);
}

/// FR-752-AC-7: the selected postcondition does not constrain its own
/// generated operation step, and with no implementation binding its goal is
/// that it is defined there (FSpec FR-485 "Clause"), so a defined run is
/// `tested`.
#[trace("TC-2102", "FR-752-AC-7")]
#[test]
fn a_model_based_postcondition_is_checked_on_its_applied_step() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checked()
        .state_clause("Reset")
        .expect("checked postcondition")
        .identity();
    let result = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        40,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("native postcondition oracle");

    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(result.counts.generated, 40);
    assert_eq!(result.counts.failing, 0);
    assert!(result.counterexample.is_none());
}

/// FR-752's deterministic contract prefix emits field partitions before
/// parameter partitions, counts refusals, and preserves disabled arguments.
#[trace("TC-2102", "FR-752-AC-7")]
#[test]
fn contract_cases_start_with_ordered_domain_partitions() {
    let clauses = "pre CanInc using v on M::Counter::inc { self.value + delta <= 5 }\n\
                   post Inc using v on M::Counter::inc { self.value <= 5 }";
    let op = operation(
        "inc",
        &[("delta", &ident("By"))],
        None,
        frame(&["value"], false, false),
    );
    let mut document: Json =
        serde_json::from_slice(&counters_document(vec![op], false)).expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .unwrap();
    *level = bound_type("Level", 5);
    let mut by_type = bound_type("By", 6);
    by_type["constraints"][0]["operands"]["value"] = json!("1");
    document["types"].as_array_mut().unwrap().push(by_type);
    let mut world = build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        false,
        false,
    )
    .expect("the model and contract check");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checked()
        .state_clause("Inc")
        .expect("checked postcondition")
        .identity();
    let result = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the native postcondition partition run");

    let repeated = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the same native run");
    assert_eq!(result.counts, repeated.counts);
    assert_eq!(result.discarded_by, repeated.discarded_by);
    assert_eq!(result.checks, repeated.checks);
    assert_eq!(result.partitions, repeated.partitions);
    assert_eq!(result.partition_coverage, repeated.partition_coverage);
    assert!(result.checks.evaluated >= result.counts.passing);
    assert!(result.checks.skipped.values().all(|count| *count == 0));
    assert_eq!(result.partition_coverage.uncovered["precondition-false"], 1);
    assert!(!result
        .partition_coverage
        .uncovered
        .contains_key("no-check-point"));

    let bounded = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(1)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("a coverage stop does not stop the suite");
    assert_eq!(bounded.result, ModelBasedTestEvidence::Tested);
    assert_eq!(
        bounded.counts.generated,
        bounded.counts.passing + bounded.counts.failing + bounded.counts.discarded
    );
    assert_eq!(bounded.counts.generated, 100);
    assert!(bounded
        .partition_coverage
        .uncovered
        .contains_key("undetermined"));

    let expected = [
        (vec![0, 2], "-1".to_owned(), ModelBoundaryKind::LowerRefusal),
        (vec![0, 2], "0".to_owned(), ModelBoundaryKind::LowerEndpoint),
        (vec![0, 2], "5".to_owned(), ModelBoundaryKind::UpperEndpoint),
        (vec![0, 2], "6".to_owned(), ModelBoundaryKind::UpperRefusal),
        (
            vec![1, 0, 0],
            "0".to_owned(),
            ModelBoundaryKind::LowerRefusal,
        ),
        (
            vec![1, 0, 0],
            "1".to_owned(),
            ModelBoundaryKind::LowerEndpoint,
        ),
        (
            vec![1, 0, 0],
            "6".to_owned(),
            ModelBoundaryKind::UpperEndpoint,
        ),
        (
            vec![1, 0, 0],
            "7".to_owned(),
            ModelBoundaryKind::UpperRefusal,
        ),
    ];
    let actual: Vec<_> = result
        .partitions
        .iter()
        .map(|partition| {
            (
                partition.path.clone(),
                crate::kernel::integer_text(&partition.value),
                partition.kind,
            )
        })
        .collect();
    assert_eq!(actual, expected);
    assert_eq!(result.counts.generated, 100);
    assert_eq!(result.counts.discarded, 6);
    assert_eq!(result.counts.passing, 94);
    assert_eq!(result.counts.failing, 0);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::DomainRefusal].count,
        4
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::PreconditionFalse].count,
        1
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::NoCheckPoint].count,
        1
    );
    assert_eq!(
        result.partitions[0].status,
        Some(fsl_eval::simulation::model::ModelPartitionStatus::Refused { first_case: 0 })
    );
    assert_eq!(
        result.partitions[6].status,
        Some(
            fsl_eval::simulation::model::ModelPartitionStatus::Uncovered {
                reason:
                    fsl_eval::simulation::model::ModelPartitionUncoveredReason::PreconditionFalse,
                bounds: Vec::new(),
            }
        )
    );
    assert_eq!(
        result.partitions[1].status,
        Some(fsl_eval::simulation::model::ModelPartitionStatus::Covered { first_case: 2 })
    );
    assert_eq!(
        result.partitions[5].status,
        Some(fsl_eval::simulation::model::ModelPartitionStatus::Covered { first_case: 2 })
    );
}

/// FR-752-AC-8: an admission oracle accepting a refusal partition returns a
/// failed result record instead of a tested record.
#[trace("TC-2102", "FR-752-AC-8")]
#[test]
fn root_admission_disagreement_is_a_failed_result_record() {
    struct AdmitSeven;

    impl RootAdmission for AdmitSeven {
        fn parameter(
            &self,
            value_type: &filament_exact::ValueType,
            value: &Value,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            Ok(
                matches!(value, Value::Integer(value) if value == &filament_exact::Integer::from(7_i64))
                    || value_type.admits(value, bounds, storage)?,
            )
        }

        fn value(
            &self,
            value_type: &filament_exact::ValueType,
            value: &Value,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            value_type.admits(value, bounds, storage)
        }
    }

    let mut world = ac7_model_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let identity = world
        .package
        .checked()
        .state_clause("Inc")
        .expect("checked Inc postcondition")
        .identity()
        .clone();
    let subject = ModelBasedTestSubject {
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![initial],
        universes: universe(&["c1"]),
    };
    let request = ModelBasedTestRequest {
        clause: Some(identity),
        profile: sampler(),
        seed: 7,
        max_cases: 100,
        max_trace_length: Some(8),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: Some(subject),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        position_limit: 10_000,
    };
    let result = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &request,
        &AdmitSeven,
        &mut route::root(&route::bounds()),
    )
    .expect("oracle disagreement settles in the result record");

    assert_eq!(result.evidence, ModelBasedTestEvidence::Failed);
    assert_eq!(result.exit_code(), 30);
    assert_eq!(
        result.cause,
        Some(ModelBasedTestCause::ToolFailure {
            defect: fsl_eval::simulation::model::ModelBasedTestDefect::OracleDisagreement,
        })
    );
    assert_eq!(result.counts.generated, 0);

    let native_request = request.clone();
    let first = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &native_request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .expect("first AC-7 run");
    let second = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &native_request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .expect("repeated AC-7 run");
    assert_eq!(first.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(second.evidence, ModelBasedTestEvidence::Tested);
    let record_bytes = |record: &fsl_eval::simulation::model::ModelBasedTestResult| {
        format!(
            "{:?}",
            (
                &record.provenance,
                &record.checks,
                &record.partitions,
                &record.partition_coverage,
            )
        )
        .into_bytes()
    };
    assert_eq!(record_bytes(&first), record_bytes(&second));
}

/// A text domain whose count table exceeds the run's value bounds, or a run
/// settles an incomplete record before any case; a run whose handle was
/// cancelled before entry is refused on `cancel` before any case.
#[trace("TC-3068", "FR-752-AC-10")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-22")]
#[test]
fn text_domain_bounds_settle_a_record_before_any_case() {
    let live = route::bounds();
    let cancelled = route::cancelled(filament_exact::CancelCause::Deadline);
    for (maximum, profile, bounds, expected) in [
        (
            1_099_511_627_776_u64,
            "nfc",
            &live,
            Some(ModelBasedTestEvidence::Incomplete),
        ),
        (
            1_099_511_627_776,
            "unicode-scalars",
            &live,
            Some(ModelBasedTestEvidence::Incomplete),
        ),
        (4, "nfc", &cancelled, None),
        (4, "nfc", &live, Some(ModelBasedTestEvidence::Tested)),
    ] {
        let world = world_with_level_bound(
            vec![operation("observe", &[], None, frame(&[], false, false))],
            &format!(
                "function Label using v(t: Text[0,{maximum}; {profile}]): Boolean pure {{ size(t) >= 0 }}"
            ),
            5,
        );
        let identity = world
            .package
            .checker_record()
            .function_identity("Label")
            .expect("value clause");
        let request = ModelBasedTestRequest {
            clause: Some(identity),
            profile: sampler(),
            seed: 7,
            max_cases: 30,
            max_trace_length: None,
            max_steps: u64::MAX,
            max_value_bits: None,
            subject: None,
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            emit: fsl_package::EmitLimits::fixture(),
            exploration: ExplorationLimits::default(),
            position_limit: 10_000,
        };
        let result = fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
            )),
            &request,
            &NativeAdmission,
            &mut route::root(bounds),
        );
        let Some(expected) = expected else {
            assert!(
                matches!(
                    &result,
                    Err(ModelBasedTestError::RequestRefused(refusal))
                        if refusal.member == "cancel" && refusal.cause == "deadline"
                ),
                "{maximum} {profile}: the cancellation refuses the request"
            );
            continue;
        };
        let result = result.expect("a bound stop is a run record");
        assert_eq!(result.limits.positions, 10_000);
        assert_eq!(result.limits.exploration, ExplorationLimits::default());
        assert_eq!(result.result, expected, "{maximum} {profile}");
        assert!(result.provenance.size_bounded.is_empty());
        if expected == ModelBasedTestEvidence::Incomplete {
            assert_eq!(result.exit_code(), 22);
            assert_eq!(result.counts.generated, 0);
            assert_eq!(result.checks.evaluated, 0);
            assert!(result.cause.is_some(), "{:?}", result.cause);
        } else {
            assert_eq!(result.counts.generated, 30);
            assert_eq!(result.counts.discarded, 1);
            assert_eq!(result.checks.evaluated, 29);
            assert!(result
                .discarded_by
                .values()
                .filter(|entry| entry.count == 0)
                .all(|entry| entry.first_case.is_none()));
        }
    }
}

/// FR-752-AC-11: invalid request members are rejected before any case runs.
#[trace("TC-3068", "FR-752-AC-11")]
#[test]
fn model_based_entry_refuses_missing_and_invalid_request_members() {
    let mut world = ac7_model_world();
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let initial_for_success = initial.clone();
    let identity = world
        .package
        .checked()
        .state_clause("Inc")
        .expect("checked postcondition")
        .identity()
        .clone();
    let subject = ModelBasedTestSubject {
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![initial],
        universes: universe(&["c1"]),
    };
    let mut request = ModelBasedTestRequest {
        clause: Some(identity),
        profile: sampler(),
        seed: 7,
        max_cases: 100,
        max_trace_length: Some(8),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: Some(subject),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let bounds = route::bounds();
    request.max_cases = 0;
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package)
            )),
            &request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("zero cases refuse")
        .member,
        "max_cases"
    );
    request.max_cases = 100;
    request.max_trace_length = Some(0);
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package)
            )),
            &request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("zero trace length refuses")
        .member,
        "max_trace_length"
    );
    request.max_trace_length = None;
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package)
            )),
            &request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("state clause needs a trace length")
        .member,
        "max_trace_length"
    );
    request.max_trace_length = Some(8);
    request.subject = None;
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package)
            )),
            &request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("state clause needs a subject")
        .member,
        "subject"
    );
    request.subject = Some(ModelBasedTestSubject {
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: Vec::new(),
        universes: Vec::new(),
    });
    request.clause = Some(
        filament_exact::NodeKey::construct(
            PACKAGE.to_owned(),
            vec![filament_exact::PathSegment::Text("unknown".to_owned())],
            0,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("well-formed unknown node identity"),
    );
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&world.package)
            )),
            &request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("unknown clause refuses")
        .cause,
        "unknown-member"
    );

    let value_world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function Predicate using v(x: Int[0,5]): Boolean pure { x >= 0 }",
        6,
    );
    let value_identity = value_world
        .package
        .checker_record()
        .function_identity("Predicate")
        .expect("checked value clause");
    let mut value_request = ModelBasedTestRequest {
        clause: Some(value_identity),
        profile: sampler(),
        seed: 7,
        max_cases: 10,
        max_trace_length: Some(8),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let with_length = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&value_world.package),
        )),
        &value_request,
        &NativeAdmission,
        &mut route::root(&bounds),
    )
    .expect("a value clause accepts max_trace_length and does not use it");
    let mut without_length = value_request.clone();
    without_length.max_trace_length = None;
    let without_length = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&value_world.package),
        )),
        &without_length,
        &NativeAdmission,
        &mut route::root(&bounds),
    )
    .expect("the same value clause runs without max_trace_length");
    assert_eq!(with_length.counts, without_length.counts);
    assert_eq!(with_length.evidence, without_length.evidence);
    value_request.max_trace_length = None;
    value_request.max_value_bits = Some(8);
    assert_eq!(
        fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(&value_world.package)
            )),
            &value_request,
            &NativeAdmission,
            &mut route::root(&bounds),
        )
        .map_err(expect_model_request_refusal)
        .expect_err("finite roots do not consume max_value_bits")
        .member,
        "max_value_bits"
    );

    request.clause = Some(
        world
            .package
            .checked()
            .state_clause("Inc")
            .expect("checked Inc postcondition")
            .identity()
            .clone(),
    );
    request.subject = Some(ModelBasedTestSubject {
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![initial_for_success],
        universes: universe(&["c1"]),
    });
    request.max_cases = 100;
    request.max_trace_length = Some(8);
    request.max_value_bits = None;
    request.exploration = ExplorationLimits::default()
        .with_max_states(100)
        .with_max_transitions(1_000);
    let native_result = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &request,
        &NativeAdmission,
        &mut route::root(&bounds),
    )
    .expect("native admission settles the AC-7 model");
    assert_eq!(native_result.evidence, ModelBasedTestEvidence::Tested);
    for refusal_value in [0_i64, 7_i64] {
        let partition = native_result
            .partitions
            .iter()
            .find(|partition| {
                partition.path == [1, 0, 0]
                    && *partition.value == filament_exact::Integer::from(refusal_value)
            })
            .expect("AC-7 parameter refusal partition");
        assert!(matches!(
            partition.status,
            Some(fsl_eval::simulation::model::ModelPartitionStatus::Refused { .. })
        ));
    }

    request.exploration = ExplorationLimits::default()
        .with_max_states(1)
        .with_max_transitions(1_000);
    let limited_result = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &request,
        &NativeAdmission,
        &mut route::root(&bounds),
    )
    .expect("the coverage limit leaves the run tested");
    assert_eq!(limited_result.evidence, ModelBasedTestEvidence::Tested);
    assert_eq!(limited_result.limits.exploration.max_states, 1);
    let by_six = limited_result
        .partitions
        .iter()
        .find(|partition| {
            partition.path == [1, 0, 0] && *partition.value == filament_exact::Integer::from(6_i64)
        })
        .expect("by=6 partition");
    assert_eq!(
        by_six.status,
        Some(
            fsl_eval::simulation::model::ModelPartitionStatus::Uncovered {
                reason: fsl_eval::simulation::model::ModelPartitionUncoveredReason::Undetermined {
                    stopped_by: fsl_eval::simulation::model::ModelStoppedBy::LimitReached {
                        limit: "max_states".to_owned(),
                        value: 1,
                        setting: "explore.states".to_owned(),
                    },
                },
                bounds: Vec::new(),
            }
        )
    );
    let jam = limited_result
        .operations
        .as_ref()
        .expect("operation coverage record")
        .iter()
        .find(|entry| entry.operation.name == "jam")
        .expect("jam coverage entry");
    assert_eq!(
        jam.status,
        ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::Undetermined {
                stopped_by: fsl_eval::simulation::model::ModelStoppedBy::LimitReached {
                    limit: "max_states".to_owned(),
                    value: 1,
                    setting: "explore.states".to_owned(),
                },
            },
        }
    );

    let empty_world = world_with_level_bound(
        vec![operation("observe", &[], None, frame(&[], false, false))],
        "function HasValue using v(x: Reference<M::Counter>): Boolean pure { true }",
        6,
    );
    let empty_clause = empty_world
        .package
        .checker_record()
        .function_identity("HasValue")
        .expect("checked empty-domain clause");
    let empty_request = ModelBasedTestRequest {
        clause: Some(empty_clause),
        profile: sampler(),
        seed: 7,
        max_cases: 10,
        max_trace_length: None,
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let refusal = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&empty_world.package),
        )),
        &empty_request,
        &NativeAdmission,
        &mut route::root(&bounds),
    )
    .map_err(expect_model_request_refusal)
    .expect_err("an empty checked domain refuses before generation");
    assert_eq!(refusal.member, "clause");
    assert_eq!(refusal.code, "invalid_model_binding");
    assert_eq!(refusal.cause, "malformed-declaration");
}

fn ac7_model_world() -> World {
    let clauses = "pre CanInc using v on M::Counter::inc { self.value + delta <= 5 }\n\
                   post Inc using v on M::Counter::inc { self.value <= 5 }\n\
                   pre CanReset using v on M::Counter::reset { self.value = 5 }\n\
                   post Reset using v on M::Counter::reset { self.value = 0 }\n\
                   pre CanJam using v on M::Counter::jam { self.value > 5 }\n\
                   post Jam using v on M::Counter::jam { self.value = 0 }";
    let operations = vec![
        operation(
            "inc",
            &[("delta", &ident("By"))],
            None,
            frame(&["value"], false, false),
        ),
        operation("reset", &[], None, frame(&["value"], false, false)),
        operation("jam", &[], None, frame(&["value"], false, false)),
    ];
    let mut document: Json =
        serde_json::from_slice(&counters_document(operations, false)).expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", 5);
    let mut by_type = bound_type("By", 6);
    by_type["constraints"][0]["operands"]["value"] = json!("1");
    document["types"]
        .as_array_mut()
        .expect("types array")
        .push(by_type);
    build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        false,
        false,
    )
    .expect("the model and contracts check")
}

/// FR-752-AC-7 / FSpec FR-190-AC-16: an unrelated Jam postcondition records
/// the false inc precondition partition and treats every other missing check
/// point as a discard.
#[trace("TC-2102", "FR-752-AC-7")]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-16")]
#[test]
fn jam_postcondition_discards_unrelated_inc_partition_cases() {
    let clauses = "pre CanInc using v on M::Counter::inc { self.value + delta <= 5 }\n\
                   post Inc using v on M::Counter::inc { self.value <= 5 }\n\
                   pre CanJam using v on M::Counter::jam { self.value > 5 }\n\
                   post Jam using v on M::Counter::jam { self.value = 0 }";
    let operations = vec![
        operation(
            "inc",
            &[("delta", &ident("By"))],
            None,
            frame(&["value"], false, false),
        ),
        operation("jam", &[], None, frame(&["value"], false, false)),
    ];
    let mut document: Json =
        serde_json::from_slice(&counters_document(operations, false)).expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", 5);
    let mut by_type = bound_type("By", 6);
    by_type["constraints"][0]["operands"]["value"] = json!("1");
    document["types"]
        .as_array_mut()
        .expect("types array")
        .push(by_type);
    let mut world = build_world_document(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        false,
        false,
    )
    .expect("the model and contracts check");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let identity = world
        .package
        .checked()
        .state_clause("Jam")
        .expect("checked Jam postcondition")
        .identity();
    let result = run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the native Jam postcondition run");

    assert_eq!(result.counts.generated, 100);
    assert_eq!(result.counts.passing, 0);
    assert_eq!(result.counts.failing, 0);
    assert_eq!(result.counts.discarded, 100);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Inconclusive);
    assert_eq!(result.cause, Some(ModelBasedTestCause::NoEvaluatedCase));
    assert_eq!(result.exit_code(), 22);
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::DomainRefusal],
        ModelBasedTestDiscardCount {
            count: 4,
            first_case: Some(0),
        }
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::PreconditionFalse],
        ModelBasedTestDiscardCount {
            count: 1,
            first_case: Some(6),
        }
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::InvariantFalse],
        ModelBasedTestDiscardCount {
            count: 0,
            first_case: None,
        }
    );
    assert_eq!(
        result.discarded_by[&ModelBasedTestDiscardReason::NoCheckPoint],
        ModelBasedTestDiscardCount {
            count: 95,
            first_case: Some(1),
        }
    );

    let inc_precondition = world
        .package
        .checked()
        .state_clause("CanInc")
        .expect("checked inc precondition")
        .identity();
    let precondition_result = run_model_based_test(
        &system,
        inc_precondition,
        &sampler(),
        7,
        8,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the false inc precondition is an evaluated point");
    assert_eq!(
        precondition_result.discarded_by[&ModelBasedTestDiscardReason::PreconditionFalse].count,
        0
    );
    assert_eq!(
        precondition_result.partitions[6].status,
        Some(fsl_eval::simulation::model::ModelPartitionStatus::Covered { first_case: 6 })
    );
}

/// FR-752 evaluates temporal claims through the checked clause's profile and
/// the native model letters at each position.
#[trace("TC-2102", "FR-752-AC-1")]
#[test]
fn temporal_clause_uses_its_checked_profile_and_model_letters() {
    let mut world = counter_temporal_world("always[0,5] holds(c.value <= 5)");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "ModelProperty")
        .expect("the checked temporal clause");
    let result = run_model_based_test(
        &system,
        node.identity(),
        &sampler(),
        42,
        1,
        5,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the temporal evaluator reads the sampled model trace");

    assert_eq!(result.clause, "ModelProperty");
    assert_eq!(result.counts.passing, 1);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert!(result.counterexample.is_none());
}

/// FR-752-AC-1: temporal capture observations use the model state at the
/// clause's activation position.
#[trace("TC-2102", "FR-752-AC-1")]
#[test]
fn temporal_clause_reads_captures_from_the_activation_state() {
    let mut world = counter_temporal_world(
        "capture snapshot: Int[0,5] = c.value; always[0,0] holds(c.value = snapshot)",
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "ModelProperty")
        .expect("the checked temporal clause");
    let result = run_model_based_test(
        &system,
        node.identity(),
        &sampler(),
        42,
        1,
        1,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the temporal evaluator binds the activation capture");

    assert_eq!(result.counts.passing, 1);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
}

#[trace("TC-2102", "FR-752-AC-2")]
#[test]
fn temporal_violation_shrinks_and_retains_the_same_clause_failure() {
    let mut world = counter_temporal_world("always[0,5] holds(c.value < 5)");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "ModelProperty")
        .expect("the checked temporal clause");
    let result = run_model_based_test(
        &system,
        node.identity(),
        &sampler(),
        42,
        1,
        5,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the temporal evaluator finds and shrinks the violation");

    assert_eq!(result.counts.failing, 1);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let ModelBasedCounterexample::Trace(counterexample) = result
        .counterexample
        .expect("a native-replayed temporal failure")
    else {
        panic!("a temporal failure retains a trace counterexample");
    };
    assert!(counterexample.trace.steps.is_empty());
}

/// FR-752-AC-15: a cancelled handle stops a model-based run over an invariant,
/// a precondition, a postcondition and a temporal clause. Cancelled before
/// entry, the request is refused on `cancel` with the original cause and no
/// record: a stop is never read as a clause failure, a discard or a defect.
#[trace("FR-752-AC-15")]
#[test]
fn every_cancelled_run_settles_incomplete_or_reports_the_live_result() {
    let invariant = || counter_run_world("Safe", "self.value + 1 + 1 > 0");
    let temporal = || counter_temporal_world("always[0,5] holds(c.value <= 5)");
    let worlds: [(&dyn Fn() -> World, &str); 4] = [
        (&invariant, "Safe"),
        (&invariant, "CanInc"),
        (&invariant, "Inc"),
        (&temporal, "ModelProperty"),
    ];
    for (build, clause) in worlds {
        let run = |bounds: &filament_exact::Bounds| {
            let mut world = build();
            let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
            let system = system(&world, vec![initial], &["c1"]);
            let graph = world.package.checked();
            let identity = graph
                .temporal_clauses()
                .iter()
                .find(|node| node.clause().name() == clause)
                .map(|node| node.identity())
                .or_else(|| graph.state_clause(clause).map(|node| node.identity()))
                .expect("the checked clause");
            run_model_based_test(
                &system,
                identity,
                &sampler(),
                7,
                4,
                3,
                10_000,
                ExplorationLimits::default()
                    .with_max_states(100)
                    .with_max_transitions(1_000),
                &mut route::root(bounds),
            )
            .map_err(Box::new)
        };
        let control = run(&route::bounds()).expect("the live run");
        assert_ne!(
            control.evidence,
            ModelBasedTestEvidence::Incomplete,
            "{clause}"
        );
        let stopped = run(&route::cancelled(filament_exact::CancelCause::Deadline));
        let error = stopped.expect_err("the cancellation refuses the request");
        assert!(
            matches!(
                &*error,
                ModelBasedTestError::RequestRefused(refusal)
                    if refusal.member == "cancel" && refusal.cause == "deadline"
            ),
            "{clause}: {error:?}"
        );
    }
}

/// FR-752-AC-5 and FR-752-AC-13: a second run of one system expands under its
/// own `max_value_bits`, not the candidate stop of an earlier run.
#[trace("FR-752-AC-13", "FR-752-AC-5")]
#[test]
fn a_later_run_does_not_reuse_an_earlier_runs_candidate_stop() {
    let mut world = world_with_level_bound(
        vec![operation(
            "observe",
            &[("sample", "ix://filament/native/Integer")],
            None,
            frame(&[], false, false),
        )],
        "invariant Safe using v on M::Counter at current { self.value <= 5 }",
        5,
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = ModelSystem::new(
        request(&world, vec![initial], universe(&["c1"]), 20),
        &mut route::root(&route::bounds()),
    )
    .expect("the system admits");
    let run = |bits| {
        run_model_based_state_invariant_with_value_bits(
            &system,
            "Safe",
            &sampler(),
            7,
            2,
            2,
            Some(bits),
            10_000,
            ExplorationLimits::default()
                .with_max_states(100)
                .with_max_transitions(1_000),
            &mut route::root(&route::bounds()),
        )
    };

    // Eight size bits give 511 arguments, past the bound of 20.
    let wide = run(8);
    assert!(
        matches!(
            &wide,
            Err(ModelBasedTestError::Expansion(stop))
                if stop.limit() == Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
        ),
        "{wide:?}"
    );
    // Two size bits give 7, within it.
    let narrow = run(2).expect("the narrow run expands within the bound");
    assert_eq!(narrow.evidence, ModelBasedTestEvidence::Tested);
}

/// The model-based run of the counter temporal clause `formula` with the
/// candidate bound `max_candidates`, seed 7, 4 cases of up to 8 steps.
fn counter_temporal_run(
    formula: &str,
    max_candidates: u64,
) -> fsl_eval::simulation::model::ModelBasedTestResult {
    let mut world = counter_temporal_world(formula);
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = ModelSystem::new(
        request(&world, vec![initial], universe(&["c1"]), max_candidates),
        &mut route::root(&route::bounds()),
    )
    .expect("the system admits");
    let identity = world.package.checked().temporal_clauses()[0].identity();
    run_model_based_test(
        &system,
        identity,
        &sampler(),
        7,
        4,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the run settles")
}

/// FR-752-AC-18: the candidate bound stops the initial state's expansion, so
/// every trace is a zero-step prefix. A false-extension clause that holds of
/// the counter is not read as if the trace ended there.
#[trace("FR-752-AC-18")]
#[test]
fn a_candidate_truncated_trace_is_not_judged_as_a_closed_trace() {
    for formula in [
        "always[0,5] holds(c.value <= 5)",
        "eventually[0,5] holds(c.value >= 4)",
    ] {
        let result = counter_temporal_run(formula, 1);

        assert!(result.counterexample.is_none(), "{formula}");
        assert_eq!(
            result.evidence,
            ModelBasedTestEvidence::Incomplete,
            "{formula}"
        );
        assert_eq!(
            result.cause,
            Some(ModelBasedTestCause::LimitReached {
                limit: fsl_eval::simulation::ExpansionLimit::MaxCandidates,
                value: 1,
                setting: "expansion.max_candidates".to_owned(),
            }),
            "{formula}"
        );
    }
}

/// FR-752-AC-18: a clause every continuation of the zero-step prefix violates
/// is still refuted under the bound.
#[trace("FR-752-AC-18", "FR-752-AC-17")]
#[test]
fn a_violation_every_continuation_shares_survives_truncation() {
    let result = counter_temporal_run("always[0,5] holds(c.value >= 1)", 1);

    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let Some(ModelBasedCounterexample::Trace(trace)) = result.counterexample else {
        panic!("a trace counterexample");
    };
    assert!(trace.trace.steps.is_empty());
}

/// The run of the precondition clause `Low`, which is undefined on every
/// receiver, over the orders snapshots `initial`, each named with its
/// objects, under `expansion.max_candidates` 1.
fn undefined_precondition_run(
    initial: &[(&str, &[&str])],
) -> fsl_eval::simulation::model::ModelBasedTestResult {
    let world = OrdersWorld::new("pre Low using v on M::A::ready { self.ready() }");
    let mut snapshots = BTreeMap::new();
    let mut references = Vec::new();
    for (identity, keys) in initial {
        let objects: Vec<Json> = keys
            .iter()
            .map(|key| {
                json!({"key": key, "type": "ix://test/orders/A",
                    "fields": {"flag": {"boolean": true},
                        "next": {"reference": {"population": "ix://test/orders/pop",
                            "key": key}}}})
            })
            .collect();
        let bytes = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": identity},
            "observation": "current",
            "model": {"identity": "test/orders"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{"population": "ix://test/orders/pop", "complete": true,
                "objects": objects}],
        })
        .to_string()
        .into_bytes();
        snapshots.insert(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        );
        references.push(DocumentRef {
            authority: "test".to_owned(),
            identity: (*identity).to_owned(),
        });
    }
    let system = ModelSystem::new(
        ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
            packages: &world.packages,
            snapshots: &snapshots,
            initial: references,
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: "test/orders".to_owned(),
                    node: "ix://test/orders/pop".to_owned(),
                },
                keys: vec!["t1".to_owned(), "t2".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits { max_candidates: 1 },
                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        &mut route::root(&route::bounds()),
    )
    .expect("the system admits");
    let identity = system
        .contract_clauses()
        .into_iter()
        .find(|clause| clause.name == "Low")
        .expect("clause Low")
        .identity;
    run_model_based_test(
        &system,
        &identity,
        &sampler(),
        7,
        8,
        4,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the run settles")
}

/// FR-752-AC-20: a state whose precondition cases pass the candidate bound is
/// skipped, and the counterexample the other state holds is retained.
#[trace("FR-752-AC-20")]
#[test]
fn a_precondition_expansion_over_the_bound_does_not_lose_a_counterexample() {
    let result = undefined_precondition_run(&[("two", &["t1", "t2"]), ("one", &["t1"])]);

    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    assert!(result.counterexample.is_some());
}

/// FR-752-AC-20: with only the over-bound state, the run is incomplete.
#[trace("FR-752-AC-20")]
#[test]
fn a_precondition_run_over_the_bound_alone_is_incomplete() {
    let result = undefined_precondition_run(&[("two", &["t1", "t2"])]);

    assert!(result.counterexample.is_none());
    assert_eq!(result.evidence, ModelBasedTestEvidence::Incomplete);
    assert_eq!(
        result.cause,
        Some(ModelBasedTestCause::LimitReached {
            limit: fsl_eval::simulation::ExpansionLimit::MaxCandidates,
            value: 1,
            setting: "expansion.max_candidates".to_owned(),
        })
    );
}

/// `eventually[0,5] holds(c.value >= 4)` over the counter, requested at 8
/// steps under `simulation.max_steps` `max_steps`.
fn stepped_temporal_run(max_steps: u64) -> fsl_eval::simulation::model::ModelBasedTestResult {
    stepped_temporal_run_with_proposals(max_steps, None).0
}

fn stepped_temporal_run_with_proposals(
    max_steps: u64,
    proposals: Option<fsl_eval::simulation::model::SeededProposalLimits>,
) -> (
    fsl_eval::simulation::model::ModelBasedTestResult,
    fsl_eval::simulation::model::SeededProposalStats,
) {
    let mut world = counter_temporal_world("eventually[0,5] holds(c.value >= 4)");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let request = ModelBasedTestRequest {
        clause: Some(
            world.package.checked().temporal_clauses()[0]
                .identity()
                .clone(),
        ),
        profile: sampler(),
        seed: 7,
        max_cases: 4,
        max_trace_length: Some(8),
        max_steps,
        max_value_bits: None,
        subject: Some(ModelBasedTestSubject {
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: vec![initial],
            universes: universe(&["c1"]),
        }),
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        position_limit: 10_000,
    };
    let input = fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
        fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
    ));
    let bounds = route::bounds();
    let ctx = &mut route::root(&bounds);
    if let Some(limits) = proposals {
        fsl_eval::simulation::model::run_model_based_test_with_cpu_proposals(
            input,
            &request,
            &NativeAdmission,
            limits,
            ctx,
        )
        .expect("the CPU proposal run settles")
    } else {
        let record = fsl_eval::simulation::model::run_model_based_test(
            input,
            &request,
            &NativeAdmission,
            ctx,
        )
        .expect("the run settles");
        (record, Default::default())
    }
}

#[trace("FR-1074-AC-1", "FR-1074-AC-3")]
#[test]
fn seeded_proposals_keep_the_native_truncated_temporal_record_at_each_width() {
    use fsl_eval::simulation::model::SeededProposalLimits;
    use std::num::NonZeroUsize;

    let native = stepped_temporal_run(2);
    for workers in [1, 2, 4] {
        let limits = SeededProposalLimits {
            workers: NonZeroUsize::new(workers).unwrap(),
            window_cases: NonZeroUsize::new(2).unwrap(),
            scratch_bytes: 128 * 1024 * 1024,
            return_bytes: 1024 * 1024,
            candidate_visits: 8_000_000,
        };
        let (sampled, stats) = stepped_temporal_run_with_proposals(2, Some(limits));
        assert_eq!(sampled.counts, native.counts);
        assert_eq!(sampled.provenance, native.provenance);
        assert_eq!(sampled.result, native.result);
        assert_eq!(sampled.cause, native.cause);
        assert_eq!(sampled.partition_coverage, native.partition_coverage);
        assert_eq!(sampled.coverage, native.coverage);
        assert!(sampled.counterexample.is_none());
        assert_eq!(stats.matching_cases, native.counts.generated);
        assert_eq!(stats.validated_windows, native.counts.generated.div_ceil(2));
        assert_eq!(stats.discarded_windows, 0);
        assert_eq!(stats.mismatched_cases, 0);

        let (fallback, stats) = stepped_temporal_run_with_proposals(
            2,
            Some(SeededProposalLimits {
                return_bytes: 1,
                ..limits
            }),
        );
        assert_eq!(fallback.counts, native.counts);
        assert_eq!(fallback.provenance, native.provenance);
        assert_eq!(fallback.cause, native.cause);
        assert_eq!(stats.matching_cases, 0);
        assert_eq!(stats.discarded_windows, native.counts.generated.div_ceil(2));
    }
}

/// FR-752-AC-19: two steps cannot reach `value >= 4`, but the setting cut the
/// trace, so the run is incomplete naming it and holds no counterexample. At
/// the requested 8 steps the setting cuts nothing.
#[trace("FR-752-AC-19")]
#[test]
fn a_trace_cut_by_the_step_setting_is_not_judged_as_a_closed_trace() {
    let result = stepped_temporal_run(2);

    assert!(result.counterexample.is_none());
    assert_eq!(result.evidence, ModelBasedTestEvidence::Incomplete);
    assert_eq!(
        result.cause,
        Some(ModelBasedTestCause::TraceStepLimit { value: 2 })
    );
    assert_eq!(result.max_trace_length, 2);

    let uncut = stepped_temporal_run(8);
    assert!(uncut.counterexample.is_none());
    assert_eq!(uncut.evidence, ModelBasedTestEvidence::Tested);
}

/// FSpec FR-190-AC-46: `big` of the AC-17 model with `max_value_bits` 10 and
/// `max_cases` 1 is `uncovered`, `not-generated`, with `enabled_at`
/// `{"initial_state": 0, "prefix": [A, A, A]}`, `A` the FR-181 identity of
/// `add` with the argument 100: three additions of 100 are the only prefix of
/// length 3 that reaches `value >= 300`.
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-46")]
#[test]
fn an_ungenerated_operation_names_its_enabling_state_by_initial_state_and_prefix() {
    let result = add_big_run(10, 1);
    let operations = result.operations.as_ref().expect("operation coverage");
    let entry = |name: &str| {
        serde_json::to_value(
            operations
                .iter()
                .find(|entry| entry.operation.name == name)
                .unwrap_or_else(|| panic!("{name} is declared")),
        )
        .expect("entries serialize")
    };
    let (big, add) = (entry("big"), entry("add"));
    let receiver = big["enabled_at"]["prefix"][0]["receiver"].clone();
    let a = json!({
        "type": "transition",
        "operation": add["operation"]["identity"],
        "receiver": receiver,
        "arguments": [{"type": "integer", "value": "100"}],
    });
    assert_eq!(
        big,
        json!({
            "operation": big["operation"],
            "status": "uncovered",
            "reason": "not-generated",
            "enabled_at": {"initial_state": 0, "prefix": [a, a, a]},
        })
    );
}

/// FSpec FR-190-AC-44: a work-limited coverage exploration writes `jam`
/// `{operation, status: "uncovered", reason: "undetermined", stopped_by}`,
/// `stopped_by` a `limit-reached` cause naming the limit, its value and its
/// setting (`max_states` 1, set by `explore.states`), and no `limit`, `value`
/// or `setting` member beside it.
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-44")]
#[test]
fn an_undetermined_operation_carries_stopped_by_alone() {
    let mut world = counter_run_world("Safe", "self.value <= 5");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(1)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the coverage limit leaves the run tested");
    let jam = serde_json::to_value(
        result
            .operations
            .as_ref()
            .expect("operation coverage")
            .iter()
            .find(|entry| entry.operation.name == "jam")
            .expect("jam is declared"),
    )
    .expect("entries serialize");
    assert_eq!(
        jam,
        json!({
            "operation": jam["operation"],
            "status": "uncovered",
            "reason": "undetermined",
            "stopped_by": {"type": "limit-reached", "limit": "max_states",
                "value": 1, "setting": "explore.states"},
        })
    );
}

/// FSpec FR-190-AC-43: in the AC-17 run with `max_value_bits` 8,
/// `provenance.value_bound_cuts.first` has `initial_state` 0, a `prefix` of
/// `add` identities and an `add` `transition`, from whose pre-state
/// `value + by` exceeds 255. One addition reaches at most 100 and cuts
/// nothing (100 + 100 <= 255), so the shortest prefix has two additions.
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-43")]
#[test]
fn the_first_value_bound_cut_names_its_prefix_and_application() {
    let result = add_big_run(8, 100);
    let cuts = &result.provenance.value_bound_cuts;
    assert!(cuts.count >= 1);
    let first = cuts.first.as_ref().expect("a counted cut has a first");
    assert_eq!(first.initial_state, 0);
    assert_eq!(first.prefix.len(), 2);
    let amount = |text: &str| {
        let value: Json = serde_json::from_str(text).expect("a canonical transition identity");
        assert_eq!(value["type"], "transition");
        assert!(value["operation"].as_str().unwrap().contains("/add\""));
        value["arguments"][0]["value"]
            .as_str()
            .expect("exact integer")
            .parse::<u64>()
            .expect("a bounded amount")
    };
    let before: u64 = first.prefix.iter().map(|text| amount(text)).sum();
    assert!(before + amount(&first.transition) > 255);
}

/// FSpec FR-190-AC-43: when the exploration limits stop the search for the
/// shortest cut after one state, a run whose sampled traces met a cut still
/// writes its record, `first` read from those traces.
#[trace("FSpec-TC-2004", "FSpec-FR-190-AC-43")]
#[test]
fn an_exploration_limit_still_writes_the_first_value_bound_cut() {
    let limits = ExplorationLimits::default()
        .with_max_states(1)
        .with_max_transitions(1);
    let result = add_big_run_within(8, 100, limits);
    let cuts = &result.provenance.value_bound_cuts;
    assert!(cuts.count >= 1);
    let first = cuts.first.as_ref().expect("a counted cut has a first");
    let amount = |text: &str| {
        let value: Json = serde_json::from_str(text).expect("a canonical transition identity");
        value["arguments"][0]["value"]
            .as_str()
            .expect("exact integer")
            .parse::<u64>()
            .expect("a bounded amount")
    };
    let before: u64 = first.prefix.iter().map(|text| amount(text)).sum();
    assert!(before + amount(&first.transition) > 255);
}

/// A division only Kernel checking admits in a function body: `quotient(0)`
/// has no value.
const QUOTIENT: &str =
    "function quotient using v(divisor: Integer): Integer pure { 2 div divisor }";

/// The counter model with an `inc` of `clauses`, its function bodies checked
/// in Kernel mode so a clause may call a function that has no value.
fn kernel_counter_world(clauses: &str) -> World {
    let document = counters_document(
        vec![operation("inc", &[], None, frame(&["value"], false, false))],
        false,
    );
    build_world_document_checked(
        document,
        &format!("{QUOTIENT}\n{clauses}"),
        "profile d = \"filament.value.integer-division.truncating/v1\";\n",
        false,
        false,
        CheckMode::Kernel,
    )
    .expect("Kernel records no nonzero obligation")
}

/// Run the clause `name` of `world` from `value` 0.
#[trace("FR-752-AC-24", "FR-752-AC-23")]
#[test]
fn source_model_input_rejects_a_changed_claim_and_keeps_intact_contract_evidence() {
    use fsl_eval::simulation::model::{ModelBasedTestInput, ModelCheckInput};
    let mut world = kernel_counter_world(
        "pre Ratio using v on M::Counter::inc { quotient(self.value) >= 0 }\n\
         post Inc using v on M::Counter::inc { self.value >= 0 }",
    );
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let mut input = ModelCheckInput::source(&world.package);
    let intact = input
        .state_clauses
        .iter()
        .find(|row| row.name == "Ratio")
        .unwrap()
        .clone();
    let other = input
        .state_clauses
        .iter()
        .find(|row| row.name == "Inc")
        .unwrap()
        .clone();
    assert_ne!(
        (&intact.identity, &intact.claim),
        (&other.identity, &other.claim)
    );
    let (context, operation) = intact.operation.as_ref().unwrap();
    let anchor = input
        .contract_operation(
            context,
            operation,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap()
        .unwrap()
        .0;
    let changed = input
        .state_clauses
        .iter_mut()
        .find(|row| row.name == "Ratio")
        .unwrap();
    changed.identity = other.identity;
    changed.claim = other.claim;
    assert!(
        input.reference_source_owner().is_some(),
        "reference authority alone leaves owned rows unchecked"
    );
    let mut request = ModelBasedTestRequest {
        clause: None,
        profile: sampler(),
        seed: 7,
        max_cases: 40,
        max_trace_length: Some(8),
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let refusal = fsl_eval::simulation::model::run_model_based_test(
        ModelBasedTestInput::Source(Box::new(input)),
        &request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .map_err(expect_model_request_refusal)
    .expect_err("the mixed claim refuses before the missing clause and subject");
    assert_eq!(
        (refusal.code, refusal.cause, refusal.member),
        ("invalid_model_binding", "malformed-declaration", "package")
    );
    request.clause = Some(intact.identity);
    request.subject = Some(ModelBasedTestSubject {
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![initial],
        universes: universe(&["c1"]),
    });
    let result = fsl_eval::simulation::model::run_model_based_test(
        ModelBasedTestInput::Source(Box::new(ModelCheckInput::source(&world.package))),
        &request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .expect("the intact original contract settles normally");
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let contract = result.trace_evidence.unwrap().contract.unwrap();
    assert_eq!(contract.claim, Some(intact.claim));
    assert_eq!(contract.operation_anchor, Some(anchor));
}

fn kernel_run(
    world: &mut World,
    identity: fn(&World) -> filament_exact::NodeKey,
) -> fsl_eval::simulation::model::ModelBasedTestResult {
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(world, vec![initial], &["c1"]);
    run_model_based_test(
        &system,
        &identity(world),
        &sampler(),
        7,
        40,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the native run settles")
}

fn ratio(world: &World) -> filament_exact::NodeKey {
    world
        .package
        .checked()
        .state_clause("Ratio")
        .expect("the checked clause")
        .identity()
        .clone()
}

/// FSpec FR-485 "Clause": an unbound postcondition undefined at an applied
/// step is refuted, its execution holding the post-state.
#[test]
fn an_undefined_postcondition_keeps_its_definedness_execution() {
    let mut world = kernel_counter_world(
        "pre CanInc using v on M::Counter::inc { self.value < 2 }\n\
         post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n\
         post Ratio using v on M::Counter::inc { quotient(1 - self.value) >= 0 }",
    );
    let result = kernel_run(&mut world, ratio);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let contract = result
        .trace_evidence
        .and_then(|evidence| evidence.contract)
        .expect("the contract evidence");
    assert_eq!(contract.pre_state["type"], "record");
    assert!(contract.post_state.is_some());
}

/// FSpec FR-485 "Clause": an undefined precondition is refuted, its execution
/// holding no result and no post-state.
#[test]
fn an_undefined_precondition_keeps_its_definedness_execution() {
    let mut world = kernel_counter_world(
        "pre Ratio using v on M::Counter::inc { quotient(self.value) >= 0 }\n\
         post Inc using v on M::Counter::inc { self.value >= 0 }",
    );
    let result = kernel_run(&mut world, ratio);
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let contract = result
        .trace_evidence
        .and_then(|evidence| evidence.contract)
        .expect("the contract evidence");
    assert_eq!(contract.pre_state["type"], "record");
    assert_eq!(contract.result, None);
    assert_eq!(contract.post_state, None);
}

/// FSpec FR-190-AC-31 (the evaluator's half): a value clause with no value
/// names the undefined expression's locus and reason.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-31")]
#[test]
fn an_undefined_value_clause_names_its_locus_and_reason() {
    let mut world =
        kernel_counter_world("predicate Recip using v (q: Int[0, 3]): Boolean { 6 div q >= 1 }");
    let result = kernel_run(&mut world, |world| {
        world
            .package
            .checker_record()
            .function_identity("Recip")
            .expect("the checked predicate")
            .clone()
    });
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    assert_eq!(
        result.retained,
        Some(fsl_eval::simulation::model::ModelBasedRetainedDisposition::UndefinedEvaluation)
    );
    // Case 0 is the refusal partition of `q`; case 1, `q` = 0, fails first.
    assert_eq!(result.counts.generated, 2);
    assert_eq!(result.counts.failing, 1);
    let Some(ModelBasedCounterexample::ValueAssignment(values)) = &result.counterexample else {
        panic!("a value assignment");
    };
    let [Value::Integer(q)] = values.as_slice() else {
        panic!("one integer: {values:?}");
    };
    assert_eq!(q, &filament_exact::Integer::from(0_i64));
    let undefined = result.undefined.expect("where and why");
    assert_eq!(undefined.locus.origin().role().to_string(), "expression");
    assert_eq!(
        undefined.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
}

/// FSpec FR-190-AC-32 (the evidence an FR-364 test trace adds to its steps):
/// FR-190-AC-6's run retains four `inc` steps from the first initial state,
/// whose `over` binding is the object `c1` the clause is false for, and no
/// terminal-stutter loop.
#[test]
fn a_state_clause_trace_names_its_initial_state_and_bound_object() {
    let mut world = counter_run_world("Low", "self.value <= 3");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let result = run_model_based_state_invariant(
        &system,
        "Low",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the failing invariant run and native shrink");
    let evidence = result
        .trace_evidence
        .as_ref()
        .expect("a retained trace carries its FR-364 evidence");
    assert_eq!(evidence.initial_state, 0);
    assert!(!evidence.terminal_stutter);
    let over = evidence
        .over
        .as_ref()
        .expect("an invariant is over its object");
    assert_eq!(over.object().as_str(), "c1");
    assert_eq!(
        result.retained,
        Some(fsl_eval::simulation::model::ModelBasedRetainedDisposition::InvariantViolated)
    );
}

fn infinite_trace_world(formula: &str) -> World {
    let clauses = format!(
        "{INC}\n{RESET}\n{JAM}\n\
         temporal Liveness using inf over (c: M::Counter) on origin {{ {formula} }}"
    );
    let mut document: Json = serde_json::from_slice(&counters_document(
        vec![
            operation("inc", &[], None, frame(&["value"], false, false)),
            operation("reset", &[], None, frame(&["value"], false, false)),
            operation("jam", &[], None, frame(&["value"], false, false)),
        ],
        false,
    ))
    .expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", 5);
    build_world_document_with_header(
        serde_json::to_vec(&document).expect("fixture serializes"),
        &clauses,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        false,
        false,
    )
    .expect("the infinite-trace fixture checks")
}

/// FSpec FR-190-AC-34: over AC-11's model, which is never terminal, the
/// infinite-trace liveness clause `eventually holds(value = 6)` settles
/// `tested` with no counterexample: every trace ends at a non-terminal state,
/// where the verdict is unknown, never false.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-34")]
#[test]
fn a_liveness_clause_is_never_refuted_by_a_trace_cut_at_a_non_terminal_state() {
    let mut world = infinite_trace_world("eventually holds(c.value >= 6)");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Liveness")
        .expect("the checked temporal clause");
    let result = run_model_based_test(
        &system,
        node.identity(),
        &sampler(),
        7,
        30,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the liveness clause is evaluated");
    assert_eq!(result.evidence, ModelBasedTestEvidence::Tested);
    assert!(result.counterexample.is_none());
    assert_eq!(result.counts.failing, 0);
}

/// FSpec FR-190-AC-33: over a state model with `value` in `Int[0, 2]`
/// (initial 0) and `inc` (enabled when `value < 2`), the infinite-trace
/// clause `eventually holds(value = 3)`, seed 7, `max_cases` 30 and
/// `max_trace_length` 8 settles `refuted`; the counterexample's steps are two
/// `inc` and its loop is the one terminal stutter, so the evidence carries
/// `terminal_stutter` and a trace of two steps.
#[test]
fn a_liveness_clause_false_at_a_terminal_state_is_the_terminal_stutter_lasso() {
    let clauses = "pre CanInc using v on M::Counter::inc { self.value < 2 }\n\
         post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n\
         temporal Liveness using inf over (c: M::Counter) on origin { eventually holds(c.value >= 3) }";
    let mut document: Json = serde_json::from_slice(&counters_document(
        vec![operation("inc", &[], None, frame(&["value"], false, false))],
        false,
    ))
    .expect("fixture JSON");
    let level = document["types"]
        .as_array_mut()
        .expect("types array")
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .expect("Level declaration");
    *level = bound_type("Level", 2);
    let mut world = build_world_document_with_header(
        serde_json::to_vec(&document).expect("fixture serializes"),
        clauses,
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        false,
        false,
    )
    .expect("the terminal fixture checks");
    let initial = world.start("s0", &[Obj("c1", 0, 0, None)]);
    let system = system(&world, vec![initial], &["c1"]);
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Liveness")
        .expect("the checked temporal clause");
    let result = run_model_based_test(
        &system,
        node.identity(),
        &sampler(),
        7,
        30,
        8,
        10_000,
        ExplorationLimits::default()
            .with_max_states(100)
            .with_max_transitions(1_000),
        &mut route::root(&route::bounds()),
    )
    .expect("the liveness clause is evaluated");
    assert_eq!(result.evidence, ModelBasedTestEvidence::Refuted);
    let ModelBasedCounterexample::Trace(trace) =
        result.counterexample.as_ref().expect("a refutation")
    else {
        panic!("a temporal failure retains a trace counterexample");
    };
    assert_eq!(trace.trace.steps.len(), 2);
    let evidence = result.trace_evidence.as_ref().expect("FR-364 evidence");
    assert!(evidence.terminal_stutter);
    assert_eq!(evidence.initial_state, 0);
}

/// The complete domain and reachability start from the same four states,
/// independent of a universe snapshot's field values.
#[trace(
    "FR-752-AC-22",
    "TC-3018",
    "FR-120-AC-37",
    "FR-752-AC-12",
    "FR-126-AC-26"
)]
#[test]
fn no_initial_states_enumerate_the_supplied_keys_and_finite_fields() {
    let mut document: Json = serde_json::from_slice(&counters_document(Vec::new(), false)).unwrap();
    let types = document["types"].as_array_mut().unwrap();
    *types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .unwrap() = bound_type("Level", 1);
    let counter = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .unwrap();
    counter["fields"]
        .as_array_mut()
        .unwrap()
        .retain(|field| field["name"] == "value");
    let world = build_world_document(
        serde_json::to_vec(&document).unwrap(),
        "invariant Safe using v on M::Counter at current { self.value >= 0 and self.value <= 1 }",
        false,
        false,
    )
    .unwrap();
    let ordinary = system(&world, Vec::new(), &["c1", "c2"]);
    assert!(
        ordinary
            .initial_states(&route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs")
            .is_empty(),
        "ordinary constructors retain an explicit empty initial list"
    );
    let system = ModelSystem::new_for_initial_domain(
        request(&world, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let states: Vec<_> = generated_states(system.generated_initial())
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .expect("the fixture native initial domain constructs");
    let values: Vec<_> = states
        .iter()
        .map(|state| {
            let state = state.state();
            assert_eq!(state.populations.len(), 1);
            assert_eq!(
                state.populations[&counters()]
                    .keys()
                    .map(|key| key.as_ref())
                    .collect::<Vec<_>>(),
                ["c1", "c2"]
            );
            (
                int_field(state, "c1", "value"),
                int_field(state, "c2", "value"),
            )
        })
        .collect();
    assert_eq!(
        values,
        [
            ("0".into(), "0".into()),
            ("0".into(), "1".into()),
            ("1".into(), "0".into()),
            ("1".into(), "1".into())
        ]
    );
    for budget in 0..=1 {
        let limited = ModelSystem::new_for_initial_domain(
            request(&world, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
            &mut route::root(&route::bounds()),
        )
        .unwrap();
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let mut roots = fsl_eval::simulation::SubjectSystem::initial_for_check(&limited, budget);
        for _ in 0..budget {
            assert!(
                fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx)
                    .unwrap()
                    .is_ok()
            );
        }
        assert!(
            matches!(fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx), Some(Err(fsl_eval::simulation::InitialStateRefusal::OverBudget(limit))) if limit == budget)
        );
        assert!(fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx).is_none());
        #[cfg(feature = "test-support")]
        assert_eq!(
            limited.generated_initial_count(),
            budget as u64,
            "the crossing recipe must not construct a model state"
        );
    }
    let symmetric = ModelSystem::new_for_initial_domain(
        request(&world, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let group = fsl_eval::simulation::SymmetryGroup {
        classes: vec![fsl_eval::simulation::SymmetryClass {
            population: counters(),
            keys: vec!["c1".into(), "c2".into()],
        }],
    };
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let mut roots =
        fsl_eval::simulation::SubjectSystem::initial_for_check_with_symmetry(&symmetric, 2, &group);
    let mut canonical = std::collections::BTreeSet::new();
    for _ in 0..3 {
        let state = fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx)
            .unwrap()
            .unwrap();
        let (state, _) = symmetric
            .canonical(&state, &group, &mut route::root(&route::bounds()))
            .unwrap()
            .unwrap();
        canonical.insert(
            symmetric
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &route::root(&route::bounds()),
                )
                .unwrap()
                .0,
        );
    }
    assert_eq!(canonical.len(), 2, "symmetry merges the middle two recipes");
    assert!(matches!(
        fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx),
        Some(Err(fsl_eval::simulation::InitialStateRefusal::OverBudget(
            2
        )))
    ));
    assert!(fsl_eval::simulation::InitialStream::next_with(&mut roots, &mut ctx).is_none());
    #[cfg(feature = "test-support")]
    assert_eq!(symmetric.generated_initial_count(), 3);
    let explored = explore(&system);
    assert_eq!(stats(&explored), (4, 0, 0));
    let mut keys: Vec<_> = states
        .iter()
        .map(|state| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &route::root(&route::bounds()),
                )
                .unwrap()
        })
        .collect();
    keys.sort_by(|left, right| left.0.cmp(&right.0));
    let weights: [filament_exact::Rational; 4] =
        std::array::from_fn(|_| crate::kernel::whole(filament_exact::Integer::from(1_i64)));
    let mut distinguishes_cycle = false;
    for seed in 7..10 {
        for trace in 0..3 {
            let draw = fsl_eval::simulation::weighted_choice(
                fsl_eval::simulation::ChoicePoint {
                    seed,
                    trace,
                    step: 0,
                    choice: 0,
                },
                &weights,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap();
            let sampled = sample_model(
                &system,
                10_000,
                &sampler(),
                seed,
                trace,
                8,
                &mut route::root(&route::bounds()),
            )
            .unwrap();
            assert_eq!(
                sampled.trace.initial, keys[draw].1,
                "the first initial state is the uniform domain draw at {seed}/{trace}"
            );
            distinguishes_cycle |= draw != usize::try_from(trace).unwrap() % keys.len();
        }
    }
    assert!(
        distinguishes_cycle,
        "the oracle must distinguish cycling from draws"
    );
    let first = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let repeated = run_model_based_state_invariant(
        &system,
        "Safe",
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(first.result, ModelBasedTestEvidence::Tested);
    assert_eq!(first.counts.generated, 100);
    assert_eq!(first.state_model, repeated.state_model);
    assert_eq!(first.assignment, repeated.assignment);
    assert_eq!(first.clause_node, repeated.clause_node);
    assert_eq!(first.retained, repeated.retained);
    assert_eq!(first.trace_evidence, repeated.trace_evidence);
    assert_eq!(first.undefined, repeated.undefined);
    assert_eq!(first.limits, repeated.limits);
    assert_eq!(first.clause, repeated.clause);
    assert_eq!(first.profile, repeated.profile);
    assert_eq!(first.seed, repeated.seed);
    assert_eq!(first.max_cases, repeated.max_cases);
    assert_eq!(first.max_trace_length, repeated.max_trace_length);
    assert_eq!(first.max_value_bits, repeated.max_value_bits);
    assert_eq!(first.counts, repeated.counts);
    assert_eq!(first.discarded_by, repeated.discarded_by);
    assert_eq!(first.checks, repeated.checks);
    assert_eq!(first.partitions, repeated.partitions);
    assert_eq!(first.partition_coverage, repeated.partition_coverage);
    assert!(first
        .provenance
        .cases
        .iter()
        .all(|case| case.assignment.is_none()));
    assert!(repeated
        .provenance
        .cases
        .iter()
        .all(|case| case.assignment.is_none()));
    assert_eq!(first.provenance, repeated.provenance);
    assert_eq!(first.operations, repeated.operations);
    assert_eq!(first.coverage, repeated.coverage);
    assert_eq!(first.result, repeated.result);
    assert_eq!(first.cause, repeated.cause);
    assert!(first.counterexample.is_none());
    assert!(repeated.counterexample.is_none());
    assert_eq!(first.evidence, repeated.evidence);

    // A two-state prefix of 2^10_000 states must neither recurse through
    // the fields nor materialize the remaining Cartesian product.
    let wide_keys: Vec<_> = (0..10_000).map(|index| format!("c{index:05}")).collect();
    let borrowed_keys: Vec<_> = wide_keys.iter().map(String::as_str).collect();
    let wide = ModelSystem::new_for_initial_domain(
        request(&world, Vec::new(), universe(&borrowed_keys), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let prefix: Vec<_> = {
        let bounds = route::bounds();
        let ctx = route::root(&bounds);
        let mut stream = wide.generated_initial();
        std::iter::from_fn(|| stream.pull(&ctx))
            .take(2)
            .collect::<Result<Vec<_>, _>>()
    }
    .expect("the fixture native initial prefix constructs");
    assert_eq!(prefix.len(), 2);
    for (index, state) in prefix.iter().enumerate() {
        let objects = &state.state().populations[&counters()];
        assert_eq!(objects.len(), wide_keys.len());
        for key in &wide_keys[..wide_keys.len() - 1] {
            assert_eq!(int_field(state.state(), key, "value"), "0");
        }
        assert_eq!(
            int_field(state.state(), wide_keys.last().unwrap(), "value"),
            index.to_string()
        );
    }
    let sampled = sample_model(
        &wide,
        10_000,
        &sampler(),
        7,
        0,
        0,
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let repeated = sample_model(
        &wide,
        10_000,
        &sampler(),
        7,
        0,
        0,
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert!(wide
        .traces_equal(
            &sampled,
            &repeated,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        )
        .expect("the original model request funds complete trace comparison"));
    assert!(sampled.trace.steps.is_empty());
    #[cfg(feature = "test-support")]
    let before = wide.generated_initial_count();
    let result = run_model_based_state_invariant(
        &wide,
        "Safe",
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 1,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(result.result, ModelBasedTestEvidence::Tested);
    assert_eq!(result.counts.passing, 1);
    assert!(result.checks.evaluated > 0);
    #[cfg(feature = "test-support")]
    assert_eq!(
        wide.generated_initial_count(),
        before,
        "no coverage closure is needed without operations"
    );
    let shrunk = fsl_eval::simulation::model::shrink_model_trace(
        &wide,
        &sampled,
        |_, _| true,
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(shrunk.trace.initial, sampled.trace.initial);
    assert_eq!(shrunk.trace.provenance.as_ref().unwrap().seed, 7);
    let other = sample_model(
        &wide,
        10_000,
        &sampler(),
        8,
        0,
        0,
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_ne!(other.trace.initial, sampled.trace.initial);
    let mut tampered = sampled.clone();
    tampered.trace.initial = other.trace.initial;
    assert!(matches!(
        fsl_eval::simulation::model::shrink_model_trace(
            &wide,
            &tampered,
            |_, _| true,
            &mut route::root(&route::bounds())
        ),
        Err(fsl_eval::simulation::model::ModelShrinkError::Replay(
            fsl_eval::simulation::ReplayError::UnknownInitial { .. }
        ))
    ));
    let mut tampered = sampled;
    tampered.trace.provenance.as_mut().unwrap().seed = 8;
    assert!(matches!(
        fsl_eval::simulation::model::shrink_model_trace(
            &wide,
            &tampered,
            |_, _| true,
            &mut route::root(&route::bounds())
        ),
        Err(fsl_eval::simulation::model::ModelShrinkError::Replay(
            fsl_eval::simulation::ReplayError::UnknownInitial { .. }
        ))
    ));
}

#[trace("TC-3018", "FR-120-AC-38", "FR-752-AC-12")]
#[test]
fn no_initial_subject_requires_a_population_bound_before_generation() {
    let world = counter_run_world("Safe", "self.value <= 5");
    let request = ModelBasedTestRequest {
        clause: Some(
            world
                .package
                .checked()
                .state_clause("Safe")
                .unwrap()
                .identity()
                .clone(),
        ),
        profile: sampler(),
        seed: 7,
        max_cases: 100,
        max_trace_length: Some(8),
        max_steps: 8,
        max_value_bits: None,
        subject: Some(ModelBasedTestSubject {
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        }),
        expansion: ExpansionLimits {
            max_candidates: 1_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let refusal = fsl_eval::simulation::model::run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &request,
        &NativeAdmission,
        &mut route::root(&route::bounds()),
    )
    .map_err(expect_model_request_refusal)
    .expect_err("an unbounded population cannot generate any case");
    assert_eq!(
        (refusal.member, refusal.code, refusal.cause),
        ("subject", "requires_bound", "requires-bound")
    );
    let details = refusal
        .details
        .expect("the original requires-bound roots survive the entry");
    let domains = details.domains.expect("one unbounded population");
    let roots: Vec<_> = domains.iter().collect();
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0].1, fsl_foundation::bound::DomainKind::Population);
    assert!(
        matches!(
            roots[0].0,
            filament_semantic_value::bound::DomainKey::Population { ordinal: 0, .. }
        ),
        "{roots:?}"
    );
}

#[trace("FR-752-AC-22", "FR-126-AC-26")]
#[test]
fn no_initial_operation_coverage_admits_roots_before_materialization() {
    let document = no_initial_two_cell_document();
    let world = build_world_document(serde_json::to_vec(&document).unwrap(),
        "pre Disabled using v on M::Counter::inc { self.value < 0 }\ninvariant Safe using v on M::Counter at current { self.value >= 0 }",
        false, false).unwrap();
    for budget in [0, 1, 3, 4] {
        let system = ModelSystem::new_for_initial_domain(
            request(&world, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
            &mut route::root(&route::bounds()),
        )
        .unwrap();
        let result = run_model_based_state_invariant(
            &system,
            "Safe",
            &sampler(),
            7,
            1,
            8,
            10_000,
            ExplorationLimits {
                max_states: budget,
                ..ExplorationLimits::default()
            },
            &mut route::root(&route::bounds()),
        )
        .unwrap();
        assert_eq!(result.result, ModelBasedTestEvidence::Tested);
        let operations = result.operations.unwrap();
        assert_eq!(operations.len(), 1);
        match &operations[0].status {
            ModelOperationCoverageStatus::NotCovered {
                reason: ModelOperationCoverageReason::Undetermined { stopped_by },
            } if budget < 4 => {
                assert_eq!(
                    *stopped_by,
                    fsl_eval::simulation::model::ModelOperationCoverageLimit::States
                        .stopped_by(budget as u128)
                );
            }
            ModelOperationCoverageStatus::NotCovered {
                reason: ModelOperationCoverageReason::Unreachable,
            } if budget == 4 => {}
            other => panic!("unexpected coverage at {budget}: {other:?}"),
        }
        #[cfg(feature = "test-support")]
        assert_eq!(system.generated_initial_count(), budget as u64);
    }
    let failing = build_world_document(serde_json::to_vec(&document).unwrap(),
        "pre Disabled using v on M::Counter::inc { self.value < 0 }\ninvariant Holding using v on M::Counter at current { self.value >= 0 }\ninvariant Unsafe using v on M::Counter at current { self.value < 0 }", false, false).unwrap();
    let system = ModelSystem::new_for_initial_domain(
        request(&failing, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let result = run_model_based_state_invariant(
        &system,
        "Unsafe",
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 1,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(result.result, ModelBasedTestEvidence::Incomplete);
    assert_eq!(
        result.cause,
        Some(ModelBasedTestCause::InitialStateLimit { value: 1 })
    );
    assert!(result.counterexample.is_none());
    assert_eq!(
        result.coverage.as_ref().unwrap().status,
        ModelOperationCoverageSummaryStatus::Partial
    );
    let operations = result.operations.unwrap();
    assert_eq!(operations.len(), 1);
    assert_eq!(
        operations[0].status,
        ModelOperationCoverageStatus::NotCovered {
            reason: ModelOperationCoverageReason::Undetermined {
                stopped_by: fsl_eval::simulation::model::ModelOperationCoverageLimit::States
                    .stopped_by(1),
            },
        }
    );
    let holding = run_model_based_state_invariant(
        &system,
        "Holding",
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 1,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(
        holding.result,
        ModelBasedTestEvidence::Tested,
        "an unrelated false invariant cannot replace the selected native oracle"
    );
    // The complete root closure supplies the real canonical ordinal; the
    // verdict does not claim an authored observation for the generated value.
    let refuted = run_model_based_state_invariant(
        &system,
        "Unsafe",
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 4,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(refuted.result, ModelBasedTestEvidence::Refuted);
    let evidence = refuted.trace_evidence.as_ref().unwrap();
    let ModelBasedCounterexample::Trace(counterexample) = refuted.counterexample.as_ref().unwrap()
    else {
        panic!("a state invariant retains its replayed trace");
    };
    assert!(
        counterexample.trace.findings.is_empty(),
        "no authored anchor is invented"
    );
    let roots: Vec<_> = generated_states(system.generated_initial())
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .expect("the fixture native initial domain constructs");
    assert!(roots.iter().all(|state| state.anchor().is_none()));
    let mut keys: Vec<_> = roots
        .iter()
        .map(|state| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &route::root(&route::bounds()),
                )
                .unwrap()
                .1
        })
        .collect();
    keys.sort_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    assert_eq!(
        evidence.initial_state,
        keys.iter()
            .position(|key| key == &counterexample.trace.initial)
            .unwrap()
    );
    let shrunk = fsl_eval::simulation::model::shrink_model_trace(
        &system,
        counterexample,
        |candidate, _| candidate.trace.initial == counterexample.trace.initial,
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(shrunk.trace.initial, counterexample.trace.initial);
    assert_eq!(shrunk.trace.provenance, counterexample.trace.provenance);
    let required = system
        .invariant_findings_at(&roots[0], &mut route::root(&route::bounds()))
        .unwrap_err();
    let code = required.catalog_code();
    assert_eq!(code.code(), "invalid_runtime_input");
    assert_eq!(code.cause(), "missing-required-artifact");
}

fn no_initial_two_cell_document() -> Json {
    let mut document: Json = serde_json::from_slice(&counters_document(
        vec![operation("inc", &[], None, frame(&["value"], false, false))],
        false,
    ))
    .unwrap();
    let types = document["types"].as_array_mut().unwrap();
    *types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .unwrap() = bound_type("Level", 1);
    types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .unwrap()["fields"]
        .as_array_mut()
        .unwrap()
        .retain(|field| field["name"] == "value");
    document
}

#[trace("FR-752-AC-22")]
#[test]
fn no_initial_native_invariant_guard_runs_after_the_refusal_prefix() {
    let document = no_initial_two_cell_document();
    let failing = build_world_document(serde_json::to_vec(&document).unwrap(),
        "pre Disabled using v on M::Counter::inc { self.value < 0 }\ninvariant Holding using v on M::Counter at current { self.value >= 0 }\ninvariant Unsafe using v on M::Counter at current { self.value < 0 }", false, false).unwrap();
    let system = ModelSystem::new_for_initial_domain(
        request(&failing, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let disabled = failing
        .package
        .checked()
        .state_clause("Disabled")
        .unwrap()
        .identity();
    let discarded = run_model_based_test(
        &system,
        disabled,
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 4,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(discarded.result, ModelBasedTestEvidence::Inconclusive);
    assert_eq!(discarded.counts.discarded, 1);
    assert_eq!(
        discarded.discarded_by[&ModelBasedTestDiscardReason::DomainRefusal].count,
        1,
        "the first partition is a domain refusal: {discarded:#?}"
    );
    assert_eq!(
        discarded
            .checks
            .skipped
            .get(&ModelBasedTestDiscardReason::InvariantFalse)
            .copied()
            .unwrap_or(0),
        0
    );

    // Include the deterministic partition prefix and real sampled traces.
    let discarded = run_model_based_test(
        &system,
        disabled,
        &sampler(),
        7,
        100,
        8,
        10_000,
        ExplorationLimits {
            max_states: 4,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(discarded.result, ModelBasedTestEvidence::Inconclusive);
    assert_eq!(discarded.counts.generated, 100);
    assert_eq!(discarded.counts.discarded, 100);
    assert!(
        discarded
            .checks
            .skipped
            .get(&ModelBasedTestDiscardReason::InvariantFalse)
            .copied()
            .unwrap_or(0)
            > 0,
        "valid traces must exercise the invariant guard after refusal partitions: {discarded:#?}"
    );
}

#[trace("FR-752-AC-22")]
#[test]
fn no_initial_native_invariant_undefined_retains_its_undetermined_outcome() {
    let document = no_initial_two_cell_document();
    let uncertain = build_world_document_checked(serde_json::to_vec(&document).unwrap(),
        &format!("{QUOTIENT}\npre Disabled using v on M::Counter::inc {{ self.value < 0 }}\ninvariant Uncertain using v on M::Counter at current {{ quotient(0) > 0 }}"),
        "profile d = \"filament.value.integer-division.truncating/v1\";\n", false, false, CheckMode::Kernel).unwrap();
    let system = ModelSystem::new_for_initial_domain(
        request(&uncertain, Vec::new(), universe(&["c1", "c2"]), 1_000_000),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    let refusal = run_model_based_state_invariant(
        &system,
        "Uncertain",
        &sampler(),
        7,
        1,
        8,
        10_000,
        ExplorationLimits {
            max_states: 4,
            ..ExplorationLimits::default()
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap_err();
    assert!(
        matches!(refusal, ModelBasedTestError::InvariantUndetermined { clause } if clause == "Uncertain"),
        "an undefined predicate is not a false verdict or an anchor refusal"
    );
}
