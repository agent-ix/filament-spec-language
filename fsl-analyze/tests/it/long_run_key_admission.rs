// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual raw/full identity admission and producer expansion use one caller scope.

use crate::long_run_certificate::{availability, produce};
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{
    admit_expected_reward_subject, admit_expected_reward_subject_with_identity, claim_binding,
    claim_identity,
};
use fsl_analyze::exact_probabilistic::{
    build_product_with_key_budget, BudgetedProductError, ProbBuild,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::{BackendId, RequestIndex, Setting};
use fsl_replay::{
    IncompleteCause, ModelCheckLimit, OutcomeItem, ProbabilityDocumentError,
    ProbabilityKeyAdmission, TerminalRecord,
};
use ix_trace_rs::trace;

fn growth_model() -> Model {
    let package = "test/long-run-growth";
    Model{package,object:"Server",population:"servers",key:"s",integers:vec![("Level",0,99)],fields:vec![("level",format!("ix://{package}/Level"))],operations:vec![Operation{name:"grow",parameters:vec![],modifies:vec!["level"],deletes:false}],body:"pre Live using v on M::Server::grow { self.level = 0 }\npost Grown using v on M::Server::grow { self.level = 99 }\nterminal Done using v on M when { self.level = 99 };\nworkload Steady on M { weight Server::grow = 1; }\nprobabilistic Growth using inf on M over (s: M::Server) under Steady on origin { long_run_fraction holds(s.level = 99) >= rational(1,2) }".to_owned(),initial:serde_json::json!({"level":{"integer":"0"}})}
}

fn growth() -> World {
    World::new(&growth_model())
}
fn undecided_model() -> Model {
    let mut model = growth_model();
    model.body=model.body.replace("post Grown using v on M::Server::grow { self.level = 99 }","post Grown using vc on M::Server::grow { self.level = 99 or (self.level = 10 and undefined_remainder(self.level - 10) = 0) }");
    model.body.push_str(
        "\nfunction undefined_remainder using vc(x: Integer): Integer pure { 1 mod x }\n",
    );
    model
}
fn undecided_candidate() -> World {
    World::new_with_mode(
        &undecided_model(),
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}
fn reward_model(mut model: Model) -> Model {
    model.body = model.body.replace(
        "long_run_fraction holds(s.level = 99) >= rational(1,2)",
        "expected accumulate cost until holds(s.level = 99) >= 3",
    );
    model.body.push_str("\nreward cost on Server::grow = 3;\n");
    model
}

#[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
#[test]
fn reward_admission_preserves_the_identity_limit_separate_from_document_limits() {
    let world = World::new(&reward_model(growth_model()));
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let root = TestRoot::new();
    let item = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
    admit_expected_reward_subject(
        &system,
        world.claim("Growth"),
        limits(),
        &Cancel::new(),
        &item,
    )
    .unwrap();
    let error = admit_expected_reward_subject_with_identity(
        &system,
        world.claim("Growth"),
        limits(),
        &Cancel::new(),
        &item,
        IdentityLimits { input_bytes: 0 },
    )
    .unwrap_err();
    let ProbabilityDocumentError::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
        exceeded,
    )) = error
    else {
        panic!("reward admission must retain the owner identity cause: {error:?}")
    };
    assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
    assert_eq!(exceeded.configured_bound(), 0);
    assert!(exceeded.actual() > 0);
}

#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn identity_bytes_keep_their_actual_setting_and_wire_limit() {
    let world = availability();
    let bytes = produce(&world, "Lower");
    let subject = world.checker();
    let item = claim_identity(world.claim("Lower")).unwrap();
    let root = TestRoot::new();
    let error = subject
        .check_long_run_with_identity(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            limits(),
            IdentityLimits { input_bytes: 0 },
            &mut root.exec(),
        )
        .unwrap_err();
    let ProbabilityDocumentError::KeyEncoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(
        exceeded,
    )) = error
    else {
        panic!("expected identity-input refusal, got {error:?}")
    };
    assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
    assert_eq!(exceeded.configured_bound(), 0);
    assert!(exceeded.actual() > 0);
    let record = TerminalRecord::incomplete(
        RequestIndex::new(0),
        BackendId::new("en-5"),
        IncompleteCause::LimitReached {
            limit: ModelCheckLimit::IdentityInputBytes,
            value: 0,
            required: None,
        },
    );
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let wire = OutcomeItem::wire_from_terminal_using(&record, &mut output_owner).unwrap();
    assert_eq!(
        wire["cause"],
        serde_json::json!({"kind":"limit-reached","limit":"input_bytes","setting":"identity.input_bytes","value":0})
    );
    assert!(wire.get("truth").is_none());
}

#[trace("TC-636", "FR-201-AC-22", "FR-282-AC-17")]
#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn producer_bounds_larger_candidate_keys_after_a_small_initial_key() {
    for world in [growth(), World::new(&reward_model(growth_model()))] {
        let system = ModelSystem::new(
            world.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        let initial = system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")
            .pop()
            .unwrap();
        let initial_bytes = system
            .state_key(
                &initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::route::TestRoot::new().exec(),
            )
            .unwrap()
            .0
            .len() as u64;
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut exec, &mut storage, limits().storage_bytes);
        let result = build_product_with_key_budget(
            world.request("Growth", fsl_replay::ModelCheckLimits::default()),
            IdentityLimits {
                input_bytes: initial_bytes,
            },
            &mut admission,
            &cancel,
            &mut exec,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        let Err(BudgetedProductError::Key(error)) = result else {
            panic!("growing candidate must stop at the owner ceiling: {result:?}")
        };
        let ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded),
        ) = admission.refusal(error)
        else {
            panic!("expected typed identity byte exhaustion")
        };
        assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
        assert_eq!(exceeded.configured_bound(), initial_bytes);
        assert!(exceeded.actual() > u128::from(initial_bytes));
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(&mut exec, &mut storage, limits().storage_bytes);
        let control = build_product_with_key_budget(
            world.request("Growth", fsl_replay::ModelCheckLimits::default()),
            IdentityLimits::default(),
            &mut admission,
            &cancel,
            &mut exec,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
        .unwrap();
        let ProbBuild::Built(product) = control else {
            panic!("positive control must build")
        };
        assert_eq!(product.states.len(), 2);
    }
}

#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn caller_storage_remains_cumulative_across_raw_keys() {
    let world = availability();
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .pop()
        .unwrap();
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let mut first_storage = 0;
    {
        let mut admission =
            ProbabilityKeyAdmission::new(&mut exec, &mut first_storage, limits().storage_bytes);
        system
            .state_key_bytes_with_budget(
                &initial,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
    }
    assert!(first_storage > 0);
    let mut storage = 0;
    let bound = first_storage * 2 - 1;
    {
        let mut admission = ProbabilityKeyAdmission::new(&mut exec, &mut storage, bound);
        system
            .state_key_bytes_with_budget(
                &initial,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
    }
    let mut admission = ProbabilityKeyAdmission::new(&mut exec, &mut storage, bound);
    let error = system
        .state_key_bytes_with_budget(&initial, IdentityLimits::default(), &mut admission, &cancel)
        .unwrap_err();
    let error = admission.refusal(error);
    assert!(
        matches!(error,ProbabilityDocumentError::Limit{limit:fsl_replay::ProbabilityDocumentLimit::StorageBytes,bound:actual_bound,..}if actual_bound==bound)
    );
}

#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn model_representation_bits_are_distinct_from_probability_value_bits() {
    let world = growth();
    let bytes = produce(&world, "Growth");
    let subject = world.checker();
    let item = claim_identity(world.claim("Growth")).unwrap();
    let mut ceiling = limits();
    ceiling.scalar_bits = 2;
    let root = TestRoot::new();
    let control = subject
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            ceiling,
            &mut root.exec(),
        )
        .unwrap();
    assert!(matches!(control,fsl_replay::ExactProbabilityCertificateCheck::Accepted(_)),"model integer 99 needs seven representation bits while all probabilities and the threshold fit two");
    let narrow = TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 6,
            ..crate::route::value_limits()
        },
        &Cancel::new(),
    );
    let result = subject.check_document(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        ceiling,
        &mut narrow.exec(),
    );
    assert!(
        matches!(result,Err(ProbabilityDocumentError::Stopped(ref record)) if record.cause == StopCause::ValueLimit && record.setting == Some("value.integer_bits"))
    );
}

#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn full_product_parse_staging_and_output_share_the_raw_key_storage_scope() {
    let world = availability();
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .pop()
        .unwrap();
    let binding = claim_binding(&system, world.claim("Lower")).unwrap();
    let reference = binding.as_ref().map(|b| &b.reference);
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let encode = |bound: u64,
                  storage: &mut u64|
     -> Result<fsl_replay::ProbabilityProductKey, ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(&mut exec, storage, bound);
        let raw = system
            .state_key_bytes_with_budget(
                &initial,
                IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .map_err(|error| admission.refusal(error))?;
        fsl_replay::model_product_key_with_budget(
            reference,
            &raw,
            IdentityLimits::default(),
            &mut admission,
            &mut exec,
        )
        .map_err(|error| admission.refusal(error))
    };
    let mut measured = 0;
    let key = encode(limits().storage_bytes, &mut measured).unwrap();
    assert!(measured > 0);
    let raw = system
        .state_key(
            &initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
        )
        .unwrap()
        .0;
    let expected = fsl_replay::model_state_product_key(reference, &raw).unwrap();
    assert_eq!(key, expected);
    let mut exact = 0;
    assert_eq!(encode(measured, &mut exact).unwrap(), expected);
    assert_eq!(exact, measured);
    let mut short = 0;
    assert!(
        matches!(encode(measured-1,&mut short),Err(ProbabilityDocumentError::Limit{limit:fsl_replay::ProbabilityDocumentLimit::StorageBytes,bound,..})if bound==measured-1)
    );
    assert!(
        short < measured,
        "the denied reservation must not be performed"
    );
}
