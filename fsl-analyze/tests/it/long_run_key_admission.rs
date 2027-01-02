// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual raw/full identity admission and producer expansion use one caller scope.

use crate::long_run_certificate::{availability, produce};
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, PhysicalStop, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_analyze::analyze::{
    admit_expected_reward_subject, admit_expected_reward_subject_with_identity, claim_identity,
};
use fsl_analyze::exact_probabilistic::{
    build_product_with_key_budget, BudgetedProductError, ItemBounds, ProbBuild,
};
use fsl_eval::simulation::model::{ModelKeyError, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::stop_record::StopCause;
use fsl_foundation::{BackendId, RequestIndex, Setting};
use fsl_replay::{
    IncompleteCause, ModelCheckLimit, OutcomeItem, ProbabilityDocumentError, TerminalRecord,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureNumberExt};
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

/// Both equiprobable draws delete the coin. Ties retain the first canonical
/// draw with its own mass, even when the post-state bytes coincide.
#[trace("TC-641", "FR-196-AC-5", "FR-196-AC-13")]
#[test]
fn admitted_undefined_tie_keeps_the_first_draw_and_its_mass() {
    const CLAIM: &str = "probabilistic Tied using ev on M over (c: M::Coin) under Even on origin \
         { probability >= 0.5 [ always[0,3] holds(c.v = 0) ] }";
    let mut model = crate::prob_world::coin(CLAIM);
    model.body = model.body.replace("= b }", "= 0 * b }");
    let world = World::new(&model);
    let cancel = Cancel::new();
    let request = world.request("Tied", fsl_replay::ModelCheckLimits::default());
    let bounds = ItemBounds::new(&request.limits, &cancel);
    let item = bounds.exec();
    let result = build_product_with_key_budget(
        request,
        IdentityLimits::default(),
        &item,
        &cancel,
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("the first drop reaches the undefined read");
    let ProbBuild::Undefined(path) = result else {
        panic!("absent coin has no field value");
    };
    let [step] = path.steps.as_slice() else {
        panic!("the first draw alone is the prefix");
    };
    let draw = step.draw.as_ref().expect("retained first draw");
    assert_eq!(draw.len(), 1);
    let filament_exact::Value::Integer(first) = &draw[0] else {
        panic!("the retained draw is the integer bit");
    };
    assert_eq!(first.fixture_to_string(), "0");
    assert_eq!(
        path.probability.as_ref(),
        &fsl_replay_base::test_support::prelude::fixture_rational(1, 2)
    );
    assert_eq!(step.probability, path.probability);
    assert_eq!(path.position, 1);
    assert_ne!(step.target.model, path.initial_key.model);
    let mut expected = path.initial_key.as_ref().clone();
    expected.model = step.target.model.clone();
    assert!(expected
        .monitor
        .is_some_and(|monitor| !monitor.is_decided()));
    assert!(expected.pending.is_none());
    assert_eq!(path.binding, expected.binding);
    assert_eq!(*path.key, expected);
    assert_eq!(step.target, path.key);
    assert!(step.resolved.is_none());
    assert_eq!(
        path.state_key,
        fsl_eval::simulation::StateKey::from_canonical_bytes(expected.model)
    );
}

/// Identity refusal and cancellation precede the undefined read. Neither
/// condition can fall back to the unqualified builder to manufacture a path.
#[trace("FR-196-AC-5", "FR-203-AC-13", "FR-201-AC-30")]
#[test]
fn admitted_undefined_respects_the_first_identity_denial_and_cancellation() {
    use filament_exact::CancelCause;
    use fsl_analyze::exact_probabilistic::{ProductRefusal, ProductStop};

    let world = undecided_candidate();
    let build = |cancel: &Cancel| {
        let request = world.request("Growth", fsl_replay::ModelCheckLimits::default());
        let bounds = ItemBounds::new(&request.limits, cancel);
        let item = bounds.exec();
        build_product_with_key_budget(
            request,
            IdentityLimits { input_bytes: 0 },
            &item,
            cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        )
    };
    let Err(BudgetedProductError::Key(denied)) = build(&Cancel::new()) else {
        panic!("the initial key must be denied before successor evaluation");
    };
    assert!(matches!(*denied, ModelKeyError::Encoding(
        fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded)
    ) if exceeded.setting() == Setting::IdentityInputBytes && exceeded.configured_bound() == 0));

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    assert!(matches!(
        build(&cancel),
        Err(BudgetedProductError::Product(ProductRefusal::Stopped(
            ProductStop::Cancelled(CancelCause::Deadline)
        )))
    ));
}

/// FR-196-AC-5: a contract fault past the deciding position keeps the
/// original control. The earlier prefix must not consume a second search.
#[trace("FR-196-AC-5", "FR-196-AC-13", "FR-196-AC-21", "FR-203-AC-33")]
#[test]
fn admitted_undefined_after_a_decided_prefix_keeps_the_selected_steps() {
    let mut model = growth_model();
    model.key = concat!(
        "server_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
        "_abcdefghijklmnopqrstuvwxyz_abcdefghijklmnopqrstuvwxyz",
    );
    model.body = "pre Live using v on M::Server::grow { self.level < 65 }\n\
        function remainder using vc(x: Integer): Integer pure { 1 mod x }\n\
        post Grown using vc on M::Server::grow { self.level = pre(self.level) + 1 \
            and remainder(65 - self.level) >= 0 }\n\
        probabilistic Late using ev on M over (s: M::Server) under every scheduler on origin \
            { probability >= 0.5 [ eventually[0,65] holds(s.level = 1) ] }"
        .to_owned();
    let world = World::new_with_mode(&model, filament_semantic_value::checking::CheckMode::Kernel);
    let build = |bytes| {
        let cancel = Cancel::new();
        let mut request = world.request("Late", fsl_replay::ModelCheckLimits::default());
        request.limits.document.storage_bytes = bytes;
        let bounds = ItemBounds::new(&request.limits, &cancel);
        let item = bounds.exec();
        let result = build_product_with_key_budget(
            request,
            IdentityLimits::default(),
            &item,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        (result, item.storage().clone())
    };
    let (built, storage) = build(crate::route::STORAGE_BYTES);
    let peak = storage.peak_live();
    let built = built.expect("a late contract failure retains its original path");
    let ProbBuild::Undefined(path) = built else {
        panic!("expected a contract failure beyond the decided root");
    };
    assert_eq!(path.position, 64);
    assert_eq!(path.steps.len(), 64);
    assert_eq!(path.steps.last().unwrap().target, path.key);
    assert_eq!(
        path.state_key,
        fsl_eval::simulation::StateKey::from_canonical_bytes(path.key.model.clone())
    );
    assert_eq!(path.initial, 0);
    let mut previous = path.initial_key.as_ref();
    let decided = path.steps[0].target.monitor;
    assert!(decided.is_some_and(|monitor| monitor.is_decided()));
    let binding_bytes = |binding: &fsl_eval::model_subject::ModelInstance| {
        assert_eq!(binding.key, model.key);
        binding.key.len() + binding.population.package.len() + binding.population.node.len()
    };
    let key_bytes = |key: &fsl_analyze::exact_probabilistic::ProbKey| {
        std::mem::size_of_val(key) + key.model.len() + binding_bytes(key.binding.as_ref().unwrap())
    };
    let mut retained = std::mem::size_of_val(path.as_ref())
        + key_bytes(&path.initial_key)
        + key_bytes(&path.key)
        + binding_bytes(path.binding.as_ref().unwrap())
        + path.state_key.byte_len();
    let mut swept_keys = 0_usize;
    for step in &path.steps {
        let source = step.choice_source.as_deref().expect("scheduler source");
        assert_eq!(source, previous);
        assert_ne!(step.target.model, previous.model);
        assert_eq!(step.target.monitor, decided);
        assert_eq!(step.target.binding, path.binding);
        assert!(step.target.pending.is_none());
        assert!(step.resolved.is_none());
        retained += std::mem::size_of_val(step) + key_bytes(source) + key_bytes(&step.target);
        swept_keys += std::mem::size_of::<Vec<u8>>() + step.target.model.len();
        previous = &step.target;
    }
    let build_floor = u64::try_from(retained + swept_keys).unwrap();
    assert!(
        peak >= build_floor,
        "peak {peak} must cover the path and sweep keys ({build_floor} bytes)"
    );
    assert!(matches!(build(peak).0, Ok(ProbBuild::Undefined(_))));
    let bound = peak - 1;
    let (denied, _) = build(bound);
    use fsl_analyze::exact_probabilistic::{ProductRefusal, ProductStop};
    assert!(matches!(
        denied,
        Err(BudgetedProductError::Product(ProductRefusal::Stopped(ProductStop::Record(record))))
            if record.cause == StopCause::StorageLimit && record.bound == Some(bound)
    ));
    assert!(path.steps.iter().all(|step| step
        .action
        .as_ref()
        .is_some_and(|op| op.operation.contains("Server/grow"))));
    let live = storage.live();
    assert!(live >= u64::try_from(retained).unwrap());
    let shared = path.clone();
    drop(path);
    assert_eq!(storage.live(), live, "the last owner still holds the lease");
    drop(shared);
    assert_eq!(storage.live(), 0, "dropping the path releases its storage");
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
    let error = subject
        .check_long_run_with_identity(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            limits(),
            IdentityLimits { input_bytes: 0 },
            &Cancel::new(),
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
        IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::IdentityInputBytes.stop_record(0, None)),
        },
    );
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let wire = OutcomeItem::wire_from_terminal_using(
        &record,
        &mut output_owner,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
    .unwrap();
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
        let mut request = world.request("Growth", fsl_replay::ModelCheckLimits::default());
        request.limits.document.storage_bytes = limits().storage_bytes;
        let bounds = ItemBounds::new(&request.limits, &cancel);
        let exec = bounds.exec();
        let result = build_product_with_key_budget(
            request,
            IdentityLimits {
                input_bytes: initial_bytes,
            },
            &exec,
            &cancel,
            crate::prob_world::native_operations::NativeProbabilityOperations,
        );
        let Err(BudgetedProductError::Key(error)) = result else {
            panic!("growing candidate must stop at the owner ceiling: {result:?}")
        };
        let ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded)) =
            *error
        else {
            panic!("expected typed identity byte exhaustion")
        };
        assert_eq!(exceeded.setting(), Setting::IdentityInputBytes);
        assert_eq!(exceeded.configured_bound(), initial_bytes);
        assert!(exceeded.actual() > u128::from(initial_bytes));
        let mut request = world.request("Growth", fsl_replay::ModelCheckLimits::default());
        request.limits.document.storage_bytes = limits().storage_bytes;
        let control_exec = bounds.exec();
        let control = build_product_with_key_budget(
            request,
            IdentityLimits::default(),
            &control_exec,
            &cancel,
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
fn caller_storage_remains_live_across_raw_key_operations() {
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
    let bound = limits().storage_bytes;
    let mut offered = fsl_replay::ExactProbLimits::default();
    offered.document.storage_bytes = bound;
    let bounds = ItemBounds::new(&offered, &Cancel::new());
    let item = bounds.exec();
    let exec = item.ctx();
    let raw = system
        .state_key_bytes_with_budget(&initial, IdentityLimits::default(), &exec)
        .expect("the first raw key fits");
    assert_eq!(
        item.storage().live(),
        0,
        "the encoding released its buffers"
    );
    let held = item
        .storage()
        .reserve(bound)
        .expect("the original owner is fully occupied");
    let error = system
        .state_key_bytes_with_budget(&initial, IdentityLimits::default(), &exec)
        .unwrap_err();
    assert!(matches!(error, ModelKeyError::Stopped(record)
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                && record.bound == Some(bound)));
    assert_eq!(
        item.storage().live(),
        bound,
        "a denied allocation is not retained"
    );
    drop(held);
    assert_eq!(
        system
            .state_key_bytes_with_budget(&initial, IdentityLimits::default(), &exec)
            .unwrap(),
        raw,
        "releasing the occupied bytes permits the same raw key"
    );
}

#[trace("TC-1401", "FR-201-AC-30")]
#[test]
fn model_representation_bits_are_distinct_from_probability_value_bits() {
    use fsl_replay_certificate_check::probability_certificate::{
        ProbabilityBounds, ProbabilityCheck,
    };

    let world = growth();
    let bytes = produce(&world, "Growth");
    let subject = world.checker();
    let item = claim_identity(world.claim("Growth")).unwrap();
    let mut ceiling = limits();
    ceiling.scalar_bits = 2;
    let cancel = Cancel::new();
    let broad_bounds = ProbabilityBounds::new(&limits(), &cancel);
    let broad_check = ProbabilityCheck::start(&broad_bounds);
    let control = subject
        .check_document_as_with_work_scope(
            world.package.checked().probabilistic_model().claims(),
            &item,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            ceiling,
            &cancel,
            &broad_check,
        )
        .unwrap();
    assert!(matches!(control,fsl_replay::ExactProbabilityCertificateCheck::Accepted(_)),"model integer 99 needs seven representation bits while all probabilities and the threshold fit two");
    let mut narrow = limits();
    narrow.scalar_bits = 6;
    let narrow_bounds = ProbabilityBounds::new(&narrow, &cancel);
    let narrow_check = ProbabilityCheck::start(&narrow_bounds);
    let result = subject.check_document_as_with_work_scope(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        ceiling,
        &cancel,
        &narrow_check,
    );
    assert!(
        matches!(
            &result,
            Err(ProbabilityDocumentError::Build(issue))
                if matches!(&**issue, fsl_replay::ExactProbBuildIssue::Expansion(
                    fsl_eval::simulation::ExpansionFailure::Stopped(record)
                ) if record.cause == StopCause::ValueLimit
                    && record.setting == Some("value.integer_bits"))
        ),
        "one-bit representation admission result: {result:?}"
    );
    let equal_bounds = ProbabilityBounds::new(&ceiling, &cancel);
    let equal_check = ProbabilityCheck::start(&equal_bounds);
    let equal_result = subject.check_document_as_with_work_scope(
        world.package.checked().probabilistic_model().claims(),
        &item,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        ceiling,
        &cancel,
        &equal_check,
    );
    assert!(
        matches!(
            &equal_result,
            Err(ProbabilityDocumentError::Build(issue))
                if matches!(&**issue, fsl_replay::ExactProbBuildIssue::Expansion(
                    fsl_eval::simulation::ExpansionFailure::Stopped(record)
                ) if record.cause == StopCause::ValueLimit
                    && record.setting == Some("value.integer_bits")
                    && record.bound == Some(ceiling.scalar_bits))
        ),
        "equal-ceiling representation admission result: {equal_result:?}"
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
    let binding = crate::prob_world::fixture_claim_binding(&system, world.claim("Lower"));
    let reference = binding.as_ref().map(|b| &b.reference);
    let bound = limits().storage_bytes;
    let mut offered = fsl_replay::ExactProbLimits::default();
    offered.document.storage_bytes = bound;
    let bounds = ItemBounds::new(&offered, &Cancel::new());
    let item = bounds.exec();
    let exec = item.ctx();
    let raw = system
        .state_key_bytes_with_budget(&initial, IdentityLimits::default(), &exec)
        .expect("the raw state key admits");
    let retained = u64::try_from(raw.len()).unwrap();
    let raw_lease = item
        .storage()
        .reserve(retained)
        .expect("retain the original raw key");
    let encode = || {
        fsl_replay::model_product_key_with_budget(reference, &raw, IdentityLimits::default(), &exec)
    };
    let key = encode().expect("the full key fits beside its retained input");
    let expected = fsl_replay::model_state_product_key(reference, &raw).unwrap();
    assert_eq!(key, expected);
    assert_eq!(item.storage().live(), retained);
    let held = item
        .storage()
        .reserve(bound - retained)
        .expect("occupy the remaining storage");
    assert!(matches!(encode(), Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                && record.bound == Some(bound)));
    assert_eq!(
        item.storage().live(),
        bound,
        "the denied staging allocation is not retained"
    );
    drop(held);
    assert_eq!(encode().unwrap(), expected);
    assert_eq!(item.storage().live(), retained);
    drop(raw_lease);
    assert_eq!(item.storage().live(), 0);
}
