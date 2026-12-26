// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-133 (ADR-019 SV-6): a reproduced liveness lasso names the strong
//! constraints that would exclude it, as warning hints on the item's terminal
//! record beside the counterexample, changing no verdict.
//!
//! Over ADR-018 section 6's ConfigVersion unit (`crate::example_units`), the
//! `Counter` subject (`crate::counter`) and ADR-019 section 6's mutex written
//! over `Counter`.

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::Cancel;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_replay::{
    settle_model_check, CounterexampleKind, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
    ModelCheckRecord, ModelTraceObservation, ModelTraceReplayResult, ModelTraceSubject,
    ReplayLimits, ResultLabel, StrongFairnessHint, TemporalCounterexample, TerminalValue,
};
use fsl_replay_base::test_support::prelude::*;

use ix_trace_rs::trace;

use crate::counter::{document, document_with_ranged_parameter, CONTRACT};
use crate::example_units::{config_over, decide, receiver, violated, Versions, FORMULA, WHOLE};
use crate::lasso_replay::hints_of;
use crate::lasso_support::bounded_fixture;
use crate::liveness_support::{counter, is_zero};
use crate::model_settle_support;
use crate::model_settle_support::{envelope_at, request};
use crate::units::World;

fn is_two(version: i64) -> Option<bool> {
    Some(version == 2)
}

fn is_three(value: i64) -> Option<bool> {
    Some(value == 3)
}

/// The config world's replay of `payload`, and the record `outcome` settles
/// to through that replay.
fn settled(
    world: &World,
    payload: &TemporalCounterexample,
    outcome: ModelCheckOutcome,
) -> (ModelTraceReplayResult, ModelCheckRecord) {
    let letters = Versions::new(world, vec![is_two]);
    let node = &world.package.checked().temporal_clauses()[0];
    let clause_node = node.identity().clone();
    let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let replay = |counterexample: &TemporalCounterexample,
                  _replay_owner: &mut fsl_foundation::budget::OutputAdmission| {
        crate::model_intake_support::replay_model_trace(
            request(
                &world.package,
                &[],
                &world.extra.domain.document,
                world.documents.snapshots.iter(),
                &world.extra.unit,
            ),
            &ModelTraceSubject {
                timed: None,
                initial: world.initial.clone(),
                universes: world.unlimited().simulation.universes,
                expansion: world.unlimited().simulation.limits.expansion,
                stutter_closure: false,
            },
            &envelope_at(
                counterexample.fixture_copy(),
                clause_node.clone(),
                occurrence.clone(),
            ),
            None,
            ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
    };
    let replayed = replay(payload, &mut output_owner).expect("replays");
    let record = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
                |subject| {
                    fsl_analyze::analyze::checked_model_subject(
                        subject,
                        &crate::route::TestRoot::new().exec(),
                    )
                    .expect("the proof bounds fit")
                },
                &world.unlimited(),
                &[],
                &ModelCheckItem::Clause {
                    clause: &world.extra.clauses[0],
                    letters: &letters,
                },
                Some(
                    &fsl_analyze::model_check::ModelCheckRequest::clause_claim(
                        &world.unlimited(),
                        &world.extra.clauses[0],
                    )
                    .expect("the package lists the clause"),
                ),
                fsl_replay::SmtEncodingLimits::default(),
            )
            .expect("the certificate request names the subject's package and clause"),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(model_settle_support::source_trace_data(
                &world.package,
                &world.extra.unit,
                clause_node.clone(),
                occurrence.clone(),
                &[],
            )),
        },
        &mut output_owner,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    (replayed, record)
}

fn strong(clause: &CheckedTemporalClause, granularity: FairnessGranularity) -> FairnessConstraint {
    let operation = clause.fairness()[0].operation().clone();
    FairnessConstraint::new(FairnessKind::Strong, operation, granularity)
}

/// FR-133-AC-2: ADR-018 §6's ConfigVersion claim refuted under weak
/// `attemptUpdate` with no granularity, its loop three steps of one
/// receiver, carries one hint: `{Strong, attemptUpdate, Each}`, the identity
/// of the other receiver's update (never taken, enabled from the loop's first
/// position), and the record still settles `refuted` with the engine's
/// counterexample. Both bindings give length 3, so the lasso is bound to `a`
/// and loops on `b`, and the hint names `a`'s update.
#[trace("TC-534", "FR-133-AC-2")]
#[trace("FR-621-AC-37", "FR-621-AC-38")]
#[test]
fn a_weak_refutation_names_the_strong_each_that_would_exclude_it() {
    let world = config_over(false, WHOLE, FORMULA, (0, 0));
    let outcome = decide(&world);
    let counterexample = violated(&outcome).fixture_copy();
    let (replayed, record): (ModelTraceReplayResult, ModelCheckRecord) =
        settled(&world, &counterexample, outcome.expect("checked"));
    assert_eq!(receiver(&counterexample.prefix[0]), 'b');
    assert_eq!(replayed.hints().len(), 1, "{:?}", replayed.hints());
    let hint = &replayed.hints()[0];
    assert_eq!(
        hint.suggested,
        strong(&world.extra.clauses[0], FairnessGranularity::Each)
    );
    assert_eq!(hint.first_enabled_position, 0);
    let warning = fsl_replay::RecordedWarning::StrongFairnessWouldExclude(hint.clone());
    let wire = serde_json::to_value(&warning).expect("native warning projection");
    assert_eq!(wire["code"], "fairness.strong-would-exclude");
    assert_eq!(wire["constraint"]["operation"]["name"], "attemptUpdate");
    assert_eq!(wire["position"], 0);
    let fsl_replay::RecordedWarning::StrongFairnessWouldExclude(mut decoded) =
        serde_json::from_value::<fsl_replay::RecordedWarning>(wire.clone())
            .expect("strict warning read")
    else {
        panic!("the actual fairness warning");
    };
    let subject = world.unlimited();
    let system = fsl_eval::simulation::model::ModelSystem::new(
        subject.simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the original ConfigVersion model");
    let operations =
        fsl_replay::OperationIdentities::from_identity_texts(system.operation_identity_texts());
    decoded.identity = decoded.identity.map(|identity| {
        operations
            .restore(identity)
            .expect("the original model's public operation identity")
    });
    assert_eq!(decoded, *hint);
    let mut weak = wire.clone();
    weak["constraint"]["kind"] = serde_json::json!("weak");
    assert!(serde_json::from_value::<fsl_replay::RecordedWarning>(weak).is_err());
    let mut missing_identity = wire.clone();
    missing_identity
        .as_object_mut()
        .expect("warning object")
        .remove("identity");
    assert!(serde_json::from_value::<fsl_replay::RecordedWarning>(missing_identity).is_err());
    let mut unsafe_position = wire;
    unsafe_position["position"] = serde_json::json!(9007199254740992_u64);
    assert!(serde_json::from_value::<fsl_replay::RecordedWarning>(unsafe_position).is_err());
    let identity = hint.identity.as_ref().expect("an identity");
    assert!(identity.operation().contains("attemptUpdate"));
    assert!(
        identity.receiver().expect("a receiver").contains("\"a\""),
        "the identity is the update of `a`, which the loop never takes"
    );
    assert_eq!(StrongFairnessHint::CODE, "fairness.strong-would-exclude");

    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert_eq!(record.counterexample(), Some(&counterexample));
    assert_eq!(record.hints(), replayed.hints());
}

/// FR-133 "Behavior": an operation enabled at a loop state and taken by no
/// loop step is named `Whole`; one whose loop takes some identity but never
/// another enabled one is named `Each` with the first such identity. Over
/// `Counter`'s `setTo` variant, the lasso a weak `inc` constraint forces
/// (`0 -inc-> 1 -setTo(0)-> 0`) takes `inc` and `setTo(0)`, so `inc` has no
/// hint and `setTo` is named `Each` with an identity the loop enables and
/// never takes.
#[trace("TC-534")]
#[test]
fn an_operation_the_loop_takes_in_part_is_named_each_with_the_identity_it_leaves() {
    let fixture = counter(
        document_with_ranged_parameter(),
        "fair weak M::Counter::inc;",
        "always eventually holds(c.value = 3)",
    );
    let outcome = fixture.decide(is_three).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let hints = hints_of(&fixture, counterexample);
    assert_eq!(hints.len(), 1, "{hints:?}");
    let hint = &hints[0];
    assert_eq!(hint.suggested.kind(), FairnessKind::Strong);
    assert_eq!(hint.suggested.granularity(), FairnessGranularity::Each);
    assert_eq!(hint.suggested.operation().name(), "setTo");
    let identity = hint.identity.as_ref().expect("an identity");
    assert!(identity.operation().contains("Counter/setTo"));
    assert!(counterexample
        .prefix
        .iter()
        .all(|step| step.transition != *identity));
    assert_eq!(hint.first_enabled_position, 0);

    // With no constraint the loop is `setTo(0)` alone: `inc` is enabled and
    // never taken, so it is named `Whole` with no identity.
    let free = counter(
        document_with_ranged_parameter(),
        "",
        "always eventually holds(c.value = 3)",
    );
    let outcome = free.decide(is_three).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let hints = hints_of(&free, counterexample);
    let whole: Vec<_> = hints
        .iter()
        .filter(|hint| hint.suggested.granularity() == FairnessGranularity::Whole)
        .collect();
    assert_eq!(whole.len(), 1, "{hints:?}");
    assert_eq!(whole[0].suggested.operation().name(), "inc");
    assert_eq!(whole[0].identity, None);
    assert_eq!(whole[0].first_enabled_position, 0);
    assert_eq!(hints.len(), 2, "inc whole and setTo each: {hints:?}");
}

/// FR-133-AC-3: the terminal stutter refutation over `Counter` carries no
/// hint (nothing is enabled at its loop), nor does FR-126-AC-2's bounded
/// refutation (`eventually[0,1] holds(c.value = 3)`, the prefix `0 -inc-> 1`)
/// or the deadlock-freedom refutation (`0 -inc-> 1 -inc-> 2 -inc-> 3`), which
/// are no lasso.
#[trace("TC-534", "FR-133-AC-3")]
#[test]
fn a_stutter_loop_a_bounded_prefix_and_a_deadlock_carry_no_hint() {
    let stutter = counter(document(false), "", "always eventually holds(c.value = 0)");
    let outcome = stutter.decide(is_zero).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert!(counterexample
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter));
    assert!(hints_of(&stutter, counterexample).is_empty());

    let bounded = bounded_fixture("eventually[0,1] holds(c.value = 3)");
    let outcome = bounded.decide(is_three).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert!(counterexample.lasso.is_none());
    assert_eq!(counterexample.prefix.len(), 1);
    assert!(hints_of(&bounded, counterexample).is_empty());

    let case = model_settle_support::case(CONTRACT, &[0]);
    let deadlock = model_settle_support::counterexample(&case);
    assert_eq!(deadlock.kind, CounterexampleKind::Deadlock);
    let replayed = model_settle_support::replay(&case, deadlock, &Cancel::new()).expect("replays");
    assert!(matches!(
        replayed.settlement(),
        ModelTraceObservation::Reproduced { .. }
    ));
    assert!(replayed.hints().is_empty());
}

/// FR-133-AC-1's `weak each` half over ADR-019 section 6's mutex, written
/// over `Counter`: `acquire(p)` is `setTo(n)` (precondition `value = 0`,
/// `n` in 1 to 2) and `release` is `inc` (precondition `value != 0`,
/// post-state 0). Under `fair weak each acquire`, `always eventually
/// holds(value = 1)` is refuted by `0 -acq(2)-> 2 -rel-> 0` with an empty
/// stem; the one hint is `{Strong, acquire, Each}`, identity `acq(1)`, loop
/// position 0, and `release`, taken in the loop, gets none.
#[trace("TC-534", "FR-133-AC-1")]
#[test]
fn the_weak_each_mutex_refutation_names_acq_one_at_loop_position_zero() {
    let fixture = mutex("fair weak each M::Counter::setTo;");
    let outcome = fixture.decide(is_one).expect("checked");
    let settlement_outcome = fixture
        .decide(is_one)
        .expect("checked again for owned settlement");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert_eq!(fixture.values(counterexample, "c"), [0, 2, 0]);
    assert_eq!(
        counterexample.lasso.as_ref().map(|lasso| lasso.entry),
        Some(0)
    );
    let hints = hints_of(&fixture, counterexample);
    let record = crate::strong_fairness::settle_en1(&fixture, settlement_outcome, is_one);
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.counterexample(), Some(counterexample.as_ref()));
    assert_eq!(record.hints(), hints);
    assert_eq!(hints.len(), 1, "{hints:?}");
    let hint = &hints[0];
    assert_eq!(hint.suggested.kind(), FairnessKind::Strong);
    assert_eq!(hint.suggested.granularity(), FairnessGranularity::Each);
    assert_eq!(hint.suggested.operation().name(), "setTo");
    assert_eq!(hint.first_enabled_position, 0);
    let identity = hint.identity.as_ref().expect("an identity");
    assert!(identity.operation().contains("Counter/setTo"));
    assert!(counterexample
        .prefix
        .iter()
        .all(|step| step.transition != *identity));

    // The same loop behind a stem: the position is the loop's, not the
    // trace's, so it is still 0 where `acq(1)` is first enabled in the loop.
    let mut stemmed = counterexample.as_ref().fixture_copy();
    let loop_steps = counterexample.as_ref().fixture_copy().prefix;
    stemmed.prefix.extend(loop_steps);
    stemmed.lasso = Some(fsl_replay::Lasso {
        entry: 2,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let hints = hints_of(&fixture, &stemmed);
    assert_eq!(hints.len(), 1, "{hints:?}");
    assert_eq!(hints[0].first_enabled_position, 0);
}

/// FR-133-AC-1's `strong` (whole) half and FR-133-AC-5: under
/// `fair strong acquire` the mutex is refuted by the same lasso, and the
/// clause's whole constraint does not suppress the `each` hint, which names
/// `acq(1)` at loop position 0 and no `Whole` hint for the held constraint.
/// The same lasso under `strong each` is refused by replay `UnfairLasso`, so
/// no replay result carries a hint, and its EN-1 settlement carries none.
#[trace("TC-534", "FR-133-AC-1", "FR-133-AC-5")]
#[trace("FR-621-AC-37", "FR-621-AC-38")]
#[test]
fn the_strong_whole_mutex_refutation_carries_the_same_hint() {
    let fixture = mutex("fair strong M::Counter::setTo;");
    let outcome = fixture.decide(is_one).expect("checked");
    let settlement_outcome = fixture
        .decide(is_one)
        .expect("checked again for owned settlement");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    assert_eq!(fixture.values(counterexample, "c"), [0, 2, 0]);
    let hints = hints_of(&fixture, counterexample);
    let record = crate::strong_fairness::settle_en1(&fixture, settlement_outcome, is_one);
    assert!(matches!(record.value(), TerminalValue::Refuted));
    assert_eq!(record.counterexample(), Some(counterexample.as_ref()));
    assert_eq!(record.hints(), hints);
    assert_eq!(hints.len(), 1, "{hints:?}");
    let hint = &hints[0];
    assert_eq!(hint.suggested.kind(), FairnessKind::Strong);
    assert_eq!(hint.suggested.granularity(), FairnessGranularity::Each);
    assert_eq!(hint.suggested.operation().name(), "setTo");
    assert_eq!(hint.first_enabled_position, 0);
    let identity = hint.identity.as_ref().expect("an identity");
    assert!(counterexample
        .prefix
        .iter()
        .all(|step| step.transition != *identity));
    assert!(identity.operation().contains("Counter/setTo"));
    assert_eq!(
        identity.arguments(),
        [r#"{"type":"integer","value":"1"}"#],
        "acq(1)"
    );

    let ws = crate::analyze_cli_support::Workspace::new("native-strong-warning-accounting");
    let snapshots: Vec<_> = fixture
        .documents
        .snapshot_bytes()
        .map(|(_, bytes)| bytes.clone())
        .collect();
    let path = crate::analyze_cli_support::request_over(
        &ws,
        std::str::from_utf8(&fixture.unit).expect("native fixture source"),
        &fixture.documents.document,
        &snapshots,
        serde_json::json!({"items":[{"claim":"C"}]}),
    );
    let native = crate::analyze_cli_support::analyze(&path);
    let item = native.item(0);
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
    let warnings = item["accounting"]["warnings"]
        .as_array()
        .expect("the actual native warning list");
    assert_eq!(warnings.len(), 1, "{item}");
    assert_eq!(warnings[0]["position"], 0);
    assert_eq!(
        warnings[0]["identity"]["operation"],
        "ix://test/counter/Counter/setTo"
    );
    assert_eq!(warnings[0]["identity"]["receiver"]["identity"], "63");
    assert_eq!(
        warnings[0]["identity"]["arguments"],
        serde_json::json!([{"type":"integer","value":"1"}])
    );
    let actual: fsl_replay::RecordedWarning = serde_json::from_value(warnings[0].clone())
        .expect("the canonical warning owner reads its native projection");
    let fsl_replay::RecordedWarning::StrongFairnessWouldExclude(mut actual) = actual else {
        panic!("the real fairness warning family");
    };
    let system = fixture.system();
    let operations =
        fsl_replay::OperationIdentities::from_identity_texts(system.operation_identity_texts());
    actual.identity = actual.identity.map(|identity| {
        operations
            .restore(identity)
            .expect("the public operation resolves against this actual model")
    });
    assert_eq!(
        &actual, hint,
        "the resolved constraint, transition identity and position survive"
    );
    let document = native.document();
    crate::analyze_cli_support::assert_no_nested_node_ids(&document);
    let decoded = fsl_replay::read_outcome_document(&serde_json::to_vec(&document).unwrap())
        .expect("the actual native item and accounting strict-read");
    assert_eq!(
        serde_json::to_value(decoded.accounting(0).unwrap()).unwrap(),
        item["accounting"]
    );
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (_, package) = crate::analyze_cli_support::package_selection(&ws, &request["request"]);
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let graph = fsl_package::wire_id::WireGraph::of_package_value(
        &serde_json::from_slice(&package).expect("the actual emitted package"),
        context.bounds(),
        context.storage(),
    )
    .expect("its own native graph");
    decoded
        .validate_accounting_references(
            &graph,
            &std::collections::BTreeMap::new(),
            context.bounds(),
            context.storage(),
        )
        .expect("the bounded reference validation runs")
        .expect("warning identities stay in the actual item graph scope");
    let filament_exact::ValueType::Reference(over_type) = &fixture.clauses[0].over().1 else {
        panic!("the Counter clause binds an object reference");
    };
    let over = counterexample.over_binding.as_ref().map(|instance| {
        let owner = over_type
            .checked_owner_effective_type(context.bounds(), context.storage())
            .expect("the fixture's bound object type owner fits");
        let declared = filament_exact::EffectiveId::construct(
            owner.as_ref(),
            over_type.original().clone(),
            context.bounds(),
            context.storage(),
        )
        .expect("the fixture's bound object type fits");
        system
            .written_reference(declared, instance, context.bounds(), context.storage())
            .expect("bounded reference lookup")
            .expect("the original model's binding")
    });
    let unchanged =
        fsl_replay::temporal_wire(counterexample, over.as_ref(), Some(&fixture.claims[0]))
            .expect("the actual reproduced witness's public writer");
    assert_eq!(
        item["counterexample"], unchanged,
        "accounting preserves the complete original bound, fair lasso"
    );
    let public = &item["counterexample"];
    assert_eq!(public["over_binding"]["identity"], "63");
    assert_eq!(
        public["over_binding"]["object_type"],
        serde_json::json!({
        "owner_effective_type":null,"original":{
            "package":"test/counter","node":"ix://test/counter/Counter"}})
    );
    assert_eq!(public["prefix"].as_array().map(Vec::len), Some(0));
    assert_eq!(public["loop"].as_array().map(Vec::len), Some(2));
    assert_eq!(
        public["loop"][0]["transition"]["operation"],
        "ix://test/counter/Counter/setTo"
    );
    assert_eq!(
        public["loop"][0]["transition"]["arguments"],
        serde_json::json!([{"type":"integer","value":"2"}])
    );
    assert_eq!(
        public["loop"][1]["transition"]["operation"],
        "ix://test/counter/Counter/inc"
    );
    assert_eq!(
        public["loop"][1]["transition"]["arguments"],
        serde_json::json!([])
    );

    let (each, payload) =
        crate::strong_fairness::mutex_lasso_for(crate::strong_fairness::STRONG_EACH);
    let refused = crate::lasso_replay::replay_with(&each, payload.fixture_copy());
    assert!(
        matches!(refused, Err(fsl_replay::ReplayRefusal::UnfairLasso { .. })),
        "{refused:?}"
    );
    let record = crate::strong_fairness::settle_en1(
        &each,
        ModelCheckOutcome::Violated {
            counterexample: Box::new(payload),
            stats: Default::default(),
        },
        is_one,
    );
    assert!(record.hints().is_empty(), "{:?}", record.hints());
    assert!(record.counterexample().is_none());
}

/// The hints come in the model's operation order: by the declaring type's
/// effective identity, then operation name bytes. Over `Counter`'s `setTo`
/// variant with no constraint, `inc` precedes `setTo`.
#[trace("TC-534")]
#[test]
fn hints_come_in_the_models_operation_order() {
    let free = counter(
        document_with_ranged_parameter(),
        "",
        "always eventually holds(c.value = 3)",
    );
    let outcome = free.decide(is_three).expect("checked");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("expected a violation, got {outcome:?}");
    };
    let names: Vec<_> = hints_of(&free, counterexample)
        .iter()
        .map(|hint| hint.suggested.operation().name().to_owned())
        .collect();
    assert_eq!(names, ["inc", "setTo"]);
}

pub(crate) fn is_one(value: i64) -> Option<bool> {
    Some(value == 1)
}

/// ADR-019 section 6's mutex over `Counter`'s ranged `setTo`, with
/// `fairness`.
pub(crate) fn mutex(fairness: &str) -> crate::liveness_support::Fixture {
    let body = "pre Free using v on M::Counter::setTo { self.value = 0 and n >= 1 and n <= 2 }\n\
        post Takes using v on M::Counter::setTo { self.value = n }\n\
        pre Held using v on M::Counter::inc { self.value != 0 }\n\
        post Frees using v on M::Counter::inc { self.value = 0 }\n";
    crate::liveness_support::fixture(
        document_with_ranged_parameter(),
        body,
        fairness,
        "always eventually holds(c.value = 1)",
        &[("c", 0)],
    )
}

/// The operation order is by declaring type, then name, whatever order a type
/// declares its operations in and whichever admitted type inherits them:
/// `Counter` inherits `inc` and `setTo` from a supertype that declares them
/// (in either order) and declares `zap` itself. Across supertype names, the
/// declaring identities fall both ways round: where `Counter` sorts below its
/// supertype the order is `zap, inc, setTo` (the own operation first although
/// its name sorts last), where above `inc, setTo, zap`,
/// with the supertype alone, before or after the subtype among the admitted
/// types, and with only the subtype admitted (inherited operations).
#[trace("TC-534", "FR-133-AC-4")]
#[test]
fn operations_are_ordered_by_declaring_type_then_name() {
    let mut seen = [false, false];
    for base in [
        "Base", "Root", "Alpha", "Zed", "Core", "Mid", "Top", "Under",
    ] {
        let mut subtype_first = None;
        for (reversed, admitted) in [(false, "c"), (true, "c"), (false, "bc"), (true, "cb")] {
            let (names, first) = operation_names(base, reversed, admitted);
            match subtype_first {
                None => subtype_first = Some(first),
                Some(known) => assert_eq!(known, first, "{base}: identities are fixed"),
            }
            let expected: [&str; 3] = if first {
                ["zap", "inc", "setTo"]
            } else {
                ["inc", "setTo", "zap"]
            };
            assert_eq!(
                names, expected,
                "{base} reversed {reversed} admitting {admitted}"
            );
        }
        seen[usize::from(subtype_first == Some(true))] = true;
    }
    assert_eq!(
        seen,
        [true, true],
        "both orders of the identities are exercised"
    );
}

/// The operation names of a `Counter` subtype whose supertype `base` declares
/// `inc` and `setTo` (reversed or not), with the types in `admitted` (`c`
/// the subtype, `b` the supertype) admitted in that order, and whether the
/// declaring identity of `zap` sorts before that of `inc`.
fn operation_names(base_name: &str, reversed: bool, admitted: &str) -> (Vec<String>, bool) {
    use fsl_eval::simulation::model::ModelSystem;
    let counter_id = "ix://test/counter/Counter".to_owned();
    let base_id = format!("ix://test/counter/{base_name}");
    let mut domain: serde_json::Value =
        serde_json::from_slice(&document_with_ranged_parameter()).expect("JSON");
    let types = domain["types"].as_array_mut().expect("types");
    let counter = types
        .iter_mut()
        .find(|node| node["identity"] == counter_id.as_str())
        .expect("Counter");
    let mut operations = counter["operations"].as_array().expect("ops").clone();
    let mut zap = operations[0].clone();
    if reversed {
        operations.reverse();
    }
    let mut base = counter.clone();
    base["operations"] = operations.into();
    let mut base: serde_json::Value = serde_json::from_str(&base.to_string().replace(
        "test/counter/Counter/",
        &format!("test/counter/{base_name}/"),
    ))
    .expect("JSON");
    base["identity"] = base_id.clone().into();
    zap["identity"] = "ix://test/counter/Counter/zap".into();
    zap["name"] = "zap".into();
    zap["frame"]["modifies"] = serde_json::json!([format!("{base_id}/value")]);
    counter["supertypes"] = serde_json::json!([base_id]);
    counter["fields"] = serde_json::json!([]);
    counter["operations"] = serde_json::json!([zap]);
    types.push(base);
    let members: Vec<&str> = admitted
        .chars()
        .map(|kind| {
            if kind == 'c' {
                counter_id.as_str()
            } else {
                base_id.as_str()
            }
        })
        .collect();
    domain["populations"][0]["members"] = serde_json::json!(members);
    let fixture = crate::liveness_support::fixture(
        domain.to_string().into_bytes(),
        "",
        "",
        "always eventually holds(c.value = 3)",
        &[("c", 0)],
    );
    let system = ModelSystem::new(
        crate::counter::subject(
            &fixture.package,
            &fixture.documents,
            fixture.initial.clone(),
            &fixture.keys,
        )
        .simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    // The ids of the declaring types of `zap` and of the inherited `inc`
    // follow the order the operations were declared in; read them by name.
    let operations = system.operations();
    let id_of = |wanted: &str| {
        operations
            .iter()
            .find(|(_, name, _)| *name == wanted)
            .map(|(id, ..)| id)
            .expect("the operation is listed")
    };
    let first = id_of("zap") < id_of("inc");
    (
        operations
            .iter()
            .map(|(_, name, _)| (*name).to_owned())
            .collect(),
        first,
    )
}
