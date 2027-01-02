// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hand-derived FR-338 vectors against the checker's private translations.

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;
use serde_json::Value as Json;

use super::algebra::{
    Configuration, HistoryAssertion, HistoryAssertionOwner, HistoryDebt, HistoryMembership,
    Obligation, Occurrence, PastMemory, PastOperator, Polarity, Window,
};
use super::bounded::{Bounded, BoundedState, CheckerOnEachStep};
use super::buchi::{BuchiKeys, BuchiPhase, BuchiState, HistoryBuchiState};
use super::context::{
    self, AutomatonStateKey, ContextBinding, KeyRefusal, StateContext, SubjectKind,
};
use super::safety::{Safety, SafetyKeys, SafetyState};

const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const EVENT: &str = "filament.temporal.event-position.false-extension/v1";

/// Retain the genuine fixture package and its original compilation resources.
/// The existing spine fixture owns cancellation and admission throughout S1-S4.
fn fixture(profile: &str, activation: &str, body: &str) -> crate::spine::ComposedUnit {
    fixture_with_selections(profile, activation, body).0
}

fn fixture_with_selections(
    profile: &str,
    activation: &str,
    body: &str,
) -> (
    crate::spine::ComposedUnit,
    Vec<fsl_package_base::TemporalClockSelection>,
) {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         record Counter {{ level: Int[0, 9]; }}\n\
         temporal C using t over (c: Counter) clock \"events\" {activation} {{ {body} }}\n"
    );
    let identity = SourceIdentity::new("checker-context", "vectors");
    let cancel = filament_exact::Cancel::new();
    let limits = crate::spine::SpineLimits::default();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = crate::spine::DependencyInput::default();
    let root = crate::exec_fixture::Root::with_cancel(&cancel);
    let ctx = root.ctx();
    let parsed = crate::spine::parse(
        &crate::spine::ParseRequest {
            source: &identity,
            path: "context-vectors.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the real source parses")
    .into_value();
    let models = crate::spine::select(
        &parsed,
        &packages,
        limits.model,
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("the source's model inputs are admitted")
    .into_value();
    let checked = fsl_replay_spine::spine::source_fixture::fixture_check(
        (&parsed).into(),
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &dependencies,
            limits,
            ctx.bounds(),
            ctx.builder(),
        ),
    )
    .expect("the actual source declaration checks")
    .into_value();
    let selections = if profile == EVENT {
        let [_] = checked.package().checked().temporal_clauses() else {
            panic!("the fixture contains exactly one temporal declaration");
        };
        let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::new(
            std::collections::BTreeMap::from([(
                "events".to_owned(),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "checker-context-events".into(),
                },
            )]),
        )
        .expect("the event clock configuration admits");
        let selections = fsl_replay_spine::spine::source_fixture::fixture_selections(
            &clocks,
            &checked,
            &[&parsed],
        )
        .expect("the clock belongs to the authored declaration");
        assert_eq!(selections.len(), 1);
        selections
    } else {
        Vec::new()
    };
    let emitted_unit = fsl_replay_spine::spine::source_fixture::fixture_package(
        &checked,
        &selections,
        limits.package,
        &cancel,
    )
    .expect("the source emits with its genuine event-clock binding")
    .into_value();
    let unit = crate::spine::ComposedUnit {
        package: std::sync::Arc::clone(checked.shared_package()),
        emitted: emitted_unit.package().clone(),
        emitted_unit,
        checked,
        models,
    };
    (unit, selections)
}

fn declaration(unit: &crate::spine::ComposedUnit) -> &CheckedTemporalClauseNode {
    let [node] = unit.package.checked().temporal_clauses() else {
        panic!("the fixture contains exactly one checked temporal declaration");
    };
    node
}

fn context(node: &CheckedTemporalClauseNode) -> StateContext {
    context::clause_from_source(
        node,
        OccurrenceKey::new(node.identity().clone(), node.claim().clone()),
        Vec::new(),
    )
}

fn empty() -> Configuration {
    Configuration {
        obligations: Vec::new(),
        past: Vec::new(),
        windows: Vec::new(),
        acceptance: Vec::new(),
    }
}

fn negative_root() -> Occurrence {
    Occurrence {
        path: Vec::new(),
        polarity: Polarity::Negative,
    }
}

fn state_wire(key: &AutomatonStateKey) -> Json {
    serde_json::from_slice(key.as_bytes()).expect("the checker emitted JSON")
}

/// Alter an explicit adverse wire vector while retaining its genuine context.
fn altered(key: &AutomatonStateKey, edit: impl FnOnce(&mut Json)) -> Vec<u8> {
    let mut value = state_wire(key);
    edit(&mut value);
    serde_json::to_vec(&value).expect("the finite ASCII-member vector encodes")
}

fn with_body(key: &AutomatonStateKey, body: &str) -> Vec<u8> {
    altered(key, |wire| {
        wire[2] = serde_json::from_str(body).expect("the explicit adverse body")
    })
}

#[test]
#[trace("FR-338-AC-4", "FR-338-AC-5")]
fn checked_safety_context_roundtrips_and_refuses_foreign_context_before_state() {
    let unit = fixture(INFINITE, "on origin", "always holds(c.level <= 3)");
    let node = declaration(&unit);
    let clause = node.clause();
    let translation = Safety::reachable_invariant(clause, &context(node)).expect("checker TP-1");
    for (state, expected) in [
        (
            SafetyState::Carried,
            r#"["safety",[[[[[],"positive"]],[],[],[]]]]"#,
        ),
        (SafetyState::Rejected, r#"["safety",[]]"#),
    ] {
        let key = translation.key(state).expect("the honest key encodes");
        assert_eq!(
            state_wire(&key)[2],
            serde_json::from_str::<Json>(expected).unwrap()
        );
        assert_eq!(translation.admit(key.as_bytes()), Ok((key.clone(), state)));
        for foreign in [
            altered(&key, |wire| wire[1][1] = Json::String(EVENT.to_owned())),
            altered(&key, |wire| wire[1][2] = Json::String("origin".to_owned())),
        ] {
            assert_eq!(translation.admit(&foreign), Err(KeyRefusal::ForeignContext));
        }
        let foreign_item = Safety::deadlock_freedom()
            .expect("checker derived item")
            .key(state)
            .expect("the other item encodes");
        assert_eq!(
            translation.admit(foreign_item.as_bytes()),
            Err(KeyRefusal::ForeignContext)
        );
        let both_wrong = altered(&key, |wire| {
            wire[1][2] = Json::String("each".to_owned());
            wire[2] = serde_json::from_str(r#"["bounded"]"#).unwrap();
        });
        assert_eq!(
            translation.admit(&both_wrong),
            Err(KeyRefusal::ForeignContext)
        );
    }
}

#[test]
#[trace("FR-338-AC-4", "FR-338-AC-5", "FR-338-AC-9")]
fn foreign_unicode_binding_dtos_keep_their_exact_instance_octets() {
    let unit = fixture(INFINITE, "on origin", "always holds(c.level <= 3)");
    let node = declaration(&unit);
    let clause = node.clause();
    let own = Safety::reachable_invariant(clause, &context(node)).expect("checker TP-1");
    let mut previous = Vec::new();
    // These are adverse alternative binding DTOs on the real checked binder;
    // no model subject or admitted model instance is manufactured by the test.
    for instance in ["雪", "𝄞", "é", "e\u{301}"] {
        let mut foreign_context = context(node);
        foreign_context.binding = vec![ContextBinding {
            parameter: node.over().clone(),
            value: fsl_eval::automaton::ContextBindingValue::Instance(instance.to_owned()),
        }];
        let foreign =
            Safety::reachable_invariant(clause, &foreign_context).expect("explicit context DTO");
        let key = foreign
            .key(SafetyState::Carried)
            .expect("the Unicode context encodes");
        assert_eq!(
            state_wire(&key)[1][3][0][1],
            serde_json::json!(["instance", instance])
        );
        assert_eq!(
            foreign.admit(key.as_bytes()),
            Ok((key.clone(), SafetyState::Carried))
        );
        assert_eq!(own.admit(key.as_bytes()), Err(KeyRefusal::ForeignContext));
        for earlier in &previous {
            assert_ne!(&key, earlier, "distinct authored octets remain distinct");
        }
        previous.push(key);
    }
}

#[test]
#[trace("FR-338-AC-4", "FR-338-AC-5", "FR-338-AC-16")]
fn checker_buchi_admission_distinguishes_form_phase_and_waiting_facts() {
    for (activation, tag) in [
        ("on each (q: Counter)", "each-buchi"),
        ("on each (q: Counter) when (c.level = 1)", "guarded-buchi"),
    ] {
        let unit = fixture(INFINITE, activation, "eventually holds(c.level = 1)");
        let node = declaration(&unit);
        let clause = node.clause();
        let keys =
            BuchiKeys::clause(clause, &context(node), SubjectKind::Ordinary).expect("checker TP-4");
        let mut carry = empty();
        carry.obligations.push(Obligation::Current(negative_root()));
        let states = if tag == "each-buchi" {
            [
                BuchiState::Each(BuchiPhase::Waiting, empty()),
                BuchiState::Each(BuchiPhase::Active, carry),
            ]
        } else {
            [
                BuchiState::Guarded(BuchiPhase::Waiting, empty()),
                BuchiState::Guarded(BuchiPhase::Active, carry),
            ]
        };
        let waiting = keys.key(&states[0]).expect("honest waiting key");
        let active = keys.key(&states[1]).expect("honest active key");
        assert_eq!(
            state_wire(&waiting)[2],
            serde_json::json!([tag, "waiting", [[], [], [], []]])
        );
        assert_eq!(
            state_wire(&active)[2],
            serde_json::json!([tag, "active", [[[[], "negative"]], [], [], []]])
        );
        for (key, state) in [(&waiting, &states[0]), (&active, &states[1])] {
            assert_eq!(keys.admit(key.as_bytes()), Ok((key.clone(), state.clone())));
        }
        for (body, refusal) in [
            (
                r#"["buchi",[[[[],"negative"]],[],[],[]]]"#.to_owned(),
                KeyRefusal::WrongForm("buchi".to_owned()),
            ),
            (
                format!(r#"["{tag}","selected",[[],[],[],[]]]"#),
                KeyRefusal::Members,
            ),
            (
                format!(r#"["{tag}","waiting",[[[[],"negative"]],[],[],[]]]"#),
                KeyRefusal::Members,
            ),
            (
                format!(r#"["{tag}","active",[[[[],"negative"]],[],[],[["activation"]]]]"#),
                KeyRefusal::Members,
            ),
        ] {
            assert_eq!(
                keys.admit(&with_body(&waiting, &body)).map(|_| ()),
                Err(refusal),
                "{body}"
            );
        }
    }
    let unit = fixture(
        INFINITE,
        "on each (q: Counter)",
        "eventually[1,*] holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let keys = BuchiKeys::clause(node.clause(), &context(node), SubjectKind::Ordinary)
        .expect("shifted checker TP-4");
    let mut shifted = empty();
    shifted.windows.push(Window::Shift(negative_root(), 1));
    let active = keys
        .key(&BuchiState::Each(BuchiPhase::Active, shifted))
        .expect("the active shift is valid");
    let waiting_shift = altered(&active, |wire| {
        wire[2][1] = Json::String("waiting".to_owned())
    });
    assert_eq!(keys.admit(&waiting_shift), Err(KeyRefusal::Members));
}

#[test]
#[trace("FR-338-AC-5", "FR-338-AC-7")]
fn checker_mixed_history_waiting_key_keeps_only_owned_history_debts() {
    let unit = fixture(
        INFINITE,
        "on each (q: Counter)",
        "eventually once always holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let keys = BuchiKeys::clause(node.clause(), &context(node), SubjectKind::Ordinary)
        .expect("mixed-history checker TP-4");
    let owner = HistoryAssertionOwner {
        past: Occurrence::new(vec![0], Polarity::Negative),
        operand: 0,
    };
    let future = Occurrence::new(vec![0, 0], Polarity::Negative);
    let mut branch = empty();
    branch.past.push(PastMemory::Flag {
        path: vec![0],
        operator: PastOperator::Once,
        value: true,
    });
    let state = HistoryBuchiState {
        phase: Some(BuchiPhase::Waiting),
        branch,
        assertions: vec![HistoryAssertion {
            owner: owner.clone(),
            debt: HistoryDebt::Obligation(Obligation::Current(future.clone())),
        }],
        acceptance: vec![HistoryMembership {
            owner,
            occurrence: future,
        }],
    };
    let key = keys.history_key(&state).expect("waiting history key");
    let producer = fsl_eval::automaton::BuchiStates::clause(
        node.clause(),
        &context(node),
        SubjectKind::Ordinary,
    )
    .expect("the producer's key context");
    assert_eq!(producer.history_key(&state), Ok(key.clone()));
    assert_eq!(
        producer.admit(key.as_bytes()),
        Ok((key.clone(), BuchiState::History(state.clone()))),
    );
    assert_eq!(keys.admit_history(key.as_bytes()), Ok((key.clone(), state)));

    let wrong_owner = altered(&key, |wire| wire[2][3][0][0][0] = serde_json::json!([]));
    assert_eq!(
        keys.admit_history(&wrong_owner),
        Err(KeyRefusal::Unresolved)
    );

    let wrong_owner_sign = altered(&key, |wire| {
        wire[2][3][0][0][1] = serde_json::json!("positive")
    });
    assert_eq!(
        keys.admit_history(&wrong_owner_sign),
        Err(KeyRefusal::Unresolved)
    );

    let wrong_acceptance = altered(&key, |wire| {
        wire[2][4][0][1][1] = serde_json::json!("positive")
    });
    assert_eq!(
        keys.admit_history(&wrong_acceptance),
        Err(KeyRefusal::Unresolved)
    );

    let waiting_root_debt = altered(&key, |wire| {
        wire[2][2][0] = serde_json::json!([[[], "negative"]]);
    });
    assert_eq!(
        keys.admit_history(&waiting_root_debt),
        Err(KeyRefusal::Members)
    );
}

#[test]
#[trace("FR-338-AC-7")]
fn checker_mixed_history_expands_the_signed_operand_at_its_sample() {
    use super::super::letter::{Atom, Letter};
    use super::super::translate::translate_live;

    let unit = fixture(
        INFINITE,
        "on origin",
        "eventually once[0,0] eventually holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let keys = BuchiKeys::clause(node.clause(), &context(node), SubjectKind::Ordinary)
        .expect("checker history keys");
    let mut strategy =
        translate_live(node.clause(), 64, SubjectKind::Ordinary).expect("checker history lowering");
    let start = strategy.initial().expect("origin");
    let false_letter = Letter::default();
    let true_letter = false_letter.with(Atom::new(0).expect("first checked atom"));
    let after_origin = strategy
        .successors(start, false_letter)
        .expect("false atom");
    assert!(
        !after_origin.is_empty(),
        "an absent witness can still continue"
    );
    for state in after_origin {
        let facts = strategy
            .history_state(state, keys.max_key_bytes())
            .expect("reached history");
        assert!(
            !facts.assertions.is_empty(),
            "the negative sample still owes its dual"
        );
        keys.history_key(&facts)
            .expect("independently reconstructed key");
        assert!(
            strategy
                .successors(state, true_letter)
                .expect("true atom")
                .is_empty(),
            "the witnessed eventuality contradicts the older negative assertion",
        );
    }
}

#[test]
#[trace("FR-338-AC-6", "FR-338-AC-7")]
fn checker_mixed_history_carries_the_virtual_sample_into_real_positions() {
    use super::super::letter::{Atom, Letter};
    use super::super::translate::translate_live;

    let unit = fixture(
        INFINITE,
        "on origin",
        "eventually once[1,1] eventually holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let keys = BuchiKeys::clause(node.clause(), &context(node), SubjectKind::Ordinary)
        .expect("checker virtual history keys");
    let mut strategy = translate_live(node.clause(), 64, SubjectKind::Ordinary)
        .expect("checker virtual history lowering");
    let start = strategy.initial().expect("virtual history origin");
    let absent = Letter::default();
    let present = absent.with(Atom::new(0).expect("first checked atom"));
    assert!(strategy
        .successors(start, present)
        .expect("real witness")
        .is_empty());
    let pending = strategy
        .successors(start, absent)
        .expect("delayed real witness");
    assert!(!pending.is_empty());
    for state in pending {
        let facts = strategy
            .history_state(state, keys.max_key_bytes())
            .expect("reached virtual history");
        assert!(!facts.assertions.is_empty());
        keys.history_key(&facts)
            .expect("reached virtual history key");
        assert!(strategy
            .successors(state, present)
            .expect("eventual witness")
            .is_empty());
    }
}

#[test]
#[trace("FR-338-AC-7", "FR-126-AC-5")]
fn checker_bounds_and_cancels_the_virtual_history_frontier() {
    use super::super::translate::translate_live;
    use filament_exact::{Cancel, StorageBudget, StorageClass};
    use fsl_eval::automaton::AutomatonError;

    let small = fixture(
        INFINITE,
        "on origin",
        "eventually once[1,2] eventually[0,2] holds(c.level = 1)",
    );
    let mut one_reached = translate_live(declaration(&small).clause(), 1, SubjectKind::Ordinary)
        .expect("the formula lowers");
    one_reached.bind_resources(
        Cancel::new(),
        StorageBudget::new(StorageClass::Builder, 1 << 20),
    );
    let initial = one_reached.initial().expect("the seed is admitted");
    assert!(one_reached
        .demanded_guards(initial)
        .expect("scratch is independent of reached states")
        .is_some());

    let unit = fixture(
        INFINITE,
        "on origin",
        "eventually once[1,64] eventually[0,64] holds(c.level = 1)",
    );
    let clause = declaration(&unit).clause();
    let mut limited =
        translate_live(clause, 32, SubjectKind::Ordinary).expect("the formula lowers");
    let storage = StorageBudget::new(StorageClass::Builder, 1024);
    limited.bind_resources(Cancel::new(), storage.clone());
    let initial = limited.initial().expect("the seed is admitted");
    assert!(matches!(
        limited.demanded_guards(initial),
        Err(AutomatonError::WorkspaceLimit {
            class: StorageClass::Builder,
            bound: 1024,
            ..
        })
    ));
    assert_eq!(storage.live(), 0);

    let cancel = Cancel::new();
    let mut interrupted =
        translate_live(clause, 32, SubjectKind::Ordinary).expect("the formula lowers");
    interrupted.bind_resources(cancel.clone(), storage);
    let initial = interrupted.initial().expect("the seed is admitted");
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert_eq!(
        interrupted.demanded_guards(initial),
        Err(AutomatonError::Cancelled(
            filament_exact::CancelCause::Requested
        )),
    );
}

#[test]
#[trace("FR-338-AC-5", "FR-338-AC-7")]
fn checker_history_keys_retain_multiple_open_shifts_and_the_completed_debt() {
    let unit = fixture(
        INFINITE,
        "on origin",
        "eventually always[2,*] holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let keys = BuchiKeys::clause(node.clause(), &context(node), SubjectKind::Ordinary)
        .expect("checker extended proof form");
    let occurrence = Occurrence::new(vec![0], Polarity::Negative);
    let state = HistoryBuchiState {
        phase: None,
        branch: Configuration {
            obligations: vec![Obligation::Current(occurrence.clone())],
            past: Vec::new(),
            windows: vec![
                Window::Shift(occurrence.clone(), 1),
                Window::Shift(occurrence, 2),
            ],
            acceptance: Vec::new(),
        },
        assertions: Vec::new(),
        acceptance: Vec::new(),
    };
    let key = keys
        .history_key(&state)
        .expect("distinct pending and completed shifts");
    assert_eq!(keys.admit_history(key.as_bytes()), Ok((key.clone(), state)));
    let duplicated = altered(&key, |wire| wire[2][2][2][1] = wire[2][2][2][0].clone());
    assert_eq!(keys.admit_history(&duplicated), Err(KeyRefusal::Order));
}

#[test]
#[trace("FR-338-AC-6", "FR-338-AC-28")]
fn counted_steps_close_old_each_debts_before_letters_and_new_activations() {
    let open = |remaining| BoundedState::Open { remaining };
    for (operator, holds, expected) in [("eventually", false, open(1)), ("always", true, open(2))] {
        let unit = fixture(
            EVENT,
            "on each (q: Counter)",
            &format!("{operator}[0,2] holds(c.level = 1)"),
        );
        let node = declaration(&unit);
        let monitor = Bounded::clause(node.clause(), &context(node)).expect("checker each monitor");
        assert!(monitor.each());
        assert_eq!(monitor.start_each(holds, false), BoundedState::Idle);
        assert_eq!(monitor.start_each(holds, true), open(2));
        assert_eq!(
            monitor.step_each(
                open(1),
                CheckerOnEachStep {
                    counted: false,
                    holds,
                    activates: false
                }
            ),
            open(1)
        );
        assert_eq!(
            monitor.step_each(
                open(1),
                CheckerOnEachStep {
                    counted: false,
                    holds,
                    activates: true
                }
            ),
            expected
        );
        assert_eq!(
            monitor.step_each(
                open(2),
                CheckerOnEachStep {
                    counted: true,
                    holds,
                    activates: false
                }
            ),
            open(1)
        );
        if operator == "eventually" {
            assert_eq!(
                monitor.step_each(
                    open(2),
                    CheckerOnEachStep {
                        counted: true,
                        holds: false,
                        activates: true
                    }
                ),
                open(1),
                "new activation cannot replace an older deadline"
            );
            assert_eq!(
                monitor.step_each(
                    open(1),
                    CheckerOnEachStep {
                        counted: false,
                        holds: true,
                        activates: true
                    }
                ),
                BoundedState::Idle
            );
            assert_eq!(
                monitor.step_each(
                    open(0),
                    CheckerOnEachStep {
                        counted: true,
                        holds: true,
                        activates: true
                    }
                ),
                BoundedState::Reject,
                "old miss wins before the new true letter"
            );
        } else {
            assert_eq!(
                monitor.step_each(
                    open(1),
                    CheckerOnEachStep {
                        counted: true,
                        holds: true,
                        activates: true
                    }
                ),
                open(2),
                "new activation extends the live extent"
            );
            assert_eq!(
                monitor.step_each(
                    open(0),
                    CheckerOnEachStep {
                        counted: false,
                        holds: false,
                        activates: false
                    }
                ),
                BoundedState::Reject
            );
            assert_eq!(
                monitor.step_each(
                    open(0),
                    CheckerOnEachStep {
                        counted: true,
                        holds: false,
                        activates: false
                    }
                ),
                BoundedState::Idle,
                "closed extent reads no failing letter"
            );
            assert_eq!(
                monitor.step_each(
                    open(0),
                    CheckerOnEachStep {
                        counted: true,
                        holds: false,
                        activates: true
                    }
                ),
                BoundedState::Reject,
                "the new activation does read its letter"
            );
        }
        for state in [
            BoundedState::Idle,
            open(0),
            open(1),
            open(2),
            BoundedState::Reject,
        ] {
            let key = monitor.key(state).expect("the state key encodes");
            assert_eq!(monitor.admit(key.as_bytes()), Ok((key, state)));
        }
    }
}

#[test]
#[trace("FR-338-AC-6", "FR-338-AC-7")]
fn checker_u64_max_horizon_does_not_wrap_or_accept_one_past_it() {
    for activation in ["on origin", "on each (q: Counter)"] {
        let unit = fixture(
            EVENT,
            activation,
            "eventually[0,18446744073709551615] holds(c.level = 1)",
        );
        let node = declaration(&unit);
        let monitor =
            Bounded::clause(node.clause(), &context(node)).expect("the u64 horizon checks");
        let first = if monitor.each() {
            monitor.start_each(false, true)
        } else {
            monitor.start(false)
        };
        assert_eq!(
            first,
            BoundedState::Open {
                remaining: u64::MAX
            }
        );
        let after = if monitor.each() {
            monitor.step_each(
                first,
                CheckerOnEachStep {
                    counted: true,
                    holds: false,
                    activates: true,
                },
            )
        } else {
            monitor.step(first, true, false)
        };
        assert_eq!(
            after,
            BoundedState::Open {
                remaining: u64::MAX - 1
            }
        );
        let unchanged = if monitor.each() {
            monitor.step_each(
                after,
                CheckerOnEachStep {
                    counted: false,
                    holds: false,
                    activates: true,
                },
            )
        } else {
            monitor.step(after, false, false)
        };
        assert_eq!(unchanged, after);
        let key = monitor.key(first).expect("exact maximum key");
        assert_eq!(monitor.admit(key.as_bytes()), Ok((key.clone(), first)));
        let invalid = altered(&key, |wire| {
            if !monitor.each() {
                wire[2][1][1] = Json::String("18446744073709551616".to_owned());
            }
            wire[2][2][0][2][0][3] = Json::String("18446744073709551616".to_owned());
        });
        assert_eq!(
            monitor.admit(&invalid),
            Err(KeyRefusal::Decimal("18446744073709551616".to_owned()))
        );
    }
}

#[test]
#[trace("FR-338-AC-5", "FR-338-AC-7")]
fn checker_past_age_keeps_u64_max_plus_one_as_its_exact_saturation() {
    let unit = fixture(
        INFINITE,
        "on origin",
        "always (holds(c.level = 1) implies once[0,18446744073709551615] holds(c.level = 2))",
    );
    let node = declaration(&unit);
    let keys = SafetyKeys::clause_from_source(node, &context(node), SubjectKind::Ordinary)
        .expect("checker past shape");
    let mut branch = empty();
    branch.past.push(PastMemory::Age {
        path: vec![0, 1],
        operator: PastOperator::Once,
        age: u128::from(u64::MAX) + 1,
    });
    let key = keys
        .key(std::slice::from_ref(&branch))
        .expect("b+1 is representable and admitted");
    assert_eq!(keys.admit(key.as_bytes()), Ok((key.clone(), vec![branch])));
    assert_eq!(
        state_wire(&key)[2][1][0][1][0][2],
        Json::String("18446744073709551616".to_owned())
    );
    let invalid = altered(&key, |wire| {
        wire[2][1][0][1][0][2] = Json::String("18446744073709551617".to_owned())
    });
    assert_eq!(
        keys.admit(&invalid),
        Err(KeyRefusal::Decimal("18446744073709551617".to_owned()))
    );
}

/// Effective identity limits govern own context construction and the full key,
/// with a typed byte denial before imported state membership is considered.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-338-AC-5")]
fn caller_identity_limits_survive_own_context_construction_and_admission() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::automaton::TranslationRefusal;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let zero = IdentityLimits { input_bytes: 0 };
    let unit = fixture(INFINITE, "on origin", "always holds(c.level <= 3)");
    let node = declaration(&unit);
    let checked = node.clause();
    let safety = Safety::reachable_invariant_with_limits(checked, &context(node), zero)
        .expect_err("the caller's zero context allowance refuses");
    let monitored =
        SafetyKeys::clause_with_limits(checked, &context(node), SubjectKind::Ordinary, zero)
            .expect_err("the same bound governs the checker safety monitor");
    let unit = fixture(
        INFINITE,
        "on each (q: Counter)",
        "eventually holds(c.level = 1)",
    );
    let node = declaration(&unit);
    let buchi =
        BuchiKeys::clause_with_limits(node.clause(), &context(node), SubjectKind::Ordinary, zero)
            .expect_err("the same bound governs the checker Buchi context");
    let unit = fixture(EVENT, "on origin", "eventually[0,2] holds(c.level = 1)");
    let node = declaration(&unit);
    let bounded = Bounded::clause_with_limits(node.clause(), &context(node), zero)
        .expect_err("the same bound governs the checker bounded context");
    for refused in [safety, monitored, buchi, bounded] {
        let TranslationRefusal::Key(KeyRefusal::Canonical(EncodingRefusal::Limit(limit))) = refused
        else {
            panic!("the original configured byte denial stays typed: {refused:?}");
        };
        assert_eq!(limit.configured_bound(), 0);
        assert!(limit.actual() > 0);
    }
    let honest = Safety::deadlock_freedom_with_limits(IdentityLimits {
        input_bytes: u64::MAX,
    })
    .unwrap();
    let key = honest.key(SafetyState::Carried).unwrap();
    let bytes = u64::try_from(key.as_bytes().len()).unwrap();
    let exact =
        Safety::deadlock_freedom_with_limits(IdentityLimits { input_bytes: bytes }).unwrap();
    assert_eq!(
        exact.admit(key.as_bytes()),
        Ok((key.clone(), SafetyState::Carried))
    );
    let shorter = Safety::deadlock_freedom_with_limits(IdentityLimits {
        input_bytes: bytes - 1,
    })
    .unwrap();
    let KeyRefusal::Canonical(EncodingRefusal::Limit(limit)) =
        shorter.admit(key.as_bytes()).unwrap_err()
    else {
        panic!("one byte short is the caller limit, not malformed membership");
    };
    assert_eq!(limit.configured_bound(), bytes - 1);
    assert_eq!(limit.actual(), u128::from(bytes));
}

fn resolve_graph_only(
    unit: &crate::spine::ComposedUnit,
    selections: &[fsl_package_base::TemporalClockSelection],
    over: Option<filament_exact::NodeKey>,
) -> Result<
    (
        Option<filament_exact::NodeKey>,
        Vec<Option<filament_exact::NodeKey>>,
    ),
    fsl_replay_base::model_check::identity::ClauseRootRefusal,
> {
    use crate::certificate::subject::{OwnClause, SubjectPackage};
    use fsl_eval::simulation::model::{ExpansionLimits, ModelCheckInput, ModelSimulationRequest};
    use fsl_package_base::{
        internal::{emission_graph_from_parts, emission_identity},
        wire_id::WireGraph,
        AnalysisEmission, ClosureProvision, EmissionIdentityKind, EmitRefusal, PackageProvision,
    };

    let node = declaration(unit);
    let claim = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
    let limits = crate::spine::SpineLimits::default();
    let simulation = ModelSimulationRequest {
        input: ModelCheckInput::source(&unit.package),
        packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
        snapshots: &Default::default(),
        initial: vec![],
        universes: vec![],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.model,
            observation: Default::default(),
            expansion: ExpansionLimits { max_candidates: 1 },
            emit: limits.package.emit(),
        },
    };
    let package_wire: Json = serde_json::from_slice(unit.emitted.bytes())
        .expect("the emitted package is canonical JSON");
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let graph = emission_graph_from_parts(
        WireGraph::of_package_value(&package_wire, bounds, storage).expect("the genuine graph"),
        Default::default(),
        vec![(
            claim.clone(),
            emission_identity(EmissionIdentityKind::Temporal, over),
            0,
        )],
    );
    let provision = PackageProvision::new(
        AnalysisEmission::GraphOnly {
            graph,
            refusal: EmitRefusal::ProtocolResultsRequired,
        },
        ClosureProvision::default(),
    );
    let root = crate::exec_fixture::Root::new();
    let exec = root.ctx();
    super::reading::over_for_run(
        &simulation,
        &SubjectPackage::Source {
            package: &unit.package,
            read: None,
        },
        &OwnClause::Source(node),
        &claim,
        selections,
        &exec,
        Some(&provision),
    )
}

#[trace("FR-621-AC-31", "FR-337-AC-5")]
#[test]
fn graph_only_identity_cannot_omit_or_substitute_the_checked_over_parameter() {
    let unit = fixture(INFINITE, "on origin", "always holds(c.level <= 3)");
    let node = declaration(&unit);
    let claim = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
    let checked = node.over().clone();
    assert_ne!(&checked, claim.node());
    assert_eq!(
        resolve_graph_only(&unit, &[], Some(checked.clone()))
            .expect("correct parameter")
            .0,
        Some(checked)
    );
    let omitted = resolve_graph_only(&unit, &[], None);
    let substituted = resolve_graph_only(&unit, &[], Some(claim.node().clone()));
    assert!(
        omitted.is_err() && substituted.is_err(),
        "unbound graph identities accepted: omitted {omitted:?}, substituted {substituted:?}"
    );
}

#[trace("FR-621-AC-31")]
#[test]
fn graph_only_identity_cannot_claim_an_unselected_event_clock_is_available() {
    let unit = fixture(EVENT, "on origin", "eventually[0,2] holds(c.level = 1)");
    let over = declaration(&unit).over().clone();
    assert!(matches!(
        resolve_graph_only(&unit, &[], Some(over)),
        Err(fsl_replay_base::model_check::identity::ClauseRootRefusal::Unresolved(_))
    ));
}

#[trace("FR-621-AC-31", "FR-337-AC-5")]
#[test]
fn graph_only_identity_cannot_claim_a_malformed_clock_is_available() {
    let (unit, mut selections) =
        fixture_with_selections(EVENT, "on origin", "eventually[0,2] holds(c.level = 1)");
    let over = declaration(&unit).over().clone();
    let resolved = resolve_graph_only(&unit, &selections, Some(over.clone()))
        .expect("the admitted event clock is available");
    assert_eq!(resolved.0.as_ref(), Some(&over));
    for selection in &mut selections {
        selection.clock = filament_contract_model::ClockConfiguration::EventPosition {
            sequence_authority: "".into(),
        };
    }
    assert!(matches!(
        resolve_graph_only(&unit, &selections, Some(over)),
        Err(fsl_replay_base::model_check::identity::ClauseRootRefusal::Unresolved(_))
    ));
}
