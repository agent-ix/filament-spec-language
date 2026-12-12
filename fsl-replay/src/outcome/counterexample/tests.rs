// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Integer, Origin, Role, Undefined};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::StateKey;
use ix_trace_rs::trace;

use super::*;
use crate::model_check::counterexample::{Lasso, UndefinedSite};
use crate::refinement::RefinementFailure;
use filament_exact::NodeKey;

fn rational(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator))
        .expect("a nonzero denominator")
}

fn key(index: usize) -> StateKey {
    StateKey::from_canonical_bytes(format!("[{index},[]]").into_bytes())
}

#[trace("FR-217-AC-11")]
#[test]
fn raw_protocol_step_retains_claimed_members_without_native_execution() {
    let transition = json!({"type":"protocol-transition", "step":"event", "record":{"ok":true}});
    let mut wrapper = json!({"transition":transition, "post_state":{"key":"WzAsW11d"}});
    for send_record in [None, Some(Json::Null), Some(json!({"ok":false}))] {
        if let Some(record) = &send_record {
            wrapper["send_record"] = record.clone();
        } else {
            wrapper
                .as_object_mut()
                .expect("wrapper")
                .remove("send_record");
        }
        let step = read_protocol_step(&wrapper, "/lifecycle/prefix/3").expect("raw step shape");
        assert_eq!(step.pointer(), "/lifecycle/prefix/3");
        assert_eq!(step.transition(), &transition);
        assert_eq!(step.send_record(), send_record.as_ref());
        assert_eq!(step.post_state().as_bytes(), b"[0,[]]");
    }
}

#[trace("FR-217-AC-11")]
#[test]
fn raw_protocol_step_refuses_wrapper_and_state_shape_at_the_original_pointer() {
    let valid =
        json!({"transition":{"type":"protocol-transition"}, "post_state":{"key":"WzAsW11d"}});
    let changed = |member: &str, replacement: Json| {
        let mut value = valid.clone();
        value[member] = replacement;
        value
    };
    let missing = |member: &str| {
        let mut value = valid.clone();
        value.as_object_mut().expect("wrapper").remove(member);
        value
    };
    for (value, cause, suffix) in [
        (Json::Null, "wrong-value-kind", ""),
        (missing("transition"), "missing-member", "/transition"),
        (missing("post_state"), "missing-member", "/post_state"),
        (changed("extra", json!(true)), "unknown-member", "/extra"),
        (
            changed("transition", json!([])),
            "wrong-value-kind",
            "/transition",
        ),
        (
            changed("transition", json!({})),
            "missing-member",
            "/transition/type",
        ),
        (
            changed("transition", json!({"type":7})),
            "wrong-value-kind",
            "/transition/type",
        ),
        (
            changed("post_state", json!({})),
            "missing-member",
            "/post_state/key",
        ),
        (
            changed("post_state", json!({"key":7})),
            "wrong-value-kind",
            "/post_state/key",
        ),
        (
            changed("post_state", json!({"key":"!"})),
            "invalid-value",
            "/post_state/key",
        ),
        (
            changed("post_state", json!({"key":"WzAsW11d","extra":0})),
            "unknown-member",
            "/post_state/extra",
        ),
    ] {
        assert_eq!(
            read_protocol_step(&value, "/lifecycle/prefix/3").expect_err("malformed wrapper"),
            TemporalCounterexampleReadRefusal::MalformedWire {
                cause,
                pointer: format!("/lifecycle/prefix/3{suffix}"),
            }
        );
    }
    for alphabet in [
        "delay",
        "closure-stutter",
        "terminal-stutter",
        "model-transition",
    ] {
        let wrapper = changed("transition", json!({"type":alphabet}));
        assert_eq!(
            read_protocol_step(&wrapper, "/lifecycle/prefix/3").expect_err("foreign alphabet"),
            TemporalCounterexampleReadRefusal::TraceAlphabet {
                pointer: "/lifecycle/prefix/3/transition/type".to_owned(),
            }
        );
    }
}

#[trace("FR-217-AC-11")]
#[test]
fn owned_protocol_step_polls_after_invalid_post_state() {
    let mut budget = crate::reference_codec::tests::Budget::new(4096, 4096);
    let cancel = filament_exact::Cancel::new();
    let saw_key_path = std::cell::Cell::new(false);
    let polled = std::cell::Cell::new(false);
    let mut work = |_: usize| Ok::<(), crate::NativeProtocolPrefixRefusal>(());
    let mut join = |parts: &[&str], token: Option<&str>| {
        let path = format!("{}{}", parts.join(""), token.unwrap_or_default());
        if path == "/prefix/0/post_state/key" {
            saw_key_path.set(true);
        }
        Ok::<_, crate::NativeProtocolPrefixRefusal>(path)
    };
    let result = read_protocol_step_owned_with_budget(
        json!({"transition":{"type":"protocol-transition"}, "post_state":{}}),
        "/prefix/0".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &cancel,
        &mut work,
        &mut join,
        &mut || {
            assert!(saw_key_path.get());
            polled.set(true);
            Ok::<_, crate::NativeProtocolPrefixRefusal>(())
        },
    );

    assert!(matches!(
        result,
        Err(crate::NativeProtocolPrefixRefusal::StepWire(
            TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "missing-member",
                pointer,
            }
        )) if pointer == "/prefix/0/post_state/key"
    ));
    assert!(polled.get());
}

#[trace("FR-895-AC-57")]
#[test]
fn owned_protocol_step_charges_remaining_members_after_transition_removal() {
    let mut budget = crate::reference_codec::tests::Budget::new(4096, 4096);
    let cancel = filament_exact::Cancel::new();
    let last_work_charge = std::cell::Cell::new(0);
    let mut work = |units: usize| {
        last_work_charge.set(units);
        Ok::<(), crate::NativeProtocolPrefixRefusal>(())
    };
    let mut join = |parts: &[&str], token: Option<&str>| {
        Ok::<_, crate::NativeProtocolPrefixRefusal>(format!(
            "{}{}",
            parts.join(""),
            token.unwrap_or_default()
        ))
    };
    let result = read_protocol_step_owned_with_budget(
        json!({
            "transition":{"type":"protocol-transition"},
            "post_state":{"key":"WzAsW11d"}
        }),
        "/prefix/0".to_owned(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &cancel,
        &mut work,
        &mut join,
        &mut || Ok::<_, crate::NativeProtocolPrefixRefusal>(()),
    );

    result.expect("valid owned protocol step");
    assert_eq!(last_work_charge.get(), 36);
}

#[trace("FR-895-AC-57")]
#[test]
fn owned_protocol_step_preserves_cancellation_cause_on_final_poll() {
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let mut budget = crate::reference_codec::tests::Budget::new(4096, 4096);
        let cancel = filament_exact::Cancel::new();
        let polls = std::cell::Cell::new(0);
        let mut work = |_: usize| Ok::<(), crate::NativeProtocolPrefixRefusal>(());
        let mut join = |parts: &[&str], token: Option<&str>| {
            Ok::<_, crate::NativeProtocolPrefixRefusal>(format!(
                "{}{}",
                parts.join(""),
                token.unwrap_or_default()
            ))
        };
        let result = read_protocol_step_owned_with_budget(
            json!({
                "transition":{"type":"protocol-transition"},
                "post_state":{"key":"WzAsW11d"}
            }),
            "/prefix/0".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut budget,
            &cancel,
            &mut work,
            &mut join,
            &mut || {
                polls.set(polls.get() + 1);
                if polls.get() == 2 {
                    cancel.cancel(cause);
                }
                if cancel.poll() {
                    return Err(crate::NativeProtocolPrefixRefusal::Cancelled(
                        cancel.tripped().expect("poll recorded cancellation cause"),
                    ));
                }
                Ok(())
            },
        );

        assert!(matches!(
            result,
            Err(crate::NativeProtocolPrefixRefusal::Cancelled(actual)) if actual == cause
        ));
        assert_eq!(polls.get(), 2);
    }
}

#[trace("FR-217-AC-11")]
#[test]
fn protocol_counterexample_uses_the_same_raw_step_reader_and_numeric_selector() {
    let wrapper = json!({"transition":{"type":"protocol-transition","step":"event"},
            "post_state":{"key":"WzAsW11d"}, "send_record":{"value":true}});
    let mut document = json!({
        "trace":"model", "kind":"deadlock", "initial_state":7,
        "prefix":[wrapper], "loop":[], "over_binding":null,
        "fairness":[], "interval":null, "trace_position":0,
        "subject":{"type":"protocol-subject", "protocol":"P",
            "over":{"type":"reference","universe":"u","object_type":"Cell","identity":"x"},
            "roles":{}}
    });
    let read = read_protocol_counterexample(&document).expect("counterexample shape");
    assert_eq!(read.document(), &document);
    assert_eq!(read.initial_state, 7);
    assert_eq!(read.steps.len(), 1);
    let step = read_protocol_step(&document["prefix"][0], "/prefix/0").expect("same wrapper");
    assert_eq!(read.steps[0].pointer(), step.pointer());
    assert_eq!(read.steps[0].transition(), step.transition());
    assert_eq!(read.steps[0].send_record(), step.send_record());
    assert_eq!(read.steps[0].post_state(), step.post_state());
    document["prefix"][0]["extra"] = json!(true);
    assert_eq!(
        read_protocol_counterexample(&document).expect_err("bad legacy wrapper"),
        read_protocol_step(&document["prefix"][0], "/prefix/0").expect_err("same refusal")
    );
    document["prefix"][0]
        .as_object_mut()
        .expect("wrapper")
        .remove("extra");
    for selector in [json!(-1), json!("7"), json!({"key":"WzAsW11d"})] {
        document["initial_state"] = selector;
        assert_eq!(
            read_protocol_counterexample(&document).expect_err("not a numeric selector"),
            TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "wrong-value-kind",
                pointer: "/initial_state".to_owned()
            }
        );
    }
}

#[test]
fn randomized_scheduler_writer_refuses_fewer_than_two_choices() {
    let one = [(crate::ProductAction::TerminalStutter, rational(1, 1))];
    assert!(randomized_scheduler_wire_entry(&key(0), &one, &[]).is_err());
    assert!(randomized_scheduler_wire_entry(&key(0), &[], &[]).is_err());
}

#[test]
fn randomized_scheduler_writer_spells_the_witness_entry_shape() {
    let entry = randomized_scheduler_wire_entry(
        &key(0),
        &[
            (crate::ProductAction::TerminalStutter, rational(1, 3)),
            (crate::ProductAction::UnitDelay, rational(2, 3)),
        ],
        &[],
    )
    .expect("randomized entry is spellable");
    assert_eq!(
        entry["state"],
        state(&key(0)).expect("state key is spellable")
    );
    let alternatives = entry["choice"]["choices"]
        .as_array()
        .expect("randomized choice contains alternatives");
    assert_eq!(entry["choice"]["type"], "randomized");
    assert_eq!(alternatives.len(), 2);
    assert_eq!(
        alternatives[0]["choice"],
        serde_json::from_slice::<Json>(
            &crate::ProductAction::TerminalStutter
                .to_bytes()
                .expect("terminal choice is canonical"),
        )
        .expect("terminal choice is JSON"),
    );
    assert_eq!(
        alternatives[0]["probability"],
        json!({"numerator": "1", "denominator": "3"}),
    );
    assert_eq!(
        alternatives[1]["choice"],
        serde_json::from_slice::<Json>(
            &crate::ProductAction::UnitDelay
                .to_bytes()
                .expect("delay choice is canonical"),
        )
        .expect("delay choice is JSON"),
    );
    assert_eq!(
        alternatives[1]["probability"],
        json!({"numerator": "2", "denominator": "3"}),
    );
}

fn step(index: usize) -> ModelStep {
    ModelStep {
        transition: ModelTransition::new(
            format!(r#"{{"name":"s{index}"}}"#),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition"),
        post_state: key(index),
        delay: None,
    }
}

/// FSpec FR-331 `State`, FR-400: a hyper step's `post_state` is the
/// State object. `[1,[]]` is `WzEsW11d` in unpadded base64url.
#[trace("FSpec-FR-400")]
#[test]
fn a_hyper_step_writes_its_post_state_as_a_state_object() {
    let counterexample = crate::HyperCounterexample {
        kind: crate::HyperCounterexampleKind::Closed,
        instance: Vec::new(),
        traces: vec![crate::HyperTrace {
            variable: "a".to_owned(),
            alias: "M".to_owned(),
            initial: 0,
            steps: vec![crate::HyperStep::Model(step(1))],
            results: Vec::new(),
            marks: Vec::new(),
        }],
        trace_position: 0,
    };
    let wire = hyper_counterexample_wire(&counterexample, None).expect("spelled");
    assert_eq!(
        wire["traces"][0]["steps"][0]["post_state"],
        json!({"key": "WzEsW11d"})
    );
}

/// FSpec FR-400 `UndefinedEvaluation`: `where.state_keys` is one State
/// object per component. `[1,[]]` is `WzEsW11d` and `[2,[]]` is
/// `WzIsW11d`.
#[trace("FSpec-FR-400")]
#[test]
fn a_hyper_undefined_locus_writes_state_objects() {
    let counterexample = crate::HyperCounterexample {
        kind: crate::HyperCounterexampleKind::Undefined(crate::HyperUndefined {
            position: 0,
            state_keys: vec![key(1), key(2)],
            variables: vec![
                ("a".to_owned(), "M".to_owned()),
                ("b".to_owned(), "M".to_owned()),
            ],
            locus: crate::HyperLocus::RelationBody,
            transition: None,
            cause: fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero),
        }),
        instance: Vec::new(),
        traces: Vec::new(),
        trace_position: 0,
    };
    let wire = hyper_counterexample_wire(&counterexample, Some(&claim())).expect("spelled");
    assert_eq!(
        wire["undefined"]["where"]["state_keys"],
        json!([{"key": "WzEsW11d"}, {"key": "WzIsW11d"}])
    );
}

/// FSpec FR-712 timed state-graph paths retain the chosen exact delay
/// before each discrete step. Untimed paths keep the FR-393 shape.
#[test]
fn a_timed_graph_step_carries_its_exact_delay() {
    let mut found = step(1);
    found.delay = Some(rational(3, 2));

    assert_eq!(
        serde_json::to_value(graph_step(&found)).expect("spelled"),
        json!({
            "type": "step",
            "transition": {"type": "transition", "operation": r#"{"name":"s1"}"#, "receiver": null, "arguments": []},
            "post_state": {"key": "WzEsW11d"},
            "delay": {"numerator": "3", "denominator": "2"},
        })
    );
}

// A temporal step with a reference receiver and argument: `c1` is written
// 6331 (FSpec FR-181) and reads back as `c1`.
#[trace("TC-1160", "FR-267-AC-32")]
#[test]
fn a_counterexample_reference_identity_reads_back_as_written() {
    let reference = r#"{"identity":"c1","type":"reference"}"#;
    let mut found = counterexample(1, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    found.prefix[0].transition = ModelTransition::new(
        r#""tick""#.to_owned(),
        Some(reference.to_owned()),
        vec![reference.to_owned()],
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical identity");
    let wire = temporal_wire(&found, None, None).expect("lasso spelling");
    let step = &wire["loop"][0]["transition"];
    assert_eq!(step["receiver"]["identity"], "6331");
    assert_eq!(step["arguments"][0]["identity"], "6331");
    let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
    assert_eq!(read.prefix[0].transition, found.prefix[0].transition);
}

// A task step's `release` and `source_transition` are source transitions:
// `a` is written 61 and `b` 62.
#[trace("TC-1160", "FR-267-AC-32")]
#[test]
fn task_transition_wire_writes_reference_identities_as_hex() {
    let source = |identity: &str| {
        ModelTransition::new(
            r#""tick""#.to_owned(),
            Some(format!(r#"{{"identity":"{identity}","type":"reference"}}"#)),
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical identity")
    };
    let written = task_transition_wire(&TaskTransitionIdentity {
        action: crate::TaskTransitionAction::Release,
        task_set: "S".to_owned(),
        task: "T".to_owned(),
        job: 0,
        slot: 0,
        generation: 0,
        release: source("a"),
        source_transition: Some(source("b")),
        demand: rational(2, 1),
        jitter: rational(0, 1),
        deadline: rational(1, 1),
        priority: None,
        budget_delta: None,
    })
    .expect("spelled task step");
    assert_eq!(written["release"]["receiver"]["identity"], "61");
    assert_eq!(written["source_transition"]["receiver"]["identity"], "62");
}

/// FR-120-AC-39 (TC-471): an operation string spelled like a JSON literal
/// or array is a name, an identity text keeps its reading, and any other
/// member, an object among them, is refused.
#[trace("TC-471", "FR-120-AC-39")]
#[test]
fn a_counterexample_operation_spelled_like_a_literal_is_a_name() {
    let mut found = counterexample(1, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let wire = temporal_wire(&found, None, None).expect("lasso spelling");
    let read = |operation: Json| {
        let mut written = wire.clone();
        written["loop"][0]["transition"]["operation"] = operation;
        read_temporal_counterexample::<ModelTransition>(&written)
            .map(|read| read.prefix[0].transition.operation().to_owned())
    };
    for name in ["tick", "true", "false", "null", "1", "[1]", "ix://a/b/C/d"] {
        assert_eq!(read(json!(name)).expect("a name"), format!("\"{name}\""));
    }
    assert_eq!(
        read(json!(r#"{"name":"s1"}"#)).expect("an identity"),
        r#"{"name":"s1"}"#.to_owned()
    );
    for other in [
        json!({"name": "s1"}),
        json!(true),
        json!(1),
        json!([1]),
        json!(null),
    ] {
        assert_eq!(
            read(other),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "wrong-value-kind",
                pointer: "/loop/0/transition/operation".to_owned(),
            })
        );
    }
    for empty in [json!(""), json!(r#""""#)] {
        assert_eq!(
            read(empty),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/loop/0/transition/operation".to_owned(),
            })
        );
    }
    for (member, replacement, cause) in [
        ("receiver", None, "missing-member"),
        ("arguments", None, "missing-member"),
        ("receiver", Some(json!(1)), "wrong-value-kind"),
    ] {
        let mut written = wire.clone();
        let members = written["loop"][0]["transition"]
            .as_object_mut()
            .expect("a transition");
        match replacement {
            Some(replacement) => members.insert(member.to_owned(), replacement),
            None => members.remove(member),
        };
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&written).map(|read| read.prefix.len()),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause,
                pointer: format!("/loop/0/transition/{member}"),
            })
        );
    }
}

/// FR-120-AC-40 (TC-471): the temporal counterexample writes a source
/// step's declaration identity text as its `node` URI and a name identity
/// as the bare name. The reader of the checked package restores the
/// declaration identity text, refuses a URI the package has no operation
/// for, and the context-free reader reads the URI as a name.
#[trace("TC-471", "FR-120-AC-40")]
#[test]
fn a_temporal_source_step_keeps_its_declaration_identity() {
    let object = r#"{"node":"ix://test/counters/Counter/increment","package":"test/counters"}"#;
    let uri = "ix://test/counters/Counter/increment";
    let package = OperationIdentities::from_identity_texts([object]);
    let other = OperationIdentities::from_identity_texts([
        r#"{"node":"ix://test/counters/Counter/reset","package":"test/counters"}"#,
    ]);
    for (identity, written, blind) in [
        (object, uri, r#""ix://test/counters/Counter/increment""#),
        (r#""tick""#, "tick", r#""tick""#),
    ] {
        let mut found = counterexample(1, CounterexampleKind::Formula);
        found.prefix[0].transition = ModelTransition::new(
            identity.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition");
        found.lasso = Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        let wire = temporal_wire(&found, None, None).expect("lasso spelling");
        assert_eq!(wire["loop"][0]["transition"]["operation"], written);
        let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
        assert_eq!(read.prefix[0].transition.operation(), blind);
        let restored = read_temporal_counterexample_in::<ModelTransition>(&wire, &package)
            .expect("the package restores");
        assert_eq!(restored.prefix[0].transition.operation(), identity);
    }
    let mut found = counterexample(1, CounterexampleKind::Formula);
    found.prefix[0].transition = ModelTransition::new(
        object.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical transition");
    let wire = temporal_wire(&found, None, None).expect("spelling");
    assert_eq!(
        read_temporal_counterexample_in::<ModelTransition>(&wire, &other),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "invalid-value",
            pointer: "/prefix/0/transition/operation".to_owned(),
        }),
        "a URI the checked package has no operation for is refused"
    );
}

/// FR-120-AC-41 (TC-471): a scheduled identity of a witness scheduler
/// writes its `node` URI, and a name identity as the bare name.
#[trace("TC-471", "FR-120-AC-41")]
#[test]
fn a_scheduled_identity_writes_operation_by_the_one_rule() {
    let object = r#"{"node":"ix://a/b/C/d","package":"a/b"}"#;
    for (identity, written) in [(object, "ix://a/b/C/d"), (r#""tick""#, "tick")] {
        let scheduled = fsl_eval::simulation::model::ScheduledIdentity {
            operation: identity.to_owned(),
            receiver: filament_exact::ObjectReference::new(
                crate::test_support::fixture_universe(1),
                crate::test_support::fixture_effective(2),
                filament_exact::ObjectId::new("n").expect("a key"),
            ),
            arguments: Vec::new(),
        };
        let wire = serde_json::to_value(
            scheduled_transition(&scheduled, &|_| None).expect("no argument to encode"),
        )
        .expect("JSON");
        assert_eq!(wire["type"], "transition");
        assert_eq!(wire["operation"], written, "{identity}");
    }
}

#[trace("FR-267-AC-32", "FR-201-AC-81", "FR-202-AC-3")]
#[test]
fn probabilistic_bindings_write_the_actual_reference_identity_as_hex() {
    for (identity, expected) in [("m", "6d"), ("é", "c3a9"), ("6d", "3664")] {
        let bound = ObjectReference::new(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            filament_exact::ObjectId::new(identity).unwrap(),
        );
        let raw = engine_reference(&bound).unwrap();
        let written = binding_wire(Some(&bound)).unwrap();
        assert_eq!(written["identity"], expected);
        assert_eq!(written["object_type"], raw["object_type"]);
        assert_eq!(written["universe"], raw["universe"]);
    }
    assert_eq!(binding_wire(None).unwrap(), Json::Null);
}

/// FR-741-AC-7: the receiver of a scheduled identity is written as the
/// FR-181 reference with the lowercase hexadecimal identity, not the key
/// text.
#[trace("TC-2066", "FR-741-AC-7")]
#[test]
fn a_scheduled_receiver_is_written_as_the_hex_reference() {
    let scheduled = fsl_eval::simulation::model::ScheduledIdentity {
        operation: r#""tick""#.to_owned(),
        receiver: filament_exact::ObjectReference::new(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            filament_exact::ObjectId::new("n").expect("a key"),
        ),
        arguments: vec![Value::Reference(filament_exact::ObjectReference::new(
            crate::test_support::fixture_universe(1),
            crate::test_support::fixture_effective(2),
            filament_exact::ObjectId::new("o").expect("a key"),
        ))],
    };
    let wire = serde_json::to_value(
        scheduled_transition(&scheduled, &fsl_eval::simulation::model::value_json)
            .expect("the argument encodes"),
    )
    .expect("JSON");
    assert_eq!(wire["receiver"]["type"], "reference", "{wire}");
    assert_eq!(wire["receiver"]["identity"], "6e", "{wire}");
    let typed = typed_reference(&ObjectReference::new(
        crate::test_support::fixture_universe(1),
        crate::test_support::fixture_effective(2),
        filament_exact::ObjectId::new("n").expect("a key"),
    ))
    .expect("spelled");
    assert_eq!(wire["receiver"], typed, "{wire}");
    // The argument is respelled once: `o` is 0x6f, not the hex of "6f".
    assert_eq!(wire["arguments"][0]["identity"], "6f", "{wire}");
}

fn counterexample(steps: usize, kind: CounterexampleKind) -> TemporalCounterexample {
    TemporalCounterexample {
        initial_state: 0,
        prefix: (1..=steps).map(step).collect(),
        over_binding: None,
        fairness: Vec::new(),
        kind,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

/// FR-364 retains the existing model arm when an unbounded task queue is
/// carried as its checked continuation.
#[trace(
    "FR-237-AC-7",
    "FR-237-AC-10",
    "FR-237-AC-11",
    "FR-237-AC-12",
    "FR-364-AC-2"
)]
#[test]
fn task_queue_growth_uses_the_existing_model_counterexample_shape() {
    let release = step(1).transition;
    let source_release = task_source_transition_wire(&release).expect("source transition");
    let one = json!({"base": 0, "cycle_stride": 0, "cohort_stride": 0});
    let one_rational = json!({
        "base": {"numerator": "0", "denominator": "1"},
        "cycle_stride": {"numerator": "0", "denominator": "1"},
        "cohort_stride": {"numerator": "0", "denominator": "1"}
    });
    let job = json!({
        "ref": "G",
        "taskset": "S",
        "task": "t",
        "occurrence": one,
        "generation": one,
        "queue_position": one,
        "demand": {"numerator": "2", "denominator": "1"},
        "remaining": {"numerator": "2", "denominator": "1"},
        "activation_offset": one_rational,
        "deadline_offset": one_rational,
        "jitter": {"numerator": "0", "denominator": "1"},
        "priority": 1,
        "allowance": {"numerator": "2", "denominator": "1"},
        "status": "ready"
    });
    let queue_word = json!({
        "cycle_offset": 0,
        "block_offset": 0,
        "prefix": [],
        "growth_block": [job],
        "suffix": []
    });
    let missed_job = TaskTransitionIdentity {
        action: crate::TaskTransitionAction::DeadlineMiss,
        task_set: "S".to_owned(),
        task: "t".to_owned(),
        job: 0,
        slot: 0,
        generation: 0,
        release: release.clone(),
        source_transition: None,
        demand: rational(2, 1),
        jitter: rational(0, 1),
        deadline: rational(1, 1),
        priority: Some(1),
        budget_delta: None,
    };
    let task_counterexample = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![ModelStep {
            transition: TaskProductTransition::Task(Box::new(missed_job.clone())),
            post_state: key(1),
            delay: Some(rational(1, 1)),
        }],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let mut activation = missed_job.clone();
    activation.action = crate::TaskTransitionAction::Activate;
    activation.source_transition = Some(release.clone());
    let readable_counterexample = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![
            ModelStep {
                transition: TaskProductTransition::Task(Box::new(activation)),
                post_state: key(0),
                delay: Some(rational(0, 1)),
            },
            task_counterexample.prefix[0].clone(),
            ModelStep {
                transition: TaskProductTransition::Source(step(2).transition),
                post_state: key(2),
                delay: Some(rational(1, 1)),
            },
        ],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 2,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let readable_wire = task_temporal_wire(&readable_counterexample, None, None)
        .expect("activation, miss and loop use the task-product alphabet");
    let independently_read = read_task_temporal_counterexample(&readable_wire)
        .expect("the task-product document reads without a typed expectation");
    assert_eq!(
        task_temporal_wire(&independently_read, None, None)
            .expect("independently read task trace rewrites losslessly"),
        readable_wire
    );
    let admitted = read_temporal_counterexample::<TaskProductTransition>(&readable_wire)
        .expect("the typed task counterexample reads back");
    assert_eq!(
        task_temporal_wire(&admitted, None, None).expect("rewritten task trace"),
        readable_wire
    );

    let mut unknown_member = readable_wire.clone();
    unknown_member["prefix"][1]["transition"]["phase"] = json!("hi");
    assert_eq!(
        read_task_temporal_counterexample(&unknown_member),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: "/prefix/1/transition/phase".to_owned(),
        })
    );
    let mut alphabet_then_malformed = readable_wire.clone();
    alphabet_then_malformed["prefix"][0]["transition"] = json!({"type": "other"});
    alphabet_then_malformed["prefix"][1]["transition"]["phase"] = json!("hi");
    assert_eq!(
        read_task_temporal_counterexample(&alphabet_then_malformed),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: "/prefix/1/transition/phase".to_owned(),
        })
    );
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&unknown_member),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: "/prefix/1/transition/phase".to_owned(),
        })
    );
    let mut unknown_action = readable_wire.clone();
    unknown_action["prefix"][1]["transition"]["action"] = json!("overflow");
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&unknown_action),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-variant",
            pointer: "/prefix/1/transition/action".to_owned(),
        })
    );
    let mut unexpected_delta = readable_wire.clone();
    unexpected_delta["prefix"][0]["transition"]["budget_delta"] = json!({
        "numerator": "1",
        "denominator": "1"
    });
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&unexpected_delta),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "budget-delta-presence",
            pointer: "/prefix/0/transition/budget_delta".to_owned(),
        })
    );
    let mut missing_delay = readable_wire.clone();
    missing_delay["prefix"][0]
        .as_object_mut()
        .unwrap()
        .remove("delay");
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&missing_delay),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "missing-member",
            pointer: "/prefix/0/delay".to_owned(),
        })
    );
    let mut wrong_job_kind = readable_wire.clone();
    wrong_job_kind["prefix"][0]["transition"]["job"] = json!("0");
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&wrong_job_kind),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "wrong-value-kind",
            pointer: "/prefix/0/transition/job".to_owned(),
        })
    );
    // A step outside the requested alphabet is an alphabet refusal, and
    // a shape fault anywhere wins over it.
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&readable_wire),
        Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        })
    );
    let mut malformed_before_alphabet = readable_wire.clone();
    malformed_before_alphabet["prefix"][0]["transition"]["phase"] = json!("hi");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&malformed_before_alphabet),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: "/prefix/0/transition/phase".to_owned(),
        })
    );
    let mut tampered_deadline = readable_wire.clone();
    tampered_deadline["prefix"][1]["transition"]["deadline"]["numerator"] = json!("2");
    // A well-shaped value is the replay's to check against the rebuilt
    // product, not the reader's: it reads back, and rewriting gives the
    // tampered JSON unchanged.
    let tampered_read = read_temporal_counterexample::<TaskProductTransition>(&tampered_deadline)
        .expect("a well-shaped tampered value reads");
    assert_eq!(
        task_temporal_wire(&tampered_read, None, None).expect("rewritten tampered trace"),
        tampered_deadline
    );
    let continuation = json!({
        "version": "queue-growth/v1",
        "stem": [],
        "source_entry": {"key": "AA"},
        "source_exit": {"key": "AA"},
        "clock_order": ["0"],
        "region_entry": [[{"bound": "0", "strict": false}]],
        "region_exit": [[{"bound": "0", "strict": false}]],
        "elapsed": {"numerator": "1", "denominator": "1"},
        "before": {
            "cycle_offset": 0,
            "block_offset": 0,
            "prefix": [],
            "growth_block": [job],
            "suffix": []
        },
        "after": {
            "cycle_offset": 1,
            "block_offset": 1,
            "prefix": [],
            "growth_block": [job],
            "suffix": []
        },
        "cycle": [{
            "transition": {
                "type": "task-queue-growth-transition",
                "action": "complete",
                "taskset": "S",
                "task": "t",
                "job_ref": "G",
                "occurrence": one,
                "generation": one,
                "virtual_position": one,
                "release_transition": source_release,
                "source_transition": null,
                "demand": {"numerator": "2", "denominator": "1"},
                "jitter": {"numerator": "0", "denominator": "1"},
                "deadline_offset": one_rational,
                "priority": 1
            },
            "job_ref": "G",
            "delay": {"numerator": "1", "denominator": "1"},
            "service": {"numerator": "2", "denominator": "1"},
            "ready_order": queue_word
        }],
        "iteration_shift": 1,
        "identity_map": [],
        "fresh_releases": [],
        "backlog_growth": 1
    });
    let wire = task_temporal_wire_with_queue_growth(
        &task_counterexample,
        None,
        None,
        continuation.clone(),
        0,
    )
    .expect("the typed task prefix keeps the existing FR-364 model arm");
    assert_eq!(wire["trace"], "model");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
    assert_eq!(wire["loop"], json!([]));
    assert_eq!(wire["trace_position"], 0);
    assert_eq!(wire["queue_growth"], continuation);
    assert!(wire.get("task_automaton_trace").is_none());
    let read_document = read_task_temporal_document(&wire)
        .expect("the queue-growth model arm reads as one FR-364 document");
    assert_eq!(read_document.queue_growth.as_ref(), Some(&continuation));
    assert!(read_document.counterexample.lasso.is_none());

    assert!(task_temporal_wire_with_queue_growth(
        &task_counterexample,
        None,
        None,
        wire["queue_growth"].clone(),
        1,
    )
    .is_err());
    let mut repeated_miss = task_counterexample.clone();
    repeated_miss.prefix.push(repeated_miss.prefix[0].clone());
    assert!(task_temporal_wire_with_queue_growth(
        &repeated_miss,
        None,
        None,
        wire["queue_growth"].clone(),
        0,
    )
    .is_err());
    let mut looped = task_counterexample.clone();
    looped.lasso = Some(Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    assert!(task_temporal_wire_with_queue_growth(
        &looped,
        None,
        None,
        wire["queue_growth"].clone(),
        0,
    )
    .is_err());
    let mut trailing_step = task_counterexample.clone();
    trailing_step.prefix.push(ModelStep {
        transition: TaskProductTransition::Source(step(2).transition),
        post_state: key(2),
        delay: Some(rational(0, 1)),
    });
    assert!(task_temporal_wire_with_queue_growth(
        &trailing_step,
        None,
        None,
        wire["queue_growth"].clone(),
        0,
    )
    .is_err());

    for (member, value) in [
        ("backlog_growth", json!(0)),
        ("elapsed", json!({"numerator": "2", "denominator": "1"})),
    ] {
        let mut invalid = wire["queue_growth"].clone();
        invalid[member] = value;
        assert!(
            task_temporal_wire_with_queue_growth(&task_counterexample, None, None, invalid, 0,)
                .is_err()
        );
    }
    let mut invalid_offset = wire["queue_growth"].clone();
    invalid_offset["after"]["block_offset"] = json!(0);
    assert!(task_temporal_wire_with_queue_growth(
        &task_counterexample,
        None,
        None,
        invalid_offset,
        0,
    )
    .is_err());

    let mut duplicate_destination = wire["queue_growth"].clone();
    let mapping = json!({
        "from_ref": "G",
        "from_index_start": 0,
        "from_index_end": 0,
        "to_ref": "head",
        "to_index_start": 0,
        "to_index_stride": 1,
        "cycle_shift": 1
    });
    duplicate_destination["identity_map"] = json!([mapping.clone(), mapping]);
    assert!(task_temporal_wire_with_queue_growth(
        &task_counterexample,
        None,
        None,
        duplicate_destination,
        0,
    )
    .is_err());

    let mut malformed_identity = wire["queue_growth"].clone();
    malformed_identity["identity_map"] = json!([{
        "from_ref": "G",
        "from_index_start": 0,
        "from_index_end": "past-end",
        "to_ref": "head",
        "to_index_start": 0,
        "to_index_stride": 1,
        "cycle_shift": 1
    }]);
    assert!(task_temporal_wire_with_queue_growth(
        &task_counterexample,
        None,
        None,
        malformed_identity,
        0,
    )
    .is_err());
}

/// A foreign task lasso keeps its own miss position during shape checks.
#[trace("FR-237-AC-10", "FR-237-AC-11")]
#[test]
fn foreign_task_lasso_validates_its_miss_position_before_alphabet_refusal() {
    let miss = TaskTransitionIdentity {
        action: crate::TaskTransitionAction::DeadlineMiss,
        task_set: "S".to_owned(),
        task: "t".to_owned(),
        job: 0,
        slot: 0,
        generation: 0,
        release: step(1).transition,
        source_transition: None,
        demand: rational(2, 1),
        jitter: rational(0, 1),
        deadline: rational(1, 1),
        priority: Some(1),
        budget_delta: None,
    };
    let mut activation = miss.clone();
    activation.action = crate::TaskTransitionAction::Activate;
    let task = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![
            ModelStep {
                transition: TaskProductTransition::Task(Box::new(activation)),
                post_state: key(0),
                delay: Some(rational(0, 1)),
            },
            ModelStep {
                transition: TaskProductTransition::Task(Box::new(miss)),
                post_state: key(1),
                delay: Some(rational(1, 1)),
            },
            ModelStep {
                transition: TaskProductTransition::Source(step(2).transition),
                post_state: key(2),
                delay: Some(rational(1, 1)),
            },
        ],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 2,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let wire = task_temporal_wire(&task, None, None).expect("task lasso spelling");
    assert_eq!(wire["trace_position"], 1);
    let read = read_temporal_counterexample::<TaskProductTransition>(&wire)
        .expect("the task lasso reads with its actual alphabet");
    assert_eq!(
        task_temporal_wire(&read, None, None).expect("task lasso rewrites"),
        wire
    );
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&wire),
        Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
            pointer: "/prefix/0/transition/type".to_owned(),
        })
    );
    let mut wrong_position = wire.clone();
    wrong_position["trace_position"] = json!(0);
    for refusal in [
        read_temporal_counterexample::<ModelTransition>(&wrong_position).unwrap_err(),
        read_temporal_counterexample::<TaskProductTransition>(&wrong_position).unwrap_err(),
    ] {
        assert_eq!(
            refusal,
            TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/trace_position".to_owned(),
            }
        );
    }
    let mut later_shape_fault = wire;
    later_shape_fault["loop"][0]["transition"]["phase"] = json!("hi");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&later_shape_fault),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "unknown-member",
            pointer: "/loop/0/transition/phase".to_owned(),
        })
    );
}

/// Plain and closure-only model lassos retain origin-position validation.
#[trace("FR-237-AC-10", "FR-128-AC-14")]
#[test]
fn model_lassos_validate_origin_position_with_and_without_closure_steps() {
    for closure in [false, true] {
        let mut model = counterexample(2, CounterexampleKind::Formula);
        model.lasso = Some(Lasso {
            entry: if closure { 2 } else { 1 },
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        if closure {
            model.closure_stutters.push(ClosureStutter {
                site: StepSite::Loop(0),
                post_state: key(2),
                delay: None,
            });
        }
        let wire = temporal_wire(&model, None, None).expect("model lasso spelling");
        assert_eq!(wire["trace_position"], 0);
        let read = read_temporal_counterexample::<ModelTransition>(&wire)
            .expect("model lasso reads at its origin");
        assert_eq!(
            temporal_wire(&read, None, None).expect("model lasso rewrites"),
            wire
        );
        let mut wrong_position = wire.clone();
        wrong_position["trace_position"] = json!(1);
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&wrong_position),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/trace_position".to_owned(),
            })
        );
        let mut misplaced_stutter = wire;
        misplaced_stutter["loop"]
            .as_array_mut()
            .unwrap()
            .push(json!({
                "transition": {"type": "terminal-stutter"},
                "post_state": state(&key(2)).expect("terminal state key"),
                "delay": {"numerator": "1", "denominator": "1"},
            }));
        assert_eq!(
            read_temporal_counterexample::<ModelTransition>(&misplaced_stutter),
            Err(TemporalCounterexampleReadRefusal::MalformedWire {
                cause: "invalid-value",
                pointer: "/loop/0/transition/type".to_owned(),
            })
        );
    }
}

/// FSpec FR-364-AC-15: task-transition spelling preserves a checked
/// declared priority and omits priority when the task has none.
#[trace("FSpec-FR-364-AC-15", "TC-471", "FR-120-AC-40")]
#[test]
fn task_transition_wire_preserves_optional_priority() {
    let release = ModelTransition::new(
        r#"{"name":"release"}"#.to_owned(),
        None,
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a canonical release identity");
    let identity = |priority| TaskTransitionIdentity {
        action: crate::TaskTransitionAction::Activate,
        task_set: "S".to_owned(),
        task: "T".to_owned(),
        job: 0,
        slot: 0,
        generation: 0,
        release: release.clone(),
        source_transition: Some(release.clone()),
        demand: rational(2, 1),
        jitter: rational(0, 1),
        deadline: rational(1, 1),
        priority,
        budget_delta: None,
    };

    let with_priority = task_transition_wire(&identity(Some(3))).expect("spelled task step");
    assert_eq!(with_priority["priority"], json!(3));
    assert_eq!(
        with_priority["release"]["operation"],
        r#"{"name":"release"}"#
    );

    let without_priority = task_transition_wire(&identity(None)).expect("spelled task step");
    assert!(without_priority.get("priority").is_none());
}

fn claim() -> OccurrenceKey {
    OccurrenceKey::new(
        crate::test_support::fixture_node(7),
        Origin::new(Role::new("claim"), 2),
    )
}

fn undefined_at(time: bool) -> CounterexampleKind {
    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
        site: UndefinedSite {
            position: 2,
            state_key: key(2),
            locus: UndefinedLocus::Atom(FormulaNodeId::from_arena_index(1)),
            transition: None,
            time: time.then(|| {
                Box::new(crate::model_check::counterexample::TimedPoint {
                    stamp: rational(3, 2),
                    clocks: vec![rational(1, 2)],
                })
            }),
        },
        cause: filament_eval_undefined(),
    })
}

fn filament_eval_undefined() -> fsl_eval::temporal::UndefinedCause {
    fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero)
}

/// FR-286-AC-14: a lasso writes its stem as `prefix` and its loop as
/// `loop`, split at the entry the lasso re-enters.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_lasso_splits_its_stem_from_a_non_empty_loop() {
    let mut found = counterexample(3, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 1,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
    let looped = wire["loop"].as_array().expect("a loop");
    assert_eq!(looped.len(), 2);
    assert_eq!(looped[1]["post_state"], state(&key(3)).expect("a key"));
    assert_eq!(wire["trace_position"], 0);
}

/// FR-237-AC-10: analyze only settles a refutation after its emitted
/// document matches the canonical typed trace and that trace replays.
#[trace("FR-237-AC-10")]
#[test]
fn emitted_model_trace_is_re_admitted_before_replay() {
    let found = counterexample(1, CounterexampleKind::Formula);
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert!(replay_model_trace_document(
        &wire,
        TraceAlphabet::Model,
        &OperationIdentities::default(),
        |_| Ok(true)
    )
    .expect("wire can be checked"));

    let mut changed = wire;
    changed["kind"] = json!("time-lock");
    let mut replayed = false;
    assert!(replay_model_trace_document(
        &changed,
        TraceAlphabet::Model,
        &OperationIdentities::default(),
        |_| {
            replayed = true;
            Ok(true)
        }
    )
    .is_err());
    assert!(!replayed, "mismatched wire must not reach replay");
}

/// FR-286-AC-14: a loop that is the terminal stutter appends the
/// terminal-stutter identity at the last post-state, and one at an
/// initial state has no step to repeat.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_terminal_stutter_loop_repeats_the_last_post_state() {
    let mut found = counterexample(2, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 2,
        terminal_stutter: true,
        terminal_stutter_delay: None,
    });
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(2));
    assert_eq!(
        wire["loop"],
        json!([{
            "transition": {"type": "terminal-stutter"},
            "post_state": state(&key(2)).expect("a key"),
        }])
    );
    let mut initial = counterexample(0, CounterexampleKind::Formula);
    initial.lasso = Some(Lasso {
        entry: 0,
        terminal_stutter: true,
        terminal_stutter_delay: None,
    });
    assert_eq!(
        temporal_wire(&initial, None, None),
        Err(CounterexampleWireError::Unspelled(
            "initial terminal stutter"
        ))
    );
}

/// FSpec FR-190-AC-33: over the model alphabet the terminal-stutter
/// `loop` step has no `delay`, and the reader admits it.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-33")]
#[test]
fn a_model_terminal_stutter_loop_without_a_delay_is_read() {
    let mut found = counterexample(2, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 2,
        terminal_stutter: true,
        terminal_stutter_delay: None,
    });
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert_eq!(wire["loop"][0].get("delay"), None);
    let read = read_temporal_counterexample::<ModelTransition>(&wire)
        .expect("a delay-less terminal stutter over the model alphabet");
    assert_eq!(temporal_wire(&read, None, None).expect("rewrites"), wire);
}

/// FSpec FR-190-AC-33: over a task product the same step carries a
/// `delay`, and the reader refuses it without one.
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-33")]
#[test]
fn a_task_product_terminal_stutter_loop_without_a_delay_is_refused() {
    let activation = TaskTransitionIdentity {
        action: crate::TaskTransitionAction::Activate,
        task_set: "S".to_owned(),
        task: "t".to_owned(),
        job: 0,
        slot: 0,
        generation: 0,
        release: step(1).transition,
        source_transition: None,
        demand: rational(2, 1),
        jitter: rational(0, 1),
        deadline: rational(1, 1),
        priority: Some(1),
        budget_delta: None,
    };
    let mut miss = activation.clone();
    miss.action = crate::TaskTransitionAction::DeadlineMiss;
    let task = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![
            ModelStep {
                transition: TaskProductTransition::Task(Box::new(activation)),
                post_state: key(0),
                delay: Some(rational(0, 1)),
            },
            ModelStep {
                transition: TaskProductTransition::Task(Box::new(miss)),
                post_state: key(1),
                delay: Some(rational(1, 1)),
            },
        ],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 2,
            terminal_stutter: true,
            terminal_stutter_delay: Some(rational(1, 1)),
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let mut wire = task_temporal_wire(&task, None, None).expect("task lasso spelling");
    read_temporal_counterexample::<TaskProductTransition>(&wire)
        .expect("the task lasso reads with its delay");
    wire["loop"][0]
        .as_object_mut()
        .expect("the loop step")
        .remove("delay")
        .expect("the written delay");
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&wire),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "missing-member",
            pointer: "/loop/0/delay".to_owned(),
        })
    );
}

/// FR-128-AC-14: a closure-only engine lasso is written as the sole
/// `closure-stutter` loop step at the entry state's key, with an empty
/// prefix as with a stem, and reads back for the model alphabet only.
#[trace("TC-523", "FR-128-AC-14")]
#[test]
fn a_closure_only_lasso_is_written_and_read_back_as_the_sole_loop_step() {
    let closure_lasso = |stem: usize| {
        let mut found = counterexample(stem, CounterexampleKind::Formula);
        found.lasso = Some(Lasso {
            entry: stem,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        found.closure_stutters = vec![ClosureStutter {
            site: StepSite::Loop(0),
            post_state: key(stem),
            delay: None,
        }];
        found
    };
    let empty = closure_lasso(0);
    let wire = temporal_wire(&empty, None, None).expect("an initial closure lasso is spelled");
    assert_eq!(wire["prefix"], json!([]));
    assert_eq!(
        wire["loop"],
        json!([{
            "transition": {"type": "closure-stutter"},
            "post_state": state(&key(0)).expect("a key"),
        }])
    );
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&wire),
        Ok(empty)
    );

    let stemmed = closure_lasso(1);
    let wire = temporal_wire(&stemmed, None, None).expect("spelled");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
    assert_eq!(
        wire["loop"][0]["post_state"],
        state(&key(1)).expect("a key")
    );
    let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("reads");
    assert_eq!(read.closure_stutters, stemmed.closure_stutters);
    assert_eq!(read.lasso, stemmed.lasso);
    assert!(read.closure_loop().is_some());

    // Only the model alphabet has the step.
    assert_eq!(
        read_temporal_counterexample::<TaskProductTransition>(&wire),
        Err(TemporalCounterexampleReadRefusal::TraceAlphabet {
            pointer: "/loop/0/transition/type".to_owned(),
        })
    );
}

/// FR-128-AC-14, FSpec FR-364 "Named limit": an engine lasso with a
/// closure stutter among its model steps is written without it, and a
/// position past the dropped stutter is re-indexed onto the written
/// lasso.
#[trace("TC-523", "FR-128-AC-14", "FSpec-FR-364-AC-29")]
#[test]
fn a_mixed_engine_lasso_is_written_without_its_closure_stutters() {
    let CounterexampleKind::UndefinedEvaluation(mut evaluation) = undefined_at(false) else {
        unreachable!("undefined_at builds an undefined evaluation");
    };
    evaluation.site.position = 3;
    let mut mixed = counterexample(2, CounterexampleKind::UndefinedEvaluation(evaluation));
    // Product steps: s1, closure, s2: the closure stutter stands at step 1.
    mixed.closure_stutters = vec![ClosureStutter {
        site: StepSite::Prefix(1),
        post_state: key(1),
        delay: None,
    }];
    assert_eq!(mixed.written_position(1), 1);
    assert_eq!(mixed.written_position(2), 1, "a position past the stutter");
    assert_eq!(mixed.written_position(3), 2);
    let wire = temporal_wire(&mixed, None, Some(&claim())).expect("spelled");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(2));
    assert_eq!(wire["kind"]["where"]["position"], 2);
    assert_eq!(wire["trace_position"], 2);
}

fn fairness_member(
    kind: filament_semantic_value::fairness::FairnessKind,
    name: &str,
) -> FairnessConstraint {
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessOperation};
    FairnessConstraint::new(
        kind,
        FairnessOperation::new(
            filament_exact::EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new("fixture", "T"),
            ),
            name.to_owned(),
        ),
        FairnessGranularity::Each,
    )
}

/// FR-237-AC-14: a fair lasso reads back as written, its fairness
/// members included, and a changed member is refused at its own pointer.
#[trace("FR-237-AC-14")]
#[test]
fn a_fair_lasso_reads_back_as_written() {
    use filament_semantic_value::fairness::FairnessKind;
    let mut found = counterexample(3, CounterexampleKind::Formula);
    found.lasso = Some(Lasso {
        entry: 1,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    found.fairness = vec![
        fairness_member(FairnessKind::Weak, "go"),
        fairness_member(FairnessKind::Strong, "stop"),
    ];
    let wire = temporal_wire(&found, None, None).expect("spelled");
    let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("read");
    assert_eq!(read, found);
    assert_eq!(temporal_wire(&read, None, None).expect("rewrites"), wire);

    let mut unknown = wire.clone();
    unknown["fairness"][1]["kind"] = json!("eventual");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&unknown),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "invalid-value",
            pointer: "/fairness/1".to_owned(),
        })
    );
    let mut scalar = wire;
    scalar["fairness"] = json!("weak");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&scalar),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "wrong-value-kind",
            pointer: "/fairness".to_owned(),
        })
    );
}

/// FR-237-AC-14: a timed time-lock reads back with its step delays and
/// `final_delay`; the delay is refused on any other kind or when it is
/// not a rational.
#[trace("FR-237-AC-14")]
#[test]
fn a_timed_time_lock_reads_back_as_written() {
    let mut found = counterexample(2, CounterexampleKind::TimeLock);
    found.prefix[0].delay = Some(rational(0, 1));
    found.prefix[1].delay = Some(rational(1, 4));
    found.final_delay = Some(rational(3, 2));
    let wire = temporal_wire(&found, None, None).expect("spelled");
    let read = read_temporal_counterexample::<ModelTransition>(&wire).expect("read");
    assert_eq!(read, found);

    let mut deadlock = wire.clone();
    deadlock["kind"] = json!("deadlock");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&deadlock),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "invalid-value",
            pointer: "/final_delay".to_owned(),
        })
    );
    let mut unit = wire;
    unit["final_delay"] = json!({"numerator": "3", "denominator": "0"});
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&unit),
        Err(TemporalCounterexampleReadRefusal::MalformedWire {
            cause: "invalid-value",
            pointer: "/final_delay".to_owned(),
        })
    );
    let deadlock = counterexample(1, CounterexampleKind::Deadlock);
    let wire = temporal_wire(&deadlock, None, None).expect("spelled");
    assert_eq!(
        read_temporal_counterexample::<ModelTransition>(&wire).expect("read"),
        deadlock
    );
}

/// FR-286-AC-14: a time-lock counterexample carries its `final_delay`,
/// and no other kind does.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_time_lock_carries_its_final_delay() {
    let mut found = counterexample(1, CounterexampleKind::TimeLock);
    found.final_delay = Some(rational(3, 2));
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert_eq!(wire["kind"], "time-lock");
    assert_eq!(
        wire["final_delay"],
        json!({"numerator": "3", "denominator": "2"})
    );
    assert_eq!(wire["trace_position"], Json::Null);
    let formula = temporal_wire(&counterexample(1, CounterexampleKind::Formula), None, None)
        .expect("spelled");
    assert!(formula.get("final_delay").is_none());
}

/// FR-286-AC-14: a timed step carries the delay that elapses before it.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_timed_step_carries_its_delay() {
    let mut found = counterexample(2, CounterexampleKind::Formula);
    found.prefix[1].delay = Some(rational(1, 4));
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert!(wire["prefix"][0].get("delay").is_none());
    assert_eq!(
        wire["prefix"][1]["delay"],
        json!({"numerator": "1", "denominator": "4"})
    );
}

/// FR-286-AC-14: an undefined evaluation is FSpec FR-364's envelope: the
/// item's claim is the `{node, occurrence}` locus, a timed site is
/// spelled without its clock valuation, and a counterexample with no
/// claim has no locus.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn an_undefined_evaluation_names_the_claim_as_its_locus() {
    for time in [false, true] {
        let found = counterexample(2, undefined_at(time));
        let wire = temporal_wire(&found, None, Some(&claim())).expect("spelled");
        assert_eq!(wire["kind"]["type"], "undefined-evaluation");
        assert_eq!(wire["kind"]["cause"], "division-by-zero");
        let at = &wire["kind"]["where"];
        assert_eq!(at["position"], 2);
        assert_eq!(at["state_key"], state(&key(2)).expect("a key"));
        assert_eq!(
            at["locus"]["occurrence"],
            json!({"role": "claim", "ordinal": 2})
        );
        assert!(at["locus"]["node"]["path"].is_array());
        assert!(at.get("time").is_none());
        assert_eq!(at.as_object().map(serde_json::Map::len), Some(3));
    }
    assert_eq!(
        temporal_wire(&counterexample(2, undefined_at(false)), None, None),
        Err(CounterexampleWireError::Unspelled("undefined locus"))
    );
}

/// FSpec FR-379: a `Divergence` names the constraint it violates, and one
/// without a constraint is not spelled.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_divergence_without_a_constraint_is_not_spelled() {
    let mut found = counterexample(1, CounterexampleKind::Formula);
    found.refinement = Some(RefinementFailure::Divergence {
        constraint: None,
        protocol_class: None,
    });
    assert_eq!(
        temporal_wire(&found, None, None),
        Err(CounterexampleWireError::Unspelled("divergence constraint"))
    );
}

/// FR-286: a refinement failure with a position writes the FR-379 member
/// and no other.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_refinement_failure_is_written_as_its_own_member() {
    let mut found = counterexample(1, CounterexampleKind::Formula);
    found.refinement = Some(RefinementFailure::StutterChanged { position: 1 });
    let wire = temporal_wire(&found, None, None).expect("spelled");
    assert_eq!(
        wire["refinement_failure"],
        json!({"kind": "StutterChanged", "position": "1"})
    );
}

/// FR-286: an assignment gives one value per parameter, and one that does
/// not is not spelled.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn an_assignment_that_does_not_match_its_parameters_is_not_spelled() {
    let parameter = NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("x".to_owned())],
        0,
    )
    .expect("a node");
    let types = filament_semantic_value::declaration::TypeEnvironment::default();
    let one = [Value::Integer(Integer::from(1_i64))];
    let wire = assignments_wire(std::slice::from_ref(&parameter), &one, &types, &[])
        .expect("one value per parameter");
    assert_eq!(
        wire["values"][0]["value"],
        json!({"type": "integer", "value": "1"})
    );
    for (parameters, values) in [
        (std::slice::from_ref(&parameter), &[][..]),
        (&[][..], &one[..]),
    ] {
        assert_eq!(
            assignments_wire(parameters, values, &types, &[]),
            Err(CounterexampleWireError::Unspelled("assignment arity"))
        );
    }
}

/// FSpec FR-410-AC-14 (TC-431 BP-77): the spelled sampled witness is
/// admitted by the published `SampledWitness` schema: a timed step with
/// both racers' delay draws (the loser's included), one with a `null`
/// choice, a reward and each run end, and an untimed step whose draw is
/// an item with no `end`; a trailing stutter step has no draw and no
/// reward.
#[trace("FSpec-FR-410-AC-14")]
#[test]
fn a_spelled_sampled_witness_is_admitted_by_the_published_schema() {
    use crate::statistical::{MeasureValue, SampledWitness, WitnessValue};
    use filament_exact::{Identifier, Value};
    use fsl_eval::simulation::model::TransitionId;
    use fsl_eval::simulation::{Draw, DrawValue, SampleEnd, SampledStep};

    let published = |path: &str| -> Json {
        let bytes = filament_specification::published_file(path).expect("FSpec publishes it");
        serde_json::from_slice(bytes).expect("the schema is JSON")
    };
    let schema = published("proposals/backend-provider-v1/schema.json");
    let definition = json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/SampledWitness",
    });
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document(
            "urn:filament:checked-package:v2".to_owned(),
            published("proposals/checked-package-v2/schema.json"),
        )
        .compile(&definition)
        .expect("the schema compiles");
    /// A subject with no declared types and no random parameter.
    struct Plain(filament_semantic_value::declaration::TypeEnvironment);
    impl super::WitnessDeclarations for Plain {
        fn typed_value(&self, value: &Value) -> Option<Json> {
            fsl_eval::simulation::model::typed_value_json(value, &self.0, &[], &[])
        }

        fn transition(&self, transition: &ModelTransition) -> Option<Json> {
            super::model_transition(transition).ok()
        }

        fn scheduled(&self, transition: &ModelTransition) -> Option<ModelTransition> {
            Some(transition.clone())
        }
    }
    let types = Plain(
        filament_semantic_value::declaration::TypeEnvironment::new(Vec::new(), Vec::new())
            .expect("the empty environment is valid"),
    );
    let identity = |name: &str| {
        ModelTransition::new(
            format!(r#""{name}""#),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a canonical transition")
    };
    let (reply, timeout) = (identity("reply"), identity("timeout"));
    let delay = |identity: &ModelTransition, choice: Option<u32>, delay: Rational| Draw {
        choice,
        value: DrawValue::Delay {
            identity: identity.clone(),
            delay,
        },
    };
    let raced = SampledStep {
        transition: TransitionId::Operation(reply.clone()),
        delay: Some(rational(1, 1)),
        post_state: key(1),
        draws: vec![
            delay(&reply, Some(0), rational(1, 1)),
            delay(&timeout, Some(1), rational(5, 2)),
        ],
        random: Vec::new(),
        probability: rational(1, 2),
        rewards: Vec::new(),
    };
    let stutter = SampledStep {
        transition: TransitionId::Stutter,
        delay: None,
        post_state: key(1),
        draws: Vec::new(),
        random: Vec::new(),
        probability: rational(1, 1),
        rewards: vec![(
            Identifier::new("cost".to_owned()).expect("a reward name"),
            Value::Integer(Integer::from(0_i64)),
        )],
    };
    let mut rewarded = raced.clone();
    rewarded.draws[1].choice = None;
    rewarded.rewards = vec![(
        Identifier::new("cost".to_owned()).expect("a reward name"),
        Value::Integer(Integer::from(1_i64)),
    )];
    let witness = |steps: Vec<SampledStep>, end: Option<SampleEnd>| SampledWitness {
        test: 0,
        trace: 3,
        steps,
        end,
        path_probability: rational(1, 2),
        value: WitnessValue::Event(false),
        wire: None,
    };
    let ends = [
        SampleEnd::TimeLock {
            state: key(2),
            stamp: rational(7, 2),
        },
        SampleEnd::Crossing(Box::new(raced.clone())),
        SampleEnd::DenseIdleTail,
        SampleEnd::Complete,
    ];
    let mut item = raced.clone();
    item.delay = None;
    item.draws = vec![Draw {
        choice: Some(0),
        value: DrawValue::Item { selected: 1 },
    }];
    let mut witnesses: Vec<SampledWitness> = ends
        .into_iter()
        .map(|end| witness(vec![raced.clone(), stutter.clone()], Some(end)))
        .collect();
    witnesses.push(witness(vec![rewarded], Some(SampleEnd::Complete)));
    witnesses.push(witness(vec![item], None));
    for witness in &witnesses {
        let written = sampled_witness_wire(witness, &types).expect("the witness has a spelling");
        let errors: Vec<String> = match compiled.validate(&written) {
            Ok(()) => Vec::new(),
            Err(errors) => errors.map(|error| error.to_string()).collect(),
        };
        assert!(
            errors.is_empty(),
            "the witness violates the schema: {errors:?}\n{written}"
        );
    }
    let first = sampled_witness_wire(&witnesses[0], &types).expect("spelled");
    assert_eq!(
        first["steps"][0]["draws"],
        json!([
            {"choice": 0, "delay": {"identity": model_transition(&reply).expect("spelled"),
                "delay": {"numerator": "1", "denominator": "1"}}},
            {"choice": 1, "delay": {"identity": model_transition(&timeout).expect("spelled"),
                "delay": {"numerator": "5", "denominator": "2"}}},
        ])
    );
    assert_eq!(first["steps"][1]["rewards"], json!([]));
    assert_eq!(
        first["end"],
        json!({"type": "time-lock", "state": state(&key(2)).expect("spelled"),
                "stamp": {"numerator": "7", "denominator": "2"}})
    );
    assert_eq!(witnesses[5].end, None);
    assert!(sampled_witness_wire(&witnesses[5], &types)
        .expect("spelled")
        .get("end")
        .is_none());

    let mut missing_horizon = witnesses[0].clone();
    missing_horizon.value = WitnessValue::Measure(MeasureValue::Censored { horizon: None });
    assert_eq!(
        sampled_witness_wire(&missing_horizon, &types)
            .expect_err("a censored measure without a finite horizon is unspelled")
            .at,
        "/value/horizon"
    );
}
