// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public transition and the explorer's canonical key describe the same choice.

use crate::fill::{concrete_sc_system, contracts, json_of, protocol};
use crate::protocol_counted_steps::{claim, Case};
use fsl_eval::simulation::protocol::StepKind;
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;
use serde_json::Value;

fn choices(members: &str, run: &str, prefix: &[StepKind], kind: StepKind) -> Vec<Value> {
    let unit = contracts("self.v <= 1") + &protocol("P", members, run, "d");
    let case = Case::new(&(unit + &claim("always[0,1] holds(k.v >= 0)")));
    let subject = case.subject("P");
    let system = concrete_sc_system(&subject);
    let mut state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial")
        .remove(0);
    for wanted in prefix {
        state = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("prefix")
            .successors
            .into_iter()
            .find(|(step, _)| step.kind() == *wanted)
            .expect("enabled step")
            .1;
    }
    system
        .successors(&state, &mut crate::route::TestRoot::new().exec())
        .expect("choice")
        .successors
        .into_iter()
        .filter(|(step, _)| step.kind() == kind)
        .map(|(step, _)| {
            if kind == StepKind::Recommend {
                assert!(matches!(
                    step.anchor(),
                    fsl_eval::simulation::protocol::PositionAnchor::Protocol {
                        step: StepKind::Recommend,
                        node: Some("Main/Advise"),
                        ..
                    }
                ));
            }
            let key = json_of(&system.transition_key(&step).expect("transition key"));
            let retained = fsl_eval::simulation::protocol::transition_json(&step).expect("native");
            assert_eq!(key, retained);
            fsl_replay::shared_wire::protocol_transition_wire(&step).expect("wire")
        })
        .collect()
}

fn channel(delivery: &str) -> String {
    format!("channel ch from w to w carries Boolean ordering unordered delivery {delivery} capacity 2 overflow block;")
}

const RUN: &str = "sequence Main { send Snd via ch as (msg: Boolean) { msg };
    receive Rcv via ch of Snd as (seen: Boolean) { true }; }";

#[trace("FSpec-FR-426-AC-22")]
#[test]
fn recommendation_names_its_application() {
    let rows = choices(
        "",
        "sequence Main {
        recommend Advise by w on M::Cell::touch contracts [TouchPre] as (advice: Boolean) { true };
    }",
        &[],
        StepKind::Recommend,
    );
    assert_eq!(rows.len(), 1);
    for field in ["operation", "receiver", "arguments"] {
        assert!(
            rows[0].get(field).is_some(),
            "{field} missing from {}",
            rows[0]
        );
        assert_eq!(rows[0][field], rows[0]["recommendation"][field]);
    }
}

fn differ_only_in(mut rows: Vec<Value>, field: &str) -> Vec<Value> {
    assert_eq!(rows.len(), 2, "{rows:?}");
    let values: Vec<_> = rows
        .iter_mut()
        .map(|row| {
            row.as_object_mut()
                .expect("identity")
                .remove(field)
                .unwrap_or_else(|| panic!("missing {field}"))
        })
        .collect();
    assert_ne!(values[0], values[1]);
    assert_eq!(rows[0], rows[1]);
    values
}

#[trace("FSpec-FR-426-AC-23", "FR-894-AC-10")]
#[test]
fn send_payloads_distinguish_successors_of_one_state() {
    let rows = choices(
        &channel("exactly-once-premise"),
        &RUN.replace("{ msg }", "{ true }"),
        &[],
        StepKind::Send,
    );
    assert!(rows[0].get("message").is_some());
    differ_only_in(rows, "record");
}

#[trace("FSpec-FR-426-AC-23", "FR-894-AC-10")]
#[test]
fn effect_event_retains_payload_and_occurrence() {
    let rows = choices(
        "",
        "sequence Main {
        attempt Pay by w on M::Cell::inc contracts [IncPre, IncPost] as (paid: Boolean) { true };
        effect Paid of Main::Pay as (receipt: Boolean) { true };
    }",
        &[StepKind::Attempt],
        StepKind::Event,
    );
    assert_eq!(rows[0]["effect_occurrence"]["type"], "effect-occurrence");
    assert_eq!(rows[0]["effect_occurrence"]["ordinal"], "0");
    assert!(rows[0].get("business_effect").is_none());
    differ_only_in(rows, "record");
}

#[trace("FSpec-FR-426-AC-23", "FR-894-AC-10")]
#[test]
fn receive_index_alone_distinguishes_copies() {
    let members = channel("unknown");
    let duplicate = choices(&members, RUN, &[StepKind::Send], StepKind::Duplicate);
    assert!(duplicate[0].get("delivery").is_none(), "{}", duplicate[0]);
    let rows = choices(
        &members,
        RUN,
        &[StepKind::Send, StepKind::Duplicate],
        StepKind::Receive,
    );
    assert!(rows[0].get("record").is_some());
    assert!(rows[0].get("message").is_some());
    assert_eq!(differ_only_in(rows, "delivery"), ["0", "1"]);
}

#[trace("FSpec-FR-426-AC-19", "FR-894-AC-10")]
#[test]
fn interval_count_distinguishes_successors_of_one_state() {
    let rows = choices(&channel("[0,1]"), RUN, &[], StepKind::Send);
    assert_eq!(differ_only_in(rows, "count"), ["0", "1"]);
}
