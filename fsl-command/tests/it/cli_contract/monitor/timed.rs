// SPDX-License-Identifier: AGPL-3.0-or-later
//! The public native-monitor timed stream and its completeness records.

use super::*;

const TIMED: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.timed/v1";
dimension Time;
unit ms : Time = rational(1, 1);
record Reading { req: Boolean; ack: Boolean; }
temporal Ack using t over (r: Reading) clock "plant" on origin {
    always (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))
}
temporal Bound using t over (r: Reading) clock "plant" on origin {
    always[0 ms, 300 ms] (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))
}
"#;

fn timed_case() -> (Case, std::path::PathBuf) {
    let mut request = request();
    request["request"]["clauses"] = json!([{"name": "Ack"}, {"name": "Bound"}]);
    request["request"]["trace"]["kind"] = json!("timed");
    request["request"]["clocks"] = json!({"plant": {"kind": "timed", "unit": "ms"}});
    case_with(TIMED.as_bytes(), &request)
}

fn observation(req: bool, ack: bool, stamp: &str) -> Value {
    json!({"observation": {"sample": {"req": {"boolean": req}, "ack": {"boolean": ack}}}, "stamp": stamp})
}

fn lines(records: &[Value]) -> Vec<u8> {
    records
        .iter()
        .map(|record| format!("{record}\n"))
        .collect::<String>()
        .into_bytes()
}

#[test]
#[trace("FR-644-AC-6", "FR-643-AC-10")]
fn through_record_settles_the_original_timed_deadline() {
    let (_case, path) = timed_case();
    for through in ["250", "501/2"] {
        let stream = monitor(
            &path,
            &lines(&[
                observation(true, false, "0"),
                json!({"through": through}),
                json!({"end": true}),
            ]),
        );
        let (events, summary) = stream.completed(10);
        let ack = events
            .iter()
            .find(|event| event["clause"] == "Ack" && event["settled"] == true)
            .expect("through decides Ack");
        assert_eq!(ack["record"], 1);
        assert_eq!(ack["category"], "violation");
        assert_eq!(
            ack["settlement"],
            json!({"step": "2", "trigger": "decided", "basis": "closed-scope", "horizon": through, "position": "0", "through": through})
        );
        assert_eq!(summary["refused"], 0);
    }
}

#[test]
#[trace("FR-644-AC-6", "FR-643-AC-10")]
fn timed_wire_late_ack_decides_but_success_waits_for_finish() {
    let (_case, path) = timed_case();
    let late = monitor(
        &path,
        &lines(&[
            observation(true, false, "0"),
            observation(false, true, "250"),
            json!({"end": true}),
        ]),
    );
    let (events, _) = late.completed(10);
    let ack = events
        .iter()
        .find(|event| event["clause"] == "Ack" && event["settled"] == true)
        .unwrap();
    assert_eq!(ack["record"], 1);
    assert_eq!(ack["settlement"]["horizon"], "250");
    assert!(ack["settlement"].get("through").is_none());
    let timely = monitor(
        &path,
        &lines(&[
            observation(true, false, "0"),
            observation(false, true, "150"),
            json!({"through": "500"}),
            json!({"end": true}),
        ]),
    );
    let (events, summary) = timely.completed(0);
    assert!(events.iter().all(|event| event["settled"] == false));
    assert_eq!(summary["clauses"][0]["category"], "pending");
    assert_eq!(summary["clauses"][1]["category"], "success");
    assert_eq!(
        summary["clauses"][1]["settlement"],
        json!({"step": "3", "trigger": "finish"})
    );
}

#[test]
#[trace("FR-644-AC-6", "FR-644-AC-2", "FR-643-AC-10")]
fn timed_record_defects_and_order_refusals_do_not_consume_observations() {
    let (_case, path) = timed_case();
    let stream = monitor(
        &path,
        &lines(&[
            observation(true, false, "0"),
            observation(false, true, "150"),
            json!({"through": "100"}),
            json!({"through": "300"}),
            json!({"through": "250"}),
            observation(false, true, "260"),
            observation(false, true, "300"),
            observation(false, true, "301"),
            json!({"through": "01"}),
            json!({"end": true}),
        ]),
    );
    let (events, summary) = stream.completed(0);
    assert_eq!(summary["refused"], 5);
    let refusals: Vec<_> = events
        .iter()
        .filter(|event| event["category"] == "refusal")
        .collect();
    assert_eq!(refusals.len(), 5);
    assert_eq!(
        refusals[0]["disposition"]["diagnostics"][0]["details"]["reason"],
        "timed-through-before-last-stamp"
    );
    assert_eq!(
        refusals[0]["disposition"]["diagnostics"][0]["locus"]["kind"],
        "region"
    );
    for refusal in &refusals[1..4] {
        assert_eq!(
            refusal["disposition"]["diagnostics"][0]["details"]["reason"],
            "timed-stamps-decrease"
        );
    }
    assert_eq!(refusals[4]["disposition"]["cause"], "invalid-request");
    assert_eq!(refusals[4]["disposition"]["member"], "through");
    let (_case, finite_path) = load();
    let finite = monitor(
        &finite_path,
        &lines(&[json!({"through": "1"}), json!({"end": true})]),
    );
    // The stream's only record is refused, so it judged nothing.
    let (events, summary) = finite.completed(20);
    assert_eq!(events[0]["disposition"]["cause"], "invalid-request");
    assert_eq!(events[0]["disposition"]["member"], "through");
    assert_eq!(summary["refused"], 1);
}

#[test]
#[trace("FR-644-AC-6", "FR-644-AC-2")]
fn timed_records_refilament_canonical_nonnegative_stamps() {
    let (_case, path) = timed_case();
    let mut records = vec![observation(true, false, "0")];
    for invalid in [
        json!("01"),
        json!("1/0"),
        json!("2/2"),
        json!("-1"),
        json!(0),
    ] {
        let mut record = observation(false, true, "0");
        record["stamp"] = invalid;
        records.push(record);
    }
    let mut missing = observation(false, true, "0");
    missing.as_object_mut().unwrap().remove("stamp");
    records.push(missing);
    records.push(json!({"through": "-1"}));
    records.push(observation(false, true, "150"));
    records.push(json!({"through": "500"}));
    records.push(json!({"end": true}));
    let stream = monitor(&path, &lines(&records));
    let (events, summary) = stream.completed(0);
    assert_eq!(summary["refused"], 7);
    for event in events.iter().filter(|event| event["category"] == "refusal") {
        assert_eq!(event["disposition"]["cause"], "invalid-request");
        assert!(matches!(
            event["disposition"]["member"].as_str(),
            Some("stamp" | "through")
        ));
    }
    assert_eq!(summary["clauses"][1]["category"], "success");
}

const BOUNDED: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.timed/v1";
dimension Time;
unit ms : Time = rational(1, 1);
record Step { open_calls: Int[0, 100000]; started: Boolean; }
temporal Bounded using t over (s: Step) clock "wall" on origin {
    always holds(s.open_calls <= 5)
}
"#;

/// A timed clause with bounded state reads a long stream within the default
/// limits: a step's cost does not grow with the records already read.
#[test]
#[trace("FR-820-AC-5")]
fn a_bounded_timed_clause_reads_two_thousand_records_within_default_limits() {
    let mut request = request();
    request["request"]["clauses"] = json!([{"name": "Bounded"}]);
    request["request"]["trace"]["kind"] = json!("timed");
    request["request"]["clocks"] = json!({"wall": {"kind": "timed", "unit": "ms"}});
    let (_case, path) = case_with(BOUNDED.as_bytes(), &request);
    let mut records: Vec<Value> = (0..2000u32)
        .map(|index| {
            let open = u32::from(index % 2 == 1);
            json!({"observation": {"sample": {
                "open_calls": {"integer": open.to_string()},
                "started": {"boolean": open == 1}}},
                "stamp": (index * 1000).to_string()})
        })
        .collect();
    records.push(json!({"end": true}));
    let stream = monitor(&path, &lines(&records));
    let (_, summary) = stream.completed(0);
    assert_eq!(summary["refused"], 0, "{summary}");
    assert_eq!(summary["clauses"][0]["category"], "pending", "{summary}");
    assert_eq!(summary["records"], 2001, "{summary}");
}
