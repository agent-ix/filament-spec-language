// SPDX-License-Identifier: AGPL-3.0-or-later
//! Physical-time weights in a finite Given window, independently rebuilt.

use super::*;

fn source(send: &str, reply: &str, horizon: &str, predicate: &str, bound: &str) -> World {
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase"]), ("reply", &["phase"])]),
        PROFILES,
        &format!(
            "{}\
             pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::send ~ discrete {{ {send}: 1 }};\n\
             delay M::Call::reply ~ discrete {{ {reply}: 1 }};\n\
             workload All on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             probabilistic Claim using ev on M over (c: M::Call) under All on origin \
             {{ mean of (fraction holds({predicate}) over [0 ms, {horizon}] weighted by delay) <= {bound} }}\n",
            timed_world::DENSE,
        ),
    )
}

#[trace(
    "FR-196-AC-32",
    "FR-204-AC-59",
    "FR-920-AC-15",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-24"
)]
#[test]
fn scaled_delay_window_retains_original_unit_sums_and_idle_tail() {
    let world = source("0.5 ms", "1.5 ms", "2.5 ms", "c.phase = 1", "0.6");
    let record = settle(&world, "Claim");
    assert_eq!(proved_value(&record), ratio(3, 5));
    let proof = document(&record);
    assert!(accepted(&world, "Claim", &proof));
    let keys = document_keys(&proof);
    let complete: Vec<_> = keys.iter().filter(|key| key[5][2] == "complete").collect();
    assert!(
        !complete.is_empty(),
        "the exact value has a complete window row"
    );
    assert!(
        complete.iter().all(|key| {
            key[6][0] == "weighted-fraction"
                && key[6][1] == "delay"
                && key[6][2][0] == "declared"
                && key[6][3] == json!(["3", "2"])
                && key[6][4] == json!(["5", "2"])
        }),
        "terminal sums must be physical 3/2 and 5/2 ms, not scale-2 ticks: {complete:?}"
    );
}

#[trace(
    "FR-204-AC-59",
    "FR-921-AC-38",
    "FSpec-FR-725-AC-23",
    "FSpec-FR-725-AC-24"
)]
#[test]
fn delay_window_endpoint_has_zero_duration_and_clock_free_truth_uses_actual_data() {
    // The operation at exactly H changes P but contributes no time to it.
    let at_end = source("5 ms", "10 ms", "5 ms", "c.phase = 1", "0");
    assert_eq!(proved_value(&settle(&at_end, "Claim")), ratio(0, 1));
    // Zero-time send sets the keyed discrete phase before the positive wait.
    // No private delay changes that phase or P; the idle tail preserves it.
    let at_zero = source("0 ms", "2 ms", "5 ms", "c.phase = 1", "0.4");
    let record = settle(&at_zero, "Claim");
    assert_eq!(proved_value(&record), ratio(2, 5));
    assert!(accepted(&at_zero, "Claim", &document(&record)));
}

#[trace("FR-204-AC-59", "FR-921-AC-38", "FSpec-FR-725-AC-25")]
#[test]
fn duration_certificate_rejects_changed_sum_unit_phase_and_clock_reading_claim() {
    let world = source("2 ms", "10 ms", "5 ms", "c.phase = 1", "0.6");
    let proof = document(&settle(&world, "Claim"));
    for member in ["sum", "unit", "phase"] {
        let mut changed = proof.clone();
        for row in changed["values"].as_array_mut().expect("rows") {
            let bytes = URL_SAFE_NO_PAD
                .decode(row["state"].as_str().expect("key"))
                .expect("base64");
            let mut key: Value = serde_json::from_slice(&bytes).expect("native key");
            if key[5][2] == "complete" {
                match member {
                    "sum" => key[6][3] = json!(["4", "1"]),
                    "unit" => key[6][2] = Value::Null,
                    "phase" => key[5][2] = json!("collecting"),
                    _ => unreachable!(),
                }
                row["state"] = json!(URL_SAFE_NO_PAD
                    .encode(fsl_foundation::canonical_json::encode(&key).expect("canonical JSON")));
                break;
            }
        }
        assert!(!accepted(&world, "Claim", &changed), "{member}");
    }
    // The delivered monitor retains the clock-free profile. A clock P can
    // change during a delay while its held observation stays unchanged.
    let clock = source("2 ms", "10 ms", "5 ms", "c.x >= 3 ms", "0.6");
    assert!(clock
        .package
        .graph()
        .probabilistic_model()
        .claim("Claim")
        .expect("claim")
        .reads_clock());
    let stopped = settle(&clock, "Claim");
    assert!(stopped.terminal().is_none_or(|terminal| !matches!(
        terminal.value(),
        TerminalValue::Proved { .. } | TerminalValue::Refuted
    )));
    assert!(!accepted(&clock, "Claim", &proof));
}
