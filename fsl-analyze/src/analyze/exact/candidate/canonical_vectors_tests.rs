// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native checker codecs against the fixed producer/checker canonical corpus.

use fsl_replay::{
    ClaimClock, DigitalProductKeyInput, DigitalTail, ExactProbabilityGraphError, MonitorMember,
    NativeRegionKey, ProbabilityProductKey, RegionKey,
};
use ix_trace_rs::trace;
use serde_json::Value;

fn fixed_vectors(kind: &str) -> &'static [Value] {
    static CORPUS: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
    let corpus = CORPUS.get_or_init(|| {
        serde_json::from_str(include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../fsl-engine-probabilistic/src/exact_probabilistic/product_key/canonical_vectors.json"
        )))
            .expect("the fixed canonical corpus is JSON")
    });
    let vectors = corpus[kind]
        .as_array()
        .expect("the named fixture grid exists");
    let count = match kind {
        "digital" => 21,
        "region" => 24,
        _ => panic!("unknown fixture grid: {kind}"),
    };
    assert_eq!(vectors.len(), count, "complete {kind} fixture grid");
    vectors
}

fn fixture_number(value: &Value) -> u64 {
    value.as_u64().expect("fixture integer fits u64")
}

fn fixture_optional(value: &Value) -> Option<Value> {
    (!value.is_null()).then(|| value.clone())
}

fn fixture_tail(value: &Value) -> DigitalTail {
    match value.as_str().expect("fixture tail is a string") {
        "running" => DigitalTail::Running,
        "idle-ready" => DigitalTail::IdleReady,
        "idle-delayed" => DigitalTail::IdleDelayed,
        "idle-entry" => DigitalTail::IdleEntry,
        other => panic!("unknown fixture tail: {other}"),
    }
}

fn fixed_digital_input(vector: &Value) -> DigitalProductKeyInput {
    let input = &vector["input"];
    DigitalProductKeyInput {
        binding: fixture_optional(&input["binding"]),
        discrete: input["discrete"].clone(),
        unit: input["unit"].clone(),
        scale: fixture_number(&input["scale"]),
        clocks: input["clocks"]
            .as_array()
            .expect("fixture clocks are an array")
            .iter()
            .map(|clock| fsl_replay::DigitalClockKey {
                identity: clock[0].clone(),
                value: fixture_number(&clock[1]),
                cap: fixture_number(&clock[2]),
            })
            .collect(),
        deadline: input["deadline"]
            .as_array()
            .map(|clock| fsl_replay::DigitalDeadlineKey {
                limit: fixture_number(&clock[0]),
                elapsed: fixture_number(&clock[1]),
            }),
        tail: fixture_tail(&input["tail"]),
        monitor: fixture_optional(&input["monitor"]).map(MonitorMember::new),
        accumulator: fixture_optional(&input["accumulator"]),
        pending: fixture_optional(&input["pending"]),
        elapsed: input["elapsed"]
            .as_array()
            .map(|clock| (fixture_number(&clock[0]), clock[1].as_u64())),
        window: input["window"]
            .as_array()
            .map(|clock| (fixture_number(&clock[0]), fixture_number(&clock[1]))),
    }
}

fn fixture_place(value: &Value) -> fsl_replay::ClockPlace {
    match value[0].as_str().expect("fixture place has a tag") {
        "integer" => fsl_replay::ClockPlace::Integer(fixture_number(&value[1])),
        "open" => fsl_replay::ClockPlace::Open {
            integer: fixture_number(&value[1]),
            class: u32::try_from(fixture_number(&value[2]))
                .expect("fixture fraction class fits u32"),
        },
        "saturated" => fsl_replay::ClockPlace::Saturated,
        other => panic!("unknown fixture place: {other}"),
    }
}

fn fixed_region_input(vector: &Value) -> RegionKey {
    let input = &vector["input"];
    RegionKey {
        binding: fixture_optional(&input["binding"]),
        discrete: input["discrete"].clone(),
        unit: input["unit"].clone(),
        scale: fixture_number(&input["scale"]),
        clocks: input["clocks"]
            .as_array()
            .expect("fixture clocks are an array")
            .iter()
            .map(|clock| fsl_replay::RegionClock {
                identity: clock[0].clone(),
                cap: fixture_number(&clock[1]),
                place: fixture_place(&clock[2]),
            })
            .collect(),
        claim_clocks: input["claim_clocks"]
            .as_array()
            .expect("fixture claim clocks are an array")
            .iter()
            .map(
                |clock| match clock[0].as_str().expect("fixture claim has a tag") {
                    "deadline" => ClaimClock::Deadline {
                        limit: fixture_number(&clock[1]),
                        place: fixture_place(&clock[2]),
                    },
                    "elapsed" => ClaimClock::Elapsed {
                        window: fixture_number(&clock[1]),
                        place: (!clock[2].is_null()).then(|| fixture_place(&clock[2])),
                    },
                    "commit" => ClaimClock::Commit {
                        bound: fixture_number(&clock[1]),
                        place: fixture_place(&clock[2]),
                    },
                    other => panic!("unknown fixture claim clock: {other}"),
                },
            )
            .collect(),
        tail: fixture_tail(&input["tail"]),
        monitor: fixture_optional(&input["monitor"]).map(MonitorMember::new),
        accumulator: fixture_optional(&input["accumulator"]),
        pending: fixture_optional(&input["pending"]),
        corner: (!input["corner"].is_null()).then(|| fsl_replay::Corner {
            coordinates: input["corner"]["coordinates"]
                .as_array()
                .expect("fixture coordinates are an array")
                .iter()
                .map(fixture_number)
                .collect(),
            ticks_per_unit: fixture_number(&input["corner"]["ticks_per_unit"]),
        }),
    }
}

fn assert_fixed_outcome(
    actual: Result<ProbabilityProductKey, ExactProbabilityGraphError>,
    vector: &Value,
) {
    let name = vector["name"].as_str().expect("fixture has a name");
    match &vector["expected"] {
        Value::String(bytes) => {
            let key =
                actual.unwrap_or_else(|error| panic!("{name}: expected bytes, got {error:?}"));
            assert_eq!(key.as_bytes(), bytes.as_bytes(), "{name}");
        }
        Value::Null => match actual {
            Err(ExactProbabilityGraphError::NativeConstruction(stop)) => {
                panic!(
                    "{name}: expected a canonical-input rejection, construction stopped: {stop:?}"
                )
            }
            Err(ExactProbabilityGraphError::Cancelled(cause)) => {
                panic!("{name}: expected a canonical-input rejection, check cancelled: {cause:?}")
            }
            Err(_) => {}
            Ok(key) => panic!("{name}: expected rejection, got {key:?}"),
        },
        _ => panic!("{name}: expected outcome must be bytes or rejection"),
    }
}

#[trace("FR-196-AC-6")]
#[test]
fn native_digital_encoder_matches_fixed_canonical_vectors() {
    let vectors = fixed_vectors("digital");
    assert_eq!(vectors.len(), 21);
    for vector in vectors {
        assert_fixed_outcome(
            fsl_replay::digital_probability_product_key(fixed_digital_input(vector)),
            vector,
        );
    }
}

#[trace("FR-920-AC-2")]
#[test]
fn native_region_encoder_matches_fixed_canonical_vectors() {
    let vectors = fixed_vectors("region");
    assert_eq!(vectors.len(), 24);
    for vector in vectors {
        assert_fixed_outcome(fixed_region_input(vector).encode(), vector);
    }
}
