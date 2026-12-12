// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's independent timed ProductKey encoders (FR-196, FR-920).

use fsl_replay::{
    ClaimClock, DigitalProductKeyInput, DigitalTail, ExactProbabilityGraphError, MonitorMember,
    ProbabilityProductKey, RegionKey,
};
use ix_trace_rs::implements;
use serde_json::{json, Value};

type EncodeResult<T> = Result<T, ExactProbabilityGraphError>;

fn canonical_json(value: &Value) -> EncodeResult<Vec<u8>> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)
}

fn tail_tag(tail: DigitalTail) -> &'static str {
    match tail {
        DigitalTail::Running => "running",
        DigitalTail::IdleReady => "idle-ready",
        DigitalTail::IdleDelayed => "idle-delayed",
        DigitalTail::IdleEntry => "idle-entry",
    }
}

/// Encode a digital product key from the producer's checked components.
#[implements("FR-196-AC-6")]
pub(super) fn digital(input: DigitalProductKeyInput) -> EncodeResult<ProbabilityProductKey> {
    let DigitalProductKeyInput {
        binding,
        discrete,
        unit,
        scale,
        clocks,
        deadline,
        tail,
        monitor,
        accumulator,
        pending,
        elapsed,
        window,
    } = input;
    if scale == 0
        || usize::from(deadline.is_some())
            + usize::from(elapsed.is_some())
            + usize::from(window.is_some())
            > 1
    {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }

    let mut keyed_clocks = clocks
        .into_iter()
        .map(|clock| {
            if clock
                .identity
                .as_array()
                .is_none_or(|parts| parts.len() != 3)
                || clock.value > clock.cap
            {
                return Err(ExactProbabilityGraphError::InvalidDigitalKey);
            }
            let identity_bytes = canonical_json(&clock.identity)?;
            Ok((identity_bytes, clock.identity, clock.value, clock.cap))
        })
        .collect::<EncodeResult<Vec<_>>>()?;
    keyed_clocks.sort_by(|left, right| left.0.cmp(&right.0));
    if keyed_clocks.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    let clocks = keyed_clocks
        .into_iter()
        .map(|(_, identity, value, cap)| json!([identity, value.to_string(), cap.to_string()]))
        .collect::<Vec<_>>();

    let claim = match deadline {
        Some(value)
            if value
                .limit
                .checked_add(1)
                .is_some_and(|cap| value.elapsed <= cap) =>
        {
            json!([
                "deadline",
                value.limit.to_string(),
                value.elapsed.to_string()
            ])
        }
        Some(_) => return Err(ExactProbabilityGraphError::InvalidDigitalKey),
        None => match elapsed {
            Some((limit, value))
                if value
                    .is_none_or(|value| limit.checked_add(1).is_some_and(|cap| value <= cap)) =>
            {
                json!([
                    "elapsed",
                    limit.to_string(),
                    value.map(|value| value.to_string())
                ])
            }
            Some(_) => return Err(ExactProbabilityGraphError::InvalidDigitalKey),
            None => match window {
                Some((horizon, clock))
                    if horizon.checked_add(1).is_some_and(|cap| clock <= cap) =>
                {
                    json!(["window", horizon.to_string(), clock.to_string()])
                }
                Some(_) => return Err(ExactProbabilityGraphError::InvalidDigitalKey),
                None => Value::Null,
            },
        },
    };
    let model = json!([
        "filament.simulation.state-key/v1",
        [
            "digital",
            discrete,
            unit,
            scale.to_string(),
            clocks,
            claim,
            tail_tag(tail)
        ]
    ]);
    // The monitor member may be a deep residual: it is released from a heap
    // stack once the key is written, as the checker's encoder does (FR-356-AC-11).
    let product = Value::Array(vec![
        json!("filament.probability-product-key/v1"),
        binding.unwrap_or(Value::Null),
        Value::Null,
        Value::Null,
        model,
        monitor.map_or(Value::Null, MonitorMember::into_value),
        accumulator.unwrap_or(Value::Null),
        pending.unwrap_or(Value::Null),
    ]);
    let key = canonical_json(&product).map(ProbabilityProductKey::from_canonical_bytes);
    filament_canonical::drop_value(product);
    key
}

fn encoded_place(place: fsl_replay::ClockPlace, cap: u64) -> (u64, u32) {
    match place {
        fsl_replay::ClockPlace::Integer(integer) => (integer, 0),
        fsl_replay::ClockPlace::Open { integer, class } => (integer, class),
        fsl_replay::ClockPlace::Saturated => (cap, 0),
    }
}

fn valid_place(place: fsl_replay::ClockPlace, cap: u64) -> bool {
    match place {
        fsl_replay::ClockPlace::Integer(integer) => cap >= 1 && integer < cap,
        fsl_replay::ClockPlace::Open { integer, class } => {
            class >= 1 && cap >= 2 && integer <= cap - 2
        }
        fsl_replay::ClockPlace::Saturated => cap >= 1,
    }
}

fn claim_cap_and_place(claim: ClaimClock) -> Option<(u64, Option<fsl_replay::ClockPlace>)> {
    match claim {
        // The COMMIT clock belongs to the General projection; a timed
        // product key carries only a deadline or elapsed claim clock.
        ClaimClock::Commit { .. } => None,
        ClaimClock::Deadline { limit, place } => Some((limit.checked_add(1)?, Some(place))),
        ClaimClock::Elapsed { window, place } => Some((window.checked_add(1)?, place)),
    }
}

/// Encode a region product key from the producer's checked components.
#[implements("FR-920-AC-2")]
pub(super) fn region(key: RegionKey) -> EncodeResult<ProbabilityProductKey> {
    if key.scale == 0 || key.claim_clocks.len() > 1 {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    let mut classes = Vec::new();
    let mut order = key
        .clocks
        .iter()
        .enumerate()
        .map(|(index, clock)| {
            if clock
                .identity
                .as_array()
                .is_none_or(|parts| parts.len() != 3)
                || !valid_place(clock.place, clock.cap)
            {
                return Err(ExactProbabilityGraphError::InvalidDigitalKey);
            }
            if let fsl_replay::ClockPlace::Open { class, .. } = clock.place {
                classes.push(class);
            }
            Ok((canonical_json(&clock.identity)?, index))
        })
        .collect::<EncodeResult<Vec<_>>>()?;
    order.sort_by(|left, right| left.0.cmp(&right.0));
    if order.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    let mut claim_clocks = Vec::with_capacity(key.claim_clocks.len());
    for claim in &key.claim_clocks {
        let (cap, place) =
            claim_cap_and_place(*claim).ok_or(ExactProbabilityGraphError::InvalidDigitalKey)?;
        if place.is_some_and(|place| !valid_place(place, cap)) {
            return Err(ExactProbabilityGraphError::InvalidDigitalKey);
        }
        if let Some(fsl_replay::ClockPlace::Open { class, .. }) = place {
            classes.push(class);
        }
        claim_clocks.push((cap, place));
    }
    classes.sort_unstable();
    classes.dedup();
    // FR-196's `["window", residual]` monitor keys several windows' clock
    // places at once, so its open classes need not be consecutive.
    let window = key
        .monitor
        .as_deref()
        .and_then(Value::as_array)
        .is_some_and(|parts| parts.len() == 2 && parts[0].as_str() == Some("window"));
    if !window
        && !classes
            .iter()
            .zip(1_u32..)
            .all(|(class, expected)| *class == expected)
    {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    if let Some(corner) = &key.corner {
        let has_elapsed = key
            .claim_clocks
            .iter()
            .any(|claim| matches!(claim, ClaimClock::Elapsed { .. }));
        let entries = key.clocks.len()
            + key
                .claim_clocks
                .iter()
                .filter(|claim| matches!(claim, ClaimClock::Deadline { .. }))
                .count();
        if has_elapsed || corner.ticks_per_unit == 0 || corner.coordinates.len() != entries {
            return Err(ExactProbabilityGraphError::InvalidDigitalKey);
        }
        for (coordinate, cap) in corner.coordinates.iter().zip(
            key.clocks.iter().map(|clock| Some(clock.cap)).chain(
                key.claim_clocks
                    .iter()
                    .filter(|claim| matches!(claim, ClaimClock::Deadline { .. }))
                    .map(|claim| claim_cap_and_place(*claim).map(|(cap, _)| cap)),
            ),
        ) {
            if cap
                .and_then(|cap| cap.checked_mul(corner.ticks_per_unit))
                .is_none_or(|limit| *coordinate > limit)
            {
                return Err(ExactProbabilityGraphError::InvalidDigitalKey);
            }
        }
    }

    let clocks = order
        .iter()
        .map(|(_, index)| {
            let clock = &key.clocks[*index];
            let (integer, class) = encoded_place(clock.place, clock.cap);
            json!([
                clock.identity,
                integer.to_string(),
                clock.cap.to_string(),
                class.to_string()
            ])
        })
        .collect::<Vec<_>>();
    let claim = match (key.claim_clocks.first(), claim_clocks.first()) {
        (None, None) => Value::Null,
        (Some(ClaimClock::Deadline { limit, place }), Some((cap, _))) => {
            let (integer, class) = encoded_place(*place, *cap);
            json!([
                "deadline",
                limit.to_string(),
                integer.to_string(),
                class.to_string()
            ])
        }
        (Some(ClaimClock::Elapsed { window, place }), Some((cap, _))) => match place {
            Some(place) => {
                let (integer, class) = encoded_place(*place, *cap);
                json!([
                    "elapsed",
                    window.to_string(),
                    integer.to_string(),
                    class.to_string()
                ])
            }
            None => json!(["elapsed", window.to_string(), null, "0"]),
        },
        _ => return Err(ExactProbabilityGraphError::InvalidDigitalKey),
    };
    let mut region = vec![
        json!(if key.corner.is_some() {
            "boundary-region"
        } else {
            "region"
        }),
        key.discrete.clone(),
        key.unit.clone(),
        json!(key.scale.to_string()),
        Value::Array(clocks),
        claim,
        tail_tag(key.tail).into(),
    ];
    if let Some(corner) = &key.corner {
        let mut coordinates = order
            .iter()
            .map(|(_, index)| corner.coordinates[*index].to_string())
            .collect::<Vec<_>>();
        coordinates.extend(
            corner.coordinates[key.clocks.len()..]
                .iter()
                .map(u64::to_string),
        );
        region.push(json!(coordinates));
    }
    let RegionKey {
        binding,
        monitor,
        accumulator,
        pending,
        ..
    } = key;
    let product = Value::Array(vec![
        json!("filament.probability-product-key/v1"),
        binding.unwrap_or(Value::Null),
        Value::Null,
        Value::Null,
        json!(["filament.simulation.state-key/v1", region]),
        monitor.map_or(Value::Null, MonitorMember::into_value),
        accumulator.unwrap_or(Value::Null),
        pending.unwrap_or(Value::Null),
    ]);
    let key = canonical_json(&product).map(ProbabilityProductKey::from_canonical_bytes);
    filament_canonical::drop_value(product);
    key
}

/// Recover the producer's digital clock valuation from a previously emitted
/// key. The checker performs the same derivation independently.
pub fn digital_clock_valuation(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    key: &ProbabilityProductKey,
) -> Option<fsl_eval::simulation::model::ClockValuation> {
    use fsl_eval::simulation::model::TimedSystem;

    let root: Value = serde_json::from_slice(key.as_bytes()).ok()?;
    let digital = root.get(4)?.get(1)?;
    if digital.get(0)?.as_str()? != "digital" {
        return None;
    }
    let number = |value: &Value| {
        value
            .as_u64()
            .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
    };
    let scale = number(digital.get(3)?)?;
    let encoded_clocks = digital.get(4)?.as_array()?;
    // The checker's `digital_key_clocks` resolves the subject the same way,
    // package identity included.
    let timed = TimedSystem::for_subject(system, claim.subject()).ok()?;
    if encoded_clocks.len() != timed.places().len() {
        return None;
    }
    let mut values = Vec::with_capacity(encoded_clocks.len());
    for place in timed.places() {
        let field = timed.model().clock(place.clock())?;
        let field_owner = field.owner();
        let owner = field_owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
        )
        .ok()?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring).ok()?;
        let receiver =
            fsl_eval::simulation::model::reference_canonical_text(place.object()).ok()?;
        let receiver: Value = serde_json::from_str(&receiver).ok()?;
        let identity = json!([declaring, field.name(), receiver]);
        let mut matching = encoded_clocks
            .iter()
            .filter(|clock| clock.get(0) == Some(&identity));
        let encoded = matching.next()?;
        if matching.next().is_some() {
            return None;
        }
        let whole = number(encoded.get(1)?)?;
        let ticks = filament_exact::Rational::from_integer(whole.into())
            .div(&filament_exact::Rational::from_integer(scale.into()))?;
        values.push(ticks);
    }
    Some(fsl_eval::simulation::model::ClockValuation::new(values))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn identity(name: &str) -> Value {
        json!(["model/type/Clock", name, ["model/object", "receiver"]])
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn digital_key_uses_canonical_identity_order_and_decimal_fields() {
        let key = digital(DigitalProductKeyInput {
            binding: None,
            discrete: json!({"state": "ready"}),
            unit: json!("ms"),
            scale: 1,
            clocks: vec![
                fsl_replay::DigitalClockKey {
                    identity: identity("z"),
                    value: 2,
                    cap: 3,
                },
                fsl_replay::DigitalClockKey {
                    identity: identity("a"),
                    value: 1,
                    cap: 4,
                },
            ],
            deadline: Some(fsl_replay::DigitalDeadlineKey {
                limit: 4,
                elapsed: 5,
            }),
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        })
        .expect("producer key is valid");
        let expected = br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["digital",{"state":"ready"},"ms","1",[[["model/type/Clock","a",["model/object","receiver"]],"1","4"],[["model/type/Clock","z",["model/object","receiver"]],"2","3"]],["deadline","4","5"],"running"]],null,null,null]"#;
        assert_eq!(key.as_bytes(), expected);
    }

    #[trace("FR-920-AC-2")]
    #[test]
    fn region_key_encodes_fraction_classes_in_identity_order() {
        let key = RegionKey {
            binding: None,
            discrete: json!({"state": "ready"}),
            unit: json!("ms"),
            scale: 1,
            clocks: vec![
                fsl_replay::RegionClock {
                    identity: identity("z"),
                    cap: 4,
                    place: fsl_replay::ClockPlace::Open {
                        integer: 1,
                        class: 2,
                    },
                },
                fsl_replay::RegionClock {
                    identity: identity("a"),
                    cap: 4,
                    place: fsl_replay::ClockPlace::Open {
                        integer: 0,
                        class: 1,
                    },
                },
            ],
            claim_clocks: vec![],
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        };
        let encoded = region(key.clone()).expect("producer region key is valid");
        let expected = br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["region",{"state":"ready"},"ms","1",[[["model/type/Clock","a",["model/object","receiver"]],"0","4","1"],[["model/type/Clock","z",["model/object","receiver"]],"1","4","2"]],null,"running"]],null,null,null]"#;
        assert_eq!(encoded.as_bytes(), expected);

        let boundary = RegionKey {
            corner: Some(fsl_replay::Corner {
                coordinates: vec![12, 13],
                ticks_per_unit: 8,
            }),
            ..key
        };
        let encoded = region(boundary.clone()).expect("producer boundary key is valid");
        let expected = br#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",["boundary-region",{"state":"ready"},"ms","1",[[["model/type/Clock","a",["model/object","receiver"]],"0","4","1"],[["model/type/Clock","z",["model/object","receiver"]],"1","4","2"]],null,"running",["13","12"]]],null,null,null]"#;
        assert_eq!(encoded.as_bytes(), expected);
    }

    fn fixed_vectors(kind: &str) -> &'static [Value] {
        static CORPUS: std::sync::OnceLock<Value> = std::sync::OnceLock::new();
        let corpus = CORPUS.get_or_init(|| {
            serde_json::from_str(include_str!("product_key/canonical_vectors.json"))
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
            Value::Null => assert!(
                actual.is_err(),
                "{name}: expected rejection, got {actual:?}"
            ),
            _ => panic!("{name}: expected outcome must be bytes or rejection"),
        }
    }

    /// Both encoders agree on every input of a small grid: the same bytes, or
    /// a refusal from each. The analyzer's encoders are independent of
    /// `fsl_replay`'s, so this fails when either changes alone.
    fn same_digital(name: &str, input: impl Fn() -> DigitalProductKeyInput) {
        let original = input();
        let matches: Vec<_> = fixed_vectors("digital")
            .iter()
            .filter(|vector| vector["name"] == name && fixed_digital_input(vector) == original)
            .collect();
        assert_eq!(
            matches.len(),
            1,
            "{name}: exact original input in fixed corpus"
        );
        let vector = matches[0];
        assert_fixed_outcome(digital(fixed_digital_input(vector)), vector);
        assert_fixed_outcome(
            fsl_replay::digital_probability_product_key(fixed_digital_input(vector)),
            vector,
        );
        match (
            digital(input()),
            fsl_replay::digital_probability_product_key(input()),
        ) {
            (Ok(analyzer), Ok(checker)) => {
                assert_eq!(analyzer.as_bytes(), checker.as_bytes(), "{name}");
            }
            (Err(_), Err(_)) => {}
            (analyzer, checker) => {
                panic!("{name}: analyzer {analyzer:?} against checker {checker:?}")
            }
        }
    }

    fn same_region(name: &str, key: &RegionKey) {
        let matches: Vec<_> = fixed_vectors("region")
            .iter()
            .filter(|vector| vector["name"] == name && fixed_region_input(vector) == *key)
            .collect();
        assert_eq!(
            matches.len(),
            1,
            "{name}: exact original input in fixed corpus"
        );
        let vector = matches[0];
        assert_fixed_outcome(region(fixed_region_input(vector)), vector);
        assert_fixed_outcome(fixed_region_input(vector).encode(), vector);
        match (region(key.clone()), key.encode()) {
            (Ok(analyzer), Ok(checker)) => {
                assert_eq!(analyzer.as_bytes(), checker.as_bytes(), "{name}");
            }
            (Err(_), Err(_)) => {}
            (analyzer, checker) => {
                panic!("{name}: analyzer {analyzer:?} against checker {checker:?}")
            }
        }
    }

    fn clock(name: &str, value: u64, cap: u64) -> fsl_replay::DigitalClockKey {
        fsl_replay::DigitalClockKey {
            identity: identity(name),
            value,
            cap,
        }
    }

    fn digital_input() -> DigitalProductKeyInput {
        DigitalProductKeyInput {
            binding: None,
            discrete: json!({"state": "ready"}),
            unit: json!("ms"),
            scale: 2,
            clocks: vec![clock("z", 2, 3), clock("a", 1, 4)],
            deadline: None,
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            elapsed: None,
            window: None,
        }
    }

    #[trace("FR-196-AC-6")]
    #[test]
    fn the_analyzer_digital_encoder_matches_the_checker_encoder_over_a_grid() {
        let deadline = |limit, elapsed| Some(fsl_replay::DigitalDeadlineKey { limit, elapsed });
        let monitor = || Some(MonitorMember::new(json!(["window", ["pending", "1", "0"]])));
        type Case<'a> = (&'a str, Box<dyn Fn() -> DigitalProductKeyInput>);
        let cases: Vec<Case<'_>> = vec![
            ("plain", Box::new(digital_input)),
            (
                "deadline",
                Box::new(move || DigitalProductKeyInput {
                    deadline: deadline(2, 1),
                    ..digital_input()
                }),
            ),
            (
                "deadline past its cap",
                Box::new(move || DigitalProductKeyInput {
                    deadline: deadline(2, 4),
                    ..digital_input()
                }),
            ),
            (
                "deadline limit overflow",
                Box::new(move || DigitalProductKeyInput {
                    deadline: deadline(u64::MAX, 0),
                    ..digital_input()
                }),
            ),
            (
                "elapsed null",
                Box::new(|| DigitalProductKeyInput {
                    elapsed: Some((4, None)),
                    ..digital_input()
                }),
            ),
            (
                "elapsed value",
                Box::new(|| DigitalProductKeyInput {
                    elapsed: Some((4, Some(5))),
                    ..digital_input()
                }),
            ),
            (
                "elapsed past its cap",
                Box::new(|| DigitalProductKeyInput {
                    elapsed: Some((4, Some(6))),
                    ..digital_input()
                }),
            ),
            (
                "window clock",
                Box::new(|| DigitalProductKeyInput {
                    window: Some((3, 2)),
                    ..digital_input()
                }),
            ),
            (
                "window past its cap",
                Box::new(|| DigitalProductKeyInput {
                    window: Some((3, 5)),
                    ..digital_input()
                }),
            ),
            (
                "deadline and window",
                Box::new(move || DigitalProductKeyInput {
                    deadline: deadline(2, 1),
                    window: Some((3, 2)),
                    ..digital_input()
                }),
            ),
            (
                "elapsed and window",
                Box::new(|| DigitalProductKeyInput {
                    elapsed: Some((4, None)),
                    window: Some((3, 2)),
                    ..digital_input()
                }),
            ),
            (
                "scale zero",
                Box::new(|| DigitalProductKeyInput {
                    scale: 0,
                    ..digital_input()
                }),
            ),
            (
                "duplicate identity",
                Box::new(|| DigitalProductKeyInput {
                    clocks: vec![clock("a", 1, 4), clock("a", 2, 4)],
                    ..digital_input()
                }),
            ),
            (
                "clock past its cap",
                Box::new(|| DigitalProductKeyInput {
                    clocks: vec![clock("a", 5, 4)],
                    ..digital_input()
                }),
            ),
            (
                "clock identity of the wrong arity",
                Box::new(|| DigitalProductKeyInput {
                    clocks: vec![fsl_replay::DigitalClockKey {
                        identity: json!(["a"]),
                        value: 1,
                        cap: 4,
                    }],
                    ..digital_input()
                }),
            ),
            (
                "a present monitor",
                Box::new(move || DigitalProductKeyInput {
                    monitor: monitor(),
                    ..digital_input()
                }),
            ),
            (
                "monitor, accumulator, pending and binding",
                Box::new(move || DigitalProductKeyInput {
                    binding: Some(json!(["binding"])),
                    monitor: monitor(),
                    accumulator: Some(json!(["accumulator", "1"])),
                    pending: Some(json!(["pending"])),
                    ..digital_input()
                }),
            ),
            (
                "each tail",
                Box::new(|| DigitalProductKeyInput {
                    tail: DigitalTail::IdleEntry,
                    ..digital_input()
                }),
            ),
        ];
        assert_eq!(cases.len(), 18);
        let mut executions = 0;
        for (name, input) in &cases {
            same_digital(name, input);
            executions += 1;
        }
        for tail in [
            DigitalTail::IdleReady,
            DigitalTail::IdleDelayed,
            DigitalTail::Running,
        ] {
            same_digital("tail", || DigitalProductKeyInput {
                tail,
                ..digital_input()
            });
            executions += 1;
        }
        assert_eq!(executions, 21, "all original digital executions");
    }

    fn region_clock(
        name: &str,
        cap: u64,
        place: fsl_replay::ClockPlace,
    ) -> fsl_replay::RegionClock {
        fsl_replay::RegionClock {
            identity: identity(name),
            cap,
            place,
        }
    }

    fn region_key() -> RegionKey {
        RegionKey {
            binding: None,
            discrete: json!({"state": "ready"}),
            unit: json!("ms"),
            scale: 1,
            clocks: vec![
                region_clock(
                    "z",
                    4,
                    fsl_replay::ClockPlace::Open {
                        integer: 1,
                        class: 2,
                    },
                ),
                region_clock(
                    "a",
                    4,
                    fsl_replay::ClockPlace::Open {
                        integer: 0,
                        class: 1,
                    },
                ),
            ],
            claim_clocks: Vec::new(),
            tail: DigitalTail::Running,
            monitor: None,
            accumulator: None,
            pending: None,
            corner: None,
        }
    }

    #[trace("FR-920-AC-2")]
    #[test]
    fn the_analyzer_region_encoder_matches_the_checker_encoder_over_a_grid() {
        use fsl_replay::ClockPlace::{Integer, Open, Saturated};
        let window = || Some(MonitorMember::new(json!(["window", ["pending", "1", "0"]])));
        let with_claim = |claim| RegionKey {
            claim_clocks: vec![claim],
            ..region_key()
        };
        let corner = |coordinates: Vec<u64>, ticks_per_unit| {
            Some(fsl_replay::Corner {
                coordinates,
                ticks_per_unit,
            })
        };
        let gapped = |monitor| RegionKey {
            clocks: vec![
                region_clock(
                    "a",
                    5,
                    Open {
                        integer: 0,
                        class: 1,
                    },
                ),
                region_clock(
                    "z",
                    5,
                    Open {
                        integer: 1,
                        class: 3,
                    },
                ),
            ],
            monitor,
            ..region_key()
        };
        let keys: Vec<(&str, RegionKey)> = vec![
            ("plain", region_key()),
            (
                "integer and saturated places",
                RegionKey {
                    clocks: vec![
                        region_clock("a", 4, Integer(2)),
                        region_clock("z", 4, Saturated),
                    ],
                    ..region_key()
                },
            ),
            (
                "deadline claim",
                with_claim(ClaimClock::Deadline {
                    limit: 3,
                    place: Integer(1),
                }),
            ),
            (
                "deadline claim, open place",
                with_claim(ClaimClock::Deadline {
                    limit: 3,
                    place: Open {
                        integer: 0,
                        class: 3,
                    },
                }),
            ),
            (
                "deadline claim overflow",
                with_claim(ClaimClock::Deadline {
                    limit: u64::MAX,
                    place: Integer(1),
                }),
            ),
            (
                "elapsed claim without a place",
                with_claim(ClaimClock::Elapsed {
                    window: 3,
                    place: None,
                }),
            ),
            (
                "elapsed claim with a place",
                with_claim(ClaimClock::Elapsed {
                    window: 3,
                    place: Some(Integer(1)),
                }),
            ),
            (
                "commit claim",
                with_claim(ClaimClock::Commit {
                    bound: 2,
                    place: Integer(1),
                }),
            ),
            (
                "two claim clocks",
                RegionKey {
                    claim_clocks: vec![
                        ClaimClock::Deadline {
                            limit: 3,
                            place: Integer(1),
                        },
                        ClaimClock::Elapsed {
                            window: 3,
                            place: None,
                        },
                    ],
                    ..region_key()
                },
            ),
            (
                "non-consecutive classes without a window monitor",
                gapped(None),
            ),
            (
                "non-consecutive classes under a window monitor",
                gapped(window()),
            ),
            (
                "a present non-window monitor",
                RegionKey {
                    monitor: Some(MonitorMember::new(json!([
                        "deadline",
                        "eventually",
                        "pending"
                    ]))),
                    ..region_key()
                },
            ),
            (
                "a window monitor",
                RegionKey {
                    monitor: window(),
                    ..region_key()
                },
            ),
            (
                "accumulator, pending and binding",
                RegionKey {
                    binding: Some(json!(["binding"])),
                    accumulator: Some(json!(["accumulator", "1"])),
                    pending: Some(json!(["pending"])),
                    ..region_key()
                },
            ),
            (
                "scale zero",
                RegionKey {
                    scale: 0,
                    ..region_key()
                },
            ),
            (
                "duplicate identity",
                RegionKey {
                    clocks: vec![
                        region_clock(
                            "a",
                            4,
                            Open {
                                integer: 0,
                                class: 1,
                            },
                        ),
                        region_clock(
                            "a",
                            4,
                            Open {
                                integer: 1,
                                class: 2,
                            },
                        ),
                    ],
                    ..region_key()
                },
            ),
            (
                "place past its cap",
                RegionKey {
                    clocks: vec![region_clock("a", 2, Integer(2))],
                    ..region_key()
                },
            ),
            (
                "corner",
                RegionKey {
                    corner: corner(vec![12, 13], 8),
                    ..region_key()
                },
            ),
            (
                "corner too short",
                RegionKey {
                    corner: corner(vec![12], 8),
                    ..region_key()
                },
            ),
            (
                "corner too long",
                RegionKey {
                    corner: corner(vec![12, 13, 14], 8),
                    ..region_key()
                },
            ),
            (
                "corner past a clock's cap",
                RegionKey {
                    corner: corner(vec![33, 13], 8),
                    ..region_key()
                },
            ),
            (
                "corner with no ticks",
                RegionKey {
                    corner: corner(vec![0, 0], 0),
                    ..region_key()
                },
            ),
            (
                "corner with a deadline claim",
                RegionKey {
                    claim_clocks: vec![ClaimClock::Deadline {
                        limit: 3,
                        place: Integer(1),
                    }],
                    corner: corner(vec![12, 13, 8], 8),
                    ..region_key()
                },
            ),
            (
                "corner with an elapsed claim",
                RegionKey {
                    claim_clocks: vec![ClaimClock::Elapsed {
                        window: 3,
                        place: None,
                    }],
                    corner: corner(vec![12, 13], 8),
                    ..region_key()
                },
            ),
        ];
        assert_eq!(keys.len(), 24, "all original region executions");
        for (name, key) in &keys {
            same_region(name, key);
        }
    }
}
