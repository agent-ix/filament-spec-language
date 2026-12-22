// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's independent timed ProductKey encoders (FR-196, FR-920).

use filament_exact::{Integer, Rational};
use fsl_replay_base::probability_certificate::monitor_member::MonitorMember;
use fsl_replay_base::probability_certificate::region_key::types::ClaimClock;
use fsl_replay_base::probability_certificate::region_key::types::RegionKey;
use fsl_replay_base::probability_certificate::vocabulary::{DigitalProductKeyInput, DigitalTail};
use fsl_replay_base::product_action::ProbabilityProductKey;
use fsl_replay_base::proof_result::certificate_refusals::ExactProbabilityGraphError;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::item::{Fail, ItemExec};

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

fn encoded_place(
    place: fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
    cap: u64,
) -> (u64, u32) {
    match place {
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(
            integer,
        ) => (integer, 0),
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
            integer,
            class,
        } => (integer, class),
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated => {
            (cap, 0)
        }
    }
}

fn valid_place(
    place: fsl_replay_base::probability_certificate::region_key::types::ClockPlace,
    cap: u64,
) -> bool {
    match place {
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(
            integer,
        ) => cap >= 1 && integer < cap,
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
            integer,
            class,
        } => class >= 1 && cap >= 2 && integer <= cap - 2,
        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated => {
            cap >= 1
        }
    }
}

fn claim_cap_and_place(
    claim: ClaimClock,
) -> Option<(
    u64,
    Option<fsl_replay_base::probability_certificate::region_key::types::ClockPlace>,
)> {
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
            if let fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                class,
                ..
            } = clock.place
            {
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
        if let Some(
            fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Open {
                class,
                ..
            },
        ) = place
        {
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

/// `Ok(None)` for a kernel refusal that is not a stop; a stop of the item
/// stays the error.
fn admitted<T>(
    result: Result<T, filament_exact::Stop>,
    item: &ItemExec<'_>,
) -> Result<Option<T>, Fail> {
    match item.kernel(result) {
        Ok(value) => Ok(Some(value)),
        Err(Fail::Kernel(_)) => Ok(None),
        Err(stopped) => Err(stopped),
    }
}

/// Recover the producer's digital clock valuation from a previously emitted
/// key. The checker performs the same derivation independently. `None` when
/// the key is not a digital key of the claim's subject.
///
/// # Errors
///
/// The item's stop.
pub fn digital_clock_valuation(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    key: &ProbabilityProductKey,
    item: &ItemExec<'_>,
) -> Result<Option<fsl_eval::simulation::model::ClockValuation>, Fail> {
    digital_clock_valuation_with_context(system, claim, key, item, &item.ctx())
}

/// Recover a digital clock valuation using an already borrowed item context.
///
/// Callers that hold the item context for an evaluator operation must pass
/// that same context here rather than reborrowing it through [`ItemExec`].
pub fn digital_clock_valuation_with_context(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    key: &ProbabilityProductKey,
    item: &ItemExec<'_>,
    context: &fsl_eval::context::EvalContext<'_>,
) -> Result<Option<fsl_eval::simulation::model::ClockValuation>, Fail> {
    use fsl_eval::simulation::model::{ClockValuation, TimedSystem};

    let Ok(root) = serde_json::from_slice::<Value>(key.as_bytes()) else {
        return Ok(None);
    };
    let Some(digital) = root.get(4).and_then(|region| region.get(1)) else {
        return Ok(None);
    };
    if digital.get(0).and_then(Value::as_str) != Some("digital") {
        return Ok(None);
    }
    let number = |value: &Value| {
        value
            .as_u64()
            .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
    };
    let Some(scale) = digital.get(3).and_then(number) else {
        return Ok(None);
    };
    if scale == 0 {
        return Ok(None);
    }
    let Some(encoded_clocks) = digital.get(4).and_then(Value::as_array) else {
        return Ok(None);
    };
    // The checker's `digital_key_clocks` resolves the subject the same way,
    // package identity included.
    let Ok(timed) = TimedSystem::for_subject(system, claim.subject(), context) else {
        return Ok(None);
    };
    if encoded_clocks.len() != timed.places().len() {
        return Ok(None);
    }
    let scale = Integer::from(scale);
    let mut values = Vec::with_capacity(encoded_clocks.len());
    for place in timed.places() {
        let Some(field) = timed.model().clock(place.clock()) else {
            return Ok(None);
        };
        let field_owner = field.owner();
        let owner = field_owner.original();
        let Some(declaring) = admitted(
            fsl_semantics::model::key::model_node_key(
                owner.package(),
                "model",
                "object_type",
                owner.node(),
                item.bounds(),
                item.storage(),
            ),
            item,
        )?
        else {
            return Ok(None);
        };
        let Some(declaring) = admitted(
            fsl_foundation::node_wire::node_key_to_json(&declaring, item.bounds(), item.storage()),
            item,
        )?
        else {
            return Ok(None);
        };
        let Ok(receiver) = fsl_eval::simulation::model::reference_canonical_text(place.object())
        else {
            return Ok(None);
        };
        let Ok(receiver) = serde_json::from_str::<Value>(&receiver) else {
            return Ok(None);
        };
        let identity = json!([declaring, field.name(), receiver]);
        let mut matching = encoded_clocks
            .iter()
            .filter(|clock| clock.get(0) == Some(&identity));
        let Some(encoded) = matching.next() else {
            return Ok(None);
        };
        if matching.next().is_some() {
            return Ok(None);
        }
        let Some(whole) = encoded.get(1).and_then(number) else {
            return Ok(None);
        };
        let Some(ticks) = admitted(
            Rational::from_parts(&Integer::from(whole), &scale, item.bounds(), item.storage()),
            item,
        )?
        else {
            return Ok(None);
        };
        values.push(ticks);
    }
    admitted(
        ClockValuation::new(values, item.bounds(), item.storage()),
        item,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::probability_certificate::region_key::types::{
        ClockPlace, Corner, RegionClock,
    };
    use fsl_replay_base::probability_certificate::vocabulary::{
        DigitalClockKey, DigitalDeadlineKey,
    };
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
                DigitalClockKey {
                    identity: identity("z"),
                    value: 2,
                    cap: 3,
                },
                DigitalClockKey {
                    identity: identity("a"),
                    value: 1,
                    cap: 4,
                },
            ],
            deadline: Some(DigitalDeadlineKey {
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
                RegionClock {
                    identity: identity("z"),
                    cap: 4,
                    place: ClockPlace::Open {
                        integer: 1,
                        class: 2,
                    },
                },
                RegionClock {
                    identity: identity("a"),
                    cap: 4,
                    place: ClockPlace::Open {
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
            corner: Some(Corner {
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
                .map(|clock| DigitalClockKey {
                    identity: clock[0].clone(),
                    value: fixture_number(&clock[1]),
                    cap: fixture_number(&clock[2]),
                })
                .collect(),
            deadline: input["deadline"]
                .as_array()
                .map(|clock| DigitalDeadlineKey {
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

    fn fixture_place(value: &Value) -> ClockPlace {
        match value[0].as_str().expect("fixture place has a tag") {
            "integer" => ClockPlace::Integer(fixture_number(&value[1])),
            "open" => ClockPlace::Open {
                integer: fixture_number(&value[1]),
                class: u32::try_from(fixture_number(&value[2]))
                    .expect("fixture fraction class fits u32"),
            },
            "saturated" => ClockPlace::Saturated,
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
                .map(|clock| RegionClock {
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
            corner: (!input["corner"].is_null()).then(|| Corner {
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

    #[trace("FR-196-AC-6")]
    #[test]
    fn producer_digital_encoder_matches_fixed_canonical_vectors() {
        let vectors = fixed_vectors("digital");
        assert_eq!(vectors.len(), 21);
        for vector in vectors {
            assert_fixed_outcome(digital(fixed_digital_input(vector)), vector);
        }
    }

    #[trace("FR-920-AC-2")]
    #[test]
    fn producer_region_encoder_matches_fixed_canonical_vectors() {
        let vectors = fixed_vectors("region");
        assert_eq!(vectors.len(), 24);
        for vector in vectors {
            assert_fixed_outcome(region(fixed_region_input(vector)), vector);
        }
    }
}
