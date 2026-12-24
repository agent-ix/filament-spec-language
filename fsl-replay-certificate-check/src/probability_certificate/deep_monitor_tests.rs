// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keys with a monitor member 100,000 levels deep on a 512 KiB stack (QSL-3996,
//! QSL-4009): the digital key is written from the moved member, each early
//! refusal drops it, and `MonitorMember` clones, compares and drops it from a
//! heap stack.

use super::region_key::NativeRegionKey;
use super::{
    canonical_json, digital_probability_product_key, DigitalClockKey, DigitalDeadlineKey,
    DigitalProductKeyInput, DigitalTail, MonitorMember, RegionKey,
};
use fsl_replay_base::probability_certificate::vocabulary::DigitalTailExt as _;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 512 * 1024;

/// `["window", ["and", leaf, ["and", leaf, ...]]]`, `DEPTH` levels deep.
fn deep_monitor() -> Value {
    let mut member = json!(["accept"]);
    for _ in 0..DEPTH {
        member = Value::Array(vec![json!("and"), json!(["accept"]), member]);
    }
    Value::Array(vec![json!("window"), member])
}

fn input(monitor: Option<Value>) -> DigitalProductKeyInput {
    DigitalProductKeyInput {
        binding: None,
        discrete: json!([]),
        unit: json!(["unit", "second"]),
        scale: 1,
        clocks: Vec::new(),
        deadline: None,
        tail: DigitalTail::Running,
        monitor: monitor.map(MonitorMember::from),
        accumulator: None,
        pending: None,
        elapsed: None,
        window: None,
    }
}

fn clock(identity: Value, value: u64, cap: u64) -> DigitalClockKey {
    DigitalClockKey {
        identity,
        value,
        cap,
    }
}

fn on_small_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(body)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// The key of a deep monitor holds the member's canonical bytes.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_monitor_is_keyed_on_a_small_stack() {
    on_small_stack(|| {
        let key =
            digital_probability_product_key(input(Some(deep_monitor()))).expect("the key encodes");
        let text = b"[\"window\",[\"and\",[\"accept\"],[\"and\"";
        assert!(key
            .as_bytes()
            .windows(text.len())
            .any(|part| part == text.as_slice()));
    });
}

/// One named early refusal: its label and the edit that makes the input refuse.
type EarlyRefusal = (
    &'static str,
    Box<dyn Fn(&mut DigitalProductKeyInput) + Send>,
);

/// Every early refusal that can follow the monitor's arrival drops the deep
/// member, through `MonitorMember`'s own `Drop`: a zero scale, two claim clocks, a clock of the wrong
/// shape, a clock past its cap, a repeated clock, and a deadline, elapsed
/// clock or window clock past its cap.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn an_early_refusal_drops_a_deep_monitor_on_a_small_stack() {
    let refusals: Vec<EarlyRefusal> = vec![
        ("zero scale", Box::new(|input| input.scale = 0)),
        (
            "two claim clocks",
            Box::new(|input| {
                input.deadline = Some(DigitalDeadlineKey {
                    limit: 1,
                    elapsed: 0,
                });
                input.elapsed = Some((1, None));
            }),
        ),
        (
            "a clock that is not a triple",
            Box::new(|input| input.clocks = vec![clock(json!(["a"]), 0, 1)]),
        ),
        (
            "a clock past its cap",
            Box::new(|input| input.clocks = vec![clock(json!(["a", "b", "c"]), 2, 1)]),
        ),
        (
            "a repeated clock",
            Box::new(|input| {
                input.clocks = vec![
                    clock(json!(["a", "b", "c"]), 0, 1),
                    clock(json!(["a", "b", "c"]), 0, 1),
                ];
            }),
        ),
        (
            "a deadline past its cap",
            Box::new(|input| {
                input.deadline = Some(DigitalDeadlineKey {
                    limit: 1,
                    elapsed: 3,
                });
            }),
        ),
        (
            "an elapsed clock past its cap",
            Box::new(|input| input.elapsed = Some((1, Some(3)))),
        ),
        (
            "a window clock past its cap",
            Box::new(|input| input.window = Some((1, 3))),
        ),
    ];
    for (name, refuse) in refusals {
        on_small_stack(move || {
            let mut refused = input(Some(deep_monitor()));
            refuse(&mut refused);
            assert_eq!(
                digital_probability_product_key(refused),
                Err(super::ExactProbabilityGraphError::InvalidDigitalKey),
                "{name}"
            );
        });
    }
}

/// A deterministic stream for generated monitor members.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self, below: u64) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) % below
    }

    /// A JSON value of every kind, at most `depth` levels deep.
    fn value(&mut self, depth: u32) -> Value {
        match self.next(if depth == 0 { 8 } else { 10 }) {
            0 => Value::Null,
            1 => json!(self.next(2) == 0),
            2 => json!(self.next(1_000)),
            3 => json!(format!("s{}", self.next(50))),
            4 => json!(-(self.next(1_000) as i64) - 1),
            5 => json!(i64::MAX as u64 + 1 + self.next(1_000)),
            6 => json!(self.next(1_000) as f64 / 8.0 - 60.5),
            7 => json!(u64::MAX - self.next(3)),
            8 => Value::Array((0..self.next(4)).map(|_| self.value(depth - 1)).collect()),
            _ => Value::Object(
                (0..self.next(4))
                    .map(|index| (format!("k{index}{}", self.next(3)), self.value(depth - 1)))
                    .collect(),
            ),
        }
    }
}

/// A region key holding `monitor`, with no clock.
fn region(monitor: Option<MonitorMember>) -> RegionKey {
    RegionKey {
        binding: None,
        discrete: json!([]),
        unit: json!(["unit", "second"]),
        scale: 1,
        clocks: Vec::new(),
        claim_clocks: Vec::new(),
        tail: DigitalTail::Running,
        monitor,
        accumulator: None,
        pending: None,
        corner: None,
    }
}

/// Against the `Value` it holds, on generated members: the clone is equal,
/// `==` agrees with `Value`'s, and the digital key bytes are the bytes the
/// `Value` path wrote.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_monitor_member_clones_compares_and_keys_like_the_value_it_holds() {
    let mut stream = Lcg(7);
    let mut written = 0;
    let mut members = Vec::new();
    for _ in 0..300 {
        members.push(stream.value(6));
    }
    for (index, value) in members.iter().enumerate() {
        let member = MonitorMember::from(value.clone());
        let copy = member.clone();
        assert_eq!(*copy, *value);
        assert_eq!(copy, member);
        let other = &members[(index * 7 + 3) % members.len()];
        assert_eq!(
            member == MonitorMember::from(other.clone()),
            value == other,
            "{value} against {other}"
        );

        let expected = canonical_json(&json!([
            "filament.probability-product-key/v1",
            null,
            null,
            null,
            [
                "filament.simulation.state-key/v1",
                [
                    "digital",
                    [],
                    ["unit", "second"],
                    "1",
                    [],
                    null,
                    DigitalTail::Running.tag()
                ]
            ],
            value,
            null,
            null
        ]));
        // A member the canonical form refuses (a non-integer float) is refused
        // by both paths alike.
        let key = digital_probability_product_key(input(Some(value.clone())));
        written += usize::from(expected.is_ok());
        assert_eq!(key.map(|key| key.as_bytes().to_vec()), expected);
    }
    assert!(written > 100);
}

/// Clone, `==`, drop, `RegionKey::encode`, `RegionKey::validate` and the
/// digital key on a monitor member 100,000 levels deep, on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_monitor_member_clones_compares_drops_and_keys_on_a_small_stack() {
    on_small_stack(|| {
        let member = MonitorMember::from(deep_monitor());
        let copy = member.clone();
        assert!(copy == member);
        let mut changed = deep_monitor();
        let mut at = &mut changed[1];
        for _ in 0..DEPTH {
            at = &mut at[2];
        }
        *at = json!(["reject"]);
        let changed = MonitorMember::from(changed);
        assert!(changed != member);
        drop(changed);

        let key = region(Some(member.clone()));
        let again = key.clone();
        assert!(again == key);
        let bytes = key.encode().expect("the region key encodes");
        assert_eq!(bytes, again.encode().unwrap());
        let held = deep_monitor();
        assert_region_bytes(&held, bytes.as_bytes());
        filament_canonical::drop_value(held);
        let shallow = region(Some(json!(["window", ["accept"]]).into()));
        assert_eq!(key.validate(), shallow.validate());
        drop(again);
        drop(key);

        let input = input(Some(deep_monitor()));
        let cloned = input.clone();
        assert!(cloned == input);
        digital_probability_product_key(cloned).expect("the digital key encodes");
        drop(input);
        drop(member);
        drop(copy);
    });
}

/// The old `Value` path's bytes for a region key holding `monitor`: the key
/// with no monitor has `null` in the monitor slot, and the key with it has the
/// JCS bytes of the same `Value`, built independently of `MonitorMember`.
fn assert_region_bytes(monitor: &Value, encoded: &[u8]) {
    let bare = region(None).encode().expect("the bare key encodes");
    let member = canonical_json(monitor).expect("the member encodes");
    assert_eq!(encoded.len(), bare.as_bytes().len() - 4 + member.len());
    let mut expected = bare.as_bytes().to_vec();
    // The monitor, accumulator and pending slots close the key: `null,null,null]`.
    let slot = expected.len() - b"null,null,null]".len();
    assert!(expected[slot..].starts_with(b"null,null,null]"));
    expected.splice(slot..slot + 4, member);
    assert_eq!(encoded, expected.as_slice());
}

/// `RegionKey::encode` writes the member's `Value` bytes, on generated members
/// under a window monitor.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_region_key_writes_the_bytes_of_the_value_path() {
    let mut stream = Lcg(11);
    let mut encoded_count = 0;
    let mut refused_count = 0;
    for _ in 0..200 {
        let monitor = json!(["window", stream.value(5)]);
        let key = region(Some(monitor.clone().into()));
        // A member the canonical form refuses (a non-integer float) is
        // refused by the key too.
        if canonical_json(&monitor).is_ok() {
            let bytes = key.encode().expect("the region key encodes");
            assert_region_bytes(&monitor, bytes.as_bytes());
            encoded_count += 1;
        } else {
            assert_eq!(
                key.encode(),
                Err(super::ExactProbabilityGraphError::ExpansionRefused),
                "{monitor}"
            );
            refused_count += 1;
        }
    }
    assert!(encoded_count > 100);
    assert!(refused_count > 0);
}

/// A nest of `depth` single-key objects, or alternating objects and arrays,
/// ending in `leaf`.
fn nest(depth: usize, mixed: bool, leaf: Value) -> Value {
    let mut member = leaf;
    for level in 0..depth {
        member = if mixed && level % 2 == 0 {
            Value::Array(vec![json!(level), member])
        } else {
            let mut object = serde_json::Map::new();
            object.insert("k".to_owned(), member);
            Value::Object(object)
        };
    }
    member
}

/// Clone, `==` and drop of members built from Object frames 100,000 deep, on a
/// 512 KiB stack: the Object branches of the clone and the comparison.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_object_member_clones_compares_and_drops_on_a_small_stack() {
    for mixed in [false, true] {
        on_small_stack(move || {
            let original = MonitorMember::from(nest(DEPTH, mixed, json!({"a": [1.5, -2]})));
            let copy = original.clone();
            assert!(copy == original);
            let other = MonitorMember::from(nest(DEPTH, mixed, json!({"a": [1.5, -3]})));
            assert!(other != original);
            let shorter = MonitorMember::from(nest(DEPTH - 1, mixed, json!({"a": [1.5, -2]})));
            assert!(shorter != original);
            drop(other);
            drop(shorter);
            drop(copy);
            drop(original);
        });
    }
}
