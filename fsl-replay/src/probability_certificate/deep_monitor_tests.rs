// SPDX-License-Identifier: AGPL-3.0-or-later
//! `digital_probability_product_key` with a monitor member 100,000 levels deep
//! on a 512 KiB stack (QSL-3996): the key is written from the moved member, and
//! each early refusal drops the member from a heap stack.

use super::{
    canonical_json, digital_probability_product_key, DigitalClockKey, DigitalDeadlineKey,
    DigitalProductKeyInput, DigitalTail, MonitorMember, RegionKey,
};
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

/// Every early refusal that can follow the monitor's arrival leaves the deep
/// member to its guard: a zero scale, two claim clocks, a clock of the wrong
/// shape, a clock past its cap, a repeated clock, and a deadline, elapsed
/// clock or window clock past its cap.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn an_early_refusal_drops_a_deep_monitor_on_a_small_stack() {
    let refusals: Vec<(&str, Box<dyn Fn(&mut DigitalProductKeyInput) + Send>)> = vec![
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
        match self.next(if depth == 0 { 4 } else { 6 }) {
            0 => Value::Null,
            1 => json!(self.next(2) == 0),
            2 => json!(self.next(1_000)),
            3 => json!(format!("s{}", self.next(50))),
            4 => Value::Array((0..self.next(4)).map(|_| self.value(depth - 1)).collect()),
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
        ]))
        .unwrap();
        let key = digital_probability_product_key(input(Some(value.clone()))).unwrap();
        assert_eq!(key.as_bytes(), expected.as_slice());
    }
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
