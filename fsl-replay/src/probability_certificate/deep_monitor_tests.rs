// SPDX-License-Identifier: AGPL-3.0-or-later
//! `digital_probability_product_key` with a monitor member 100,000 levels deep
//! on a 512 KiB stack (QSL-3996): the key is written from the moved member, and
//! each early refusal drops the member from a heap stack.

use super::{
    digital_probability_product_key, DigitalClockKey, DigitalDeadlineKey, DigitalProductKeyInput,
    DigitalTail,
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
        monitor,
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
