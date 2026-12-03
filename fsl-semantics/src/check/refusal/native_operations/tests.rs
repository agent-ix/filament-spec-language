// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use crate::check::protocol_obligation::{ObligationOwner, ObligationStage};
use crate::check::refusal::{PredicateRole, SlotKind};
use filament_checked::key::DeclarationKey;
use fsl_foundation::Span;
use ix_trace_rs::trace;

mod oracle;

const SPAN: Span = Span { start: 17, end: 31 };

fn leaf(seed: usize) -> CheckCause {
    match seed % 4 {
        0 => CheckCause::MissingName(format!("missing-{seed}")),
        1 => CheckCause::UnknownField {
            owner: format!("owner-{seed}").into(),
            field: "field".into(),
            span: Some(SPAN),
        },
        2 => CheckCause::LayerEquality {
            selected: crate::value::layer::HeaderLayer::ValueComplete,
            required: crate::value::layer::HeaderLayer::ValueComplete,
            span: Some(SPAN),
        },
        _ => CheckCause::NullExpression,
    }
}

fn wrap(cause: CheckCause, seed: usize) -> CheckCause {
    match seed % 10 {
        0 => CheckCause::StateModel(Edge::new(StateModelRefusal {
            cause,
            absent_dereferenced_model_field: seed.is_multiple_of(2),
            receiver: None,
        })),
        1 => CheckCause::TypeInvariant(Edge::new(TypeInvariantRefusal {
            clause: DeclarationKey::fixture("clause"),
            position: seed,
            cause,
        })),
        2 => CheckCause::Terminal(Edge::new(TerminalRefusal {
            declaration: seed,
            cause,
        })),
        3 => CheckCause::Refinement(Edge::new(RefinementRefusal {
            refinement: format!("refinement-{seed}"),
            span: SPAN,
            cause: RefinementCause::Check(cause),
        })),
        4 => CheckCause::StateGraph(Edge::new(StateGraphCause::Predicate {
            role: PredicateRole::Target,
            span: SPAN,
            cause: Box::new(cause),
        })),
        5 => CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::KeyClause {
            channel: format!("channel-{seed}"),
            cause: Box::new(cause),
            span: SPAN,
        })),
        6 => CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::SlotClause {
            node: format!("node-{seed}"),
            slot: SlotKind::Condition,
            cause: Box::new(cause),
            span: SPAN,
        })),
        7 => CheckCause::Temporal(Edge::new(TemporalCause::TimedPredicate {
            cause: Box::new(cause),
            span: SPAN,
        })),
        8 => CheckCause::ProtocolObligation(Edge::new(ObligationCause::Clause {
            stage: ObligationStage::ProtocolActivation,
            owner: ObligationOwner::Protocol,
            cause: Box::new(cause),
            span: SPAN,
        })),
        _ => CheckCause::Temporal(Edge::new(TemporalCause::Multiple {
            causes: vec![
                TemporalCause::TimedPredicate {
                    cause: Box::new(cause),
                    span: SPAN,
                },
                TemporalCause::DuplicateTimeSource {
                    model: format!("model-{seed}"),
                    first: SPAN,
                    span: SPAN,
                },
            ],
        })),
    }
}

fn mixed(seed: usize, depth: usize) -> CheckCause {
    (0..depth).fold(leaf(seed), |cause, level| wrap(cause, seed + level))
}

fn raw(seed: usize, depth: usize) -> TemporalCause {
    TemporalCause::Multiple {
        causes: vec![
            TemporalCause::TimedPredicate {
                cause: Box::new(mixed(seed, depth)),
                span: SPAN,
            },
            TemporalCause::InvertedInterval {
                lower: 0x123,
                upper: seed as u64,
                span: SPAN,
            },
        ],
    }
}

#[derive(Default, Debug, PartialEq)]
struct Events(Vec<(&'static str, Vec<u8>)>);

macro_rules! hash_events {
    ($($method:ident : $ty:ty),* $(,)?) => { $(
        fn $method(&mut self, value: $ty) {
            self.0.push((stringify!($method), value.to_le_bytes().to_vec()));
        }
    )* };
}

impl Hasher for Events {
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0.push(("write", bytes.to_vec()));
    }
    hash_events! {
        write_u8: u8, write_u16: u16, write_u32: u32, write_u64: u64,
        write_u128: u128, write_usize: usize, write_i8: i8, write_i16: i16,
        write_i32: i32, write_i64: i64, write_i128: i128, write_isize: isize,
    }
}

fn events(value: &impl Hash) -> Events {
    let mut events = Events::default();
    value.hash(&mut events);
    events
}

fn modes(value: &impl fmt::Debug) -> [String; 6] {
    [
        format!("{value:?}"),
        format!("{value:#?}"),
        format!("{value:x?}"),
        format!("{value:X?}"),
        format!("{value:#x?}"),
        format!("{value:#X?}"),
    ]
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_generated_shallow_matches_original_derived() {
    for seed in 0..40 {
        for depth in 0..5 {
            let value = raw(seed, depth);
            let old = oracle::TemporalCause::from(&value);
            assert_eq!(modes(&value), modes(&old), "seed {seed} depth {depth}");
            assert_eq!(events(&value), events(&old), "seed {seed} depth {depth}");
            let cloned = value.clone();
            assert_eq!(oracle::TemporalCause::from(&cloned), old.clone());
            assert_eq!(value, cloned);
            for other in [raw(seed, depth), raw(seed + 1, depth), raw(seed, depth + 1)] {
                assert_eq!(value == other, old == oracle::TemporalCause::from(&other));
            }
        }
    }
    let empty = TemporalCause::Multiple { causes: Vec::new() };
    assert_eq!(modes(&empty), modes(&oracle::TemporalCause::from(&empty)));
    assert_eq!(events(&empty), events(&oracle::TemporalCause::from(&empty)));
}

struct RefusingSink {
    remaining: usize,
    written: String,
}

impl fmt::Write for RefusingSink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let count = self.remaining.min(text.len());
        self.written.push_str(&text[..count]);
        self.remaining -= count;
        if count < text.len() {
            Err(fmt::Error)
        } else {
            Ok(())
        }
    }
}

fn refusing_modes(value: &impl fmt::Debug, limit: usize) -> [(fmt::Result, String); 6] {
    macro_rules! attempt {
        ($mode:literal) => {{
            let mut sink = RefusingSink {
                remaining: limit,
                written: String::new(),
            };
            let result = fmt::write(&mut sink, format_args!($mode, value));
            (result, sink.written)
        }};
    }
    [
        attempt!("{:?}"),
        attempt!("{:#?}"),
        attempt!("{:x?}"),
        attempt!("{:X?}"),
        attempt!("{:#x?}"),
        attempt!("{:#X?}"),
    ]
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_formatter_propagates_original_failure() {
    for seed in 0..10 {
        let value = raw(seed, 4);
        let old = oracle::TemporalCause::from(&value);
        for limit in [0, 1, 7, 31, 83, 200] {
            assert_eq!(refusing_modes(&value, limit), refusing_modes(&old, limit));
        }
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_field_machine_keeps_order_and_equality_short_circuit() {
    use std::{cell::RefCell, rc::Rc};

    struct Probe {
        label: usize,
        events: Rc<RefCell<Vec<usize>>>,
    }
    impl Clone for Probe {
        fn clone(&self) -> Self {
            self.events.borrow_mut().push(self.label);
            Self {
                label: self.label,
                events: self.events.clone(),
            }
        }
    }
    impl PartialEq for Probe {
        fn eq(&self, other: &Self) -> bool {
            self.events.borrow_mut().push(self.label);
            self.label == other.label
        }
    }

    let log = Rc::new(RefCell::new(Vec::new()));
    let first = Probe {
        label: 1,
        events: log.clone(),
    };
    let second = Probe {
        label: 2,
        events: log.clone(),
    };
    let different = Probe {
        label: 3,
        events: log.clone(),
    };
    let tasks = vec![
        EqualTask::Field(&second, &second),
        EqualTask::Field(&first, &different),
    ];
    assert!(!equal_tasks(tasks));
    assert_eq!(
        *log.borrow(),
        [1],
        "a later payload is never compared after a mismatch"
    );
    log.borrow_mut().clear();
    assert!(equal_tasks(vec![
        EqualTask::Field(&second, &second),
        EqualTask::Field(&first, &first)
    ]));
    assert_eq!(*log.borrow(), [1, 2]);
    log.borrow_mut().clear();
    let original = (first.clone(), second.clone());
    let old_order = log.borrow().clone();
    drop(original);
    log.borrow_mut().clear();
    let values = clone_tasks(vec![CloneTask::Field(&second), CloneTask::Field(&first)]);
    assert_eq!(*log.borrow(), old_order);

    let native = TemporalCause::TimedPredicate {
        cause: Box::new(CheckCause::MissingSelf),
        span: SPAN,
    };
    let mut tasks = Vec::new();
    CauseNode::TemporalCause(&native).clone_fields(&mut tasks);
    assert!(matches!(
        tasks.pop(),
        Some(CloneTask::Node(CauseNode::CheckCause(_)))
    ));
    assert!(
        matches!(tasks.pop(), Some(CloneTask::Field(_))),
        "the span after the child stays after it"
    );
    assert!(matches!(tasks.pop(), Some(CloneTask::Build(_))));
    drop(values);
}

#[derive(Default)]
struct CountSink(usize);
impl fmt::Write for CountSink {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.len();
        Ok(())
    }
}

fn small_stack(run: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

// Compact formatting avoids the quadratic output of alternate indentation.
// Payloads are bounded native fixtures; no arbitrary generic callback is tested.
#[trace("FR-356-AC-14")]
#[test]
fn native_cause_clone_mixed_100000_on_512k() {
    small_stack(|| {
        let value = raw(0, 100_000);
        let cloned = value.clone();
        assert!(matches!(cloned, TemporalCause::Multiple { .. }));
        drop(cloned);
        drop(value);
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_equal_mixed_100000_on_512k() {
    small_stack(|| {
        let left = raw(0, 100_000);
        let right = raw(0, 100_000);
        assert!(left == right);
        let different = raw(1, 100_000);
        assert!(left != different);
        drop((left, right, different));
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_hash_mixed_100000_on_512k() {
    small_stack(|| {
        let value = raw(0, 100_000);
        let mut state = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut state);
        assert_ne!(state.finish(), 0);
        drop(value);
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_debug_mixed_100000_on_512k() {
    small_stack(|| {
        let value = raw(0, 100_000);
        let mut sink = CountSink::default();
        fmt::write(&mut sink, format_args!("{value:?}")).unwrap();
        assert!(sink.0 > 100_000);
        drop(value);
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_drop_raw_mixed_100000_on_512k() {
    small_stack(|| drop(raw(0, 100_000)));
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_drop_raw_multiple_100000_on_512k() {
    small_stack(|| {
        let value = (0..100_000).fold(TemporalCause::MissingInterval { span: SPAN }, |value, _| {
            TemporalCause::Multiple {
                causes: vec![value],
            }
        });
        drop(value);
    });
}

#[trace("FR-356-AC-14")]
#[test]
fn native_cause_edge_into_inner_retains_normal_owner_operations() {
    small_stack(|| {
        let CheckCause::Temporal(edge) = wrap(mixed(0, 100_000), 7) else {
            unreachable!()
        };
        let raw = edge.into_inner();
        let cloned = raw.clone();
        assert!(raw == cloned);
        assert_eq!(events(&raw), events(&cloned));
        drop((raw, cloned));
    });
}
