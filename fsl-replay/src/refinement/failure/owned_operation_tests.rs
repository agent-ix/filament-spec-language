// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual protocol-path payloads, derived formatting and shared-owner release.

use super::{ProtocolCandidate, ProtocolPathNode, ProtocolTransition};
use fsl_eval::simulation::protocol::ThreadPath;
use ix_trace_rs::trace;
use std::fmt::{self, Write};
use std::sync::Arc;

#[path = "protocol_fixture.rs"]
mod protocol_fixture;

mod prior {
    use super::*;
    #[derive(Debug)]
    #[allow(dead_code, reason = "prior fields are read by derived Debug")]
    pub(super) struct ProtocolPathNode {
        pub(super) previous: Option<Arc<ProtocolPathNode>>,
        pub(super) transition: Arc<ProtocolTransition>,
        pub(super) candidate: Arc<ProtocolCandidate>,
        pub(super) candidate_key: Vec<u8>,
    }
}

fn prior(value: &ProtocolPathNode) -> prior::ProtocolPathNode {
    prior::ProtocolPathNode {
        previous: value
            .previous
            .as_ref()
            .map(|previous| Arc::new(prior(previous))),
        transition: value.transition.clone(),
        candidate: value.candidate.clone(),
        candidate_key: value.candidate_key.clone(),
    }
}

fn formats(value: &impl fmt::Debug) -> [String; 6] {
    [
        format!("{value:?}"),
        format!("{value:#?}"),
        format!("{value:x?}"),
        format!("{value:X?}"),
        format!("{value:#x?}"),
        format!("{value:#X?}"),
    ]
}

struct Refusing;
impl Write for Refusing {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

fn node(
    previous: Option<Arc<ProtocolPathNode>>,
    candidate: &ProtocolCandidate,
    index: u64,
) -> ProtocolPathNode {
    ProtocolPathNode {
        previous,
        transition: Arc::new(ProtocolTransition::fork(
            ThreadPath::root(index),
            "fork\n雪",
        )),
        candidate: Arc::new(candidate.clone()),
        candidate_key: index.to_be_bytes().to_vec(),
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn protocol_path_debug_matches_the_derived_form_and_propagates_sink_errors() {
    let candidate = protocol_fixture::candidate();
    let mut tail = None;
    for level in 0..4 {
        let value = node(tail, &candidate, level);
        assert_eq!(formats(&value), formats(&prior(&value)));
        let copy = value.clone();
        assert!(Arc::ptr_eq(&copy.transition, &value.transition));
        assert!(Arc::ptr_eq(&copy.candidate, &value.candidate));
        if let (Some(left), Some(right)) = (&copy.previous, &value.previous) {
            assert!(Arc::ptr_eq(left, right));
        }
        for mode in 0..6 {
            let failed = match mode {
                0 => write!(Refusing, "{value:?}"),
                1 => write!(Refusing, "{value:#?}"),
                2 => write!(Refusing, "{value:x?}"),
                3 => write!(Refusing, "{value:X?}"),
                4 => write!(Refusing, "{value:#x?}"),
                _ => write!(Refusing, "{value:#X?}"),
            };
            assert!(failed.is_err());
        }
        tail = Some(Arc::new(value));
    }
}

#[derive(Default)]
struct Counted {
    bytes: usize,
    nodes: usize,
}
impl Write for Counted {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.bytes += text.len();
        if text == "ProtocolPathNode" {
            self.nodes += 1;
        }
        Ok(())
    }
}

/// Candidate and transition payloads are genuine, bounded protocol values.
/// This qualifies the actual node, not arbitrary depth inside those payloads.
#[test]
#[trace("FR-356-AC-14")]
fn actual_protocol_path_debug_shared_owners_and_last_owner_drop_use_a_small_stack() {
    let candidate = protocol_fixture::candidate();
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let shared_candidate = Arc::new(candidate);
            let shared_transition =
                Arc::new(ProtocolTransition::join(ThreadPath::root(7), "joined"));
            let candidate_weak = Arc::downgrade(&shared_candidate);
            let transition_weak = Arc::downgrade(&shared_transition);
            let mut tail = None;
            let mut first_unique = None;
            for level in 0..100_000 {
                let mut value = node(tail, &shared_candidate, level);
                if level % 2 == 0 {
                    value.candidate = shared_candidate.clone();
                    value.transition = shared_transition.clone();
                } else if first_unique.is_none() {
                    first_unique = Some((
                        Arc::downgrade(&value.candidate),
                        Arc::downgrade(&value.transition),
                    ));
                }
                tail = Some(Arc::new(value));
            }
            let tail = tail.unwrap();
            let mut output = Counted::default();
            write!(output, "{tail:?}").unwrap();
            assert_eq!(output.nodes, 100_000);
            assert!(output.bytes > 100_000 * 100);
            let kept = tail.previous.as_ref().unwrap().clone();
            let kept_weak = Arc::downgrade(&kept);
            drop(tail);
            assert_eq!(Arc::strong_count(&kept), 1);
            assert_eq!(kept.candidate_key, 99_998_u64.to_be_bytes());
            // The retained predecessor still owns the real payload-bearing chain.
            let mut depth = 0;
            let mut at = Some(kept.as_ref());
            while let Some(node) = at {
                depth += 1;
                at = node.previous.as_deref();
            }
            assert_eq!(depth, 99_999);
            assert!(first_unique.as_ref().unwrap().0.upgrade().is_some());
            drop(kept);
            assert!(kept_weak.upgrade().is_none());
            let (unique_candidate, unique_transition) = first_unique.unwrap();
            assert!(unique_candidate.upgrade().is_none());
            assert!(unique_transition.upgrade().is_none());
            assert_eq!(Arc::strong_count(&shared_candidate), 1);
            assert_eq!(Arc::strong_count(&shared_transition), 1);
            assert!(candidate_weak.upgrade().is_some());
            assert!(transition_weak.upgrade().is_some());
            drop(shared_candidate);
            drop(shared_transition);
            assert!(candidate_weak.upgrade().is_none());
            assert!(transition_weak.upgrade().is_none());
        })
        .unwrap()
        .join()
        .unwrap();
}
