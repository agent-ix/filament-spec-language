// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual protocol-path payloads, derived formatting and shared-owner release.

use super::{ProtocolCandidate, ProtocolClassKey, ProtocolPathNode, ProtocolTransition};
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

/// FR-217-AC-4, FR-217-AC-7 and FR-339-AC-1: the checker's own class and
/// constraint derivation equals the producer's over every member and every
/// transition the fixture reaches.
#[test]
#[trace("FR-217-AC-4", "FR-217-AC-7", "FR-339-AC-1")]
fn the_checker_derives_the_producer_s_classes_and_constraints() {
    use crate::certificate::protocol_fairness::{class_of, protocol_constraints};
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    use fsl_eval::fairness::Identity;
    use fsl_eval::simulation::protocol::{
        FairnessOrigin, ProtocolClass, ProtocolFairness, ProtocolTarget,
    };

    let (transitions, set, _) = protocol_fixture::reached_transitions();
    assert!(transitions.len() > 3, "{transitions:?}");
    let mut members = set;
    let mut targets = vec![
        ProtocolTarget::Root,
        ProtocolTarget::branch("Main", "left"),
        ProtocolTarget::CompensationTemplate {
            template: "Flow::undo".to_owned(),
        },
    ];
    for transition in &transitions {
        if let Some(node) = transition.node() {
            targets.push(ProtocolTarget::AttemptNode {
                node: node.to_owned(),
            });
        }
        if let Some(application) = transition.applied_application() {
            targets.push(ProtocolTarget::Operation {
                name: application.operation().to_owned(),
            });
        }
    }
    for target in targets {
        for kind in [FairnessKind::Weak, FairnessKind::Strong] {
            for granularity in [FairnessGranularity::Whole, FairnessGranularity::Each] {
                members.push(ProtocolFairness::new(
                    kind,
                    target.clone(),
                    granularity,
                    FairnessOrigin::Authored,
                ));
            }
        }
    }
    let mut classed = 0;
    for member in &members {
        for transition in &transitions {
            let producer = member.class_of(transition).map(|class| match class {
                ProtocolClass::Whole => ProtocolClassKey::Whole,
                ProtocolClass::Application(transition) => {
                    ProtocolClassKey::Application(transition)
                }
                ProtocolClass::Thread(thread) => ProtocolClassKey::Thread(thread),
            });
            classed += usize::from(producer.is_some());
            assert_eq!(class_of(member, transition), producer, "{member:?}");
        }
    }
    assert!(classed > 0);
    let number = |transition: &ProtocolTransition| -> Result<Identity, ()> {
        transitions
            .iter()
            .position(|known| known == transition)
            .map(|index| Identity::new(index as u64))
            .ok_or(())
    };
    let producer =
        fsl_eval::simulation::protocol::protocol_constraints(&members, &transitions, number)
            .expect("numbered");
    let checker = protocol_constraints(&members, &transitions, number).expect("numbered");
    assert!(!checker.is_empty());
    assert_eq!(checker, producer);
}
