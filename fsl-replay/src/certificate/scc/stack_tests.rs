// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component traits and ordered native bytes preserve shallow behavior and
//! traverse deep mixed fairness refinements on a small stack.

use std::cell::RefCell;
use std::rc::Rc;

use fsl_eval::automaton::AutomatonStateKey;
use fsl_eval::simulation::StateKey;
use ix_trace_rs::trace;

use super::{Component, ComponentCertificate, ComponentWitness, ProductStateRef};
use crate::certificate::closure::ClosureCertificate;

mod derived {
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub(super) struct Component {
        pub(super) states: Vec<u32>,
        pub(super) witness: ComponentWitness,
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    pub(super) enum ComponentWitness {
        Trivial,
        MissingAcceptance {
            set: u32,
        },
        UnfairWeak {
            constraint: u32,
        },
        UnfairVisibility {
            constraints: Vec<u32>,
            sub: Vec<Component>,
        },
        UnfairStrong {
            constraints: Vec<u32>,
            sub: Vec<Component>,
        },
    }
}

fn mirrored(component: &Component<u32>) -> derived::Component {
    let witness = match &component.witness {
        ComponentWitness::Trivial => derived::ComponentWitness::Trivial,
        ComponentWitness::MissingAcceptance { set } => {
            derived::ComponentWitness::MissingAcceptance { set: *set }
        }
        ComponentWitness::UnfairWeak { constraint } => derived::ComponentWitness::UnfairWeak {
            constraint: *constraint,
        },
        ComponentWitness::UnfairVisibility { constraints, sub } => {
            derived::ComponentWitness::UnfairVisibility {
                constraints: constraints.clone(),
                sub: sub.iter().map(mirrored).collect(),
            }
        }
        ComponentWitness::UnfairStrong { constraints, sub } => {
            derived::ComponentWitness::UnfairStrong {
                constraints: constraints.clone(),
                sub: sub.iter().map(mirrored).collect(),
            }
        }
    };
    derived::Component {
        states: component.states.clone(),
        witness,
    }
}

fn corpus() -> Vec<Component<u32>> {
    let leaf = |witness| Component {
        states: vec![16, 255],
        witness,
    };
    vec![
        Component {
            states: vec![],
            witness: ComponentWitness::Trivial,
        },
        leaf(ComponentWitness::Trivial),
        leaf(ComponentWitness::MissingAcceptance { set: u32::MAX }),
        leaf(ComponentWitness::UnfairWeak { constraint: 31 }),
        leaf(ComponentWitness::UnfairVisibility {
            constraints: vec![],
            sub: vec![],
        }),
        leaf(ComponentWitness::UnfairStrong {
            constraints: vec![16, 255],
            sub: vec![],
        }),
        leaf(ComponentWitness::UnfairStrong {
            constraints: vec![17, 17],
            sub: vec![
                leaf(ComponentWitness::MissingAcceptance { set: 32 }),
                leaf(ComponentWitness::UnfairVisibility {
                    constraints: vec![255],
                    sub: vec![leaf(ComponentWitness::UnfairWeak { constraint: 256 })],
                }),
            ],
        }),
    ]
}

#[test]
#[trace("FR-356-AC-11")]
fn component_traits_match_derived_variants_fields_and_formats() {
    let samples = corpus();
    for sample in &samples {
        let mirror = mirrored(sample);
        assert_eq!(format!("{sample:?}"), format!("{mirror:?}"));
        assert_eq!(format!("{sample:#?}"), format!("{mirror:#?}"));
        assert_eq!(format!("{sample:x?}"), format!("{mirror:x?}"));
        assert_eq!(format!("{sample:X?}"), format!("{mirror:X?}"));
        assert_eq!(format!("{sample:#x?}"), format!("{mirror:#x?}"));
        assert_eq!(format!("{sample:#X?}"), format!("{mirror:#X?}"));
        let witness = &sample.witness;
        let expected = &mirror.witness;
        assert_eq!(format!("{witness:?}"), format!("{expected:?}"));
        assert_eq!(format!("{witness:#?}"), format!("{expected:#?}"));
        assert_eq!(format!("{witness:x?}"), format!("{expected:x?}"));
        assert_eq!(format!("{witness:X?}"), format!("{expected:X?}"));
        assert_eq!(format!("{witness:#x?}"), format!("{expected:#x?}"));
        assert_eq!(format!("{witness:#X?}"), format!("{expected:#X?}"));
        assert_eq!(mirrored(&sample.clone()), mirror.clone());
        assert_eq!(sample.witness, sample.witness.clone());
        for other in &samples {
            assert_eq!(sample == other, mirror == mirrored(other));
            assert_eq!(
                sample.witness == other.witness,
                mirror.witness == mirrored(other).witness
            );
        }
    }
}

#[derive(Debug)]
struct Logged {
    value: u32,
    events: Rc<RefCell<Vec<(u32, u32)>>>,
}

impl Clone for Logged {
    fn clone(&self) -> Self {
        self.events.borrow_mut().push((self.value, self.value));
        Self {
            value: self.value,
            events: self.events.clone(),
        }
    }
}

impl PartialEq for Logged {
    fn eq(&self, other: &Self) -> bool {
        self.events.borrow_mut().push((self.value, other.value));
        self.value == other.value
    }
}

fn logged(events: &Rc<RefCell<Vec<(u32, u32)>>>, value: u32) -> Component<Logged> {
    Component {
        states: vec![Logged {
            value,
            events: events.clone(),
        }],
        witness: ComponentWitness::Trivial,
    }
}

#[test]
#[trace("FR-356-AC-11")]
fn component_payload_clone_and_equality_keep_preorder_and_short_circuit() {
    let events = Rc::new(RefCell::new(Vec::new()));
    let mut root = logged(&events, 1);
    root.witness = ComponentWitness::UnfairStrong {
        constraints: vec![7],
        sub: vec![logged(&events, 2), logged(&events, 3)],
    };
    let mut copy = root.clone();
    assert_eq!(*events.borrow(), [(1, 1), (2, 2), (3, 3)]);
    events.borrow_mut().clear();
    assert_eq!(root, copy);
    assert_eq!(*events.borrow(), [(1, 1), (2, 2), (3, 3)]);
    events.borrow_mut().clear();
    let ComponentWitness::UnfairStrong { sub, .. } = &mut copy.witness else {
        panic!("strong witness")
    };
    sub[0].states[0].value = 9;
    assert_ne!(root, copy);
    assert_eq!(*events.borrow(), [(1, 1), (2, 9)]);
}

fn state(bytes: &[u8]) -> ProductStateRef {
    ProductStateRef {
        model_state: StateKey::from_canonical_bytes(bytes.to_vec()),
        automaton_state: AutomatonStateKey::imported(bytes.iter().rev().copied().collect()),
    }
}

fn certificate(component: Component) -> ComponentCertificate {
    ComponentCertificate {
        closure: ClosureCertificate {
            states: vec![state(b"closure\0\"\\\n")],
        },
        components: vec![component],
    }
}

#[test]
#[trace("FR-356-AC-11", "FR-126-AC-18")]
fn component_native_bytes_match_serde_order_for_every_witness() {
    for sample in corpus() {
        fn convert(component: &Component<u32>) -> Component {
            Component {
                states: component
                    .states
                    .iter()
                    .map(|value| state(&value.to_be_bytes()))
                    .collect(),
                witness: match &component.witness {
                    ComponentWitness::Trivial => ComponentWitness::Trivial,
                    ComponentWitness::MissingAcceptance { set } => {
                        ComponentWitness::MissingAcceptance { set: *set }
                    }
                    ComponentWitness::UnfairWeak { constraint } => ComponentWitness::UnfairWeak {
                        constraint: *constraint,
                    },
                    ComponentWitness::UnfairVisibility { constraints, sub } => {
                        ComponentWitness::UnfairVisibility {
                            constraints: constraints.clone(),
                            sub: sub.iter().map(convert).collect(),
                        }
                    }
                    ComponentWitness::UnfairStrong { constraints, sub } => {
                        ComponentWitness::UnfairStrong {
                            constraints: constraints.clone(),
                            sub: sub.iter().map(convert).collect(),
                        }
                    }
                },
            }
        }
        let document = certificate(convert(&sample));
        assert_eq!(
            document.canonical_bytes().unwrap(),
            serde_json::to_vec(&document).unwrap()
        );
    }
    let empty = ComponentCertificate {
        closure: ClosureCertificate { states: vec![] },
        components: vec![],
    };
    assert_eq!(
        empty.canonical_bytes().unwrap().as_slice(),
        br#"{"closure":{"states":[]},"components":[]}"#
    );
}

fn mixed(depth: usize, leaf: &[u8]) -> Component {
    let mut component = Component {
        states: vec![state(leaf)],
        witness: ComponentWitness::Trivial,
    };
    for level in 0..depth {
        let sub = vec![component];
        component = Component {
            states: vec![state(b"branch")],
            witness: if level % 2 == 0 {
                ComponentWitness::UnfairStrong {
                    constraints: vec![17, 31],
                    sub,
                }
            } else {
                ComponentWitness::UnfairVisibility {
                    constraints: vec![19, 31],
                    sub,
                }
            },
        };
    }
    component
}

#[test]
#[trace("FR-356-AC-8", "FR-356-AC-11", "FR-126-AC-18")]
fn component_deep_mixed_refinements_clone_compare_print_encode_and_drop() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let component = mixed(DEPTH, b"leaf");
            let copy = component.clone();
            assert_eq!(component, copy);
            assert_eq!(component.witness, component.witness.clone());
            let changed = mixed(DEPTH, b"different-leaf");
            assert_ne!(component, changed);
            assert_ne!(component.witness, changed.witness);
            let printed = format!("{component:?}");
            assert_eq!(printed.matches("Component {").count(), DEPTH + 1);
            assert_eq!(printed.matches("UnfairStrong {").count(), DEPTH / 2);
            assert_eq!(printed.matches("UnfairVisibility {").count(), DEPTH / 2);
            let document = certificate(copy);
            let bytes = document.canonical_bytes().expect("ordered native bytes");
            let text = std::str::from_utf8(&bytes).expect("JSON text");
            assert!(text.starts_with(r#"{"closure":{"states":[{"model_state":"#));
            assert_eq!(text.matches(r#""kind":"unfair_strong""#).count(), DEPTH / 2);
            assert_eq!(
                text.matches(r#""kind":"unfair_visibility""#).count(),
                DEPTH / 2
            );
            assert_eq!(text.matches(r#""kind":"trivial""#).count(), 1);
            drop((component, changed, document));
        })
        .expect("thread starts")
        .join()
        .expect("mixed owners complete on a 512 KiB stack");
}
