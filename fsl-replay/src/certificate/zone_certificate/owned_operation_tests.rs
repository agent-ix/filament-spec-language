// SPDX-License-Identifier: AGPL-3.0-or-later
//! Operation-specific qualification of the existing iterative component
//! numbering, retaining its breadth-first levels Debug representation.

use super::{AcceptanceSet, ComponentReason, Components, FairnessMember};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::trace;

fn member(constraint: usize, transition: bool) -> FairnessMember {
    FairnessMember {
        constraint,
        transition: transition.then(|| {
            ModelTransition::new(
                r#""step""#.to_owned(),
                Some(r#"{"object":"r"}"#.to_owned()),
                vec!["[1,true]".to_owned()],
                filament_canonical::Limits::new(4096),
            )
            .expect("canonical bounded transition payload")
        }),
    }
}

fn copied_reason(reason: &ComponentReason) -> ComponentReason {
    match reason {
        ComponentReason::Acyclic => ComponentReason::Acyclic,
        ComponentReason::Lacks(set) => ComponentReason::Lacks(*set),
        ComponentReason::Weak(fairness) => ComponentReason::Weak(fairness.clone()),
        ComponentReason::Strong {
            constraints,
            nested,
        } => ComponentReason::Strong {
            constraints: constraints.clone(),
            nested: Box::new(copied(nested)),
        },
    }
}

fn copied(components: &Components) -> Components {
    Components {
        numbering: components.numbering.clone(),
        reasons: components.reasons.iter().map(copied_reason).collect(),
    }
}

fn same_reason(left: &ComponentReason, right: &ComponentReason) -> bool {
    match (left, right) {
        (ComponentReason::Acyclic, ComponentReason::Acyclic) => true,
        (ComponentReason::Lacks(left), ComponentReason::Lacks(right)) => left == right,
        (ComponentReason::Weak(left), ComponentReason::Weak(right)) => left == right,
        (
            ComponentReason::Strong {
                constraints: left_constraints,
                nested: left,
            },
            ComponentReason::Strong {
                constraints: right_constraints,
                nested: right,
            },
        ) => left_constraints == right_constraints && same(left, right),
        _ => false,
    }
}

fn same(left: &Components, right: &Components) -> bool {
    left.numbering == right.numbering
        && left.reasons.len() == right.reasons.len()
        && left
            .reasons
            .iter()
            .zip(&right.reasons)
            .all(|(left, right)| same_reason(left, right))
}

mod oracle {
    use super::{AcceptanceSet, FairnessMember};

    #[derive(Debug)]
    pub(super) struct Components<'a> {
        pub(super) levels: Vec<(&'a [Option<usize>], Vec<Reason<'a>>)>,
    }

    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "fields are read by the independent derived Debug oracle"
    )]
    pub(super) enum Reason<'a> {
        Leaf(ComponentReason<'a>),
        Strong(&'a [FairnessMember], usize),
    }

    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "fields are read by the independent derived Debug oracle"
    )]
    pub(super) enum ComponentReason<'a> {
        Acyclic,
        Lacks(AcceptanceSet),
        Weak(&'a FairnessMember),
        Strong {
            constraints: &'a [FairnessMember],
            nested: Components<'a>,
        },
    }
}

fn shown_reason(reason: &ComponentReason) -> oracle::ComponentReason<'_> {
    match reason {
        ComponentReason::Acyclic => oracle::ComponentReason::Acyclic,
        ComponentReason::Lacks(set) => oracle::ComponentReason::Lacks(*set),
        ComponentReason::Weak(member) => oracle::ComponentReason::Weak(member),
        ComponentReason::Strong {
            constraints,
            nested,
        } => oracle::ComponentReason::Strong {
            constraints,
            nested: shown(nested),
        },
    }
}

fn at_depth<'a>(components: &'a Components, depth: usize, found: &mut Vec<&'a Components>) {
    if depth == 0 {
        found.push(components);
    } else {
        for reason in &components.reasons {
            if let ComponentReason::Strong { nested, .. } = reason {
                at_depth(nested, depth - 1, found);
            }
        }
    }
}

fn shown(components: &Components) -> oracle::Components<'_> {
    let mut order = Vec::new();
    for depth in 0.. {
        let before = order.len();
        at_depth(components, depth, &mut order);
        if before == order.len() {
            break;
        }
    }
    oracle::Components {
        levels: order
            .iter()
            .map(|components| {
                (
                    components.numbering.as_slice(),
                    components
                        .reasons
                        .iter()
                        .map(|reason| match reason {
                            ComponentReason::Strong {
                                constraints,
                                nested,
                            } => oracle::Reason::Strong(
                                constraints,
                                order
                                    .iter()
                                    .position(|candidate| std::ptr::eq(*candidate, &**nested))
                                    .expect("every nested numbering was collected"),
                            ),
                            leaf => oracle::Reason::Leaf(shown_reason(leaf)),
                        })
                        .collect(),
                )
            })
            .collect(),
    }
}

fn generated(seed: &mut u64, depth: usize) -> Components {
    *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
    let numbering = vec![
        None,
        Some(0),
        Some(usize::try_from(*seed % 17).expect("small index")),
    ];
    let mut reasons = vec![
        ComponentReason::Acyclic,
        ComponentReason::Lacks(AcceptanceSet::Automaton(255)),
        ComponentReason::Lacks(AcceptanceSet::Divergence),
        ComponentReason::Lacks(AcceptanceSet::Position),
        ComponentReason::Weak(member(17, *seed & 16 != 0)),
    ];
    if depth > 0 {
        let at = usize::try_from(*seed % 6).expect("small insertion slot");
        let nested = generated(seed, depth - 1);
        reasons.insert(
            at,
            ComponentReason::Strong {
                constraints: vec![member(31, false), member(255, true)],
                nested: Box::new(nested),
            },
        );
        reasons.push(ComponentReason::Strong {
            constraints: vec![],
            nested: Box::new(Components {
                numbering: vec![],
                reasons: vec![],
            }),
        });
    }
    Components { numbering, reasons }
}

#[test]
#[trace("FR-356-AC-14")]
fn component_numbering_traits_keep_recursive_semantics_and_levels_format() {
    let mut seed = 0x9e3779b97f4a7c15;
    let mut samples = vec![Components {
        numbering: vec![],
        reasons: vec![],
    }];
    samples.extend((0..24).map(|depth| generated(&mut seed, depth % 4)));
    for components in &samples {
        let copy = components.clone();
        assert!(same(&copy, &copied(components)));
        assert_eq!(copy, *components);
        let expected = shown(components);
        assert!(!expected.levels.is_empty());
        assert_eq!(format!("{components:?}"), format!("{expected:?}"));
        assert_eq!(format!("{components:#?}"), format!("{expected:#?}"));
        assert_eq!(format!("{components:x?}"), format!("{expected:x?}"));
        assert_eq!(format!("{components:X?}"), format!("{expected:X?}"));
        assert_eq!(format!("{components:#x?}"), format!("{expected:#x?}"));
        assert_eq!(format!("{components:#X?}"), format!("{expected:#X?}"));
        for other in &samples {
            assert_eq!(components == other, same(components, other));
        }
        for reason in &components.reasons {
            assert!(same_reason(&reason.clone(), &copied_reason(reason)));
            let expected = shown_reason(reason);
            assert_eq!(format!("{reason:?}"), format!("{expected:?}"));
            assert_eq!(format!("{reason:#?}"), format!("{expected:#?}"));
            assert_eq!(format!("{reason:x?}"), format!("{expected:x?}"));
            assert_eq!(format!("{reason:X?}"), format!("{expected:X?}"));
            assert_eq!(format!("{reason:#x?}"), format!("{expected:#x?}"));
            assert_eq!(format!("{reason:#X?}"), format!("{expected:#X?}"));
            for other in &components.reasons {
                assert_eq!(reason == other, same_reason(reason, other));
            }
        }
    }
}

fn deep(depth: usize) -> Components {
    let mut components = Components {
        numbering: vec![Some(255)],
        reasons: vec![ComponentReason::Acyclic],
    };
    for level in 0..depth {
        let mut reasons = vec![
            ComponentReason::Acyclic,
            ComponentReason::Lacks(AcceptanceSet::Divergence),
            ComponentReason::Weak(member(17, false)),
            ComponentReason::Lacks(AcceptanceSet::Position),
        ];
        reasons.insert(
            level % 5,
            ComponentReason::Strong {
                constraints: if level % 2 == 0 {
                    vec![]
                } else {
                    vec![member(31, false)]
                },
                nested: Box::new(components),
            },
        );
        components = Components {
            numbering: vec![None, Some(level % 5)],
            reasons,
        };
    }
    components
}

#[test]
#[trace("FR-356-AC-14")]
fn deep_component_numbering_and_reason_owners_clone_compare_format_and_drop() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let components = deep(DEPTH);
        let mut copy = components.clone();
        assert_eq!(components, copy);
        let text = format!("{components:?}");
        assert!(text.starts_with("Components { levels: ["));
        assert_eq!(text.matches("Strong(").count(), DEPTH);
        assert_eq!(text.matches("Leaf(Acyclic)").count(), DEPTH + 1);
        assert_eq!(format!("{copy:?}"), text);
        let mut at = &mut copy;
        for _ in 0..DEPTH {
            at = at.reasons.iter_mut().find_map(|reason| match reason {
                ComponentReason::Strong { nested, .. } => Some(&mut **nested),
                _ => None,
            }).expect("the deep fixture has one nested spine");
        }
        at.numbering[0] = Some(256);
        assert_ne!(components, copy, "a differing deepest numbering must affect equality");
        assert_eq!(format!("{components:?}"), text, "the copied nested owner is independent");
        let reason = ComponentReason::Strong {
            constraints: vec![member(17, false)], nested: Box::new(components),
        };
        let reason_copy = reason.clone();
        assert_eq!(reason, reason_copy);
            let changed_reason = ComponentReason::Strong {
                constraints: vec![member(17, false)],
                nested: Box::new(copy),
            };
            assert_ne!(reason, changed_reason, "a deepest change must affect standalone reason equality");
        let printed = format!("{reason_copy:?}");
        assert!(printed.starts_with("Strong { constraints: [FairnessMember { constraint: 17, transition: None }], nested: Components { levels: ["));
        assert_eq!(printed.matches("Strong(").count(), DEPTH);
        // The Components and both standalone Strong owners release normally
        // at scope end; no arena, raw JSON tree or forgotten owner is involved.
    }).expect("thread starts").join().expect("actual component owners fit a 512 KiB stack");
}
