// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent shallow derived forms and ordered payload-operation controls.

use super::{fixture_funded, project_guard_parts};
use super::{
    CheckedGuardFamily as NativeFamily, CheckedGuardPart as NativePart,
    CheckedGuardQuantifier as Quantifier,
};
use filament_contract_model::CheckedNodeId;
use filament_contract_model::CheckedTerm;
use ix_trace_rs::trace;
use std::{cell::RefCell, fmt, rc::Rc};

type Events = Rc<RefCell<Vec<(&'static str, u64)>>>;

struct Field<T> {
    value: T,
    label: &'static str,
    owner: u64,
    events: Events,
}
impl<T: Clone> Clone for Field<T> {
    fn clone(&self) -> Self {
        self.events.borrow_mut().push((self.label, self.owner));
        Self {
            value: self.value.clone(),
            label: self.label,
            owner: self.owner,
            events: self.events.clone(),
        }
    }
}
impl<T: PartialEq> PartialEq for Field<T> {
    fn eq(&self, other: &Self) -> bool {
        self.events.borrow_mut().push((self.label, self.owner));
        self.value == other.value
    }
}
impl<T: Eq> Eq for Field<T> {}
impl<T: fmt::Debug> fmt::Debug for Field<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.value.fmt(f)
    }
}

// These intentionally retain the actual type and field names for derived Debug.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedGuardPart {
    predicate: Field<CheckedNodeId>,
    binders: Field<Vec<CheckedNodeId>>,
    quantifier: Field<Option<Quantifier>>,
    families: Vec<CheckedGuardFamily>,
    constraints: Field<Vec<CheckedNodeId>>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedGuardFamily {
    domain: Field<CheckedNodeId>,
    binders: Field<Vec<CheckedNodeId>>,
    quantifier: Field<Quantifier>,
    parts: Vec<CheckedGuardPart>,
}

fn oracle(part: &NativePart, events: &Events) -> CheckedGuardPart {
    let field = |label, value| Field {
        value,
        label,
        owner: part.predicate.ordinal,
        events: events.clone(),
    };
    CheckedGuardPart {
        predicate: field("predicate", part.predicate.clone()),
        binders: Field {
            value: part.binders.clone(),
            label: "binders",
            owner: part.predicate.ordinal,
            events: events.clone(),
        },
        quantifier: Field {
            value: part.quantifier,
            label: "quantifier",
            owner: part.predicate.ordinal,
            events: events.clone(),
        },
        families: part
            .families
            .iter()
            .map(|family| CheckedGuardFamily {
                domain: Field {
                    value: family.domain.clone(),
                    label: "domain",
                    owner: family.domain.ordinal,
                    events: events.clone(),
                },
                binders: Field {
                    value: family.binders.clone(),
                    label: "binders",
                    owner: family.domain.ordinal,
                    events: events.clone(),
                },
                quantifier: Field {
                    value: family.quantifier,
                    label: "quantifier",
                    owner: family.domain.ordinal,
                    events: events.clone(),
                },
                parts: family
                    .parts
                    .iter()
                    .map(|part| oracle(part, events))
                    .collect(),
            })
            .collect(),
        constraints: Field {
            value: part.constraints.clone(),
            label: "constraints",
            owner: part.predicate.ordinal,
            events: events.clone(),
        },
    }
}

fn id(index: u64) -> CheckedNodeId {
    CheckedNodeId {
        package: "p".into(),
        path: Vec::new(),
        ordinal: index,
    }
}
fn branch(depth: usize, next: &mut u64) -> NativePart {
    *next += 1;
    let index = *next;
    let families = if depth == 0 {
        Vec::new()
    } else {
        (0..2)
            .map(|family| {
                *next += 1;
                let domain = id(*next);
                NativeFamily {
                    domain,
                    binders: vec![id(index + 100)],
                    quantifier: if family == 0 {
                        Quantifier::Each
                    } else {
                        Quantifier::Some
                    },
                    parts: (0..2).map(|_| branch(depth - 1, next)).collect(),
                }
            })
            .collect()
    };
    NativePart {
        predicate: id(index),
        binders: vec![id(index + 200)],
        quantifier: None,
        families,
        constraints: vec![id(index + 300)],
    }
}
fn format_mode(value: &impl fmt::Debug, mode: usize, out: &mut impl fmt::Write) -> fmt::Result {
    match mode {
        0 => fmt::write(out, format_args!("{value:?}")),
        1 => fmt::write(out, format_args!("{value:#?}")),
        2 => fmt::write(out, format_args!("{value:x?}")),
        3 => fmt::write(out, format_args!("{value:X?}")),
        4 => fmt::write(out, format_args!("{value:#x?}")),
        5 => fmt::write(out, format_args!("{value:#X?}")),
        _ => unreachable!(),
    }
}
struct Limited {
    remaining: usize,
    text: String,
}
impl fmt::Write for Limited {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let accepted = self.remaining.min(text.len());
        self.text.push_str(&text[..accepted]);
        self.remaining -= accepted;
        if accepted == text.len() {
            Ok(())
        } else {
            Err(fmt::Error)
        }
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn guard_families_owned_traits_match_shallow_derived_forms_and_first_mismatch() {
    for depth in 0..=2 {
        let left = branch(depth, &mut 0);
        let events = Events::default();
        let expected = oracle(&left, &events);
        let mut clone_order = Vec::new();
        let cloned = left.clone_in_order(|field, owner| clone_order.push((field, owner.ordinal)));
        events.borrow_mut().clear();
        let derived_clone = expected.clone();
        assert_eq!(
            clone_order,
            *events.borrow(),
            "derived clone payload order at depth {depth}"
        );
        assert_eq!(oracle(&cloned, &Events::default()), derived_clone);
        for mode in 0..6 {
            let mut actual = String::new();
            let mut derived = String::new();
            format_mode(&left, mode, &mut actual).unwrap();
            format_mode(&expected, mode, &mut derived).unwrap();
            assert_eq!(actual, derived, "depth {depth}, mode {mode}");
            for limit in [0, 1, derived.len() / 2, derived.len() - 1, derived.len()] {
                let mut actual = Limited {
                    remaining: limit,
                    text: String::new(),
                };
                let mut derived = Limited {
                    remaining: limit,
                    text: String::new(),
                };
                let actual_result = format_mode(&left, mode, &mut actual);
                let derived_result = format_mode(&expected, mode, &mut derived);
                assert_eq!(
                    actual_result, derived_result,
                    "format error depth {depth}, mode {mode}, limit {limit}"
                );
                assert_eq!(actual.text, derived.text);
            }
        }
        for (family, derived_family) in left.families.iter().zip(&expected.families) {
            assert_eq!(
                format!("{:?}", family.clone()),
                format!("{:?}", derived_family.clone())
            );
            assert_eq!(*family, family.clone());
            for mode in 0..6 {
                let mut actual = String::new();
                let mut derived = String::new();
                format_mode(family, mode, &mut actual).unwrap();
                format_mode(derived_family, mode, &mut derived).unwrap();
                assert_eq!(actual, derived, "family depth {depth}, mode {mode}");
                for limit in [0, 1, derived.len() / 2, derived.len() - 1, derived.len()] {
                    let mut actual = Limited {
                        remaining: limit,
                        text: String::new(),
                    };
                    let mut derived = Limited {
                        remaining: limit,
                        text: String::new(),
                    };
                    assert_eq!(
                        format_mode(family, mode, &mut actual),
                        format_mode(derived_family, mode, &mut derived)
                    );
                    assert_eq!(actual.text, derived.text);
                }
            }
        }
        for mutation in 0..10 {
            let mut right = left.clone();
            match mutation {
                0 => (),
                1 => right.predicate = id(9999),
                2 => right.binders.push(id(9999)),
                3 => right.quantifier = Some(Quantifier::Some),
                4 => right.constraints.push(id(9999)),
                _ if depth == 0 => continue,
                5 => right.families[0].domain = id(9999),
                6 => right.families[0].binders.push(id(9999)),
                7 => right.families[0].quantifier = Quantifier::Some,
                8 => {
                    right.families[0].parts[0].predicate = id(9999);
                    right.families[1].domain = id(9998);
                    right.constraints.clear();
                }
                9 => {
                    right.families[0].parts.remove(0);
                }
                _ => unreachable!(),
            };
            let right_oracle = oracle(&right, &Events::default());
            events.borrow_mut().clear();
            let derived_result = expected == right_oracle;
            let wanted_order = events.borrow().clone();
            let mut actual_order = Vec::new();
            let actual = left.eq_in_order(&right, |field, owner| {
                actual_order.push((field, owner.ordinal))
            });
            assert_eq!(actual, derived_result, "depth {depth}, mutation {mutation}");
            assert_eq!(
                actual_order, wanted_order,
                "first mismatch depth {depth}, mutation {mutation}"
            );
        }
    }
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut deep = branch(0, &mut 0);
            for _ in 0..100_000 {
                deep = NativePart {
                    predicate: id(1),
                    binders: Vec::new(),
                    quantifier: None,
                    families: vec![NativeFamily {
                        domain: id(2),
                        binders: Vec::new(),
                        quantifier: Quantifier::Each,
                        parts: vec![deep],
                    }],
                    constraints: Vec::new(),
                };
            }
            let left = NativePart {
                predicate: id(10),
                binders: Vec::new(),
                quantifier: None,
                families: vec![NativeFamily {
                    domain: id(20),
                    binders: Vec::new(),
                    quantifier: Quantifier::Each,
                    parts: vec![branch(0, &mut 100), deep],
                }],
                constraints: Vec::new(),
            };
            let mut right = left.clone();
            right.families[0].parts[0].predicate = id(9999);
            let mut visited = 0;
            assert!(!left.eq_in_order(&right, |_, _| {
                visited += 1;
                assert!(
                    visited < 20,
                    "first child mismatch must not inspect the deep last sibling"
                );
            }));
            drop(left);
            drop(right);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[trace("FR-356-AC-14")]
fn guard_families_deep_local_reader_and_family_owned_traits_use_heap_walks() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let node = id(1);
            let retained_package = node.package.clone();
            let mut raw = CheckedTerm::aggregate(vec![CheckedTerm::binding(
                "predicate",
                CheckedTerm::reference(node.clone()),
            )]);
            for _ in 0..100_000 {
                raw = CheckedTerm::aggregate(vec![
                    CheckedTerm::binding("predicate", CheckedTerm::reference(node.clone())),
                    CheckedTerm::binding(
                        "families",
                        CheckedTerm::aggregate(vec![CheckedTerm::aggregate(vec![
                            CheckedTerm::binding("domain", CheckedTerm::reference(node.clone())),
                            CheckedTerm::binding(
                                "binders",
                                CheckedTerm::aggregate(vec![CheckedTerm::reference(node.clone())]),
                            ),
                            CheckedTerm::binding(
                                "quantifier",
                                CheckedTerm::literal_text(node.clone(), "each"),
                            ),
                            CheckedTerm::binding("parts", CheckedTerm::aggregate(vec![raw])),
                        ])]),
                    ),
                ]);
            }
            // The synthetic raw owner is only an input to this local walk.
            // Its foreign Drop is not the ownership contract under test.
            let mut parsed =
                fixture_funded(|funding| project_guard_parts(std::slice::from_ref(&raw), funding))
                    .unwrap();
            let mut cursor = &parsed[0];
            let mut depth = 0;
            while let Some(family) = cursor.families.first() {
                assert_eq!(family.domain, node);
                assert_eq!(family.binders.as_slice(), std::slice::from_ref(&node));
                assert_eq!(family.quantifier, Quantifier::Each);
                cursor = &family.parts[0];
                depth += 1;
            }
            assert_eq!(depth, 100_000);
            let family = NativeFamily {
                domain: node.clone(),
                binders: vec![node.clone()],
                quantifier: Quantifier::Each,
                parts: vec![parsed.pop().unwrap()],
            };
            let cloned = family.clone();
            assert_eq!(family, cloned);
            struct Count(usize);
            impl fmt::Write for Count {
                fn write_str(&mut self, value: &str) -> fmt::Result {
                    self.0 += value.len();
                    Ok(())
                }
            }
            let mut count = Count(0);
            fmt::write(&mut count, format_args!("{family:?}")).unwrap();
            assert!(count.0 > 100_000);
            drop(family);
            drop(cloned);
            drop(parsed);
            crate::term_scan::deep::dismantle(raw);
            assert_eq!(retained_package.as_ref(), "p");
            assert_eq!(
                std::sync::Arc::strong_count(&retained_package),
                2,
                "native owners and explicit raw cleanup retain no extra strong owner"
            );
            drop(node);
            assert_eq!(std::sync::Arc::strong_count(&retained_package), 1);
        })
        .unwrap()
        .join()
        .unwrap();
}
