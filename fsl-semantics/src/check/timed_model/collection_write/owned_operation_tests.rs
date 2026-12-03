// SPDX-License-Identifier: AGPL-3.0-or-later
//! Written owned operations against their prior derived contract.
use super::*;
use ix_trace_rs::trace;
use std::fmt::{self, Write};

#[derive(Clone, Debug, Eq, PartialEq)]
enum Prior {
    /// `pre(self.g)`, or `self.g`: each element carried from its slot of
    /// the collection `g`. Under FR-104 a bare `self.g` on the right reads
    /// the post-state (`pre: false`), so the write is a constraint on the
    /// post-state, not a value of the pre-state (STD-493 item 28).
    Field {
        /// The read collection field.
        field: String,
        /// Whether it is read in the pre-state, `pre(self.g)`.
        pre: bool,
    },
    /// The element the traversal binding the named binder binds, carried
    /// from its slot.
    Element(String),
    /// A record literal: fresh, its clocks at the exact constants of its
    /// clock components.
    Fresh(Vec<(ClockId, Rational)>),
    /// A collection literal of `kind`, its occurrences in source order. Of
    /// a `Set` or `OrderedSet`, occurrences equal as values are one element,
    /// whose clocks are the first occurrence's: the executor decides it on
    /// the values, which may read the state.
    Literal {
        /// The literal's kind.
        kind: CollectionKind,
        /// The occurrences, in source order.
        occurrences: Vec<Prior>,
    },
    /// `filter(e in S: P)`: the occurrences of `S` whose element satisfies
    /// `P`, each keeping its provenance.
    Filter(Box<Prior>),
    /// `flatten(S)`: the occurrences of each collection of `S`, in order.
    Flatten(Box<Prior>),
    /// `convert<T>(S)`: the occurrences of `S` in the target collection.
    Convert(Box<Prior>),
    /// `map(e in S: B)`: `B` for each occurrence of `S`, the bound element
    /// carried or a fresh literal.
    Map {
        /// The mapped collection.
        source: Box<Prior>,
        /// What the body writes for each occurrence.
        body: Box<Prior>,
    },
}

fn prior(value: &Written) -> Prior {
    match value {
        Written::Field { field, pre } => Prior::Field {
            field: field.clone(),
            pre: *pre,
        },
        Written::Element(name) => Prior::Element(name.clone()),
        Written::Fresh(clocks) => Prior::Fresh(clocks.clone()),
        Written::Literal { kind, occurrences } => Prior::Literal {
            kind: *kind,
            occurrences: occurrences.iter().map(prior).collect(),
        },
        Written::Filter(source) => Prior::Filter(Box::new(prior(source))),
        Written::Flatten(source) => Prior::Flatten(Box::new(prior(source))),
        Written::Convert(source) => Prior::Convert(Box::new(prior(source))),
        Written::Map { source, body } => Prior::Map {
            source: Box::new(prior(source)),
            body: Box::new(prior(body)),
        },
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

fn leaves() -> Vec<Written> {
    vec![
        Written::Field {
            field: "g\n雪".to_owned(),
            pre: true,
        },
        Written::Field {
            field: "g\n雪".to_owned(),
            pre: false,
        },
        Written::Element("e".to_owned()),
        Written::Fresh(vec![]),
        Written::Fresh(vec![
            (
                ClockId::from_index(3),
                Rational::from_integer((-27_i64).into()),
            ),
            (
                ClockId::from_index(1),
                Rational::from_integer(42_i64.into()),
            ),
        ]),
    ]
}

#[test]
#[trace("FR-356-AC-14")]
fn written_owned_operations_match_the_prior_derived_contract() {
    let leaves = leaves();
    let mut values = leaves.clone();
    for leaf in &leaves {
        values.extend([
            Written::Filter(Box::new(leaf.clone())),
            Written::Flatten(Box::new(leaf.clone())),
            Written::Convert(Box::new(leaf.clone())),
        ]);
        for other in &leaves {
            values.push(Written::Map {
                source: Box::new(leaf.clone()),
                body: Box::new(other.clone()),
            });
        }
        for kind in [
            CollectionKind::Sequence,
            CollectionKind::Set,
            CollectionKind::Bag,
            CollectionKind::OrderedSet,
        ] {
            values.push(Written::Literal {
                kind,
                occurrences: vec![],
            });
            values.push(Written::Literal {
                kind,
                occurrences: vec![leaf.clone(), Written::Element("last".to_owned())],
            });
        }
    }
    let nested: Vec<_> = values
        .iter()
        .map(|value| Written::Convert(Box::new(value.clone())))
        .collect();
    values.extend(nested);
    for value in &values {
        let expected = prior(value);
        assert_eq!(prior(&value.clone()), expected.clone());
        assert_eq!(formats(value), formats(&expected));
        for right in &values {
            assert_eq!(value == right, expected == prior(right));
        }
        for mode in 0..6 {
            let result = match mode {
                0 => write!(Refusing, "{value:?}"),
                1 => write!(Refusing, "{value:#?}"),
                2 => write!(Refusing, "{value:x?}"),
                3 => write!(Refusing, "{value:X?}"),
                4 => write!(Refusing, "{value:#x?}"),
                _ => write!(Refusing, "{value:#X?}"),
            };
            assert!(result.is_err());
        }
    }
}

fn deep() -> Written {
    let mut value = Written::Field {
        field: "deepest".to_owned(),
        pre: true,
    };
    for level in 0..100_000 {
        value = match level % 6 {
            0 => Written::Filter(Box::new(value)),
            1 => Written::Flatten(Box::new(value)),
            2 => Written::Convert(Box::new(value)),
            3 => Written::Map {
                source: Box::new(value),
                body: Box::new(leaves().pop().unwrap()),
            },
            4 => Written::Map {
                source: Box::new(Written::Element("source".to_owned())),
                body: Box::new(value),
            },
            _ => {
                let mut occurrences =
                    vec![Written::Element("left".to_owned()), Written::Fresh(vec![])];
                occurrences.insert((level / 6) % 3, value);
                Written::Literal {
                    kind: CollectionKind::Sequence,
                    occurrences,
                }
            }
        };
    }
    value
}

fn deepest(value: &mut Written) -> &mut Written {
    let mut at = value;
    for level in (0..100_000).rev() {
        at = match at {
            Written::Filter(source) | Written::Flatten(source) | Written::Convert(source) => source,
            Written::Map { source, body } => {
                if level % 6 == 3 {
                    source
                } else {
                    body
                }
            }
            Written::Literal { occurrences, .. } => &mut occurrences[(level / 6) % 3],
            _ => panic!("one actual owned edge per level"),
        };
    }
    at
}

/// Public Written permits both recursive Map edges. Writing's stricter body
/// grammar is unchanged and is not qualified as a public deep source route.
#[test]
#[trace("FR-356-AC-14")]
fn written_clone_equality_debug_and_normal_drop_run_on_a_small_stack() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let mut original = deep();
        let mut copy = original.clone();
        assert_eq!(original, copy);
        *deepest(&mut copy) = Written::Field { field: "changed".to_owned(), pre: true };
        assert_ne!(original, copy);
        assert!(matches!(deepest(&mut original), Written::Field { field, pre: true } if field == "deepest"));
        let text = format!("{original:?}");
        assert!(text.contains("field: \"deepest\", pre: true"));
        assert_eq!(text.matches("Map {").count(), 33_333);
        assert_eq!(text.matches("Filter(").count(), 16_667);
        // Both full owning values release normally on this same thread.
    }).unwrap().join().unwrap();
}
