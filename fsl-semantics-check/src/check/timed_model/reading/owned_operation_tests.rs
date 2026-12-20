// SPDX-License-Identifier: AGPL-3.0-or-later
//! Known's owned operations against its prior derived contract.

use super::{Integer, Known};
use crate::check::test_exact::exact;
use ix_trace_rs::trace;
use std::fmt::{self, Write};

/// An exact copy of `value`.
fn copied(value: &Integer) -> Integer {
    exact().copy(value).expect("within the fixture limits")
}

#[derive(Debug, PartialEq)]
enum Prior {
    Integer(Integer),
    Boolean(bool),
    Union { member: String, payload: Vec<Prior> },
}

impl Clone for Prior {
    fn clone(&self) -> Self {
        match self {
            Self::Integer(value) => Self::Integer(copied(value)),
            Self::Boolean(value) => Self::Boolean(*value),
            Self::Union { member, payload } => Self::Union {
                member: member.clone(),
                payload: payload.clone(),
            },
        }
    }
}

fn prior(known: &Known) -> Prior {
    match known {
        Known::Integer(value) => Prior::Integer(copied(value)),
        Known::Boolean(value) => Prior::Boolean(*value),
        Known::Union { member, payload } => Prior::Union {
            member: member.clone(),
            payload: payload.iter().map(prior).collect(),
        },
    }
}

fn actual(known: &Prior) -> Known {
    match known {
        Prior::Integer(value) => Known::Integer(copied(value)),
        Prior::Boolean(value) => Known::Boolean(*value),
        Prior::Union { member, payload } => Known::Union {
            member: member.clone(),
            payload: payload.iter().map(actual).collect(),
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

#[test]
#[trace("FR-356-AC-14")]
fn known_owned_operations_match_the_prior_derived_form() {
    let mut values = vec![
        Prior::Integer(Integer::from(-27_i64)),
        Prior::Integer(Integer::from(42_i64)),
        Prior::Boolean(true),
        Prior::Boolean(false),
        Prior::Union {
            member: "empty\n雪".to_owned(),
            payload: vec![],
        },
    ];
    let leaves = values.clone();
    for left in &leaves {
        for right in &leaves {
            values.push(Prior::Union {
                member: "m".to_owned(),
                payload: vec![left.clone(), right.clone()],
            });
        }
    }
    let level = values.clone();
    for (index, child) in level.into_iter().enumerate() {
        values.push(Prior::Union {
            member: format!("outer{index}"),
            payload: vec![child, leaves[index % leaves.len()].clone()],
        });
    }
    for left in &values {
        let value = actual(left);
        assert_eq!(
            prior(&value.copy(exact()).expect("within the fixture limits")),
            left.clone()
        );
        assert_eq!(formats(&value), formats(left));
        for right in &values {
            assert_eq!(value == actual(right), left == right);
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
    }
}

fn deep() -> Known {
    let mut value = Known::Boolean(true);
    for level in 0..100_000 {
        let mut payload = vec![
            Known::Integer(Integer::from(level as u64)),
            Known::Boolean(false),
            Known::Union {
                member: "empty".to_owned(),
                payload: vec![],
            },
        ];
        payload.insert(level % 4, value);
        value = Known::Union {
            member: "m".to_owned(),
            payload,
        };
    }
    value
}

fn deepest(value: &mut Known) -> &mut Known {
    let mut value = value;
    for level in (0..100_000).rev() {
        let Known::Union { payload, .. } = value else {
            panic!("one actual union per level")
        };
        value = &mut payload[level % 4];
    }
    value
}

#[test]
#[trace("FR-356-AC-14")]
fn known_clone_equality_debug_and_normal_drop_run_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut original = deep();
            let mut copy = original.copy(exact()).expect("within the fixture limits");
            assert_eq!(original, copy);
            *deepest(&mut copy) = Known::Boolean(false);
            assert_ne!(original, copy);
            assert!(matches!(deepest(&mut original), Known::Boolean(true)));
            let text = format!("{original:?}");
            assert!(text.starts_with("Union { member: \"m\", payload: ["));
            assert_eq!(text.matches("Union { member: \"m\"").count(), 100_000);
            assert_eq!(text.matches("Union { member: \"empty\"").count(), 100_000);
            assert!(text.contains("Integer(99999)"));
            // The original and distinct clone are released at normal scope end.
        })
        .unwrap()
        .join()
        .unwrap();
}
