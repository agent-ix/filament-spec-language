// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one monitor member of a region or digital product key (QSL-4009).
//!
//! A residual monitor can be 100,000 levels deep. `serde_json::Value` clones,
//! compares and drops by recursion, so a key that held one would overflow a
//! 512 KiB stack in its derived `Clone`, `Eq` and `Drop`. [`MonitorMember`]
//! owns the value and does each of the three from a heap stack. Reads go
//! through `Deref<Target = Value>`; the key bytes are those of the value, so
//! they are unchanged.

use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::ops::Deref;

/// A key's monitor member, safe to clone, compare and drop at any depth.
#[derive(Default)]
pub struct MonitorMember(Value);

impl MonitorMember {
    /// Hold `value`.
    pub fn new(value: Value) -> Self {
        Self(value)
    }

    /// Move the value out, to be released by the caller (for a deep value,
    /// with `filament_canonical::drop_value`).
    pub fn into_value(mut self) -> Value {
        std::mem::take(&mut self.0)
    }
}

impl From<Value> for MonitorMember {
    fn from(value: Value) -> Self {
        Self(value)
    }
}

impl Deref for MonitorMember {
    type Target = Value;

    fn deref(&self) -> &Value {
        &self.0
    }
}

impl std::fmt::Debug for MonitorMember {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_tuple("MonitorMember")
            .field(&self.0.get(0).and_then(Value::as_str))
            .finish_non_exhaustive()
    }
}

impl Drop for MonitorMember {
    #[implements("FR-356-AC-11")]
    fn drop(&mut self) {
        filament_canonical::drop_value(std::mem::take(&mut self.0));
    }
}

impl Clone for MonitorMember {
    #[implements("FR-356-AC-11")]
    fn clone(&self) -> Self {
        Self(clone_value(&self.0))
    }
}

impl PartialEq for MonitorMember {
    #[implements("FR-356-AC-11")]
    fn eq(&self, other: &Self) -> bool {
        values_equal(&self.0, &other.0)
    }
}

impl Eq for MonitorMember {}

/// One container being copied: its source members yet to copy and the copies
/// made so far.
enum Frame<'a> {
    Array(std::slice::Iter<'a, Value>, Vec<Value>),
    Object(
        serde_json::map::Iter<'a>,
        Map<String, Value>,
        Option<&'a str>,
    ),
}

/// `value.clone()` from a heap stack.
fn clone_value(value: &Value) -> Value {
    fn open(value: &Value) -> Result<Frame<'_>, Value> {
        match value {
            Value::Array(items) => Ok(Frame::Array(items.iter(), Vec::with_capacity(items.len()))),
            Value::Object(members) => Ok(Frame::Object(members.iter(), Map::new(), None)),
            leaf => Err(leaf.clone()),
        }
    }
    let mut stack = Vec::new();
    let mut done = match open(value) {
        Ok(frame) => {
            stack.push(frame);
            None
        }
        Err(leaf) => Some(leaf),
    };
    while let Some(frame) = stack.last_mut() {
        if let Some(child) = done.take() {
            match frame {
                Frame::Array(_, out) => out.push(child),
                Frame::Object(_, out, key) => {
                    if let Some(key) = key.take() {
                        out.insert(key.to_owned(), child);
                    }
                }
            }
        }
        let next = match frame {
            Frame::Array(rest, _) => rest.next(),
            Frame::Object(rest, _, key) => rest.next().map(|(name, member)| {
                *key = Some(name.as_str());
                member
            }),
        };
        match next {
            Some(member) => match open(member) {
                Ok(inner) => stack.push(inner),
                Err(leaf) => done = Some(leaf),
            },
            None => {
                done = stack.pop().map(|frame| match frame {
                    Frame::Array(_, out) => Value::Array(out),
                    Frame::Object(_, out, _) => Value::Object(out),
                });
            }
        }
    }
    done.unwrap_or(Value::Null)
}

/// `left == right` from a heap stack.
fn values_equal(left: &Value, right: &Value) -> bool {
    let mut pairs = vec![(left, right)];
    while let Some((left, right)) = pairs.pop() {
        match (left, right) {
            (Value::Array(left), Value::Array(right)) => {
                if left.len() != right.len() {
                    return false;
                }
                pairs.extend(left.iter().zip(right));
            }
            (Value::Object(left), Value::Object(right)) => {
                if left.len() != right.len() {
                    return false;
                }
                for (name, member) in left {
                    match right.get(name) {
                        Some(other) => pairs.push((member, other)),
                        None => return false,
                    }
                }
            }
            (Value::Array(_) | Value::Object(_), _) | (_, Value::Array(_) | Value::Object(_)) => {
                return false;
            }
            (left, right) => {
                if left != right {
                    return false;
                }
            }
        }
    }
    true
}
