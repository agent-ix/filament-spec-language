// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-286: the shared RFC 8785 encoder for FSL JSON documents.

use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::cmp::Ordering;
use ix_trace_rs::implements;

/// Why a JSON document could not be encoded canonically.
#[derive(Debug, thiserror::Error)]
pub enum CanonicalJsonError {
    /// An integer does not fit the exact IEEE 754 integer range.
    #[error("integer {value} at `{pointer}` is outside the exact JSON integer range")]
    UnsafeInteger {
        /// The RFC 6901 pointer to the integer, empty for the root value.
        pointer: String,
        /// The integer's decimal spelling.
        value: String,
    },
    /// The value could not be converted to JSON.
    #[error("value is not JSON: {0}")]
    Serialize(#[from] serde_json::Error),
    /// The RFC 8785 encoder refused the JSON value.
    #[error("RFC 8785 encoding failed: {0}")]
    Encode(#[from] filament_canonical::Error),
}

/// Encode `value` as RFC 8785 canonical JSON.
///
/// Object members are ordered by UTF-16 code units at every depth. Integers
/// outside the inclusive range `-(2^53 - 1)..=(2^53 - 1)` are refused with
/// their RFC 6901 pointer.
///
/// # Errors
///
/// Returns [`CanonicalJsonError::UnsafeInteger`] for an integer outside the
/// exact range, or a serialization/encoding error for values that cannot be
/// represented as canonical JSON.
#[implements("FR-286-AC-26", "FR-286-AC-32")]
pub fn encode<T: serde::Serialize + ?Sized>(value: &T) -> Result<Vec<u8>, CanonicalJsonError> {
    let json = serde_json::to_value(value)?;
    let result = encode_value(&json);
    crate::node_wire::discard_node_json(json);
    result
}

/// Encode an existing JSON tree without invoking its recursive Serde adapter.
///
/// This has the same canonical ordering and integer refusal as [`encode`].
/// The borrowed tree remains with its caller, including on refusal.
///
/// # Errors
///
/// Returns an unsafe-integer refusal or the shared canonical encoder's error.
#[implements("FR-286-AC-26", "FR-286-AC-32")]
pub fn encode_value(json: &serde_json::Value) -> Result<Vec<u8>, CanonicalJsonError> {
    encode_value_with_limit(json, u64::MAX)
}

/// Encode a JSON tree with the same canonical and exact-integer rules as
/// [`encode_value`], under `max_bytes` canonical output bytes.
/// # Errors
/// Returns the original encoding refusal, including a byte limit exceeded
/// before publishing an overlong result.
#[implements("FR-286-AC-26", "FR-286-AC-32")]
pub fn encode_value_with_limit(
    json: &serde_json::Value,
    max_bytes: u64,
) -> Result<Vec<u8>, CanonicalJsonError> {
    reject_unsafe_integer(json)?;
    Ok(filament_canonical::to_vec(
        json,
        filament_canonical::Limits::new(max_bytes),
    )?)
}

#[implements("FR-286-AC-32")]
fn reject_unsafe_integer(root: &serde_json::Value) -> Result<(), CanonicalJsonError> {
    enum Token<'a> {
        Key(&'a str),
        Index(usize),
        Root,
    }
    enum Task<'a> {
        Visit(&'a serde_json::Value, Token<'a>),
        Restore(usize),
    }
    let mut pending = vec![Task::Visit(root, Token::Root)];
    let mut pointer = String::new();
    while let Some(task) = pending.pop() {
        let (value, token) = match task {
            Task::Restore(length) => {
                pointer.truncate(length);
                continue;
            }
            Task::Visit(value, token) => (value, token),
        };
        let length = pointer.len();
        match token {
            Token::Root => {}
            Token::Key(key) => push_pointer(&mut pointer, key),
            Token::Index(index) => push_pointer(&mut pointer, &index.to_string()),
        }
        pending.push(Task::Restore(length));
        match value {
            serde_json::Value::Number(number) => {
                if let Some(integer) = number.as_i64() {
                    if integer.unsigned_abs() > 9_007_199_254_740_991 {
                        return Err(CanonicalJsonError::UnsafeInteger {
                            pointer: pointer.clone(),
                            value: integer.to_string(),
                        });
                    }
                } else if let Some(integer) = number.as_u64() {
                    if integer > 9_007_199_254_740_991 {
                        return Err(CanonicalJsonError::UnsafeInteger {
                            pointer: pointer.clone(),
                            value: integer.to_string(),
                        });
                    }
                }
            }
            serde_json::Value::Array(values) => {
                for (index, child) in values.iter().enumerate().rev() {
                    pending.push(Task::Visit(child, Token::Index(index)));
                }
            }
            serde_json::Value::Object(members) => {
                let mut ordered: Vec<_> = members.iter().collect();
                ordered.sort_unstable_by(|(left, _), (right, _)| utf16_cmp(left, right));
                for (key, child) in ordered.into_iter().rev() {
                    pending.push(Task::Visit(child, Token::Key(key)));
                }
            }
            serde_json::Value::Null | serde_json::Value::Bool(_) | serde_json::Value::String(_) => {
            }
        }
    }
    Ok(())
}

#[implements("FR-286-AC-32")]
fn push_pointer(pointer: &mut String, token: &str) {
    pointer.push('/');
    for character in token.chars() {
        match character {
            '~' => pointer.push_str("~0"),
            '/' => pointer.push_str("~1"),
            other => pointer.push(other),
        }
    }
}

fn utf16_cmp(left: &str, right: &str) -> Ordering {
    left.encode_utf16().cmp(right.encode_utf16())
}

#[cfg(test)]
mod tests {
    extern crate std;

    use ix_trace_rs::trace;

    use super::*;

    /// FR-286-AC-26 (TC-3111): object keys use UTF-16 code-unit order.
    #[trace("TC-3111", "FR-286-AC-26")]
    #[test]
    fn object_keys_use_utf16_code_unit_order() {
        let value = serde_json::json!({"\u{E000}": 1, "\u{1F600}": 2});
        let encoded = encode(&value).expect("the value is canonical JSON");
        assert_eq!(encoded, r#"{"😀":2,"":1}"#.as_bytes(),);
    }

    /// FR-286-AC-32 (TC-3117): unsafe integers refuse with their JSON pointer.
    #[trace("TC-3117", "FR-286-AC-32")]
    #[test]
    fn unsafe_integer_refusal_names_its_pointer() {
        let value = serde_json::json!({"n": 9_007_199_254_740_992_u64});
        let error = encode(&value).expect_err("the integer exceeds the exact range");
        assert!(matches!(
            error,
            CanonicalJsonError::UnsafeInteger { ref pointer, .. } if pointer == "/n"
        ));

        let boundary = serde_json::json!({"n": 9_007_199_254_740_991_u64});
        assert!(encode(&boundary).is_ok());
    }

    #[trace("FR-286-AC-26", "FR-286-AC-32")]
    #[test]
    fn borrowed_encoding_and_integer_refusal_walk_deep_trees() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = serde_json::Value::Null;
                for _ in 0..100_000 {
                    value = serde_json::Value::Array(vec![value]);
                }
                let bytes = encode_value(&value).expect("borrowed deep tree encodes");
                assert_eq!(bytes.len(), 200_004);
                assert!(bytes.starts_with(b"[[["));
                crate::node_wire::discard_node_json(value);

                let mut value = serde_json::json!(9_007_199_254_740_992_u64);
                for _ in 0..100_000 {
                    value = serde_json::Value::Array(vec![value]);
                }
                let error = encode_value(&value).expect_err("deep unsafe integer refuses");
                let CanonicalJsonError::UnsafeInteger {
                    pointer,
                    value: number,
                } = error
                else {
                    panic!("expected unsafe-integer refusal");
                };
                assert_eq!(pointer.len(), 200_000);
                assert!(pointer
                    .bytes()
                    .enumerate()
                    .all(|(index, byte)| byte == if index % 2 == 0 { b'/' } else { b'0' }));
                assert_eq!(number, "9007199254740992");
                crate::node_wire::discard_node_json(value);
            })
            .expect("small-stack worker starts")
            .join()
            .expect("encoding, refusal and owner cleanup complete");
    }
}
