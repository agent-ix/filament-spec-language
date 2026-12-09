// SPDX-License-Identifier: AGPL-3.0-or-later
//! The capacity of the pointer buffers a recording result reserves before its
//! assessment runs (FR-895-AC-56, FR-895-AC-58).

use filament_exact::Cancel;
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem};
use ix_trace_rs::implements;

/// The fixed invocation path and at most three `usize` decimal spellings of a
/// separately selected indexed member.
const FIXED_POINTER: usize =
    "/request/items//workflow_bindings/entries//activation".len() + 3 * usize::BITS as usize;

/// What a recording's text says about the pointers into it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct TokenShape {
    /// The encoded length of the longest string token.
    pub(super) longest: usize,
    /// The deepest container nesting.
    pub(super) deepest: usize,
    /// The encoded length of all object keys together.
    pub(super) key_bytes: usize,
    /// The number of object keys.
    pub(super) keys: usize,
}

/// Scan `recording` once. A string is a key when the next significant byte is
/// a colon.
pub(super) fn token_shape(recording: &[u8]) -> TokenShape {
    let mut shape = TokenShape::default();
    let (mut current, mut inside, mut escaped) = (0_usize, false, false);
    let (mut depth, mut closed) = (0_usize, None::<usize>);
    for byte in recording {
        if inside {
            if escaped {
                escaped = false;
                current += 1;
            } else if *byte == b'\\' {
                escaped = true;
                current += 1;
            } else if *byte == b'"' {
                inside = false;
                shape.longest = shape.longest.max(current);
                closed = Some(current);
            } else {
                current += 1;
            }
            continue;
        }
        if byte.is_ascii_whitespace() {
            continue;
        }
        if let Some(length) = closed.take() {
            if *byte == b':' {
                shape.key_bytes = shape.key_bytes.saturating_add(length);
                shape.keys = shape.keys.saturating_add(1);
            }
        }
        match *byte {
            b'"' => {
                inside = true;
                current = 0;
            }
            b'{' | b'[' => {
                depth += 1;
                shape.deepest = shape.deepest.max(depth);
            }
            b'}' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    shape
}

/// The capacity bound for any pointer into a recording of this shape. A pointer
/// joins at most `deepest` tokens, each a distinct key of at most `longest`
/// bytes or an array index of at most 20 digits, doubled for RFC 6901 escaping
/// and followed by a separator. All its keys together are also bounded by the
/// recording's keys. The fixed invocation path and the selected indexes follow.
pub(super) fn capacity_for(shape: TokenShape) -> Option<usize> {
    let by_depth = shape
        .longest
        .checked_mul(2)?
        .checked_add(21)?
        .checked_mul(shape.deepest.max(1))?;
    let by_keys = shape
        .key_bytes
        .checked_mul(2)?
        .checked_add(shape.keys)?
        .checked_add(21usize.checked_mul(shape.deepest.max(1))?)?;
    by_depth.min(by_keys).checked_add(FIXED_POINTER)
}

/// The pointer capacity for `recording`, its scan charged against the original
/// native operation before it runs.
#[implements("FR-895-AC-56", "FR-895-AC-58")]
pub(super) fn recording_pointer_capacity<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    recording: &[u8],
) -> Result<Option<usize>, fsl_replay::NativeProtocolPrefixRefusal> {
    fsl_replay::protocol_analysis::admit_native_protocol_charge(
        system,
        original,
        cancel,
        filament_contract_model::NativeJoinChargeKind::Work,
        recording.len() as u128 + 1,
        locus,
    )?;
    Ok(capacity_for(token_shape(recording)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// The pointer through `keys`, spelled
    /// under RFC 6901.
    fn escaped(keys: &[&str]) -> String {
        keys.iter()
            .map(|key| format!("/{}", key.replace('~', "~0").replace('/', "~1")))
            .collect()
    }

    #[trace("FR-895-AC-58")]
    #[test]
    fn a_pointer_through_several_long_keys_fits_the_capacity() {
        let (a, b, c) = ("a".repeat(300), "b".repeat(300), "c".repeat(300));
        let recording = format!(r#"{{"{a}": {{"{b}": [{{"{c}": 1}}]}}}}"#).into_bytes();
        let shape = token_shape(&recording);
        assert_eq!(shape.longest, 300);
        assert_eq!((shape.deepest, shape.keys, shape.key_bytes), (4, 3, 900));
        let pointer = format!("{}/0", escaped(&[&a, &b])) + &escaped(&[&c]);
        let capacity = capacity_for(shape).expect("fits");
        assert!(capacity >= pointer.len() + FIXED_POINTER, "{capacity}");
    }

    #[trace("FR-895-AC-58")]
    #[test]
    fn an_escaped_pointer_through_long_keys_fits_the_capacity() {
        let tilde = "~".repeat(300);
        let slash = "/".repeat(300);
        let recording = format!(r#"{{"{tilde}":{{"{slash}":1}}}}"#).into_bytes();
        let shape = token_shape(&recording);
        let pointer = escaped(&[&tilde, &slash]);
        assert!(capacity_for(shape).expect("fits") >= pointer.len() + FIXED_POINTER);
    }

    #[trace("FR-895-AC-58")]
    #[test]
    fn string_values_are_not_keys() {
        let shape = token_shape(br#"{"k": "a long string value", "j": ["x", "y"]}"#);
        assert_eq!((shape.keys, shape.key_bytes), (2, 2));
        assert_eq!(shape.longest, "a long string value".len());
    }
}
