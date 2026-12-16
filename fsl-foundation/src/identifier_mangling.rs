// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-814's ASCII spelling of authored names.

use alloc::string::String;
use filament_exact::InvalidNodeKey;
use ix_trace_rs::implements;

/// Mangle a name with the ordinary export allocation behavior.
#[must_use]
pub fn mangle(prefix: &str, name: &str) -> String {
    try_mangle(prefix, name).expect("storage for the mangled export name")
}

/// The export module name of a package identity.
#[must_use]
pub fn module_name(identity: &str) -> String {
    mangle("M_", identity)
}

/// The module name of a package identity, with fallible storage.
///
/// # Errors
///
/// Returns [`InvalidNodeKey::Allocation`] if the name cannot be allocated.
pub fn try_module_name(identity: &str) -> Result<String, InvalidNodeKey> {
    try_mangle("M_", identity)
}

/// Encode `_` as `__`, `::` as `_N_`, and other non-alphanumeric
/// scalars as `_uXX_` with uppercase hexadecimal.
#[implements("FSpec-FR-814-AC-2")]
fn try_mangle(prefix: &str, name: &str) -> Result<String, InvalidNodeKey> {
    let reserve = |output: &mut String, requested| {
        output
            .try_reserve(requested)
            .map_err(|_| InvalidNodeKey::Allocation { requested })
    };
    let mut out = String::new();
    reserve(&mut out, prefix.len())?;
    out.push_str(prefix);
    let mut chars = name.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '_' => {
                reserve(&mut out, 2)?;
                out.push_str("__");
            }
            ':' if chars.peek() == Some(&':') => {
                chars.next();
                reserve(&mut out, 3)?;
                out.push_str("_N_");
            }
            c if c.is_ascii_alphanumeric() => {
                reserve(&mut out, 1)?;
                out.push(c);
            }
            c => {
                const HEX: &[u8; 16] = b"0123456789ABCDEF";
                let scalar = u32::from(c);
                let digits = (u32::BITS - scalar.leading_zeros()).max(1).div_ceil(4);
                reserve(&mut out, digits as usize + 3)?;
                out.push_str("_u");
                for digit in (0..digits).rev() {
                    let nibble = ((scalar >> (digit * 4)) & 15) as usize;
                    out.push(char::from(HEX[nibble]));
                }
                out.push('_');
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::{mangle, module_name, try_module_name};
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-814-AC-2")]
    #[test]
    fn domain_module_names_preserve_punctuation_without_collisions() {
        for (identity, expected) in [
            ("test/timed", "M_test_u2F_timed"),
            ("a/b-c_d", "M_a_u2F_b_u2D_c__d"),
            ("a/b_c", "M_a_u2F_b__c"),
            ("a_b/c", "M_a__b_u2F_c"),
        ] {
            assert_eq!(try_module_name(identity).unwrap(), expected);
            assert_eq!(module_name(identity), expected);
        }
        assert_eq!(mangle("op_", "a::b_é"), "op_a_N_b___uE9_");
    }
}
