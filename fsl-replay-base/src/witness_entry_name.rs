// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-070: the canonical name of a structural node in a witness transcript.

use filament_exact::NodeKey;
use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageBudget};
use fsl_foundation::node_wire::node_key_to_text;

const HEX: &[u8; 16] = b"0123456789ABCDEF";

fn transcript_separator(byte: u8) -> bool {
    matches!(byte, b'%' | b'=' | b';' | b'|' | b'<' | b'>') || byte < 0x20 || byte == 0x7f
}

/// The canonical transcript entry name for `node`.
///
/// The name is the compact structural node JSON spelling with `%`, `=`, `;`,
/// `|`, `<`, `>` and control bytes percent-escaped using uppercase
/// hexadecimal. It identifies a transcript entry only; it grants no replay,
/// admission or provenance authority.
///
/// # Errors
///
/// The kernel stop when the caller's bounds or storage refuse the spelling.
pub fn witness_entry_name(
    node: &NodeKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, Stop> {
    let compact = node_key_to_text(node, bounds, storage)?;
    let compact = compact.as_str();
    let mut capacity = 0usize;
    for byte in compact.bytes() {
        bounds.poll()?;
        capacity = capacity
            .checked_add(if transcript_separator(byte) { 3 } else { 1 })
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
    }

    let _lease = storage.reserve(u64::try_from(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        })
    })?)?;
    let mut name = String::new();
    name.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: capacity,
        })
    })?;
    for character in compact.chars() {
        bounds.poll()?;
        if character.is_ascii() && transcript_separator(character as u8) {
            let byte = character as u8;
            name.push('%');
            name.push(char::from(HEX[(byte >> 4) as usize]));
            name.push(char::from(HEX[(byte & 0x0f) as usize]));
        } else {
            name.push(character);
        }
    }
    Ok(name)
}
