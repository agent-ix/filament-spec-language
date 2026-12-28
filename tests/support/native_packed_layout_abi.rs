// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared CPU/GPU fixture for the native packed-row interchange contract.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldDomain {
    OptionalBoolean,
    OptionalReference,
    BoundedInteger,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Field {
    pub name: &'static str,
    pub bit_offset: usize,
    pub bit_width: u8,
    pub optional: bool,
    pub domain: FieldDomain,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Successor {
    /// Stable ordinal from the full ordered stream; gaps survive compaction.
    pub ordinal: u128,
    pub operation: u32,
    pub receiver: u32,
    pub maybe_flag: Option<bool>,
    pub maybe_reference_rank: Option<u64>,
    pub prefix: u64,
    pub crossing_value: u64,
    pub logical_state: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fixture {
    pub bit_len: usize,
    pub fields: [Field; 4],
    pub successors: [Successor; 2],
}

/// Build one two-word layout with options, a reference ordinal, and an
/// integer field that starts at bit 62 and crosses the 64-bit word boundary.
pub fn fixture() -> Fixture {
    let fields = [
        Field {
            name: "maybe_flag",
            bit_offset: 2,
            bit_width: 2,
            optional: true,
            domain: FieldDomain::OptionalBoolean,
        },
        Field {
            name: "maybe_ref",
            bit_offset: 4,
            bit_width: 3,
            optional: true,
            domain: FieldDomain::OptionalReference,
        },
        Field {
            name: "prefix",
            bit_offset: 7,
            bit_width: 55,
            optional: false,
            domain: FieldDomain::BoundedInteger,
        },
        Field {
            name: "cross_word",
            bit_offset: 62,
            bit_width: 12,
            optional: false,
            domain: FieldDomain::BoundedInteger,
        },
    ];
    let rows = [
        (None, None, 0_u64, 0x155_u64),
        (Some(true), Some(1_u64), 1_u64, 0xa35_u64),
    ];
    let successors = std::array::from_fn(|index| {
        let (maybe_flag, maybe_ref, prefix, cross_word) = rows[index];
        let mut logical_state = vec![0_u8; 10];
        if let Some(flag) = maybe_flag {
            write_bits(&mut logical_state, 2, 1, 1);
            write_bits(&mut logical_state, 3, 1, u64::from(flag));
        }
        if let Some(reference_rank) = maybe_ref {
            write_bits(&mut logical_state, 4, 1, 1);
            write_bits(&mut logical_state, 5, 2, reference_rank + 1);
        }
        write_bits(&mut logical_state, 7, 55, prefix);
        write_bits(&mut logical_state, 62, 12, cross_word);
        Successor {
            ordinal: [17_u128, 29_u128][index],
            operation: 2,
            receiver: 7,
            maybe_flag,
            maybe_reference_rank: maybe_ref,
            prefix,
            crossing_value: cross_word,
            logical_state,
        }
    });
    Fixture {
        bit_len: 74,
        fields,
        successors,
    }
}

fn write_bits(bytes: &mut [u8], offset: usize, width: u8, value: u64) {
    for bit in 0..width {
        let absolute = offset + usize::from(bit);
        if value & (1_u64 << bit) != 0 {
            bytes[absolute / 8] |= 1 << (absolute % 8);
        }
    }
}
