// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lexicographic bounded Text ranks for synthesis's bounded candidate indices.

use super::admitted_text_value;
use filament_exact::{
    Charge, ChargePoint, Incomplete, LimitKind, Meter, TextProfile, TextType, Value,
};

struct Band {
    units: u64,
    first: u32,
    count: u32,
}

const BINARY: &[Band] = &[
    Band {
        units: 1,
        first: 0,
        count: 128,
    },
    Band {
        units: 2,
        first: 0x80,
        count: 1_920,
    },
    Band {
        units: 3,
        first: 0x800,
        count: 61_440,
    },
    Band {
        units: 4,
        first: 0x10000,
        count: 1_048_576,
    },
];
const SCALARS: &[Band] = &[Band {
    units: 1,
    first: 0,
    count: 1_112_064,
}];

fn bands(profile: TextProfile) -> Option<&'static [Band]> {
    match profile {
        TextProfile::BinaryUtf8 => Some(BINARY),
        TextProfile::UnicodeScalars => Some(SCALARS),
        TextProfile::Nfc | TextProfile::Nfd | TextProfile::Nfkc | TextProfile::Nfkd => None,
    }
}

pub(super) fn cardinality(text: &TextType) -> Option<u128> {
    Some(suffix_count(bands(text.profile())?, text.min(), text.max()))
}

pub(super) fn supports(profile: TextProfile) -> bool {
    bands(profile).is_some()
}

/// Both profiles admit all 128 one-unit ASCII scalars. At length 19 alone
/// there are at least 128^19 suffixes, above any representable search index.
/// Shorter lengths use the exact byte/scalar recurrence, saturated on addition
/// and multiplication.
fn suffix_count(bands: &[Band], min: u64, max: u64) -> u128 {
    if min > max {
        return 0;
    }
    const SATURATING_LENGTH: usize = 19;
    if max >= SATURATING_LENGTH as u64 {
        return u128::MAX;
    }
    let mut ways = [0_u128; SATURATING_LENGTH];
    ways[0] = 1;
    for length in 1..=max as usize {
        for band in bands {
            if let Some(previous) = length.checked_sub(band.units as usize) {
                ways[length] = ways[length]
                    .saturating_add(ways[previous].saturating_mul(u128::from(band.count)));
            }
        }
    }
    ways[min as usize..=max as usize]
        .iter()
        .copied()
        .fold(0, u128::saturating_add)
}

fn child(
    bands: &[Band],
    text: &TextType,
    length: u64,
    mut rank: u128,
) -> Option<(char, u64, u128)> {
    for band in bands {
        let Some(next) = length
            .checked_add(band.units)
            .filter(|next| *next <= text.max())
        else {
            continue;
        };
        let count = suffix_count(bands, text.min().saturating_sub(next), text.max() - next);
        let band_count = count.saturating_mul(u128::from(band.count));
        if rank >= band_count {
            rank -= band_count;
            continue;
        }
        let ordinal = u32::try_from(rank / count).ok()?;
        let mut scalar = band.first.checked_add(ordinal)?;
        if band.first < 0xd800 && scalar >= 0xd800 {
            scalar = scalar.checked_add(0x800)?;
        }
        return Some((char::from_u32(scalar)?, next, rank % count));
    }
    None
}

pub(super) fn candidate(
    text: &TextType,
    mut rank: u128,
    meter: &mut Meter,
) -> Result<Option<Value>, Incomplete> {
    let Some(bands) = bands(text.profile()) else {
        return Ok(None);
    };
    let mut prefix = String::new();
    let mut length = 0;
    let mut scalars = 0_u64;
    loop {
        meter.charge(Charge::new(ChargePoint::CollectionVisit))?;
        if length >= text.min() {
            if rank == 0 {
                return Ok(admitted_text_value(text, &prefix));
            }
            rank -= 1;
        }
        let Some((scalar, next_length, next_rank)) = child(bands, text, length, rank) else {
            return Ok(None);
        };
        let Some(bytes) = prefix.len().checked_add(scalar.len_utf8()) else {
            return Ok(None);
        };
        scalars = scalars.saturating_add(1);
        meter.charge(
            Charge::new(ChargePoint::TextInputBytes)
                .size(
                    LimitKind::TextInputBytes,
                    filament_exact::length_amount(bytes),
                )
                .size(LimitKind::TextScalars, scalars),
        )?;
        if prefix.try_reserve(scalar.len_utf8()).is_err() {
            return Ok(None);
        }
        prefix.push(scalar);
        length = next_length;
        rank = next_rank;
    }
}
