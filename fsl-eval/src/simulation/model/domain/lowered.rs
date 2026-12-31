// SPDX-License-Identifier: AGPL-3.0-or-later
//! Count and seek bounded map domains without building the candidate product.

use filament_exact::{FieldValue, IeeeWidth, MapType, Value};
use fsl_foundation::walk::{Entered, Kids};
use ix_trace_rs::implements;

use super::super::{EvalContext, ModelKeyExpansionError};

use super::{
    combinations_selected, value_capacity, value_poll, value_push, ChoiceOrigins, Counted, Domain,
    PastEnd, RankPath, Ranked, Ranking, Space, Unranker,
};

impl Domain {
    /// Invert the finite ordinary equality class without visiting every rank.
    /// `None` leaves the checked evaluator's residual enumerator in charge.
    #[implements("FR-1070-AC-1", "FR-1070-AC-13", "FR-120-AC-44")]
    pub(in crate::simulation::model) fn lowered_equality_ranks(
        &self,
        value: &Value,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Vec<u128>>, ModelKeyExpansionError> {
        super::choosing(ctx, false, |origins| {
            equality_ranks(self, value, 0, origins)
        })
        .map(|selected| selected.map(|(ranks, _)| ranks))
    }
}

fn equality_ranks(
    domain: &Domain,
    value: &Value,
    depth: u8,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    value_poll(origins)?;
    if depth == 64 {
        return None;
    }
    let mut ranks = value_capacity(origins, 0)?;
    match (domain, value) {
        (Domain::Boolean, Value::Boolean(value)) => {
            value_push(origins, &mut ranks, u128::from(*value))?
        }
        (Domain::Binary64, Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
            let bits = value.bits();
            let magnitude = bits & 0x7fff_ffff_ffff_ffff;
            if magnitude == 0 {
                value_push(origins, &mut ranks, 0)?;
                value_push(origins, &mut ranks, 1_u128 << 63)?;
            } else if magnitude <= 0x7ff0_0000_0000_0000 {
                value_push(origins, &mut ranks, u128::from(bits))?;
            }
        }
        (Domain::Int { lower, len }, Value::Integer(value)) => {
            let lower = lower.to_i128()?;
            let value = value.to_i128()?;
            if value >= lower {
                let rank = value.abs_diff(lower);
                if rank < *len {
                    value_push(origins, &mut ranks, rank)?;
                }
            }
        }
        (Domain::Space(space), value) => {
            return space_equality_ranks(space, value, depth + 1, origins)
        }
        (Domain::Reference(references), Value::Reference(value)) => {
            for (rank, reference) in references.iter().enumerate() {
                value_poll(origins)?;
                if reference == value {
                    value_push(origins, &mut ranks, rank as u128)?;
                }
            }
        }
        (
            Domain::Option {
                payload_type,
                inner,
            },
            Value::Option(value),
        ) if &**payload_type == value.payload_type() => match value.payload() {
            None => value_push(origins, &mut ranks, 0)?,
            Some(value) => {
                for rank in equality_ranks(inner, value, depth + 1, origins)? {
                    value_push(origins, &mut ranks, rank.checked_add(1)?)?;
                }
            }
        },
        (
            Domain::Sequence {
                collection,
                element,
                min,
                max,
            },
            Value::Collection(value),
        ) if &**collection == value.collection_type() => {
            let length = u64::try_from(value.elements().len()).ok()?;
            if length < *min || length > *max {
                return Some(ranks);
            }
            let base = rank_radix(Counted::Domain(element), origins)?;
            let mut prefix = 0_u128;
            for length in *min..length {
                value_poll(origins)?;
                prefix = prefix.checked_add(value_combinations(base, length))?;
            }
            value_push(origins, &mut ranks, 0)?;
            for value in value.elements() {
                let digits = equality_ranks(element, value, depth + 1, origins)?;
                ranks = append_digits(ranks, &digits, base, origins)?;
            }
            for rank in &mut ranks {
                *rank = rank.checked_add(prefix)?;
            }
        }
        (Domain::Map { map, keys, values }, Value::Map(value)) if &**map == value.map_type() => {
            return map_equality_ranks(map, keys, values, value.entries(), depth, origins);
        }
        _ => return None,
    }
    Some(ranks)
}

#[implements("FR-1070-AC-1", "FR-120-AC-28")]
fn map_equality_ranks(
    map: &MapType,
    keys: &Domain,
    values: &Domain,
    entries: &[(Value, Value)],
    depth: u8,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    let count = u64::try_from(entries.len()).ok()?;
    let bound = map.bound()?;
    if count < bound.minimum() || count > bound.maximum() {
        return Some(Vec::new());
    }
    if entries.is_empty() {
        let mut ranks = value_capacity(origins, 1)?;
        value_push(origins, &mut ranks, 0)?;
        return Some(ranks);
    }
    let key_count = rank_radix(Counted::Domain(keys), origins)?;
    let base = rank_radix(Counted::Domain(values), origins)?;
    if u128::from(count) > key_count || base == 0 {
        return Some(Vec::new());
    }

    let mut selected = value_capacity(origins, entries.len())?;
    for (key, value) in entries {
        let rank = exact_map_key_rank(keys, key, depth + 1, origins)?;
        value_push(origins, &mut selected, (rank, value))?;
    }
    let mut ranks = selected_map_ranks(
        &mut selected,
        key_count,
        values,
        base,
        bound.minimum(),
        depth,
        origins,
    )?;
    if matches!(keys, Domain::Binary64) {
        let sign = 1_u128 << 63;
        let mut zeros = selected
            .iter_mut()
            .filter(|(rank, _)| matches!(*rank, 0) || *rank == sign);
        if let (Some((rank, _)), None) = (zeros.next(), zeros.next()) {
            // The two zeros are adjacent in Exact membership order. Switching
            // a lone zero therefore preserves its pairing under map equality.
            *rank ^= sign;
            for rank in selected_map_ranks(
                &mut selected,
                key_count,
                values,
                base,
                bound.minimum(),
                depth,
                origins,
            )? {
                value_push(origins, &mut ranks, rank)?;
            }
            value_poll(origins)?;
            ranks.sort_unstable();
        }
    }
    Some(ranks)
}

fn selected_map_ranks(
    selected: &mut [(u128, &Value)],
    key_count: u128,
    value_domain: &Domain,
    base: u128,
    minimum: u64,
    depth: u8,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    let count = u64::try_from(selected.len()).ok()?;
    value_poll(origins)?;
    selected.sort_unstable_by_key(|(rank, _)| *rank);

    let mut ranks = value_capacity(origins, 1)?;
    value_push(origins, &mut ranks, 0)?;
    let mut combination = 0_u128;
    let mut least = 0_u128;
    for (position, &(key, value)) in selected.iter().enumerate() {
        if key < least || key >= key_count {
            return None;
        }
        let width = u128::from(count) - position as u128;
        if least != key {
            let total = finite_combinations(key_count - least, width, origins)?;
            let tail = finite_combinations(key_count - key, width, origins)?;
            combination = combination.checked_add(total.checked_sub(tail)?)?;
        }
        least = key.checked_add(1)?;
        let digits = equality_ranks(value_domain, value, depth + 1, origins)?;
        ranks = append_digits(ranks, &digits, base, origins)?;
        if ranks.is_empty() {
            return Some(ranks);
        }
    }

    let mut prefix = 0_u128;
    for size in minimum..count {
        value_poll(origins)?;
        let key_space = finite_combinations(key_count, u128::from(size), origins)?;
        prefix =
            prefix.checked_add(key_space.checked_mul(base.checked_pow(size.try_into().ok()?)?)?)?;
    }
    if combination != 0 {
        let value_space = base.checked_pow(count.try_into().ok()?)?;
        prefix = prefix.checked_add(combination.checked_mul(value_space)?)?;
    }
    for rank in &mut ranks {
        *rank = rank.checked_add(prefix)?;
        if *rank == u128::MAX {
            return None;
        }
    }
    Some(ranks)
}

fn finite_combinations(
    keys: u128,
    count: u128,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    let width = combinations_selected(keys, count, false, origins)?;
    (width != u128::MAX).then_some(width)
}

fn exact_map_key_rank(
    domain: &Domain,
    key: &Value,
    depth: u8,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    value_poll(origins)?;
    match (domain, key) {
        (Domain::Binary64, Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
            let bits = value.bits();
            // NaN keys have no match under Exact ordinary map equality.
            let magnitude = bits & 0x7fff_ffff_ffff_ffff;
            (magnitude <= 0x7ff0_0000_0000_0000).then_some(u128::from(bits))
        }
        (Domain::Boolean | Domain::Int { .. } | Domain::Reference(_), _) => {
            let ranks = equality_ranks(domain, key, depth, origins)?;
            let [rank] = ranks.as_slice() else {
                return None;
            };
            Some(*rank)
        }
        (Domain::Space(space), _) if matches!(space.as_ref(), Space::Enum(_)) => {
            let ranks = space_equality_ranks(space, key, depth, origins)?;
            let [rank] = ranks.as_slice() else {
                return None;
            };
            Some(*rank)
        }
        _ => None,
    }
}

fn rank_radix(counted: Counted<'_>, origins: &mut ChoiceOrigins<'_, '_, '_>) -> Option<u128> {
    super::count_selected(
        counted,
        &mut super::TextCache::default(),
        &mut super::Counts::new(),
        origins,
    )
}

fn append_digits(
    prefixes: Vec<u128>,
    digits: &[u128],
    radix: u128,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    let mut ranks = value_capacity(origins, 0)?;
    for prefix in prefixes {
        value_poll(origins)?;
        let offset = prefix.checked_mul(radix)?;
        for &digit in digits {
            value_push(origins, &mut ranks, offset.checked_add(digit)?)?;
        }
    }
    Some(ranks)
}

fn space_equality_ranks(
    space: &Space,
    value: &Value,
    depth: u8,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    value_poll(origins)?;
    if depth >= 64 {
        return None;
    }
    let mut ranks = value_capacity(origins, 0)?;
    match (space, value) {
        (Space::Plain(domain), value) => return equality_ranks(domain, value, depth + 1, origins),
        (Space::Enum(values), Value::Enum(value)) => {
            for (rank, candidate) in values.iter().enumerate() {
                value_poll(origins)?;
                if matches!(candidate, Value::Enum(candidate) if candidate == value) {
                    value_push(origins, &mut ranks, rank as u128)?;
                }
            }
        }
        (
            Space::Composite {
                declaration,
                fields,
                order,
                ..
            },
            Value::Composite(value),
        ) if declaration == value.declaration() && fields.len() == value.slots().len() => {
            value_push(origins, &mut ranks, 0)?;
            for &slot in order {
                let (optional, field) = fields.get(slot)?;
                let radix = rank_radix(Counted::Space(field), origins)?
                    .saturating_add(u128::from(*optional));
                ranks = match value.slots().get(slot)? {
                    FieldValue::Absent if *optional => append_digits(ranks, &[0], radix, origins)?,
                    FieldValue::Present(value) => {
                        let mut digits = space_equality_ranks(field, value, depth + 1, origins)?;
                        if *optional {
                            for digit in &mut digits {
                                *digit = digit.checked_add(1)?;
                            }
                        }
                        append_digits(ranks, &digits, radix, origins)?
                    }
                    FieldValue::Absent | FieldValue::Null => return Some(Vec::new()),
                };
            }
        }
        (Space::Union(members), Value::Union(value)) => {
            let mut member_offset = 0_u128;
            for (member, positions) in members {
                value_poll(origins)?;
                if member == value.member() {
                    if positions.len() != value.payload().len() {
                        return None;
                    }
                    value_push(origins, &mut ranks, 0)?;
                    for (position, value) in positions.iter().zip(value.payload()) {
                        let digits = space_equality_ranks(position, value, depth + 1, origins)?;
                        ranks = append_digits(
                            ranks,
                            &digits,
                            rank_radix(Counted::Space(position), origins)?,
                            origins,
                        )?;
                    }
                    for rank in &mut ranks {
                        *rank = rank.checked_add(member_offset)?;
                    }
                    break;
                }
                let mut width = 1_u128;
                for position in positions {
                    width = width.checked_mul(rank_radix(Counted::Space(position), origins)?)?;
                }
                member_offset = member_offset.checked_add(width)?;
            }
        }
        _ => return None,
    }
    Some(ranks)
}

fn count_limit(keys: u128, max: u64) -> u64 {
    max.min(u64::try_from(keys).unwrap_or(u64::MAX))
}

fn value_combinations(values: u128, entries: u64) -> u128 {
    // The result for a base above one already saturates at exponent 128.
    values.saturating_pow(u32::try_from(entries).unwrap_or(u32::MAX))
}

#[implements("FR-120-AC-28", "FR-1070-AC-1")]
pub(super) fn map_entries_size(
    keys: u128,
    values: u128,
    min: u64,
    max: u64,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    if values == 0 {
        return Some(u128::from(min == 0));
    }
    let mut size = 0u128;
    for count in min..=count_limit(keys, max) {
        value_poll(origins)?;
        let combinations = combinations_selected(keys, u128::from(count), false, origins)?;
        size = size.saturating_add(combinations.saturating_mul(value_combinations(values, count)));
        if size == u128::MAX {
            break;
        }
    }
    Some(size)
}

impl<'d> Unranker<'_, 'd, '_, '_, '_, '_> {
    #[implements("FR-120-AC-28", "FR-1070-AC-1")]
    pub(super) fn map(
        &mut self,
        map: &'d MapType,
        keys: &'d Domain,
        values: &'d Domain,
        mut index: u128,
        kids: &mut Kids<'_, '_, (Ranked<'d>, RankPath<'d>)>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        let key_count = self.counted(Counted::Domain(keys))?;
        let value_count = self.counted(Counted::Domain(values))?;
        let bound = map.bound().ok_or(PastEnd)?;
        if value_count == 0 {
            return if bound.minimum() == 0 && index == 0 {
                Ok(Entered::Open(Ranking::Map(map)))
            } else {
                Err(PastEnd)
            };
        }
        let maximum = count_limit(key_count, bound.maximum());
        let mut count = bound.minimum();
        let value_space = loop {
            if count > maximum {
                return Err(PastEnd);
            }
            value_poll(self.origins).ok_or(PastEnd)?;
            let value_space = value_combinations(value_count, count);
            let combinations =
                combinations_selected(key_count, u128::from(count), false, self.origins)
                    .ok_or(PastEnd)?;
            let block = combinations.saturating_mul(value_space);
            if index < block {
                break value_space;
            }
            index -= block;
            count = count.checked_add(1).ok_or(PastEnd)?;
        };
        let mut key_rank = index / value_space;
        let mut value_rank = index % value_space;
        let mut digits = value_capacity(self.origins, usize::try_from(count).map_err(|_| PastEnd)?)
            .ok_or(PastEnd)?;
        for _ in 0..count {
            value_poll(self.origins).ok_or(PastEnd)?;
            value_push(self.origins, &mut digits, value_rank % value_count).ok_or(PastEnd)?;
            value_rank /= value_count;
        }

        let mut least = 0;
        for (position, digit) in digits.into_iter().rev().enumerate() {
            let left = u128::from(count) - position as u128 - 1;
            let key = combination_key(key_count, left, least, &mut key_rank, self.origins)?;
            least = key + 1;
            // Admission paths have no map key/value step. The lowered domain
            // uses plain reference domains and does not invent path custody.
            kids.try_push((Ranked::Domain(keys, key), RankPath::none()))
                .map_err(|_| PastEnd)?;
            kids.try_push((Ranked::Domain(values, digit), RankPath::none()))
                .map_err(|_| PastEnd)?;
        }
        Ok(Entered::Open(Ranking::Map(map)))
    }
}

fn combination_key(
    key_count: u128,
    left: u128,
    mut least: u128,
    rank: &mut u128,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Result<u128, PastEnd> {
    value_poll(origins).ok_or(PastEnd)?;
    if left == 0 {
        let key = least
            .checked_add(*rank)
            .filter(|key| *key < key_count)
            .ok_or(PastEnd)?;
        *rank = 0;
        return Ok(key);
    }
    let width = left + 1;
    let total = combinations_selected(key_count - least, width, false, origins).ok_or(PastEnd)?;
    if total < u128::MAX {
        // Among the combinations at or beyond least, those with a first
        // member below candidate form the prefix total - C(keys - candidate).
        let mut upper = key_count - left;
        let mut lower = least;
        while upper - lower > 1 {
            let candidate = lower + (upper - lower) / 2;
            let tail = combinations_selected(key_count - candidate, width, false, origins)
                .ok_or(PastEnd)?;
            if total - tail <= *rank {
                lower = candidate;
            } else {
                upper = candidate;
            }
        }
        let tail =
            combinations_selected(key_count - lower, width, false, origins).ok_or(PastEnd)?;
        *rank -= total - tail;
        return Ok(lower);
    }
    // Subtracting saturated counts cannot recover a prefix. In the
    // saturated region, walk the exact blocks until the selected key.
    while least < key_count - left {
        let block =
            combinations_selected(key_count - least - 1, left, false, origins).ok_or(PastEnd)?;
        if *rank < block {
            return Ok(least);
        }
        *rank -= block;
        least += 1;
    }
    Err(PastEnd)
}

#[cfg(test)]
mod tests {
    use filament_exact::{CardinalityBound, FloatType, IeeeWidth, Integer, ValueType};
    use ix_trace_rs::trace;

    use super::super::{roomy, RecordOrders, ReferenceDomains};
    use super::*;
    use crate::context::EvalContext;

    fn qualified(ty: &ValueType, eval: &EvalContext<'_>) -> Option<Domain> {
        let types = roomy::environment([], []).expect("admitted environment");
        Domain::of_bounded_for_lowered_action(
            ty,
            &ReferenceDomains::plain(&[], &[], eval),
            &types,
            &RecordOrders::new(),
            None,
        )
        .unwrap()
    }

    fn map_type(keys: ValueType, values: ValueType, min: u64, max: u64) -> ValueType {
        roomy::map_type(
            MapType::new(keys, values, Some(CardinalityBound::new(min, max).unwrap()))
                .expect("leaf key"),
        )
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-13", "FR-120-AC-28")]
    fn lowered_action_domain_inverts_signed_zero_map_values_at_original_ranks() {
        let float = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
        let ty = map_type(ValueType::Boolean, float, 0, 1);
        roomy::run(|eval| {
            let domain = qualified(&ty, eval).unwrap();
            // Skip the empty map and the full false-key block.
            let first = 1 + (1_u128 << 64);
            let source = domain.nth(first, eval).unwrap().unwrap();
            let ranks = domain
                .lowered_equality_ranks(&source, eval)
                .unwrap()
                .unwrap();
            assert_eq!(ranks, [first, first + (1_u128 << 63)]);
            for (rank, expected) in ranks.into_iter().zip([0, 1_u64 << 63]) {
                let Some(Value::Map(value)) = domain.nth(rank, eval).unwrap() else {
                    panic!("expected one map");
                };
                assert!(
                    matches!(value.entries(), [(Value::Boolean(true), Value::Float(value))]
                    if value.bits() == expected)
                );
            }
            let nan_rank = first + 0x7ff8_0000_0000_0001;
            let nan = domain.nth(nan_rank, eval).unwrap().unwrap();
            assert!(domain
                .lowered_equality_ranks(&nan, eval)
                .unwrap()
                .unwrap()
                .is_empty());
        });
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-120-AC-28")]
    fn lowered_action_domain_inverts_float_map_keys_with_numeric_equality() {
        let float = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
        let ty = map_type(float, ValueType::Boolean, 1, 1);
        roomy::run(|eval| {
            let domain = qualified(&ty, eval).unwrap();
            let zero = domain.nth(0, eval).unwrap().unwrap();
            assert_eq!(
                domain.lowered_equality_ranks(&zero, eval).unwrap().unwrap(),
                [0, 1_u128 << 64]
            );
            let rank = 2 * 0x3ff0_0000_0000_0000_u128;
            let one = domain.nth(rank, eval).unwrap().unwrap();
            assert_eq!(
                domain.lowered_equality_ranks(&one, eval).unwrap().unwrap(),
                [rank]
            );
        });
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-13")]
    fn lowered_action_domain_preserves_binary64_patterns_inside_an_option() {
        let binary64 = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
        let optional = roomy::option_type(binary64);
        roomy::run(|eval| {
            let domain = qualified(&optional, eval).unwrap();
            assert_eq!(domain.len(eval).unwrap(), (1_u128 << 64) + 1);
            let Some(Value::Option(none)) = domain.nth(0, eval).unwrap() else {
                panic!("expected the absent option");
            };
            assert!(none.payload().is_none());
            for bits in [0, 1 << 63, 0x7ff8_0000_0000_0001, u64::MAX] {
                let Some(Value::Option(some)) = domain.nth(u128::from(bits) + 1, eval).unwrap()
                else {
                    panic!("expected a present option");
                };
                let Some(Value::Float(value)) = some.payload() else {
                    panic!("expected a Binary64 payload");
                };
                assert_eq!(value.bits(), bits);
                assert_eq!(value.width(), IeeeWidth::Binary64);
            }
            assert!(domain
                .nth(domain.len(eval).unwrap(), eval)
                .unwrap()
                .is_none());
        });
    }

    #[test]
    #[trace("FR-120-AC-28", "FR-1070-AC-1")]
    fn lowered_action_domain_orders_bounded_maps_by_size_keys_and_values() {
        let map = map_type(ValueType::Boolean, ValueType::Boolean, 0, 5);
        let expected = [
            vec![],
            vec![(false, false)],
            vec![(false, true)],
            vec![(true, false)],
            vec![(true, true)],
            vec![(false, false), (true, false)],
            vec![(false, false), (true, true)],
            vec![(false, true), (true, false)],
            vec![(false, true), (true, true)],
        ];
        roomy::run(|eval| {
            let domain = qualified(&map, eval).unwrap();
            assert_eq!(domain.len(eval).unwrap(), expected.len() as u128);
            for (rank, expected) in expected.iter().enumerate() {
                let Some(Value::Map(value)) = domain.nth(rank as u128, eval).unwrap() else {
                    panic!("expected map value at rank {rank}");
                };
                let entries: Vec<_> = value
                    .entries()
                    .iter()
                    .map(|(key, value)| {
                        let (Value::Boolean(key), Value::Boolean(value)) = (key, value) else {
                            panic!("expected a Boolean pair");
                        };
                        (*key, *value)
                    })
                    .collect();
                assert_eq!(&entries, expected);
            }
            assert!(domain.nth(expected.len() as u128, eval).unwrap().is_none());
            let types = roomy::environment([], []).unwrap();
            assert!(Domain::of(&map, &[], &types, &RecordOrders::new(), eval)
                .unwrap()
                .is_none());
        });
    }

    #[test]
    #[trace("FR-120-AC-28", "FR-1070-AC-1", "FR-1070-AC-13")]
    fn lowered_action_domain_seeks_nested_maps_at_large_key_ranks() {
        let keys = ValueType::Int(roomy::interval(
            Integer::from(0_i64),
            Integer::from(999_999_i64),
        ));
        let inner = map_type(ValueType::Boolean, ValueType::Boolean, 0, 1);
        let outer = map_type(keys, inner, 2, 2);
        roomy::run(|eval| {
            let domain = qualified(&outer, eval).unwrap();
            let count = 499_999_500_000 * 25;
            assert_eq!(domain.len(eval).unwrap(), count);
            let Some(Value::Map(last)) = domain.nth(count - 1, eval).unwrap() else {
                panic!("expected the last outer map");
            };
            assert_eq!(last.entries().len(), 2);
            for ((key, mapped), expected) in last.entries().iter().zip([999_998_i64, 999_999]) {
                let (Value::Integer(key), Value::Map(mapped)) = (key, mapped) else {
                    panic!("expected an Integer key and nested map");
                };
                assert_eq!(key.to_i128(), Some(i128::from(expected)));
                assert!(matches!(
                    mapped.entries(),
                    [(Value::Boolean(true), Value::Boolean(true))]
                ));
            }
        });
    }
}
