// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
pub(super) fn slot_vectors(maxima: &[usize]) -> Vec<Vec<usize>> {
    maxima.iter().fold(vec![Vec::new()], |vectors, max| {
        vectors
            .iter()
            .flat_map(|vector| {
                (0..*max).map(move |slot| {
                    let mut next = vector.clone();
                    next.push(slot);
                    next
                })
            })
            .collect()
    })
}

/// Every way to distribute `total` over `parts` counts, in lexicographic
/// order.
///
/// An odometer: each distribution is the next one in lexicographic order,
/// found from the right, so no native stack is used per part.
#[cfg(test)]
fn distributions(total: u64, parts: usize) -> Vec<Vec<u64>> {
    distributions_in_scope(total, parts, None)
        .unwrap_or_else(|_| unreachable!("unmetered distributions have no admission refusal"))
}

#[implements("FR-204-AC-45", "FR-356-AC-11")]
pub(super) fn distributions_in_scope(
    total: u64,
    parts: usize,
    policy: Option<&dyn super::super::key_budget::KeyPolicy>,
) -> Result<Vec<Vec<u64>>, ExpansionStop> {
    if let Some(policy) = policy {
        policy.work(1)?;
    }
    let Some(last) = parts.checked_sub(1) else {
        let mut empty = Vec::new();
        if total == 0 {
            super::super::key_budget::reserve(policy, &mut empty, 1)?;
            empty.push(Vec::new());
        }
        return Ok(empty);
    };
    // The least distribution: everything in the last count.
    let mut current = Vec::new();
    if let Some(policy) = policy {
        policy.work(
            u64::try_from(parts)
                .map_err(|_| policy.fail(super::super::ModelKeyError::SizeOverflow))?,
        )?;
    }
    super::super::key_budget::reserve(policy, &mut current, parts)?;
    current.resize(parts, 0_u64);
    current[last] = total;
    let mut all = Vec::new();
    loop {
        if let Some(policy) = policy {
            policy.work(
                u64::try_from(current.len())
                    .map_err(|_| policy.fail(super::super::ModelKeyError::SizeOverflow))?,
            )?;
        }
        let mut copy = Vec::new();
        super::super::key_budget::reserve(policy, &mut copy, current.len())?;
        copy.extend_from_slice(&current);
        super::super::key_budget::reserve(policy, &mut all, 1)?;
        all.push(copy);
        // The rightmost count before the last that can grow is the first
        // whose later counts hold something; it takes one from them, and the
        // rest goes to the last count, the least suffix.
        let mut later = current[last];
        let mut grows = None;
        for at in (0..last).rev() {
            if let Some(policy) = policy {
                policy.work(1)?;
            }
            if later > 0 {
                grows = Some(at);
                break;
            }
            later += current[at];
        }
        let Some(at) = grows else {
            return Ok(all);
        };
        if let Some(policy) = policy {
            policy.work(
                u64::try_from(last - at + 1)
                    .map_err(|_| policy.fail(super::super::ModelKeyError::SizeOverflow))?,
            )?;
        }
        current[at] += 1;
        current[at + 1..last].fill(0);
        current[last] = later - 1;
    }
}

#[cfg(test)]
mod distribution_tests {
    use super::distributions;
    use ix_trace_rs::trace;

    /// The recursive body [`distributions`] replaced.
    fn recursive(total: u64, parts: usize) -> Vec<Vec<u64>> {
        let Some(rest) = parts.checked_sub(1) else {
            return if total == 0 {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        };
        let mut all = Vec::new();
        for first in 0..=total {
            for mut tail in recursive(total - first, rest) {
                tail.insert(0, first);
                all.push(tail);
            }
        }
        all
    }

    /// Every distribution, in lexicographic order, equals the recursive
    /// body's for every total up to 6 over up to 6 parts.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn distributions_match_the_recursive_body() {
        for total in 0..=6 {
            for parts in 0..=6 {
                assert_eq!(
                    distributions(total, parts),
                    recursive(total, parts),
                    "{total} over {parts}"
                );
            }
        }
    }

    /// Nothing over 100,000 parts is one distribution, all zero, on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn distributions_take_100000_parts_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let none = distributions(0, 100_000);
                assert_eq!(none.len(), 1);
                assert!(none[0].len() == 100_000 && none[0].iter().all(|count| *count == 0));
            })
            .expect("the thread starts")
            .join()
            .expect("no stack overflow on a 512 KiB stack");
    }
}
