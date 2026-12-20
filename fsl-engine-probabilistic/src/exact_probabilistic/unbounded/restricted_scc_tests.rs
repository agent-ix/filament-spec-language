// SPDX-License-Identifier: AGPL-3.0-or-later
//! The restricted component analysis: its groups and its stops.

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;

use super::{charge_refinement_work, restricted_scc_with_work, UnboundedError};
use crate::exact_probabilistic::item::fixture::item_with;

/// A cancel or deadline after any unit of the decomposition stops at that
/// unit with the installed cause; a cancel that never arrives completes.
/// `0 -> 1 -> 2 -> 0`, `2 -> 3`.
#[trace("FR-203-AC-41")]
#[test]
fn the_restricted_decomposition_stops_at_each_cancelled_unit() {
    let adjacency = vec![vec![1], vec![2], vec![0, 3], Vec::new()];
    let members = (0..adjacency.len()).collect::<std::collections::BTreeSet<_>>();
    let mut total = 0_usize;
    let complete = restricted_scc_with_work(&members, &adjacency, &mut || {
        total += 1;
        Ok(())
    });
    assert_eq!(complete, Ok(vec![vec![0, 1, 2], vec![3]]));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for paid_before in [0, 1, total / 3, total / 2, total - 1, total] {
            let cancel = Cancel::new();
            let item = item_with(cancel.clone(), u64::MAX);
            let mut paid = 0;
            let result = restricted_scc_with_work(&members, &adjacency, &mut || {
                if paid == paid_before {
                    cancel.cancel(cause);
                }
                charge_refinement_work(&item)?;
                paid += 1;
                Ok(())
            });
            if paid_before == total {
                assert_eq!(result, Ok(vec![vec![0, 1, 2], vec![3]]));
            } else {
                assert!(
                    matches!(&result, Err(UnboundedError::Stopped(stop))
                        if stop.0.cause == expected_cause(cause)),
                    "{result:?}"
                );
            }
            assert_eq!(paid, paid_before.min(total));
        }
    }
}

fn expected_cause(cause: CancelCause) -> fsl_foundation::stop_record::StopCause {
    match cause {
        CancelCause::Deadline => fsl_foundation::stop_record::StopCause::Deadline,
        _ => fsl_foundation::stop_record::StopCause::Cancelled,
    }
}

/// A visit bound that the decomposition exactly fits passes; one fewer stops
/// with a search limit.
#[trace("FR-203-AC-13")]
#[test]
fn the_restricted_decomposition_stops_one_over_the_visit_bound() {
    let adjacency = vec![vec![1], vec![2], vec![0, 3], Vec::new()];
    let members = (0..adjacency.len()).collect::<std::collections::BTreeSet<_>>();
    let mut total = 0_u64;
    restricted_scc_with_work(&members, &adjacency, &mut || {
        total += 1;
        Ok(())
    })
    .expect("an uncounted walk cannot stop");
    let fit = item_with(Cancel::new(), total);
    assert!(
        restricted_scc_with_work(&members, &adjacency, &mut || charge_refinement_work(&fit))
            .is_ok()
    );
    let over = item_with(Cancel::new(), total - 1);
    let result =
        restricted_scc_with_work(&members, &adjacency, &mut || charge_refinement_work(&over));
    assert!(matches!(&result, Err(UnboundedError::Stopped(stop))
        if stop.0.cause == fsl_foundation::stop_record::StopCause::SearchLimit));
}

/// The restricted form agrees with mutual reachability over the
/// member subgraph, lists members ascending, and returns the first work
/// refusal; edges leaving the members are not followed.
#[trace("FR-203-AC-41")]
#[test]
fn restricted_scc_matches_reachability_over_the_members() {
    let mut seed = 7_u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(seed >> 33).unwrap_or(0)
    };
    for _ in 0..200 {
        let count = next() % 8 + 1;
        let adjacency = (0..count)
            .map(|_| (0..next() % 4).map(|_| next() % count).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let members = (0..count)
            .filter(|_| next() % 3 != 0)
            .collect::<std::collections::BTreeSet<_>>();
        let mut reach = vec![vec![false; count]; count];
        for from in &members {
            reach[*from][*from] = true;
            for to in adjacency[*from].iter().filter(|to| members.contains(to)) {
                reach[*from][*to] = true;
            }
        }
        for via in 0..count {
            for from in 0..count {
                for to in 0..count {
                    if reach[from][via] && reach[via][to] {
                        reach[from][to] = true;
                    }
                }
            }
        }
        let mut charged = 0_usize;
        let groups = restricted_scc_with_work(&members, &adjacency, &mut || {
            charged += 1;
            Ok(())
        })
        .expect("an uncounted walk cannot stop");
        let mut seen = std::collections::BTreeSet::new();
        for group in &groups {
            assert!(group.windows(2).all(|pair| pair[0] < pair[1]));
            for a in group {
                assert!(seen.insert(*a));
                for b in &members {
                    assert_eq!(
                        group.contains(b),
                        reach[*a][*b] && reach[*b][*a],
                        "{a} and {b}"
                    );
                }
            }
        }
        assert_eq!(seen, members);
        if charged > 0 {
            let mut left = charged - 1;
            let refused = restricted_scc_with_work(&members, &adjacency, &mut || {
                if left == 0 {
                    Err(UnboundedError::MaxPolicyIterations)
                } else {
                    left -= 1;
                    Ok(())
                }
            });
            assert!(matches!(refused, Err(UnboundedError::MaxPolicyIterations)));
        }
    }
}
