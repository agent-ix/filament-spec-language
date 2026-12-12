// SPDX-License-Identifier: AGPL-3.0-or-later
//! The restricted, metered component analysis: its charges, its groups and its
//! stops.

use filament_exact::{Cancel, CancelCause};
use fsl_replay_base::limits::spine_limits::default_accounting;
use ix_trace_rs::trace;

use super::{charge_refinement_work, restricted_scc_with_work, UnboundedError};

/// A cancel after any phase of the decomposition, or inside the reverse
/// build, stops at that unit with the installed cause and no further
/// charge. `0 -> 1 -> 2 -> 0`, `2 -> 3`: `V = 4`, `E = 4`.
#[trace("FR-203-AC-41")]
#[test]
fn the_restricted_decomposition_stops_at_each_cancelled_unit() {
    let adjacency = vec![vec![1], vec![2], vec![0, 3], Vec::new()];
    let members = (0..adjacency.len()).collect::<std::collections::BTreeSet<_>>();
    let (nodes, edges) = (4, 4);
    let total = 6 * nodes + 3 * edges;
    // The ends of the first pass, a unit inside the reverse build, the
    // ends of the reverse build and the second pass, and the last unit.
    let boundaries = [
        0,
        2 * nodes + edges,
        2 * nodes + edges + 3,
        3 * nodes + 2 * edges,
        5 * nodes + 3 * edges,
        total - 1,
        total,
    ];
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for paid_before in boundaries {
            let cancel = Cancel::new();
            let mut meter = filament_exact::Meter::new(default_accounting(u64::MAX))
                .with_cancel(cancel.clone());
            let mut paid = 0;
            let result = restricted_scc_with_work(&members, &adjacency, &mut || {
                if paid == paid_before {
                    cancel.cancel(cause);
                }
                charge_refinement_work(&mut meter, &cancel)?;
                paid += 1;
                Ok(())
            });
            if paid_before == total {
                assert_eq!(result, Ok(vec![vec![0, 1, 2], vec![3]]));
            } else {
                assert_eq!(result, Err(UnboundedError::Cancelled(cause)));
            }
            assert_eq!(paid, paid_before);
            assert_eq!(
                meter.consumed(filament_exact::LimitKind::WorkUnits),
                u64::try_from(paid_before).expect("a small count")
            );
        }
    }
}

/// The restricted, metered form agrees with mutual reachability over the
/// member subgraph, lists members ascending, and returns the first work
/// refusal; edges leaving the members are not followed but each costs one unit.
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
        .expect("an unmetered walk cannot stop");
        let edges: usize = members
            .iter()
            .map(|state| {
                adjacency[*state]
                    .iter()
                    .filter(|to| members.contains(to))
                    .count()
            })
            .sum();
        let leaving: usize = members
            .iter()
            .map(|state| {
                adjacency[*state]
                    .iter()
                    .filter(|to| !members.contains(to))
                    .count()
            })
            .sum();
        assert_eq!(charged, 6 * members.len() + 3 * edges + leaving);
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
                    Err(UnboundedError::WorkLimit)
                } else {
                    left -= 1;
                    Ok(())
                }
            });
            assert!(matches!(refused, Err(UnboundedError::WorkLimit)));
        }
    }
}
