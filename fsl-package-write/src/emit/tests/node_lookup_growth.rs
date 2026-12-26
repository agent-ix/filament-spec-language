// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-258 "Writer lookups": the nodes the writer reads to find ids grow with
//! the graph, not with the graph times the ids looked up.

use super::temporal_aggregate::{emit_with_clock, package_unit};
use super::*;
use crate::emit::node_index::take_steps;

/// The nodes one emission of `package` hashes and compares to find ids.
fn emission_steps(package: &CheckedPackage) -> u64 {
    let _ = take_steps();
    emit_checked(package).expect("the package emits");
    take_steps()
}

/// The steps of the unit with `count` of the construct `family` names.
fn steps(family: &str, count: usize) -> u64 {
    let each = |text: &dyn Fn(usize) -> String| (0..count).map(text).collect::<Vec<_>>();
    match family {
        "claims" => {
            let claims = each(&|at| super::probabilistic::claim(&format!("C{at}"), "0.5"));
            let claims: Vec<&str> = claims.iter().map(String::as_str).collect();
            emission_steps(&super::probabilistic::claims_package_plain(&claims))
        }
        "workloads" => {
            let workloads = each(&|at| {
                format!(
                    "workload W{at} on Config {{ weight ConfigVersion::attemptUpdate = {}; }}\n",
                    at + 1
                )
            });
            emission_steps(&super::probabilistic::reward_package(&workloads.concat()))
        }
        "validity owners" => {
            let owners = each(&|at| {
                format!("function f{at} using v(x: Int[0, 9]): Integer pure {{ x + {at} }}\n")
            });
            emission_steps(&package_from_text(&owners.concat()).1)
        }
        _ => {
            let clauses = each(&|at| {
                format!(
                    "temporal W{at} using t over (e: Sample) clock \"events\" on origin \
                     {{ always[0,3] (count over past[0 Config::ms, {} Config::s] >= 1) }}\n",
                    at + 1
                )
            });
            let text = super::temporal_aggregate::sample_clauses(&clauses.concat());
            let _ = take_steps();
            emit_with_clock(&text, &package_unit("ms"))
                .expect("the clauses check")
                .expect("the clauses emit");
            take_steps()
        }
    }
}

#[trace("TC-725", "FR-258-AC-7")]
#[test]
fn writer_lookups_read_each_node_once_however_many_ids_they_find() {
    for family in ["claims", "workloads", "validity owners", "duration windows"] {
        let (small, large) = (steps(family, 24), steps(family, 48));
        assert!(small > 0, "{family}: the writer finds ids by its index");
        assert!(
            large * 10 <= small * 21,
            "{family}: {small} steps at 24 and {large} at 48"
        );
    }
}
