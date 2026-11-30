// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-480-AC-23 (QSL-1663): two units bind one alias `M` to two packages
//! that declare the same names, each unit writing its own reward on
//! `Server::grow`. A claim is checked and then analyzed over the package its
//! own unit binds: its product carries that unit's reward and none of the
//! other's, in both assignments of the packages to the units.

use crate::prob_world::{Model, Operation, World};
use filament_exact::{Cancel, Value};
use fsl_analyze::exact_probabilistic::{build_product, ProbBuild};
use fsl_replay::ModelCheckLimits;
use ix_trace_rs::trace;

/// `Server.level` in `0..=99` of the package `package`: `grow` takes 0 to 99
/// at the cost `cost`, and the unit's claim `claim` bounds the expected cost
/// until 99 under the workload `workload`.
fn server(package: &'static str, cost: u32, workload: &str, claim: &str) -> Model {
    let body = format!(
        "pre Live{claim} using v on M::Server::grow {{ self.level = 0 }}\n\
         post Grown{claim} using v on M::Server::grow {{ self.level = 99 }}\n\
         reward cost on Server::grow = {cost};\n\
         terminal Done{claim} using v on M when {{ self.level = 99 }};\n\
         workload {workload} on M {{ weight Server::grow = 1; }}\n\
         probabilistic {claim} using inf on M over (s: M::Server) under {workload} on origin \
         {{ expected accumulate cost until holds(s.level = 99) <= 3 }}"
    );
    Model {
        package,
        object: "Server",
        population: "servers",
        key: "s",
        integers: vec![("Level", 0, 99)],
        fields: vec![("level", format!("ix://{package}/Level"))],
        operations: vec![Operation {
            name: "grow",
            parameters: vec![],
            modifies: vec!["level"],
            deletes: false,
        }],
        body,
        initial: serde_json::json!({"level": {"integer": "0"}}),
    }
}

/// The cost on the one `grow` edge of `claim`'s product in `world`.
fn grow_cost(world: &World, claim: &str) -> i64 {
    let product = match build_product(
        world.request(claim, ModelCheckLimits::default()),
        &Cancel::new(),
    ) {
        Ok(ProbBuild::Built(product)) => product,
        other => panic!("{claim}: expected a product, got {other:?}"),
    };
    let costs: Vec<i64> = product
        .edges
        .iter()
        .flat_map(|edge| &edge.rewards)
        .map(|(name, value)| {
            assert_eq!(name.as_str(), "cost", "{claim}");
            match value {
                Value::Integer(integer) => integer.to_string().parse().expect("small"),
                other => panic!("{claim}: not an integer: {other:?}"),
            }
        })
        .filter(|cost| *cost != 0)
        .collect();
    let [cost] = costs[..] else {
        panic!("{claim}: one costed edge: {costs:?}");
    };
    cost
}

/// A claim of unit `a` and a claim of unit `b`, each over the package its own
/// unit binds to `M`, are analyzed with that unit's own reward (3 and 5), in
/// both assignments of the two packages to the units.
#[trace("FR-480-AC-23")]
#[test]
fn a_claim_is_analyzed_over_the_package_its_own_unit_binds() {
    let a = || server("test/alias-a", 3, "WA", "CA");
    let b = || server("test/alias-b", 5, "WB", "CB");
    for a_first in [true, false] {
        let of_a = World::alongside(&a(), &b(), a_first);
        assert_eq!(grow_cost(&of_a, "CA"), 3, "a_first={a_first}");
        let of_b = World::alongside(&b(), &a(), a_first);
        assert_eq!(grow_cost(&of_b, "CB"), 5, "a_first={a_first}");
    }
}
