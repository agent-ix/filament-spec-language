// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-480-AC-23 (QSL-1663): two units bind one alias `M` to two packages
//! that declare the same names, each unit writing its own reward on
//! `Server::grow`. A claim is checked and then analyzed over the package its
//! own unit binds: its product carries that unit's reward and none of the
//! other's, in both assignments of the packages to the units.

use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, Value};
use fsl_analyze::exact_probabilistic::{build_product, ProbBuild};
use fsl_engine_probabilistic::exact_probabilistic::ItemExec;
use fsl_replay::ModelCheckLimits;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

/// `Server.level` in `0..=99` of the package `package`: `grow` takes 0 to 99
/// at the cost `cost`, and the unit's claim `claim` bounds the expected cost
/// until 99 under the workload `workload`.
fn server(
    package: &'static str,
    cost: u32,
    reward: &str,
    workload: &str,
    claim: &str,
    terminal: bool,
) -> Model {
    // One model has one terminal declaration, so of two units on one package
    // only one declares it.
    let terminal = if terminal {
        format!("terminal Done{claim} using v on M when {{ self.level = 99 }};\n")
    } else {
        String::new()
    };
    let body = format!(
        "pre Live{claim} using v on M::Server::grow {{ self.level = 0 }}\n\
         post Grown{claim} using v on M::Server::grow {{ self.level = 99 }}\n\
         reward {reward} on Server::grow = {cost};\n\
         {terminal}\
         workload {workload} on M {{ weight Server::grow = 1; }}\n\
         probabilistic {claim} using inf on M over (s: M::Server) under {workload} on origin \
         {{ expected accumulate {reward} until holds(s.level = 99) <= 3 }}"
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

/// The reward `reward` on the one costed `grow` edge of `claim`'s product in `world`,
/// which carries no reward but those of `allowed`.
fn grow_cost(world: &World, claim: &str, reward: &str, allowed: &[&str]) -> i64 {
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let request = world.request(claim, ModelCheckLimits::default());
    let mut item = ItemExec::new(root.exec(), request.limits.max_state_edge_visits);
    let product = match build_product(
        request,
        &mut item,
        &cancel,
        crate::prob_world::native_operations::NativeProbabilityOperations,
    ) {
        Ok(ProbBuild::Built(product)) => product,
        other => panic!("{claim}: expected a product, got {other:?}"),
    };
    let costs: Vec<i64> = product
        .edges
        .iter()
        .flat_map(|edge| edge.rewards.iter())
        .filter_map(|(name, value)| {
            assert!(
                allowed.contains(&name.as_str()),
                "{claim}: reward {}",
                name.as_str()
            );
            let cost: i64 = match value {
                Value::Integer(integer) => integer.fixture_to_string().parse().expect("small"),
                other => panic!("{claim}: not an integer: {other:?}"),
            };
            (name.as_str() == reward).then_some(cost)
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
    let a = || server("test/alias-a", 3, "cost", "WA", "CA", true);
    let b = || server("test/alias-b", 5, "cost", "WB", "CB", true);
    for a_first in [true, false] {
        let of_a = World::alongside(&a(), &b(), a_first);
        assert_eq!(
            grow_cost(&of_a, "CA", "cost", &["cost"]),
            3,
            "a_first={a_first}"
        );
        let of_b = World::alongside(&b(), &a(), a_first);
        assert_eq!(
            grow_cost(&of_b, "CB", "cost", &["cost"]),
            5,
            "a_first={a_first}"
        );
    }
}

/// The control: two units binding `M` to one package are one model,
/// so their rewards (named apart, as one model has one reward of a name) and
/// claims meet on that package. A claim of each unit is analyzed with its
/// own unit's reward, in both assignments of the units.
#[trace("FR-480-AC-23")]
#[test]
fn two_units_binding_one_package_are_analyzed_as_one_model() {
    let a = || server("test/alias-a", 3, "costa", "WA", "CA", true);
    let b = || server("test/alias-a", 5, "costb", "WB", "CB", false);
    for a_first in [true, false] {
        let of_a = World::alongside(&a(), &b(), a_first);
        assert_eq!(
            grow_cost(&of_a, "CA", "costa", &["costa", "costb"]),
            3,
            "a_first={a_first}"
        );
        assert_eq!(
            grow_cost(&of_a, "CB", "costb", &["costa", "costb"]),
            5,
            "a_first={a_first}"
        );
    }
}
