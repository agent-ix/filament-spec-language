// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
};
use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, Quantity, Value, ValueType};
use fsl_replay::{
    acquire_checked_closure, ApplicationEnvironment, CompileUnit, DependencyInput, ReplayLimits,
    SourceIdentity, StageLimits,
};
use fsl_replay_base::test_support::{fixture_rational, FixtureContext};
use ix_trace_rs::trace;

#[trace("TC-415", "FR-093-AC-3", "FR-093-AC-31")]
#[test]
fn authored_quantity_conversion_distinguishes_the_wrong_addend() {
    let verify = include_str!("../fixtures/quantity_mvp/round_trip.native");
    let mutant = include_str!("../fixtures/quantity_mvp/wrong_addend.native");
    assert_eq!(verify.replace("= a + b", "= a + a"), mutant);

    for (path, source, expected) in [
        ("round_trip.native", verify, true),
        ("wrong_addend.native", mutant, false),
    ] {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let acquired = acquire_checked_closure(
            CompileUnit {
                source: SourceIdentity::new("a", "quantity-source"),
                package_name: "fixture".to_owned(),
                path,
                bytes: source.as_bytes(),
            },
            &Default::default(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
            &exec,
        )
        .unwrap_or_else(|error| panic!("{path}: source admission failed: {error:?}"));
        let emitted = acquired.package();
        let read = CheckedPackageV2::read(
            emitted.package().bytes(),
            CheckedPackageReadLimits::bounded(),
            emitted.evidence(),
        );
        let CheckedPackageV2ReadResult::Admitted(package) = read else {
            panic!("{path}: strict IR admission failed: {read:?}");
        };
        let nodes = &package.resolved_graph().nodes;
        // Read the resolved graph because the wire's operand indices are local to each row.
        let graph = serde_json::to_value(package.resolved_graph()).unwrap();
        let graph_nodes = graph["nodes"].as_array().unwrap();
        let application = |identity| {
            graph_nodes
                .iter()
                .filter(move |node| node["body"]["operation"]["identity"] == identity)
        };
        let referenced = |term: &serde_json::Value| {
            graph_nodes
                .iter()
                .find(|node| node["node_id"] == term["target"])
                .expect("reference into the admitted graph")
        };
        let unit = |name| {
            graph_nodes
                .iter()
                .find(|node| {
                    node["semantic_form"] == "unit"
                        && node["declaration"]["qualified_name"][0] == name
                })
                .expect("source unit in the admitted graph")
        };
        let equality = application("filament.op.quantity.eq")
            .next()
            .expect("emitted quantity equality");
        let conversions: Vec<_> = application("filament.op.quantity.convert").collect();
        assert_eq!(conversions.len(), 2);
        let outer = referenced(&equality["body"]["arguments"][0]);
        let inner = referenced(&outer["body"]["arguments"][0]);
        assert_eq!(outer["semantic_type"], unit("m")["node_id"]);
        assert_eq!(inner["semantic_type"], unit("km")["node_id"]);
        for conversion in [outer, inner] {
            assert!(conversions.contains(&conversion));
            assert_eq!(
                conversion["body"]["operation"]["mode"],
                serde_json::json!({"kind": "rounding", "value": "exact"})
            );
        }
        let left_add = referenced(&inner["body"]["arguments"][0]);
        let right_add = referenced(&equality["body"]["arguments"][1]);
        for (add, right_name) in [
            (left_add, "b"),
            (right_add, if expected { "b" } else { "a" }),
        ] {
            assert_eq!(
                add["body"]["operation"]["identity"],
                "filament.op.quantity.add"
            );
            for (index, name) in ["a", right_name].into_iter().enumerate() {
                let parameter = referenced(&add["body"]["arguments"][index]);
                assert_eq!(parameter["semantic_form"], "parameter");
                assert_eq!(parameter["body"]["members"][0]["value"]["value"], name);
            }
        }

        let function = nodes
            .iter()
            .find(|node| {
                node.semantic_form.as_ref() == "pure_function"
                    && node.declaration.as_ref().is_some_and(|declaration| {
                        declaration.qualified_name.len() == 1
                            && declaration.qualified_name[0].as_ref() == "quantity_round_trip"
                    })
            })
            .expect("the authored function is present in the emitted graph");
        let key = acquired
            .context()
            .wire_graph()
            .key(&function.node_id, fixture.bounds(), fixture.storage())
            .unwrap();
        let handle = acquired.handle();
        let callable = handle
            .lookup_callable(
                handle.package_name(),
                &key,
                fixture.bounds(),
                fixture.storage(),
            )
            .unwrap();
        let [ValueType::Quantity(left), ValueType::Quantity(right)] =
            callable.signature().parameters()
        else {
            panic!("{path}: expected two declared unit parameters");
        };
        assert_eq!(left, right);

        let environment = ApplicationEnvironment::new(Default::default());
        let arguments = vec![
            Value::Quantity(Quantity::new(fixture_rational(1, 1), left.clone())),
            Value::Quantity(Quantity::new(fixture_rational(2, 1), right.clone())),
        ];
        let mut route = fsl_eval::context::EvalContext::route_root_with_owner(
            fixture.bounds(),
            fixture.storage().clone(),
        );
        let evaluation = handle
            .registry()
            .begin_call_default(&callable, arguments, &environment, route.exec_mut())
            .expect("the exact inputs in the declared unit are admitted")
            .run()
            .expect("the checked function runs");
        assert!(
            matches!(evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual))) if actual == expected),
            "{path}: expected {expected}, got {:?}",
            evaluation.outcome
        );
    }
}
