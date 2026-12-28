// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult, CheckedTerm,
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
        assert!(nodes.iter().any(|node| matches!(
            &node.body,
            CheckedTerm::Application { operation, .. }
                if operation.identity() == Some("filament.op.quantity.add")
        )));
        let wire: serde_json::Value = serde_json::from_slice(emitted.package().bytes()).unwrap();
        let wire_nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
        let application = |identity| {
            wire_nodes
                .iter()
                .filter(move |node| node["body"]["operation"]["identity"] == identity)
        };
        let equality = application("filament.op.quantity.eq")
            .next()
            .expect("emitted quantity equality");
        let conversions: Vec<_> = application("filament.op.quantity.convert").collect();
        assert_eq!(conversions.len(), 2);
        let outer_id = &equality["body"]["arguments"][0]["target"];
        let outer = conversions
            .iter()
            .find(|node| &node["node_id"] == outer_id)
            .unwrap();
        let inner_id = &outer["body"]["arguments"][0]["target"];
        let inner = conversions
            .iter()
            .find(|node| &node["node_id"] == inner_id)
            .unwrap();
        assert_ne!(inner["semantic_type"], outer["semantic_type"]);
        for conversion in conversions {
            assert_eq!(
                conversion["body"]["operation"]["mode"],
                serde_json::json!({"kind": "rounding", "value": "exact"})
            );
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
