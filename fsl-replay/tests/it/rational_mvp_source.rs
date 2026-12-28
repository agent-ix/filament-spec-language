// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source admission and native witness evaluation for the IR-258 corpus.

use filament_contract_model::{
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult, CheckedTerm,
};
use filament_eval::FamilyOutcome;
use filament_exact::{Integer, Outcome, Value, ValueType};
use fsl_replay::{
    acquire_checked_closure, ApplicationEnvironment, CompileUnit, DependencyInput, ReplayLimits,
    SourceIdentity, StageLimits,
};
use fsl_replay_base::test_support::{fixture_rational, FixtureContext};
use ix_trace_rs::trace;

const VERIFY: &str = include_str!("../fixtures/rational_mvp/commutative.native");
const MUTANT: &str = include_str!("../fixtures/rational_mvp/wrong_addend.native");
const FUNCTION: &str = "rational_commutative";

#[trace("TC-415", "FR-093-AC-3")]
#[test]
fn rational_commutativity_and_wrong_addend_admit_and_evaluate() {
    assert_eq!(VERIFY.replace("= b + a", "= a + a"), MUTANT);

    for (path, source, expected) in [
        ("commutative.native", VERIFY, true),
        ("wrong_addend.native", MUTANT, false),
    ] {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let acquired = acquire_checked_closure(
            CompileUnit {
                source: SourceIdentity::new("a", "rational-source"),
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
        for identity in ["filament.op.rational.add", "filament.op.rational.eq"] {
            assert!(
                nodes.iter().any(|node| matches!(
                    &node.body,
                    CheckedTerm::Application { operation, .. } if operation.identity() == Some(identity)
                )),
                "{path}: missing {identity}"
            );
        }

        let function = nodes
            .iter()
            .find(|node| {
                node.semantic_form.as_ref() == "pure_function"
                    && node.declaration.as_ref().is_some_and(|declaration| {
                        declaration.qualified_name.len() == 1
                            && declaration.qualified_name[0].as_ref() == FUNCTION
                    })
            })
            .expect("the authored function is emitted");
        let key = acquired
            .context()
            .wire_graph()
            .key(&function.node_id, fixture.bounds(), fixture.storage())
            .expect("the admitted graph retains the function identity");
        let handle = acquired.handle();
        let selection = handle
            .lookup_callable(
                handle.package_name(),
                &key,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the emitted function identity selects its original checked callable");
        let parameters = selection.signature().parameters();
        let [ValueType::Rational(left), ValueType::Rational(right)] = parameters else {
            panic!("{path}: expected two bounded Rational parameters: {parameters:?}");
        };
        for domain in [left, right] {
            assert_eq!(domain.numerator().lower(), &Integer::from(-9_i64));
            assert_eq!(domain.numerator().upper(), &Integer::from(9_i64));
            assert_eq!(domain.denominator().lower(), &Integer::from(1_i64));
            assert_eq!(domain.denominator().upper(), &Integer::from(9_i64));
        }

        let mut registry = handle.registry();
        let environment = ApplicationEnvironment::new(Default::default());
        let arguments = vec![
            Value::Rational(fixture_rational(1, 2)),
            Value::Rational(fixture_rational(1, 3)),
        ];
        let mut route = fsl_eval::context::EvalContext::route_root_with_owner(
            fixture.bounds(),
            fixture.storage().clone(),
        );
        let evaluation = registry
            .begin_call_default(&selection, arguments, &environment, route.exec_mut())
            .expect("the exact witness is admitted")
            .run()
            .expect("the checked function runs on the original witness");
        assert!(
            matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(actual)))
                    if actual == expected
            ),
            "{path}: expected {expected}, got {:?}",
            evaluation.outcome
        );
    }
}
