// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_proof_ir::law::{Law, OperationId};

const HEADER: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type Total = Integer;
"#;

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_accumulations_keep_authored_seed_and_formal_order() {
    let (bounds, storage) = execution();
    for (operation, minimum, expression) in [
        (
            OperationId::CollectionFold,
            0,
            "fold<Total>(acc, x in items: acc * 10 + x, identity: 4)",
        ),
        (
            OperationId::CollectionReduce,
            1,
            "reduce<Total>(acc, x in items: acc * 10 + x)",
        ),
    ] {
        let source = format!("{HEADER}function digits using v(items: Sequence<Integer>[{minimum}, 3]): Integer pure {{ {expression} }}");
        let compiled = compile_fixture(&source, None, &bounds, &storage);
        let package = read_fixture(&compiled, None);
        with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
            let program = goal.program();
            let iterate = program.blocks()[program.entry().ordinal() as usize]
                .body()
                .iter()
                .find(|instruction| {
                    let Op::Iterate(_, law) = instruction.operation() else {
                        return false;
                    };
                    matches!(program.law(*law), Some(Law::Catalog(law)) if law.operation() == operation)
                })
                .expect("the original checked accumulation uses Iterate");
            let [(step, captures)] = iterate.children() else {
                panic!("the checked accumulation has one step");
            };
            let formals = &program.blocks()[step.ordinal() as usize].params()[captures.len()..];
            assert_eq!(formals.len(), 2);
            assert!(formals.iter().all(|(slot, _)| slot.site().is_none()));
            assert_eq!(iterate.inputs().len(), if minimum == 0 { 2 } else { 1 });

            let check = |digits: &[i64], expected| {
                let values = digits
                    .iter()
                    .map(|digit| Value::Integer(Integer::from(*digit)))
                    .collect();
                let actual = evaluate(goal, values, &bounds, &storage);
                assert!(
                    matches!(&actual,
                        Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == &Integer::from(expected)
                    ),
                    "unexpected accumulation result: {actual:?}"
                );
            };
            if minimum == 0 {
                check(&[], 4_i64);
                check(&[7], 47);
                check(&[1, 2, 3], 4123);
                check(&[3, 2, 1], 4321);
            } else {
                check(&[7], 7_i64);
                check(&[1, 2, 3], 123);
                check(&[3, 2, 1], 321);
            }
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_accumulations_report_the_first_reached_unavailable_element() {
    use fsl_proof_ir::term::Cause;

    let (bounds, storage) = execution();
    for (minimum, expression) in [
        (0, "fold<Total>(acc, unused in items: acc, identity: 7)"),
        (1, "reduce<Total>(acc, unused in items: acc + 1)"),
    ] {
        let source = format!("{HEADER}function keep using v(items: Sequence<Integer>[{minimum}, 3]): Integer pure {{ {expression} }}");
        let compiled = compile_fixture(&source, None, &bounds, &storage);
        let package = read_fixture(&compiled, None);
        with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
            let value = || Value::Integer(Integer::from(1_i64));
            for (position, values) in [
                (0, vec![Value::UnavailableSequenceOccurrence, value()]),
                (1, vec![value(), Value::UnavailableSequenceOccurrence]),
            ] {
                let actual = evaluate(goal, values, &bounds, &storage);
                assert!(matches!(
                    actual,
                    Eval::Incomplete(_, Cause::UnavailableOccurrence(_, reached)) if reached == position
                ));
            }
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_reduce_skips_the_seed_step_and_retains_the_reached_body_stop() {
    let (bounds, storage) = execution();
    let source = format!("{HEADER}function divide using v(items: Sequence<Integer>[1, 3]): Integer pure {{ reduce<Total>(acc, x in items: acc div x) }}");
    let emitted = emit_typed_value_fixture(
        &source,
        CheckMode::Kernel,
        Some(DefinitionRole::IntegerDivisionTruncating),
        &bounds,
        &storage,
    );
    let CheckedPackageDispatchResult::AdmittedV2(package) = read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) else {
        panic!("strict read of the authored bounded Reduce")
    };
    with_emitted_generated_goal(&emitted, &package, &bounds, &storage, |goal, _| {
        let input = |elements: &[i64]| {
            elements
                .iter()
                .map(|element| Value::Integer(Integer::from(*element)))
                .collect()
        };
        let singleton = evaluate(goal, input(&[0]), &bounds, &storage);
        assert!(
            matches!(singleton, Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == Integer::from(0_i64))
        );
        let stopped = evaluate(goal, input(&[24, 0, 2]), &bounds, &storage);
        assert!(matches!(stopped,
            Eval::Undefined(site, _) | Eval::Refused(site, _) if site != goal.site()
        ));
    });
}

fn evaluate(
    goal: Goal<'_, '_>,
    values: Vec<Value>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Eval<GoalValue, ()> {
    let mut values = Some(values);
    goal.evaluate(|_, site| {
        let ValueType::Collection(domain) = site.read().domain() else {
            panic!("the original input must be a sequence");
        };
        let filament_exact::Outcome::Completed(input) =
            form_collection(domain, values.take().unwrap(), bounds, storage)
        else {
            panic!("the original argument domain must admit the input");
        };
        Eval::Val(input, ())
    })
    .unwrap()
}
