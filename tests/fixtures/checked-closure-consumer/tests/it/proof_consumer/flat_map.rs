// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_proof_ir::law::{Law, OperationId};

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_flat_map_keeps_original_inner_type_and_visit_order() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function invert using v(rows: Sequence<Sequence<Boolean>[0, 3]>[0, 3]): Sequence<Boolean>[0, 9] pure {
    flatMap(row in rows: map(cell in row: not cell))
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let program = goal.program();
        let entry = &program.blocks()[program.entry().ordinal() as usize];
        let outer = entry
            .body()
            .iter()
            .find(|instruction| {
                let Op::Iterate(_, law) = instruction.operation() else {
                    return false;
                };
                matches!(program.law(*law), Some(Law::Catalog(law)) if law.operation() == OperationId::CollectionFlatMap)
            })
            .expect("the checked outer FlatMap uses the original iteration");
        let [(body, _)] = outer.children() else {
            panic!("FlatMap has one body");
        };
        let [returned] = program.blocks()[body.ordinal() as usize].exit().inputs() else {
            panic!("the inner Map returns one sequence");
        };
        let Some(ValueType::Collection(inner)) = program
            .slot_shape(*returned)
            .and_then(|shape| program.shape_domain(shape))
        else {
            panic!("the body retains its own checked collection type");
        };
        assert_eq!(inner.bound().unwrap().maximum(), 3);

        let inputs: &[(&[&[bool]], &[bool])] = &[
            (&[], &[]),
            (
                &[&[true, false], &[], &[false, false, true]],
                &[false, true, true, true, false],
            ),
        ];
        for (rows, expected) in inputs {
            let actual = goal
                .evaluate(|_, site| {
                    let ValueType::Collection(outer) = site.read().domain() else {
                        panic!("rows must retain the original outer domain");
                    };
                    let ValueType::Collection(inner) = outer.element() else {
                        panic!("rows must retain the original inner sequence domain");
                    };
                    let rows = rows
                        .iter()
                        .map(|row| {
                            let filament_exact::Outcome::Completed(row) = form_collection(
                                inner,
                                row.iter().copied().map(Value::Boolean).collect(),
                                &bounds,
                                &storage,
                            ) else {
                                panic!("an input row belongs to the original domain");
                            };
                            row
                        })
                        .collect();
                    let filament_exact::Outcome::Completed(rows) =
                        form_collection(outer, rows, &bounds, &storage)
                    else {
                        panic!("the input rows belong to the original domain");
                    };
                    Eval::Val(rows, ())
                })
                .unwrap();
            let Eval::Val(GoalValue::Defined(Value::Collection(result)), ()) = actual else {
                panic!("FlatMap must complete with the original result type: {actual:?}");
            };
            assert_eq!(result.collection_type().bound().unwrap().maximum(), 9);
            assert_eq!(result.elements().len(), expected.len());
            assert!(result
                .elements()
                .iter()
                .zip(*expected)
                .all(|(item, expected)| {
                    matches!(item, Value::Boolean(actual) if actual == expected)
                }));
        }
    });
}
