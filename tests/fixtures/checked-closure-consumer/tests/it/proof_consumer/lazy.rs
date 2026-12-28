// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_proof_ir::law::{Law, OperationId};
use fsl_proof_ir::term::{original_reads, Cause, CoverRole};

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn generated_false_value_reaches_its_definedness_assertion() {
    let (bounds, storage) = execution();
    let compiled = compile_fixture(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function completed using v(input: Boolean): Boolean pure {
  if input then false else false
}
"#,
        None,
        &bounds,
        &storage,
    );
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let entry = &goal.program().blocks()[goal.block().ordinal() as usize];
        let pair = entry
            .body()
            .windows(2)
            .find(|pair| {
                matches!(pair[0].operation(), Op::Cover(CoverRole::AssertionReached(id))
                if *id == goal.evidence().goal())
            })
            .expect("the original assertion has its own reachability cover");
        assert!(matches!(pair[1].operation(), Op::Assert(id) if *id == goal.evidence().goal()));
        assert_eq!(pair[0].inputs(), &[goal.condition()]);
        for input in [false, true] {
            assert!(matches!(
                goal.evaluate(|_, site| {
                    assert_eq!(site.read().domain(), &ValueType::Boolean);
                    Eval::Val(Value::Boolean(input), ())
                })
                .unwrap(),
                Eval::Val(GoalValue::Defined(Value::Boolean(false)), ())
            ));
        }
    });
    with_emitted_function_goal(
        compiled.package(),
        &package,
        RuleKind::Value,
        &bounds,
        &storage,
        |goal, _| {
            for input in [false, true] {
                assert!(matches!(
                    goal.evaluate(|_, _| Eval::Val(Value::Boolean(input), ()))
                        .unwrap(),
                    Eval::Val(GoalValue::Truth(false), ())
                ));
            }
        },
    );
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn generated_conditional_demands_only_the_selected_checked_arm() {
    let source = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function choose using v(input: Integer): Integer pure {
  if input > 0 or -7 div (input * (input - 1)) > 0 then input else -2
}
"#;
    check_control(
        source,
        &[(1, Some(1)), (-1, Some(-2)), (0, None)],
        true,
        assert_lazy_regions,
    );
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn generated_let_evaluates_its_original_initializer_before_demanding_body() {
    let source = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function choose using v(input: Integer): Integer pure {
  let local = -7 div input in if local > 0 then local else -2
}
"#;
    check_control(
        source,
        &[(-3, Some(2)), (3, Some(-2)), (0, None)],
        false,
        |program| {
            let goal = program.goals().next().unwrap();
            let root = &program.blocks()[program.entry().ordinal() as usize];
            let application = root
                .body()
                .iter()
                .find(|instruction| instruction.site() == goal.site() && matches!(
                    instruction.operation(),
                    Op::Apply(id) if matches!(
                        program.law(*id), Some(Law::Catalog(law)) if law.operation() == OperationId::ControlLet
                    )
                ))
                .expect("strict checked let application");
            let [initializer] = application.inputs() else {
                panic!("the original initializer precedes the body region");
            };
            let [CheckedTerm::Binding {
                binder: Some(_), ..
            }, _] = application.checked_operands().unwrap()
            else {
                panic!("original scoped binder and body");
            };
            let [(scope, captures)] = application.children() else {
                panic!("one checked body region");
            };
            assert_eq!(captures.last(), Some(initializer));
            let body = &program.blocks()[scope.ordinal() as usize];
            let (local, _) = body.params().last().unwrap();
            assert_ne!(local, initializer);
            assert!(local.site().is_none());
            let branch = body
                .body()
                .iter()
                .find(|instruction| matches!(instruction.operation(), Op::Branch))
                .unwrap();
            assert!(branch
                .children()
                .iter()
                .all(|(_, args)| args.last() == Some(local)));
        },
    );
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn generated_shadowing_preserves_the_parameter_after_the_inner_region() {
    let source = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function nested using v(input: Integer): Integer pure {
    let local = input + 3 in
        (if input > 0 then (let input = local + 4 in input * input) else local) + input + 3
}
"#;
    check_control(
        source,
        &[(2, Some(86)), (-1, Some(4)), (0, Some(6))],
        true,
        |program| {
            let bindings: Vec<_> = program
                .blocks()
                .iter()
                .flat_map(|block| block.body())
                .filter_map(|instruction| {
                    let Op::Apply(law) = instruction.operation() else {
                        return None;
                    };
                    let Some(Law::Catalog(law)) = program.law(*law) else {
                        return None;
                    };
                    if law.operation() != OperationId::ControlLet {
                        return None;
                    }
                    let [CheckedTerm::Binding {
                        binder: Some(binder),
                        ..
                    }, _] = instruction.checked_operands().unwrap()
                    else {
                        panic!("the original let retains its exact binder");
                    };
                    let [(scope, captures)] = instruction.children() else {
                        panic!("the checked binder has one lexical region");
                    };
                    let local = program.blocks()[scope.ordinal() as usize]
                        .params()
                        .last()
                        .unwrap()
                        .0;
                    assert!(local.site().is_none());
                    assert_ne!(captures.last(), Some(&local));
                    Some((binder, local))
                })
                .collect();
            let [(outer, outer_local), (inner, inner_local)] = bindings.as_slice() else {
                panic!("both original enclosing and shadowed locals are retained");
            };
            assert!(!std::ptr::eq(*outer, *inner));
            assert_ne!(outer_local, inner_local);
        },
    );
}

fn check_control(
    source: &str,
    cases: &[(i64, Option<i64>)],
    fault_in_child: bool,
    inspect: impl FnOnce(&Program<'_>),
) {
    let (bounds, storage) = execution();
    let package = compile_typed_value_fixture(
        source,
        CheckMode::Kernel,
        Some(DefinitionRole::IntegerDivisionTruncating),
        &bounds,
        &storage,
    );
    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(_))
            )
        })
        .unwrap();
    let declaration = function
        .occurrences
        .iter()
        .find(|site| site.role == CheckedOccurrenceRole::Declaration)
        .unwrap();
    let original = Occurrence::from_checked(&package, &function.node_id, declaration).unwrap();
    let selected = MemberOrigin::Function(original);
    let invocation = Invocation::InputsOnly;
    let census = original_reads(
        selected,
        RuleKind::Function,
        original,
        &invocation,
        &bounds,
        &storage,
    )
    .unwrap();
    let binding = census.bindings().next().unwrap();
    let original_condition = census.condition();
    let integer = ValueType::Integer;
    let identities = SelectedExactIdentities::default();
    let types = OriginalTypes {
        identities: &identities,
        nominal: None,
        quantity_scope: None,
    };
    let member = OriginalMember {
        occurrence: original,
        selected,
        types: &types,
        rule: RuleKind::Function,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![
            binding.project(&integer).unwrap(),
            ReadSite::project(
                original,
                original_condition.phase(),
                0,
                original_condition.path(),
                &integer,
            ),
        ],
        invocation,
    };
    let prepared = prepare_member(&member, &bounds, &storage).unwrap();
    let program = prepared.program();
    let goal = program.goals().next().unwrap();
    inspect(program);
    for &(input, expected) in cases {
        let mut reads = 0;
        let result = goal
            .evaluate(|_, site| {
                reads += 1;
                let read = site.read().binding().expect("original checked input");
                assert!(std::ptr::eq(read.target(), binding.target()));
                Eval::Val(Value::Integer(Integer::from(input)), ())
            })
            .unwrap();
        assert_eq!(reads, 1);
        match (result, expected) {
            (Eval::Val(GoalValue::Defined(Value::Integer(result)), ()), Some(expected)) => {
                assert_eq!(result, Integer::from(expected));
            }
            (Eval::Undefined(site, Cause::Domain(law)), None) => {
                let reached = program
                    .site_instructions()
                    .find(|instruction| {
                        instruction.id() == site
                            && matches!(instruction.operation(), Op::Apply(id) if *id == law)
                    })
                    .expect("division fault belongs to the reached original law");
                assert_eq!(reached.block() != program.entry(), fault_in_child);
            }
            (other, expected) => panic!("expected {expected:?}, got {other:?}"),
        }
    }
}

fn assert_lazy_regions(program: &Program<'_>) {
    let goal = program.goals().next().unwrap();
    let branches: Vec<_> = program
        .blocks()
        .iter()
        .flat_map(|block| block.body())
        .filter(|instruction| matches!(instruction.operation(), Op::Branch))
        .collect();
    assert_eq!(branches.len(), 2);
    assert!(branches.iter().all(|branch| {
        branch.inputs().len() == 1
            && branch.children().len() == 2
            && branch.checked_application().is_some()
    }));
    let mut decisive = program
        .site_instructions()
        .filter_map(|site| Some((site, site.synthesized_control()?)));
    let (generated, law) = decisive.next().expect("or's generated decisive value");
    assert!(decisive.next().is_none());
    assert!(matches!(generated.operation(), Op::Const(_)));
    assert!(generated.checked_application().is_none());
    let original = OperationId::from_identity(law.read().unwrap().identity);
    assert_eq!(original, Some(OperationId::BooleanOr));
    assert!(branches.iter().any(|branch| branch
        .checked_application()
        .is_some_and(|checked| std::ptr::eq(checked, law))));
    let outer = branches
        .iter()
        .find(|branch| branch.site() == goal.site())
        .unwrap();
    let [(left, arguments), (_, _)] = outer.children() else {
        panic!("both original arms");
    };
    let [entry] = arguments.as_ref() else {
        panic!("one original binding");
    };
    let [(left_capture, _)] = program.blocks()[left.ordinal() as usize].params() else {
        panic!("one regional argument");
    };
    let entry_site = entry.site().expect("original read site");
    program
        .representation(
            entry_site,
            Box::new([*entry]),
            RepresentationValidity::ExactDomain,
        )
        .expect("the original entry slot can represent its read");
    assert!(
        program
            .representation(
                entry_site,
                Box::new([*left_capture]),
                RepresentationValidity::ExactDomain
            )
            .is_err(),
        "the left capture cannot claim the original read on the right path"
    );
}
