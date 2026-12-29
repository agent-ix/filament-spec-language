// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source union construction and selection retain original declared discriminators.

use super::*;
use filament_contract_model::SelectedSourceUnionRow;
use filament_exact::{evaluate_union, Deferred, Outcome};
use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::law::{Law, OperationId};
use fsl_proof_ir::shape::{DeclaredArm, SumDeclaration};
use fsl_proof_ir::term::Cause;

const UNION_SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
union Figure { Empty, Circle(Integer), Rect(Integer, Integer) }
"#;

fn declaration_site(
    node: &filament_contract_model::CheckedSemanticNodeV2,
) -> &filament_contract_model::CheckedOccurrence {
    node.occurrences
        .iter()
        .find(|site| site.role == CheckedOccurrenceRole::Declaration)
        .expect("the original checked declaration site")
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_union_constructor_reifies_the_original_arm_and_payload() {
    check_union_constructor("Figure::Circle(radius)", false);
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_union_constructor_accepts_a_site_free_region_parameter() {
    check_union_constructor("let local = radius in Figure::Circle(local)", true);
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_removal_uses_the_sealed_union_shape() {
    use filament_exact::form_grouped;
    use filament_semantic_value::declaration::TypeEnvironment;

    let (bounds, storage) = execution();
    let source = format!(
        "{UNION_SOURCE}function removeCircle using v(items: Sequence<Figure>[0, 3]): \
         Sequence<Figure>[0, 3] pure {{ removeOne(items, Figure::Circle(7)) }}"
    );
    let compilation = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compilation, None);
    with_union_goal(
        compilation.package(),
        &package,
        &bounds,
        &storage,
        |goal, _, row| {
            let create = |position: usize, payload: Vec<Deferred<'_>>| {
                let arm = &row.members[position];
                evaluate_union(&arm.payload, arm.member.clone(), payload, &bounds, &storage)
                    .completed()
                    .unwrap()
            };
            let empty = create(0, Vec::new());
            let circle = create(
                1,
                vec![Box::new(|_: &filament_exact::Bounds| {
                    Outcome::Completed(Value::Integer(7_i64.into()))
                })],
            );
            let mut values = Some(vec![empty, circle]);
            let after = goal
                .evaluate(|_, site| {
                    let ValueType::Collection(ty) = site.read().domain() else {
                        panic!("the original argument is a checked sequence");
                    };
                    let values = values.take().unwrap();
                    assert!(!matches!(
                        TypeEnvironment::default().admits(
                            ty.element(),
                            &values[1],
                            &bounds,
                            &storage,
                        ),
                        Ok(true)
                    ));
                    let source = form_grouped(ty, values, &bounds, &storage)
                        .completed()
                        .unwrap();
                    Eval::Val(source, ())
                })
                .unwrap();
            let Eval::Val(GoalValue::Defined(Value::Collection(result)), ()) = after else {
                panic!("the original union schema admits its Circle probe");
            };
            assert!(matches!(
                result.elements(),
                [Value::Union(value)] if value.member().identifier() == "Empty"
            ));
        },
    );
}

fn check_union_constructor(body: &str, captures_payload: bool) {
    let (bounds, storage) = execution();
    let source =
        format!("{UNION_SOURCE}function circle using v(radius: Integer): Figure pure {{ {body} }}");
    let compilation = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compilation, None);
    with_union_goal(
        compilation.package(),
        &package,
        &bounds,
        &storage,
        |goal, _, _| {
            let program = goal.program();
            let construct = program
                .blocks()
                .iter()
                .flat_map(|block| block.body())
                .find(|instruction| matches!(instruction.operation(), Op::Construct(_)))
                .unwrap();
            assert_eq!(construct.site() == goal.site(), !captures_payload);
            let [payload] = construct.inputs() else {
                panic!("the original Circle arm has one payload");
            };
            assert_eq!(payload.site().is_none(), captures_payload);
            let [(output, _)] = construct.outputs() else {
                panic!("the constructor produces one union");
            };
            assert_eq!(output.site(), Some(construct.site()));
            assert_eq!(construct.constructor_tag().unwrap().position(), 1);
            let result = goal
                .evaluate(|_, _| Eval::Val(Value::Integer(7_i64.into()), ()))
                .unwrap();
            let Eval::Val(GoalValue::Defined(Value::Union(value)), ()) = result else {
                panic!("the original construction must complete as an admitted union");
            };
            assert_eq!(value.member().identifier(), "Circle");
            assert!(
                matches!(value.payload(), [Value::Integer(radius)] if radius == &Integer::from(7_i64))
            );
            assert!(goal
                .evaluate(|_, _| Eval::Val(Value::Boolean(false), ()))
                .is_err());
        },
    );
}

fn with_union_goal(
    emitted: &fsl_replay::EmittedUnit,
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId, &SelectedSourceUnionRow),
) {
    let identities = SourceWitnessSupplier::new(emitted.shared_emission())
        .supply(package, bounds, storage)
        .unwrap()
        .identities
        .unwrap();
    let row = identities.source_union_rows().next().unwrap();
    let declared = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| package.structural_key(&node.node_id) == Some(&row.structural_node))
        .unwrap();
    let declaration =
        Occurrence::from_checked(package, &declared.node_id, declaration_site(declared)).unwrap();
    let fields: Vec<Vec<_>> = row
        .members
        .iter()
        .map(|member| {
            member
                .payload
                .iter()
                .enumerate()
                .map(|(position, ty)| DeclaredField {
                    identity: FieldInput::Position {
                        declaration,
                        position: position as u32,
                    },
                    ty,
                    presence: Presence::Required,
                })
                .collect()
        })
        .collect();
    let arms: Vec<_> = fields
        .iter()
        .map(|fields| DeclaredArm {
            fields: std::borrow::Cow::Borrowed(fields),
        })
        .collect();
    let probe = removal_probe_type_subject(package);
    let probe_domain = probe.map(|subject| {
        package
            .project_exact_type_bounded(subject, &identities, bounds, storage)
            .expect("the original union probe supplies its checked type")
    });
    let types = OriginalTypes {
        identities: &identities,
        nominal: Some((
            &row.type_handle,
            Nominal::Sum(SumDeclaration::Union(declaration), &arms),
            probe
                .zip(probe_domain.as_ref())
                .map(|(subject, projection)| FixtureTypeLoan {
                    package,
                    subject,
                    domain: projection.value_type(),
                }),
        )),
        quantity_scope: None,
    };
    with_generated_goal(package, types, bounds, storage, |goal, binding| {
        check(goal, binding, row);
    });
}

fn removal_probe_type_subject(
    package: &CheckedPackageV2,
) -> Option<&filament_contract_model::CheckedNodeId> {
    let function = package.resolved_graph().nodes.iter().find(|node| {
        matches!(
            package.node_kind(&node.node_id),
            Some(CheckedNodeKind::Function(_))
        )
    })?;
    let (_, CheckedTerm::Reference { target }) = checked_function_parts(&function.body)? else {
        return None;
    };
    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = package.term(target)?
    else {
        return None;
    };
    if operation.read().ok()?.identity != "filament.op.collection.remove_one" {
        return None;
    }
    let [_, probe] = arguments.as_slice() else {
        panic!("the original removal has a probe")
    };
    match probe {
        CheckedTerm::Reference { target } => {
            let key = package.structural_key(target).expect("admitted probe key");
            let node = package
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| {
                    package
                        .structural_key(&node.node_id)
                        .is_some_and(|candidate| std::ptr::eq(candidate, key))
                })
                .expect("the original selected probe node");
            if package.node_kind(target)
                == Some(CheckedNodeKind::Value(
                    filament_contract_model::ValueForm::UnionValue,
                ))
            {
                Some(&node.semantic_type)
            } else {
                Some(target)
            }
        }
        CheckedTerm::Application { result_type, .. } => Some(result_type),
        _ => panic!("the original probe is a union construction"),
    }
}

#[test]
#[trace("FSpec-FR-840-AC-2", "FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn generated_union_switch_demands_only_the_original_selected_arm() {
    let (bounds, storage) = execution();
    let emitted = emit_switch_fixture(&bounds, &storage);
    let CheckedPackageDispatchResult::AdmittedV2(package) = read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) else {
        panic!("strict read of the authored case application");
    };
    with_union_goal(
        &emitted,
        &package,
        &bounds,
        &storage,
        |goal, binding, row| {
            check_switch(goal, binding, row, &bounds, &storage);
        },
    );
}

fn emit_switch_fixture(
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> fsl_replay::EmittedUnit {
    let source = format!(
        "{UNION_SOURCE}function inspect using v(s: Figure): Integer pure {{
             case s {{ Rect(w, h): w div h; Empty: 0; Circle(r): let radius = r in radius; }}
         }}"
    );
    let identity = SourceIdentity::new("consumer", "union-switch.native");
    let limits = SpineLimits::default();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "union-switch.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        bounds.cancel(),
    )
    .unwrap()
    .into_value();
    let models = spine::select(&parsed, &Default::default(), limits.model, bounds, storage)
        .unwrap()
        .into_value();
    let division = DefinitionRole::IntegerDivisionTruncating.reference();
    let checked = spine::check(
        &parsed,
        UnitCheckOptions {
            check_mode: Some(CheckMode::Kernel),
            integer_division: Some(fsl_replay::admit_integer_division(&[division], None).unwrap()),
            ..UnitCheckOptions::new(
                "union-switch".to_owned(),
                &models,
                &Default::default(),
                limits,
                bounds,
                storage,
            )
        },
    )
    .unwrap()
    .into_value();
    spine::package(&checked, limits.package, bounds.cancel())
        .unwrap()
        .into_value()
}

fn check_switch(
    goal: Goal<'_, '_>,
    binding: &filament_contract_model::CheckedNodeId,
    row: &SelectedSourceUnionRow,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) {
    let program = goal.program();
    let switch = program.blocks()[program.entry().ordinal() as usize]
        .body()
        .iter()
        .find(|instruction| matches!(instruction.operation(), Op::Switch(_)))
        .expect("case lowers to one checked switch");
    let Op::Switch(tags) = switch.operation() else {
        unreachable!();
    };
    let [selector] = switch.inputs() else {
        panic!("case has one selector");
    };
    let Some(Shape::Sum { arms, .. }) = program
        .slot_shape(*selector)
        .and_then(|id| program.shape(id))
    else {
        panic!("the selector has the original union shape");
    };
    assert_eq!(tags.len(), row.members.len());
    let mut division = None;
    for (tag, (block, captures)) in tags.iter().zip(switch.children()) {
        let arm = &arms[tag.position() as usize];
        let original = &row.members[tag.position() as usize];
        assert_eq!(arm.member(), Some(&original.member));
        let child = &program.blocks()[block.ordinal() as usize];
        let payload = &child.params()[captures.len()..];
        assert_eq!(payload.len(), original.payload.len());
        for ((slot, shape), field) in payload.iter().zip(arm.payload()) {
            assert!(slot.site().is_none(), "arm parameters are not input sites");
            assert_eq!(*shape, field.shape());
        }
        if original.member.identifier() == "Rect" {
            division = child.body().iter().find_map(|instruction| {
                let Op::Apply(law) = instruction.operation() else {
                    return None;
                };
                matches!(program.law(*law), Some(Law::Catalog(catalog))
                    if catalog.operation() == OperationId::IntegerDiv)
                .then_some((instruction.site(), *law))
            });
        }
    }
    let (division_site, division_law) = division.expect("the Rect arm owns the reached division");
    let cases: [(&str, &[i64], Option<i64>); 4] = [
        ("Empty", &[], Some(0)),
        ("Circle", &[7], Some(7)),
        ("Rect", &[8, 2], Some(4)),
        ("Rect", &[8, 0], None),
    ];
    for (name, values, expected) in cases {
        let original = row
            .members
            .iter()
            .find(|arm| arm.member.identifier() == name)
            .unwrap();
        let payload = values
            .iter()
            .copied()
            .map(|value| {
                Box::new(move |_: &filament_exact::Bounds| {
                    Outcome::Completed(Value::Integer(Integer::from(value)))
                }) as Deferred<'_>
            })
            .collect();
        let mut input = evaluate_union(
            &original.payload,
            original.member.clone(),
            payload,
            bounds,
            storage,
        )
        .completed();
        assert!(input.is_some(), "the original arm payload admits");
        let answer = goal
            .evaluate(|_, site| {
                assert!(std::ptr::eq(
                    site.read().binding().unwrap().target(),
                    binding
                ));
                Eval::Val(input.take().expect("the selector is read once"), ())
            })
            .unwrap();
        assert!(input.is_none(), "the original selector was reached");
        match expected {
            Some(expected) => assert!(
                matches!(&answer,
                    Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == &Integer::from(expected)
                ),
                "{name} must complete without reading another arm: {answer:?}"
            ),
            None => assert!(
                matches!(&answer, Eval::Undefined(site, Cause::Domain(law))
                    if *site == division_site && *law == division_law
                ),
                "zero must fail at the original Rect division: {answer:?}"
            ),
        }
    }
}
