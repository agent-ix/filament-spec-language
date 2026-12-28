// SPDX-License-Identifier: AGPL-3.0-or-later
//! A source union constructor retains the original declared discriminator.

use super::*;
use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};
use fsl_proof_ir::shape::{DeclaredArm, SumDeclaration};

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

fn check_union_constructor(body: &str, captures_payload: bool) {
    let (bounds, storage) = execution();
    let source = format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
union Figure {{ Empty, Circle(Integer), Rect(Integer, Integer) }}
function circle using v(radius: Integer): Figure pure {{ {body} }}
"#
    );
    let compilation = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compilation, None);
    let identities = SourceWitnessSupplier::new(compilation.package().shared_emission())
        .supply(&package, &bounds, &storage)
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
        Occurrence::from_checked(&package, &declared.node_id, declaration_site(declared)).unwrap();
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
    let arms: Vec<_> = fields.iter().map(|fields| DeclaredArm { fields }).collect();
    let types = OriginalTypes {
        identities: &identities,
        nominal: Some((
            &row.type_handle,
            Nominal::Sum(SumDeclaration::Union(declaration), &arms),
        )),
        quantity_scope: None,
    };
    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            package.node_kind(&node.node_id)
                == Some(CheckedNodeKind::Function(FunctionForm::PureFunction))
        })
        .unwrap();
    let original =
        Occurrence::from_checked(&package, &function.node_id, declaration_site(function)).unwrap();
    let selection = MemberOrigin::Function(original);
    let invocation = Invocation::InputsOnly;
    let census = original_reads(
        selection,
        RuleKind::Function,
        original,
        &invocation,
        &bounds,
        &storage,
    )
    .unwrap();
    let binding = census.bindings().next().unwrap();
    let input = package
        .project_exact_type_bounded(binding.target(), &identities, &bounds, &storage)
        .unwrap();
    let condition = census.condition();
    let result = package
        .project_exact_type_bounded(condition.type_subject(), &identities, &bounds, &storage)
        .unwrap();
    let member = OriginalMember {
        occurrence: original,
        selected: selection,
        types: &types,
        rule: RuleKind::Function,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![
            binding.project(input.value_type()).unwrap(),
            ReadSite::project(
                original,
                condition.phase(),
                0,
                condition.path(),
                result.value_type(),
            ),
        ],
        invocation,
    };
    let prepared = prepare_member(&member, &bounds, &storage).unwrap();
    let program = prepared.program();
    let goal = program.goals().next().unwrap();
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
    assert!(matches!(value.payload(), [Value::Integer(radius)] if radius == &Integer::from(7_i64)));
    assert!(goal
        .evaluate(|_, _| Eval::Val(Value::Boolean(false), ()))
        .is_err());
}
