// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use fsl_proof_ir::term::{original_reads, Cause};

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
    let (bounds, storage) = execution();
    let package = compile_division_fixture(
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
    for (input, expected) in [(1i64, Some(1i64)), (-1, Some(-2)), (0, None)] {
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
                    .expect("division fault belongs to an exact selected arm");
                assert_ne!(reached.block(), program.entry());
            }
            (other, expected) => panic!("expected {expected:?}, got {other:?}"),
        }
    }
}
