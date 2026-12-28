// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_contract_model::CheckedFrameModification;
use fsl_proof_ir::law::{Law, OperationId};

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn linked_result_supplies_a_nested_checked_application() {
    let source = SOURCE
        .replace("result means Boolean;", "result means Boolean effects ();")
        .replace("{ result }", "{ not result }");
    let (bounds, storage) = execution();
    let compilation = compile_fixture(&source, Some(DOMAIN), &bounds, &storage);
    let package = read_fixture(&compilation, Some(DOMAIN));
    let (requirement, occurrence) = package
        .requirement_items()
        .iter()
        .find_map(|row| {
            let occurrence = Occurrence::from_checked(&package, &row.claim, &row.occurrence)?;
            (row.occurrence.role == CheckedOccurrenceRole::Claim
                && matches!(row.record, Some(RequirementRecord::OperationContract(_))))
            .then_some((row, occurrence))
        })
        .expect("the authored nested postcondition");
    let frame = package
        .resolved_graph()
        .nodes
        .iter()
        .find_map(|node| match &node.body {
            CheckedTerm::AbstractionRelation { frames, .. } => frames.first(),
            _ => None,
        })
        .expect("original admitted binding");
    let item = ["contract_subject".to_owned(), "label".to_owned()];
    let snapshot = SNAPSHOT;
    let abi: Abi = contract_subject::label;
    let invocation = Invocation::Call(
        &snapshot,
        Resolved::project(&item, &item[..1], &[], &abi, frame, [0; 32], [0; 32]),
    );
    let selected = MemberOrigin::Requirement(requirement);
    let census = original_reads(
        selected,
        RuleKind::Postcondition,
        occurrence,
        &invocation,
        &bounds,
        &storage,
    )
    .unwrap();
    let condition = census.condition();
    let loan = census
        .call_result()
        .expect("result owned by the checked call");
    assert!(!std::ptr::eq(loan.path(), condition.path()));
    let identities = SelectedExactIdentities::default();
    let types = OriginalTypes {
        identities: &identities,
        nominal: None,
        quantity_scope: None,
        type_environment: None,
    };
    let domain = ValueType::Boolean;
    let member = OriginalMember {
        occurrence,
        rule: RuleKind::Postcondition,
        selected,
        types: &types,
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: vec![ReadSite::project(
            occurrence,
            condition.phase(),
            0,
            condition.path(),
            &domain,
        )],
        invocation,
    };
    let prepared = prepare_member(&member, &bounds, &storage).unwrap();
    let program = prepared.program();
    let goal = program.goals().next().unwrap();
    let [call, not, assertion] = program.blocks()[program.entry().ordinal() as usize].body() else {
        panic!("call, authored negation and assertion");
    };
    assert!(matches!(call.operation(), Op::Call(_)));
    let action = program.site_entry(call.site()).unwrap().call().unwrap();
    assert!(action
        .authored_effects()
        .is_some_and(|effects| effects.is_empty()));
    let Some(CheckedTerm::Frame { modifies, .. }) = action.frame() else {
        panic!("the original checked operation frame");
    };
    assert!(modifies.iter().any(|grant| matches!(
        grant, CheckedFrameModification::Field { name, .. } if name.as_ref() == "versionNumber"
    )));
    let [(result, _)] = call.outputs() else {
        panic!("the checked operation result");
    };
    assert!(matches!(
        not.operation(),
        Op::Apply(law) if matches!(
            program.law(*law), Some(Law::Catalog(law)) if law.operation() == OperationId::BooleanNot
        )
    ));
    assert_eq!(not.inputs(), &[*result]);
    assert_eq!(assertion.inputs(), &[goal.condition()]);
    assert_ne!(goal.condition(), *result);
    assert_eq!(program.reads().len(), 0);
}
