// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    CapabilityKind, CheckedOccurrence, CheckedOccurrenceRole, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
};
use fsl_proof_ir::rule::RuleKind;
use fsl_proof_ir::shape::Declarations;
use fsl_proof_ir::term::{
    prepare_member, Bounds as ProofBounds, DiagnosticCode, Invocation, MemberSource,
};
use ix_trace_rs::trace;
use serde_json::Value;

use super::{clause_item, fixture, limits, package_in_domain};
use crate::proof::{
    CheckedProofMember, Occurrence, ProofJob, ProofSelectionRefusal, ProofSource, ProofTarget,
};
use crate::{AnalysisView as _, BarePackage, BareSupply, CheckedPackage};

const CLAUSES: &str = "\
    invariant Safe using v on M::Leaf at current { self.f >= 0 }\n\
    invariant Other using v on M::Leaf at current { self.f >= 1 }\n\
    constraint Limited using v on M::Leaf at current { self.f <= 10 }\n\
    constraint Foreign using v on M::Base at current { self.f <= 10 }\n\
    abstraction A using v {\n\
      type M::Leaf to \"store::Leaf\";\n\
      type M::Base to \"store::Base\" { f to \"f\"; };\n\
      operation M::Base::op to \"store::Base::op\" receiver \"store\" ();\n\
      operation M::Leaf::step to \"store::Leaf::step\" receiver \"store\" ();\n\
    }\n";

fn emit_and_admit(source: &CheckedPackage, domain: &Value) -> Box<CheckedPackageV2> {
    let emission = fsl_package_write::emit(
        source,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 20)),
    )
    .expect("the checked source emits a strict package");
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(
            domain["package"]["identity"].as_str().unwrap().to_owned(),
            serde_json::to_vec(domain).unwrap(),
        )
        .expect("the selected model is available as reader evidence");
    match CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        CheckedPackageV2ReadResult::Admitted(package) => package,
        failure => panic!("the emitted package admits: {failure:?}"),
    }
}

fn occurrence<'a>(
    checked: &'a CheckedPackageV2,
    source: &CheckedPackage,
    name: &str,
) -> Occurrence<'a> {
    let item = clause_item(source, name);
    let node = fsl_package_base::wire_id::structural_id(item.node());
    let site = CheckedOccurrence {
        role: CheckedOccurrenceRole::from_wire(item.origin().role().as_str()).unwrap(),
        ordinal: item.origin().ordinal(),
    };
    Occurrence::from_checked(checked, &node, &site).expect("the package owns the source occurrence")
}

fn requirement_row(checked: &CheckedPackageV2, occurrence: Occurrence<'_>) -> usize {
    let node = checked.structural_key(occurrence.node()).unwrap();
    checked
        .requirement_items()
        .iter()
        .position(|row| {
            row.kind == CapabilityKind::OperationContract
                && &row.occurrence == occurrence.site()
                && checked.structural_key(&row.claim) == Some(node)
        })
        .expect("the invariant's original operation-contract requirement")
}

fn emit_checked(
    source: &CheckedPackage,
    domain: &Value,
) -> (
    std::sync::Arc<fsl_package_base::Emission>,
    CheckedPackageEvidence,
    Box<CheckedPackageV2>,
) {
    let emission = fsl_package_write::emit(
        source,
        &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 20)),
    )
    .expect("the source emits a strict package");
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(
            domain["package"]["identity"].as_str().unwrap().to_owned(),
            serde_json::to_vec(domain).unwrap(),
        )
        .expect("the selected model is available to strict reading");
    let checked = match CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the strict reader admits the package: {failure:?}"),
    };
    (emission, evidence, checked)
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn proof_job_member_source_projects_the_shared_ordered_census() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(
        "predicate Guarded using v(x: Int[0, 9], p: Boolean): Boolean { x >= 0 }\n",
        &domain,
    );
    let (emission, _evidence, checked) = emit_checked(&source, &domain);
    let (bounds, storage) = limits();
    let rows = crate::source_read::identity_rows(&emission, &checked, &bounds, &storage)
        .expect("identity rows join the exact emitted package");
    let reader = BarePackage::new(&checked)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the checked reader retains joined exact types");
    let function = reader
        .value_function("Guarded")
        .expect("selected predicate");
    let original = Occurrence::from_checked(&checked, &function.node, &function.declaration)
        .expect("the package owns the declaration occurrence");
    let job = ProofJob::for_function(original, &function, &bounds, &storage)
        .expect("the original function selects its checked body");
    let target = job
        .target(&bounds, &storage)
        .expect("the selected rule is checked");
    let proof_bounds = ProofBounds::admit(Box::new([]), Box::new([]), 0, None)
        .expect("the predicate has no collection or transition bounds");
    let quantity_scope = reader
        .admitted_unit_world(&bounds, &storage)
        .expect("the original reader admits its unit scope");
    let member = CheckedProofMember::rule(
        &job,
        &target,
        &reader,
        &proof_bounds,
        Invocation::<(), ()>::InputsOnly,
        Some(&quantity_scope),
        &bounds,
        &storage,
    )
    .expect("the adapter projects the shared original census");

    assert_eq!(
        member
            .reads()
            .iter()
            .filter_map(|read| read.binding().map(|binding| binding.position()))
            .collect::<Vec<_>>(),
        [0, 1],
    );
    assert!(member.reads().iter().all(|read| {
        core::ptr::eq(read.occurrence().package(), &*checked)
            && core::ptr::eq(read.occurrence().original(), original.original())
    }));
    assert!(core::ptr::eq(member.bounds(), &proof_bounds));
    assert!(core::ptr::eq(member.execution_scope().unwrap().0, &bounds));
    assert!(core::ptr::eq(
        member.declarations().quantity_scope(&checked).unwrap(),
        &quantity_scope,
    ));
    let prepared = prepare_member(&member, &bounds, &storage)
        .expect("the producer accepts the adapter's ordered census");
    assert!(matches!(
        prepared.program().goals().next().unwrap().kind(),
        fsl_proof_ir::goal::GoalKind::Definedness
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn invariant_proof_members_keep_initialization_then_the_checked_operation_order() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(CLAUSES, &domain);
    let checked = emit_and_admit(&source, &domain);
    let original = occurrence(&checked, &source, "Safe");
    let constraint = occurrence(&checked, &source, "Limited");
    let row = requirement_row(&checked, original);
    let (bounds, storage) = limits();
    let job = ProofJob::select(
        &checked,
        original,
        row,
        CapabilityKind::OperationContract,
        &bounds,
    )
    .expect("the source-backed requirement selects");
    assert!(matches!(
        job.source(),
        ProofSource::Requirement(requirement)
            if core::ptr::eq(requirement, &checked.requirement_items()[row])
    ));
    let ProofTarget::Invariant {
        subject, members, ..
    } = job.target(&bounds, &storage).unwrap()
    else {
        panic!("the original requirement selects the invariant rule");
    };
    assert!(core::ptr::eq(subject.occurrence().site(), original.site()));
    assert_eq!(
        members
            .iter()
            .map(|member| member.kind())
            .collect::<Vec<_>>(),
        [RuleKind::Initial, RuleKind::Preserved, RuleKind::Preserved]
    );
    drop(members);
    let members = job
        .invariant_members(Some(constraint), (&bounds, &storage))
        .expect("complete census");
    let members: Vec<_> = members.iter().collect();

    assert_eq!(
        members
            .iter()
            .map(|member| (member.ordinal(), member.kind()))
            .collect::<Vec<_>>(),
        [
            (0, RuleKind::Initial),
            (1, RuleKind::Preserved),
            (2, RuleKind::Preserved)
        ]
    );
    assert_eq!(
        members
            .iter()
            .filter_map(|member| member.operation().map(|operation| operation.name()))
            .collect::<Vec<_>>(),
        ["op", "step"],
    );
    assert!(members[0].operation().is_none());
    assert!(members[0].constraint().is_none());
    for member in &members {
        assert!(core::ptr::eq(
            member.original().original(),
            original.original()
        ));
        assert!(core::ptr::eq(member.original().site(), original.site()));
    }
    for member in &members[1..] {
        let retained = member
            .constraint()
            .expect("the exact preservation constraint");
        assert!(core::ptr::eq(retained.original(), constraint.original()));
        assert!(core::ptr::eq(retained.site(), constraint.site()));
    }
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn invariant_proof_selection_refuses_substituted_rows_owners_and_constraints() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(CLAUSES, &domain);
    let checked = emit_and_admit(&source, &domain);
    let other_package = emit_and_admit(&source, &domain);
    let original = occurrence(&checked, &source, "Safe");
    let other = occurrence(&checked, &source, "Other");
    let (bounds, storage) = limits();
    let owner = (&bounds, &storage);
    let select = |original, row| {
        ProofJob::select(
            &checked,
            original,
            row,
            CapabilityKind::OperationContract,
            &bounds,
        )
    };
    let row = requirement_row(&checked, original);

    assert!(matches!(
        select(original, requirement_row(&checked, other)),
        Err(ProofSelectionRefusal::WrongRequirement)
    ));
    assert!(matches!(
        select(occurrence(&other_package, &source, "Safe"), row),
        Err(ProofSelectionRefusal::ForeignPackage)
    ));
    for wrong_site in [
        CheckedOccurrence {
            role: CheckedOccurrenceRole::Claim,
            ordinal: original.site().ordinal + 1,
        },
        CheckedOccurrence {
            role: CheckedOccurrenceRole::Anchor,
            ordinal: original.site().ordinal,
        },
    ] {
        if let Some(wrong) = Occurrence::from_checked(&checked, original.node(), &wrong_site) {
            assert!(matches!(
                select(wrong, row),
                Err(ProofSelectionRefusal::WrongRequirement)
            ));
        }
    }

    let job = select(original, row).expect("the original still selects after each refusal");
    assert!(matches!(
        job.invariant_members(Some(other), owner),
        Err(ProofSelectionRefusal::InvariantOperationCensus(
            DiagnosticCode::InvalidProgram
        ))
    ));
    assert!(matches!(
        job.invariant_members(Some(occurrence(&checked, &source, "Foreign")), owner),
        Err(ProofSelectionRefusal::InvariantOperationCensus(
            DiagnosticCode::InvalidProgram
        ))
    ));
    assert!(matches!(
        job.invariant_members(Some(occurrence(&other_package, &source, "Limited")), owner),
        Err(ProofSelectionRefusal::ForeignPackage)
    ));
}
