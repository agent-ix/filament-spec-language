// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    CapabilityKind, CheckedOccurrence, CheckedOccurrenceRole, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
};
use filament_exact::{Bounds, StorageBudget};
use fsl_proof_ir::rule::RuleKind;
use fsl_proof_ir::term::{
    prepare_member, Bounds as ProofBounds, DiagnosticCode, Invocation, MemberOrigin, MemberSource,
    ProofRefusal, ReadSite,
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

fn function_body_occurrence<'a>(
    checked: &'a CheckedPackageV2,
    bare: &BarePackage<'a>,
    function: &crate::ValueFunction,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Occurrence<'a> {
    let body = bare
        .value_function_clause(function, bounds, storage)
        .expect("function body projection is within bounds")
        .expect("the function has an admitted body");
    let node = checked
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            bare.node_key(&node.node_id, bounds, storage)
                .expect("the checked node key is within bounds")
                .as_ref()
                == Some(&body.node)
        })
        .expect("the projected body belongs to the checked graph");
    for occurrence in &body.occurrences {
        let role = CheckedOccurrenceRole::from_wire(occurrence.origin().role().as_str())
            .expect("the projected body role is admitted");
        if !matches!(
            role,
            CheckedOccurrenceRole::Claim | CheckedOccurrenceRole::Declaration
        ) {
            continue;
        }
        let site = CheckedOccurrence {
            role,
            ordinal: occurrence.origin().ordinal(),
        };
        if let Some(original) = Occurrence::from_checked(checked, &node.node_id, &site) {
            return original;
        }
    }
    panic!("the projected body retains an original occurrence")
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn checked_no_call_member_uses_ordered_original_reads_and_rejects_mutations() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(
        "predicate Guarded using v(x: Int[0, 9], p: Boolean): Boolean { p }\n",
        &domain,
    );
    let (emission, _evidence, checked) = emit_checked(&source, &domain);
    let (bounds, storage) = limits();
    let rows = crate::source_read::identity_rows(&emission, &checked, &bounds, &storage)
        .expect("identity rows join the exact emitted package");
    let bare = BarePackage::new(&checked)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the checked reader retains joined exact types");
    let function = bare
        .value_function("Guarded")
        .expect("the original predicate is selectable");
    let original = function_body_occurrence(&checked, &bare, &function, &bounds, &storage);
    let job = ProofJob::for_function(original, &function, &bounds, &storage)
        .expect("the function body owns the selected proof occurrence");
    let target = job
        .target(&bounds, &storage)
        .expect("the selected function target is checked");
    let proof_bounds = ProofBounds::admit(Box::new([]), Box::new([]), 0, None)
        .expect("the scalar predicate has no collection or transition bounds");
    let member =
        CheckedProofMember::no_call_rule(&job, &target, &bare, &proof_bounds, &bounds, &storage)
            .expect("the reader projects the original scalar rule");

    let bindings = member
        .reads()
        .iter()
        .filter_map(|read| read.binding().map(|binding| binding.position()))
        .collect::<Vec<_>>();
    assert_eq!(
        bindings,
        [0, 1],
        "parameters retain checked declaration order"
    );
    assert!(member.reads().iter().all(|read| {
        core::ptr::eq(read.occurrence().package(), &*checked)
            && core::ptr::eq(read.occurrence().original(), original.original())
    }));
    assert!(core::ptr::eq(member.bounds(), &proof_bounds));
    assert!(member.reads().last().is_some_and(|condition| {
        condition.binding().is_none() && core::ptr::eq(condition.path(), &original.original().body)
    }));
    let prepared = prepare_member(&member, &bounds, &storage)
        .expect("the producer admits the reader-owned ordered census");
    assert!(matches!(
        prepared
            .program()
            .goals()
            .next()
            .expect("one mandatory goal")
            .kind(),
        fsl_proof_ir::goal::GoalKind::Definedness
    ));
    let prepared_reads = prepared
        .program()
        .reads()
        .map(|site| site.read())
        .collect::<Vec<_>>();
    assert_eq!(prepared_reads.len(), member.reads().len());
    assert!(prepared_reads
        .iter()
        .zip(member.reads())
        .all(|(left, right)| {
            core::ptr::eq(left.path(), right.path())
                && core::ptr::eq(left.domain(), right.domain())
                && core::ptr::eq(left.occurrence().original(), original.original())
        }));

    let reordered = ReadOverride {
        original: &member,
        reads: member.reads().iter().rev().copied().collect(),
    };
    assert!(prepare_member(&reordered, &bounds, &storage).is_err());
    let omitted = ReadOverride {
        original: &member,
        reads: member.reads().iter().skip(1).copied().collect(),
    };
    assert!(prepare_member(&omitted, &bounds, &storage).is_err());
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn checked_no_call_member_refuses_a_bare_reader_for_another_package_owner() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(
        "predicate Guarded using v(x: Int[0, 9], p: Boolean): Boolean { if p then x >= 0 else x <= 9 }\n",
        &domain,
    );
    let (emission, evidence, checked) = emit_checked(&source, &domain);
    let foreign_checked = match CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    ) {
        CheckedPackageV2ReadResult::Admitted(checked) => checked,
        failure => panic!("the second strict read admits: {failure:?}"),
    };
    let (bounds, storage) = limits();
    let rows = crate::source_read::identity_rows(&emission, &checked, &bounds, &storage)
        .expect("identity rows join the original package");
    let foreign_bare = BarePackage::new(&foreign_checked)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the same checked bytes have a separate owner");
    let bare = BarePackage::new(&checked)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the original reader is admitted");
    let function = bare.value_function("Guarded").unwrap();
    let original = function_body_occurrence(&checked, &bare, &function, &bounds, &storage);
    let job = ProofJob::for_function(original, &function, &bounds, &storage).unwrap();
    let target = job.target(&bounds, &storage).unwrap();
    let proof_bounds = ProofBounds::admit(Box::new([]), Box::new([]), 0, None).unwrap();

    assert!(matches!(
        CheckedProofMember::no_call_rule(
            &job,
            &target,
            &foreign_bare,
            &proof_bounds,
            &bounds,
            &storage,
        ),
        Err(ProofRefusal::Admission(diagnostic))
            if diagnostic.code() == DiagnosticCode::ForeignOwner
    ));
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn checked_value_validity_member_preserves_requirement_owner_and_truth_goal() {
    let domain = fixture::lineage_document();
    let source = package_in_domain(
        "predicate Guarded using v(x: Int[0, 9], p: Boolean): Boolean { if p then x >= 0 else x <= 9 }\n",
        &domain,
    );
    let (emission, _evidence, checked) = emit_checked(&source, &domain);
    let (bounds, storage) = limits();
    let rows = crate::source_read::identity_rows(&emission, &checked, &bounds, &storage)
        .expect("identity rows join the exact emitted package");
    let bare = BarePackage::new(&checked)
        .with_supply(
            BareSupply {
                identities: &rows,
                equality: None,
            },
            &bounds,
            &storage,
        )
        .expect("the checked reader retains joined exact types");
    let row = checked
        .requirement_items()
        .iter()
        .position(|row| row.kind == CapabilityKind::ValueValidity)
        .expect("the predicate has a generated scalar validity item");
    let selected = &checked.requirement_items()[row];
    let original = Occurrence::from_checked(&checked, &selected.claim, &selected.occurrence)
        .expect("the package retains the generated requirement occurrence");
    let job = ProofJob::select(
        &checked,
        original,
        row,
        CapabilityKind::ValueValidity,
        &bounds,
    )
    .expect("the value validity requirement selects its original row");
    let target = job
        .target(&bounds, &storage)
        .expect("the selected row resolves to a checked value rule");
    assert!(matches!(
        target,
        ProofTarget::Rule {
            kind: RuleKind::Value,
            call: None,
            ..
        }
    ));
    assert!(matches!(
        job.source(),
        ProofSource::Requirement(requirement) if core::ptr::eq(requirement, selected)
    ));
    let proof_bounds = ProofBounds::admit(Box::new([]), Box::new([]), 0, None).unwrap();
    let member =
        CheckedProofMember::no_call_rule(&job, &target, &bare, &proof_bounds, &bounds, &storage)
            .expect("the reader projects the original scalar validity read");
    assert!(
        matches!(member.selection(), Some(MemberOrigin::Requirement(row)) if core::ptr::eq(row, selected))
    );
    let prepared = prepare_member(&member, &bounds, &storage)
        .expect("the shared producer prepares the value-validity goal");
    assert!(matches!(
        prepared
            .program()
            .goals()
            .next()
            .expect("one mandatory goal")
            .kind(),
        fsl_proof_ir::goal::GoalKind::Truth
    ));
}

struct ReadOverride<'member, 'job> {
    original: &'member CheckedProofMember<'job>,
    reads: Vec<ReadSite<'job>>,
}

impl<'job> MemberSource<'job, (), ()> for ReadOverride<'_, 'job> {
    type Declarations = crate::proof::CheckedDeclarations<'job>;

    fn original(&self) -> Occurrence<'job> {
        self.original.original()
    }

    fn selection(&self) -> Option<fsl_proof_ir::term::MemberOrigin<'job>> {
        self.original.selection()
    }

    fn declarations(&self) -> &Self::Declarations {
        self.original.declarations()
    }

    fn execution_scope(&self) -> Option<(&'job Bounds, &'job StorageBudget)> {
        self.original.execution_scope()
    }

    fn kind(&self) -> RuleKind {
        self.original.kind()
    }

    fn bounds(&self) -> &fsl_proof_ir::term::Bounds {
        self.original.bounds()
    }

    fn reads(&self) -> &[ReadSite<'job>] {
        &self.reads
    }

    fn invocation(&self) -> &Invocation<'job, (), ()> {
        self.original.invocation()
    }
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
