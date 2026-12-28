// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof selection of producer-owned occurrences on shared checked nodes.

use filament_contract_model::{CheckedOccurrence, CheckedOccurrenceRole};
use fsl_package_read::proof::{
    Occurrence, ProofJob, ProofSelectionRefusal, ProofSource, ProofTarget,
};
use fsl_package_read::{analysis_view::AnalysisView, BarePackage};
use fsl_proof_ir::rule::RuleKind;
use ix_trace_rs::trace;

use super::{
    emit_checked, emit_model_unit, execution, package_from_text, spine_model_without, Read,
};

#[trace("FSpec-FR-840-AC-6", "FR-940-AC-71")]
#[test]
fn generated_claim_origin_stays_with_its_own_function() {
    let source = format!(
        "{}function First using v(): Boolean pure {{ not false }}\n\
         function Second using v(): Boolean pure {{ not false }}\n",
        spine_model_without(&[]),
    );
    let (_, _, read) = emit_model_unit(&source, None);
    let Read::Verified { admitted, .. } = read else {
        panic!("both original functions must admit in I2: {read:?}");
    };
    let (bounds, storage) = execution();
    let bare = BarePackage::new(&admitted);
    let functions = ["First", "Second"].map(|name| bare.value_function(name).unwrap());
    let originals = functions.each_ref().map(|function| {
        let body = bare
            .value_function_clause(function, &bounds, &storage)
            .expect("original body lookup completes")
            .expect("original checked body");
        let key =
            fsl_package_base::wire_id::try_structural_id_bounded(&body.node, &bounds, &storage)
                .expect("body key");
        let mut claims = body
            .occurrences
            .iter()
            .filter(|site| site.origin().role().as_str() == CheckedOccurrenceRole::Claim.as_wire());
        let site = claims.next().expect("the function's own generated claim");
        assert!(
            claims.next().is_none(),
            "each function borrowed its own claim"
        );
        Occurrence::from_checked(
            &admitted,
            &key,
            &CheckedOccurrence {
                role: CheckedOccurrenceRole::Claim,
                ordinal: site.origin().ordinal(),
            },
        )
        .expect("original occurrence on the shared body")
    });
    assert_eq!(originals[0].node(), originals[1].node());
    assert_ne!(originals[0].site(), originals[1].site());
    let expressions = originals[0]
        .original()
        .occurrences
        .iter()
        .filter(|site| site.role == CheckedOccurrenceRole::Expression)
        .collect::<Vec<_>>();
    assert_eq!(
        expressions.len(),
        2,
        "both source expression sites were admitted"
    );

    for (index, function) in functions.iter().enumerate() {
        let job = ProofJob::for_function(originals[index], function, &bounds, &storage).unwrap();
        assert!(matches!(
            job.source(),
            ProofSource::Function(held) if held.node_id == function.node
        ));
        assert!(matches!(
            job.target(&bounds, &storage).unwrap(),
            ProofTarget::Rule { kind: RuleKind::Function, subject, .. }
                if core::ptr::eq(subject.occurrence().site(), originals[index].site())
        ));
        assert!(matches!(
            ProofJob::for_function(originals[1 - index], function, &bounds, &storage),
            Err(ProofSelectionRefusal::WrongRequirement)
        ));
        for site in &expressions {
            let expression = Occurrence::from_checked(&admitted, originals[index].node(), site)
                .expect("the original package owns this expression occurrence");
            assert!(matches!(
                ProofJob::for_function(expression, function, &bounds, &storage),
                Err(ProofSelectionRefusal::WrongRequirement)
            ));
        }
    }
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn native_invariant_borrows_the_original_effective_operations() {
    use filament_contract_model::{
        CapabilityKind, CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2ReadResult,
    };
    use filament_semantic_value::provenance::OccurrenceKey;

    let (_, source) = package_from_text(
        "object Order {
           total: Int[0, 9];
           operation measure(n: Integer): Integer;
           operation tally(): Integer;
         }
         object Sub extends Order {
           operation measure(m: Integer): Integer redefines Order::measure;
         }
         body B using v on Sub::measure(m) { m }
         body C using v on Order::measure(n) { n }
         invariant J using v on Sub at current { self.total >= 0 }
         invariant Other using v on Sub at current { self.total >= 1 }",
    );
    let emission = emit_checked(&source).unwrap();
    let admitted = match CheckedPackageV2::read(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emission.evidence(),
    ) {
        CheckedPackageV2ReadResult::Admitted(package) => package,
        failure => panic!("native object package admits: {failure:?}"),
    };
    let claim = |name: &str| {
        let clause = source.checked().state_clause(name).unwrap();
        OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
    };
    let original = claim("J");
    let (bounds, storage) = execution();
    let key =
        fsl_package_base::wire_id::try_structural_id_bounded(original.node(), &bounds, &storage)
            .unwrap();
    let site = CheckedOccurrence {
        role: CheckedOccurrenceRole::Claim,
        ordinal: original.origin().ordinal(),
    };
    let occurrence = Occurrence::from_checked(&admitted, &key, &site).unwrap();
    let row = admitted
        .requirement_items()
        .iter()
        .position(|row| {
            row.kind == CapabilityKind::OperationContract
                && row.occurrence == site
                && admitted.structural_key(&row.claim) == admitted.structural_key(occurrence.node())
        })
        .unwrap();
    let job = ProofJob::select(
        &admitted,
        occurrence,
        row,
        CapabilityKind::OperationContract,
        &bounds,
    )
    .unwrap();
    let ProofTarget::NativeInvariant { members, .. } = job
        .target_with_source(Some((&source, &original)), &bounds, &storage)
        .unwrap()
    else {
        panic!("the original source lends an effective operation census")
    };
    assert!(std::ptr::eq(members.initial().site(), occurrence.site()));
    let operations = members.operations();
    let [measure, tally] = operations else {
        panic!("both effective operations are retained")
    };
    assert_eq!([measure.ordinal(), tally.ordinal()], [1, 2]);
    assert_eq!(
        [measure.operation().name(), tally.operation().name()],
        ["measure", "tally"]
    );
    assert_eq!(
        measure
            .declaring()
            .declaration
            .as_ref()
            .unwrap()
            .qualified_name[0]
            .as_ref(),
        "Sub"
    );
    assert_eq!(
        tally
            .declaring()
            .declaration
            .as_ref()
            .unwrap()
            .qualified_name[0]
            .as_ref(),
        "Order"
    );
    assert!(measure.anchor().is_some());
    assert!(matches!(
        job.target_with_source(Some((&source, &claim("Other"))), &bounds, &storage),
        Err(ProofSelectionRefusal::ForeignPackage)
    ));
    assert!(matches!(
        job.target(&bounds, &storage),
        Err(ProofSelectionRefusal::Target)
    ));
}
