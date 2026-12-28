// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof selection of producer-owned occurrences on shared checked nodes.

use filament_contract_model::{CheckedOccurrence, CheckedOccurrenceRole};
use fsl_package_read::proof::{
    Occurrence, ProofJob, ProofSelectionRefusal, ProofSource, ProofTarget,
};
use fsl_package_read::{analysis_view::AnalysisView, BarePackage};
use fsl_proof_ir::rule::RuleKind;
use ix_trace_rs::trace;

use super::super::{emit_model_unit, execution, spine_model_without, Read};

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
        let value_job =
            ProofJob::for_function_value_validity(originals[index], function, &bounds, &storage)
                .unwrap();
        assert!(matches!(
            value_job.target(&bounds, &storage).unwrap(),
            ProofTarget::Rule { kind: RuleKind::Value, subject, .. }
                if core::ptr::eq(subject.occurrence().site(), originals[index].site())
        ));
        assert!(matches!(
            ProofJob::for_function_value_validity(
                originals[1 - index],
                function,
                &bounds,
                &storage
            ),
            Err(ProofSelectionRefusal::WrongRequirement)
        ));
        let body = bare
            .value_function_clause(function, &bounds, &storage)
            .unwrap()
            .unwrap();
        let alternate = body
            .occurrences
            .iter()
            .find(|site| site.origin().role().as_str() == "declaration")
            .expect("the same function body carries its declaration occurrence");
        let alternate = Occurrence::from_checked(
            &admitted,
            originals[index].node(),
            &CheckedOccurrence {
                role: CheckedOccurrenceRole::Declaration,
                ordinal: alternate.origin().ordinal(),
            },
        )
        .unwrap();
        assert!(ProofJob::for_function(alternate, function, &bounds, &storage).is_ok());
        assert!(matches!(
            ProofJob::for_function_value_validity(alternate, function, &bounds, &storage),
            Err(ProofSelectionRefusal::WrongRequirement)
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
