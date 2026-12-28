// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-backed controls for protocol locations reached by selected calls.

use super::*;

#[trace("FR-531-AC-85", "FR-531-AC-86", "FSpec-FR-322-AC-686")]
#[test]
fn prepared_protocol_targets_follow_both_visits_of_the_checked_imported_callee() {
    use filament_contract_model::CheckedOccurrence;
    use fsl_package_read::proof::{Occurrence, ProofJob, ProtocolTarget, ProtocolVisit};
    use fsl_package_read::{analysis_view::AnalysisView, BarePackage};

    let documents = [state_machine_document("example/refinement-abstract")];
    let dependency_source = format!(
        "{COMPLETE_V1_HEADER}profile p = \"filament.protocol.finite-global/v1\";\n\
         model M = \"example/refinement-abstract\";\n\
         protocol Twice using p over (input: M::Widget) on origin {{\n\
         role w on M::Widget; run sequence Main {{ }}\n\
         finish Done as (d: Boolean) {{ true }}; }}\n\
         function twice using v(): Boolean pure {{ (protocol Twice) and (protocol Twice) }}\n"
    );
    let root_source = format!(
        "{COMPLETE_V1_HEADER}import \"test/protocol-dependency\" as lib;\n\
         function middle using v(): Boolean pure {{ lib::twice() }}\n\
         function invoke using v(): Boolean pure {{ middle() and middle() }}\n"
    );
    let ProtocolDependency {
        library,
        package,
        importer,
        ..
    } = import_protocol_dependency(&dependency_source, &documents, &root_source, &[]);
    let linked = crate::link_with(
        importer
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap(),
        vec![crate::Import {
            identity: library,
            package,
        }],
        crate::EmitLimits::fixture(),
    )
    .unwrap();
    let emission = emit_checked(&linked).unwrap();
    let models = super::super::model_input(documents.iter().map(Vec::as_slice)).unwrap();
    let read_original = || {
        let mut evidence = super::super::read_evidence(&emission);
        for (identity, document) in models.iter() {
            evidence
                .insert_domain_package_document(identity.as_str(), document.to_json_bytes())
                .unwrap();
        }
        crate::supply_closure(
            &linked,
            &models,
            crate::V2ReadLimits::fixture(),
            crate::EmitLimits::fixture(),
            &mut evidence,
            &filament_exact::Cancel::new(),
        )
        .unwrap();
        let root = fsl_semantics::library::LibraryName::new(emission.package().name()).unwrap();
        let read = crate::read::read_v2(
            emission.package().bytes(),
            root,
            crate::V2ReadLimits::fixture(),
            &evidence,
        );
        let Read::Verified { admitted, .. } = read else {
            panic!("the original checked import must admit: {read:?}");
        };
        admitted
    };
    let original = read_original();
    let independent = read_original();
    let (bounds, storage) = execution();
    fn targets_for<'a>(
        package: &'a filament_contract_model::CheckedPackageV2,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> fsl_foundation::eval_storage::LeasedVec<ProtocolTarget<'a>> {
        let bare = BarePackage::new(package);
        let function = bare.value_function("invoke").unwrap();
        let body = bare
            .value_function_clause(&function, bounds, storage)
            .unwrap()
            .unwrap();
        let key = fsl_package_base::wire_id::try_structural_id_bounded(&body.node, bounds, storage)
            .unwrap();
        let site = body
            .occurrences
            .iter()
            .find(|site| site.origin().role().as_str() == "claim")
            .unwrap()
            .origin();
        let original = Occurrence::from_checked(
            package,
            &key,
            &CheckedOccurrence {
                role: filament_contract_model::CheckedOccurrenceRole::Claim,
                ordinal: site.ordinal(),
            },
        )
        .unwrap();
        ProofJob::for_function(original, &function, bounds, storage)
            .unwrap()
            .protocol_targets(bounds, storage)
            .unwrap()
    }
    let targets = targets_for(&original, &bounds, &storage);
    let [first, second, other_path, other_path_second] = targets.as_slice() else {
        panic!("both callee visits are reached through each original caller path");
    };
    let dependency = original.direct_dependencies().next().unwrap();
    for (rank, target) in targets.as_slice().iter().enumerate() {
        assert!(std::ptr::eq(target.carrier().package(), dependency));
        let ProtocolVisit::Body {
            function,
            term_ordinal,
        } = target.visit()
        else {
            panic!("expected the exact callee body");
        };
        assert_eq!(
            function
                .declaration
                .as_ref()
                .unwrap()
                .qualified_name
                .last()
                .unwrap()
                .as_ref(),
            "twice"
        );
        assert_eq!(term_ordinal as usize, rank % 2);
        assert_eq!(target.calls().len(), 2);
        assert!(std::ptr::eq(
            target.caller().unwrap().occurrence().package(),
            original.as_ref()
        ));
        assert_eq!(
            target
                .target()
                .declaration
                .as_ref()
                .unwrap()
                .qualified_name
                .first()
                .unwrap()
                .as_ref(),
            "Twice"
        );
    }
    assert_eq!(first.carrier().node(), second.carrier().node());
    assert_ne!(first.carrier().site(), second.carrier().site());
    assert!(!first.same_visit(second));
    assert_eq!(first.carrier().site(), other_path.carrier().site());
    assert_eq!(second.carrier().site(), other_path_second.carrier().site());
    assert_eq!(
        first.caller().unwrap().occurrence().site(),
        other_path.caller().unwrap().occurrence().site()
    );
    assert_ne!(
        first.calls()[0].occurrence().site(),
        other_path.calls()[0].occurrence().site()
    );
    assert!(!first.same_visit(other_path));
    assert!(!second.same_visit(other_path_second));
    let other_targets = targets_for(&independent, &bounds, &storage);
    let other = &other_targets.as_slice()[0];
    assert_eq!(first.carrier().node(), other.carrier().node());
    assert_eq!(first.target().node_id, other.target().node_id);
    assert!(!first.same_visit(other));
}
