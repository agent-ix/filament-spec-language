// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
pub(super) mod tests {

    use fsl_package_read::equality_file::EqualityWitnessRefusal;
    use ix_trace_rs::trace;

    #[trace("FR-390-AC-67", "FR-226-AC-13")]
    #[test]
    fn equality_precheck_keeps_real_missing_witness_before_node_refusals() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Boolean pure { x = x }\n",
        );
        let emission = crate::emit(
            &checked,
            &crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic emitted equality is admitted: {other:?}"),
        };
        let mut input_budget =
            filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities =
            fsl_package_read::source_read::identity_rows::identity_rows(&emission, &admitted, &mut input_budget)
                .unwrap();
        let package = fsl_package_read::BarePackage::new(&admitted)
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &mut input_budget,
            )
            .unwrap();
        let (_, identities) = package.witness_for_test().unwrap();
        // Existing input preparation is fixture setup, not proof that the
        // separate paid WireIndex/ReaderBuilder constructor is complete.
        let walker = fsl_package_read::reader_protocol_projection::BareWalker::new(
            package.package(),
            identities,
            package.equality_decisions(),
            package.exact_type_projections(),
            package.dependency_views(),
         &bounds, &storage)
        .unwrap();
        let function = package
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.semantic_form.as_ref() == "pure_function")
            .expect("actual authored function");
        assert_eq!(
            walker.index.equality_refusal(&function.node_id),
            Some(EqualityWitnessRefusal::Missing)
        );
    }
}
