// SPDX-License-Identifier: AGPL-3.0-or-later

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    /// QSL-4361: consecutive body rows share one parent chain, so locating a
    /// body twice as deep allocates about twice as much, not four times.
    #[trace("FR-531-AC-41")]
    #[test]
    fn body_locations_of_a_deeper_chain_allocate_linearly() {
        let (bounds, storage) = crate::emit::tests::execution();
        let allocations = |depth: usize| {
            let source = format!(
                "function f using v(x: Integer): Integer pure {{ x{} }}\n",
                " + 1".repeat(depth)
            );
            let (_, checked) = crate::emit::tests::package_from_text(&source);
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
                filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => {
                    package
                }
                other => panic!("emitted function is admitted: {other:?}"),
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
            let mut projection = package.project_function("f", &bounds, &storage).unwrap().expect("body");
            for node in &mut projection.nodes {
                node.location = None;
            }
            let mut result = None;
            let info = allocation_counter::measure(|| {
                result = Some(projection.locate_function_bodies(&admitted, &bounds, &storage));
            });
            result.expect("measured").expect("the captured rows locate");
            // A left-nested chain: the checker's paths are the root and each
            // first operand below it.
            let mut paths: Vec<_> = projection
                .nodes
                .iter()
                .filter(|node| node.term.is_some())
                .map(|node| node.location.as_ref().expect("located term").path())
                .collect();
            paths.sort();
            let expected: Vec<_> = (0..depth).map(|steps| vec![0; steps]).collect();
            assert_eq!(paths, expected);
            info.count_total
        };
        let (shallow, deep) = (allocations(100), allocations(200));
        assert!(
            deep < 3 * shallow,
            "{shallow} allocations at depth 100, {deep} at depth 200"
        );
    }

    #[trace("FR-940-AC-39", "FR-226-AC-13")]
    #[test]
    fn root_walk_keeps_captured_body_paths_and_refuses_without_storage_or_on_cancellation() {
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { (x + 1) * (x - 2) }\n",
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
            other => panic!("authentic emitted function is admitted: {other:?}"),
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
        // The projection runs under its own funded context; only the root walk
        // takes the caller budget under test.
        let (project_bounds, project_storage) = crate::emit::tests::execution();
        let run = |bounds: &filament_exact::Bounds, storage: &filament_exact::StorageBudget| {
            let mut projection = package
                .project_function("f", &project_bounds, &project_storage)
                .unwrap()
                .expect("actual native function body");
            let selected = projection
                .selected_function()
                .expect("actual selected function");
            let owner = selected
                .body_location
                .expect("native captured root")
                .origin
                .clone();
            // These locations/occurrences were obtained by the original IR
            // body-location cursor, independently of this root-location walk.
            let expected: Vec<_> = projection
                .nodes
                .iter()
                .enumerate()
                .filter(|(_, node)| node.term.is_some())
                .map(|(index, node)| {
                    (
                        index,
                        node.location.clone().expect("native application location"),
                        node.occurrence.clone(),
                    )
                })
                .collect();
            assert_eq!(expected.len(), 3);
            let mut captured_paths: Vec<_> = expected
                .iter()
                .map(|(_, location, _)| location.path())
                .collect();
            captured_paths.sort();
            assert_eq!(captured_paths, [vec![], vec![0], vec![1]]);
            for node in &mut projection.nodes {
                node.location = None;
            }
            let caller = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
            let result = projection.locate_under_with(owner, &caller);
            if result.is_ok() {
                for (index, location, occurrence) in expected {
                    assert_eq!(projection.nodes[index].location.as_ref(), Some(&location));
                    assert_eq!(
                        projection.nodes[index].occurrence, occurrence,
                        "no new source occurrence is invented"
                    );
                }
            }
            result
        };
        let (bounds, storage) = crate::emit::tests::execution();
        run(&bounds, &storage).expect("native captured paths agree");
        let none = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        assert!(run(&bounds, &none).is_err());
        assert_eq!(none.live(), 0);
        bounds.cancel().cancel(filament_exact::CancelCause::Requested);
        assert!(run(&bounds, &storage).is_err());
    }
}
