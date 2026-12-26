// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use filament_contract_model::{
        CheckedBodyLocationOrigin, CheckedBodyLocationReadError, CheckedKeyOrdinal,
    };
    use fsl_package_read::occurrence_source::{
        body_source, occurrence_source, BodySourceCoordinate, OccurrenceSourceRefusal,
        UseSourceRefusal,
    };
    use ix_trace_rs::trace;
    use std::cmp::Ordering;

    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn repeated_body_occurrences_keep_their_own_regions_and_paths() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (text, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { (x + 1) * (x + 1) }\n",
        );
        let emission = crate::emit::emit(
            &checked,
            &crate::EmitRequest::new(crate::EmitLimits::new(1 << 20)),
        )
        .unwrap();
        let package = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic repeated body must read: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let mut cursor = package
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut visits = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            visits.push((view.row.clone(), view.path.to_vec()));
        }
        let source_at = |row: &filament_contract_model::CheckedBodySemanticLocation,
                         path: &[CheckedKeyOrdinal],
                         owner: &filament_exact::StorageBudget| {
            body_source(
                &package,
                BodySourceCoordinate {
                    function,
                    application: &row.application,
                    occurrence: &row.occurrence,
                    term_ordinal: row.term_ordinal,
                    path,
                },
                None,
                &bounds,
                owner,
            )
        };
        let repeated: Vec<_> = visits
            .iter()
            .filter(|(row, _)| {
                visits
                    .iter()
                    .filter(|(other, _)| other.application == row.application)
                    .count()
                    == 2
            })
            .collect();
        assert_eq!(
            repeated.len(),
            2,
            "both visits to the coalesced addition are captured"
        );
        let first = source_at(&repeated[0].0, &repeated[0].1, &storage).unwrap();
        let second = source_at(&repeated[1].0, &repeated[1].1, &storage).unwrap();
        assert_ne!(first.occurrence, second.occurrence);
        assert_ne!(first.region, second.region);
        for located in [&first, &second] {
            let start = usize::try_from(located.region.start()).unwrap();
            let end = usize::try_from(located.region.end()).unwrap();
            assert!(text.get(start..end).unwrap().contains("x + 1"));
        }
        assert_eq!(
            occurrence_source(
                &package,
                &repeated[0].0.application,
                &repeated[0].0.occurrence,
                Some(&second.region),
                &bounds,
                &storage
            ),
            Err(OccurrenceSourceRefusal::UnknownRegion)
        );
        let mut unknown = repeated[0].0.occurrence.clone();
        unknown.ordinal = u64::MAX;
        assert_eq!(
            occurrence_source(
                &package,
                &repeated[0].0.application,
                &unknown,
                None,
                &bounds,
                &storage
            ),
            Err(OccurrenceSourceRefusal::UnknownOccurrence)
        );
        assert_eq!(first.same_source_order(&second), Some(Ordering::Less));
        assert!(matches!(
            source_at(&repeated[0].0, &repeated[1].1, &storage),
            Err(UseSourceRefusal::Source(OccurrenceSourceRefusal::Body(
                CheckedBodyLocationReadError::MissingRow
            )))
        ));
        let none = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        assert!(matches!(
            source_at(&repeated[0].0, &repeated[0].1, &none),
            Err(UseSourceRefusal::Native(error)) if error.stop().is_some()
        ));
    }
}
