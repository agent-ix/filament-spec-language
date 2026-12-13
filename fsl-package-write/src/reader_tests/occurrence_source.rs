// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use fsl_package_read::occurrence_source::{
        body_source, occurrence_source, BodySourceCoordinate, OccurrenceSourceRefusal,
    };
    use filament_contract_model::{
        CheckedBodyLocationOrigin, CheckedBodyLocationReadError, CheckedKeyOrdinal,
    };
    use std::cmp::Ordering;
    use ix_trace_rs::trace;

    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn repeated_body_occurrences_keep_their_own_regions_and_paths() {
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
        let mut cursor = package.body_locations(function, 100_000).unwrap();
        let mut visits = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            visits.push((view.row.clone(), view.path.to_vec()));
        }
        let consumed = cursor.work_consumed();
        let source_at = |row: &filament_contract_model::CheckedBodySemanticLocation,
                         path: &[CheckedKeyOrdinal],
                         limit| {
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
                limit,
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
        let first = source_at(&repeated[0].0, &repeated[0].1, consumed).unwrap();
        let second = source_at(&repeated[1].0, &repeated[1].1, consumed).unwrap();
        assert_ne!(first.0.occurrence, second.0.occurrence);
        assert_ne!(first.0.region, second.0.region);
        for located in [&first.0, &second.0] {
            let start = usize::try_from(located.region.start()).unwrap();
            let end = usize::try_from(located.region.end()).unwrap();
            assert!(text.get(start..end).unwrap().contains("x + 1"));
        }
        assert_eq!(
            occurrence_source(
                &package,
                &repeated[0].0.application,
                &repeated[0].0.occurrence,
                Some(&second.0.region)
            ),
            Err(OccurrenceSourceRefusal::UnknownRegion)
        );
        let mut unknown = repeated[0].0.occurrence.clone();
        unknown.ordinal = u64::MAX;
        assert_eq!(
            occurrence_source(&package, &repeated[0].0.application, &unknown, None),
            Err(OccurrenceSourceRefusal::UnknownOccurrence)
        );
        assert_eq!(first.0.same_source_order(&second.0), Some(Ordering::Less));
        assert_eq!(first.1, consumed);
        assert!(matches!(
            source_at(&repeated[0].0, &repeated[1].1, consumed),
            Err(OccurrenceSourceRefusal::Body(
                CheckedBodyLocationReadError::MissingRow
            ))
        ));
        assert!(matches!(
            source_at(&repeated[0].0, &repeated[0].1, consumed - 1),
            Err(OccurrenceSourceRefusal::Body(
                CheckedBodyLocationReadError::WorkExhausted { .. }
            ))
        ));
    }
}
