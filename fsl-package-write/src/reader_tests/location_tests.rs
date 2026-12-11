// SPDX-License-Identifier: AGPL-3.0-or-later

#[cfg(test)]
#[cfg(test)]
mod location_tests {
    use filament_contract_model::CheckedBodyLocationOrigin;
    use filament_exact::{
        Charge, ChargePoint, Integer, IntegerDecimalBudget, Reservation, ReservationDenied,
        ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_package_base::wire_id::WireGraphPreparationError;
    use fsl_package_read::reader_protocol_projection::*;
    use fsl_package_read::{BarePackage, BareSupply};
    use ix_trace_rs::trace;

    struct Caller<'a> {
        owner: &'a DiagnosticBudget,
        stopped: Option<BudgetStop>,
    }
    impl Caller<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            result.map_err(|original| {
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                ReservationDenied
            })
        }
    }
    impl Reservation for Caller<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture request fits")),
            )
        }
    }
    impl IntegerDecimalBudget for Caller<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }

    /// QSL-4361: consecutive body rows share one parent chain, so locating a
    /// body twice as deep allocates about twice as much, not four times.
    #[trace("FR-531-AC-41")]
    #[test]
    fn body_locations_of_a_deeper_chain_allocate_linearly() {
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
            let identities = fsl_package_read::source_read::identity_rows::identity_rows(
                &emission,
                &admitted,
                &mut input_budget,
            )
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
            let mut projection = package.project_function("f").unwrap().expect("body");
            for node in &mut projection.nodes {
                node.location = None;
            }
            let mut result = None;
            let info = allocation_counter::measure(|| {
                result = Some(projection.locate_function_bodies(&admitted));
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
    fn paid_root_walk_keeps_real_captured_body_paths_and_occurrences_at_exact_bounds() {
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
        // Fixture input preparation has its original explicit native join
        // budget. The following component grant measures only the root walk;
        // this is not a claim that whole package preparation is diagnostic-paid.
        let mut input_budget =
            filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
        let identities = fsl_package_read::source_read::identity_rows::identity_rows(
            &emission,
            &admitted,
            &mut input_budget,
        )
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
        let run = |retained, work| {
            let mut projection = package
                .project_function("f")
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
            let cancel = filament_exact::Cancel::new();
            let _counting = cancel.count_charges();
            let budget = DiagnosticBudget::new(
                retained,
                ScalarLimits {
                    integer_bits: 64,
                    decimal_digits: 64,
                    scale_expansion: 64,
                    text_input_bytes: 1_000_000,
                    text_scalars: 1_000_000,
                    normalized_scalars: 1_000_000,
                    unit_edges: 1_000_000,
                    value_occurrences: 1_000_000,
                    work_units: work,
                    result_units: 1_000_000,
                    projection_bytes: 1_000_000,
                },
                &cancel,
            );
            let mut caller = Caller {
                owner: &budget,
                stopped: None,
            };
            let result = projection.locate_under_with(owner, &mut caller);
            if result.is_ok() {
                for (index, location, occurrence) in expected {
                    assert_eq!(projection.nodes[index].location.as_ref(), Some(&location));
                    assert_eq!(
                        projection.nodes[index].occurrence, occurrence,
                        "no new source occurrence is invented"
                    );
                }
            }
            assert_eq!(cancel.charges(), 0);
            (result, budget.usage(), caller.stopped)
        };
        let (result, measured, stopped) = run(1_000_000, 1_000_000);
        result.expect("native captured paths agree");
        assert!(stopped.is_none());
        assert!(measured.retained_bytes > 0);
        assert!(measured.work_units > 0);
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, used, stopped) = run(retained, 1_000_000);
            if retained < measured.retained_bytes {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Limit(original)) = stopped else {
                    panic!("original retained-byte stop");
                };
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                result.expect("the exact bound reproduces original paths/occurrences");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, used, stopped) = run(1_000_000, work);
            if work < measured.work_units {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                result.expect("the exact bound reproduces original paths/occurrences");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
    }
}
