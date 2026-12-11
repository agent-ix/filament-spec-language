// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod equality_precheck_tests {
    use filament_exact::{IntegerDecimalBudget, Reservation, ReservationDenied, ScalarLimits};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_package_base::wire_id::WireGraphPreparationError;
    use fsl_package_read::equality_file::EqualityWitnessRefusal;
    use fsl_package_read::{BarePackage, BareSupply};
    use ix_trace_rs::trace;

    struct Caller<'a> {
        owner: &'a fsl_foundation::budget::DiagnosticBudget,
        stopped: Option<fsl_foundation::budget::BudgetStop>,
    }
    impl Caller<'_> {
        fn admit(
            &mut self,
            result: Result<(), fsl_foundation::budget::BudgetStop>,
        ) -> Result<(), filament_exact::ReservationDenied> {
            result.map_err(|original| {
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                filament_exact::ReservationDenied
            })
        }
    }
    impl filament_exact::Reservation for Caller<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture request fits")),
            )
        }
    }
    impl filament_exact::IntegerDecimalBudget for Caller<'_> {
        fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
            self.admit(
                self.owner.charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(filament_exact::Integer::from(units)),
                ),
            )
        }
    }

    #[trace("FR-390-AC-67", "FR-226-AC-13")]
    #[test]
    fn paid_equality_precheck_keeps_real_missing_witness_before_node_refusals() {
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
        let (_, identities) = package.witness_for_test().unwrap();
        // Existing input preparation is fixture setup, not proof that the
        // separate paid WireIndex/ReaderBuilder constructor is complete.
        let walker = fsl_package_read::reader_protocol_projection::BareWalker::new(
            package.package(),
            identities,
            package.equality_decisions(),
            package.exact_type_projections(),
            package.dependency_views(),
        )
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
        let run = |retained, work| {
            let cancel = filament_exact::Cancel::new();
            let _counting = cancel.count_charges();
            let owner = DiagnosticBudget::new(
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
                owner: &owner,
                stopped: None,
            };
            let result = walker
                .index
                .equality_refusal_with(&function.node_id, &mut caller);
            assert_eq!(cancel.charges(), 0);
            (result, owner.usage(), caller.stopped)
        };
        let (result, measured, stopped) = run(1_000_000, 1_000_000);
        assert_eq!(result.unwrap(), Some(EqualityWitnessRefusal::Missing));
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
                    panic!("original retention stop");
                };
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                assert_eq!(result.unwrap(), Some(EqualityWitnessRefusal::Missing));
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
                    panic!("original work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                assert_eq!(result.unwrap(), Some(EqualityWitnessRefusal::Missing));
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
    }
}
