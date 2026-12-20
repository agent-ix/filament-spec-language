// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use super::*;
    use fsl_semantics::model::state::ModelState;
    use ix_trace_rs::trace;

    fn incomplete_finding() -> ModelFinding {
        ModelFinding::ProtocolExpressionUndetermined {
            node: "receive".to_owned(),
            evaluation: std::sync::Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
                crate::semantic_incomplete::snapshot(Box::new(
                    filament_semantic_value::incomplete::UnavailableObservation::new(7),
                )),
            ))),
        }
    }

    #[test]
    #[trace("FR-262-AC-14")]
    fn a_kernel_stop_carried_by_a_domain_expansion_stays_a_stop() {
        let kernel = filament_exact::Stop::ValueLimit {
            limit: filament_exact::LimitKind::LiveOccurrences,
            bound: 1,
            needed: filament_exact::Needed::Unrepresentable,
        };
        let failure = expansion_failure(ModelKeyExpansionError::Expansion(
            ExpansionStop::from_stop(kernel.clone()),
        ));
        assert!(matches!(
            failure,
            AdmissionFailure::Stopped(stop) if stop == kernel
        ));
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn repeated_candidate_checks_share_the_request_output_allowance() {
        let (bounds, storage) = crate::test_support::context();
        let owner = std::sync::Mutex::new(OutputAdmission::new(OutputAdmissionLimits {
            work_units: 3,
            output_bytes: 1024,
        }));
        let actual = [incomplete_finding()];
        let recorded = [incomplete_finding()];
        assert!(
            model_findings_equal_for_request(&actual, &recorded, &owner, &bounds, &storage)
                .expect("two original empty-field hooks fit")
        );
        assert_eq!(owner.lock().expect("request owner").work_units(), 2);
        assert!(matches!(
            model_findings_equal_for_request(&actual, &recorded, &owner, &bounds, &storage),
            Err(ModelFindingCompareFailure::SemanticIncomplete(
                fsl_foundation::runtime_value_path::SemanticIncompleteCompareFailure::Admission(
                    fsl_foundation::budget::OutputAdmissionFailure::Work {
                        limit: 3,
                        consumed: 3,
                        requested: 1,
                    },
                ),
            ))
        ));
        assert_eq!(owner.lock().expect("request owner").work_units(), 3);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn trace_and_finding_comparisons_share_the_request_output_allowance() {
        let (bounds, storage) = crate::test_support::context();
        let owner = std::sync::Mutex::new(OutputAdmission::new(OutputAdmissionLimits {
            work_units: 3,
            output_bytes: 1024,
        }));
        let trace = || {
            let initial = crate::simulation::StateKey::from_canonical_bytes(b"{}".to_vec());
            ModelTrace {
                initial_context: TraceInitial::default(),
                trace: Trace {
                    findings: vec![StateFindings {
                        state: initial.clone(),
                        depth: 0,
                        findings: fsl_foundation::NonEmptyVec::new(incomplete_finding(), []),
                    }],
                    initial,
                    steps: Vec::new(),
                    provenance: None,
                },
                effects: Vec::new(),
                attempted: None,
                boundary_partitions: Vec::new(),
            }
        };
        let actual = trace();
        let mut recorded = trace();
        recorded.trace.findings[0].depth = 1;
        assert!(
            !model_traces_equal_for_request(&actual, &recorded, &owner, &bounds, &storage)
                .expect("finding depth differs without projecting a cause")
        );
        assert_eq!(owner.lock().expect("request owner").work_units(), 0);
        recorded.trace.findings[0].depth = 0;
        recorded.initial_context.max_states = Some(7);
        assert!(
            model_traces_equal_for_request(&actual, &recorded, &owner, &bounds, &storage)
                .expect("the recorded payload matches regardless of operational context")
        );
        assert_eq!(owner.lock().expect("request owner").work_units(), 2);
        assert!(matches!(
            model_findings_equal_for_request(
                &actual.trace.findings[0].findings,
                &recorded.trace.findings[0].findings,
                &owner,
                &bounds,
                &storage,
            ),
            Err(ModelFindingCompareFailure::SemanticIncomplete(
                fsl_foundation::runtime_value_path::SemanticIncompleteCompareFailure::Admission(
                    fsl_foundation::budget::OutputAdmissionFailure::Work {
                        limit: 3,
                        consumed: 3,
                        requested: 1,
                    },
                ),
            ))
        ));
        assert_eq!(owner.lock().expect("request owner").work_units(), 3);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn a_poisoned_output_owner_is_a_typed_comparison_stop() {
        let (bounds, storage) = crate::test_support::context();
        let owner = std::sync::Mutex::new(OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10,
            output_bytes: 1024,
        }));
        let panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _guard = owner.lock().expect("request owner starts available");
            panic!("injected prior owner operation panic");
        }));
        assert!(panic.is_err());
        assert!(matches!(
            model_findings_equal_for_request(&[], &[], &owner, &bounds, &storage),
            Err(ModelFindingCompareFailure::OutputOwnerUnavailable)
        ));
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn family_incomplete_mapping_preserves_the_typed_cause_only() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "observation_not_supplied".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        };
        let outcome = ClauseOutcome::FamilyIncomplete(Box::new(cause));
        let mapped = outcome
            .into_family_incomplete(|cause| cause)
            .expect("family cause maps");
        assert_eq!(mapped.code, "unavailable_observation");
        assert_eq!(mapped.occurrence_index, Some(3));
        assert!(ClauseOutcome::NotBoolean
            .into_family_incomplete(|cause| cause)
            .is_none());
        assert!(
            ClauseOutcome::FamilyRefused(CatalogCode::new("refused", "not-admitted"))
                .into_family_incomplete(|cause| cause)
                .is_none(),
            "family refusal remains a distinct outcome"
        );
        assert!(
            ClauseOutcome::KernelStopped(Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested,
            })
            .into_family_incomplete(|cause| cause)
            .is_none(),
            "a kernel stop remains a distinct outcome"
        );
    }

    /// FR-126-AC-26 (TC-521): a clock-range set of 2^40 initial states is
    /// generated on demand, the last holder varying fastest, so pulling three
    /// builds three and never holds the set.
    #[trace("TC-521", "FR-126-AC-26")]
    #[test]
    fn an_exponential_initial_set_is_generated_one_state_at_a_time() {
        use filament_exact::Value;
        let key = |node: &str| DeclarationKey {
            package: "fixture".to_owned(),
            node: node.to_owned(),
        };
        let (population, thing, flag) = (key("things"), key("Thing"), key("flag"));
        let objects = (0..40)
            .map(|index| {
                (
                    std::sync::Arc::<str>::from(format!("o{index:02}")),
                    std::sync::Arc::new(fsl_semantics::model::state::StateObject {
                        type_identity: thing.clone(),
                        fields: BTreeMap::new(),
                    }),
                )
            })
            .collect();
        let base = vec![ModelSimState::anchored(
            ModelState {
                populations: BTreeMap::from([(population.clone(), std::sync::Arc::new(objects))]),
                extents: Vec::new(),
            },
            SelectedAnchor {
                kind: AnchorKind::Initialization,
                name: String::new(),
            },
        )];
        let stages = [InitialStage {
            type_key: thing,
            field: flag.clone(),
            values: domain::Domain::Boolean,
        }];
        #[cfg(feature = "test-support")]
        let generated_initial = std::sync::atomic::AtomicU64::new(0);
        #[cfg(feature = "test-support")]
        let mut states = generated(&base, &stages, &generated_initial);
        #[cfg(not(feature = "test-support"))]
        let mut states = generated(&base, &stages);
        let pulled: Vec<ModelSimState> = crate::simulation::test_route::with_ctx(|ctx| {
            (0..3)
                .map_while(|_| states.next_with(ctx))
                .collect::<Result<_, _>>()
                .expect("no stop")
        });
        #[cfg(feature = "test-support")]
        assert_eq!(
            generated_initial.load(std::sync::atomic::Ordering::Relaxed),
            3
        );
        assert_eq!(pulled.len(), 3);
        let set = |state: &ModelSimState| -> Vec<bool> {
            state.state().populations[&population]
                .values()
                .map(|object| matches!(*object.fields[&flag], Value::Boolean(true)))
                .collect()
        };
        let at = |bits: &[usize]| -> Vec<bool> { (0..40).map(|i| bits.contains(&i)).collect() };
        assert_eq!(set(&pulled[0]), at(&[]));
        assert_eq!(set(&pulled[1]), at(&[39]));
        assert_eq!(set(&pulled[2]), at(&[38]));
    }

    /// Quantity roots become integral before `classify_extent` decides
    /// whether the root is bounded.
    /// Provenance: QSL-2209.
    #[trace("TC-660")]
    #[test]
    fn quantity_root_types_classify_as_integer() {
        use filament_exact::{
            BoundedQuantityType, CarriedQuantityType, Integer, IntegerInterval, QuantityCarrier,
            RoundingMode, StorageBox, UnitId,
        };

        let (bounds, storage) = crate::test_support::context();
        let unit = || UnitId::Declared(crate::test_ids::node_key("metre"));
        let quantity = ValueType::Quantity(unit());
        let bounded = ValueType::BoundedQuantity(
            StorageBox::admitted(
                BoundedQuantityType::construct(unit(), None, None, &bounds, &storage)
                    .expect("empty bounds are admitted"),
                &bounds,
                &storage,
            )
            .expect("a small box"),
        );
        let carried = ValueType::CarriedQuantity(
            StorageBox::admitted(
                CarriedQuantityType::new(
                    unit(),
                    QuantityCarrier::Integer {
                        domain: IntegerInterval::construct(
                            Integer::from(0_i64),
                            Integer::from(10_i64),
                            &bounds,
                            &storage,
                        )
                        .expect("ordered carrier bounds"),
                        rounding: RoundingMode::Exact,
                    },
                ),
                &bounds,
                &storage,
            )
            .expect("a small box"),
        );

        for (kind, root) in [
            ("quantity", quantity),
            ("bounded", bounded),
            ("carried", carried),
        ] {
            assert_eq!(
                root_classification_type(root),
                ValueType::Integer,
                "the {kind} root is classified as Integer",
            );
        }
    }

    /// FR-120 "Post-states": the two stops a model expansion makes carry the
    /// catalog's codes.
    #[trace("TC-472", "FR-120-AC-6")]
    #[test]
    fn the_stop_causes_are_the_catalog_codes() {
        assert_eq!(EXHAUSTED.code(), "resource_exhausted");
        assert_eq!(EXHAUSTED.cause(), "insufficient-next-charge");
        assert_eq!(BROKEN.code(), "runtime_invariant");
        assert_eq!(BROKEN.cause(), "established-invariant-broken");
    }

    /// W75 section 3.3 orders Text partitions before refusal lengths.
    #[trace("TC-2102", "FR-752-AC-7")]
    #[test]
    fn text_boundary_partitions_follow_length_then_content_order() {
        let text_type = filament_exact::TextType::new(0, 2, filament_exact::TextProfile::Nfc)
            .expect("ordered Text bounds");
        let actual = {
            let (bounds, storage) = crate::test_support::context();
            text_boundary_specs(&text_type, &bounds, &storage).expect("the specs fit")
        };
        assert_eq!(
            actual,
            [
                (ModelBoundaryKind::Empty, 0, String::new()),
                (ModelBoundaryKind::Singleton, 1, "\0".to_owned()),
                (ModelBoundaryKind::UpperEndpoint, 2, "\0\0".to_owned()),
                (ModelBoundaryKind::UpperRefusal, 3, "\0\0\0".to_owned()),
                (ModelBoundaryKind::Normalization, 1, "\u{e9}".to_owned(),),
                (
                    ModelBoundaryKind::Normalization,
                    2,
                    "\u{1e0d}\u{307}".to_owned(),
                ),
                (ModelBoundaryKind::Normalization, 1, "\u{ac00}".to_owned(),),
                (ModelBoundaryKind::Normalization, 1, "\u{c5}".to_owned(),),
                (ModelBoundaryKind::Normalization, 1, "\u{fb01}".to_owned(),),
            ]
        );
    }

    /// FR-190-AC-19: witness spellings are retained under each profile,
    /// duplicate equivalence-class representatives are emitted once.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-19")]
    #[test]
    fn text_normalization_partitions_follow_profile_retention() {
        let (bounds, storage) = crate::test_support::context();
        let actual = |profile, max| {
            let text_type =
                filament_exact::TextType::new(0, max, profile).expect("ordered Text bounds");
            text_normalization_specs(&text_type, &bounds, &storage)
                .expect("the specs fit")
                .into_iter()
                .map(|(_, _, text)| text)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            actual(filament_exact::TextProfile::UnicodeScalars, 4),
            [
                "\u{e9}",
                "e\u{301}",
                "d\u{307}\u{323}",
                "d\u{323}\u{307}",
                "\u{ac00}",
                "\u{1100}\u{1161}",
                "\u{212b}",
                "\u{fb01}",
            ]
        );
        assert_eq!(
            actual(filament_exact::TextProfile::BinaryUtf8, 4),
            ["\u{e9}", "e\u{301}", "\u{ac00}", "\u{212b}", "\u{fb01}"]
        );
        assert_eq!(
            actual(filament_exact::TextProfile::Nfc, 4),
            [
                "\u{e9}",
                "\u{1e0d}\u{307}",
                "\u{ac00}",
                "\u{c5}",
                "\u{fb01}",
            ]
        );
        assert_eq!(
            actual(filament_exact::TextProfile::Nfd, 4),
            [
                "e\u{301}",
                "d\u{323}\u{307}",
                "\u{1100}\u{1161}",
                "A\u{30a}",
                "\u{fb01}",
            ]
        );
        assert_eq!(
            actual(filament_exact::TextProfile::Nfkc, 4),
            ["\u{e9}", "\u{1e0d}\u{307}", "\u{ac00}", "\u{c5}", "fi"]
        );
        assert_eq!(
            actual(filament_exact::TextProfile::Nfkd, 4),
            [
                "e\u{301}",
                "d\u{323}\u{307}",
                "\u{1100}\u{1161}",
                "A\u{30a}",
                "fi"
            ]
        );
        assert_eq!(actual(filament_exact::TextProfile::Nfd, 1), ["\u{fb01}"]);
    }
}
