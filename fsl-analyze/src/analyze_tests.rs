// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {

    use filament_exact::CancelCause;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::descriptor_from_manifest;
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-226-AC-6", "FR-226-AC-16")]
    #[test]
    fn retained_model_record_charge_is_unchanged() {
        assert_eq!(model_record_charge::<ModelTransition>(), 928);
        assert_eq!(model_record_charge::<ProtocolTransition>(), 928);
    }

    fn output_admission(limits: AnalyzeLimits) -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: limits.subject.emit.output_bytes,
            },
        )
    }

    #[trace("FR-621-AC-11")]
    #[test]
    fn ordinary_sparse_reordered_records_resolve_each_detail_once() {
        let cancel = filament_exact::Cancel::new();
        let route_root = AnalyzeLimits::published(DeadlineSupply::Unbounded).route_root(&cancel);
        let exec = route_root.exec();
        let indices = [5001, 7, 83].map(RequestIndex::new);
        let mut records: Vec<_> = indices
            .into_iter()
            .map(|index| {
                AnalyzeRecord::of(
                    index,
                    terminal(TerminalRecord::proved(index, BackendId::new("ordinary"), 1)),
                )
            })
            .collect();
        let mut details: Vec<_> = records.iter_mut().map(ItemDetail::of).collect();
        details.rotate_left(1);
        let details: std::collections::BTreeMap<_, _> = details
            .iter()
            .map(|detail| (detail.request_index, detail))
            .collect();
        let (mut records, counterexamples) = split_records_over(records, None, &exec);
        let mut looked_up = Vec::new();
        let mut owner = output_admission(AnalyzeLimits::published(DeadlineSupply::Unbounded));
        let document = analyze_document_routed_with_conformance(
            RoutedRecordViews {
                records: &mut records,
                counterexamples: &counterexamples,
                routes: &Default::default(),
            },
            Default::default(),
            &Default::default(),
            &Default::default(),
            |index| {
                looked_up.push(index);
                details.get(&index).copied()
            },
            &exec,
            &mut owner,
        )
        .unwrap();
        assert_eq!(
            looked_up, indices,
            "one indexed association supplies both diagnostic and stage facts"
        );
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(wire["last_stage"], "S6c");
        assert_eq!(
            wire["items"]
                .as_array()
                .unwrap()
                .iter()
                .map(|item| item["request_index"].as_u64().unwrap())
                .collect::<Vec<_>>(),
            vec![5001, 7, 83]
        );
        for item in wire["items"].as_array().unwrap() {
            assert!(item.get("replay").is_none() && item.get("counterexample").is_none());
        }
    }

    /// FR-226 pre-admits one terminal item before native diagnostics; the
    /// real document writer must reuse both success and the original refusal.
    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn precomputed_protocol_outcome_is_admitted_once_by_the_real_document_writer() {
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
        use fsl_replay::OutcomeItem;

        let cancel = filament_exact::Cancel::new();
        let route_root = AnalyzeLimits::published(DeadlineSupply::Unbounded).route_root(&cancel);
        let exec = route_root.exec();
        let index = RequestIndex::new(0);
        let proved_terminal = || TerminalRecord::proved(index, BackendId::new("native"), 1);
        let mut probe = OutputAdmission::new(OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        });
        let _item = OutcomeItem::from_terminal_using(&mut proved_terminal(), &mut probe)
            .expect("the probe owner admits the real terminal item");
        let (work_units, output_bytes) = (probe.work_units(), probe.output_bytes());

        let mut exact = OutputAdmission::new(OutputAdmissionLimits {
            work_units,
            output_bytes,
        });
        let item = OutcomeItem::from_terminal_using(&mut proved_terminal(), &mut exact)
            .expect("the exact owner admits once before diagnostics");
        let mut record = AnalyzeRecord::of(index, terminal(proved_terminal()));
        record.precomputed_outcome = Some(Ok(item));
        let (mut records, counterexamples, _, mut precomputed) =
            split_records_over_retaining_with_precomputed(vec![record], None, &exec);
        let document = analyze_document_routed_with_precomputed(
            RoutedRecordViews {
                records: &mut records,
                counterexamples: &counterexamples,
                routes: &Default::default(),
            },
            &mut precomputed,
            Default::default(),
            &Default::default(),
            &Default::default(),
            |_| None,
            &exec,
            &mut exact,
        )
        .expect("the canonical writer reuses the single admitted item");
        assert_eq!(exact.work_units(), work_units);
        assert_eq!(exact.output_bytes(), output_bytes);
        assert_eq!(document.items().len(), 1);

        for limits in [
            OutputAdmissionLimits {
                work_units,
                output_bytes: output_bytes.saturating_sub(1),
            },
            OutputAdmissionLimits {
                work_units: 0,
                output_bytes,
            },
        ] {
            let mut refused_owner = OutputAdmission::new(limits);
            let refusal =
                OutcomeItem::from_terminal_using(&mut proved_terminal(), &mut refused_owner)
                    .expect_err("the first native admission refusal is retained");
            assert!(matches!(
                refusal,
                fsl_replay::CauseCodecError::OutputAdmission(
                    OutputAdmissionFailure::OutputBytes { .. }
                        | OutputAdmissionFailure::Work { .. }
                )
            ));
            let refusal = OutcomeItemError::CauseProjection(refusal);
            let refusal_debug = format!("{refusal:?}");
            let mut record = AnalyzeRecord::of(index, terminal(proved_terminal()));
            record.precomputed_outcome = Some(Err(refusal));
            let (mut records, counterexamples, _, mut precomputed) =
                split_records_over_retaining_with_precomputed(vec![record], None, &exec);
            let returned = analyze_document_routed_with_precomputed(
                RoutedRecordViews {
                    records: &mut records,
                    counterexamples: &counterexamples,
                    routes: &Default::default(),
                },
                &mut precomputed,
                Default::default(),
                &Default::default(),
                &Default::default(),
                |_| None,
                &exec,
                &mut refused_owner,
            )
            .expect_err("the document returns the original first refusal");
            assert!(matches!(
                returned,
                OutcomeItemError::CauseProjection(fsl_replay::CauseCodecError::OutputAdmission(
                    OutputAdmissionFailure::OutputBytes { .. }
                        | OutputAdmissionFailure::Work { .. }
                ))
            ));
            assert_eq!(format!("{returned:?}"), refusal_debug);
        }
    }

    /// FR-620 preflight selects the node-less model-subject route even when
    /// its checked model-root occurrence is unavailable; replay reports that
    /// missing root at the model-subject boundary.
    #[trace("FR-507-AC-1", "FR-627-AC-4")]
    #[trace("FR-620-AC-17", "FR-620-AC-22")]
    #[test]
    fn missing_model_subject_root_does_not_require_function_documents() {
        let checked = crate::native_allocation_location_fixture::checked(
            "function marker using v(): Boolean pure { true }",
        );
        let packages = checked.packages;
        let package = fsl_package::CheckedPackage::link(checked.graph);
        let mut model = fsl_eval::simulation::model::ModelCheckInput::source(&package);
        model.model_selections = &[];

        let snapshots = fsl_semantics::model::observation::DocumentProvision::default();
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
        };
        let protocol = request::ProtocolBinding {
            protocol: "P".to_owned(),
            over: None,
            roles: Vec::new(),
            quire_assignments: Vec::new(),
            capacities: Vec::new(),
            memory: Vec::new(),
            effective: Vec::new(),
        };
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let claim = match filament_semantic_value::provenance::OccurrenceKey::declaration(
            package
                .checker_record()
                .function_identity("marker")
                .expect("fixture function identity"),
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(claim) => claim,
            Err(stop) => std::panic::panic_any(stop),
        };
        let mut temporal = request::TemporalItem::default();
        temporal.item_kind = fsl_route::request::ItemKind::RaceFreedom;
        temporal.protocol = Some(protocol.clone());
        let item = request::ClaimItem {
            request_index: fsl_foundation::RequestIndex::new(0),
            claim,
            kind: filament_checked::model::capability::Capability::TemporalSatisfaction,
            extent: fsl_route::request::ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            backend: None,
            candidates: Vec::new(),
            options: request::ItemOptions::default(),
            form: Some(request::ItemForm::Temporal(temporal)),
        };

        assert!(matches!(
            protocol_item::model_subject_replay_route(
                &model,
                &binding,
                fsl_route::request::ItemKind::RaceFreedom,
                Some(&protocol),
                &exec,
            ),
            Ok(Some(None))
        ));
        assert!(!claim_requires_function_invocation(
            &model,
            &binding,
            &item,
            claim_item_family(&package, &item),
        ));
        let finite_replay = request::ClaimItem {
            kind: Capability::FiniteReplay,
            form: None,
            ..item
        };
        assert!(!claim_requires_function_invocation(
            &model,
            &binding,
            &finite_replay,
            Some(filament_checked::model::capability::DeclarationFamily::TemporalTrace),
        ));
        assert!(claim_requires_function_invocation(
            &model,
            &binding,
            &finite_replay,
            Some(filament_checked::model::capability::DeclarationFamily::Protocol),
        ));
    }

    #[trace("FR-255-AC-49", "FSpec-FR-461-AC-16")]
    #[test]
    #[trace("FR-128-AC-20")]
    fn replay_document_copies_preserve_bytes_and_the_cumulative_admitted_prefix() {
        use fsl_foundation::budget::{
            OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits,
        };
        let documents = [
            b"a\0b".as_slice(),
            b"\xff\x01".as_slice(),
            b"last".as_slice(),
        ];
        let first = std::mem::size_of::<Vec<u8>>() + 3;
        let second = std::mem::size_of::<Vec<u8>>() + 2;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 7,
            output_bytes: (first + second) as u64,
        });
        let copied = copy_replay_documents(documents[..2].iter().copied(), &mut owner)
            .expect("exact initialized storage and copy work admit");
        assert_eq!(copied.len(), 2);
        for (actual, original) in copied.iter().zip(&documents[..2]) {
            assert_eq!(actual.as_slice(), *original);
        }
        assert_ne!(copied[0].as_ptr(), documents[0].as_ptr());
        assert_eq!(owner.work_units(), 7);
        assert_eq!(owner.output_bytes(), (first + second) as u64);
        let repeated = copy_replay_documents([b"".as_slice()], &mut owner)
            .expect_err("the same request owner is already spent");
        assert!(matches!(
            repeated,
            fsl_replay::ReplayRefusal::OutputAdmission(OutputAdmissionFailure::Work {
                limit: 7,
                consumed: 7,
                requested: 1
            })
        ));
        assert_eq!(owner.output_bytes(), (first + second) as u64);
        let mut prefix_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 100,
            output_bytes: first as u64,
        });
        let visited = std::cell::Cell::new(0);
        let error = copy_replay_documents(
            documents.iter().map(|bytes| {
                visited.set(visited.get() + 1);
                *bytes
            }),
            &mut prefix_owner,
        )
        .expect_err("the second document exceeds the exact admitted prefix");
        assert!(
            matches!(error, fsl_replay::ReplayRefusal::OutputAdmission(OutputAdmissionFailure::OutputBytes { limit, consumed, requested }) if limit == first as u64 && consumed == first as u64 && requested == second as u64)
        );
        assert_eq!(visited.get(), 2);
        assert_eq!(
            (prefix_owner.work_units(), prefix_owner.output_bytes()),
            (7, first as u64)
        );
        assert_eq!(
            documents,
            [
                b"a\0b".as_slice(),
                b"\xff\x01".as_slice(),
                b"last".as_slice()
            ]
        );
    }

    #[test]
    fn zone_certificate_replay_carries_only_its_caller_certificate_bounds() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Milliseconds(1));
        for (setting, bound) in [
            (Setting::CertificateCheckMaxCertificateEdges, 11),
            (Setting::CertificateCheckMaxCertificateBytes, 12),
            (Setting::ZoneCheckMaxCheckWork, 13),
        ] {
            assert!(limits.engines.set(setting, bound));
        }

        let without_certificate = limits.replay_stage_limits_with_zone_certificate(false);
        let with_certificate = limits.replay_stage_limits_with_zone_certificate(true);
        for setting in [
            Setting::CertificateCheckMaxCertificateEdges,
            Setting::CertificateCheckMaxCertificateBytes,
            Setting::ZoneCheckMaxCheckWork,
        ] {
            assert!(!without_certificate.contains_key(setting.name()));
        }
        assert_eq!(
            with_certificate.get("certificate_check.max_certificate_edges"),
            Some(&11)
        );
        assert_eq!(
            with_certificate.get("certificate_check.max_certificate_bytes"),
            Some(&12)
        );
        assert_eq!(with_certificate.get("zone_check.max_check_work"), Some(&13));
    }

    /// Routed supplied-record regression: the point comes from the real checked
    /// graph; this is not an injected allocator or full CLI execution control.
    #[trace("FR-286-AC-43")]
    #[test]
    fn native_item_allocation_keeps_the_original_expression_location_through_outcome() {
        use fsl_eval::simulation::model::ClauseOutcome;

        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);

        let checked = crate::native_allocation_location_fixture::checked(
            "function marker using v(): Boolean pure { true }",
        );
        let graph = &checked.graph;
        let function = graph
            .checked()
            .functions()
            .function_by_identity(
                &graph
                    .function_identity("marker")
                    .expect("original function identity"),
            )
            .expect("the original checked function");
        let point = function.body().location().clone();
        let path = serde_json::to_value(point.path()).expect("native point path");
        let engine = Engine::model_check().expect("the original EN-1 manifest registers");
        let route_root = crate::test_context::TestRoot::new();
        let exec = route_root.exec();
        for atom in [false, true] {
            for location in [None, Some(point.clone())] {
                let located = location.is_some();
                let original = ClauseOutcome::Allocation {
                    requested: 9191,
                    location,
                };
                let refusal = if atom {
                    items::model_refusal(
                        crate::model_check::refusal::ModelCheckRefusal::AtomRefused(original),
                        &exec,
                    )
                } else {
                    items::native_evaluation(original)
                };
                let mut record = settle(
                    RequestIndex::new(0),
                    Capability::TemporalSatisfaction,
                    &engine,
                    EngineReport::Refused(refusal),
                    &mut output_admission,
                )
                .expect("the original allocation source is only forwarded");
                let terminal = match &mut record.settlement {
                    AnalysisSettlement::Terminal(terminal) => terminal.as_mut(),
                    AnalysisSettlement::Disposed(_) => {
                        panic!("allocation must settle its actual item")
                    }
                };
                assert!(matches!(
                    terminal.value(),
                    fsl_replay::TerminalValue::Incomplete(IncompleteCause::ResourceExhausted)
                ));
                let document = fsl_replay::OutcomeDocument::new(
                    Operation::Analyze,
                    None,
                    Category::Incomplete,
                )
                .with_items(vec![fsl_replay::OutcomeItem::from_terminal_using(
                    terminal,
                    &mut output_admission,
                )
                .expect("the declared owner admits the original native point")]);
                let wire: serde_json::Value = serde_json::from_slice(
                    &fsl_command::outcome_format::outcome_document_bytes(&document)
                        .expect("edge writer serializes the outcome"),
                )
                .expect("outcome JSON");
                let diagnostic = &wire["items"][0]["diagnostic"];
                assert_eq!(diagnostic["code"], "resource_exhausted");
                assert_eq!(diagnostic["cause"], "allocation-failed");
                let detail = diagnostic["detail"]
                    .as_object()
                    .expect("native allocation details");
                assert_eq!(detail["requested"], "9191");
                assert!(!detail.contains_key("setting"));
                assert!(!detail.contains_key("bound"));
                if located {
                    assert_eq!(detail["location"]["declaration"]["kind"], "body");
                    assert_eq!(detail["location"]["declaration"]["function"], "marker");
                    assert_eq!(detail["location"]["path"], path);
                } else {
                    assert!(!detail.contains_key("location"));
                }
            }
        }
    }

    /// FR-285-AC-1: an admission refusal carrying an unsupported code
    /// (`unknown_required_feature`, `unsupported_construct`) is category
    /// `unsupported`, exit 21, never the record map's `Refusal` (20).
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn an_unsupported_admission_refusal_is_category_unsupported_exit_21() {
        for (code, cause) in [
            ("unknown_required_feature", "unsupported-feature"),
            ("unsupported_construct", "not-yet-implemented"),
        ] {
            let record = filament_semantic_value::admission::AdmissionRecord {
                catalog: CatalogCode::new(code, cause),
                fields: std::collections::BTreeMap::new(),
                path: Vec::new(),
                kernel: None,
            };
            let failure = AdmissionFailure::Refused(Box::new(record));
            let document = admission_document(Operation::Analyze, &failure, String::new());
            assert_eq!(document.category(), Category::Unsupported, "{code}");
            assert_eq!(document.category().exit_code(), 21, "{code}");
        }
    }

    /// FR-255-AC-25: a non-timed item that states an engine limit in its own
    /// member, with the caller's bound for the same setting, is a conflict at
    /// the item's request position; the item silent, or the caller silent, is
    /// none.
    #[trace("FR-255-AC-25")]
    #[test]
    fn an_item_limit_and_the_callers_bound_conflict_at_the_items_position() {
        let item = |max_steps| document::ItemSelection {
            kind: Some("simulation".to_owned()),
            simulation: Some(SimulationSelection {
                mode: SimulationMode::Enumerate,
                seed: None,
                samples: None,
                max_steps,
                max_states: None,
                max_state_key_bytes: None,
            }),
            ..document::ItemSelection::default()
        };
        let silent = item(None);
        let stating = item(std::num::NonZeroU64::new(5));
        let mut bounds = EngineBounds::default();
        assert!(bounds.set(Setting::SimulationMaxSteps, 2));
        let items = [silent, stating];
        assert_eq!(
            bounds.conflict(&items),
            Some((1, Setting::SimulationMaxSteps))
        );
        assert_eq!(bounds.conflict(&items[..1]), None);
        assert_eq!(EngineBounds::default().conflict(&items), None);
    }

    fn engine(id: &str, kind: Capability) -> Engine {
        Engine::new(
            descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                fsl_route::ProviderParty::FirstParty,
                [(Some(capability_wire(kind)), Some(Mode::Bounded.to_wire()))],
                fsl_route::ManifestMembers {
                    domains: Some(&[DomainKind::Population.to_wire()]),
                    fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
                    evidence_kinds: None,
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed test engine"),
        )
    }

    fn engine_all(id: &str) -> Engine {
        let advertisements = ALL_CAPABILITIES
            .iter()
            .map(|kind| (Some(capability_wire(*kind)), Some(Mode::Bounded.to_wire())))
            .collect::<Vec<_>>();
        Engine::new(
            descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                fsl_route::ProviderParty::FirstParty,
                advertisements,
                fsl_route::ManifestMembers {
                    domains: Some(&[DomainKind::Population.to_wire()]),
                    fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
                    evidence_kinds: Some(&["statistical", "exact"]),
                    memory_models: None,
                    reductions: None,
                },
            )
            .expect("a well-formed test engine that advertises every capability"),
        )
    }

    #[trace("FR-226-AC-13", "FSpec-FR-520-AC-12")]
    #[test]
    fn diagnostic_request_execution_shares_the_actual_owner_across_items() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let request = Cancel::new();
        let grant = DiagnosticGrant {
            retained_bytes: 2,
            scalar_limits: crate::test_context::value_limits(),
            max_candidates: 0,
        };
        let observations = std::cell::RefCell::new(Vec::<(
            fsl_foundation::budget::DiagnosticBudget,
            *const (),
            fsl_foundation::budget::DiagnosticUsage,
            Result<(), fsl_foundation::budget::BudgetStop>,
        )>::new());
        let items = [9, 1, 7]
            .into_iter()
            .map(|index| {
                let observations = &observations;
                AnalyzeItem::new_with_diagnostic_context(
                    RequestIndex::new(index),
                    Capability::TemporalSatisfaction,
                    Some(DeclarationFamily::TemporalTrace),
                    Mode::Bounded,
                    "native",
                    move |_, _, context| {
                        let context = context.expect("the actual request owner");
                        let arena = std::ptr::from_ref(context.load_buffering) as *const ();
                        let owner = context.load_buffering.diagnostic_budget();
                        let result = owner.retain(1);
                        observations.borrow_mut().push((
                            owner.clone(),
                            arena,
                            owner.usage(),
                            result,
                        ));
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
                .with_diagnostic_grant_requirement(true)
            })
            .collect();
        let mut engines = Engines::default();
        engines
            .with(engine_all("native"))
            .expect("one registered engine");
        let root = crate::test_context::TestRoot::with_cancel(&request);
        let exec = root.exec();
        let records = analyze_items_with_diagnostics(
            &engines,
            items,
            &request,
            &exec,
            CertificationPolicy::AdmitAny,
            Some(grant),
            &mut output_admission,
        )
        .expect("the authored request grant admits before dispatch");
        let observations = observations.into_inner();
        assert_eq!(observations.len(), 3);
        assert!(observations
            .iter()
            .all(|(owner, _, _, _)| owner.shares_owner_with(&observations[0].0)));
        assert!(observations
            .iter()
            .all(|(_, arena, _, _)| std::ptr::eq(*arena, observations[0].1)));
        assert!(observations[0].3.is_ok() && observations[1].3.is_ok());
        assert_eq!(observations[0].2.retained_bytes, 1);
        assert_eq!(observations[1].2.retained_bytes, 2);
        assert_eq!(observations[2].2.retained_bytes, 2);
        assert!(matches!(
            &observations[2].3,
            Err(fsl_foundation::budget::BudgetStop::Limit(_))
        ));
        assert_eq!(
            records
                .iter()
                .map(|record| record.request_index)
                .collect::<Vec<_>>(),
            [
                RequestIndex::new(9),
                RequestIndex::new(1),
                RequestIndex::new(7)
            ]
        );
        assert_eq!(request.tripped(), None);
    }

    #[trace("FSpec-FR-520-AC-11", "FSpec-FR-331-AC-81")]
    #[test]
    fn diagnostic_request_preflight_uses_actual_dispatch_and_accepts_an_explicit_zero_grant() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let ran = std::cell::Cell::new(false);
        let mut engines = Engines::default();
        engines
            .with(engine_all("native"))
            .expect("registered engine");
        let required = |index, backend: &str| {
            let mut item = item(
                backend,
                Capability::TemporalSatisfaction,
                DeclarationFamily::TemporalTrace,
                &ran,
            )
            .with_diagnostic_grant_requirement(true);
            item.index = RequestIndex::new(index);
            item
        };
        let disposed = required(8, "native").disposed(RouteDisposition::Unsupported, None);
        let absent = required(4, "missing-engine");
        let mut inapplicable = required(6, "native");
        inapplicable.family = None;
        let mut wrong_mode = required(2, "native");
        wrong_mode.mode = Mode::Unbounded;
        let mut wrong_family = required(12, "native");
        wrong_family.family = Some(DeclarationFamily::Protocol);
        let inactive = vec![disposed, absent, inapplicable, wrong_mode, wrong_family];
        diagnostics::admit_request(&engines, &inactive, None)
            .expect("none of these items can dispatch diagnostic work");
        let contexts: Vec<_> = inactive
            .iter()
            .map(|item| item.diagnostic_applicable(&engines))
            .collect();
        let records = analyze_items(
            &engines,
            inactive,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert!(contexts.iter().all(|applicable| !applicable));
        for record in &records {
            let context = record.diagnostic_context();
            assert!(!context.applicable);
            assert!(context.disposition_settled);
        }
        assert!(!ran.get());

        let mut quiet = required(1, "native");
        quiet.diagnostic_grant_required = false;
        let active = vec![required(9, "native"), quiet];
        let refusal = diagnostics::admit_request(&engines, &active, None)
            .expect_err("a routed native diagnostic item needs an explicit grant");
        assert!(
            matches!(refusal, AnalyzeRefusal::DiagnosticGrantRequired { request_index } if request_index == RequestIndex::new(9))
        );
        assert_eq!(refusal.document().category().exit_code(), 20);
        assert!(!ran.get(), "preflight runs before any item work");
        let denied = analyze_items(
            &engines,
            active,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert_eq!(denied.len(), 2);
        assert!(denied.iter().all(|record| matches!(&record.settlement,
            AnalysisSettlement::Disposed(disposed) if disposed.kind == DispositionKind::InvalidRequest
                && disposed.diagnostic.as_ref().is_some_and(|diagnostic|
                    diagnostic.code == CatalogCode::new("invalid_runtime_input", "missing-member")))));
        assert!(
            !ran.get(),
            "grantless direct dispatch cannot bypass whole-request admission"
        );
        let mut quiet = required(1, "native");
        quiet.diagnostic_grant_required = false;
        let active = vec![required(9, "native"), quiet];
        let zero = fsl_foundation::budget::DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: crate::test_context::value_limits(),
            max_candidates: 0,
        };
        diagnostics::admit_request(&engines, &active, Some(&zero))
            .expect("zero is an explicit grant, not absence");
        let records = analyze_items_with_diagnostics(
            &engines,
            active,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            CertificationPolicy::AdmitAny,
            Some(zero),
            &mut output_admission,
        )
        .expect("the direct native request supplies its explicit grant");
        assert!(ran.get());
        let contexts: Vec<_> = records
            .iter()
            .map(AnalyzeRecord::diagnostic_context)
            .collect();
        assert_eq!(
            contexts
                .iter()
                .map(|context| context.request_index)
                .collect::<Vec<_>>(),
            [RequestIndex::new(9), RequestIndex::new(1)]
        );
        assert!(contexts[0].applicable && !contexts[1].applicable);
        assert!(contexts.iter().all(|context| !context.disposition_settled));
    }

    #[test]
    #[trace("FR-621-AC-42", "FR-990-AC-16", "FR-990-AC-17")]
    fn shared_recording_output_moves_through_report_record_and_document_without_row_clone() {
        let index = RequestIndex::new(0);
        let terminal = TerminalRecord::declined_with(
            index,
            BackendId::new("conformance"),
            ProofRefusalCause::IncompleteInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        );
        let original = std::sync::Arc::new(fsl_replay::outcome::RecordingConformanceOutput {
            obligations: vec![fsl_replay::ConformanceObligationOutput {
                obligation: serde_json::json!({"kind":"compensation","node":"P::Refund"}),
                verdict: "violated".to_owned(),
                cause: Some("missing".to_owned()),
                basis: "observed".to_owned(),
                witness: Some(serde_json::json!([])),
                attempt_outcomes: Some(Vec::new()),
                violations: Vec::new(),
                awaiting: Vec::new(),
            }],
            closure: fsl_replay::ConformanceClosureOutput {
                state: "closed".to_owned(),
                premises: Vec::new(),
                producer: "recording".to_owned(),
            },
            global: None,
            instance_recovery: None,
            max_messages: None,
            projections: None,
            recording: Some(fsl_replay::ConformanceRecordingIdentity {
                authority: "test".to_owned(),
                identity: "recording".to_owned(),
            }),
            replay: None,
            prefixes: None,
        });
        let shared = fsl_replay::outcome::SharedRecordingOutput::try_new(original.clone()).unwrap();
        let engine = engine("conformance", Capability::GlobalConformance);
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(limits);
        let mut record = settle(
            index,
            Capability::GlobalConformance,
            &engine,
            EngineReport::GlobalConformance(Box::new(
                crate::protocol_analysis::conformance::ConformanceReport {
                    recording_owner: None,
                    terminal,
                    output: None,
                    shared_recording_output: Some(shared),
                    counterexample: None,
                    stats: None,
                },
            )),
            &mut output_admission,
        )
        .expect("the conformance report settles");
        assert!(record.protocol_conformance.is_none());
        assert!(std::ptr::eq(
            original.as_ref(),
            record.shared_recording_output.as_ref().unwrap().output()
        ));
        let shared = [(
            index,
            record.shared_recording_output.as_ref().unwrap().clone(),
        )]
        .into_iter()
        .collect();
        // The document takes the record's own terminal while the record, and so
        // its handle on the rows, stays alive through the count below.
        let AnalysisSettlement::Terminal(settled) = std::mem::replace(
            &mut record.settlement,
            AnalysisSettlement::Terminal(Box::new(TerminalRecord::proved(
                index,
                BackendId::new("conformance"),
                1,
            ))),
        ) else {
            panic!("the conformance report settles with a terminal record");
        };
        let mut records = [*settled];
        let route_root = crate::test_context::TestRoot::new();
        let exec = route_root.exec();
        let document = analyze_document_routed_with_conformance(
            RoutedRecordViews {
                records: &mut records,
                counterexamples: &[],
                routes: &std::collections::BTreeMap::new(),
            },
            std::collections::BTreeMap::new(),
            &shared,
            &std::collections::BTreeMap::new(),
            |_| None,
            &exec,
            &mut output_admission,
        )
        .unwrap();
        assert_eq!(
            std::sync::Arc::strong_count(&original),
            4,
            "every owner shares the original row allocation"
        );
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(
            wire["items"][0]["obligations"][0]["witness"],
            serde_json::json!([])
        );
        assert_eq!(
            wire["items"][0]["obligations"][0]["attempt_outcomes"],
            serde_json::json!([])
        );
        assert_eq!(
            wire["items"][0]["recording"],
            serde_json::json!({"authority":"test","identity":"recording"})
        );
        assert!(wire["items"][0].get("global").is_none());
        assert!(wire["items"][0].get("instance_recovery").is_none());
    }

    #[trace("TC-2801", "FR-990-AC-1")]
    #[test]
    fn global_conformance_survives_analyze_document_settlement() {
        let index = RequestIndex::new(0);
        let terminal = TerminalRecord::proved(index, BackendId::new("conformance"), 1);
        let output = fsl_replay::outcome::ProtocolConformanceOutput {
            obligations: vec![fsl_replay::ConformanceObligationOutput {
                obligation: serde_json::json!({"kind": "closure"}),
                verdict: "satisfied".to_owned(),
                cause: None,
                basis: "explored".to_owned(),
                witness: None,
                attempt_outcomes: None,
                violations: Vec::new(),
                awaiting: Vec::new(),
            }],
            closure: fsl_replay::ConformanceClosureOutput {
                state: "closed".to_owned(),
                premises: vec![serde_json::json!({"kind": "execution"})],
                producer: "engine".to_owned(),
            },
            global: Some(fsl_replay::ConformanceGlobalOutput {
                label: "proved".to_owned(),
                basis: "closed-scope".to_owned(),
                complete: true,
                cause: None,
            }),
            instance_recovery: None,
            max_messages: None,
            projections: Some(vec![fsl_replay::ConformanceProjectionOutput {
                role: "Buyer".to_owned(),
                label: "proved".to_owned(),
                counterexample: None,
            }]),
            recording: None,
            replay: None,
            prefixes: None,
        };
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 10_000,
                output_bytes: 1_000_000,
            },
        );
        let route_root = crate::test_context::TestRoot::new();
        let exec = route_root.exec();
        let document = analyze_document_routed_with_conformance(
            RoutedRecordViews {
                records: &mut [terminal],
                counterexamples: &[],
                routes: &std::collections::BTreeMap::new(),
            },
            [(index, output)].into_iter().collect(),
            &std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            |_| None,
            &exec,
            &mut output_admission,
        )
        .expect("the settled item serializes");
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document)
                .expect("edge writer serializes the outcome"),
        )
        .expect("outcome JSON");

        assert_eq!(wire["items"][0]["result"], "proved");
        assert_eq!(wire["items"][0]["obligations"][0]["verdict"], "satisfied");
        assert_eq!(wire["items"][0]["closure"]["state"], "closed");
        assert_eq!(wire["items"][0]["global"]["complete"], true);
        assert_eq!(wire["items"][0]["projections"][0]["role"], "Buyer");
    }

    #[trace("FR-621-AC-42", "FR-990-AC-20")]
    #[test]
    fn analyze_document_preserves_disposition_diagnostic_in_record() {
        let index = RequestIndex::new(0);
        let pointer = "/request/items/0/recording/selection";
        let terminal = TerminalRecord::disposition_invalid_request_by(
            index,
            Some(BackendId::new("conformance")),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
            [("member".to_owned(), serde_json::json!(pointer))]
                .into_iter()
                .collect(),
        );
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 10_000,
                output_bytes: 1_000_000,
            },
        );
        let route_root = crate::test_context::TestRoot::new();
        let exec = route_root.exec();
        let document = analyze_document_routed_with_conformance(
            RoutedRecordViews {
                records: &mut [terminal],
                counterexamples: &[],
                routes: &std::collections::BTreeMap::new(),
            },
            std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            &std::collections::BTreeMap::new(),
            |_| None,
            &exec,
            &mut output_admission,
        )
        .expect("the declined item serializes");
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document)
                .expect("edge writer serializes the outcome"),
        )
        .expect("outcome JSON");
        let item = &wire["items"][0];

        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(
            item["record"]["diagnostic"]["code"],
            "invalid_runtime_input"
        );
        assert_eq!(item["record"]["diagnostic"]["cause"], "invalid-value");
        assert_eq!(item["record"]["diagnostic"]["detail"]["member"], pointer);
    }

    fn item<'a>(
        backend: &str,
        kind: Capability,
        family: DeclarationFamily,
        ran: &'a std::cell::Cell<bool>,
    ) -> AnalyzeItem<'a> {
        AnalyzeItem::new(
            RequestIndex::new(0),
            kind,
            Some(family),
            Mode::Bounded,
            backend,
            move |_| {
                ran.set(true);
                EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )))
            },
        )
    }

    #[trace("TC-1302", "FR-507-AC-10")]
    #[test]
    fn inapplicable_claim_kind_overrides_the_handed_disposition_without_running() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let dispositions = [
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-all"))),
                None,
            ),
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-missing"))),
                None,
            ),
            (
                RouteDisposition::Supported(Candidate::new(BackendId::new("test-vv"))),
                None,
            ),
            (RouteDisposition::RequiresBound, None),
            (RouteDisposition::Unsupported, None),
            (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic::new(CatalogCode::new(
                    "invalid_capability",
                    "absent-extent",
                ))),
            ),
            (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic::new(
                    NegotiationOutcome::AmbiguousBackend.code(),
                )),
            ),
        ];

        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("test-all");
        engines
            .with(engine("test-vv", Capability::ValueValidity))
            .expect("test-vv");
        for (disposition, handed_diagnostic) in dispositions {
            let ran = std::cell::Cell::new(false);
            let item = item(
                "test-all",
                Capability::FiniteReplay,
                DeclarationFamily::StateModel,
                &ran,
            )
            .disposed(disposition, handed_diagnostic);
            let record = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
            .into_iter()
            .next()
            .expect("one requested item has one result");
            let AnalysisSettlement::Disposed(disposed) = record.settlement else {
                panic!("inapplicable item must settle by disposition");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            let diagnostic = disposed.diagnostic.expect("inapplicable-kind diagnostic");
            assert_eq!(
                diagnostic.code,
                CatalogCode::new("invalid_capability", "inapplicable-kind")
            );
            assert_eq!(
                diagnostic.payload,
                Payload::Inapplicable {
                    request_index: RequestIndex::new(0),
                    capability: Capability::FiniteReplay,
                    family: Some(DeclarationFamily::StateModel),
                }
            );
            assert!(!ran.get(), "an inapplicable item must not run an engine");
        }
    }

    #[trace("TC-1302", "FR-507-AC-1", "FR-057-AC-11")]
    #[test]
    fn every_capability_family_pair_is_admitted_or_refused_before_engine_work() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let families = [
            DeclarationFamily::Value,
            DeclarationFamily::StateModel,
            DeclarationFamily::TemporalTrace,
            DeclarationFamily::RelationClaim,
            DeclarationFamily::Protocol,
            DeclarationFamily::Probabilistic,
            DeclarationFamily::RealTime,
        ];
        let mut expected_runs = 0;
        let ran = std::cell::Cell::new(0);
        let mut index = 0;
        let items = ALL_CAPABILITIES
            .iter()
            .copied()
            .flat_map(|kind| families.into_iter().map(move |family| (kind, family)))
            .map(|(kind, family)| {
                let request_index = RequestIndex::new(index);
                index += 1;
                if capability_applies_to_declaration(kind, family) {
                    expected_runs += 1;
                }
                AnalyzeItem::new(
                    request_index,
                    kind,
                    Some(family),
                    Mode::Bounded,
                    "test-all",
                    |_| {
                        ran.set(ran.get() + 1);
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 12 * 7);
        assert_eq!(ran.get(), expected_runs);
        assert_eq!(expected_runs, 14);
        for record in &records {
            let AnalysisSettlement::Disposed(disposed) = &record.settlement else {
                continue;
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            let Some(DispositionDiagnostic {
                code,
                payload:
                    Payload::Inapplicable {
                        request_index,
                        capability,
                        family,
                    },
            }) = disposed.diagnostic.as_ref()
            else {
                panic!("inapplicable pair has its typed family diagnostic");
            };
            assert_eq!(*request_index, record.request_index);
            assert!(!capability_applies_to_declaration(
                *capability,
                family.expect("this matrix row has a known family")
            ));
            assert_eq!(code.cause(), "inapplicable-kind");
        }
    }

    /// Items 0 (`operation-contract`, supported) and 1 (`finite-replay`,
    /// inapplicable to a state claim), with item 1's requiredness set.
    fn aggregate_pair<'a>(
        calls: &'a std::cell::Cell<u32>,
        second_required: bool,
    ) -> Vec<AnalyzeItem<'a>> {
        let work = move |_: &Cancel| {
            calls.set(calls.get() + 1);
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        };
        vec![
            AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
            .required(true),
            AnalyzeItem::new(
                RequestIndex::new(1),
                Capability::FiniteReplay,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
            .required(second_required),
        ]
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn an_inapplicable_required_item_keeps_its_position_and_skips_engine_work() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, true);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 2);
        assert_eq!(records[0].request_index, RequestIndex::new(0));
        assert!(matches!(
            &records[0].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        assert_eq!(records[1].request_index, RequestIndex::new(1));
        let AnalysisSettlement::Disposed(disposed) = &records[1].settlement else {
            panic!("the required inapplicable item is declined");
        };
        assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
        assert_eq!(
            disposed
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code),
            Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
        );
        assert_eq!(calls.get(), 1);
        assert_eq!(
            aggregate(&requirements, &records),
            Ok(Aggregate::Unavailable {
                request_index: RequestIndex::new(1)
            })
        );
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn an_inapplicable_optional_item_leaves_the_aggregate_attainable() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, false);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(calls.get(), 1);
        assert_eq!(
            aggregate(&requirements, &records),
            Ok(Aggregate::Attainable)
        );
    }

    #[trace("TC-1302", "FR-507-AC-5")]
    #[test]
    fn the_aggregate_rejects_duplicate_missing_and_unexpected_indices() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let calls = std::cell::Cell::new(0);
        let items = aggregate_pair(&calls, false);
        let requirements: Vec<_> = items.iter().map(AnalyzeItem::requirement).collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let mut records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let last = records.pop().expect("two records");

        assert_eq!(
            aggregate(&requirements, &records),
            Err(AggregateGap::Missing(RequestIndex::new(1)))
        );
        assert_eq!(
            aggregate(&requirements[..1], &[records.remove(0), last]),
            Err(AggregateGap::Unexpected(RequestIndex::new(1)))
        );
        let doubled = [requirements[0], requirements[0]];
        assert_eq!(
            aggregate(&doubled, &[]),
            Err(AggregateGap::Duplicate(RequestIndex::new(0)))
        );
    }

    #[trace("TC-1302", "FR-507-AC-3")]
    #[test]
    fn protocol_kinds_apply_only_to_protocol_claims() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let protocol_kinds = [
            Capability::FiniteReplay,
            Capability::GlobalConformance,
            Capability::Monitorability,
            Capability::LocalProjection,
            Capability::Refinement,
            Capability::Realizability,
            Capability::Composition,
        ];
        let families = [
            DeclarationFamily::Protocol,
            DeclarationFamily::StateModel,
            DeclarationFamily::Value,
            DeclarationFamily::TemporalTrace,
        ];
        let calls = std::cell::Cell::new(0);
        let mut request_index = 0;
        let items = protocol_kinds
            .into_iter()
            .flat_map(|kind| families.map(move |family| (kind, family)))
            .map(|(kind, family)| {
                let index = RequestIndex::new(request_index);
                request_index += 1;
                AnalyzeItem::new(index, kind, Some(family), Mode::Bounded, "test-all", |_| {
                    calls.set(calls.get() + 1);
                    EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))
                })
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), 7 * 4);
        assert_eq!(calls.get(), 7);
        for record in &records {
            let AnalysisSettlement::Disposed(disposed) = &record.settlement else {
                continue;
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed
                    .diagnostic
                    .as_ref()
                    .map(|diagnostic| diagnostic.code),
                Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
            );
        }
    }

    #[trace("TC-1302", "TC-115", "FR-507-AC-4", "FR-057-AC-11")]
    #[test]
    fn probabilistic_and_schedulability_kinds_apply_only_to_their_claim_families() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let cases = [
            (
                Capability::ProbabilisticSatisfaction,
                DeclarationFamily::Probabilistic,
            ),
            (
                Capability::ProbabilisticSatisfaction,
                DeclarationFamily::StateModel,
            ),
            (Capability::Schedulability, DeclarationFamily::RealTime),
            (Capability::Schedulability, DeclarationFamily::StateModel),
        ];
        let calls = std::cell::Cell::new(0);
        let items = cases
            .into_iter()
            .enumerate()
            .map(|(position, (kind, family))| {
                AnalyzeItem::new(
                    RequestIndex::new(position),
                    kind,
                    Some(family),
                    Mode::Bounded,
                    "test-all",
                    |_| {
                        calls.set(calls.get() + 1);
                        EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        )))
                    },
                )
            })
            .collect();
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");

        let records = analyze_items(
            &engines,
            items,
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(records.len(), cases.len());
        assert_eq!(calls.get(), 2);
        assert!(matches!(
            &records[0].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        assert!(matches!(
            &records[2].settlement,
            AnalysisSettlement::Terminal(_)
        ));
        for index in [1, 3] {
            let AnalysisSettlement::Disposed(disposed) = &records[index].settlement else {
                panic!("a state-model claim rejects this capability kind");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed
                    .diagnostic
                    .as_ref()
                    .map(|diagnostic| diagnostic.code),
                Some(CatalogCode::new("invalid_capability", "inapplicable-kind"))
            );
        }
    }

    #[trace("TC-1302", "FR-507-AC-9")]
    #[test]
    fn an_unresolved_claim_family_is_inapplicable_for_every_kind() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        for kind in ALL_CAPABILITIES.iter().copied() {
            let record = analyze_items(
                &Engines::default(),
                vec![AnalyzeItem::unadapted(RequestIndex::new(7), kind, None)],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
            .remove(0);
            let AnalysisSettlement::Disposed(disposed) = record.settlement else {
                panic!("a claim with no resolved family cannot run");
            };
            assert_eq!(disposed.kind, DispositionKind::InvalidRequest);
            assert_eq!(
                disposed.diagnostic.expect("typed refusal").payload,
                Payload::Inapplicable {
                    request_index: RequestIndex::new(7),
                    capability: kind,
                    family: None,
                }
            );
        }
    }

    fn disposed(records: &[AnalyzeRecord]) -> &Disposed {
        match &records[0].settlement {
            AnalysisSettlement::Disposed(disposed) => disposed,
            AnalysisSettlement::Terminal(terminal) => {
                panic!("expected a disposition: {terminal:?}")
            }
        }
    }

    /// FR-489-AC-5: linked registrations contain exactly the descriptors
    /// owned by EN-1, EN-4, EN-5, EN-6, EN-7, value-checker,
    /// contract-checker and protocol-analysis, with each engine's identity
    /// and advertised kinds intact.
    #[trace("TC-1272", "FR-489-AC-5")]
    #[test]
    fn linked_engine_registrations_expose_the_owned_descriptors() {
        let engines = Engines::fsl().expect("FSL's linked engine descriptors are admitted");
        let registrations: Vec<_> = engines.registrations().collect();

        assert_eq!(
            registrations
                .iter()
                .map(|descriptor| descriptor.id().as_str())
                .collect::<Vec<_>>(),
            [
                "en-1",
                "en-4",
                "en-5",
                "en-6",
                "value-checker",
                "contract-checker",
                "protocol-analysis",
                "en-7"
            ]
        );
        let [en1, en4, en5, _en6, value, contract, protocol, en7] = registrations.as_slice() else {
            panic!("the linked engine set contains the eight FR-489-AC-5 descriptors");
        };
        assert_eq!(
            en7.advertises().collect::<Vec<_>>(),
            [(Capability::Schedulability, Mode::Unbounded)]
        );
        assert!(registrations
            .iter()
            .all(|descriptor| descriptor.origin() == ProviderOrigin::Linked));
        assert!(en1
            .advertises()
            .any(|(kind, _)| kind == Capability::TemporalSatisfaction));
        assert!(en4
            .advertises()
            .any(|(kind, _)| kind == Capability::ProbabilisticSatisfaction));
        assert!(en5
            .advertises()
            .any(|(kind, _)| kind == Capability::ProbabilisticSatisfaction));
        assert!(value
            .advertises()
            .any(|(kind, _)| kind == Capability::ValueValidity));
        assert!(contract
            .advertises()
            .any(|(kind, _)| kind == Capability::OperationContract));
        let mut kinds: Vec<_> = protocol.advertises().map(|(kind, _)| kind).collect();
        kinds.sort_by_key(|kind| capability_wire(*kind));
        assert_eq!(
            kinds,
            [
                Capability::FiniteReplay,
                Capability::GlobalConformance,
                Capability::LocalProjection,
                Capability::Realizability,
            ]
        );
    }

    /// FR-281-AC-10: a second engine of one `BackendId` is refused as
    /// `duplicate-backend` and the set still runs the first.
    #[trace("TC-762", "FR-281-AC-10")]
    #[test]
    fn a_duplicate_backend_is_refused_and_the_set_is_unchanged() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let refusal = engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect_err("a duplicate");
        assert_eq!(refusal.backend, BackendId::new("test-a"));
        assert_eq!(refusal.catalog_code().cause(), "duplicate-backend");
        let ran = std::cell::Cell::new(false);
        let records = analyze_items(
            &engines,
            vec![item(
                "test-a",
                Capability::OperationContract,
                DeclarationFamily::StateModel,
                &ran,
            )],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert!(ran.get());
        assert!(records[0].terminal().is_some());
    }

    #[test]
    #[ix_trace_rs::trace("FR-1052-AC-15")]
    fn certification_retention_denial_preserves_the_original_record_vector() {
        let mut records = Vec::with_capacity(7);
        for index in 0..3 {
            let index = RequestIndex::new(index);
            let terminal = if index == RequestIndex::new(1) {
                TerminalRecord::proved_by_provider(
                    index,
                    BackendId::new("original"),
                    fsl_replay::Certification::Uncertified,
                )
            } else {
                TerminalRecord::failed(index, BackendId::new("original"))
            };
            records.push(AnalyzeRecord::of(
                index,
                AnalysisSettlement::Terminal(Box::new(terminal)),
            ));
        }
        let storage = records.as_ptr();
        let capacity = records.capacity();
        let denied_terminal =
            records[1].terminal().expect("original terminal") as *const TerminalRecord;
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 32,
                output_bytes: 0,
            },
        );
        let error =
            apply_certification_policy(CertificationPolicy::RequireCertified, records, &mut owner)
                .expect_err("the actual owner denies retaining the original uncertified proof");
        let AnalyzeRefusal::CertificationRetention { records, failure } = error else {
            panic!("policy admission must retain the original request records");
        };
        assert_eq!(records.as_ptr(), storage);
        assert_eq!(records.capacity(), capacity);
        assert_eq!(records.len(), 3);
        for (index, record) in records.iter().enumerate() {
            assert_eq!(record.request_index, RequestIndex::new(index));
        }
        let original = records[1].terminal().expect("denied original terminal");
        assert!(std::ptr::eq(original, denied_terminal));
        assert!(matches!(
            original.value(),
            TerminalValue::Proved {
                certification: fsl_replay::Certification::Uncertified,
                ..
            }
        ));
        assert!(matches!(
            records[0].terminal().expect("first record").value(),
            TerminalValue::Failed
        ));
        assert!(matches!(
            records[2].terminal().expect("last record").value(),
            TerminalValue::Failed
        ));
        assert!(
            matches!(failure, fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested } if requested > 0)
        );
    }

    /// FR-1052 (TC-3240): the library batch entry settles an uncertified
    /// proof as its policy says.
    #[ix_trace_rs::trace("TC-3240", "FR-1052-AC-15")]
    #[test]
    fn analyze_items_settles_an_uncertified_proof_under_its_policy() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("one engine");
        for (certification, proved) in [
            (fsl_replay::CertificationPolicy::AdmitAny, true),
            (fsl_replay::CertificationPolicy::RequireCertified, false),
        ] {
            let item = AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-a",
                |_| {
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal: TerminalRecord::proved_by_provider(
                            RequestIndex::new(0),
                            fsl_foundation::BackendId::new("test-a"),
                            fsl_replay::Certification::Uncertified,
                        ),
                        counterexample: None,
                    }))
                },
            );
            let records = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                certification,
                &mut output_admission,
            )
            .expect("the declared fixture request admits");
            let value = records[0].terminal().expect("a terminal record").value();
            match (proved, value) {
                (
                    true,
                    TerminalValue::Proved {
                        basis: fsl_replay::ProofBasis::Inductive { depth: 0 },
                        certification: fsl_replay::Certification::Uncertified,
                    },
                ) => {}
                (
                    false,
                    TerminalValue::Inconclusive(
                        fsl_replay::InconclusiveCause::RetainedProofNotCertified(original),
                    ),
                ) => {
                    assert!(matches!(
                        original.basis(),
                        fsl_replay::ProofBasis::Inductive { depth: 0 }
                    ));
                    assert_eq!(
                        original.certification(),
                        fsl_replay::Certification::Uncertified
                    );
                }
                _ => panic!("the policy must preserve the complete original proof: {value:?}"),
            }
        }
    }

    /// FR-281-AC-10: a `Supported` candidate that does not advertise the
    /// item's kind and mode settles `inconsistent-candidates` and does not
    /// run; one the set does not hold settles `unknown-backend`.
    #[trace("TC-762", "FR-281-AC-10")]
    #[test]
    fn an_inconsistent_or_unknown_candidate_settles_invalid_request_and_runs_nothing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let records = analyze_items(
            &engines,
            vec![item(
                "test-a",
                Capability::TemporalSatisfaction,
                DeclarationFamily::TemporalTrace,
                &ran,
            )],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::InvalidRequest);
        let diagnostic = settled.diagnostic.as_ref().expect("a diagnostic");
        assert_eq!(diagnostic.code.cause(), "inconsistent-candidates");
        assert_eq!(
            diagnostic.payload,
            Payload::Inconsistent {
                candidate: BackendId::new("test-a"),
                kind: Capability::TemporalSatisfaction,
                mode: Mode::Bounded,
            }
        );
        let records = analyze_items(
            &engines,
            vec![item(
                "test-c",
                Capability::ValueValidity,
                DeclarationFamily::Value,
                &ran,
            )],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let diagnostic = disposed(&records).diagnostic.clone().expect("a diagnostic");
        assert_eq!(diagnostic.code.cause(), "unknown-backend");
        assert_eq!(
            diagnostic.payload,
            Payload::Backend(BackendId::new("test-c"))
        );
        assert!(!ran.get());
    }

    /// FR-281-AC-8: an item settled `InvalidRequest` (an ambiguous route, for
    /// one) keeps its caller-given diagnostic and runs no engine; its
    /// neighbours still settle.
    #[trace("TC-762", "FR-281-AC-8")]
    #[test]
    fn a_disposition_settles_its_item_alone_and_runs_nothing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::ValueValidity))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let ambiguous = DispositionDiagnostic::new(NegotiationOutcome::AmbiguousBackend.code());
        let records = analyze_items(
            &engines,
            vec![
                item(
                    "test-a",
                    Capability::ValueValidity,
                    DeclarationFamily::Value,
                    &ran,
                )
                .disposed(RouteDisposition::InvalidRequest, Some(ambiguous.clone())),
                item(
                    "test-a",
                    Capability::ValueValidity,
                    DeclarationFamily::Value,
                    &ran,
                ),
            ],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::InvalidRequest);
        assert_eq!(settled.diagnostic.as_ref(), Some(&ambiguous));
        assert!(records[1].terminal().is_some());
    }

    /// FR-286 and FSpec FR-331: an item a disposition settles carries its
    /// diagnostic as `{code, cause, detail}`, `detail` keyed by FR-272 payload
    /// names. An `unsupported` item has no `cause`; an `invalid-request` item
    /// has no `result` and no `cause` (FR-286, FR-621).
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn dispositions_write_their_diagnostic_detail_into_the_item() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let ran = std::cell::Cell::new(false);
        let mut written = |item: AnalyzeItem<'_>| {
            let records = analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits");
            let records = terminal_records(records);
            OutcomeItem::wire_from_terminal_using(&records[0], &mut output_admission)
                .expect("the declared output owner admits the original terminal")
        };

        let unbounded = written(refusing(|| Refusal::RequiresBound));
        assert_eq!(unbounded["result"], "unsupported");
        assert!(unbounded.get("cause").is_none(), "{unbounded}");
        assert_eq!(
            unbounded["diagnostic"],
            json!({
                "code": "unsupported_projection",
                "cause": "unbounded-extent",
                "detail": {
                    "kind": "operation-contract",
                    "candidate": "test-a",
                    "modes": ["bounded"],
                },
            })
        );

        let inapplicable = written(item(
            "test-a",
            Capability::FiniteReplay,
            DeclarationFamily::StateModel,
            &ran,
        ));
        assert!(inapplicable.get("result").is_none(), "{inapplicable}");
        assert!(inapplicable.get("cause").is_none(), "{inapplicable}");
        assert_eq!(
            inapplicable["diagnostic"],
            json!({
                "code": "invalid_capability",
                "cause": "inapplicable-kind",
                "detail": {
                    "request_index": 0,
                    "capability": "finite-replay",
                    "family": "state-model",
                },
            })
        );

        let inconsistent = written(item(
            "test-a",
            Capability::TemporalSatisfaction,
            DeclarationFamily::TemporalTrace,
            &ran,
        ));
        assert!(inconsistent.get("result").is_none(), "{inconsistent}");
        assert!(inconsistent.get("cause").is_none(), "{inconsistent}");
        assert_eq!(
            inconsistent["diagnostic"]["detail"],
            json!({ "candidates": ["test-a"] })
        );

        let unknown = written(item(
            "test-c",
            Capability::OperationContract,
            DeclarationFamily::StateModel,
            &ran,
        ));
        assert_eq!(
            unknown["diagnostic"]["detail"],
            json!({ "backend": "test-c" })
        );
        assert!(!ran.get());
    }

    /// FSpec FR-290-AC-14: an operation-contract refusal preserves the
    /// request's finite-bound availability, while a prior capability
    /// disposition remains unsupported-requested-capability.
    #[trace("FSpec-TC-950", "FSpec-FR-290-AC-14", "TC-845", "FR-335-AC-2")]
    #[test]
    fn operation_contract_requires_bound_uses_finite_bound_availability() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;

        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let route_root = crate::test_context::TestRoot::new();
        let route_exec = route_root.exec();
        let mut write = |available| {
            let item = refusing(|| Refusal::RequiresBound).operation_contract_extent(
                Capability::OperationContract,
                fsl_route::request::ExtentClassification::Unbounded {
                    finite_bound_available: available,
                },
            );
            let mut records = terminal_records(
                analyze_items(
                    &engines,
                    vec![item],
                    &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared fixture request admits"),
            );
            let mut record = records.remove(0);
            let document = analyze_document(
                std::slice::from_mut(&mut record),
                &[],
                &route_exec,
                &mut output_admission,
            )
            .expect("the disposed analyzer record serializes");
            let wire: serde_json::Value = serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&document)
                    .expect("edge writer serializes the outcome"),
            )
            .expect("outcome JSON");
            (record, wire["items"][0].clone())
        };

        let (record, item) = write(true);
        let written = item["diagnostic"].clone();
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), Some(&BackendId::new("test-a")));
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({"code": "requires_bound", "cause": "requires-bound", "detail": {}})
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );

        let (record, item) = write(false);
        let written = item["diagnostic"].clone();
        assert!(record.settled_by_disposition());
        assert_eq!(record.backend(), Some(&BackendId::new("test-a")));
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({
                "code": "unsupported_projection",
                "cause": "unbounded-extent",
                "detail": {
                    "kind": "operation-contract",
                    "candidate": "test-a",
                    "modes": ["bounded"],
                },
            })
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );
    }

    /// FSpec FR-290-AC-14: preserve the pre-negotiated missing-population
    /// disposition through the analyzer request and output path. Candidate
    /// domain negotiation itself belongs to the driver.
    #[trace("FSpec-TC-950", "FSpec-FR-290-AC-14")]
    #[test]
    fn operation_contract_preserves_missing_population_disposition() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        use serde_json::json;

        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let route_root = crate::test_context::TestRoot::new();
        let route_exec = route_root.exec();
        let diagnostic = unsupported_kind(Capability::OperationContract);
        let item = refusing(|| {
            Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            ))
        })
        .disposed(RouteDisposition::Unsupported, Some(diagnostic));
        let mut records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        let mut record = records.remove(0);
        let document = analyze_document(
            std::slice::from_mut(&mut record),
            &[],
            &route_exec,
            &mut output_admission,
        )
        .expect("the negotiated disposition serializes");
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document)
                .expect("edge writer serializes the outcome"),
        )
        .expect("outcome JSON");
        let item = wire["items"][0].clone();
        let written = item["diagnostic"].clone();

        assert!(record.settled_by_disposition());
        assert!(record.backend().is_none());
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            written,
            json!({
                "code": "unsupported_projection",
                "cause": "unsupported-requested-capability",
                "detail": {"kind": "operation-contract"},
            })
        );
        assert_eq!(item["result"], "unsupported");
        assert_eq!(item["record"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["settled_by"], "disposition");
        assert_eq!(item["accounting"]["request_index"], 0);
        assert_eq!(item["request_index"], 0);
        let mut members: Vec<&str> = item
            .as_object()
            .expect("an item object")
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            [
                "accounting",
                "category",
                "diagnostic",
                "record",
                "request_index",
                "result",
            ],
            "a disposition carries no verdict, certificate or evidence: {item}"
        );
    }

    fn refusing<'a>(refusal: impl Fn() -> Refusal + 'a) -> AnalyzeItem<'a> {
        AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-a",
            move |_| EngineReport::Refused(refusal()),
        )
    }

    /// QSL-2850 FR-281 "Engine refusals": an `unsupported` refusal that carries
    /// detail settles a record naming the engine that decided it, as the
    /// detail-less refusal does.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_unsupported_refusal_with_detail_names_its_engine() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let item = refusing(|| {
            let mut detail = serde_json::Map::new();
            detail.insert("fact".to_owned(), "package-fact".into());
            Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            )
        });
        let records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        let record = &records[0];
        assert_eq!(record.backend(), Some(&BackendId::new("test-a")));
        let detail = record.disposition_detail().expect("the refusal's detail");
        assert_eq!(detail["fact"], "package-fact");
        assert_eq!(detail["backend"], "test-a");
    }

    /// FSpec FR-272: a `backend` member the engine set (the provider whose class
    /// excludes the construct) is not overwritten by the deciding engine.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_engine_set_backend_member_in_the_detail_is_kept() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let item = refusing(|| {
            let mut detail = serde_json::Map::new();
            detail.insert("backend".to_owned(), "provider-x".into());
            Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            )
        });
        let records = terminal_records(
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits"),
        );
        assert_eq!(records[0].backend(), Some(&BackendId::new("test-a")));
        let detail = records[0].disposition_detail().expect("the detail");
        assert_eq!(detail["backend"], "provider-x");
    }

    /// FR-215-AC-6: a protocol item's requires-bound refusal settles
    /// `unsupported` with `unbounded-extent` and keeps the checker's typed
    /// `RequiresBound`, its capacities and domains unchanged, in the payload.
    #[trace("TC-660", "FR-215-AC-6")]
    #[test]
    fn a_protocol_requires_bound_keeps_the_typed_value_in_the_record() {
        use fsl_eval::simulation::protocol::UnboundCapacity;
        use fsl_eval::simulation::RequiresBound;

        let bound = RequiresBound {
            domains: None,
            capacities: vec![UnboundCapacity {
                name: "Bound".to_owned(),
                channels: vec!["Flow::Release".to_owned()],
            }],
            clock_references: Vec::new(),
        };
        let mut output_admission =
            output_admission(AnalyzeLimits::published(DeadlineSupply::Unbounded));
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let expected = bound.clone();
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let refused = move || {
            items::protocol_refusal(crate::model_check::ModelCheckRefusal::RequiresBound(
                expected.clone(),
            ), &exec)
        };
        let records = analyze_items(
            &engines,
            vec![refusing(refused)],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::Unsupported);
        let diagnostic = settled.diagnostic.as_ref().expect("a diagnostic");
        assert_eq!(
            diagnostic.code.to_string(),
            "unsupported_projection/unbounded-extent"
        );
        assert_eq!(
            diagnostic.payload,
            Payload::Unbounded {
                kind: Capability::OperationContract,
                candidate: BackendId::new("test-a"),
                modes: vec![Mode::Bounded],
                bound: Some(Box::new(bound)),
                operation_contract_bound: None,
            }
        );
    }

    /// FR-281-AC-11: each engine refusal row settles its record naming the
    /// engine; an unbounded extent carries FSpec FR-272's payload (kind,
    /// candidate, advertised modes).
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn engine_refusals_settle_by_the_refusal_table() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines
            .with(engine("test-a", Capability::OperationContract))
            .expect("first");
        let mut run = |refusal: fn() -> Refusal| {
            analyze_items(
                &engines,
                vec![refusing(refusal)],
                &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared fixture request admits")
        };

        let records = run(|| Refusal::RequiresBound);
        let settled = disposed(&records);
        assert_eq!(settled.kind, DispositionKind::Unsupported);
        assert_eq!(settled.backend, Some(BackendId::new("test-a")));
        let diagnostic = settled.diagnostic.as_ref().expect("a diagnostic");
        assert_eq!(
            diagnostic.code.to_string(),
            "unsupported_projection/unbounded-extent"
        );
        assert_eq!(
            diagnostic.payload,
            Payload::Unbounded {
                kind: Capability::OperationContract,
                candidate: BackendId::new("test-a"),
                modes: vec![Mode::Bounded],
                bound: None,
                operation_contract_bound: None,
            }
        );

        let records = run(|| Refusal::NotStatistical);
        assert_eq!(disposed(&records).kind, DispositionKind::InvalidRequest);
        assert_eq!(
            disposed(&records)
                .diagnostic
                .as_ref()
                .map(|d| d.code.to_string()),
            Some("invalid_capability/not-statistical".to_owned())
        );

        let records = run(|| {
            Refusal::InvalidRequest(CatalogCode::new(
                "invalid_runtime_input",
                "conflicting-identity",
            ))
        });
        let invalid = disposed(&records);
        assert_eq!(invalid.kind, DispositionKind::InvalidRequest);
        assert_eq!(invalid.backend, Some(BackendId::new("test-a")));
        assert_eq!(
            invalid
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.to_string()),
            Some("invalid_runtime_input/conflicting-identity".to_owned())
        );

        let records = run(|| {
            Refusal::Unsupported(CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            ))
        });
        assert_eq!(disposed(&records).kind, DispositionKind::Unsupported);

        let records = run(|| {
            Refusal::Unsupported(CatalogCode::new("unsupported_construct", "not-stochastic"))
        });
        assert_eq!(
            disposed(&records)
                .diagnostic
                .as_ref()
                .map(|diagnostic| diagnostic.code.to_string()),
            Some("unsupported_construct/not-stochastic".to_owned())
        );

        let records = run(|| {
            Refusal::Declined(
                ProofRefusalCause::IncompleteInput,
                DeclineCode::Fsl(fsl_foundation::Code::UnavailableObservation),
                CatalogCode::new("unavailable_observation", "missing-required-artifact"),
            )
        });
        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Declined {
                cause: ProofRefusalCause::IncompleteInput,
                ..
            })
        ));

        let wrong = CatalogCode::new("invalid_runtime_input", "wrong-value-kind");
        let records = analyze_items(
            &engines,
            vec![refusing(move || Refusal::Failed(wrong))],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        let terminal = records[0].terminal().expect("a terminal record");
        assert!(matches!(terminal.value(), TerminalValue::Failed));
        assert_eq!(terminal.diagnostic(), Some(wrong));
        assert_eq!(terminal.backend(), Some(&BackendId::new("test-a")));
    }
    /// FR-276-AC-4: the test engine settles the first item, then blocks on
    /// the second until the handle is cancelled from another thread. The
    /// first record is unchanged, the item still open settles `incomplete`
    /// with the cancellation cause, and a later item runs no work.
    #[trace("TC-757", "FR-276-AC-4")]
    #[test]
    fn a_cancel_settles_the_item_still_open_incomplete_and_keeps_the_settled_one() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        fn failed() -> EngineReport {
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        }
        fn item<'a>(
            index: usize,
            work: impl FnOnce(&Cancel) -> EngineReport + 'a,
        ) -> AnalyzeItem<'a> {
            AnalyzeItem::new(
                RequestIndex::new(index),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                work,
            )
        }
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let uncancelled = analyze_items(
            &engines,
            vec![item(0, |_| failed())],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        let cancel = Cancel::new();
        let (blocked, wait_for_block) = std::sync::mpsc::channel();
        let canceller = {
            let cancel = cancel.clone();
            std::thread::spawn(move || {
                wait_for_block
                    .recv_timeout(std::time::Duration::from_secs(10))
                    .expect("the second item blocked");
                cancel.cancel(CancelCause::Requested);
            })
        };
        let third_ran = std::cell::Cell::new(false);
        let items = vec![
            item(0, |_| failed()),
            item(1, move |cancel| {
                blocked.send(()).expect("the canceller waits");
                let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
                while !cancel.poll() {
                    assert!(
                        std::time::Instant::now() < deadline,
                        "the handle was never cancelled"
                    );
                    std::thread::yield_now();
                }
                failed()
            }),
            item(2, |_| {
                third_ran.set(true);
                failed()
            }),
        ];
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let records = analyze_items(
            &engines,
            items,
            &cancel,
            &exec,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        canceller.join().expect("the canceller finished");

        assert_eq!(records.len(), 3);
        assert_eq!(
            OutcomeItem::wire_from_terminal_using(
                records[0].terminal().expect("the actual item is terminal"),
                &mut output_admission,
            )
            .expect("the actual full terminal wire is admitted"),
            OutcomeItem::wire_from_terminal_using(
                uncancelled[0]
                    .terminal()
                    .expect("the control item is terminal"),
                &mut output_admission,
            )
            .expect("the control full terminal wire is admitted"),
        );
        for record in &records[1..] {
            assert!(matches!(
                record.terminal().map(TerminalRecord::value),
                Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source: CancelCause::Requested,
                }))
            ));
        }
        assert!(!third_ran.get());
    }
    /// FR-621-AC-37: an engine refusal that settles as a disposition, followed
    /// by a verdict-phase cancel, still yields a valid result-settled accounting.
    #[trace("FR-621-AC-37")]
    #[test]
    fn a_verdict_phase_cancel_after_a_disposition_refusal_keeps_result_accounting() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll(), "the item's last charge sees the cancel");
                EngineReport::Refused(Refusal::Unsupported(CatalogCode::new(
                    "unsupported_construct",
                    "not-yet-implemented",
                )))
            },
        );
        let records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }))
        ));
        let accounting = (*records[0].accounting).as_ref().expect("valid accounting");
        assert_eq!(
            accounting.settled_by(),
            fsl_replay::outcome::accounting::AccountingSettlement::Result
        );
        assert!(accounting.tool().is_some());
    }
    /// FR-621-AC-37: a cancellation observed after the engine ran settles the
    /// item incomplete but keeps the engine's limits and tool in its accounting.
    #[trace("FR-621-AC-37")]
    #[test]
    fn a_verdict_phase_cancel_keeps_the_engine_accounting() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                cancel.cancel(CancelCause::Requested);
                assert!(cancel.poll(), "the item's last charge sees the cancel");
                let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                    RequestIndex::new(0),
                    fsl_replay::outcome::accounting::AccountingSettlement::Result,
                );
                if let Ok(owner) = accounting.as_mut() {
                    owner.set_limit("max_states", 7).expect("a valid limit");
                }
                EngineReport::Accounted {
                    original: Box::new(EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    )))),
                    accounting: Box::new(accounting),
                }
            },
        );
        let records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert!(matches!(
            records[0].terminal().map(TerminalRecord::value),
            Some(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            }))
        ));
        let accounting = (*records[0].accounting).as_ref().expect("accounting");
        assert_eq!(accounting.configured_limit("max_states"), Some(7));
        assert!(accounting.tool().is_some());
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn protocol_report_wrappers_preserve_the_verdict_cancellation_snapshot() {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_model_intake::package_input;
        use fsl_replay::{
            CheckedSubject, ModelCheckOutcome, OwnedCheckItem, ProtocolCertificateRequest,
            ProtocolCheckSubject, SubjectPackage, SubjectRunLimits,
        };
        use fsl_semantics::model::intake::admit_unit;

        let request = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&request);
        let mut context = root.exec();
        let packages = package_input(
            std::iter::empty::<&[u8]>(),
            context.bounds(),
            context.builder(),
        )
        .expect("empty domain input");
        let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("test", "wrapped-verdict"),
            "wrapped-verdict.native",
            b"language \"ix:native\" edition \"1-draft\";
              profile v = \"filament.value.complete/v1\";
              function noop using v(): Boolean pure { true }",
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("fixture parses");
        let unit = fsl_forms::build_unit(&parsed).expect("fixture builds");
        let models = admit_unit(
            &unit.selections().models,
            &packages,
            limits.subject.normalization,
            context.bounds(),
            context.builder(),
        )
        .expect("fixture declares no model imports");
        let graph = fsl_semantics::check::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "wrapped-verdict".to_owned(),
            unit,
            models,
            Vec::new(),
            context.bounds(),
            context.builder(),
        )
        .expect("fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("fixture checks");
        let package = fsl_package::CheckedPackage::link(graph);
        let certificate = ProtocolCertificateRequest {
            subject: ProtocolCheckSubject {
                model: CheckedSubject {
                    package: SubjectPackage::Source {
                        package: &package,
                        read: None,
                    },
                    binding: fsl_replay::SubjectBinding {
                        universe_selectors: Vec::new(),
                        packages: &packages,
                        snapshots: &snapshots,
                        initial: Vec::new(),
                        universes: Vec::new(),
                    },
                    limits: limits.subject,
                    proof_bounds: Vec::new(),
                    reference_budget: None,
                },
                protocol: "unentered".to_owned(),
                over: fsl_eval::model_subject::ModelInstance {
                    population: filament_checked::key::DeclarationKey {
                        package: "wrapped-verdict".to_owned(),
                        node: "unused".to_owned(),
                    },
                    key: "unused".to_owned(),
                },
                roles: Vec::new(),
                capacities: Vec::new(),
                memory: Default::default(),
            },
            package_provision: Ok(None),
            temporal_clock_selections: &[],
            item: OwnedCheckItem::DeadlockFreedom,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
        };
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: limits.subject.emit.output_bytes,
            },
        );
        let record = fsl_replay::settle_protocol_verdict_before_diagnostics(
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: None,
                stats: fsl_replay::RunStats::default(),
            },
            fsl_replay::ProtocolSettlementRequest {
                limits: &fsl_replay::ModelCheckLimits::default(),
                certificate: &certificate,
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "analyze-test",
                        "stopped-verdict-must-not-demand-replay",
                    ),
                )),
            },
            &mut output_owner,
            &mut context,
        )
        .expect("the original verdict settles");
        let snapshot = record
            .verdict_cancellation()
            .expect("captured verdict snapshot");
        assert_eq!(snapshot.cause(), None);
        let report = EngineReport::Protocol(Box::new(record), None).with_accounting(
            fsl_replay::outcome::accounting::ItemAccounting::new(
                RequestIndex::new(0),
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            ),
        );
        let identity = fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "recording".to_owned(),
        };
        let report = report.with_recording_identity(Some(&identity));
        let role = filament_exact::Role::construct(
            "claim".to_owned(),
            context.bounds(),
            context.builder(),
        )
        .expect("a bounded claim role");
        let origin = filament_exact::Origin::construct(
            role,
            0,
            context.bounds(),
            context.builder(),
        )
        .expect("a bounded claim origin");
        let report = reference_output::consuming_use(
            report,
            fsl_package::occurrence_source::UseSourceRefusal::SizeOverflow,
            &OccurrenceKey::new(crate::test_ids::node_key(b"claim"), origin),
        );
        request.cancel(CancelCause::Deadline);
        assert!(request.poll());
        assert_eq!(request.tripped(), Some(CancelCause::Deadline));
        assert_eq!(verdict_cancellation(&report), Some(snapshot));
    }

    /// FR-276 Behavior: the operation reads the handle's `tripped()` cause. A
    /// handle cancelled after an item's last charge is not tripped, so that
    /// item's verdict stands.
    #[trace("TC-757", "FR-276-AC-4")]
    #[test]
    fn a_cancel_after_the_last_charge_leaves_the_verdict_standing() {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut output_admission = output_admission(output_limits);
        let failed = || {
            EngineReport::Refused(Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            )))
        };
        let mut engines = Engines::default();
        engines.with(engine_all("test-all")).expect("one engine");
        let cancel = Cancel::new();
        let item = AnalyzeItem::new(
            RequestIndex::new(0),
            Capability::OperationContract,
            Some(DeclarationFamily::StateModel),
            Mode::Bounded,
            "test-all",
            |cancel: &Cancel| {
                assert!(!cancel.poll(), "the item's last charge sees no cancel");
                cancel.cancel(CancelCause::Requested);
                failed()
            },
        );
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let records = analyze_items(
            &engines,
            vec![item],
            &cancel,
            &exec,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");

        assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        assert_eq!(cancel.tripped(), None);
        let expected = analyze_items(
            &engines,
            vec![AnalyzeItem::new(
                RequestIndex::new(0),
                Capability::OperationContract,
                Some(DeclarationFamily::StateModel),
                Mode::Bounded,
                "test-all",
                |_| failed(),
            )],
            &Cancel::new(),
            &crate::test_context::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared fixture request admits");
        assert_eq!(
            OutcomeItem::wire_from_terminal_using(
                records[0].terminal().expect("the actual item is terminal"),
                &mut output_admission,
            )
            .expect("the actual full terminal wire is admitted"),
            OutcomeItem::wire_from_terminal_using(
                expected[0]
                    .terminal()
                    .expect("the control item is terminal"),
                &mut output_admission,
            )
            .expect("the control full terminal wire is admitted"),
        );
    }
}
