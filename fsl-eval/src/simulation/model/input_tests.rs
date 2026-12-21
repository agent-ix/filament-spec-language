// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use super::{receiver_slots, ClauseBinder};
    use fsl_semantics::check::StateModelAssembly;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-940-AC-80")]
    fn guard_families_package_pending_retains_construct_and_guard() {
        let (bounds, storage) = crate::test_support::context();
        let admitted = fsl_package::test_support::admitted_guard_family_witness().unwrap();
        let model = fsl_semantics::model::state::StateModel::from_views(
            Vec::new(),
            filament_semantic_value::declaration::TypeEnvironment::default(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        );
        let mut preparation = fsl_package_read::input_preparation::InputPreparation::new(
            &bounds,
            &storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        let graph = admitted.resolved_graph();
        let keys = fsl_package_base::wire_id::WireGraph::try_with_operand_rows_native(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            &mut preparation,
        )
        .unwrap();
        let roots =
            fsl_package_read::TimedModelNodes::from_admitted_funded(&admitted, &mut preparation)
                .unwrap();
        let operations = model
            .operation_table(&std::collections::BTreeMap::new(), &bounds, &storage)
            .unwrap();
        let failure = fsl_package::BarePackage::new(&admitted)
            .direct_dense_tables(&model, &operations, &roots, &keys, &mut preparation)
            .unwrap_err();
        let pending = super::pending_timed_model(failure);
        let super::super::PendingPackageForm::Form { form, node } = pending else {
            panic!("family-specific pending result")
        };
        assert_eq!(form.name(), "timed-guard-families");
        assert_eq!(form, fsl_package::UnreadModelForm::TimedGuardFamilies);
        assert_eq!(node, admitted.resolved_graph().nodes[94].node_id);
    }

    pub(super) fn owner_fixture(
        profiles: &str,
        extra: &str,
    ) -> (
        fsl_package::CheckedPackage,
        fsl_semantics::model::intake::ModelPackageInput,
    ) {
        let (bounds, storage) = crate::test_support::context();
        let packages = fsl_model_intake::package_input(
            [
                include_bytes!("../../../../examples/config-version/model.semantic-ir.json")
                    .as_slice(),
            ],
            &bounds,
            &storage,
        )
        .unwrap();
        owner_fixture_with_packages(profiles, extra, packages)
    }

    pub(super) fn owner_fixture_with_packages(
        profiles: &str,
        extra: &str,
        packages: fsl_semantics::model::intake::ModelPackageInput,
    ) -> (
        fsl_package::CheckedPackage,
        fsl_semantics::model::intake::ModelPackageInput,
    ) {
        let checked = owner_fixture_for_model(profiles, extra, "example/config-version", &packages);
        (checked, packages)
    }

    pub(super) fn owner_fixture_for_model(
        profiles: &str,
        extra: &str,
        model: &str,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
    ) -> fsl_package::CheckedPackage {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        let (bounds, storage) = crate::test_support::context();
        let parser = fsl_cst::ParserContext::new();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n{profiles}\nmodel M = \"{model}\";\n{extra}\ninvariant Valid using v on M::ConfigVersion at current {{ self.versionNumber >= 0 }}\n"
        );
        let parsed = fsl_cst::parse(
            &parser,
            fsl_foundation::SourceIdentity::new("test", "owner-retention"),
            "owner-retention.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).unwrap();
        let models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            packages,
            ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .unwrap();
        let graph = fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "owner-retention".to_owned(),
            unit,
            models,
            Vec::new(),
            &bounds,
            &storage,
        )
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap();
        fsl_package::CheckedPackage::link(graph)
    }

    #[trace("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[test]
    fn actual_claim_context_keeps_equal_declarations_and_raw_formula_uses_distinct() {
        use crate::context::{EvalContext, StorageSettings};
        use crate::value::{CheckedPackageEvaluation, HoldsAtom};
        use filament_eval::StorageLimits;
        use filament_exact::{Bounds, Cancel, Value, ValueLimits};
        use filament_semantic_value::provenance::OccurrenceKey;
        let extra = "record Sample { ok: Boolean; }\n\
            temporal First using ep over (s: Sample) clock \"events\" on origin { holds(1 + 1 = 2) and holds(1 + 1 = 2) }\n\
            temporal Second using ep over (s: Sample) clock \"events\" on origin { holds(1 + 1 = 2) and holds(1 + 1 = 2) }\n";
        let (checked, _) = owner_fixture(
            "profile ep = \"filament.temporal.event-position.false-extension/v1\";",
            extra,
        );
        let clauses = checked.checked().temporal_clauses();
        assert_eq!(clauses.len(), 2);
        assert_eq!(clauses[0].identity(), clauses[1].identity());
        assert_ne!(clauses[0].claim(), clauses[1].claim());
        let filament_exact::ValueType::Composite(declaration) = &clauses[0].clause().over().1
        else {
            panic!("the actual checked over parameter names Sample");
        };
        let over = checked
            .checked()
            .scope()
            .types()
            .record(
                declaration.clone(),
                vec![(
                    "ok",
                    filament_exact::FieldValue::Present(Value::Boolean(false)),
                )],
                &crate::test_support::context().0,
                &crate::test_support::context().1,
            )
            .expect("the original type owner admits the Sample fixture");
        let objects = fsl_semantics::model::object_environment::ObjectEnvironment::default();
        let mut joins = fsl_package::NativeJoinBudget::new(0, 0);
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 1_000_000,
                decimal_digits: 1_000_000,
                scale_expansion: 1_000_000,
                text_input_bytes: 1_000_000,
                text_scalars: 1_000_000,
                normalized_scalars: 1_000_000,
                unit_edges: 1_000_000,
                value_occurrences: 1_000_000,
            },
            Cancel::new(),
        );
        let one_bit = Bounds::new(
            ValueLimits {
                integer_bits: 1,
                ..*bounds.limits()
            },
            Cancel::new(),
        );
        let storage = StorageLimits {
            pending_bytes: 1 << 30,
            builder_bytes: 1 << 30,
        };
        let settings = StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        };
        let mut locations = Vec::new();
        for clause in clauses {
            let claim = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
            for position in [1, 2] {
                let atom = HoldsAtom {
                    clause: clause.identity().clone(),
                    position,
                };
                let mut ctx = EvalContext::route_root(&bounds, storage, settings);
                let evaluation = checked
                    .evaluate_holds_for_use(
                        &atom,
                        crate::test_support::copy(&over),
                        &[],
                        &objects,
                        &mut ctx,
                        &claim,
                        &mut joins,
                    )
                    .expect("the authentic source owner supplies its original body");
                assert!(matches!(
                    evaluation.outcome,
                    filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
                        Value::Boolean(true)
                    ))
                ));
                // Completed evaluations carry no failure locus. Stop the same
                // use at an integer bound `1 + 1` exceeds, to observe its real
                // site.
                let mut stopped_ctx = EvalContext::route_root(&one_bit, storage, settings);
                let stopped = checked
                    .evaluate_holds_for_use(
                        &atom,
                        crate::test_support::copy(&over),
                        &[],
                        &objects,
                        &mut stopped_ctx,
                        &claim,
                        &mut joins,
                    )
                    .expect("the source callback retains its original stop");
                assert!(matches!(
                    stopped.outcome,
                    filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Stopped(
                        filament_exact::Stop::ValueLimit {
                            limit: filament_exact::LimitKind::IntegerBits,
                            ..
                        }
                    ))
                ));
                locations.push(
                    stopped
                        .location
                        .expect("the stopped dispatch retains its actual source site"),
                );
            }
        }
        for (index, location) in locations.iter().enumerate() {
            assert!(
                !locations[..index].contains(location),
                "equal declarations and uses retain their own source location"
            );
        }
        let wrong = OccurrenceKey::new(
            clauses[1].identity().clone(),
            crate::test_ids::origin("claim", u64::MAX),
        );
        let atom = HoldsAtom {
            clause: clauses[1].identity().clone(),
            position: 2,
        };
        let mut ctx = EvalContext::route_root(&bounds, storage, settings);
        assert!(
            matches!(
                checked.evaluate_holds_for_use(
                    &atom,
                    crate::test_support::copy(&over),
                    &[],
                    &objects,
                    &mut ctx,
                    &wrong,
                    &mut joins,
                ),
                Err(crate::value::TemporalUseFailure::Call(_))
            ),
            "a foreign occurrence never falls back to the first equal declaration"
        );
    }

    fn owner_request<'a>(
        input: super::ModelCheckInput<'a>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    ) -> super::super::ModelSimulationRequest<'a> {
        use fsl_semantics::model::observation::DocumentRef;
        super::super::ModelSimulationRequest {
            input,
            packages,
            snapshots,
            initial: vec![DocumentRef {
                authority: "test".into(),
                identity: "initial".into(),
            }],
            universes: vec![super::super::PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "example/config-version".into(),
                    node: "ix://example/config-version/config_history".into(),
                },
                keys: vec!["雪🙂ab".into(), "created".into()],
            }],
            limits: crate::simulation::model::SubjectRunLimits {
                normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(
                ),
                observation: fsl_semantics::model::observation::ObservationLimits::default(),
                expansion: super::super::ExpansionLimits {
                    max_candidates: 10000,
                },
                emit: fsl_package::EmitLimits::new(16_777_216),
            },
        }
    }

    fn owner_snapshots() -> fsl_semantics::model::observation::DocumentProvision {
        use fsl_semantics::model::observation::DocumentRef;
        let document = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "initial"},
            "observation": "current", "anchor": {"kind": "initialization", "name": "start"},
            "model": {"identity": "example/config-version"},
            "populations": [{"population": "ix://example/config-version/config_history", "complete": true,
                "objects": [{"key": "雪🙂ab", "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}}]}]
        });
        std::collections::BTreeMap::from([(
            DocumentRef {
                authority: "test".into(),
                identity: "initial".into(),
            },
            serde_json::to_vec(&document).unwrap(),
        )])
    }

    fn assert_runtime_catalog_owner(
        system: &super::super::ModelSystem<'_>,
        catalog: &fsl_package::ReferenceCatalog<'_>,
    ) {
        use fsl_semantics::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
        let owners = system.reference_normalized_models();
        assert!(std::ptr::eq(owners, catalog.snapshot_models().unwrap()));
        assert!(!catalog.declarations().is_empty());
        for declaration in catalog.declarations() {
            let owner = declaration.normalization_owner().unwrap();
            assert!(owners.iter().any(|actual| std::ptr::eq(actual, owner)));
            let (effective, universe) = system
                .reference_model()
                .reference_components(declaration.key())
                .unwrap();
            assert!(std::ptr::eq(effective, declaration.effective()));
            assert!(std::ptr::eq(universe, declaration.universe()));
            let before = owner.consumed(NormalizationLimitKind::WorkUnits);
            declaration
                .normalization_owner()
                .unwrap()
                .charge_reference_work(NormalizationChargePoint::ReferenceResult, 3)
                .unwrap();
            assert_eq!(
                owner.consumed(NormalizationLimitKind::WorkUnits),
                before + 3
            );
        }
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn source_and_admitted_runtime_catalogs_retain_original_preparation_owners() {
        use super::super::ModelSystem;
        use super::{ModelCheckInput, PackageModelInput};
        let (bounds, storage) = crate::test_support::context();
        let (checked, packages) = owner_fixture("", "");
        let snapshots = owner_snapshots();
        let input = ModelCheckInput::source(&checked);
        assert!(input.normalized_models().is_none());
        assert!(input.source_read.is_none());
        let source = crate::simulation::test_route::with_ctx(|ctx| {
            ModelSystem::new(owner_request(input, &packages, &snapshots), ctx)
        })
        .unwrap();
        assert!(source.input().reference_source_owner().is_some());
        let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
        let source_catalog = fsl_package::ReferenceCatalog::from_checked_model(
            &checked,
            source.reference_model(),
            &bounds,
            &storage,
        )
        .unwrap();
        assert_runtime_catalog_owner(&source, &source_catalog);
        assert!(source_catalog.package().is_none());

        let request = fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(16_777_216));
        let emission = fsl_package::emit(&checked, &request).unwrap();
        let read = fsl_package::read_evaluation_emission(
            &checked,
            &emission,
            fsl_semantics::library::LibraryName::new(checked.checked().package_name().to_owned())
                .unwrap(),
            &packages,
            fsl_package::V2ReadLimits::bounded(16_777_216),
            fsl_package::EmitLimits::new(16_777_216),
            fsl_package::SourceWitnessSupplier::new(&emission),
        )
        .unwrap();
        let identities =
            fsl_package::identity_rows(&emission, read.admitted(), &bounds, &storage).unwrap();
        let equality =
            fsl_package::equality_witness(&emission, read.admitted(), &bounds, &storage).unwrap();
        let identity_bytes = identities
            .to_bytes(read.admitted(), &bounds, &storage)
            .unwrap();
        let equality_bytes = equality
            .to_bytes(read.admitted(), &bounds, &storage)
            .unwrap();
        let identities =
            fsl_package::ReadIdentityRows::read(&identity_bytes, read.admitted(), &mut joins)
                .unwrap();
        let equality = fsl_package::ReadEqualityRows::read(
            &equality_bytes,
            read.admitted(),
            &bounds,
            &storage,
        )
        .unwrap();
        let bare = fsl_package::BarePackage::new(read.admitted())
            .with_canonical_bytes(read.canonical_bytes())
            .with_supply(
                fsl_package::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut joins,
            )
            .unwrap();
        let prepared = PackageModelInput::of_bounded(
            &bare,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            joins.bounds(),
            joins.storage(),
        )
        .unwrap();
        let input = prepared.input();
        assert!(input.package_owner().is_some());
        let owners = input.normalized_models().unwrap().clone();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            prepared
                .refinement_model()
                .shared_normalized_models()
                .unwrap()
        ));
        let admitted = crate::simulation::test_route::with_ctx(|ctx| {
            ModelSystem::new(owner_request(input, &packages, &snapshots), ctx)
        })
        .unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            admitted.input().normalized_models().unwrap()
        ));
        let admitted_catalog = fsl_package::ReferenceCatalog::from_admitted_model(
            read.admitted(),
            admitted.reference_model(),
            &bounds,
            &storage,
        )
        .unwrap();
        assert_runtime_catalog_owner(&admitted, &admitted_catalog);
        assert!(std::ptr::eq(
            admitted_catalog.package().unwrap(),
            read.admitted()
        ));
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        crate::simulation::test_route::with_ctx(|ctx| {
            let source_initial = &source
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0];
            let admitted_initial = &admitted
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0];
            assert_eq!(
                source.state_key(source_initial, identity, ctx).unwrap(),
                admitted.state_key(admitted_initial, identity, ctx).unwrap()
            );
            assert!(source
                .invariant_findings_at(source_initial, ctx)
                .unwrap()
                .is_empty());
            assert!(admitted
                .invariant_findings_at(admitted_initial, ctx)
                .unwrap()
                .is_empty());
        });
        let mut mixed = prepared.input();
        mixed.types = source.input().types;
        assert!(mixed.package_owner().is_none());
        let mut mixed = source.input().clone();
        mixed.types = admitted.input().types;
        assert!(mixed.reference_source_owner().is_none());
        let mut mixed = prepared.input();
        mixed.normalized_models = source.input().normalized_models().cloned();
        assert!(mixed.package_owner().is_none());
    }

    #[trace("FR-940-AC-61", "FR-621-AC-31")]
    #[test]
    fn source_runtime_owner_and_available_invariant_survive_graph_only_emission() {
        let extra = "record Sample { ok: Boolean; }\ntemporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";
        let (checked, packages) = owner_fixture(
            "profile ep = \"filament.temporal.event-position.false-extension/v1\";",
            extra,
        );
        let request = fsl_package::EmitRequest::new(fsl_package::EmitLimits::new(16_777_216));
        let fsl_package::AnalysisEmission::GraphOnly { graph, refusal } =
            fsl_package::emit(&checked, &request.selections(&[]).analysis())
        else {
            panic!("only the unrelated temporal clock selection is unavailable")
        };
        assert_eq!(graph.unavailable().len(), 1);
        let original_nodes = graph.graph().keys().to_vec();
        let snapshots = owner_snapshots();
        let system = crate::simulation::test_route::with_ctx(|ctx| {
            super::super::ModelSystem::new(
                owner_request(
                    super::ModelCheckInput::source(&checked),
                    &packages,
                    &snapshots,
                ),
                ctx,
            )
        })
        .unwrap();
        let mut joins = fsl_package::NativeJoinBudget::new(10_000_000, 10_000_000);
        let catalog = fsl_package::ReferenceCatalog::from_checked_model(
            &checked,
            system.reference_model(),
            &bounds,
            &storage,
        )
        .unwrap();
        assert_runtime_catalog_owner(&system, &catalog);
        assert!(system.input().source_read.is_none());
        assert!(crate::simulation::test_route::with_ctx(|ctx| {
            let initial = &system
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0];
            system
                .invariant_findings_at(initial, ctx)
                .unwrap()
                .is_empty()
        }));
        assert_eq!(graph.graph().keys(), original_nodes);
        assert_eq!(graph.unavailable().values().next().unwrap(), &refusal);
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn shared_prepared_owners_do_not_authenticate_another_runtime_observation() {
        use super::super::ModelSystem;
        let (checked, packages) = owner_fixture("", "");
        let snapshots = owner_snapshots();
        let mut input = super::ModelCheckInput::source(&checked);
        input
            .prepare_normalized_models(
                &packages,
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
                &crate::test_support::context().0,
                &crate::test_support::context().1,
            )
            .unwrap();
        let owners = input.normalized_models().unwrap().clone();
        let request = owner_request(input, &packages, &snapshots);
        let first = crate::simulation::test_route::with_ctx(|ctx| {
            ModelSystem::new_probability_worker(request.clone(), ctx)
        })
        .unwrap();
        let second = crate::simulation::test_route::with_ctx(|ctx| {
            ModelSystem::new_probability_worker(request, ctx)
        })
        .unwrap();
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            first.input().normalized_models().unwrap()
        ));
        assert!(std::sync::Arc::ptr_eq(
            &owners,
            second.input().normalized_models().unwrap()
        ));
        let observed = crate::simulation::test_route::with_ctx(|ctx| {
            let initial = &first
                .initial_states(ctx)
                .expect("the fixture native initial domain constructs")[0];
            first.observe(initial.state(), ctx)
        })
        .unwrap();
        assert!(std::ptr::eq(
            first.observation_environment(&observed).unwrap(),
            observed.environment()
        ));
        assert!(second.observation_environment(&observed).is_none());
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn prepared_source_runtime_keeps_implicit_source_package_and_checked_clock_data() {
        let extra = "dimension Time; unit ms : Time = rational(1, 1); time Call dense unit ms;\nobject Call { x: Clock; }\n";
        let (checked, packages) =
            owner_fixture("profile t = \"filament.temporal.complete/v1\";", extra);
        let mut input = super::ModelCheckInput::source(&checked);
        assert!(!input.source_packages.is_empty());
        assert!(!input.timed_models.is_empty());
        input
            .prepare_normalized_models(
                &packages,
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
                &crate::test_support::context().0,
                &crate::test_support::context().1,
            )
            .unwrap();
        let owners = input.normalized_models().unwrap();
        let source_package = &checked.source_packages()[0];
        let source_owner = owners
            .iter()
            .find(|owner| owner.view().model_selection() == &source_package.model_selection)
            .unwrap();
        let (bounds, storage) = crate::test_support::context();
        let scoped = fsl_semantics::model::state::StateModel::from_prepared_models(
            &[] as &[filament_checked::model::domain_package::DomainPackageRef],
            input.types.checked_copy(&bounds, &storage).unwrap(),
            owners,
        )
        .unwrap();
        assert!(std::sync::Arc::ptr_eq(
            owners,
            scoped.shared_normalized_models().unwrap()
        ));
        assert!(scoped
            .object_type_identities_for_package(&source_package.model_selection.identity)
            .is_some());
        assert!(scoped
            .object_type_identities_for_package("example/config-version")
            .is_none());
        assert!(source_owner
            .view()
            .type_identities()
            .keys()
            .any(|key| key.node.ends_with("/Call")));
        assert!(std::ptr::eq(
            input.clock_declarations.unwrap(),
            checked.clock_declaration_table()
        ));
        assert!(input.reference_source_owner().is_some());
    }

    /// FR-940-AC-11, FR-156: a package term gives frame slots to the binders
    /// it reads and the next slots to the variables it introduces, so the
    /// receiver is the slot of the `over` binder (and, for a guard, of the
    /// trigger binder), whatever number that is.
    #[trace("TC-3034", "FR-940-AC-11")]
    #[test]
    fn the_receiver_slots_follow_the_binder_a_term_reads() {
        let binders = [(0, ClauseBinder::Trigger), (1, ClauseBinder::Capture(0))];
        assert_eq!(
            receiver_slots(&binders, |b| b == ClauseBinder::Over),
            Vec::<usize>::new()
        );
        assert_eq!(
            receiver_slots(&binders, |b| matches!(
                b,
                ClauseBinder::Over | ClauseBinder::Trigger
            )),
            [0]
        );
        let binders = [(2, ClauseBinder::Over), (3, ClauseBinder::Trigger)];
        assert_eq!(receiver_slots(&binders, |b| b == ClauseBinder::Over), [2]);
        assert_eq!(
            receiver_slots(&binders, |b| matches!(
                b,
                ClauseBinder::Over | ClauseBinder::Trigger
            )),
            [2, 3]
        );
    }
}
