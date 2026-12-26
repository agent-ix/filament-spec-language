// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod tests {
    use fsl_package_read::reader_protocol_projection::*;
    use std::collections::BTreeMap;

    use filament_checked::node::NodeKind;
    use filament_contract_model::{CheckedBodyLocationOrigin, CheckedTerm};
    use filament_exact::ValueType;

    use ix_trace_rs::trace;

    /// One event-position clock selection per temporal clause of `checked`.
    fn event_clocks(
        checked: &crate::CheckedPackage,
        authority: &str,
    ) -> Vec<crate::emit::TemporalClockSelection> {
        let record = checked.checker_record();
        let clauses = checked.checked().temporal_clauses().iter();
        clauses
            .map(|clause| {
                crate::emit::temporal_clock_selection(
                    record.source().clone(),
                    crate::emit::tests::temporal_span(record, clause),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: authority.into(),
                    },
                )
            })
            .collect()
    }

    #[trace("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67", "FR-531-AC-69")]
    #[test]
    fn rooted_conditions_keep_claim_regions_and_raw_formula_visits() {
        let (bounds, storage) = crate::emit::tests::execution();
        use filament_contract_model::{CheckedUseLocationRoot, CheckedUseLocationSlot};
        use filament_semantic_value::provenance::OccurrenceKey;
        let (text, checked) = crate::emit::tests::package_from_text_prepared(
        "profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         record Counter { ok: Boolean; }\n\
         temporal A using t over (c: Counter) clock \"events\" on origin { holds( c.ok ) and holds(c.ok) }\n\
         temporal B using t over (c: Counter) clock \"events\" on origin { holds(c.ok) and holds( c.ok ) }\n",
    );
        let selections = event_clocks(&checked, "sequence");
        let emission = crate::original_source_operation(&checked)
            .unwrap()
            .emit(&crate::EmitRequest::fixture().selections(&selections))
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic consuming rows admit: {other:?}"),
        };
        let identities = fsl_package_read::source_read::identity_rows::identity_rows(
            &emission, &admitted, &bounds, &storage,
        )
        .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let names = admitted.temporal_clause_names().unwrap();
        assert_eq!(names.len(), 2);
        let graph =
            fsl_package_read::internal::read::wire_graph(&admitted, &bounds, &storage).unwrap();
        let mut regions = Vec::new();
        for name in names {
            let claim = OccurrenceKey::new(
                graph.key(&name.declaration, &bounds, &storage).unwrap(),
                filament_exact::Origin::construct(
                    filament_exact::Role::construct("claim".to_owned(), &bounds, &storage)
                        .expect("a role"),
                    name.occurrence,
                    &bounds,
                    &storage,
                )
                .expect("an origin"),
            );
            let subject = fsl_package_read::checked_views::temporal_subject(
                &admitted,
                &name.declaration,
                &bounds,
                &storage,
            )
            .unwrap();
            for (position, formula) in subject
                .expect("the generous fixture allowance admits")
                .formula_graph()
                .iter()
                .enumerate()
                .filter(|(_, formula)| {
                    formula.kind() == Some(fsl_package_read::checked_views::FormulaOperation::Holds)
                })
            {
                let root = CheckedUseLocationRoot {
                    declaration: name.declaration.clone(),
                    occurrence: name.occurrence,
                    slot: CheckedUseLocationSlot::Holds {
                        formula_ordinal: u64::try_from(position).unwrap(),
                    },
                };
                let expected = admitted
                    .checked_term_data()
                    .unwrap()
                    .use_locations
                    .as_ref()
                    .unwrap()
                    .iter()
                    .find(|row| row.root == root && row.visit == 0)
                    .unwrap();
                let term = package
                    .project_holds_for_use(&claim, position, &bounds, &storage)
                    .unwrap();
                let projection = term.projection();
                let location = projection.location(projection.root()).unwrap();
                let region = projection
                    .source_at_location(&package, location, &bounds, &storage)
                    .unwrap()
                    .unwrap();
                assert_eq!(
                    region,
                    fsl_package_read::internal::read::source_region(&expected.region).unwrap()
                );
                assert_eq!(
                    projection.nodes[projection.root()]
                        .occurrence
                        .as_ref()
                        .unwrap()
                        .origin()
                        .ordinal(),
                    expected.occurrence.ordinal
                );
                let empty =
                    filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
                let refusal = package
                    .project_holds_for_use(&claim, position, &bounds, &empty)
                    .err()
                    .expect("source projection needs live storage");
                assert!(matches!(
                    refusal.stop(),
                    Some(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
                    ))
                ));
                let mut whole = None;
                package
                    .visit_temporal_atom_sources_bounded(
                        &claim,
                        position,
                        &bounds,
                        &storage,
                        |source| {
                            whole = Some(source.region);
                            false
                        },
                    )
                    .unwrap();
                let whole = whole.unwrap();
                let formula_row = admitted
                    .checked_term_data()
                    .unwrap()
                    .use_locations
                    .as_ref()
                    .unwrap()
                    .iter()
                    .find(|row| {
                        row.root.declaration == name.declaration
                            && row.root.occurrence == name.occurrence
                            && row.root.slot == CheckedUseLocationSlot::Formula
                            && row.visit == u64::try_from(position).unwrap()
                    })
                    .unwrap();
                assert_eq!(formula_row.application, *formula.node);
                assert_eq!(
                    whole,
                    fsl_package_read::internal::read::source_region(&formula_row.region).unwrap()
                );
                assert!(text[usize::try_from(whole.start()).unwrap()
                    ..usize::try_from(whole.end()).unwrap()]
                    .starts_with("holds("));
                regions.push(whole);
            }
        }
        assert_eq!(regions.len(), 4);
        assert!(
            regions.windows(2).all(|pair| pair[0] != pair[1]),
            "equal nodes retain distinct authored use regions"
        );
    }

    #[trace("FR-531-AC-71", "FR-265-AC-3")]
    #[test]
    fn rooted_control_positions_do_not_supply_missing_source_locations() {
        let (bounds, storage) = crate::emit::tests::execution();
        use filament_semantic_value::provenance::OccurrenceKey;
        let (_, checked) = crate::emit::tests::package_from_text_prepared(
            r#"profile t = "filament.temporal.event-position.false-extension/v1";
record Counter { ok: Boolean; }
temporal A using t over (c: Counter) clock "events" on origin { holds(if c.ok then c.ok else false) }
"#,
        );
        let selections = event_clocks(&checked, "sequence");
        let emission = crate::original_source_operation(&checked)
            .unwrap()
            .emit(&crate::EmitRequest::fixture().selections(&selections))
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("authentic consuming rows admit: {other:?}"),
        };
        let identities = fsl_package_read::source_read::identity_rows::identity_rows(
            &emission, &admitted, &bounds, &storage,
        )
        .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let name = &admitted.temporal_clause_names().unwrap()[0];
        let graph =
            fsl_package_read::internal::read::wire_graph(&admitted, &bounds, &storage).unwrap();
        let claim = OccurrenceKey::new(
            graph.key(&name.declaration, &bounds, &storage).unwrap(),
            filament_exact::Origin::construct(
                filament_exact::Role::construct("claim".to_owned(), &bounds, &storage)
                    .expect("a role"),
                name.occurrence,
                &bounds,
                &storage,
            )
            .expect("an origin"),
        );
        let subject = fsl_package_read::checked_views::temporal_subject(
            &admitted,
            &name.declaration,
            &bounds,
            &storage,
        )
        .unwrap();
        let position = subject
            .expect("the generous fixture allowance admits")
            .formula_graph()
            .iter()
            .position(|formula| {
                formula.kind() == Some(fsl_package_read::checked_views::FormulaOperation::Holds)
            })
            .unwrap();
        let term = package
            .project_holds_for_use(&claim, position, &bounds, &storage)
            .unwrap();
        let projection = term.projection();
        let root = projection.root();
        assert!(matches!(projection.kind(root), Some(NodeKind::If { .. })));
        assert_eq!(projection.runtime_position(root), Some(0));
        assert_eq!(projection.location(root), None);
        let mut controls = admitted.resolved_graph().nodes.iter().filter(|node| {
            matches!(&node.body, CheckedTerm::Application { operation, .. }
            if operation.identity() == Some("filament.op.control.if"))
        });
        let control = controls.next().unwrap();
        assert!(controls.next().is_none());
        let mut original = control.occurrences.iter().filter(|occurrence| {
            occurrence.role == filament_contract_model::CheckedOccurrenceRole::Expression
        });
        let original = original.next().unwrap();
        let occurrence = projection.occurrence(root).unwrap();
        assert_eq!(
            occurrence.node(),
            &graph.key(&control.node_id, &bounds, &storage).unwrap()
        );
        assert_eq!(occurrence.origin().role().as_str(), "expression");
        assert_eq!(occurrence.origin().ordinal(), original.ordinal);
        assert_eq!(projection.nodes[root].selected_region, None);
        let mut positions = projection
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(node, _)| {
                projection
                    .runtime_position(node)
                    .map(|position| (position, node))
            })
            .collect::<Vec<_>>();
        positions.sort_unstable();
        for (expected, (position, _)) in positions.into_iter().enumerate() {
            assert_eq!(position, expected);
        }
        let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        let refusal = package
            .project_holds_for_use(&claim, position, &bounds, &empty)
            .err()
            .expect("source projection needs live storage");
        assert!(matches!(
            refusal.stop(),
            Some(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
            ))
        ));
    }

    /// Source-emitted population parameters retain their exact optional maximum.
    #[trace("FR-945-AC-1", "FR-650-AC-1", "FR-1039-AC-11")]
    #[test]
    fn admitted_population_parameter_types_preserve_absence_zero_and_maximum() {
        let (bounds, storage) = crate::emit::tests::execution();
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        let mut model: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../tests/fixtures/spine-model.semantic-ir.json"
        ))
        .unwrap();
        model["constructs"].as_array_mut().unwrap().push(serde_json::json!({
        "kind": {"module": "acme/orders", "name": "population"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {}, "meaning": "filament.meaning.model.population/v1"},
    }));
        model["populations"] = serde_json::json!([{
            "identity": "ix://acme/orders/widgets",
            "displayName": "ix://acme/orders/widgets",
            "kind": {"module": "acme/orders", "name": "population"},
            "members": ["ix://acme/orders/Widget"],
            "extent": "closed",
            "origin": {"generated": {"generatorIdentity": "ix://acme/orders/widgets", "generatorVersion": "1.0.0", "inputIdentities": ["ix://acme/orders/widgets"]}},
        }]);
        let model = crate::emit::tests::wire_bytes(&model).unwrap();
        let packages = crate::emit::tests::model_input([model.as_slice()]).unwrap();
        let text = "language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.model.complete/v1\";\n\
                profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
                model M = \"acme/orders\";\n\
                record Counter { level: Int[0, 9]; }\n\
                function unbounded using v(p: Population<M::Widget>): Boolean pure { true }\n\
                function zero using v(p: Population<M::Widget>[0]): Boolean pure { true }\n\
                function maximum using v(p: Population<M::Widget>[18446744073709551615]): Boolean pure { true }\n\
                function reference using v(p: Reference<M::Widget>): Boolean pure { true }\n\
                function population using v(p: Population<M::Widget>[0]): Population<M::Widget>[0] pure { p }\n\
                function tally using v(p: Population<M::Gadget>[1]): Integer pure { size(allInstances<M::Gadget>(p)) }\n\
                temporal C using t over (c: Counter) clock \"sensor\" on origin { always[0,5] holds(size(allInstances<M::Widget>(M::widgets)) >= 0) }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("agent-ix", "test:population-projection"),
            "population.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert_eq!(parsed.diagnostics(), []);
        let raw = parsed.source().reference().clone();
        let unit = fsl_forms::build_unit(&parsed).unwrap();
        let models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .unwrap();
        let declarations = fsl_semantics::check::PackageDeclarations::assemble(
            raw,
            "pkg".to_owned(),
            unit,
            models,
            Vec::new(),
            &bounds,
            &storage,
        )
        .unwrap();
        let (graph, owner) = crate::emit::tests::check_prepared(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap();
        let checked = crate::link_prepared(graph, owner).unwrap();
        let clocks = event_clocks(&checked, "population-sequence");
        let emission = crate::original_source_operation(&checked)
            .unwrap()
            .emit(&crate::EmitRequest::fixture().selections(&clocks))
            .unwrap();
        let mut evidence = emission.evidence().clone();
        evidence
            .insert_domain_package_document("acme/orders", model.as_slice())
            .unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            &evidence,
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("source-emitted package must be admitted: {other:?}"),
        };
        let identities = fsl_package_read::source_read::identity_rows::identity_rows(
            &emission, &admitted, &bounds, &storage,
        )
        .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let clause = &emission.temporal_rows().clauses()[0].declaration;
        let subject =
            fsl_package_read::checked_views::temporal_subject(&admitted, clause, &bounds, &storage)
                .unwrap();
        let position = subject
            .expect("the generous fixture allowance admits")
            .formula_graph()
            .iter()
            .position(|entry| {
                entry.kind() == Some(fsl_package_read::checked_views::FormulaOperation::Holds)
            })
            .unwrap();
        let key = fsl_package_read::internal::read::wire_graph(&admitted, &bounds, &storage)
            .unwrap()
            .key(clause, &bounds, &storage)
            .unwrap();
        let condition = package
            .project_holds(&key, position, &bounds, &storage)
            .unwrap();
        assert!(condition.projection().nodes.iter().any(|node| matches!(&node.kind, NodeKind::NamedPopulation { population, .. } if population.package == "acme/orders" && population.node == "ix://acme/orders/widgets")), "the condition reads the checked population declaration through its authoritative catalog");
        for (name, maximum) in [
            ("unbounded", None),
            ("zero", Some(0)),
            ("maximum", Some(u64::MAX)),
        ] {
            let projection = package
                .project_function(name, &bounds, &storage)
                .unwrap()
                .unwrap();
            assert_eq!(
                projection.selected_function().unwrap().parameters[0].value_type,
                ValueType::Population(maximum),
                "{name}"
            );
        }
        let projection = package
            .project_function("population", &bounds, &storage)
            .unwrap()
            .unwrap();
        assert_eq!(
            projection.selected_function().unwrap().result_type,
            &ValueType::Population(Some(0))
        );
        let projection = package
            .project_function("tally", &bounds, &storage)
            .unwrap()
            .unwrap();
        assert_eq!(
            projection.selected_function().unwrap().result_type,
            &ValueType::Integer
        );
        let projection = package
            .project_function("reference", &bounds, &storage)
            .unwrap()
            .unwrap();
        assert_eq!(
            &projection.selected_function().unwrap().parameters[0].value_type,
            &checked
                .checked()
                .functions()
                .callable("reference")
                .unwrap()
                .parameters()[0]
                .1,
            "the package retains the source-selected object identity"
        );
        let selected = fsl_semantics::model::observation::DocumentRef {
            authority: "agent-ix".to_owned(),
            identity: "test:population-snapshot".to_owned(),
        };
        let snapshot = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": selected.authority, "identity": selected.identity},
        "observation": "current",
        "model": {"identity": "acme/orders"},
        "populations": [{"population": "ix://acme/orders/widgets", "complete": true, "objects": []}],
    }))
    .unwrap();
        let provision = BTreeMap::from([(selected.clone(), snapshot.clone())]);
        let limits = fsl_semantics::model::observation::ObservationLimits::default();
        let model_limits = fsl_semantics::model::accounting::ModelNormalizationLimits::default();
        let documents = fsl_package_read::ModelDocuments {
            packages: &packages,
            limits: model_limits,
        };
        let snapshot_provision = || fsl_package_read::SnapshotProvision {
            snapshots: &provision,
            selected: &selected,
            limits,
        };
        let (objects, usage, views) = package
            .admit_call_snapshot_with_views(documents, snapshot_provision(), &bounds, &storage)
            .unwrap();
        let (legacy_objects, legacy_usage) = package
            .admit_call_snapshot(documents, snapshot_provision(), &bounds, &storage)
            .unwrap();
        assert_eq!(usage, legacy_usage);
        assert_eq!(usage.document_bytes, u64::try_from(snapshot.len()).unwrap());
        assert_eq!(
            objects.population_completeness(),
            legacy_objects.population_completeness()
        );
        assert!(
            objects.population_complete(&fsl_semantics::model::key::PopulationKey::decode(
                "ix://acme/orders/widgets".to_owned()
            ))
        );
        assert_eq!(views.len(), 1);
        assert_eq!(views[0].model_selection().identity, "acme/orders");
        let ValueType::Reference(expected) = &checked
            .checked()
            .functions()
            .callable("reference")
            .unwrap()
            .parameters()[0]
            .1
        else {
            panic!("the source parameter is a reference");
        };
        assert!(
            views[0]
                .type_identities()
                .values()
                .any(|identity| identity == expected),
            "retained views preserve the source-selected effective identity"
        );
        let empty_rows = crate::ReadIdentityRows::of_rows(
            &admitted,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let without_identities = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &empty_rows,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        assert!(
            matches!(
                without_identities.project_function("zero", &bounds, &storage),
                Err(crate::BareSelectionFailure::FunctionParameterType { position: 0, .. })
            ),
            "population projection requires the selected object identity witness"
        );
    }

    /// Real emitted bytes exercise the consumer's lending-cursor boundary;
    /// exhaustion returns a typed fault instead of a partly located function.
    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn compact_body_projection_reconstructs_paths_and_refuses_exhaustion() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { (x + 1) * (x - 2) }\n",
        );
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let emission = crate::emit(&checked, &request).unwrap();
        let package = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the authentic emitted body must read: {other:?}"),
        };
        let rows = &package.checked_term_data().unwrap().body_locations;
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let locations =
            reconstructed_body_locations(&package, function, &bounds, &storage).unwrap();
        let mut paths: Vec<_> = locations
            .values()
            .flatten()
            .map(|row| row.location.path())
            .collect();
        paths.sort();
        assert_eq!(paths, vec![vec![], vec![0], vec![1]]);
        let none = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        assert!(
            reconstructed_body_locations(&package, function, &bounds, &none).is_err(),
            "a refused cursor must fail the whole projection boundary"
        );
        assert_eq!(none.live(), 0);
    }

    /// Project `name` of `source` through the unpaid reader route and return
    /// the sorted paths of the applications it locates, beside the sorted
    /// paths the admitted cursor reads for the same function with no limit.
    fn unpaid_and_admitted_body_paths(
        source: &str,
        name: &str,
    ) -> (Vec<Vec<usize>>, Vec<Vec<usize>>) {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = crate::emit::tests::package_from_text(source);
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let emission = crate::emit(&checked, &request).unwrap();
        let admitted = match filament_contract_model::read_checked_package(
            emission.package().bytes(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the authentic emitted body must read: {other:?}"),
        };
        let identities = fsl_package_read::source_read::identity_rows::identity_rows(
            &emission, &admitted, &bounds, &storage,
        )
        .unwrap();
        let package = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .unwrap();
        let projection = package
            .project_function(name, &bounds, &storage)
            .unwrap()
            .unwrap();
        let mut located: Vec<Vec<usize>> = projection
            .located_applications()
            .map(|(location, _)| location.path())
            .collect();
        located.sort();

        let rows = &admitted.checked_term_data().unwrap().body_locations;
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &rows[0].location.origin;
        let mut cursor = admitted
            .body_locations_with_native_budget(function, &bounds, &storage)
            .unwrap();
        let mut read = Vec::new();
        while let Some(view) = cursor.next_location().unwrap() {
            read.push(
                view.path
                    .iter()
                    .map(|ordinal| match ordinal {
                        filament_contract_model::CheckedKeyOrdinal::Safe(value) => {
                            usize::try_from(*value).unwrap()
                        }
                        other => panic!("a small body has safe ordinals: {other:?}"),
                    })
                    .collect(),
            );
        }
        read.sort();
        (located, read)
    }

    /// FSpec FR-322-AC-539/540: the unpaid route's reconstruction allowance
    /// follows option values, so a body under `Some(..)` is projected with
    /// every application located. The first source is FSpec's BL-PS01 producer
    /// vector; the second puts most of the walk below two option values.
    #[trace("FSpec-FR-322-AC-539", "FSpec-FR-322-AC-540")]
    #[test]
    fn an_option_body_projects_with_every_application_located() {
        let vectors: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file(
                "proposals/checked-package-v2/checked-term-data-vectors.json",
            )
            .expect("the FSpec checked-term-data vectors are published"),
        )
        .expect("the FSpec checked-term-data vectors are JSON");
        let vector = vectors["body_locations"]["producer_expectations"]
            .as_array()
            .and_then(|rows| {
                rows.iter()
                    .find(|row| row["id"] == "BL-PS01-nested-option-record-tuple")
            })
            .expect("the nested option producer vector is marked");
        let (located, read) =
            unpaid_and_admitted_body_paths(vector["source"].as_str().unwrap(), "nested");
        assert_eq!(
            located.len() as u64,
            vector["expected_rows"].as_u64().unwrap()
        );
        assert_eq!(located, read);

        let fields: Vec<String> = (0..64).map(|n| format!("f{n}: Integer;")).collect();
        let values: Vec<String> = (1..64).map(|n| format!("f{n}: x")).collect();
        let source = format!(
            "record Wide {{ {} }}\n\
         function wide using v(x: Integer): Option<Option<Wide>> pure \
         {{ Some(Some(Wide {{ f0: x + 1, {} }})) }}\n",
            fields.join(" "),
            values.join(", ")
        );
        let (located, read) = unpaid_and_admitted_body_paths(&source, "wide");
        assert_eq!(located.len(), 1);
        assert_eq!(located, read);
    }

    /// FSpec FR-322-AC-659: a map value is part of the function-body walk,
    /// and the emitted rows and reader projection agree with Contract IR's
    /// cursor for an application inside a map literal.
    #[trace("FSpec-FR-322-AC-659")]
    #[test]
    fn a_map_value_body_emits_and_projects_the_cursor_rows() {
        let source = "function m using v(a: Integer, x: Integer): Map<Integer, Integer> pure \
                  { map[a -> x + 1] }\n";
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let (_, checked) = crate::emit::tests::package_from_text(source);
        let emission = crate::emit(&checked, &request).unwrap();
        let wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        let body_rows = &wire["checked_term_data"]["body_locations"];
        let emitted = body_rows.as_array().expect("the map body has rows").len();
        let (located, read) = unpaid_and_admitted_body_paths(source, "m");
        assert_eq!(read.len(), 1);
        assert_eq!(emitted, read.len());
        assert_eq!(located, read);
    }

    /// Pins the sole producer byte-stability exception required by FSpec
    /// FR-322-AC-659.
    #[trace("FSpec-FR-322-AC-659")]
    #[test]
    fn map_value_body_location_bytes_are_pinned() {
        let source = "function m using v(a: Integer, x: Integer): Map<Integer, Integer> pure \
                  { map[a -> x + 1] }\n";
        let (_, checked) = crate::emit::tests::package_from_text(source);
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let emission = crate::emit(&checked, &request).unwrap();
        let wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        let body_rows = serde_json::to_vec(&wire["checked_term_data"]["body_locations"])
            .expect("body rows serialize deterministically");
        assert_eq!(body_rows, br#"[{"application":{"ordinal":0,"package":"pkg","path":["expression","binary",{"node":4},{"node":0},"1","filament.op.integer.add","binary",{"node":0},{"node":0}]},"location":{"down":[1],"origin":{"function":{"ordinal":0,"package":"pkg","path":["m"]},"index":0,"kind":"function_body","name":"m"},"up":0},"occurrence":{"ordinal":0,"role":"expression"},"term_ordinal":0}]"#);
    }

    /// Non-map output remains byte-for-byte equal to main's producer output.
    #[trace("FSpec-FR-322-AC-659")]
    #[test]
    fn body_without_map_keeps_main_body_location_bytes() {
        let no_map = "function n using v(x: Integer): Integer pure { x + 1 }\n";
        let (_, checked) = crate::emit::tests::package_from_text(no_map);
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let emission = crate::emit(&checked, &request).unwrap();
        let wire: serde_json::Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        let body_rows = serde_json::to_vec(&wire["checked_term_data"]["body_locations"])
            .expect("body rows serialize deterministically");
        assert_eq!(body_rows, br#"[{"application":{"ordinal":0,"package":"pkg","path":["expression","binary",{"node":2},{"node":0},"1","filament.op.integer.add","binary",{"node":0},{"node":0}]},"location":{"down":[],"origin":{"function":{"ordinal":0,"package":"pkg","path":["n"]},"index":0,"kind":"function_body","name":"n"},"up":0},"occurrence":{"ordinal":0,"role":"expression"},"term_ordinal":0}]"#);
    }

    #[trace("FR-531-AC-39", "FSpec-FR-322-AC-510")]
    #[test]
    fn compact_body_projection_refuses_a_captured_coordinate_that_cannot_fit() {
        let (bounds, storage) = crate::emit::tests::execution();
        let (_, checked) = crate::emit::tests::package_from_text(
            "function f using v(x: Integer): Integer pure { x + 1 }\n",
        );
        let request = crate::EmitRequest::new(fsl_package_base::EmitLimits::new(1 << 20));
        let emission = crate::emit(&checked, &request).unwrap();
        let mut wire: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).unwrap();
        wire["checked_term_data"]["body_locations"][0]["location"]["down"] =
            serde_json::json!(["18446744073709551616"]);
        let package = match filament_contract_model::read_checked_package(
            &serde_json::to_vec(&wire).unwrap(),
            fsl_package_base::V2ReadLimits::fixture().for_ir(),
            emission.evidence(),
        ) {
            filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => {
                panic!("the reader retains arbitrary producer-selected coordinates: {other:?}")
            }
        };
        let row = &package.checked_term_data().unwrap().body_locations[0];
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &row.location.origin;
        assert!(
            reconstructed_body_locations(&package, function, &bounds, &storage).is_err(),
            "native usize projection must not drop or truncate a captured coordinate"
        );
    }
}
