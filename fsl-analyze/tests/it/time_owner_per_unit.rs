// SPDX-License-Identifier: AGPL-3.0-or-later
//! Time declarations resolve a model alias in their own source unit.

use crate::shared_world::{parse_unit, UnitSource};
use crate::timed_world;
use filament_checked::key::DeclarationKey;
use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_units;
use fsl_semantics::model::key::object_type_node_key;
use ix_trace_rs::trace;

struct StorageStopNegotiation;

impl fsl_analyze::analyze::document::Negotiate for StorageStopNegotiation {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Err(storage
            .reserve(1)
            .expect_err("the caller's storage budget is zero"))
    }
}

pub(super) fn declarations(sources: [&str; 2], documents: &[&[u8]]) -> PackageDeclarations {
    let context = fsl_cst::ParserContext::new();
    let fixture = FixtureContext::new();
    let cancel = fixture.bounds().cancel();
    let units = [
        ("primary", "primary.native"),
        ("secondary", "secondary.native"),
    ]
    .into_iter()
    .zip(sources)
    .map(|((identity, path), text)| {
        parse_unit(
            &context,
            text,
            &UnitSource {
                authority: "test",
                identity,
                path,
            },
        )
        .unwrap()
    })
    .collect::<Vec<_>>();
    let selections = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect::<Vec<_>>();
    let packages = fsl_model_intake::package_input(
        documents.iter().copied(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let models = admit_units(
        &selections,
        &packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(&context, text, fsl_cst::SyntaxLimits::default(), cancel)
    })
    .unwrap();
    PackageDeclarations::assemble_units(
        "package".to_owned(),
        units
            .into_iter()
            .map(|(parsed, unit)| (parsed.source().reference().clone(), unit))
            .collect(),
        models,
        Vec::new(),
        AssemblyLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .with_unwritten_timed_members()
}

#[trace("FR-230-AC-74", "FSpec-FR-415-AC-30", "FR-281-AC-28")]
#[test]
fn time_owner_uses_the_declaring_units_package_for_a_repeated_alias() {
    let other = "test/secondary";
    let first = timed_world::scoped_document(&[], &[]);
    let second = timed_world::renamed_package(&first, other);
    let primary = timed_world::unit_text(
        timed_world::PACKAGE,
        "",
        "dimension Time; unit ms : Time = rational(1,1);\ntime M::Call dense unit ms;\n",
    );
    let secondary = timed_world::unit_text(other, "", "time M::Call dense unit ms;\n");
    let units = [primary.as_str(), secondary.as_str()];
    let graph = declarations(units, &[&first, &second])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    assert_eq!(graph.time_sources().len(), 2);
    for (unit, package) in [("primary", timed_world::PACKAGE), ("secondary", other)] {
        let declaration = graph
            .time_sources()
            .iter()
            .find(|time| time.declared_in.as_ref().unwrap().identity() == unit)
            .expect("each unit retains its own time declaration");
        assert_eq!(declaration.model, "M");
        let key = DeclarationKey {
            package: package.to_owned(),
            node: format!("ix://{package}/Call"),
        };
        assert_eq!(
            declaration.model_node,
            object_type_node_key(&key, fixture_bounds(), fixture_storage()).unwrap()
        );
    }

    // Only the primary package still has Call. Its node cannot satisfy the secondary reference.
    let without_call = String::from_utf8(second).unwrap().replace("Call", "Other");
    let declarations = declarations(units, &[&first, without_call.as_bytes()]);
    let regions = declarations.regions();
    let errors = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("the secondary owner is missing");
    let [error] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(error.cause.code(), Code::MissingDeclaration);
    assert_eq!(error.cause.cause(), Some("missing-name"));
    let region = regions
        .refusal_region(error)
        .expect("the member has a public source region");
    assert_eq!(region.source().authority(), "test");
    assert_eq!(region.source().identity(), "secondary");
    let start = secondary.find("time M::Call").unwrap() + "time M::".len();
    assert_eq!(region.start(), u64::try_from(start).unwrap());
    assert_eq!(region.end(), u64::try_from(start + "Call".len()).unwrap());
}

#[trace("FR-480-AC-22", "FR-626-AC-3")]
#[test]
fn a_named_time_lock_item_uses_its_own_package_when_a_linked_unit_reuses_the_alias() {
    use fsl_analyze::analyze::document::{
        resolve_items, settle_package_run, settle_run, AnalyzeRun, ItemKindSelection,
        ItemSelection, PackageRun, SubjectSelection, TemporalSelection,
    };
    use fsl_analyze::analyze::{
        AnalyzeLimits, DeadlineSupply, Engines, SourceProvision, SubjectBinding,
    };
    use fsl_eval::simulation::model::{ModelCheckInput, PopulationUniverse};
    use fsl_package::{AnalysisEmission, BarePackage, BareSupply};
    use fsl_replay::spine::{
        admit_parsed_unit_list, check_units, parse, select_units, DependencyInput, ParseRequest,
        SpineLimits, UnitCheckOptions,
    };
    use fsl_replay::HandoffSupply;
    use fsl_semantics::model::observation::{document_reference, DocumentProvision};

    let identity = timed_world::PACKAGE;
    let other = "test/first-time-owner";
    let selected_model = crate::zone_search::rpc_document();
    let other_model = timed_world::renamed_package(&timed_world::document(&["y"], &[]), other);
    let sibling =
        timed_world::unit_text(other, crate::zone_search::TIMED, "time M dense unit ms;\n");
    let packages = fsl_model_intake::package_input(
        [other_model.as_slice(), selected_model.as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("both domain packages");
    let snapshot = crate::analyze_family_support::rpc_snapshot();
    let initial = document_reference(&snapshot).expect("the world names itself");
    let snapshots = DocumentProvision::from([(initial.clone(), snapshot)]);
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![initial],
        universes: vec![PopulationUniverse {
            population: DeclarationKey {
                package: identity.to_owned(),
                node: format!("ix://{identity}/calls"),
            },
            keys: vec!["c".to_owned()],
        }],
    };
    let selections = [ItemSelection {
        claim: Some(identity.to_owned()),
        temporal: Some(TemporalSelection {
            item_kind: Some(ItemKindSelection::TimeLockFreedom),
            ..TemporalSelection::default()
        }),
        ..ItemSelection::default()
    }];
    let engines = Engines::fsl().expect("native engines register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("distinct engine");
    }
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    for (selected, result, exit) in [
        (crate::analyze_family_support::rpc_unit(4, ""), "proved", 0),
        (
            crate::analyze_family_support::rpc_unit_with(3, "> 3", ">", ""),
            "refuted",
            10,
        ),
    ] {
        let selected = selected.replacen(
            timed_world::DENSE,
            "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n",
            1,
        );
        let cancel = Cancel::new();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let syntax = fsl_cst::SyntaxLimits::default();
        let parsed = [
            ("sibling", sibling.as_bytes()),
            ("selected", selected.as_bytes()),
        ]
        .into_iter()
        .map(|(name, bytes)| {
            parse(
                &ParseRequest {
                    source: &fsl_foundation::SourceIdentity::new("test", name),
                    path: name,
                    bytes,
                },
                syntax,
                &cancel,
            )
            .expect("the source unit parses")
            .into_value()
        })
        .collect();
        let dependencies = DependencyInput::default();
        let units = admit_parsed_unit_list(parsed, &dependencies).expect("the two source owners");
        let models = select_units(
            &units,
            &packages,
            ModelNormalizationLimits::default(),
            syntax,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the two model selections admit")
        .into_value();
        let checked = check_units(
            &units,
            UnitCheckOptions::new(
                "package".to_owned(),
                &models,
                &dependencies,
                SpineLimits::default(),
                fixture.bounds(),
                fixture.storage(),
            ),
        )
        .expect("the native frontend checks the two linked timed units")
        .into_value();
        let package = checked.first().expect("the linked package").package();
        let input = ModelCheckInput::source(package);
        assert!(input.timed_model("M").is_none(), "the alias is ambiguous");
        for owner in [other, identity] {
            assert!(
                input.timed_model_in("M", owner).is_some(),
                "timed model of {owner}"
            );
        }
        let mut provision = SourceProvision::default();
        let units: Vec<_> = package
            .checker_record()
            .sources()
            .into_iter()
            .map(|unit| {
                let bytes = match unit.identity() {
                    "sibling" => sibling.as_bytes(),
                    "selected" => selected.as_bytes(),
                    name => panic!("unexpected source {name}"),
                };
                provision.insert(unit, bytes.to_vec());
                unit.clone()
            })
            .collect();
        assert_eq!(units.len(), 2);
        let items = resolve_items(
            package,
            &SubjectSelection::default(),
            Some(&selections),
            &registry,
            &units,
            &binding,
            &limits,
            &mut fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
        );
        let settled = crate::analyze_cli_support::settle_run_for_test(
            AnalyzeRun {
                source_observation: None,
                package,
                binding: binding.clone(),
                provision: provision.clone(),
                items,
                engines: &engines,
                limits,
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                selections: &selections,
            },
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
        )
        .expect("the named source item settles");
        assert_eq!(settled.exit_code, exit, "{}", settled.document);
        let [item] = settled.items.as_slice() else {
            panic!("{}", settled.document);
        };
        assert_eq!(
            item["request"]["claim"]["node"]["package"], identity,
            "{item}"
        );
        assert_eq!(item["record"]["backend"], "en-6", "{item}");
        assert_eq!(item["record"]["result"], result, "{item}");
        if result == "proved" {
            assert_eq!(item["record"]["certification"], "certified", "{item}");
        } else {
            assert_eq!(item["counterexample"]["kind"], "time-lock", "{item}");
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
        }

        let fresh_items = || {
            resolve_items(
                package,
                &SubjectSelection::default(),
                Some(&selections),
                &registry,
                &units,
                &binding,
                &limits,
                &mut fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
            )
        };
        let cancelled = Cancel::new();
        let cancel_root = limits.route_root(&cancelled);
        let mut cancel_owner = cancel_root.exec();
        cancelled.cancel(filament_exact::CancelCause::Requested);
        let cancelled_result = fsl_analyze::analyze::document::settle_run(
            AnalyzeRun {
                source_observation: None,
                package,
                binding: binding.clone(),
                provision: provision.clone(),
                items: fresh_items(),
                engines: &engines,
                limits,
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                selections: &selections,
            },
            &mut crate::analyze_cli_support::Fr290,
            &mut cancel_owner,
        );
        assert!(
            match cancelled_result {
                Err(fsl_analyze::analyze::document::AnalyzeDocumentError::Stopped {
                    stop:
                        Some(filament_exact::Stop::Cancelled {
                            cause: filament_exact::CancelCause::Requested,
                        }),
                    record,
                }) => record.cause == fsl_foundation::stop_record::StopCause::Cancelled,
                Ok(settled) => settled.records.iter().any(|record| {
                    matches!(
                        record.value(),
                        fsl_replay::TerminalValue::Incomplete(
                            fsl_replay::IncompleteCause::Stopped { stop }
                        ) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
                    )
                }),
                Err(_) => false,
            },
            "settlement observes cancellation on the caller's context"
        );

        let storage_cancel = Cancel::new();
        let storage_bounds = fsl_replay_spine::route::route_bounds(limits.value, &storage_cancel);
        let mut storage_owner = fsl_replay_spine::route::route_ctx(
            &storage_bounds,
            filament_eval::StorageLimits {
                builder_bytes: 0,
                pending_bytes: 0,
            },
        );
        let storage_result = fsl_analyze::analyze::document::settle_run(
            AnalyzeRun {
                source_observation: None,
                package,
                binding: binding.clone(),
                provision,
                items: fresh_items(),
                engines: &engines,
                limits,
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                selections: &selections,
            },
            &mut StorageStopNegotiation,
            &mut storage_owner,
        );
        assert!(
            match storage_result {
                Err(fsl_analyze::analyze::document::AnalyzeDocumentError::Stopped {
                    stop:
                        Some(filament_exact::Stop::Physical(
                            filament_exact::PhysicalStop::WorkspaceLimit {
                                class: filament_exact::StorageClass::Builder,
                                ..
                            },
                        )),
                    record,
                }) => {
                    record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        && record.setting == Some("storage.builder_bytes")
                        && record.bound == Some(0)
                }
                Ok(settled) => {
                    let values: Vec<_> = settled
                        .records
                        .iter()
                        .map(|record| record.value())
                        .collect();
                    values.iter().any(|value| {
                        matches!(
                            value,
                            fsl_replay::TerminalValue::Incomplete(
                                fsl_replay::IncompleteCause::Stopped { stop }
                            ) if stop.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        )
                    })
                }
                Err(_) => false,
            },
            "settlement observes storage exhaustion on the caller's context"
        );
        let provided = fsl_package::provide_package(package, &[], limits.subject.emit, &cancel)
            .expect("the original source compiler provides its package");
        let AnalysisEmission::Complete(emission) = provided.emission else {
            panic!("the two timed roots must be emitted");
        };
        let bytes = emission.package().bytes();
        let admitted = fsl_package::admit_checked_package(bytes, &packages, limits.read)
            .expect("strict reader admits both timed roots");
        let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, witness_storage) = limits.read.execution_resources(witness_bounds.cancel());
        let identities =
            fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
                .expect("original identity witnesses");
        let equality =
            fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
                .expect("original equality witnesses");
        let bare = BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                witness_bounds,
                &witness_storage,
            )
            .expect("original admitted witnesses join");
        assert_eq!(bare.canonical_bytes(), Some(bytes));
        let by_package = settle_package_run(
            PackageRun {
                package: &bare,
                package_bytes: bytes,
                supply: HandoffSupply {
                    dependencies: &[],
                    identities: &identities
                        .to_bytes(&admitted, fixture_bounds(), fixture_storage())
                        .expect("identity bytes"),
                    equality: Some(
                        &equality
                            .to_bytes(&admitted, fixture_bounds(), fixture_storage())
                            .expect("equality bytes"),
                    ),
                    definition_catalog: &Default::default(),
                },
                subject: SubjectSelection::default(),
                binding: binding.clone(),
                items: Some(&selections),
                engines: &engines,
                limits,
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                source_observation: None,
            },
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
        )
        .expect("the named package item settles from its bytes and witnesses");
        assert_eq!(by_package.exit_code, exit, "{}", by_package.document);
        assert_eq!(by_package.items, settled.items);
    }
}
