// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-280-AC-12: the executor support types are usable by an external crate.

use fsl_command::command::{
    GeneratePackageRequirementRows, GeneratePreparation, GenerateRegistryEntry, GenerateRouteInputs,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;

/// An external caller can build the preparation tuple.
fn prepared(record: GenerateRegistryEntry) -> GeneratePreparation<()> {
    Ok(((), Vec::new(), vec![record]))
}

#[test]
#[trace("FR-280-AC-12")]
fn generate_executor_support_types_have_public_construction_paths() {
    let subject = fsl_analyze::analyze::document::SubjectSelection::default();
    let fixture = FixtureContext::new();
    let _context = GenerateRouteInputs {
        subject: &subject,
        model_input: None,
        hybrid_read: None,
        bounds: fixture.bounds(),
        storage: fixture.storage(),
    };
    let _route = GeneratePackageRequirementRows::route_context;
    let record = GenerateRegistryEntry {
        backend: fsl_foundation::BackendId::new("external-construction-fixture"),
        tool: fsl_analyze::analyze::BackendTool::new("fixture", "1").unwrap(),
    };
    let (_, _, registry) = prepared(record).unwrap();
    assert_eq!(
        registry[0].wire()["tool"],
        serde_json::json!({"name":"fixture", "version":"1"})
    );
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn native_invariant_borrows_the_original_effective_operations() {
    use filament_exact::Cancel;
    use fsl_command::command::{
        generate_from_path, CommandLimits, GenerateAdmittedInputs, GenerateDispatch,
        GenerateExecution, GenerateExecutor, GeneratePrepared, GenerateProofTarget,
        GenerateRequestItem, GenerateRunFailure, GenerateSelection, GenerateSettlement,
        GenerateSourceHandoff, GenerateSourceHandoffRefusal, RunLimits,
    };
    use serde_json::json;

    use filament_contract_model::CheckedPackageV2;
    use fsl_package::proof::ProofSelectionRefusal;
    use fsl_replay::spine::{self, CheckedUnit, ParseRequest, UnitCheckOptions};

    const INVARIANT: &str = "language \"ix:native\" edition \"1-draft\";
        profile v = \"filament.model.complete/v1\";
        import \"test/preservation-library\" as lib;
        import \"test/earlier-library\" as other;
        function uses_library using v(): Boolean pure { lib::answer() and other::answer() }
        object Order {
          total: Int[0, 9];
          operation measure(n: Integer): Integer;
          operation tally(): Integer;
        }
        object Sub extends Order {
          operation measure(m: Integer): Integer redefines Order::measure;
        }
        body B using v on Sub::measure(m) { m }
        body C using v on Order::measure(n) { n }
        invariant J using v on Sub at current { self.total >= 0 }";

    struct NativePrepared {
        package: std::sync::Arc<CheckedPackageV2>,
        handoff: GenerateSourceHandoff,
    }

    impl GeneratePrepared for NativePrepared {
        fn checked_package(&self) -> &CheckedPackageV2 {
            &self.package
        }

        fn source_handoff(&self) -> Option<&GenerateSourceHandoff> {
            Some(&self.handoff)
        }
    }

    enum Substitute {
        Source(String),
        Admission(String),
    }

    struct NativeExecutor {
        replacement: Option<Substitute>,
        dispatched: bool,
    }

    impl GenerateExecutor for NativeExecutor {
        type Prepared = NativePrepared;

        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Source(source) = inputs else {
                panic!("expected native source intake")
            };
            let parsed = source.take_parsed_program().unwrap().unwrap();
            let fixture = FixtureContext::new().with_cancel(cancel.clone());
            let (bounds, storage) = (fixture.bounds(), fixture.storage());
            let models = spine::select(
                &parsed,
                source.model_packages(),
                source.spine_limits().model,
                bounds,
                storage,
            )
            .unwrap()
            .into_value();
            let check_options = || {
                UnitCheckOptions::new(
                    source.package_name().to_owned(),
                    &models,
                    source.dependency_input(),
                    *source.spine_limits(),
                    bounds,
                    storage,
                )
            };
            let emit = |unit: &CheckedUnit| {
                spine::package(unit, source.spine_limits().package, cancel)
                    .unwrap()
                    .into_value()
            };
            let checked = spine::check(&parsed, check_options()).unwrap().into_value();
            let emitted = emit(&checked);
            let original = GenerateSourceHandoff::read(checked, emitted, bounds, storage)
                .expect("the original source handoff admits");
            let original_package = std::sync::Arc::clone(original.checked_package());
            let prepared = if let Some(replacement) = self.replacement.as_ref() {
                let text = match replacement {
                    Substitute::Source(text) | Substitute::Admission(text) => text,
                };
                let document = parsed.source();
                let substitute = spine::parse(
                    &ParseRequest {
                        source: document.identity(),
                        path: document.path(),
                        bytes: text.as_bytes(),
                    },
                    source.spine_limits().source,
                    cancel,
                )
                .unwrap()
                .into_value();
                let unit = spine::check(&substitute, check_options())
                    .unwrap()
                    .into_value();
                let alternate_emission = emit(&unit);
                let original_again = spine::check(&parsed, check_options()).unwrap().into_value();
                assert!(matches!(
                    GenerateSourceHandoff::read(
                        original_again,
                        alternate_emission.clone(),
                        bounds,
                        storage,
                    ),
                    Err(GenerateSourceHandoffRefusal::ForeignEmission)
                ));
                let alternate =
                    GenerateSourceHandoff::read(unit, alternate_emission, bounds, storage)
                        .expect("the other source admits under its own owner");
                match replacement {
                    Substitute::Source(_) => NativePrepared {
                        package: original_package,
                        handoff: alternate,
                    },
                    Substitute::Admission(_) => NativePrepared {
                        package: std::sync::Arc::clone(alternate.checked_package()),
                        handoff: original,
                    },
                }
            } else {
                NativePrepared {
                    package: original_package,
                    handoff: original,
                }
            };
            Ok((
                prepared,
                vec![GenerateSelection::Selected {
                    backend: "kani".to_owned(),
                }],
                vec![GenerateRegistryEntry {
                    backend: fsl_foundation::BackendId::new("kani"),
                    tool: fsl_analyze::analyze::BackendTool::new("test-driver", "1").unwrap(),
                }],
            ))
        }

        fn generate_item(
            &mut self,
            prepared: &Self::Prepared,
            dispatch: &GenerateDispatch<'_>,
        ) -> GenerateExecution {
            self.dispatched = true;
            let Some(GenerateProofTarget::NativeInvariant(members)) = dispatch.proof_target()
            else {
                panic!("expected native preservation")
            };
            assert!(std::ptr::eq(
                members.initial().package(),
                prepared.checked_package()
            ));
            let imports: Vec<_> = prepared
                .checked_package()
                .direct_dependencies()
                .map(CheckedPackageV2::name)
                .collect();
            assert_eq!(
                imports,
                ["test/earlier-library", "test/preservation-library"]
            );
            assert!(std::ptr::eq(
                members.initial().site(),
                dispatch.proof().unwrap().original().site()
            ));
            let [measure, tally] = members.operations() else {
                panic!("both effective operations are retained")
            };
            assert_eq!([measure.ordinal(), tally.ordinal()], [1, 2]);
            assert_eq!(
                [measure.operation().name(), tally.operation().name()],
                ["measure", "tally"]
            );
            for (operation, owner) in [(measure, "Sub"), (tally, "Order")] {
                assert_eq!(
                    operation
                        .declaring()
                        .declaration
                        .as_ref()
                        .unwrap()
                        .qualified_name[0]
                        .as_ref(),
                    owner
                );
            }
            assert!(measure.anchor().is_some());
            assert!(tally.anchor().is_none());
            GenerateExecution {
                settlement: GenerateSettlement::unsupported(
                    fsl_replay::outcome::OutcomeDiagnostic::new(
                        Some("unsupported-requested-capability"),
                        "unsupported_projection",
                        None,
                        "the fixture lends the original native invariant",
                    ),
                ),
                artifacts: Vec::new(),
            }
        }
    }

    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("generate.json");
    let request = json!({
        "program":{"source":{"file":"unit.native","authority":"agent-ix",
            "identity":"test:claims","document":"Claims","formal_revision":1}},
        "libraries":[
            {"identity":"test/preservation-library","source":{"file":"library.native",
                "authority":"agent-ix","identity":"test:library","document":"Library","formal_revision":1}},
            {"identity":"test/earlier-library","source":{"file":"earlier.native",
                "authority":"agent-ix","identity":"test:earlier","document":"Earlier","formal_revision":1}}
        ],
        "kani":{"memory_bytes":1048576,"wall_clock_ms":0,"subject_path":"crate::subject","unwind":1},
        "items":[{"claim":"J","kind":"operation-contract","backend":"kani","target":"proof-harness"}]
    });
    std::fs::write(
        &path,
        json!({"format":"native-generate/1","request":request}).to_string(),
    )
    .unwrap();
    std::fs::write(directory.path().join("unit.native"), INVARIANT).unwrap();
    std::fs::write(
        directory.path().join("library.native"),
        "language \"ix:native\" edition \"1-draft\";
         profile v = \"filament.value.complete/v1\";
         function answer using v(): Boolean pure { true }",
    )
    .unwrap();
    std::fs::copy(
        directory.path().join("library.native"),
        directory.path().join("earlier.native"),
    )
    .unwrap();
    let without_tally = INVARIANT.replace("operation tally(): Integer;", "");
    let without_library = INVARIANT
        .replace("import \"test/preservation-library\" as lib;", "")
        .replace("lib::answer() and ", "");
    for replacement in [
        None,
        Some(Substitute::Source(without_tally.clone())),
        Some(Substitute::Source(INVARIANT.to_owned())),
        Some(Substitute::Admission(without_tally)),
        Some(Substitute::Admission(without_library)),
    ] {
        let original = replacement.is_none();
        let mut executor = NativeExecutor {
            replacement,
            dispatched: false,
        };
        let result = generate_from_path(
            &path,
            None,
            &mut executor,
            &CommandLimits::generate(),
            RunLimits::default(),
            &Cancel::new(),
        );
        if original {
            assert!(executor.dispatched, "{result:?}");
            result.unwrap();
        } else {
            assert!(!executor.dispatched);
            assert!(
                matches!(
                    result,
                    Err(GenerateRunFailure::ProofSelection(
                        ProofSelectionRefusal::ForeignPackage
                    ))
                ),
                "{result:?}"
            );
        }
    }
}
