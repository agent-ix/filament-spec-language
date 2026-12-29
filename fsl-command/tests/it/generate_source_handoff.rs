// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native invariant's complete Generate acquisition and strict handoff.

use std::path::Path;
use std::sync::Arc;

use filament_contract_model::{
    read_checked_package_bounded, CheckedPackageDispatchResult, CheckedPackageReadLimits,
    CheckedPackageV2,
};
use filament_exact::{Cancel, PhysicalStop, Stop};
use fsl_command::command::{
    generate_from_path, CommandLimits, GenerateAdmittedInputs, GenerateDispatch, GenerateExecution,
    GenerateExecutor, GeneratePreparation, GeneratePrepared, GenerateProofTarget,
    GenerateRegistryEntry, GenerateRequestItem, GenerateResult, GenerateRunFailure,
    GenerateSelection, GenerateSettlement, GenerateSourceHandoff, GenerateSourceInputs,
    NativeInvariantMembers, RunLimits,
};
use fsl_foundation::SourceIdentity;
use fsl_package::proof::ProofSelectionRefusal;
use fsl_replay::spine::{
    self, DependencyInput, ParsedUnitSource, SuppliedLibrary, UnitCheckOptions,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;
use serde_json::json;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";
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
    pre Nonnegative using v on Sub::measure { m >= 0 }
    invariant J using v on Sub at current { self.total >= 0 }";

const LIBRARY: &str = "language \"ix:native\" edition \"1-draft\";
    profile v = \"filament.value.complete/v1\";
    function answer using v(): Boolean pure { true }";

struct Prepared {
    package: Arc<CheckedPackageV2>,
    handoff: Arc<GenerateSourceHandoff>,
}

impl GeneratePrepared for Prepared {
    fn checked_package(&self) -> &CheckedPackageV2 {
        &self.package
    }

    fn source_handoff(&self) -> Option<&GenerateSourceHandoff> {
        Some(&self.handoff)
    }
}

enum TestInput {
    Original,
    OriginalModel,
    Record,
    ForeignSource(Arc<GenerateSourceHandoff>),
    ForeignAdmission(Arc<CheckedPackageV2>),
    ForeignImport,
}

struct Executor {
    input: TestInput,
    acquired: Option<Arc<GenerateSourceHandoff>>,
    dispatched: bool,
}

fn alternate_import(
    source: &GenerateSourceInputs,
    parsed: &ParsedUnitSource,
    original: &GenerateSourceHandoff,
    cancel: &Cancel,
) -> Arc<CheckedPackageV2> {
    assert!(parsed
        .source()
        .same_document(original.source_unit().source()));
    let context = FixtureContext::new().with_cancel(cancel.clone());
    let (bounds, storage) = (context.bounds(), context.storage());
    let provision = DependencyInput::new([
        SuppliedLibrary {
            identity: "test/preservation-library".to_owned(),
            source: SourceIdentity::new("agent-ix", "test:library"),
            path: "library.native".to_owned(),
            bytes: LIBRARY.replace("{ true }", "{ false }").into_bytes(),
        },
        SuppliedLibrary {
            identity: "test/earlier-library".to_owned(),
            source: SourceIdentity::new("agent-ix", "test:earlier"),
            path: "earlier.native".to_owned(),
            bytes: LIBRARY.as_bytes().to_vec(),
        },
    ])
    .unwrap();
    let limits = source.spine_limits();
    let models = spine::select(
        parsed,
        source.model_packages(),
        limits.model,
        bounds,
        storage,
    )
    .unwrap()
    .into_value();
    let checked = spine::check(
        parsed,
        UnitCheckOptions::new(
            source.package_name().to_owned(),
            &models,
            &provision,
            *limits,
            bounds,
            storage,
        ),
    )
    .unwrap()
    .into_value();
    let emitted = spine::package(&checked, limits.package, cancel)
        .unwrap()
        .into_value();
    let mut evidence = emitted.evidence().clone();
    emitted
        .supply_admitted_dependencies(&mut evidence, bounds)
        .unwrap();
    let CheckedPackageDispatchResult::AdmittedV2(alternate) = read_checked_package_bounded(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
        bounds,
        storage,
    ) else {
        panic!("the alternate import compiles and admits with its own evidence")
    };
    let library = fsl_semantics::library::LibraryName::new("test/preservation-library").unwrap();
    let replacement = emitted.admitted_dependency(&library).unwrap();
    let original = original.emitted().admitted_dependency(&library).unwrap();
    assert_ne!(replacement, original, "the selected library body changed");
    Arc::from(alternate)
}

fn unsupported() -> GenerateSettlement {
    GenerateSettlement::unsupported(fsl_replay::outcome::OutcomeDiagnostic::new(
        Some("unsupported-requested-capability"),
        "unsupported_projection",
        None,
        "fixture observed the prepared handoff",
    ))
}

impl GenerateExecutor for Executor {
    type Prepared = Prepared;

    fn prepare(
        &mut self,
        inputs: &mut GenerateAdmittedInputs,
        _items: &[GenerateRequestItem],
        cancel: &Cancel,
    ) -> GeneratePreparation<Self::Prepared> {
        let GenerateAdmittedInputs::Source(source) = inputs else {
            panic!("expected native source intake")
        };
        let parsed = matches!(self.input, TestInput::ForeignImport)
            .then(|| source.parsed_program().unwrap().unwrap().clone());
        let handoff = Arc::new(
            source
                .acquire()
                .expect("the original source handoff admits"),
        );
        let mut package = Arc::clone(handoff.checked_package());
        self.acquired = Some(Arc::clone(&handoff));
        let handoff = match &self.input {
            TestInput::ForeignSource(alternate) => Arc::clone(alternate),
            TestInput::ForeignAdmission(alternate) => {
                package = Arc::clone(alternate);
                handoff
            }
            TestInput::ForeignImport => {
                package = alternate_import(source, parsed.as_ref().unwrap(), &handoff, cancel);
                handoff
            }
            TestInput::Record | TestInput::Original | TestInput::OriginalModel => handoff,
        };
        let selection = if matches!(self.input, TestInput::Record) {
            GenerateSelection::Settled(unsupported())
        } else {
            GenerateSelection::Selected {
                backend: "kani".to_owned(),
            }
        };
        Ok((
            Prepared { package, handoff },
            vec![selection],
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
        if matches!(self.input, TestInput::Original) {
            assert!(prepared
                .checked_package()
                .direct_dependencies()
                .next()
                .is_some());
            let (_, storage) = dispatch.owner();
            let occupied = storage.reserve(storage.bound() - storage.live()).unwrap();
            let refused = dispatch.with_proof_reader(|_| {
                panic!("exhausted storage must stop before lending the import artifacts");
            });
            assert!(matches!(
                refused,
                Err(ProofSelectionRefusal::Stopped(Stop::Physical(
                    PhysicalStop::WorkspaceLimit { .. }
                )))
            ));
            drop(occupied);
        }
        dispatch
            .with_proof_reader(|reader| {
                assert!(std::ptr::eq(reader.package(), prepared.checked_package()));
                assert!(reader.identities().is_some());
                let imports = prepared.checked_package().direct_dependencies();
                let dependencies = reader.dependency_views();
                assert_eq!(dependencies.len(), imports.len());
                for imported in imports {
                    assert!(dependencies.iter().any(|dependency| {
                        std::ptr::eq(dependency.package(), imported)
                            && dependency.identities().is_some()
                    }));
                }
            })
            .expect("the original emission lends its checked proof reader");
        if matches!(self.input, TestInput::OriginalModel) {
            let Some(GenerateProofTarget::Checked(fsl_package::proof::ProofTarget::Invariant {
                subject,
                ..
            })) = dispatch.proof_target()
            else {
                panic!("expected the model-owned invariant")
            };
            assert!(std::ptr::eq(
                subject.occurrence().package(),
                prepared.checked_package()
            ));
            return GenerateExecution {
                settlement: unsupported(),
                artifacts: Vec::new(),
            };
        }
        let Some(GenerateProofTarget::NativeInvariant(members)) = dispatch.proof_target() else {
            panic!("expected native preservation")
        };
        assert!(std::ptr::eq(
            members.initial().package(),
            prepared.checked_package()
        ));
        assert!(std::ptr::eq(
            members.initial().site(),
            dispatch.proof().unwrap().original().site()
        ));
        let NativeInvariantMembers::Source(members) = members else {
            panic!("expected the original checked source census");
        };
        let imports: Vec<_> = prepared
            .checked_package()
            .direct_dependencies()
            .map(CheckedPackageV2::name)
            .collect();
        assert_eq!(
            imports,
            ["test/earlier-library", "test/preservation-library"]
        );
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
        let anchor = measure
            .anchor()
            .expect("the checked precondition anchors measure");
        assert_eq!(anchor.operation(), "measure");
        let package = prepared.checked_package();
        assert_eq!(
            package.structural_key(anchor.context()),
            package.structural_key(&measure.declaring().node_id)
        );
        let emitted = prepared
            .handoff
            .emitted()
            .emission()
            .selected_source_operation_rows()
            .iter()
            .find(|row| row.source_identity.as_ref() == "Sub::measure")
            .expect("the original emission projects the precondition's anchor");
        assert_eq!(
            package.structural_key(&emitted.anchor_id),
            package.structural_key(&anchor.anchor().node_id)
        );
        assert!(tally.anchor().is_none());
        GenerateExecution {
            settlement: unsupported(),
            artifacts: Vec::new(),
        }
    }
}

fn fixture(directory: &Path) -> std::path::PathBuf {
    let path = directory.join("generate.json");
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
    for file in ["library.native", "earlier.native"] {
        std::fs::write(directory.join(file), LIBRARY).unwrap();
    }
    path
}

fn run(path: &Path, input: TestInput) -> (Executor, Result<GenerateResult, GenerateRunFailure>) {
    let mut executor = Executor {
        input,
        acquired: None,
        dispatched: false,
    };
    let result = generate_from_path(
        path,
        None,
        &mut executor,
        &CommandLimits::generate(),
        RunLimits::default(),
        &Cancel::new(),
    );
    (executor, result)
}

fn record(path: &Path, source: &str) -> Arc<GenerateSourceHandoff> {
    std::fs::write(path.with_file_name("unit.native"), source).unwrap();
    let (executor, result) = run(path, TestInput::Record);
    result.unwrap();
    assert!(!executor.dispatched);
    executor.acquired.unwrap()
}

#[test]
#[trace("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
fn native_invariant_borrows_the_original_effective_operations() {
    let directory = tempfile::tempdir().unwrap();
    let path = fixture(directory.path());
    let without_tally = record(&path, &SOURCE.replace("operation tally(): Integer;", ""));
    let without_library = record(
        &path,
        &SOURCE
            .replace("import \"test/preservation-library\" as lib;", "")
            .replace("lib::answer() and ", ""),
    );
    let independently_parsed = record(&path, SOURCE);
    let (original, result) = run(&path, TestInput::Original);
    assert!(original.dispatched, "{result:?}");
    result.unwrap();
    for replacement in [
        TestInput::ForeignSource(Arc::clone(&without_tally)),
        TestInput::ForeignSource(independently_parsed),
        TestInput::ForeignAdmission(Arc::clone(without_tally.checked_package())),
        TestInput::ForeignAdmission(Arc::clone(without_library.checked_package())),
        TestInput::ForeignImport,
    ] {
        let (executor, result) = run(&path, replacement);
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

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn a_model_owned_proof_refuses_the_same_named_foreign_source_admission() {
    const MODEL: &str = "language \"ix:native\" edition \"1-draft\";
        domain \"test/generate-model\";
        object Counter { n: Integer; }
        population counters: Counter;";
    const MODEL_PROOF: &str = "language \"ix:native\" edition \"1-draft\";
        profile v = \"filament.model.complete/v1\";
        model M = \"test/generate-model\";
        invariant J using v on M::Counter at current { self.n >= 0 }";

    let directory = tempfile::tempdir().unwrap();
    let path = fixture(directory.path());
    std::fs::write(directory.path().join("model.native"), MODEL).unwrap();
    let mut document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    document["request"]["models"] = json!([{
        "format":"native-model-unit/1",
        "source":{"file":"model.native","authority":"agent-ix",
            "identity":"test:model","document":"Model","formal_revision":1},
    }]);
    std::fs::write(&path, document.to_string()).unwrap();

    let foreign = record(&path, &MODEL_PROOF.replace(">= 0", ">= 1"));
    std::fs::write(path.with_file_name("unit.native"), MODEL_PROOF).unwrap();
    let (control, result) = run(&path, TestInput::OriginalModel);
    assert!(control.dispatched, "{result:?}");
    result.unwrap();
    assert_eq!(
        control.acquired.unwrap().checked_package().name(),
        foreign.checked_package().name()
    );
    let (executor, result) = run(
        &path,
        TestInput::ForeignAdmission(Arc::clone(foreign.checked_package())),
    );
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
