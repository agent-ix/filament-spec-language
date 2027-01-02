// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4199 and QSL-4200: function-claim resolution and request-member
//! admission of `native-generate/1`, at the FSL lifecycle. A recording
//! executor stands in for the driver: it resolves every item through
//! `claim_route` as the driver does and records what the lifecycle hands it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use filament_exact::{Cancel, PhysicalStop, Stop};
use fsl_replay_base::test_support::{fixture_origin, FixtureContext};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use crate::command::wire::{AnalyzeRequest, GenerateItemWire, GenerateRequestWire};

mod invariant_results;

const SMALL: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n";

/// `Small` plus a non-`Boolean` function and a `Boolean` function with a
/// literal body (no `claim`/`declaration` clause occurrence).
const FUNCTIONS: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n\
    function Negate using v(n: Int[0, 9]): Int[0, 9] pure { n }\n\
    function Always using v(n: Int[0, 9]): Boolean pure { true }\n";

const KANI: &str =
    r#"{"memory_bytes":1048576,"wall_clock_ms":0,"subject_path":"crate::subject","unwind":1}"#;

struct Prepared(std::sync::Arc<filament_contract_model::CheckedPackageV2>);

impl GeneratePrepared for Prepared {
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2 {
        &self.0
    }
}

/// Resolves each item as the driver does, then selects backend `kani`.
#[derive(Default)]
struct Recorder {
    claims: Vec<(usize, semantic_value::provenance::OccurrenceKey)>,
    parts: Vec<fsl_route::request::RequirementItemParts>,
    clocks: Option<Option<bool>>,
    settle_all: bool,
    caller_limits: Option<*const crate::command::CommandLimits>,
    bare_operations: Vec<(usize, String)>,
    protocol_targets: Vec<String>,
}

impl GenerateExecutor for Recorder {
    type Prepared = Prepared;

    fn prepare(
        &mut self,
        inputs: &mut GenerateAdmittedInputs,
        items: &[GenerateRequestItem],
        cancel: &Cancel,
    ) -> GeneratePreparation<Self::Prepared> {
        let GenerateAdmittedInputs::Package(package) = inputs else {
            if let GenerateAdmittedInputs::Source(source) = inputs {
                self.clocks = Some(source.clocks().map(|clocks| !clocks.is_empty()));
            }
            return Err(GenerateSettlement::from_diagnostic(
                GenerateTerminal::Unsupported,
                fsl_replay::outcome::OutcomeDiagnostic::new(
                    Some("unsupported-requested-capability"),
                    "unsupported_projection",
                    None,
                    "the recording executor lowers no source",
                ),
            ));
        };
        let context = FixtureContext::new().with_cancel(cancel.clone());
        let (bounds, storage) = (context.bounds(), context.storage());
        let subject = package.subject().clone();
        let mut selections = Vec::new();
        for (index, item) in items.iter().enumerate() {
            if item.claim == "Wrapped" {
                assert_eq!(package.dependencies().len(), 1);
            }
            if self.settle_all {
                selections.push(GenerateSelection::Settled(
                    GenerateSettlement::from_diagnostic(
                        GenerateTerminal::InvalidRequest,
                        fsl_replay::outcome::OutcomeDiagnostic::new(
                            Some("ambiguous-backend"),
                            "invalid-request",
                            None,
                            "two backends are candidates",
                        ),
                    ),
                ));
                continue;
            }
            let kind = fsl_semantics::check::capability_from_wire(&item.kind).unwrap();
            let route = package
                .requirement_rows(bounds, storage)
                .claim_route(&item.claim, kind);
            selections.push(match route {
                Err(error) => GenerateSelection::Settled(
                    error
                        .settlement_for_item(index, item, None, bounds, storage)
                        .expect("fixture claim resolution completes"),
                ),
                Ok(route) => {
                    let (_, _, parts) =
                        match package.route_context_for(&route, index, &subject, bounds, storage) {
                            Ok(context) => context,
                            Err(error) => {
                                return Err(error
                                    .settlement_for_item(index, item, None, bounds, storage)
                                    .expect("fixture claim projection completes"));
                            }
                        };
                    assert_eq!(parts.kind, kind);
                    self.parts.push(parts);
                    GenerateSelection::Selected {
                        backend: "kani".to_owned(),
                    }
                }
            });
        }
        Ok((
            Prepared(std::sync::Arc::clone(package.shared_package())),
            selections,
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
        let request_index = dispatch.request().get();
        let backend = dispatch.backend();
        let claim = dispatch.claim();
        if dispatch.item().target == GenerateTarget::ProofHarness {
            let job = dispatch
                .proof()
                .expect("a selected proof harness lends its job");
            assert!(std::ptr::eq(
                job.original().package(),
                prepared.checked_package()
            ));
            assert_eq!(
                job.original().site().ordinal,
                claim.occurrence().origin().ordinal()
            );
            assert_eq!(
                job.original().site().role.as_wire(),
                claim.occurrence().origin().role().as_str()
            );
            if dispatch.item().claim == "Small" {
                dispatch
                    .with_proof_reader(|reader| {
                        assert!(std::ptr::eq(reader.package(), prepared.checked_package()));
                        assert!(reader.identities().is_some());
                    })
                    .expect("the package hands its original witnesses to the proof reader");
                assert!(matches!(
                    job.source(),
                    fsl_package::proof::ProofSource::Function(_)
                ));
            }
            if dispatch.item().claim == "Wrapped" {
                dispatch
                    .with_proof_reader(|reader| {
                        let [dependency] = reader.dependency_views() else {
                            panic!("the original strict package retains one library");
                        };
                        let imported = prepared
                            .checked_package()
                            .direct_dependencies()
                            .next()
                            .unwrap();
                        assert!(std::ptr::eq(dependency.package(), imported));
                        assert!(dependency.identities().is_some());
                    })
                    .expect("package proof readers retain the selected dependency and witnesses");
                let (bounds, storage) = dispatch.owner();
                let targets = job
                    .protocol_targets(bounds, storage)
                    .expect("original checked visits");
                for target in targets.as_slice() {
                    assert!(std::ptr::eq(
                        target.carrier().package(),
                        prepared.checked_package()
                    ));
                    let declaration = target
                        .target()
                        .declaration
                        .as_ref()
                        .expect("original local protocol");
                    self.protocol_targets
                        .push(declaration.qualified_name[0].to_string());
                }
            }
            if let Some(GenerateProofTarget::NativeInvariant(members)) = dispatch.proof_target() {
                assert!(std::ptr::eq(
                    members.initial().site(),
                    job.original().site()
                ));
                let NativeInvariantMembers::Package(members) = members else {
                    panic!("the package request borrows the original bare census");
                };
                for member in members.operations() {
                    assert!(std::ptr::eq(member.package(), prepared.checked_package()));
                    assert!(matches!(
                        member.result(),
                        fsl_package::proof::ReadOperationResult::Declared(_)
                    ));
                    self.bare_operations
                        .push((member.ordinal(), member.name().to_owned()));
                }
            }
        }
        self.caller_limits = dispatch.limits().map(std::ptr::from_ref);
        let context = FixtureContext::new();
        self.claims
            .push((request_index, claim.occurrence().clone()));
        GenerateExecution {
            settlement: GenerateSettlement::generated(backend),
            artifacts: vec![GenerateArtifact {
                kind: "proof-harness".to_owned(),
                identity: "sq/harness".to_owned(),
                bytes: b"harness".to_vec(),
                source_map: vec![GenerateSourceMapEntry::whole_artifact(
                    claim.occurrence(),
                    b"harness".len(),
                    context.bounds(),
                    context.storage(),
                )
                .expect("the generated artifact records its exact occurrence")],
            }],
        }
    }
}

/// Compile `unit` into `handoff/` with the request members of `extra`.
fn try_compile(
    directory: &Path,
    unit: &str,
    extra: Value,
) -> Result<Vec<u8>, Box<crate::command::RunError>> {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut request = json!({"format":"native-compile/1","request":{
        "models":[],
        "program":{"source":{"file":"unit.native","authority":"agent-ix",
            "identity":"test:claims","document":"Claims","formal_revision":1}},
        "handoff":{"directory":"handoff","package_name":"test:claims",
            "native_join":{"storage":16777216_u64}}
    }});
    for (key, value) in extra.as_object().unwrap() {
        request["request"][key] = value.clone();
    }
    let path = directory.join("compile.json");
    std::fs::write(&path, request.to_string()).unwrap();
    crate::command::compile(&crate::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
}

fn compile(directory: &Path, unit: &str, extra: Value) {
    try_compile(directory, unit, extra).expect("the strict package fixture emits");
}

fn write_request(directory: &Path, request: Value) -> PathBuf {
    let path = directory.join("generate.json");
    std::fs::write(
        &path,
        json!({"format":"native-generate/1","request":request}).to_string(),
    )
    .unwrap();
    path
}

#[test]
#[trace("FSpec-FR-840-AC-6")]
fn proof_dispatch_refuses_a_package_swapped_during_nested_preparation() {
    struct SwapInputs<'a>(&'a mut GenerateAdmittedInputs);

    impl GenerateExecutor for SwapInputs<'_> {
        type Prepared = Prepared;

        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let nested = Recorder {
                settle_all: true,
                ..Recorder::default()
            }
            .prepare(inputs, items, cancel)?;
            std::mem::swap(self.0, inputs);
            Ok(nested)
        }

        fn generate_item(
            &mut self,
            _: &Self::Prepared,
            _: &GenerateDispatch<'_>,
        ) -> GenerateExecution {
            panic!("the nested acquisition only prepares its checked package")
        }
    }

    struct Outer<'a>(&'a Path);

    impl GenerateExecutor for Outer<'_> {
        type Prepared = Prepared;

        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            items: &[GenerateRequestItem],
            cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            generate_from_path(
                self.0,
                None,
                &mut SwapInputs(inputs),
                &crate::command::CommandLimits::generate(),
                crate::command::RunLimits::default(),
                cancel,
            )
            .unwrap();
            Recorder::default().prepare(inputs, items, cancel)
        }

        fn generate_item(
            &mut self,
            _: &Self::Prepared,
            _: &GenerateDispatch<'_>,
        ) -> GenerateExecution {
            panic!("a swapped proof package must refuse before dispatch")
        }
    }

    let original = tempfile::tempdir().unwrap();
    let foreign = tempfile::tempdir().unwrap();
    compile(original.path(), SMALL, json!({}));
    compile(
        foreign.path(),
        &SMALL.replace("n <= 9", "n <= 8"),
        json!({}),
    );
    let original = write_request(original.path(), package_items(json!([item("Small")])));
    let foreign = write_request(foreign.path(), package_items(json!([item("Small")])));
    let mut control = Recorder::default();
    run(&original, &mut control);
    assert_eq!(control.claims.len(), 1, "the original package dispatches");
    let refusal = generate_from_path(
        &original,
        None,
        &mut Outer(&foreign),
        &crate::command::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            refusal,
            Err(GenerateRunFailure::ProofSelection(
                fsl_package::proof::ProofSelectionRefusal::ForeignPackage
            ))
        ),
        "{refusal:?}"
    );
}

fn run(path: &Path, executor: &mut Recorder) -> GenerateResult {
    let limits = crate::command::limits::CommandLimits::generate();
    executor.caller_limits = None;
    let result = generate_from_path(
        path,
        None,
        executor,
        &limits,
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .expect("a typed outcome");
    if let Some(held) = executor.caller_limits {
        assert!(
            std::ptr::eq(held, &limits),
            "retain the provided settings owner"
        );
    }
    result
}

/// The request refuses at admission, naming the missing `file` member.
fn assert_refused_naming_file(path: &Path, executor: &mut Recorder) {
    let refusal = generate_from_path(
        path,
        None,
        executor,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the request refuses");
    assert!(
        refusal.to_string().contains("/request/extensions/0/file"),
        "{refusal}"
    );
}

fn package_items(items: Value) -> Value {
    json!({"models":[],"package":{"directory":"handoff"},"kani":serde_json::from_str::<Value>(KANI).unwrap(),"items":items})
}

fn item(claim: &str) -> Value {
    json!({"claim":claim,"kind":"value-validity","backend":"kani","target":"proof-harness"})
}

/// Runs `f` over the package route's admitted inputs of the handoff in
/// `directory`, as an executor's `prepare` sees them; nothing is generated.
fn with_inputs<R>(
    directory: &Path,
    models: Value,
    f: impl FnOnce(&mut GeneratePackageInputs) -> R,
) -> R {
    struct Probe<F, R>(Option<F>, Option<R>);
    impl<F: FnOnce(&mut GeneratePackageInputs) -> R, R> GenerateExecutor for Probe<F, R> {
        type Prepared = Prepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            _cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Package(package) = inputs else {
                panic!("the package route")
            };
            let f = self.0.take().expect("prepared once");
            self.1 = Some(f(package));
            Err(GenerateSettlement::from_diagnostic(
                GenerateTerminal::Unsupported,
                fsl_replay::outcome::OutcomeDiagnostic::new(
                    None,
                    "unsupported_projection",
                    None,
                    "probe",
                ),
            ))
        }
        fn generate_item(
            &mut self,
            _: &Self::Prepared,
            _dispatch: &GenerateDispatch<'_>,
        ) -> GenerateExecution {
            unreachable!()
        }
    }
    let mut probe = Probe(Some(f), None);
    let mut request = package_items(json!([item("Small")]));
    request["models"] = models;
    let path = write_request(directory, request);
    generate_from_path(
        &path,
        None,
        &mut probe,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .expect("the package route admits");
    probe.1.expect("the package route reached the executor")
}

fn the_package(directory: &Path) -> filament_contract_model::CheckedPackageV2 {
    with_inputs(directory, json!([]), |inputs| inputs.package().clone())
}

/// A function clause joins its identities under the storage owner retained
/// at admission and returns that owner's typed stop when no space remains.
#[test]
#[trace("FR-255-AC-19", "FR-285-AC-3")]
fn function_claim_join_preserves_its_storage_stop() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, json!({}));
    let path = write_request(directory.path(), package_items(json!([item("Small")])));
    let mut control = Recorder::default();
    assert_eq!(run(&path, &mut control).exit_code, 0);
    assert_eq!(control.parts.len(), 1);
    with_inputs(directory.path(), json!([]), |inputs| {
        let context = FixtureContext::new();
        let route = inputs
            .requirement_rows(context.bounds(), context.storage())
            .claim_route(
                "Small",
                filament_checked::model::capability::Capability::ValueValidity,
            )
            .expect("the function claim resolves before storage is exhausted");
        let subject = inputs.subject().clone();
        let owner = context.storage();
        let _reserved = owner
            .reserve(owner.bound() - owner.live())
            .expect("the fixture can reserve the remaining live storage");
        let failure = inputs
            .route_context_for(&route, 0, &subject, context.bounds(), owner)
            .expect_err("the function identity join requires more storage");
        assert!(
            matches!(
                &failure,
                GeneratePackageItemError::Stopped(record)
                    if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        && record.bound == Some(owner.bound())
            ),
            "{failure:?}"
        );
    });
}

#[test]
#[trace("FSpec-FR-834-AC-23", "FR-940-AC-71")]
fn a_boolean_function_claim_resolves_to_its_body_root_and_reaches_the_generator() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, json!({}));
    let package = the_package(directory.path());
    let view = fsl_package::BarePackage::new(&package);
    let context = FixtureContext::new();
    let (bounds, storage) = (context.bounds(), context.storage());
    // The independent expectation: the function's node and its body root.
    let function = fsl_package::AnalysisView::value_function(&view, "Small").unwrap();
    let body = fsl_package::AnalysisView::value_function_clause(&view, &function, bounds, storage)
        .expect("the checked function clause read completes")
        .expect("the function has a clause body");
    // Clause and claim names resolve no function.
    assert!(fsl_package::AnalysisView::value_function(&view, "Unused").is_none());
    assert!(fsl_package::AnalysisView::value_function(&view, "Missing").is_none());
    let expected = body
        .occurrences
        .iter()
        .filter(|occurrence| matches!(occurrence.origin().role().as_str(), "claim" | "declaration"))
        .min()
        .expect("a Boolean clause body has a claim or declaration occurrence");

    let path = write_request(directory.path(), package_items(json!([item("Small")])));
    let mut recorder = Recorder::default();
    let result = run(&path, &mut recorder);
    assert_eq!(result.exit_code, 0, "{:?}", result.outcome.items());
    assert_eq!(recorder.claims.len(), 1);
    assert_eq!(&recorder.claims[0].1, expected);
    assert_eq!(expected.node(), &body.node);
    let parts = &recorder.parts[0];
    assert_eq!(&parts.occurrence, expected);
    assert_eq!(
        parts.kind,
        filament_checked::model::capability::Capability::ValueValidity
    );
    assert_eq!(
        parts.extent,
        fsl_route::request::ExtentClassification::Bounded
    );
    let node_text = expected
        .node()
        .to_identity_text(bounds, storage)
        .expect("the expected node has a canonical spelling");
    let occurrence_text = expected
        .render(bounds, storage)
        .expect("the expected occurrence has a canonical spelling");
    for artifact in result.outcome.items()[0]["artifacts"].as_array().unwrap() {
        for entry in artifact["source_map"].as_array().unwrap() {
            assert_eq!(entry["node"], node_text.as_str());
            assert_eq!(entry["occurrence"], occurrence_text.as_str());
        }
    }

    // A name no declaration carries is `invalid-request` for that item only.
    let path = write_request(
        directory.path(),
        package_items(json!([item("Missing"), item("Small")])),
    );
    let mut recorder = Recorder::default();
    let result = run(&path, &mut recorder);
    assert_eq!(result.outcome.items()[0]["result"], "invalid-request");
    assert_eq!(result.outcome.items()[1]["result"], "generated");
    assert_eq!(recorder.claims.len(), 1);
}

#[test]
#[trace("FSpec-FR-322-AC-66", "FSpec-FR-834-AC-23")]
fn original_signature_routes_a_wrapped_protocol_clause_before_body_evaluation() {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    std::fs::write(
        root.join("counter.json"),
        include_str!("../../../tests/fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    std::fs::write(
        root.join("library.native"),
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function ready using v(n: Int[0, 2]): Boolean pure { n = 0 }
"#,
    )
    .unwrap();
    let models = json!([{
        "format":"semantic-ir/2.0.0",
        "source":{"file":"counter.json","authority":"test","identity":"test/counter",
                  "document":"Counter","formal_revision":1}
    }]);
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile p = "filament.protocol.finite-global/v1";
import "test/ready-lib" as lib;
model M = "test/counter";
function Decoy using v(n: Int[0, 2]): Boolean pure { n = 0 and (protocol Other) }
function Wrapped using v(n: Int[0, 2]): Boolean pure { lib::ready(n) and (protocol Wanted) }
protocol Wanted using p over (input: M::Counter) on origin {
    role Actor on M::Counter;
    run sequence Main { }
    finish End as (outcome: Boolean) { true };
}
protocol Other using p over (input: M::Counter) on origin {
    role Actor on M::Counter;
    run sequence Main { }
    finish End as (outcome: Boolean) { true };
}
"#;
    compile(
        root,
        source,
        json!({
            "models": models,
            "libraries": [{"identity": "test/ready-lib", "source": {
                "file": "library.native", "authority": "test",
                "identity": "test/ready-lib", "document": "Ready", "formal_revision": 1
            }}]
        }),
    );
    let mut request = package_items(json!([item("Wrapped")]));
    request["models"] = models;
    let path = write_request(root, request);
    let mut recorder = Recorder::default();
    let result = run(&path, &mut recorder);
    assert_eq!(result.exit_code, 0, "{:?}", result.outcome.items());
    assert_eq!(recorder.claims.len(), 1);
    assert_eq!(
        recorder.parts[0].extent,
        fsl_route::request::ExtentClassification::Bounded
    );
    assert_eq!(recorder.protocol_targets, ["Wanted"]);
}

#[test]
#[trace("FSpec-FR-834-AC-24", "FSpec-FR-834-AC-25", "FR-940-AC-71")]
fn a_function_that_is_no_form_resolves_and_settles_unsupported_after_selection() {
    use fsl_analyze::analyze::document::{package_value_claim, ValueClaim};
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FUNCTIONS, json!({}));
    let package = the_package(directory.path());
    let view = fsl_package::BarePackage::new(&package);
    let context = FixtureContext::new();
    let (bounds, storage) = (context.bounds(), context.storage());
    // The shared definition names the variants; generate holds no test of its own.
    assert!(matches!(
        package_value_claim(&view, "Small", None, bounds, storage)
            .expect("the fixture claim read completes"),
        Some(ValueClaim::Clause { .. })
    ));
    assert!(matches!(
        package_value_claim(&view, "Negate", None, bounds, storage)
            .expect("the fixture claim read completes"),
        Some(ValueClaim::NotAForm { .. })
    ));
    assert!(matches!(
        package_value_claim(&view, "Always", None, bounds, storage)
            .expect("the fixture claim read completes"),
        Some(ValueClaim::Pending { .. })
    ));

    let path = write_request(
        directory.path(),
        package_items(json!([item("Negate"), item("Always"), item("Small")])),
    );
    let mut recorder = Recorder::default();
    let result = run(&path, &mut recorder);
    let items = result.outcome.items();
    for (index, name) in [(0, "Negate"), (1, "Always")] {
        assert_eq!(items[index]["result"], "unsupported", "{name}: {items:?}");
        assert!(items[index]["artifacts"].as_array().unwrap().is_empty());
        let diagnostic = &items[index]["diagnostics"][0];
        assert_eq!(diagnostic["code"], "unsupported_projection", "{name}");
        assert_eq!(diagnostic["cause"], "unsupported-requested-capability");
        let details = &diagnostic["details"];
        assert_eq!(details["kind"], "value-validity");
        assert_eq!(details["backend"], "kani");
        assert_eq!(details["target"], "proof-harness");
        assert_eq!(details["claim_occurrence"]["role"], "declaration");
        assert_eq!(details["function"], name);
    }
    assert_eq!(items[2]["result"], "generated", "a sibling still generates");
    assert_eq!(
        recorder.claims.len(),
        1,
        "the generator ran for the form only"
    );

    // FR-290 selection keeps precedence: a settled selection is not replaced.
    let mut recorder = Recorder {
        settle_all: true,
        ..Recorder::default()
    };
    let result = run(&path, &mut recorder);
    assert!(result
        .outcome
        .items()
        .iter()
        .all(|item| item["result"] == "invalid-request"));
}

fn fields<T: serde::de::DeserializeOwned>() -> BTreeSet<String> {
    let error = match serde_json::from_str::<T>(r#"{"no-such-member-":1}"#) {
        Ok(_) => panic!("an unknown member is refused"),
        Err(error) => error.to_string(),
    };
    error
        .split("expected one of ")
        .nth(1)
        .expect("serde names the closed field set")
        .split('`')
        .skip(1)
        .step_by(2)
        .map(str::to_owned)
        .collect()
}

#[test]
#[trace("FSpec-FR-834-AC-21", "FSpec-FR-834-AC-22", "FSpec-FR-520-AC-21")]
fn generate_admits_every_shared_request_member_and_adds_only_kani() {
    let mut analyze = fields::<AnalyzeRequest>();
    assert!(
        analyze.remove("engine_set"),
        "analyze owns its registry selector"
    );
    assert!(
        analyze.remove("evidence"),
        "independent checking is an execution option"
    );
    let listed: BTreeSet<String> = crate::command::wire::SHARED_ANALYZE_REQUEST_MEMBERS
        .iter()
        .map(|name| (*name).to_owned())
        .collect();
    assert_eq!(
        analyze, listed,
        "the list is the analyze reader's own fields"
    );
    let wire = fields::<GenerateRequestWire>();
    let mut expected = listed.clone();
    expected.insert("kani".to_owned());
    assert_eq!(wire, expected, "generate's probe is the list plus kani");
    assert_eq!(
        fields::<GenerateItemWire>(),
        ["claim", "kind", "target", "backend", "required"]
            .map(str::to_owned)
            .into_iter()
            .collect::<BTreeSet<_>>()
    );
    for name in &listed {
        let document = json!({"format":"native-generate/1","request":{ name: null }});
        let refused = GenerateRequest::admit(document).err();
        assert!(
            refused.is_none_or(|error| error.message != "unknown request member"),
            "`{name}` is a shared member"
        );
    }
    let document = json!({"format":"native-generate/1","request":{"evidence":"checked"}});
    assert_eq!(
        GenerateRequest::admit(document).unwrap_err().message,
        "unknown request member"
    );
    let document = json!({"format":"native-generate/1","request":{"no-such-member":1}});
    assert_eq!(
        GenerateRequest::admit(document).unwrap_err().message,
        "unknown request member"
    );
    let document = json!({"format":"native-generate/1","request":{"engine_set":"empty"}});
    assert_eq!(
        GenerateRequest::admit(document).unwrap_err().message,
        "unknown request member"
    );
}

const EVENT_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
    record Sample { ok: Boolean; }\n\
    temporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";

fn source_request(directory: &Path, extra: Value) -> PathBuf {
    std::fs::write(directory.join("unit.native"), EVENT_UNIT).unwrap();
    let mut request = json!({
        "program":{"source":{"file":"unit.native","authority":"agent-ix",
            "identity":"test:claims","document":"Claims","formal_revision":1}},
        "items":[{"claim":"Unused","kind":"temporal-satisfaction","backend":"kani","target":"aot-crate"}]
    });
    for (key, value) in extra.as_object().unwrap() {
        request[key] = value.clone();
    }
    write_request(directory, request)
}

#[test]
#[trace("FSpec-FR-834-AC-21", "FSpec-FR-834-AC-22", "FR-640-AC-18")]
fn clocks_are_admitted_with_a_program_and_refused_beside_a_package() {
    let directory = tempfile::tempdir().unwrap();
    let clocks = json!({"events":{"kind":"event_position","sequence_authority":"events"}});

    // The source route admits `clocks`: the lifecycle hands the selection on.
    let mut recorder = Recorder::default();
    run(
        &source_request(directory.path(), json!({"clocks": clocks.clone()})),
        &mut recorder,
    );
    assert_eq!(recorder.clocks, Some(Some(true)));

    // What the driver lowers with it: the package's `temporal_bindings` row of
    // the clause holds the `event_position` clock `events`.
    let with = tempfile::tempdir().unwrap();
    compile(with.path(), EVENT_UNIT, json!({"clocks": clocks.clone()}));
    let bindings = with_inputs(with.path(), json!([]), |inputs| {
        let view = fsl_package::BarePackage::new(inputs.package());
        let clause = fsl_package::AnalysisView::claim_name(&view, "Unused")
            .expect("the temporal clause name resolves");
        inputs
            .package()
            .temporal_bindings()
            .unwrap_or_default()
            .iter()
            .filter(|row| row.declaration == clause.declaration)
            .map(|row| serde_json::to_value(row).unwrap())
            .collect::<Vec<_>>()
    });
    assert_eq!(bindings.len(), 1, "{bindings:?}");
    assert_eq!(bindings[0]["clock_name"], "events");
    assert_eq!(bindings[0]["clock"]["kind"], "event_position");
    assert_eq!(bindings[0]["clock"]["sequence_authority"], "events");

    // Without `clocks` the same clause refuses `missing-clock-selection`.
    let without = tempfile::tempdir().unwrap();
    let refusal = try_compile(without.path(), EVENT_UNIT, json!({})).expect_err("no clocks");
    assert_eq!(refusal.category().exit_code(), 20);
    assert_eq!(
        refusal.value().unwrap()["details"]["cause"],
        "missing-clock-selection"
    );
    let mut recorder = Recorder::default();
    run(&source_request(without.path(), json!({})), &mut recorder);
    assert_eq!(
        recorder.clocks,
        Some(None),
        "the request carries no selection"
    );

    for bad in [
        json!({"events":{"kind":"no-such-kind"}}),
        json!({"events":{"kind":"event_position","sequence_authority":""}}),
    ] {
        let mut recorder = Recorder::default();
        let result = run(
            &source_request(directory.path(), json!({"clocks": bad})),
            &mut recorder,
        );
        assert_eq!(result.exit_code, 20, "{:?}", result.outcome.items());
        assert!(recorder.clocks.is_none(), "refused before the driver");
        assert!(
            serde_json::to_string(result.outcome.items())
                .unwrap()
                .contains("clocks"),
            "{:?}",
            result.outcome.items()
        );
    }

    compile(directory.path(), SMALL, json!({}));
    let mut package = package_items(json!([item("Small")]));
    package["clocks"] = clocks;
    let mut recorder = Recorder::default();
    let result = run(&write_request(directory.path(), package), &mut recorder);
    assert_eq!(result.exit_code, 20);
    assert!(recorder.claims.is_empty());
    assert!(serde_json::to_string(result.outcome.items())
        .unwrap()
        .contains("clocks"));
}

const RETENTION_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile r = \"ext.retention\";\n\
    retention Audit { subject: \"audit\", days: 30 }\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n";

#[test]
#[trace("FSpec-FR-834-AC-22", "FR-660-AC-8")]
fn extensions_select_the_catalog_the_package_links_and_a_missing_file_refuses() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("retention.json"),
        json!({
            "grammar_schema": {"productions": [
                {"keyword": "retention", "clauses": ["subject", "days"]}]},
            "typed_node_schema": {"nodes": [
                {"keyword": "retention", "node_kind": "retention", "clauses": [
                    {"name": "subject", "type": "Text"},
                    {"name": "days", "type": "Int[1, 3650]"}]}]}
        })
        .to_string(),
    )
    .unwrap();
    let entry =
        json!([{"authority":"agent-ix","identity":"ext.retention","file":"retention.json"}]);
    compile(
        directory.path(),
        RETENTION_UNIT,
        json!({"extensions": entry.clone()}),
    );

    // An unreadable entry file refuses on the package route at the request's
    // `extensions` read; the same package request without the entry is
    // admitted, so the route fails only because it reads `extensions`
    // (FR-660-AC-8). A package that carries an extension form is covered by
    // `a_package_with_an_extension_form_reads_against_the_supplied_definition`.
    let plain = tempfile::tempdir().unwrap();
    compile(plain.path(), SMALL, json!({}));
    let mut recorder = Recorder::default();
    let baseline = run(
        &write_request(plain.path(), package_items(json!([item("Small")]))),
        &mut recorder,
    );
    assert_eq!(baseline.exit_code, 0, "{:?}", baseline.outcome.items());
    assert_eq!(recorder.claims.len(), 1);
    // A valid `extensions` entry beside a package with no extension form is
    // admitted and the item generates exactly once (FR-660-AC-8).
    std::fs::write(
        plain.path().join("retention.json"),
        std::fs::read_to_string(directory.path().join("retention.json")).unwrap(),
    )
    .unwrap();
    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = entry.clone();
    let mut recorder = Recorder::default();
    let admitted = run(&write_request(plain.path(), package), &mut recorder);
    assert_eq!(admitted.exit_code, 0, "{:?}", admitted.outcome.items());
    assert_eq!(recorder.claims.len(), 1, "exactly one generator call");

    std::fs::write(plain.path().join("broken.json"), "not json").unwrap();
    let mut package = package_items(json!([item("Small")]));
    package["extensions"] =
        json!([{"authority":"agent-ix","identity":"ext.broken","file":"broken.json"}]);
    let mut recorder = Recorder::default();
    let broken = generate_from_path(
        &write_request(plain.path(), package),
        None,
        &mut recorder,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    );
    let text = match broken {
        Err(error) => format!("{error:?}"),
        Ok(result) => {
            assert_ne!(result.exit_code, 0, "{:?}", result.outcome.items());
            format!("{:?}", result.outcome.items())
        }
    };
    assert!(recorder.claims.is_empty(), "{text}");

    // Without it the catalog link refuses and nothing generates.
    let mut recorder = Recorder::default();
    let path = write_request(directory.path(), package_items(json!([item("Small")])));
    let refused = generate_from_path(
        &path,
        None,
        &mut recorder,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    );
    let text = match refused {
        Err(error) => format!("{error:?}"),
        Ok(result) => {
            assert_ne!(result.exit_code, 0);
            format!("{:?}", result.outcome.items())
        }
    };
    assert!(recorder.claims.is_empty(), "{text}");
    assert!(
        text.contains("invalid_package"),
        "the catalog link refuses the package as invalid_package: {text}"
    );

    // An entry that names no `file` refuses at admission naming `file`, on
    // both routes (FR-834-AC-22).
    let missing_file = || json!([{"authority":"agent-ix","identity":"ext.retention"}]);
    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = missing_file();
    let mut recorder = Recorder::default();
    assert_refused_naming_file(&write_request(directory.path(), package), &mut recorder);
    assert!(recorder.claims.is_empty());
    let mut recorder = Recorder::default();
    assert_refused_naming_file(
        &source_request(
            directory.path(),
            json!({"extensions": missing_file(),
                "clocks":{"events":{"kind":"event_position","sequence_authority":"events"}}}),
        ),
        &mut recorder,
    );
    assert!(recorder.clocks.is_none());

    // A valid `extensions` member is admitted beside `program`.
    let mut recorder = Recorder::default();
    run(
        &source_request(
            directory.path(),
            json!({"extensions": entry,
                "clocks":{"events":{"kind":"event_position","sequence_authority":"events"}}}),
        ),
        &mut recorder,
    );
    assert_eq!(recorder.clocks, Some(Some(true)), "admitted beside program");
}

/// Settles every item unsupported: the analyze run reaches no provider, so
/// only package admission is observed.
struct NoProvider;

impl fsl_analyze::analyze::document::Negotiate for NoProvider {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        Ok((fsl_route::routing::RouteDisposition::Unsupported, None))
    }
}

/// The package route's outcome text over `request`: the refusal, or the
/// outcome items.
fn generate_text(directory: &Path, request: Value) -> (Option<u8>, String, usize) {
    let mut recorder = Recorder::default();
    let result = generate_from_path(
        &write_request(directory, request),
        None,
        &mut recorder,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    );
    match result {
        Err(error) => (None, format!("{error:?}"), recorder.claims.len()),
        Ok(result) => (
            Some(result.exit_code),
            format!("{:?}", result.outcome.items()),
            recorder.claims.len(),
        ),
    }
}

fn analyze_text(directory: &Path, extensions: Option<Value>) -> (Option<u8>, String) {
    let mut request = json!({"models":[],"package":{"directory":"handoff"},
        "items":[{"claim":"Small","kind":"value-validity"}]});
    if let Some(extensions) = extensions {
        request["extensions"] = extensions;
    }
    let path = directory.join("analyze.json");
    std::fs::write(
        &path,
        json!({"format":"native-analyze/1","request":request}).to_string(),
    )
    .unwrap();
    match crate::command::analyze::analyze(&path, &mut NoProvider, &Cancel::new()) {
        Err(error) => (None, format!("{error:?}")),
        Ok(result) => (Some(result.exit_code), format!("{:?}", result.value)),
    }
}

#[test]
#[trace("FSpec-FR-834-AC-22", "FR-660-AC-9")]
fn a_package_with_an_extension_form_reads_against_the_supplied_definition() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("retention.json"),
        json!({
            "grammar_schema": {"productions": [
                {"keyword": "retention", "clauses": ["subject", "days"]}]},
            "typed_node_schema": {"nodes": [
                {"keyword": "retention", "node_kind": "retention", "clauses": [
                    {"name": "subject", "type": "Text"},
                    {"name": "days", "type": "Int[1, 3650]"}]}]}
        })
        .to_string(),
    )
    .unwrap();
    let entry =
        json!([{"authority":"agent-ix","identity":"ext.retention","file":"retention.json"}]);
    compile(
        directory.path(),
        RETENTION_UNIT,
        json!({"extensions": entry.clone()}),
    );

    // The entry absent, or its file unreadable: the route refuses.
    let (exit, absent, calls) =
        generate_text(directory.path(), package_items(json!([item("Small")])));
    assert_eq!(exit, Some(20), "{absent}");
    assert!(
        absent.contains("invalid_package")
            && absent.contains("/semantic_graph/nodes/8/body/definition"),
        "{absent}"
    );
    assert_eq!(calls, 0);
    let mut unreadable = package_items(json!([item("Small")]));
    unreadable["extensions"] =
        json!([{"authority":"agent-ix","identity":"ext.retention","file":"gone.json"}]);
    let (_, gone, calls) = generate_text(directory.path(), unreadable);
    assert!(
        gone.contains("io-error") && gone.contains("gone.json"),
        "{gone}"
    );
    assert_eq!(calls, 0);
    let (_, analyze_absent) = analyze_text(directory.path(), None);
    assert!(
        analyze_absent.contains("InvalidPackage")
            && analyze_absent.contains("/semantic_graph/nodes/8/body/definition"),
        "{}",
        analyze_absent
    );

    // The entry supplied: the definition is held and the item generates.
    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = entry.clone();
    let (exit, text, calls) = generate_text(directory.path(), package);
    assert_eq!(exit, Some(0), "{text}");
    assert_eq!(calls, 1, "exactly one generator call: {text}");

    let (exit, text) = analyze_text(directory.path(), Some(entry));
    assert_eq!(exit, Some(21), "{text}");
    assert!(
        text.contains("claim_name\": String(\"Small\")")
            && text.contains("category\": String(\"unsupported\")"),
        "Small settles unsupported with no provider: {text}"
    );

    // An unused entry whose definition cannot be held changes nothing.
    let plain = tempfile::tempdir().unwrap();
    compile(plain.path(), SMALL, json!({}));
    std::fs::write(plain.path().join("bad.json"), "{}").unwrap();
    let bad = json!([{"authority":"agent-ix","identity":"ext.bad","file":"bad.json"}]);
    let (exit, text, calls) = generate_text(plain.path(), package_items(json!([item("Small")])));
    assert_eq!((exit, calls), (Some(0), 1), "{text}");
    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = bad.clone();
    let (exit, text, calls) = generate_text(plain.path(), package);
    assert_eq!((exit, calls), (Some(0), 1), "{text}");
    let (exit, text) = analyze_text(plain.path(), Some(bad));
    assert_eq!(exit, Some(21), "{text}");
    assert!(text.contains("claim_name\": String(\"Small\")"), "{text}");
}

const SWITCH: &str = include_str!("../../../../examples/switch-transition/switch.native");
const SWITCH_MODEL: &str =
    include_str!("../../../../examples/switch-transition/switch.semantic-ir.json");

fn switch_models() -> Value {
    json!([{"format":"semantic-ir/2.0.0","source":{"file":"model.json","authority":"test",
        "identity":"test/orders","document":"Switch","formal_revision":1}}])
}

/// The switch model's unit with `extra` declarations after it.
fn compile_switch(directory: &Path, extra: &str) {
    std::fs::write(directory.join("model.json"), SWITCH_MODEL).unwrap();
    compile(
        directory,
        &format!("{SWITCH}{extra}"),
        json!({"models": switch_models()}),
    );
}

/// The independent oracle for a FR-094 clause function: a pure function whose
/// body carries the trailing `clause` binding.
fn is_clause_function(node: &filament_contract_model::CheckedSemanticNodeV2) -> bool {
    node.semantic_form.as_ref() == "pure_function"
        && matches!(&node.body, filament_contract_model::CheckedTerm::Aggregate { members, .. }
            if members.iter().any(|member| matches!(member,
                filament_contract_model::CheckedTerm::Binding { name, .. }
                    if matches!(name.kind(),
                        filament_contract_model::CheckedBindingNameKind::Clause))))
}

fn bare_with_supply(inputs: &mut GeneratePackageInputs) -> fsl_package::BarePackage<'_> {
    fsl_package::BarePackage::new(&inputs.package)
        .with_supply(
            fsl_package::BareSupply {
                identities: &inputs.identity_rows,
                equality: inputs.equality_rows(),
            },
            &inputs.bounds,
            &inputs.storage,
        )
        .expect("the identity supply joins")
}

/// Fixture S: a unit whose own `object` declares operations with `pre`,
/// `post` and `body` clauses. Each lowers to a FR-094 clause function with a
/// multi-segment declaration (`Order`, `measure`, `precondition`, `Qs`, ...).
const CLAUSE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile P = \"filament.model.complete/v1\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    object Order identity (total) {\n\
      total: Int[0, 9];\n\
      note: Text[0, 8; nfc]?;\n\
      population orders;\n\
      operation measure(n: Integer): Integer;\n\
      operation tally(): Integer;\n\
      operation scaled(n: Integer): Integer;\n\
      operation bump(): Boolean modifies self.total;\n\
    }\n\
    object Sub extends Order {\n\
      operation measure(m: Integer): Integer redefines Order::measure;\n\
      operation scaled(m: Integer): Integer redefines Order::scaled;\n\
    }\n\
    abstract object Shape { population shapes; }\n\
    invariant I using P on Order at current { self.total >= 0 }\n\
    pre Q using P on Order::bump { self.total < 9 }\n\
    post R using P on Order::bump { self.total > pre(self.total) }\n\
    body B using P on Sub::measure(m) { m }\n\
    body C using P on Order::measure(n) { n }\n\
    pre Qs using P on Order::measure { self.total >= 0 }\n\
    invariant Sized using P on Order at current { self.measure(0) >= 0 }\n";

#[test]
#[trace("FR-940-AC-71")]
fn a_model_clause_function_is_no_function_a_request_name_selects() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), CLAUSE_UNIT, json!({}));
    let last = with_inputs(directory.path(), json!([]), |inputs| {
        let view = fsl_package::BarePackage::new(inputs.package());
        let lasts: Vec<String> = inputs
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| is_clause_function(node))
            .filter_map(|node| node.declaration.as_ref())
            .filter(|declared| declared.qualified_name.len() > 1)
            .filter_map(|declared| declared.qualified_name.last().map(ToString::to_string))
            .collect();
        assert!(
            !lasts.is_empty(),
            "the unit carries a FR-094 clause function with a declaration: {:?}",
            inputs
                .package()
                .resolved_graph()
                .nodes
                .iter()
                .map(|n| (
                    n.semantic_form.as_ref().to_owned(),
                    n.declaration.as_ref().map(|d| d.qualified_name.clone())
                ))
                .collect::<Vec<_>>()
        );
        for last in &lasts {
            assert!(
                fsl_package::AnalysisView::value_function(&view, last).is_none(),
                "a clause function is selected by no name: {last}"
            );
        }
        // A last segment that is a plain identifier (`body` is reserved).
        lasts
            .iter()
            .find(|last| last.as_str() != "body")
            .unwrap_or_else(|| {
                panic!("a clause function with an identifier last segment: {lasts:?}")
            })
            .clone()
    });

    // A user function whose last segment equals the clause function's is the
    // one function the name selects, and the by-name call routes (`fsl run`'s
    // package call, `fsl-eval` bare calls) project exactly that function.
    let user = tempfile::tempdir().unwrap();
    compile(
        user.path(),
        &format!("{CLAUSE_UNIT}function {last} using v(): Int[0, 9] pure {{ 7 }}\n"),
        json!({}),
    );
    with_inputs(user.path(), json!([]), |inputs| {
        let context = FixtureContext::new();
        let (bounds, storage) = (context.bounds(), context.storage());
        let bare = bare_with_supply(inputs);
        let function = fsl_package::AnalysisView::value_function(&bare, &last)
            .expect("the user function is the one function the name selects");
        let node = bare
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == function.node)
            .unwrap();
        assert!(!is_clause_function(node));
        assert_eq!(node.declaration.as_ref().unwrap().qualified_name.len(), 1);
        let key = bare
            .node_key(&function.node, bounds, storage)
            .expect("the node key read completes")
            .expect("the user function has a structural key");
        let by_name = bare
            .project_function(&last, bounds, storage)
            .expect("the projection by name completes")
            .expect("the function projects by name");
        assert_eq!(by_name.selected_function().unwrap().node, &key);
        let by_node = bare
            .project_value_function(&function, bounds, storage)
            .expect("the projection by node completes")
            .expect("the function projects by node");
        assert_eq!(by_node.selected_function().unwrap().node, &key);
        let body = bare
            .function_body(&last, bounds, storage)
            .expect("the function body read completes")
            .expect("the function body resolves by name");
        assert_eq!(
            Some(body.node),
            bare.value_function_body(&function, bounds, storage)
                .unwrap()
                .map(|body| body.node)
        );
    });
}

const EVENT_FUNCTION_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
    record Sample { ok: Boolean; }\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n\
    temporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";

#[test]
#[trace("FR-940-AC-71")]
fn a_temporal_clause_name_and_a_claim_name_are_claims_and_select_no_function() {
    use fsl_analyze::analyze::document::package_value_claim;
    use fsl_package::AnalysisView;
    let context = FixtureContext::new();
    let (bounds, storage) = (context.bounds(), context.storage());
    let clocks = json!({"events":{"kind":"event_position","sequence_authority":"events"}});
    let directory = tempfile::tempdir().unwrap();
    compile(
        directory.path(),
        EVENT_FUNCTION_UNIT,
        json!({"clocks": clocks}),
    );
    with_inputs(directory.path(), json!([]), |inputs| {
        let view = fsl_package::BarePackage::new(inputs.package());
        // `temporal_clause_names` row: a claim, no function.
        assert!(view.claim_name("Unused").is_some());
        assert!(view.value_function("Unused").is_none());
        assert!(package_value_claim(&view, "Unused", None, bounds, storage)
            .expect("the temporal name lookup completes")
            .is_none());
        // A function is a function and no claim.
        assert!(view.claim_name("Small").is_none());
        assert!(view.value_function("Small").is_some());
    });

    // `claim_names` row: the model's authored postcondition.
    let switch = tempfile::tempdir().unwrap();
    compile_switch(switch.path(), "");
    with_inputs(switch.path(), switch_models(), |inputs| {
        let view = fsl_package::BarePackage::new(inputs.package());
        assert!(view.claim_name("Q1").is_some());
        assert!(view.value_function("Q1").is_none());
        assert!(package_value_claim(&view, "Q1", None, bounds, storage)
            .expect("the postcondition name lookup completes")
            .is_none());
    });
}

#[test]
#[trace("FR-940-AC-71", "FSpec-FR-834-AC-24", "FSpec-FR-834-AC-25")]
fn analyze_and_generate_resolve_one_occurrence_and_one_declined_result() {
    use fsl_analyze::analyze::document::{
        clause_target, package_value_claim, ClauseTarget, ValueClaim,
    };
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FUNCTIONS, json!({}));
    with_inputs(directory.path(), json!([]), |inputs| {
        let kind = filament_checked::model::capability::Capability::ValueValidity;
        let context = FixtureContext::new();
        let (bounds, storage) = (context.bounds(), context.storage());
        let rows = GeneratePackageRequirementRows::new(&inputs.package, bounds, storage);
        let view = fsl_package::BarePackage::new(&inputs.package);
        for name in ["Small", "Negate", "Always"] {
            // analyze's resolution and generate's, over the same package.
            let claim = package_value_claim(&view, name, None, bounds, storage)
                .expect("the fixture claim read completes")
                .expect("the authored function resolves as a claim");
            let expected = match &claim {
                ValueClaim::Clause { claim, .. } | ValueClaim::NotAForm { claim, .. } => {
                    claim.clone()
                }
                ValueClaim::Pending { function } => semantic_value::provenance::OccurrenceKey::new(
                    view.node_key(&function.node, bounds, storage)
                        .expect("the declaration key read completes")
                        .expect("the declaration has a structural key"),
                    fixture_origin("declaration", function.declaration.ordinal),
                ),
            };
            let (context, unsupported) = rows.claim_target(name, kind).unwrap();
            assert_eq!(*context.occurrence(), expected, "{name}: one occurrence");
            assert_eq!(
                unsupported.is_some(),
                !matches!(claim, ValueClaim::Clause { .. }),
                "{name}: one declined result"
            );
        }
        // `NoForm` is "not a form" for both: the shared selection says so.
        let bare = bare_with_supply(inputs);
        let negate = fsl_package::AnalysisView::value_function(&bare, "Negate").unwrap();
        let body =
            fsl_package::AnalysisView::value_function_clause(&bare, &negate, bounds, storage)
                .expect("the fixture clause body read completes")
                .expect("Negate has a body");
        let clause = body.occurrences.first().unwrap().clone();
        match clause_target(&bare, &negate, &clause, bounds, storage) {
            ClauseTarget::NotAForm => {}
            ClauseTarget::Unread(refusal) => panic!("the clause target read stopped: {refusal:?}"),
            ClauseTarget::Target(_) => panic!("Negate is a function without a Boolean claim form"),
        }
        drop(bare);
        // Generate over a claim the resolver would not make declines it, never refuses.
        let forced = ValueClaim::Clause {
            function: negate,
            claim: clause,
            semantic_type: None,
        };
        let subject = inputs.subject().clone();
        let error = inputs
            .route_context_for(
                &ClaimRoute::FunctionClause(forced),
                0,
                &subject,
                bounds,
                storage,
            )
            .expect_err("a function that is not a form has no route context");
        assert!(
            matches!(error, GeneratePackageItemError::FunctionNotAForm { .. }),
            "{error}"
        );
    });
}

#[test]
#[trace("FR-940-AC-71")]
fn no_function_filter_by_single_segment_name_remains_outside_the_shared_definition() {
    // The one name-matching rule lives in `analysis_view.rs`; a second
    // single-segment function filter anywhere is a second name table.
    fn scan(directory: &Path, needle: &str, found: &mut Vec<String>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                if path
                    .file_name()
                    .is_some_and(|name| name == "target" || name == "tests")
                {
                    continue;
                }
                scan(&path, needle, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                let function_filter = text.lines().any(|line| line.contains(needle));
                if function_filter {
                    found.push(path.display().to_string());
                }
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let needle = format!("qualified_name.len() {} 1", "==");
    let mut found = Vec::new();
    for member in [
        "fsl-package",
        "fsl-analyze",
        "fsl-replay",
        "fsl-command",
        "fsl-eval",
    ] {
        scan(&root.join(member).join("src"), &needle, &mut found);
    }
    // Protocol-view preparation selects a protocol clause by its protocol
    // name, not a pure function by its single-segment name.
    found.retain(|path| !path.ends_with("fsl-package/src/protocol_view/preparation.rs"));
    // `FunctionSelector::Name` is the call routes' exact single-segment
    // lookup (FR-940 keeps the call route by declared name); a request claim
    // selects through `value_function` and never reaches it.
    found.retain(|path| !path.ends_with("fsl-package/src/reader_protocol_projection.rs"));
    assert!(found.is_empty(), "a second function name table: {found:?}");
    let replay =
        std::fs::read_to_string(root.join("fsl-replay-engine/src/value_check.rs")).unwrap();
    let signature = replay
        .split("pub fn select_package(")
        .nth(1)
        .and_then(|rest| rest.split(')').next())
        .unwrap();
    assert!(
        !signature.contains("&str"),
        "select_package takes the node, not a name"
    );
}

const WIDE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n\
    function Wide using v(n: Integer): Boolean pure { n <= 9 }\n";

/// A function with an unbounded parameter is `unbounded` to FR-290 selection,
/// as analyze classifies it from the same parameter domains, so a registry
/// that advertises only `bounded` has no candidate and the item settles
/// `unsupported` as FR-834 states; the clause is never read as bounded.
#[test]
#[trace("FSpec-FR-834-AC-23", "FR-940-AC-71")]
fn a_function_with_an_unbounded_parameter_is_unbounded_to_selection() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), WIDE, json!({}));
    let path = write_request(
        directory.path(),
        package_items(json!([item("Small"), item("Wide")])),
    );
    let mut recorder = Recorder::default();
    let _ = run(&path, &mut recorder);
    assert_eq!(recorder.parts.len(), 2);
    assert_eq!(
        recorder.parts[0].extent,
        fsl_route::request::ExtentClassification::Bounded
    );
    assert!(recorder.parts[0].unbounded.is_empty());
    assert!(
        matches!(
            recorder.parts[1].extent,
            fsl_route::request::ExtentClassification::Unbounded { .. }
        ),
        "{:?}",
        recorder.parts[1].extent
    );
    assert!(!recorder.parts[1].unbounded.is_empty());
}
