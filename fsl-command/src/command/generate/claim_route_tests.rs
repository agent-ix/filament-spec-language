// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4199 and QSL-4200: function-claim resolution and request-member
//! admission of `native-generate/1`, at the FSL lifecycle. A recording
//! executor stands in for the driver: it resolves every item through
//! `claim_route` as the driver does and records what the lifecycle hands it.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use filament_exact::Cancel;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use crate::command::wire::{AnalyzeRequest, GenerateItemWire, GenerateRequestWire};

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

struct Prepared(filament_contract_model::CheckedPackageV2);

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
}

impl GenerateExecutor for Recorder {
    type Prepared = Prepared;

    fn prepare(
        &mut self,
        inputs: &mut GenerateAdmittedInputs,
        items: &[GenerateRequestItem],
        _cancel: &Cancel,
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
        let subject = package.subject().clone();
        let mut selections = Vec::new();
        for (index, item) in items.iter().enumerate() {
            let kind = fsl_semantics::check::Capability::from_wire(&item.kind).unwrap();
            let route = package.requirement_rows().claim_route(&item.claim, kind);
            selections.push(match route {
                _ if self.settle_all => {
                    GenerateSelection::Settled(GenerateSettlement::from_diagnostic(
                        GenerateTerminal::InvalidRequest,
                        fsl_replay::outcome::OutcomeDiagnostic::new(
                            Some("ambiguous-backend"),
                            "invalid-request",
                            None,
                            "two backends are candidates",
                        ),
                    ))
                }
                Err(error) => {
                    GenerateSelection::Settled(error.settlement_for_item(index, item, None))
                }
                Ok(route) => {
                    let (_, _, parts) = package
                        .route_context_for(&route, index, &subject, 1 << 20)
                        .unwrap();
                    assert_eq!(parts.kind, kind);
                    self.parts.push(parts);
                    GenerateSelection::Selected {
                        backend: "kani".to_owned(),
                    }
                }
            });
        }
        Ok((
            Prepared(package.package().clone()),
            selections,
            vec![GenerateRegistryEntry {
                backend: fsl_foundation::BackendId::new("kani"),
                tool: fsl_analyze::analyze::BackendTool::new("test-driver", "1").unwrap(),
            }],
        ))
    }

    fn generate_item(
        &mut self,
        _prepared: &mut Self::Prepared,
        request_index: usize,
        _item: &GenerateRequestItem,
        backend: &str,
        claim: &GenerateClaimContext,
    ) -> GenerateExecution {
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
                )],
            }],
        }
    }
}

fn compile(directory: &Path, unit: &str, clocks: Option<Value>) {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut request = json!({"format":"native-compile/1","request":{
        "models":[],
        "program":{"source":{"file":"unit.native","authority":"agent-ix",
            "identity":"test:claims","document":"Claims","formal_revision":1}},
        "handoff":{"directory":"handoff","package_name":"test:claims",
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
    }});
    if let Some(clocks) = clocks {
        request["request"]["clocks"] = clocks;
    }
    let path = directory.join("compile.json");
    std::fs::write(&path, request.to_string()).unwrap();
    crate::command::compile(&path).expect("the strict package fixture emits");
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

fn run(path: &Path, executor: &mut Recorder) -> GenerateResult {
    generate_from_path(
        path,
        None,
        executor,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .expect("a typed outcome")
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
    .err()
    .expect("the request refuses");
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

fn the_package(directory: &Path) -> filament_contract_model::CheckedPackageV2 {
    let mut recorder = Recorder::default();
    let path = write_request(directory, package_items(json!([item("Small")])));
    let result = run(&path, &mut recorder);
    assert_eq!(result.exit_code, 0);
    // The package the lifecycle read, for the independent expectation below.
    let bytes = std::fs::read(directory.join("handoff/checked-package.json")).unwrap();
    let _ = bytes;
    let mut inputs = None;
    struct Take<'a>(&'a mut Option<filament_contract_model::CheckedPackageV2>);
    impl GenerateExecutor for Take<'_> {
        type Prepared = Prepared;
        fn prepare(
            &mut self,
            inputs: &mut GenerateAdmittedInputs,
            _items: &[GenerateRequestItem],
            _cancel: &Cancel,
        ) -> GeneratePreparation<Self::Prepared> {
            let GenerateAdmittedInputs::Package(package) = inputs else {
                panic!("package route")
            };
            *self.0 = Some(package.package().clone());
            Err(GenerateSettlement::from_diagnostic(
                GenerateTerminal::Unsupported,
                fsl_replay::outcome::OutcomeDiagnostic::new(
                    None,
                    "unsupported_projection",
                    None,
                    "x",
                ),
            ))
        }
        fn generate_item(
            &mut self,
            _: &mut Self::Prepared,
            _: usize,
            _: &GenerateRequestItem,
            _: &str,
            _: &GenerateClaimContext,
        ) -> GenerateExecution {
            unreachable!()
        }
    }
    generate_from_path(
        &path,
        None,
        &mut Take(&mut inputs),
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    inputs.expect("the package route read a package")
}

#[test]
#[trace("FSpec-FR-834-AC-23", "FSpec-FR-520-AC-16", "FR-940-AC-71")]
fn a_boolean_function_claim_resolves_to_its_body_root_and_reaches_the_generator() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, None);
    let package = the_package(directory.path());
    let view = fsl_package::BarePackage::new(&package);
    // The independent expectation: the function's node and its body root.
    let function = fsl_package::AnalysisView::value_function(&view, "Small").unwrap();
    let body = fsl_package::AnalysisView::value_function_clause(&view, &function).unwrap();
    // Clause and claim names resolve no function.
    assert!(fsl_package::AnalysisView::value_function(&view, "Unused").is_none());
    assert!(fsl_package::AnalysisView::value_function(&view, "Missing").is_none());
    let expected = body
        .occurrences
        .iter()
        .filter(|occurrence| matches!(occurrence.origin().role().as_str(), "claim" | "declaration"))
        .min()
        .expect("a Boolean clause body has a claim or declaration occurrence")
        .clone();

    let path = write_request(directory.path(), package_items(json!([item("Small")])));
    let mut recorder = Recorder::default();
    let result = run(&path, &mut recorder);
    assert_eq!(result.exit_code, 0, "{:?}", result.outcome.items());
    assert_eq!(recorder.claims.len(), 1);
    assert_eq!(recorder.claims[0].1, expected);
    assert_eq!(*expected.node(), body.node);
    let parts = &recorder.parts[0];
    assert_eq!(parts.occurrence, expected);
    assert_eq!(parts.kind, fsl_semantics::check::Capability::ValueValidity);
    assert_eq!(
        parts.extent,
        fsl_route::request::ExtentClassification::Bounded
    );
    for artifact in result.outcome.items()[0]["artifacts"].as_array().unwrap() {
        for entry in artifact["source_map"].as_array().unwrap() {
            assert_eq!(entry["node"], expected.node().to_string());
            assert_eq!(entry["occurrence"], expected.to_string());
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
#[trace(
    "FSpec-FR-834-AC-24",
    "FSpec-FR-834-AC-25",
    "FSpec-FR-520-AC-16",
    "FR-940-AC-71"
)]
fn a_function_that_is_no_form_resolves_and_settles_unsupported_after_selection() {
    use fsl_analyze::analyze::document::{package_value_claim, ValueClaim};
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FUNCTIONS, None);
    let package = the_package(directory.path());
    let view = fsl_package::BarePackage::new(&package);
    // The shared definition names the variants; generate holds no test of its own.
    assert!(matches!(
        package_value_claim(&view, "Small", None),
        Some(ValueClaim::Clause { .. })
    ));
    assert!(matches!(
        package_value_claim(&view, "Negate", None),
        Some(ValueClaim::NotAForm { .. })
    ));
    assert!(matches!(
        package_value_claim(&view, "Always", None),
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
#[trace(
    "FSpec-FR-834-AC-21",
    "FSpec-FR-834-AC-22",
    "FSpec-FR-520-AC-16",
    "FSpec-FR-520-AC-17"
)]
fn generate_admits_every_shared_request_member_and_adds_only_kani() {
    let analyze = fields::<AnalyzeRequest>();
    let listed: BTreeSet<String> = crate::command::wire::ANALYZE_REQUEST_MEMBERS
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
    let document = json!({"format":"native-generate/1","request":{"no-such-member":1}});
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
#[trace(
    "FSpec-FR-834-AC-21",
    "FSpec-FR-834-AC-22",
    "FSpec-FR-520-AC-16",
    "FR-640-AC-18"
)]
fn clocks_are_admitted_on_the_source_route_and_refused_beside_a_package() {
    let directory = tempfile::tempdir().unwrap();
    let clocks = json!({"events":{"kind":"event_position","sequence_authority":"events"}});
    let mut recorder = Recorder::default();
    run(
        &source_request(directory.path(), json!({"clocks": clocks})),
        &mut recorder,
    );
    assert_eq!(
        recorder.clocks,
        Some(Some(true)),
        "the selection reaches the driver"
    );
    let mut recorder = Recorder::default();
    run(&source_request(directory.path(), json!({})), &mut recorder);
    assert_eq!(recorder.clocks, Some(None), "no clocks: no selection");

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

    compile(directory.path(), SMALL, None);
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

#[test]
#[trace("FSpec-FR-834-AC-22", "FSpec-FR-520-AC-17", "FR-660-AC-8")]
fn extensions_are_admitted_on_both_routes_and_a_refused_entry_refuses_on_both() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, None);
    std::fs::write(
        directory.path().join("ext.json"),
        json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":["subject","days"]}]},
            "typed_node_schema":{"nodes":[]}})
        .to_string(),
    )
    .unwrap();
    let entry =
        |file: &str| json!([{"authority":"agent-ix","identity":"ext.retention","file":file}]);
    // An entry that names no `file` (FR-520-AC-17).
    let missing_file = || json!([{"authority":"agent-ix","identity":"ext.retention"}]);

    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = entry("ext.json");
    let mut recorder = Recorder::default();
    let result = run(&write_request(directory.path(), package), &mut recorder);
    assert_eq!(result.exit_code, 0, "{:?}", result.outcome.items());

    let mut package = package_items(json!([item("Small")]));
    package["extensions"] = missing_file();
    let mut recorder = Recorder::default();
    assert_refused_naming_file(&write_request(directory.path(), package), &mut recorder);
    assert!(recorder.claims.is_empty());

    let mut recorder = Recorder::default();
    run(
        &source_request(
            directory.path(),
            json!({"extensions": entry("ext.json"),
                "clocks":{"events":{"kind":"event_position","sequence_authority":"events"}}}),
        ),
        &mut recorder,
    );
    assert_eq!(recorder.clocks, Some(Some(true)), "admitted beside program");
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
                let function_filter = text.lines().any(|line| line.contains(&needle));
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
    // `protocol_view.rs` selects a protocol clause, not a pure function.
    found.retain(|path| !path.ends_with("fsl-package/src/protocol_view.rs"));
    assert!(found.is_empty(), "a second function name table: {found:?}");
    let replay = std::fs::read_to_string(root.join("fsl-replay/src/value_check.rs")).unwrap();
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
    compile(directory.path(), WIDE, None);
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
