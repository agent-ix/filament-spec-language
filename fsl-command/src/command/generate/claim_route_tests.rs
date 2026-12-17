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

const BOUND_OPERATION_CONTRACT_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    model Config = \"example/config-version\";\n\
    post VersionAdvances using v on Config::ConfigVersion::attemptUpdate {\n\
      result implies self.versionNumber >= 0\n\
    }\n\
    abstraction A using v {\n\
      type Config::ConfigVersion to \"store::ConfigVersion\";\n\
      population Config::config_history to \"store::history\";\n\
      operation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n\
    }\n";
const OPERATION_CONTRACT_MODEL: &str =
    include_str!("../../../../examples/config-version/model.semantic-ir.json");

fn operation_contract_models() -> Value {
    json!([{"format":"semantic-ir/2.0.0","source":{"file":"model.json",
        "authority":"agent-ix","identity":"example/config-version",
        "document":"ConfigVersion","formal_revision":1}}])
}

const KANI: &str = r#"{"memory_bytes":1048576,"wall_clock_ms":0,"subject_path":"crate::subject","crate":"src/main.rs","unwind":1}"#;

struct Prepared(filament_contract_model::CheckedPackageV2);

impl GeneratePrepared for Prepared {
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2 {
        &self.0
    }
}

struct PreparedClaimFacts<'a> {
    package: &'a filament_contract_model::CheckedPackageV2,
    facts: GeneratePreparedClaimFacts<'a>,
}

impl GeneratePrepared for PreparedClaimFacts<'_> {
    fn checked_package(&self) -> &filament_contract_model::CheckedPackageV2 {
        self.package
    }

    fn claim_facts(&self, _request_index: usize) -> Option<GeneratePreparedClaimFacts<'_>> {
        Some(self.facts)
    }
}

/// Resolves each item as the driver does, then selects backend `kani`.
#[derive(Default)]
struct Recorder {
    before_projection: (u64, u64),
    projection_denial: Option<(filament_contract_model::NativeJoinChargeKind, u128)>,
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
        let paid = package.native_join_budget().consumed();
        self.before_projection = (paid.work, paid.storage);
        let mut selections = Vec::new();
        for (index, item) in items.iter().enumerate() {
            let kind = fsl_semantics::check::capability_from_wire(&item.kind).unwrap();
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
                    let (_, _, parts) =
                        match package.route_context_for(&route, index, &subject, 1 << 20) {
                            Ok(context) => context,
                            Err(error) => {
                                use filament_contract_model::NativeJoinChargeKind;
                                let budget = package.native_join_budget();
                                self.projection_denial = budget.first_unpaid().map(|denied| {
                                    let paid = match denied.kind {
                                        NativeJoinChargeKind::Work => budget.consumed().work,
                                        NativeJoinChargeKind::Storage => budget.consumed().storage,
                                    };
                                    (denied.kind, u128::from(paid) + denied.amount)
                                });
                                return Err(error.settlement_for_item(index, item, None));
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
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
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
            _: &mut Self::Prepared,
            _: usize,
            _: &GenerateRequestItem,
            _: &str,
            _: &GenerateClaimContext,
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

/// The native caller allowance is shared by admission and the join for the
/// function clause. Reaching the latter must preserve the denied setting.
#[test]
#[trace("FR-255-AC-19", "FR-285-AC-3")]
fn function_claim_join_limit() {
    use filament_contract_model::NativeJoinChargeKind;
    use fsl_foundation::{Setting, SettingName};
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, json!({}));
    let path = write_request(directory.path(), package_items(json!([item("Small")])));
    let mut control = Recorder::default();
    assert_eq!(run(&path, &mut control).exit_code, 0);
    assert_eq!(control.parts.len(), 1);
    let (work, storage) = control.before_projection;
    for (setting, bound, charge, kind) in [
        (
            Setting::I2WorkUnits,
            work + 1,
            NativeJoinChargeKind::Work,
            "work-budget-exceeded",
        ),
        (
            Setting::I2NativeJoinStorage,
            storage + 1,
            NativeJoinChargeKind::Storage,
            "logical-storage-exceeded",
        ),
    ] {
        let mut caller = crate::command::CommandLimits::generate();
        caller.set(SettingName::Stage(setting), bound).unwrap();
        let mut recorder = Recorder::default();
        let result = generate_from_path(
            &path,
            None,
            &mut recorder,
            &caller,
            crate::command::RunLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        let item = &result.outcome.items()[0];
        let diagnostic = &item["diagnostics"][0];
        let (denied, actual) = recorder
            .projection_denial
            .expect("denied during projection");
        assert_eq!(denied, charge);
        assert!(actual > u128::from(bound));
        assert!(recorder.claims.is_empty());
        assert_eq!(result.exit_code, 22, "{item}");
        assert_eq!(diagnostic["code"], "stage_limit_exceeded");
        let details = &diagnostic["details"];
        assert_eq!(details["setting"], setting.name());
        assert_eq!(details["kind"], kind);
        assert_eq!(details["bound"], bound.to_string());
        assert_eq!(details["actual"], actual.to_string());
    }
}

#[test]
#[trace("FSpec-FR-834-AC-23", "FR-940-AC-71")]
fn a_boolean_function_claim_resolves_to_its_body_root_and_reaches_the_generator() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), SMALL, json!({}));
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
    assert_eq!(
        parts.kind,
        filament_checked::model::capability::Capability::ValueValidity
    );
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
#[trace("FSpec-FR-834-AC-24", "FSpec-FR-834-AC-25", "FR-940-AC-71")]
fn a_function_that_is_no_form_resolves_and_settles_unsupported_after_selection() {
    use fsl_analyze::analyze::document::{package_value_claim, ValueClaim};
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FUNCTIONS, json!({}));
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
#[trace("FSpec-FR-834-AC-21", "FSpec-FR-834-AC-22", "FSpec-FR-520-AC-21")]
fn generate_admits_every_shared_request_member_and_adds_only_kani() {
    let mut analyze = fields::<AnalyzeRequest>();
    assert!(
        analyze.remove("engine_set"),
        "analyze owns its registry selector"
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
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        (fsl_route::routing::RouteDisposition::Unsupported, None)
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
    match crate::command::analyze::analyze(&path, &NoProvider, &Cancel::new()) {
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
                equality: inputs.equality_rows.as_ref(),
            },
            &mut inputs.native_join_budget,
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
        let key = bare.node_key(&function.node).unwrap();
        let by_name = bare.project_function(&last).unwrap().expect("by name");
        assert_eq!(by_name.selected_function().unwrap().node, &key);
        let by_node = bare.project_value_function(&function).unwrap().unwrap();
        assert_eq!(by_node.selected_function().unwrap().node, &key);
        let body = bare.function_body(&last).unwrap().expect("by name");
        assert_eq!(
            Some(body.node),
            bare.value_function_body(&function)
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
    use fsl_package::AnalysisView;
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
        assert!(
            fsl_analyze::analyze::document::package_value_claim(&view, "Unused", None).is_none()
        );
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
        assert!(fsl_analyze::analyze::document::package_value_claim(&view, "Q1", None).is_none());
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
        let rows = GeneratePackageRequirementRows::new(&inputs.package);
        let view = fsl_package::BarePackage::new(&inputs.package);
        for name in ["Small", "Negate", "Always"] {
            // analyze's resolution and generate's, over the same package.
            let claim = package_value_claim(&view, name, None).unwrap();
            let expected = match &claim {
                ValueClaim::Clause { claim, .. } | ValueClaim::NotAForm { claim, .. } => {
                    claim.clone()
                }
                ValueClaim::Pending { function } => semantic_value::provenance::OccurrenceKey::new(
                    view.node_key(&function.node).unwrap(),
                    filament_exact::Origin::new(
                        filament_exact::Role::new("declaration"),
                        function.declaration.ordinal,
                    ),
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
        let body = fsl_package::AnalysisView::value_function_clause(&bare, &negate).unwrap();
        let clause = body.occurrences.first().unwrap().clone();
        assert!(matches!(
            clause_target(&bare, &negate, &clause),
            ClauseTarget::NotAForm
        ));
        drop(bare);
        // Generate over a claim the resolver would not make declines it, never refuses.
        let forced = ValueClaim::Clause {
            function: negate,
            claim: clause,
            semantic_type: None,
        };
        let subject = inputs.subject().clone();
        let error = inputs
            .route_context_for(&ClaimRoute::FunctionClause(forced), 0, &subject, 1 << 20)
            .expect_err("a function that is not a form has no route context");
        assert!(
            matches!(error, GeneratePackageItemError::FunctionNotAForm { .. }),
            "{error}"
        );
    });
}

#[test]
#[trace("FSpec-FR-834-AC-5")]
fn generate_entry_projection_uses_the_canonical_builder_and_unbound_contract_refuses() {
    use filament_checked::model::capability::Capability;

    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        OPERATION_CONTRACT_MODEL,
    )
    .unwrap();
    let models = operation_contract_models();
    compile(
        directory.path(),
        BOUND_OPERATION_CONTRACT_UNIT,
        json!({"models": models}),
    );
    with_inputs(directory.path(), models, |inputs| {
        let package = &inputs.package;
        let identity_rows = &inputs.identity_rows;
        let equality_rows = inputs.equality_rows.as_ref();
        let package_input = &inputs.package_input;
        let normalization = inputs.limits.subject.normalization;
        let bare = fsl_package::BarePackage::new(package)
            .with_supply(
                fsl_package::BareSupply {
                    identities: identity_rows,
                    equality: equality_rows,
                },
                &mut inputs.native_join_budget,
            )
            .unwrap();
        let model_input =
            fsl_eval::simulation::model::PackageModelInput::of(&bare, package_input, normalization)
                .unwrap();
        let rows =
            GeneratePackageRequirementRows::with_supply(package, identity_rows, equality_rows);
        let row_index = rows
            .row_index_for_claim("VersionAdvances", Capability::OperationContract)
            .unwrap();
        let context = rows.claim_context_for_row(row_index).unwrap();
        let contract = fsl_analyze::contract_check::select_package_contract(
            &model_input,
            context.occurrence(),
        )
        .unwrap();
        let graph = fsl_package::wire_id::WireGraph::read_package_bytes(&inputs.package_bytes)
            .expect("the admitted package bytes carry the checked graph");
        let dependencies = inputs
            .dependencies
            .iter()
            .map(|dependency| fsl_replay::HybridProcessDependency {
                identity: dependency.identity.clone(),
                package: dependency.bytes.to_vec(),
            })
            .collect::<Vec<_>>();
        let entry_values = fsl_analyze::provider::contract_entry_values(
            contract.claim(),
            contract.subject(),
            &model_input.input(),
            package,
            &graph,
            &dependencies,
            inputs.limits.read.work,
        )
        .expect("the typed declared-value projection is available");
        let version = entry_values
            .values()
            .iter()
            .find(|value| {
                matches!(
                    value.slot(),
                    fsl_analyze::provider::EntryValueSlot::Field { name, .. }
                        if name == "versionNumber"
                )
            })
            .expect("the selected operation item retains its receiver field");
        assert!(matches!(
            version.domain(),
            fsl_analyze::provider::EntryValueDomain::Integer { bounds: Some(bounds) }
                if format!("{bounds:?}").contains("0") && format!("{bounds:?}").contains("1000")
        ));
        assert!(version.read());
        let facts = GeneratePreparedClaimFacts {
            package,
            contract: &contract,
            bound_item: None,
            entry_values: &entry_values,
            constraint: None,
            premises: &[],
            initial_cases: &[],
            dependencies: &[],
            proof_input_error: None,
        };
        let selected_occurrence = context.occurrence().clone();
        assert!(matches!(
            context.with_prepared_facts(facts, row_index),
            Err(GeneratePackageItemError::RouteContextUnavailable {
                field: "bound FR-307 operation for linked proof",
                ..
            })
        ));
        let direct_binding = fsl_package::BoundItem {
            item: contract.claim().clone(),
            bindings: Vec::new(),
        };
        let premises = Vec::new();
        let initial_cases = vec![fsl_package::InitialCase {
            context_object: None,
            state: json!({"versionNumber": 0}),
        }];
        let prepared_facts = GeneratePreparedClaimFacts {
            package,
            contract: &contract,
            bound_item: Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Bound(
                &direct_binding,
            ))),
            entry_values: &entry_values,
            constraint: None,
            premises: &premises,
            initial_cases: &initial_cases,
            dependencies: &[],
            proof_input_error: None,
        };
        let prepared = PreparedClaimFacts {
            package,
            facts: prepared_facts,
        };
        let claim = GenerateClaimContext::from_occurrence(selected_occurrence.clone())
            .with_prepared_facts(prepared_facts, row_index)
            .expect("the selected direct FR-307 binding is retained");
        let proof_job = claim
            .proof_job(&prepared, row_index, Capability::OperationContract)
            .expect("the prepared request exposes its proof job")
            .expect("the typed selected facts form a proof job");
        assert!(std::ptr::eq(proof_job.entries(), &entry_values));
        assert!(std::ptr::eq(proof_job.premises(), premises.as_slice()));
        assert!(std::ptr::eq(proof_job.initial(), initial_cases.as_slice()));
        assert!(proof_job.binding().is_none());
        assert!(matches!(
            claim.prepared_bound_item(&prepared, row_index),
            Some(Ok(fsl_analyze::provider::ProviderBoundItemView::Bound(_)))
        ));
        let mismatched =
            GenerateClaimContext::from_occurrence(semantic_value::provenance::OccurrenceKey::new(
                selected_occurrence.node().clone(),
                filament_exact::Origin::new(
                    filament_exact::Role::new("claim"),
                    selected_occurrence.origin().ordinal() + 1,
                ),
            ));
        let mismatch_entry_values = fsl_analyze::provider::contract_entry_values(
            contract.claim(),
            contract.subject(),
            &model_input.input(),
            package,
            &graph,
            &dependencies,
            inputs.limits.read.work,
        )
        .expect("the canonical projection can be rebuilt from the same admitted view");
        let mismatch_facts = GeneratePreparedClaimFacts {
            package,
            contract: &contract,
            bound_item: None,
            entry_values: &mismatch_entry_values,
            constraint: None,
            premises: &[],
            initial_cases: &[],
            dependencies: &[],
            proof_input_error: None,
        };
        assert!(matches!(
            mismatched.with_prepared_facts(mismatch_facts, row_index),
            Err(GeneratePackageItemError::RouteContextRefused {
                field: "prepared contract identity",
                ..
            })
        ));
    });
}

#[test]
#[trace("FSpec-FR-834-AC-5")]
fn a_selected_operation_contract_without_prepared_facts_is_not_dispatched() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        OPERATION_CONTRACT_MODEL,
    )
    .unwrap();
    let models = operation_contract_models();
    compile(
        directory.path(),
        BOUND_OPERATION_CONTRACT_UNIT,
        json!({"models": models}),
    );
    let mut request = package_items(json!([{
        "claim": "VersionAdvances",
        "kind": "operation-contract",
        "backend": "kani",
        "target": "proof-harness"
    }]));
    request["models"] = models;
    let path = write_request(directory.path(), request);
    let mut executor = Recorder::default();
    let result = generate_from_path(
        &path,
        None,
        &mut executor,
        &crate::command::limits::CommandLimits::generate(),
        crate::command::RunLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(result.exit_code, 20);
    assert!(
        executor.claims.is_empty(),
        "no callback without typed facts"
    );
    assert_eq!(
        result.outcome.items()[0]["diagnostics"][0]["code"],
        "unsupported_projection"
    );
    assert_eq!(
        result.outcome.items()[0]["diagnostics"][0]["cause"],
        "unsupported-requested-capability"
    );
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
