// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native-context structural-key authoring, without settlement output.

use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::Package;
use crate::command::{self, CommandLimits, RunLimits};

struct NativeOnly;

impl Negotiate for NativeOnly {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        if item.kind != filament_checked::model::capability::Capability::TemporalSatisfaction {
            return (fsl_route::routing::RouteDisposition::InvalidRequest, None);
        }
        let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
            panic!("native component has a candidate");
        };
        let [candidate] = set.candidates() else {
            panic!("native component has one candidate");
        };
        assert_eq!(
            candidate.id().as_str(),
            fsl_analyze::model_check::manifest::BACKEND_ID
        );
        (
            fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
            None,
        )
    }
}

/// The corpus's `composition-system.native` declares `SysNone` with no
/// `guarantee`, which FSpec FR-491-AC-12 refuses statically; the corpus line
/// is dropped here until the corpus follows its own rule. The assertion fails
/// once the corpus no longer holds it.
fn without_vacuous_composition(name: &str, content: &[u8]) -> Vec<u8> {
    if name != "composition-system.native" {
        return content.to_vec();
    }
    let text = std::str::from_utf8(content).unwrap();
    let kept: Vec<&str> = text
        .split_inclusive('\n')
        .filter(|line| !line.starts_with("compose SysNone "))
        .collect();
    assert!(
        kept.len() < text.split_inclusive('\n').count(),
        "the corpus dropped SysNone"
    );
    kept.concat().into_bytes()
}

fn composition_paths(
    certified: bool,
) -> (tempfile::TempDir, std::path::PathBuf, std::path::PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    let prefix = "proposals/conformance-corpus-v1/drafts/protocol-residuals/inputs/";
    for (path, bytes) in filament_specification::published_files(prefix) {
        let name = path.strip_prefix(prefix).unwrap();
        if name.starts_with("composition-") {
            std::fs::write(
                directory.path().join(name),
                without_vacuous_composition(name, bytes),
            )
            .unwrap();
        }
    }
    let source_path = directory.path().join("composition-context-analyze.json");
    let mut request: Value = serde_json::from_slice(&std::fs::read(&source_path).unwrap()).unwrap();
    if certified {
        request["request"]
            .as_object_mut()
            .unwrap()
            .remove("require_certified");
        let source = directory.path().join(
            request["request"]["program"]["source"]["file"]
                .as_str()
                .unwrap(),
        );
        let text = std::fs::read_to_string(&source).unwrap();
        let header = "language \"ix:native\" edition \"1-draft\";";
        assert!(text.starts_with(header));
        std::fs::write(
            &source,
            text.replacen(
                header,
                &format!("{header}\nprofile assurance = \"filament.assurance.certified/v1\";"),
                1,
            ),
        )
        .unwrap();
        std::fs::write(&source_path, serde_json::to_vec(&request).unwrap()).unwrap();
    }
    let mut compile = serde_json::Map::new();
    for name in [
        "program",
        "models",
        "libraries",
        "refinement_internals",
        "clocks",
    ] {
        if let Some(value) = request["request"].get(name) {
            compile.insert(name.to_owned(), value.clone());
        }
    }
    compile.insert(
        "output".to_owned(),
        json!({"package":"composition-package.json"}),
    );
    compile.insert("handoff".to_owned(), json!({"directory":"composition-handoff", "package_name":"analyze-unit", "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}));
    let compile_path = directory.path().join("compile-composition.json");
    std::fs::write(
        &compile_path,
        serde_json::to_vec(&json!({"format":"native-compile/1", "request":compile})).unwrap(),
    )
    .unwrap();
    command::compile(&crate::command::CompileRequest::new(&compile_path))
        .expect("genuine native compilation retains the actual original package name");
    let selected = request["request"].as_object_mut().unwrap();
    for name in ["program", "libraries", "refinement_internals"] {
        selected.remove(name);
    }
    selected.insert(
        "package".to_owned(),
        json!({"directory":"composition-handoff"}),
    );
    let package_path = directory.path().join("admitted-composition.json");
    std::fs::write(&package_path, serde_json::to_vec(&request).unwrap()).unwrap();
    (directory, source_path, package_path)
}

#[test]
#[trace(
    "FSpec-FR-492-AC-18",
    "FSpec-FR-520-AC-18",
    "FSpec-FR-331-AC-11",
    "FSpec-FR-331-AC-89",
    "FSpec-FR-491-AC-11"
)]
fn original_composition_context_authors_structural_keys_without_settlement() {
    let (_directory, source_path, package_path) = composition_paths(false);
    let inspect = |execution: super::super::AnalyzeExecution<'_>| {
        let graphs = execution
            .composition_dependency_graphs(0)
            .expect("original owner dependency graphs");
        let meaning = execution
            .canonical_request(16_777_216)
            .expect("explicit root plus actual derived echoes has canonical meaning");
        assert!(!meaning.is_empty());
        assert!(
            execution.selection().requests().len() > 1,
            "actual resolver emitted component requests"
        );
        let declaration = match &execution.inputs.package {
            Package::Source(package) => execution
                .admitted
                .source_composition_for_authoring(0, package, &graphs),
            Package::Admitted(_, _, _, package) => execution
                .admitted
                .admitted_composition_for_authoring(0, package, &graphs),
        }
        .expect("same original owner and spent-ledger factory used by settlement");
        let keys = declaration
            .slots()
            .iter()
            .map(|slot| slot.key.to_wire())
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(keys.len(), 3);
        assert_eq!(keys[0]["component_package"], "test/part-a");
        assert_eq!(keys[1]["component_package"], "test/part-b");
        assert_eq!(keys[0]["assumptions"], json!([]));
        assert_eq!(keys[1]["assumptions"], json!([0]));
        for key in &keys[..2] {
            assert_eq!(
                key["temporal"]["subject"]["initial_states"]
                    .as_array()
                    .unwrap()
                    .len(),
                1
            );
            assert_eq!(
                key["temporal"]["subject"]["universes"]
                    .as_array()
                    .unwrap()
                    .len(),
                1
            );
            assert!(key["temporal"]["subject"].get("identity").is_none());
            assert!(key["temporal"]["subject"].get("assumptions").is_none());
        }
        for request in execution.selection().requests() {
            let index = request["request_index"]
                .as_u64()
                .and_then(|index| usize::try_from(index).ok())
                .unwrap();
            assert_eq!(
                execution
                    .selection()
                    .required(fsl_foundation::RequestIndex::new(index)),
                Some(true)
            );
            if index == 0 {
                assert_eq!(request["kind"], "composition");
                assert_eq!(
                    request["extent"],
                    json!({
                        "classification":"unbounded", "domains":[], "finite_bound_available":false,
                    })
                );
            }
            if matches!(index, 1 | 2) {
                assert_eq!(request["extent"]["classification"], "unbounded");
                assert_eq!(request["extent"]["finite_bound_available"], false);
                let domains = request["extent"]["domains"]
                    .as_array()
                    .expect("original requirement domains survive native echo");
                let trace = domains
                    .iter()
                    .find(|domain| domain["kind"] == "infinite-trace")
                    .expect("original temporal requirement carries its infinite-trace domain");
                assert_eq!(trace["domain"]["type"], "node");
                assert_eq!(trace["domain"]["node"], request["claim"]["node"]);
                assert_eq!(trace["domain"]["path"], json!([]));
            }
        }
        let authored: Value = json!({
            "package": declaration.package(), "item": {"role": declaration.role().as_str(), "node": fsl_foundation::node_wire::node_key_to_json(declaration.node()).unwrap()},
            "slots": keys, "native_requests": execution.selection().requests(),
            "public_requests": declaration.public_component_requests(),
        });
        authored
    };
    let path = source_path;
    let source = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &NativeOnly,
        Vec::new(),
        &ProviderOptions::default(),
        &fsl_replay::Cancel::new(),
        inspect,
    )
    .expect("actual original native admission");
    let path = package_path;
    let admitted = command::with_analyze_execution(
        &path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        &NativeOnly,
        Vec::new(),
        &ProviderOptions::default(),
        &fsl_replay::Cancel::new(),
        inspect,
    )
    .expect("genuine admitted package owns the same composition and original context");
    assert_eq!(
        admitted, source,
        "source and genuine package retain complete contextual keys and request extents"
    );
    println!("QSL4273_ORIGINAL_CONTEXT={source}");
}

#[test]
#[trace("FSpec-FR-492-AC-17", "FSpec-FR-492-AC-19", "FR-1052-AC-17")]
fn composition_source_and_package_settle_with_the_original_effective_policy() {
    let bytes = filament_specification::published_file(
        "proposals/conformance-corpus-v1/drafts/protocol-residuals/inputs/composition-settlement.json",
    )
    .unwrap();
    for certified in [false, true] {
        let (_directory, source, package) = composition_paths(certified);
        for path in [source, package] {
            let raw: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
            if certified {
                assert!(raw["request"].get("require_certified").is_none());
            }
            let caller = CommandLimits::analyze();
            let result = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &caller,
                &NativeOnly,
                Vec::new(),
                &ProviderOptions::default(),
                &fsl_replay::Cancel::new(),
                |execution| {
                    execution.settle_composition(
                        0,
                        bytes,
                        &fsl_replay::planner::ReadLimits {
                            input_bytes: caller.replay_input_bytes(),
                        },
                        fsl_replay::planner::Budget::default(),
                    )
                },
            )
            .expect("real source or admitted package admission")
            .expect("public premises match the original retained context");
            if certified {
                assert_eq!(result.value.as_str(), "inconclusive", "{}", path.display());
                assert_eq!(
                    result.cause.unwrap().to_wire().unwrap().1["type"],
                    "proof-not-certified"
                );
                assert!(result.certification.is_none());
            } else {
                assert_eq!(result.value.as_str(), "proved", "{}", path.display());
                assert_eq!(result.certification.unwrap().as_str(), "uncertified");
                assert_eq!(result.slots.len(), 3);
                assert!(result.cause.is_none());
            }
        }
    }
}

fn admitted_request(
    execution: &super::super::AnalyzeExecution<'_>,
    graphs: &fsl_replay::planner::DependencyGraphs,
    bytes: &[u8],
) -> Result<
    fsl_replay::planner::SettlementRequest,
    Box<fsl_analyze::analyze::document::CompositionSettlementRefusal>,
> {
    let limits = fsl_replay::planner::ReadLimits::default();
    let budget = fsl_replay::planner::Budget::default();
    match &execution.inputs.package {
        Package::Source(package) => execution
            .admitted
            .read_source_composition_for_authoring(0, package, graphs, bytes, &limits, budget),
        Package::Admitted(_, _, _, package) => execution
            .admitted
            .read_admitted_composition_for_authoring(0, package, graphs, bytes, &limits, budget),
    }
    .map_err(Box::new)
}

#[test]
#[trace("FSpec-FR-492-AC-19", "FR-350-AC-70")]
fn composition_original_allowance_continues_after_binding_and_admission() {
    let bytes = filament_specification::published_file("proposals/conformance-corpus-v1/drafts/protocol-residuals/inputs/composition-settlement.json").unwrap();
    let (_directory, source, package) = composition_paths(false);
    for path in [source, package] {
        for after_admission in [false, true] {
            let caller = CommandLimits::analyze();
            let consumed = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &caller,
                &NativeOnly,
                Vec::new(),
                &ProviderOptions::default(),
                &fsl_replay::Cancel::new(),
                |execution| {
                    let graphs = execution.composition_dependency_graphs(0).unwrap();
                    if after_admission {
                        admitted_request(&execution, &graphs, bytes)
                            .expect("the full pair genuinely admits before the next phase");
                    } else {
                        match &execution.inputs.package {
                            Package::Source(package) => execution
                                .admitted
                                .source_composition_for_authoring(0, package, &graphs),
                            Package::Admitted(_, _, _, package) => execution
                                .admitted
                                .admitted_composition_for_authoring(0, package, &graphs),
                        }
                        .expect("the original declaration genuinely binds before the next phase");
                    }
                    execution
                        .admitted
                        .composition_consumed_for_authoring()
                        .unwrap()
                        .work
                },
            )
            .unwrap();
            let mut caller = CommandLimits::analyze();
            caller
                .set(
                    fsl_foundation::SettingName::Stage(fsl_foundation::Setting::I2WorkUnits),
                    consumed,
                )
                .unwrap();
            command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &caller,
                &NativeOnly,
                Vec::new(),
                &ProviderOptions::default(),
                &fsl_replay::Cancel::new(),
                |execution| {
                    let error = execution
                        .settle_composition(
                            0,
                            bytes,
                            &fsl_replay::planner::ReadLimits::default(),
                            fsl_replay::planner::Budget::default(),
                        )
                        .expect_err("the next phase cannot acquire a replenished native allowance");
                    let command::RunCause::AnalyzeComposition(refusal) = &error.cause else {
                        panic!("original contextual refusal: {error:?}")
                    };
                    let limit = refusal
                        .native_limit()
                        .expect("same original stage denial diagnostic");
                    assert_eq!(limit.configured_bound(), consumed);
                    let fsl_analyze::analyze::document::CompositionSettlementRefusal::NativeLimit {
                        refusal,
                        ..
                    } = refusal.as_ref()
                    else {
                        panic!("original stage wrapper")
                    };
                    let fsl_analyze::analyze::document::CompositionSettlementRefusal::Request(
                        request,
                    ) = refusal.as_ref()
                    else {
                        panic!("original first unpaid native charge: {refusal:?}")
                    };
                    let fsl_replay::planner::RequestRefusal::Native {
                        locus: Some(locus),
                        attempted_total,
                        ..
                    } = request.as_ref()
                    else {
                        panic!("original first unpaid native charge: {refusal:?}")
                    };
                    assert!(*attempted_total > u128::from(consumed));
                    if after_admission {
                        assert_eq!(locus.form, "planner_settle_entry");
                    } else {
                        assert!(
                            matches!(locus.form, "planner_source_scope" | "planner_request_parse"),
                            "binding must already have succeeded: {locus:?}"
                        );
                    }
                },
            )
            .expect(
                "same real source/package intake succeeds at its calibrated cumulative allowance",
            );
        }
    }
}

#[test]
#[trace("FR-620-AC-21", "FSpec-FR-492-AC-19", "FR-350-AC-70")]
fn composition_preserves_original_requested_and_deadline_stops() {
    let bytes = filament_specification::published_file("proposals/conformance-corpus-v1/drafts/protocol-residuals/inputs/composition-settlement.json").unwrap();
    let (_directory, source, package) = composition_paths(false);
    for path in [source, package] {
        for cause in [
            fsl_replay::CancelCause::Requested,
            fsl_replay::CancelCause::Deadline,
        ] {
            for after_admission in [false, true] {
                let caller = CommandLimits::analyze();
                command::with_analyze_execution(&path, RunLimits::default(), &caller, &NativeOnly, Vec::new(), &ProviderOptions::default(), &fsl_replay::Cancel::new(), |execution| {
                    let request = if after_admission {
                        let graphs = execution.composition_dependency_graphs(0).unwrap();
                        Some(admitted_request(&execution, &graphs, bytes).unwrap())
                    } else { None };
                    let before = execution.admitted.composition_consumed_for_authoring().unwrap();
                    let stopped = || {
                        if let Some(request) = request {
                            let error = request.settle_bound(fsl_replay::planner::Budget::default(), fsl_replay::CertificationPolicy::RequireCertified).expect_err("retained original stop refuses settlement");
                            assert!(matches!(error, fsl_replay::planner::SettleRefusal::Contextual(contextual) if matches!(*contextual, fsl_replay::planner::RequestRefusal::Cancelled(actual) if actual == cause)));
                        } else {
                            let error = execution.settle_composition(0, bytes, &fsl_replay::planner::ReadLimits::default(), fsl_replay::planner::Budget::default()).unwrap_err();
                            assert_eq!(error.cause.code().as_str(), "cancelled");
                            assert_eq!(error.category(), filament_semantic_value::catalog::Category::Incomplete);
                            let document = error.outcome_document(fsl_replay::Operation::Analyze);
                            assert_eq!(document.diagnostics()[0].code(), "cancelled");
                            let command::RunCause::AnalyzeComposition(refusal) = &error.cause else { panic!("contextual stop: {error:?}") };
                            assert_eq!(refusal.cancelled(), Some(cause));
                        }
                    };
                    match cause {
                        fsl_replay::CancelCause::Requested => { execution.cancel().cancel(cause); stopped(); }
                        fsl_replay::CancelCause::Deadline => super::super::with_deadline(execution.cancel(), Some(std::time::Duration::ZERO), stopped),
                    }
                    // The same retained request owns both counters and stop; no work is paid after stopping.
                    assert_eq!(execution.admitted.composition_consumed_for_authoring().unwrap(), before);
                }).unwrap();
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-492-AC-19", "FR-350-AC-70")]
fn composition_graph_preparation_respects_the_already_spent_original_allowance() {
    let (_directory, source, package) = composition_paths(false);
    for path in [source, package] {
        let caller = CommandLimits::analyze();
        let consumed = command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &caller,
            &NativeOnly,
            Vec::new(),
            &ProviderOptions::default(),
            &fsl_replay::Cancel::new(),
            |execution| {
                execution
                    .composition_dependency_graphs(0)
                    .expect("original graph preparation succeeds with its configured allowance");
                execution
                    .admitted
                    .composition_consumed_for_authoring()
                    .unwrap()
                    .work
                    .checked_sub(1)
                    .expect("graph preparation pays before retaining a graph")
            },
        )
        .unwrap();
        let mut caller = CommandLimits::analyze();
        caller
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::I2WorkUnits),
                consumed,
            )
            .unwrap();
        command::with_analyze_execution(
            &path,
            RunLimits::default(),
            &caller,
            &NativeOnly,
            Vec::new(),
            &ProviderOptions::default(),
            &fsl_replay::Cancel::new(),
            |execution| {
                let error = execution.composition_dependency_graphs(0).expect_err(
                    "graph preparation must not start outside the already spent original owner",
                );
                let command::RunCause::AnalyzeComposition(refusal) = &error.cause else {
                    panic!("contextual graph preparation refusal: {error:?}")
                };
                let limit = refusal
                    .native_limit()
                    .expect("original cumulative stage diagnostic");
                assert_eq!(limit.configured_bound(), consumed);
                assert!(limit.actual() > u128::from(consumed));
                assert!(
                    execution
                        .admitted
                        .composition_consumed_for_authoring()
                        .unwrap()
                        .work
                        <= consumed
                );
            },
        )
        .unwrap();
    }
}
