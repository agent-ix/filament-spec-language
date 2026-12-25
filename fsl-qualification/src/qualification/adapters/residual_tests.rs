// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real native residual routes and independent semantic comparison controls.

use std::cell::Cell;
use std::path::Path;

use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{Execution, Inputs, Partition};
use crate::qualification::{
    CapabilityOutcome, ConsumerType, Expected, Input, InputFile, InputKind, Operation, Subject,
    Vector, VectorApplicability, VectorOutcome,
};
use crate::qualify::{NativeAnalysis, NativeCompositionRequest};

const ROOT: &str = "proposals/conformance-corpus-v1/drafts/protocol-residuals/";

#[derive(Default)]
struct Host {
    calls: Cell<usize>,
}

impl Negotiate for Host {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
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
        use filament_checked::model::capability::Capability;
        if item.kind != Capability::TemporalSatisfaction {
            return Ok((fsl_route::routing::RouteDisposition::InvalidRequest, None));
        }
        let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
            panic!("native residual temporal item has a public candidate: {candidates:?}");
        };
        let [candidate] = set.candidates() else {
            panic!("native residual selects its exact singleton candidate");
        };
        assert_eq!(
            candidate.id().as_str(),
            fsl_analyze::model_check::manifest::BACKEND_ID
        );
        Ok((
            fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
            None,
        ))
    }
}

impl NativeAnalysis for Host {
    fn classify_expected(&self, _: &Subject, _: &Expected) -> Option<bool> {
        Some(false)
    }

    fn analyze(
        &self,
        path: &Path,
        limits: RunLimits,
        caller: &CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> Result<command::RunResult, Box<command::RunError>> {
        self.calls.set(self.calls.get() + 1);
        command::analyze_with_providers_and_limits(
            path,
            limits,
            caller,
            &mut Host::default(),
            Vec::new(),
            &ProviderOptions::default(),
            cancel,
        )
    }

    fn settle_composition(
        &self,
        request: NativeCompositionRequest<'_>,
    ) -> Result<fsl_replay::planner::PlannerResult, Box<command::RunError>> {
        let NativeCompositionRequest {
            path,
            limits,
            caller,
            cancel,
            request_index: index,
            settlement: bytes,
            read_limits: read,
            budget,
        } = request;
        self.calls.set(self.calls.get() + 1);
        command::with_analyze_execution(
            path,
            limits,
            caller,
            &mut Host::default(),
            Vec::new(),
            &ProviderOptions::default(),
            cancel,
            |operation| operation.settle_composition(index, bytes, read, budget),
        )?
    }

    fn run_specialized(
        &self,
        path: &Path,
        limits: RunLimits,
        overrides: &command::RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> Result<command::RunResult, Box<command::RunError>> {
        let mut negotiate = Host::default();
        command::run(&mut fsl_command::command::RunRequest {
            limits,
            overrides: *overrides,
            providers: Vec::new(),
            options: ProviderOptions::default(),
            cancel: Some(cancel),
            ..fsl_command::command::RunRequest::new(path, &mut negotiate)
        })
    }
}

const PLANNER_SETTLEMENTS: [&str; 3] = [
    "composition-settlement.json",
    "composition-wrong-assumptions.json",
    "composition-wrong-subject.json",
];

/// A published settlement input with the planner bound under FSL's wire name:
/// the fixtures say `max_work` where FSL reads `max_steps`.
fn with_step_bound(content: &[u8]) -> Vec<u8> {
    let mut request: Value = serde_json::from_slice(content).expect("a published request");
    let limits = request["limits"]
        .as_object_mut()
        .expect("the settlement states limits");
    let bound = limits
        .remove("max_work")
        .expect("the published planner bound");
    limits.insert("max_steps".to_owned(), bound);
    serde_json::to_vec(&request).expect("request bytes")
}

fn fixture(request: &str) -> (Vec<InputFile>, Vec<Vec<u8>>) {
    let prefix = format!("{ROOT}inputs/");
    let family = request.split('-').next().unwrap();
    let mut files = Vec::new();
    let mut bytes = Vec::new();
    // Composition inputs are published fixtures; settlement alternatives and
    // the other families remain in the draft.
    let composition = "proposals/conformance-corpus-v1/fixtures/inputs/composition-";
    let inputs = filament_specification::published_files(&prefix)
        .chain(filament_specification::published_files(composition));
    for (path, content) in inputs {
        let name = path.rsplit('/').next().unwrap();
        if !name.starts_with(family)
            || ((name.ends_with("-analyze.json") || name.ends_with("-compile.json"))
                && name != request)
        {
            continue;
        }
        let kind = if name.ends_with(".native") {
            InputKind::Source
        } else if name.ends_with("-model.json") {
            InputKind::Model
        } else {
            InputKind::Input
        };
        files.push(InputFile {
            kind,
            path: name.to_owned(),
        });
        bytes.push(if PLANNER_SETTLEMENTS.contains(&name) {
            with_step_bound(content)
        } else {
            content.to_vec()
        });
    }
    assert!(files.iter().any(|file| file.path == request));
    (files, bytes)
}

fn expected(name: &str) -> Value {
    serde_json::from_slice(
        filament_specification::published_file(&format!("{ROOT}expected/{name}")).unwrap(),
    )
    .unwrap()
}

fn comparison(
    files: &[InputFile],
    operation: &str,
    expected: Value,
    actual: Value,
) -> (VectorOutcome, CapabilityOutcome) {
    let vector = Vector {
        id: "residual-comparison".to_owned(),
        capability_id: "residual".to_owned(),
        class: "positive".to_owned(),
        mutation_of: None,
        subject: Subject {
            consumer_type: ConsumerType::Tool,
            operation: serde_json::from_value::<Operation>(json!(operation)).unwrap(),
        },
        applicability: VectorApplicability {
            consumer_types: vec![ConsumerType::Tool],
        },
        input: Input {
            files: files
                .iter()
                .map(|file| InputFile {
                    kind: file.kind,
                    path: file.path.clone(),
                })
                .collect(),
        },
        expected: Expected::Value {
            value: fsl_foundation::unique_json::Deep::new(expected),
        },
    };
    let (report, _) = crate::qualification::settle_execution(
        &vector,
        Ok(Execution {
            actual: fsl_foundation::unique_json::Deep::new(actual),
            bytes: None,
            partition: Partition::Result,
        }),
    );
    let capability = crate::qualification::settle(&[(vector.id, report.outcome)]);
    (report.outcome, capability)
}

#[test]
#[trace(
    "FR-350-AC-72",
    "FR-630-AC-12",
    "FR-630-AC-13",
    "FR-630-AC-14",
    "FSpec-FR-368-AC-28",
    "FSpec-FR-379-AC-15"
)]
fn protocol_refinement_source_and_real_package_match_independent_oracles() {
    for (request, oracle) in [
        ("refinement-cas-analyze.json", "refinement-cas.json"),
        ("refinement-lost-analyze.json", "refinement-lost.json"),
    ] {
        let (files, bytes) = fixture(request);
        let inputs = Inputs {
            files: files.iter().zip(bytes).collect(),
            unreadable_bytes: Vec::new(),
        };
        let host = Host::default();
        let source = super::protocol_refinement::execute(
            &inputs,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .expect("real native protocol refinement");
        let oracle = expected(oracle);
        assert_eq!(
            comparison(
                &files,
                "protocol-refinement",
                oracle.clone(),
                (*source.actual).clone()
            ),
            (VectorOutcome::Passed, CapabilityOutcome::Passed),
            "{request}: {}",
            &*source.actual
        );
        if request.contains("lost") {
            let mut wrong = oracle.clone();
            wrong["failure"]["position"] = json!("3");
            assert_eq!(
                comparison(
                    &files,
                    "protocol-refinement",
                    wrong,
                    (*source.actual).clone()
                ),
                (VectorOutcome::Failed, CapabilityOutcome::Failed)
            );
        }
        let (request_file, request_bytes) = inputs
            .files
            .iter()
            .find(|(file, _)| file.path == request)
            .map(|(file, bytes)| (*file, bytes.as_slice()))
            .unwrap();
        let directory =
            super::listed_request_directory(&inputs, request_file, request_bytes, &[]).unwrap();
        let mut package_request: Value = serde_json::from_slice(request_bytes).unwrap();
        let authored = package_request["request"].as_object().unwrap();
        let mut compile = serde_json::Map::new();
        for name in [
            "program",
            "models",
            "libraries",
            "refinement_internals",
            "clocks",
        ] {
            if let Some(value) = authored.get(name) {
                compile.insert(name.to_owned(), value.clone());
            }
        }
        compile.insert("output".to_owned(), json!({"package":"compiled.json"}));
        compile.insert("handoff".to_owned(), json!({"directory":"handoff", "package_name":"residual-refinement", "native_join":{"storage":16777216_u64}}));
        let compile_path = directory.path().join("compile-package.json");
        std::fs::write(
            &compile_path,
            serde_json::to_vec(&json!({"format":"native-compile/1","request":compile})).unwrap(),
        )
        .unwrap();
        command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
            .expect("native source emits the actual checked package and handoff");
        let selected = package_request["request"].as_object_mut().unwrap();
        for name in ["program", "libraries", "refinement_internals"] {
            selected.remove(name);
        }
        selected.insert("package".to_owned(), json!({"directory":"handoff"}));
        let path = directory.path().join("analyze-package.json");
        std::fs::write(&path, serde_json::to_vec(&package_request).unwrap()).unwrap();
        let package = host
            .analyze(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &fsl_replay::Cancel::new(),
            )
            .unwrap_or_else(|error| {
                let retained = directory.keep();
                panic!("genuine admitted-package refinement route: {error:?}; original emitted package/handoff retained at {}", retained.display());
            });
        let projected = super::protocol_refinement::project(package.value.as_value()).unwrap();
        let wire = serde_json::to_vec(package.value.as_value()).unwrap();
        fsl_replay::read_outcome_document(&wire)
            .expect("the real package refinement outcome satisfies its public strict reader");
        if oracle["label"] == "refuted" {
            assert_eq!(
                package.value.as_value()["items"][0]["replay"]["target"]["refinement"],
                package_request["request"]["items"][0]["claim"],
            );
            let mut wrong_target = package.value.as_value().clone();
            wrong_target["items"][0]["replay"]["target"] = json!({"protocol":"Twice"});
            assert!(
                fsl_replay::read_outcome_document(&serde_json::to_vec(&wrong_target).unwrap())
                    .is_err()
            );
            for replay in [
                json!({"status":"inconclusive","target":{"refinement":"CasTwice"},"cause":{"cause":"invented"}}),
                json!({"status":"inconclusive","target":{"refinement":"CasTwice"},"cause":{"cause":"verdicts","proved":"success","replayed":"violation","surprise":true}}),
                json!({"status":"stopped","target":{"refinement":"CasTwice"},"limit":"invented","value":17,"setting":"model_check.max_states"}),
                json!({"status":"stopped","target":{"refinement":"CasTwice"},"limit":"max_states","value":17,"setting":"model_check.max_transitions"}),
            ] {
                let mut changed = package.value.as_value().clone();
                changed["items"][0]["replay"] = replay;
                assert!(
                    fsl_replay::read_outcome_document(&serde_json::to_vec(&changed).unwrap())
                        .is_err(),
                    "closed shared replay cause/limit shape is authoritative"
                );
                assert!(super::protocol_refinement::project(&changed).is_err());
            }
        }
        let echoed = &package.value.as_value()["items"][0]["request"];
        let domains = echoed["extent"]["domains"]
            .as_array()
            .expect("admitted original requirement domains survive the native echo");
        let trace = domains
            .iter()
            .find(|domain| domain["kind"] == "infinite-trace")
            .expect("original refinement requirement carries its infinite-trace domain");
        assert_eq!(trace["domain"]["node"], echoed["claim"]["node"]);
        assert_eq!(trace["domain"]["path"], json!([]));
        assert_eq!(
            projected,
            oracle,
            "package parity for {request}: {}",
            package.value.as_value()
        );
    }
}

#[test]
#[trace("FR-350-AC-71", "FSpec-FR-491-AC-4")]
fn native_cycle_keeps_its_independent_control_and_mutated_cause_fails() {
    let (files, bytes) = fixture("composition-cycle-analyze.json");
    let inputs = Inputs {
        files: files.iter().zip(bytes).collect(),
        unreadable_bytes: Vec::new(),
    };
    let actual = super::composition_analysis::execute(
        &inputs,
        &[],
        Some(&Host::default()),
        &fsl_replay::Cancel::new(),
    )
    .unwrap();
    let oracle = expected("composition-cycle.json");
    assert_eq!(
        comparison(
            &files,
            "composition-analysis",
            oracle.clone(),
            (*actual.actual).clone()
        ),
        (VectorOutcome::Passed, CapabilityOutcome::Passed),
        "{}",
        &*actual.actual
    );
    let mut wrong = oracle;
    wrong["items"][0]["diagnostic"]["cause"] = json!("wrong-cause");
    assert_eq!(
        comparison(
            &files,
            "composition-analysis",
            wrong,
            (*actual.actual).clone()
        ),
        (VectorOutcome::Failed, CapabilityOutcome::Failed)
    );
}

#[test]
#[trace("FR-350-AC-72")]
fn invalid_protocol_refinement_wiring_fails_before_the_host() {
    let (files, mut bytes) = fixture("refinement-cas-analyze.json");
    let host = Host::default();
    let original = Inputs {
        files: files.iter().zip(bytes.clone()).collect(),
        unreadable_bytes: Vec::new(),
    };
    super::protocol_refinement::execute(&original, &[], Some(&host), &fsl_replay::Cancel::new())
        .expect("the same host executes the valid protocol refinement");
    assert_eq!(host.calls.get(), 1);
    let at = files
        .iter()
        .position(|file| file.path == "refinement-cas-analyze.json")
        .unwrap();
    let mut document: Value = serde_json::from_slice(&bytes[at]).unwrap();
    document["request"]["items"][0]["kind"] = json!("composition");
    bytes[at] = serde_json::to_vec(&document).unwrap();
    let inputs = Inputs {
        files: files.iter().zip(bytes).collect(),
        unreadable_bytes: Vec::new(),
    };
    let failure =
        super::protocol_refinement::execute(&inputs, &[], Some(&host), &fsl_replay::Cancel::new())
            .expect_err("wrong route is not an admitted refinement");
    assert_eq!(failure.cause, Some("corpus-decode"));
    assert_eq!(
        host.calls.get(),
        1,
        "invalid wiring invokes no additional host call"
    );
}

#[test]
#[trace(
    "FR-350-AC-70",
    "FSpec-FR-492-AC-17",
    "FSpec-FR-492-AC-18",
    "FSpec-FR-492-AC-19"
)]
fn composition_public_full_pairs_settle_and_changed_authority_is_refused() {
    for (settlement, oracle) in [
        ("composition-settlement.json", "composition-positive.json"),
        (
            "composition-wrong-assumptions.json",
            "composition-wrong-assumptions.json",
        ),
        (
            "composition-wrong-subject.json",
            "composition-wrong-subject.json",
        ),
    ] {
        let (offered_files, offered_bytes) = fixture("composition-context-analyze.json");
        let (files, bytes): (Vec<_>, Vec<_>) = offered_files
            .into_iter()
            .zip(offered_bytes)
            .filter(|(file, _)| {
                !matches!(
                    file.path.as_str(),
                    "composition-settlement.json"
                        | "composition-wrong-assumptions.json"
                        | "composition-wrong-subject.json"
                ) || file.path == settlement
            })
            .unzip();
        let host = Host::default();
        let inputs = Inputs {
            files: files.iter().zip(bytes.clone()).collect(),
            unreadable_bytes: Vec::new(),
        };
        let actual = super::planner_settlement::execute(
            &inputs,
            &[],
            Some(&host),
            &fsl_replay::Cancel::new(),
        )
        .expect("real admitted public composition request");
        assert_eq!(host.calls.get(), 1);
        let oracle = expected(oracle);
        assert_eq!(
            comparison(
                &files,
                "planner-settlement",
                oracle.clone(),
                (*actual.actual).clone()
            ),
            (VectorOutcome::Passed, CapabilityOutcome::Passed),
            "{settlement}: {}",
            &*actual.actual
        );
        if settlement != "composition-settlement.json" {
            continue;
        }
        let mut wrong = oracle;
        wrong["discharge"][2]["source"]["index"] = json!(1);
        assert_eq!(
            comparison(
                &files,
                "planner-settlement",
                wrong,
                (*actual.actual).clone()
            ),
            (VectorOutcome::Failed, CapabilityOutcome::Failed)
        );
        let position = files
            .iter()
            .position(|file| file.path == settlement)
            .unwrap();
        for (pointer, mutation) in [
            ("/guarantees/0", "/guarantees/0/request/claim/node/package"),
            (
                "/slots/0/result",
                "/slots/0/result/request/temporal/limits/max_states",
            ),
        ] {
            let mut changed: Value = serde_json::from_slice(&bytes[position]).unwrap();
            if mutation.ends_with("package") {
                *changed.pointer_mut(mutation).unwrap() = json!("foreign/component");
            } else {
                changed["slots"][0]["result"]["request"]["temporal"]["limits"]["max_states"] =
                    json!(123);
            }
            let mut changed_bytes = bytes.clone();
            changed_bytes[position] = serde_json::to_vec(&changed).unwrap();
            let incoming = Inputs {
                files: files.iter().zip(changed_bytes).collect(),
                unreadable_bytes: Vec::new(),
            };
            let refused = super::planner_settlement::execute(
                &incoming,
                &[],
                Some(&host),
                &fsl_replay::Cancel::new(),
            )
            .unwrap();
            assert_eq!(refused.actual["pointer"], pointer);
            assert_eq!(refused.actual["code"], "invalid_runtime_input");
        }
        assert_eq!(host.calls.get(), 3);
    }
}
