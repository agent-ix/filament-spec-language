// SPDX-License-Identifier: AGPL-3.0-or-later
//! SC Send/Receive/Attempt correlation over one object and immutable relationship extents.

use crate::shared_world::ModelDocuments;
use std::collections::BTreeMap;

use filament_contract_model::{CheckedPackageDispatchResult, CheckedPackageReadLimits};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_eval::simulation::protocol::{
    MemorySelection, PackageProgramRefusal, PackageProtocolProgram, ProtocolSystem,
    ProtocolTransition, ResolvedMemory, Sc, StepKind,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_package::{
    AnalysisView, BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureCheckedCopy};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::fill::{self, Reached, PACKAGE};

struct Fixture {
    model: Vec<u8>,
    body: String,
    checked: CheckedPackage,
    documents: ModelDocuments,
    initial: DocumentRef,
}

fn controls(send: &str, receive: &str) -> String {
    format!(
        "send Tx via ch as (tx: Boolean) {send} {{ tx }};
        receive Rx via ch of Tx as (rx: Boolean) {receive} {{ rx }};"
    )
}

impl Fixture {
    fn new(captures: &str, run: &str, owns: bool) -> Self {
        Self::with_channels(captures, "", run, owns)
    }

    fn with_channels(captures: &str, channels: &str, run: &str, owns: bool) -> Self {
        Self::with_prelude(
            captures,
            channels,
            run,
            owns,
            "",
            filament_semantic_value::checking::CheckMode::Linked,
        )
    }

    fn with_prelude(
        captures: &str,
        channels: &str,
        run: &str,
        owns: bool,
        prelude: &str,
        mode: filament_semantic_value::checking::CheckMode,
    ) -> Self {
        let mut model: Json = serde_json::from_slice(&fill::document()).expect("model JSON");
        model["types"]
            .as_array_mut()
            .expect("types")
            .retain(|node| {
                matches!(
                    node["identity"].as_str(),
                    Some("ix://test/fill/Level" | "ix://test/fill/Cell" | "ix://test/fill/Idle")
                )
            });
        model["constructs"]
            .as_array_mut()
            .expect("constructs")
            .retain(|construct| {
                matches!(
                    construct["kind"]["name"].as_str(),
                    Some("value_type" | "object_type" | "population")
                )
            });
        crate::related_by_support::add_owns_relationship(&mut model);
        let cell = model["types"]
            .as_array_mut()
            .expect("types")
            .iter_mut()
            .find(|node| node["identity"] == "ix://test/fill/Cell")
            .expect("Cell");
        cell["operations"]
            .as_array_mut()
            .expect("operations")
            .retain(|operation| matches!(operation["name"].as_str(), Some("touch" | "flag")));
        let mut choose = cell["operations"][0].clone();
        choose["identity"] = json!("ix://test/fill/Cell/choose");
        choose["name"] = json!("choose");
        choose["params"] = json!([{
            "identity": "ix://test/fill/Cell/choose/n", "name": "n",
            "typeRef": "ix://test/fill/Level", "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": choose["origin"].clone()
        }]);
        cell["operations"]
            .as_array_mut()
            .expect("operations")
            .push(choose);
        let mut other = cell["relationships"][0].clone();
        other["identity"] = json!("ix://test/fill/relationship/Cell-other-Cell");
        cell["relationships"]
            .as_array_mut()
            .expect("relationships")
            .push(other);
        let model = serde_json::to_vec(&model).expect("model bytes");
        let body = format!(
            "{prelude}protocol P using pp over (k: M::Cell) on origin {{
            {captures}
            role w on M::Cell;
            relationship Owns = M::owns;
            relationship owns = M::owns;
            relationship Other = M::other;
            channel ch from w to w carries Boolean ordering unordered
                delivery exactly-once-premise capacity 1 overflow block;
            {channels}
            run sequence Main {{ {run} }}
            finish Done as (done: Boolean) {{ false }};
        }}"
        );
        let checked = fill::package_over_with_mode(model.clone(), "package", "", &body, mode);
        let reference = json!({"population": "ix://test/fill/cells", "key": "c"});
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "correlation"},
            "observation": "current", "model": {"identity": PACKAGE},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [
                {"population": "ix://test/fill/cells", "complete": true,
                 "objects": [{"key": "c", "type": "ix://test/fill/Cell",
                    "fields": {"v": {"integer": "0"}, "w": {"integer": "0"}}}]},
                {"population": "ix://test/fill/idles", "complete": true, "objects": []}
            ],
            "relationships": [
                {"relationship": "ix://test/fill/relationship/Cell-owns-Cell", "complete": true,
                 "instances": if owns {vec![json!({"source": reference, "target": reference})]} else {vec![]}},
                {"relationship": "ix://test/fill/relationship/Cell-other-Cell", "complete": true, "instances": []}
            ]
        });
        let bytes = serde_json::to_vec(&snapshot).expect("snapshot bytes");
        let initial = fsl_semantics::model::observation::document_reference(&bytes)
            .expect("snapshot identity");
        let documents = ModelDocuments {
            document: model.clone(),
            packages: fsl_model_intake::package_input(
                [model.as_slice()],
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("model admits"),
            snapshots: BTreeMap::from([(initial.clone(), bytes)]),
        };
        Self {
            model,
            body,
            checked,
            documents,
            initial,
        }
    }

    fn subject(&self) -> ProtocolSubject<'_> {
        fill::subject(
            &self.checked,
            &self.documents,
            vec![self.initial.clone()],
            "P",
            "c",
        )
    }

    fn with_routes(
        &self,
        carrier: bool,
        inspect: impl FnOnce(&ProtocolSubject<'_>, &ProtocolSubject<'_>),
    ) {
        let emission = fsl_package::emit(
            &self.checked,
            &fsl_package::EmitRequest::new(EmitLimits::fixture()),
        )
        .expect("emission");
        let mut evidence = emission.evidence().clone();
        evidence
            .insert_domain_package_document(PACKAGE, self.model.as_slice())
            .expect("domain evidence");
        let mut wire: Json =
            serde_json::from_slice(emission.package().bytes()).expect("package JSON");
        if !carrier {
            wire.as_object_mut()
                .expect("package")
                .remove("protocol_correlation_occurrences");
        }
        let bytes = serde_json::to_vec(&wire).expect("package bytes");
        let admitted = match filament_contract_model::read_checked_package_bounded(
            &bytes,
            CheckedPackageReadLimits::bounded(),
            &evidence,
            fixture_bounds(),
            fixture_storage(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("strict package read: {other:?}"),
        };
        let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
        let identities = fsl_package::identity_rows(
            &emission,
            &admitted,
            witness_bounds,
            &witness_storage,
        )
        .expect("identities");
        let equality = fsl_package::equality_witness(
            &emission,
            &admitted,
            witness_bounds,
            &witness_storage,
        )
        .expect("equality");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                witness_bounds,
                &witness_storage,
            )
            .expect("supply");
        let input = PackageModelInput::of_bounded(
            &bare,
            &self.documents.packages,
            ModelNormalizationLimits::default(),
            witness_bounds,
            &witness_storage,
        )
        .expect("native input");
        let source = self.subject();
        let mut native = self.subject();
        native.model.simulation.input = input.input();
        native.memory = ResolvedMemory::resolve_package(
            &bare
                .protocol_execution_named("P")
                .expect("selection")
                .expect("P"),
            &[],
        )
        .expect("native memory");
        assert!(native.model.simulation.source_package().is_none());
        inspect(&source, &native);
    }

    fn graph(&self) -> Vec<Reached> {
        let mut result = None;
        self.with_routes(true, |source, native| {
            let source = fill::concrete_sc_system(source);
            let root = crate::route::TestRoot::new();
            let mut exec = root.exec();
            let native = ProtocolSystem::new_package(
                ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("native model"),
                native,
                Sc,
                &mut exec,
            )
            .expect("native correlation");
            let protocol_por = fsl_eval::simulation::OfferedReductions {
                symmetry: false,
                partial_order: true,
                constraint: false,
            };
            assert_eq!(source.offered_reductions(), protocol_por);
            assert_eq!(
                native.offered_reductions(),
                protocol_por,
                "the native package route advertises its delivered protocol POR hook"
            );
            let workers = std::num::NonZeroUsize::new(1).expect("one worker");
            let source = fill::reachable_with_workers(&source, workers).0;
            let native = fill::reachable_with_workers(&native, workers).0;
            let canonical = |graph: &[Reached]| {
                let mut rows: Vec<_> = graph
                    .iter()
                    .map(|state| {
                        let mut steps: Vec<_> = state
                            .steps
                            .iter()
                            .map(|(step, next)| {
                                (
                                    filament_canonical::to_vec(
                                        step,
                                        filament_canonical::Limits::new(u64::MAX),
                                    )
                                    .expect("step"),
                                    graph[*next].key.as_bytes().to_vec(),
                                )
                            })
                            .collect();
                        steps.sort();
                        (state.key.as_bytes().to_vec(), steps)
                    })
                    .collect();
                rows.sort();
                rows
            };
            assert_eq!(
                canonical(&native),
                canonical(&source),
                "all states, binders, queues and successors agree"
            );
            result = Some(native);
        });
        result.expect("both routes inspected")
    }
}

fn step(graph: &[Reached], kind: StepKind) -> (&ProtocolTransition, usize, usize) {
    graph
        .iter()
        .enumerate()
        .flat_map(|(at, state)| {
            state
                .steps
                .iter()
                .map(move |(step, next)| (step, at, *next))
        })
        .find(|(step, _, _)| step.kind() == kind)
        .expect("the required step is enabled")
}

fn has_step(graph: &[Reached], kind: StepKind) -> bool {
    graph
        .iter()
        .flat_map(|state| &state.steps)
        .any(|(step, _)| step.kind() == kind)
}

fn attempt(related: &str, constraint: &str) -> String {
    format!("attempt Tx by w on M::Cell::flag contracts [FlagPost] as (worked: Boolean) {related} {{ {constraint} }};")
}

fn attempt_fixture(captures: &str, run: &str, owns: bool) -> Fixture {
    Fixture::with_prelude(
        captures,
        "",
        run,
        owns,
        "post FlagPost using v on M::Cell::flag { self.v = 1 }\n",
        filament_semantic_value::checking::CheckMode::Linked,
    )
}

#[test]
#[trace("TC-3215", "FR-1048-AC-1")]
fn package_protocol_forms_correlated_recommendations_execute_and_filter() {
    for (relationship, expected) in [("Owns", true), ("Other", false)] {
        let run = format!(
            "{} recommend Advice by w on M::Cell::touch contracts [] as (advice: Boolean)
             related by {relationship} (k, k) {{ true }};",
            attempt("related by Owns (k, k)", "true")
        );
        let fixture = attempt_fixture("", &run, true);
        let graph = fixture.graph();
        assert_eq!(has_step(&graph, StepKind::Recommend), expected);
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-1", "FR-1048-AC-2")]
fn package_protocol_forms_all_six_correlated_controls_execute_with_their_binders() {
    let channel = controls(
        "related by Owns ((if seen then k else k), k)",
        "related by Owns ((if tx then k else k), k)",
    )
    .replace("send Tx ", "send Sent ")
    .replace("of Tx ", "of Sent ");
    let run = format!(
        "{}
        effect Applied of Main::Tx as (applied: Boolean)
            related by Owns ((if applied then k else k), k) {{ applied }};
        event Seen by w as (seen: Boolean)
            related by Owns ((if applied then k else k), k) {{ seen }};
        recommend Advice by w on M::Cell::touch contracts [] as (advice: Boolean)
            related by Owns ((if seen then k else k), k) {{ true }};
        {channel}",
        attempt("related by Owns (k, k)", "true")
    );
    for owns in [false, true] {
        let fixture = attempt_fixture("", &run, owns);
        let graph = fixture.graph();
        for kind in [
            StepKind::Attempt,
            StepKind::Event,
            StepKind::Recommend,
            StepKind::Send,
            StepKind::Receive,
        ] {
            assert_eq!(has_step(&graph, kind), owns, "{kind:?}");
        }
        for node in ["Main/Applied", "Main/Seen"] {
            assert_eq!(
                graph
                    .iter()
                    .flat_map(|state| &state.steps)
                    .any(|(step, _)| step.node() == Some(node)),
                owns,
                "{node}"
            );
        }
    }
}

fn weak_correlation_routes<M: fill::Explored + Clone>(
    fixture: &Fixture,
    memory: M,
    expected_actions: (bool, bool, bool),
) {
    fixture.with_routes(true, |source, package| {
        let source_root = crate::route::TestRoot::new();
        let mut source_exec = source_root.exec();
        let source = ProtocolSystem::new(
            ModelSystem::new(source.model.simulation.clone(), &mut source_exec)
                .expect("source model"),
            source,
            memory.clone(),
            &mut source_exec,
        )
        .expect("source correlation supports this resolved memory model");
        let package_root = crate::route::TestRoot::new();
        let mut package_exec = package_root.exec();
        let package = ProtocolSystem::new_package(
            ModelSystem::new(package.model.simulation.clone(), &mut package_exec)
                .expect("package model"),
            package,
            memory,
            &mut package_exec,
        )
        .expect("package correlation supports the source form");
        let workers = std::num::NonZeroUsize::new(1).expect("one worker");
        let source_states = fill::reachable_with_workers(&source, workers).0;
        let package_states = fill::reachable_with_workers(&package, workers).0;
        assert_eq!(source_states.len(), package_states.len());
        let mut sent = false;
        let mut received = false;
        let mut undefined = false;
        for state in &source_states {
            let counterpart = package_states
                .iter()
                .find(|other| other.key == state.key)
                .expect("each source state has the same package state, queues and memory");
            assert_eq!(state.steps.len(), counterpart.steps.len());
            let (source_expansion, _) = source
                .successors_bounded(&state.state, &mut source_exec)
                .expect("source expansion");
            let (package_expansion, _) = package
                .successors_bounded(&counterpart.state, &mut package_exec)
                .expect("package expansion");
            assert!(source
                .model()
                .findings_equal(
                    &source_expansion.findings,
                    &package_expansion.findings,
                    source_exec.bounds(),
                    source_exec.builder(),
                )
                .expect("the source request funds full ordered native finding comparison"));
            undefined |= source_expansion.findings.iter().any(|finding| {
                matches!(
                    finding,
                    fsl_eval::simulation::model::ModelFinding::ProtocolExpressionUndetermined { .. }
                )
            });
            for (step, next) in &state.steps {
                sent |= step.kind() == StepKind::Send;
                received |= step.kind() == StepKind::Receive;
                let (_, actual_next) = counterpart
                    .steps
                    .iter()
                    .find(|(other, _)| other == step)
                    .expect("same transition and message identity");
                assert_eq!(source_states[*next].key, package_states[*actual_next].key);
                assert_eq!(
                    source
                        .footprints(&state.state, &[step], &mut source_exec)
                        .expect("source footprint"),
                    package
                        .footprints(&counterpart.state, &[step], &mut package_exec)
                        .expect("package footprint"),
                );
            }
        }
        assert_eq!((sent, received, undefined), expected_actions);
    });
}

fn weak_channel_fixture(model: &str, position: &str) -> Fixture {
    let correlated = controls(
        "related by Owns ((if k.v = 0 then saved else k), k)",
        "related by Owns ((if tx then saved else k), k)",
    );
    let idle = "check Idle using v { true };";
    let inside = if position == "inside" {
        correlated.as_str()
    } else {
        idle
    };
    let background = format!(
        "parallel Background memory {model} {{ branch work sequence Work {{ {inside} }}
                 branch idle sequence Other {{ check AlsoIdle using v {{ true }}; }} }}
                 join all [work, idle];"
    );
    let run = match position {
        "before" => format!("{correlated} {background}"),
        "after" => format!("{background} {correlated}"),
        "beside" => format!(
            "choice Route by w visible () {{
                    case chosen when {{ true }} sequence Selected {{ {correlated} }}
                    case other when {{ false }} sequence Unrelated {{ {background} }}
                }}"
        ),
        _ => background,
    };
    Fixture::new("capture saved: Reference<M::Cell> = k;", &run, true)
}

#[test]
#[trace("TC-3215", "FR-1048-AC-8")]
fn package_protocol_forms_weak_channel_correlation_inside_outside_and_beside_parallels() {
    use fsl_eval::simulation::protocol::{Ra, Tso};
    for model in ["sc", "tso", "ra"] {
        for position in ["inside", "before", "after", "beside"] {
            let fixture = weak_channel_fixture(model, position);
            match model {
                "tso" => weak_correlation_routes(&fixture, Tso::default(), (true, true, false)),
                "ra" => weak_correlation_routes(&fixture, Ra::default(), (true, true, false)),
                _ => weak_correlation_routes(&fixture, Sc, (true, true, false)),
            }
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-8")]
fn package_protocol_forms_weak_results_and_replays_survive_poisoned_source_and_deleted_copies() {
    use crate::analyze_cli_support::{analyze, request_over, Workspace};
    for model in ["sc", "tso", "ra"] {
        for position in ["inside", "before", "after", "beside"] {
            let fixture = weak_channel_fixture(model, position);
            let ws = Workspace::new(&format!(
                "weak-correlation-{model}-{position}-source-absent"
            ));
            let limits = match model {
                "tso" => json!({"max_store_buffer": 2}),
                "ra" => json!({"max_messages": 2}),
                _ => json!({}),
            };
            let mut extra = json!({"invocation": crate::analyze_cli_support::function_invocation(), "subject": {"protocol": {"protocol": "P",
                    "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
                    "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}}},
                    "items": [{"claim": "P", "kind": "temporal-satisfaction",
                        "temporal": {"item_kind": "deadlock-freedom", "limits": limits}}]});
            if model == "ra" {
                // The release-acquire pre-check needs the request's explicit
                // diagnostic grant (FSpec FR-520-AC-11).
                extra["diagnostics"] =
                    json!({"load_buffering": crate::analyze_cli_support::zero_diagnostic_grant()});
            }
            let path = request_over(
                &ws,
                &fill::unit_text(&fixture.body),
                &fixture.model,
                &fixture
                    .documents
                    .snapshots
                    .values()
                    .cloned()
                    .collect::<Vec<_>>(),
                extra,
            );
            let source = analyze(&path);
            let source_document = source.document();
            assert_eq!(
                source_document["items"][0]["record"]["result"], "refuted",
                "{model}/{position}: exit {} {source_document}",
                source.exit
            );
            let package = crate::package_protocol_forms::package_without_sources(&ws, &path);
            assert_eq!(package.exit, source.exit, "{}", package.document());
            assert_eq!(package.document()["items"], source.document()["items"]);
            let item = package.item(0);
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
            let models = item["request"]["memory"]
                .as_array()
                .expect("resolved memory models");
            assert_eq!(models.len(), 1, "{item}");
            assert_eq!(models[0]["model"], model, "{item}");
            let prefix = item["counterexample"]["prefix"].as_array().expect("prefix");
            for kind in ["send", "receive"] {
                assert!(
                    prefix.iter().any(|step| step["transition"]["step"] == kind),
                    "{item}"
                );
            }
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-8")]
fn package_protocol_forms_weak_correlations_filter_false_and_undefined_candidates() {
    use fsl_eval::simulation::protocol::{Ra, Tso};
    for model in ["sc", "tso", "ra"] {
        for (send, receive, owns, expected) in [
            (
                "related by Owns (k, k)",
                "related by Owns (k, k)",
                false,
                (false, false, false),
            ),
            (
                "related by Owns (k, k)",
                "related by Other (k, k)",
                true,
                (true, false, false),
            ),
            (
                "related by Owns ((if q(if tx then 0 else 1) >= 0 then k else k), k)",
                "related by Owns (k, k)",
                true,
                (false, false, true),
            ),
        ] {
            let correlated = controls(send, receive);
            let run = format!(
                "parallel Both memory {model} {{
                 branch work sequence Work {{ {correlated} }}
                 branch idle sequence Idle {{ check OK using v {{ true }}; }}
                 }} join all [work, idle];"
            );
            let fixture = Fixture::with_prelude(
                "",
                "",
                &run,
                owns,
                "function q using v(x: Integer): Integer pure { 6 mod x }\n",
                filament_semantic_value::checking::CheckMode::Kernel,
            );
            match model {
                "tso" => weak_correlation_routes(&fixture, Tso::default(), expected),
                "ra" => weak_correlation_routes(&fixture, Ra::default(), expected),
                _ => weak_correlation_routes(&fixture, Sc, expected),
            }
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-1", "FR-1048-AC-8")]
fn package_protocol_forms_correlation_binders_keep_the_active_reverse_label_scope() {
    use fsl_eval::simulation::protocol::{Ra, Tso};
    let branch = format!(
        "send Before via spare as (prior: Boolean) {{ prior }}; {}",
        controls(
            "related by Owns ((if prior then saved else k), saved)",
            "related by Owns (saved, (if tx then saved else k))"
        )
    );
    for model in ["sc", "tso", "ra"] {
        for choice in [false, true] {
            let run = if choice {
                format!(
                    "choice Route by w visible () {{
                    case z when {{ true }} sequence WorkZ {{ {branch} }}
                    case a when {{ false }} sequence WorkA {{ {branch} }}
                }} parallel Background memory {model} {{
                    branch z sequence Z {{ check OK using v {{ true }}; }}
                    branch a sequence A {{ check AlsoOK using v {{ true }}; }}
                }} join all [z, a];"
                )
            } else {
                let other = branch
                    .replace("prior", "otherprior")
                    .replace("tx", "othertx")
                    .replace("rx", "otherrx");
                format!(
                    "parallel Both memory {model} {{
                    branch z sequence WorkZ {{ {branch} }}
                    branch a sequence WorkA {{ {other} }}
                }} join all [z, a];"
                )
            };
            let fixture = Fixture::with_channels(
                "capture saved: Reference<M::Cell> = k;",
                "channel spare from w to w carries Boolean ordering unordered
                 delivery exactly-once-premise capacity 2 overflow block;",
                &run,
                true,
            );
            match model {
                "tso" => weak_correlation_routes(&fixture, Tso::default(), (true, true, false)),
                "ra" => weak_correlation_routes(&fixture, Ra::default(), (true, true, false)),
                _ => weak_correlation_routes(&fixture, Sc, (true, true, false)),
            }
        }
    }
}

// Attempt application keeps the first satisfying result for each poststate.
// Distinct poststates therefore force both Boolean results to be candidates.
const FLAG_RESULT_POSTSTATES: &str = "post FlagPost using v on M::Cell::flag { (self.v = 1 or self.v = 2) and result = (self.v = 1) }\n";

#[trace("FR-731-AC-1", "FR-940-AC-6")]
#[test]
fn sc_attempt_correlation_preserves_candidate_results_poststates_and_both_end_readers() {
    let run = format!(
        "send First via ch as (prior: Boolean) {{ prior }}; check Between using v {{ true }}; {}",
        attempt(
            "related by Owns ((if worked then saved else k), (if prior then saved else k))",
            "true"
        )
    );
    let fixture = Fixture::with_prelude(
        "capture saved: Reference<M::Cell> = k;",
        "",
        &run,
        true,
        FLAG_RESULT_POSTSTATES,
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let graph = fixture.graph();
    let attempts: Vec<_> = graph
        .iter()
        .flat_map(|state| &state.steps)
        .filter(|(step, _)| step.kind() == StepKind::Attempt)
        .collect();
    assert!(attempts.iter().any(|(step, _)| matches!(
        step.binder_record(),
        Some(filament_exact::Value::Boolean(true))
    )));
    assert!(attempts.iter().any(|(step, _)| matches!(
        step.binder_record(),
        Some(filament_exact::Value::Boolean(false))
    )));
    for (attempt, next) in attempts {
        let expected = match attempt.binder_record() {
            Some(filament_exact::Value::Boolean(true)) => 1,
            Some(filament_exact::Value::Boolean(false)) => 2,
            other => panic!("attempt must bind its Boolean result: {other:?}"),
        };
        assert_eq!(fill::v(graph[*next].state.model(), "c"), expected);
    }
    fixture.with_routes(true, |source, native| {
        let source = fill::concrete_sc_system(source);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let native = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("native");
        for system in [&source, &native] {
            let reached = fill::reachable(system);
            let (_, at, _) = step(&reached, StepKind::Attempt);
            assert!(system
                .binders(&reached[at].state)
                .expect("binders")
                .iter()
                .any(|(node, _)| node == "Main/First"));
            assert!(!system
                .capture_bytes(&reached[at].state)
                .expect("captures")
                .is_empty());
        }
    });
    assert!(!has_step(
        &attempt_fixture("", &attempt("related by Owns (k, k)", "true"), false).graph(),
        StepKind::Attempt
    ));
    assert!(has_step(
        &attempt_fixture("", &attempt("", "true"), false).graph(),
        StepKind::Attempt
    ));
}

#[trace("FR-731-AC-1", "FR-940-AC-6")]
#[test]
fn sc_attempt_undefined_end_filters_only_its_candidate_and_retains_findings() {
    let fixture = Fixture::with_prelude(
        "",
        "",
        &attempt(
            "related by Owns ((if q(if worked then 1 else 0) >= 0 then k else k), k)",
            "true",
        ),
        true,
        &format!(
            "function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{FLAG_RESULT_POSTSTATES}"
        ),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    fixture.with_routes(true, |source, native| {
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let source = fill::concrete_sc_system(source);
        let native = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("native");
        for system in [&source, &native] {
            let state = system
                .try_initial(&mut exec)
                .expect("initial states settle")
                .into_iter()
                .next()
                .expect("initial");
            let (expansion, _) = system
                .successors_bounded(&state, &mut exec)
                .expect("expansion");
            assert_eq!(expansion.successors.len(), 1);
            assert!(matches!(
                expansion.successors[0].0.binder_record(),
                Some(filament_exact::Value::Boolean(true))
            ));
            assert_eq!(fill::v(expansion.successors[0].1.model(), "c"), 1);
            assert!(
                expansion.findings.iter().any(|finding| matches!(finding,
                    fsl_eval::simulation::model::ModelFinding::ProtocolExpressionUndetermined { node, .. }
                        if node == "Main/Tx"
                )),
                "undefined false-result candidate retains its finding"
            );
        }
    });
}

#[trace("FR-731-AC-1", "FR-940-AC-6", "FSpec-FR-831")]
#[test]
fn sc_send_receive_uses_real_extents_and_preserves_queue_and_binder_values() {
    let fixture = Fixture::new(
        "",
        &controls("related by Owns (k, k)", "related by Owns (k, k)"),
        true,
    );
    let graph = fixture.graph();
    let (send, _, queued) = step(&graph, StepKind::Send);
    let (receive, receiving, drained) = step(&graph, StepKind::Receive);
    assert_eq!(queued, receiving);
    assert!(matches!(
        send.binder_record(),
        Some(filament_exact::Value::Boolean(true))
    ));
    assert!(matches!(
        receive.binder_record(),
        Some(filament_exact::Value::Boolean(true))
    ));
    assert!(graph[queued].key.as_bytes() != graph[drained].key.as_bytes());
    assert!(
        !has_step(&graph, StepKind::Finish),
        "false finish retains a real deadlock witness"
    );
}

#[trace("FR-731-AC-1", "FR-940-AC-6")]
#[test]
fn false_send_and_receive_premises_disable_only_their_candidate() {
    let filtered = Fixture::new("", &controls("related by Owns (k, k)", ""), false).graph();
    assert!(!has_step(&filtered, StepKind::Send));
    let free = Fixture::new("", &controls("", ""), false).graph();
    assert!(has_step(&free, StepKind::Send));
    assert!(has_step(&free, StepKind::Receive));
    let waiting = Fixture::new(
        "",
        &controls("related by Owns (k, k)", "related by Other (k, k)"),
        true,
    )
    .graph();
    let (_, _, queued) = step(&waiting, StepKind::Send);
    assert!(!has_step(&waiting, StepKind::Receive));
    assert!(
        waiting[queued].steps.is_empty(),
        "the queued message is retained while Rx cannot take it"
    );
    let queued: Json = serde_json::from_slice(waiting[queued].key.as_bytes()).expect("state JSON");
    let entries = queued["queues"]["entries"].as_array().expect("queue map");
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0]["key"]["channel"], "P::ch");
    assert_eq!(
        entries[0]["value"]["elements"]
            .as_array()
            .expect("queued entries")
            .len(),
        1
    );
    // The complete-value helper admits modulo; Kernel leaves its nonzero
    // obligation to runtime. The end calls it without widening the protocol profile.
    let undefined = Fixture::with_prelude(
        "",
        "",
        &controls(
            "related by Owns ((if q(if tx then 0 else 1) >= 0 then k else k), k)",
            "",
        ),
        true,
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    undefined.with_routes(true, |source, native| {
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let source = fill::concrete_sc_system(source);
        let native = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("native undefined end");
        for system in [&source, &native] {
            let state = system
                .try_initial(&mut exec)
                .expect("initial states settle")
                .into_iter()
                .next()
                .expect("one initial state");
            let (expansion, _) = system
                .successors_bounded(&state, &mut exec)
                .expect("expansion");
            assert!(expansion.successors.is_empty());
            assert!(
                !expansion.findings.is_empty(),
                "undefined end retains its finding"
            );
        }
    });
}

#[trace("FR-731-AC-1", "FR-940-AC-6")]
#[test]
fn correlation_only_capture_and_prior_binder_reads_remain_live_after_an_earlier_step() {
    let run = format!(
        "send First via spare as (prior: Boolean) {{ prior }}; check Between using v {{ true }}; {}",
        controls("related by Owns ((if prior then saved else k), saved)", "related by Owns (saved, (if prior then saved else k))")
    );
    let fixture = Fixture::with_channels("capture saved: Reference<M::Cell> = k;", "channel spare from w to w carries Boolean ordering unordered delivery exactly-once-premise capacity 1 overflow block;", &run, true);
    let graph = fixture.graph();
    let prior = graph
        .iter()
        .flat_map(|state| &state.steps)
        .find(|(step, _)| step.node() == Some("Main/First"))
        .expect("prior Boolean send");
    assert!(matches!(
        prior.0.binder_record(),
        Some(filament_exact::Value::Boolean(true))
    ));
    let tx = graph
        .iter()
        .flat_map(|state| &state.steps)
        .find(|(step, _)| step.node() == Some("Main/Tx"))
        .expect("Tx reads the preserved capture");
    assert!(matches!(
        tx.0.binder_record(),
        Some(filament_exact::Value::Boolean(true))
    ));
    assert!(has_step(&graph, StepKind::Receive));
    fixture.with_routes(true, |source, native| {
        let source = fill::concrete_sc_system(source);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let native = ProtocolSystem::new_package(ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"), native, Sc, &mut exec).expect("native");
        for system in [&source, &native] {
            let reached = fill::reachable(system);
            let (tx, at, _) = reached.iter().enumerate().flat_map(|(at, state)| state.steps.iter().map(move |(step, next)| (step, at, next)))
                .find(|(step, _, _)| step.node() == Some("Main/Tx")).expect("Tx");
            assert!(system.binders(&reached[at].state).expect("live binders").iter().any(|(node, _)| node == "Main/First"));
            let footprints = system.footprints(&reached[at].state, &[tx], &mut exec).expect("footprint");
            let footprint = &footprints[0];
            assert!(footprint.reads.iter().any(|location| matches!(location,
                fsl_eval::simulation::Location::Protocol(fsl_eval::simulation::protocol::ProtocolLocation::Binder { node, .. }) if node == "Main/First"
            )), "correlation-only prior binder is an enabling read: {footprint:?}");
            assert!(!system.capture_bytes(&reached[at].state).expect("captures").is_empty());
        }
    });
}

#[trace("FR-940-AC-6", "FSpec-FR-831")]
#[test]
fn missing_authored_carrier_is_typed_unavailable_but_empty_legacy_group_executes() {
    let correlated_attempt = attempt_fixture("", &attempt("related by Owns (k, k)", "true"), true);
    correlated_attempt.with_routes(false, |_, native| {
        assert!(matches!(PackageProtocolProgram::new(&native.model.simulation.input, "P", &[], &crate::route::TestRoot::new().exec()), Err(PackageProgramRefusal::CorrelationProvenance(cause)) if cause.as_str() == "unavailable_correlation_provenance"));
    });
    attempt_fixture("", &attempt("", "true"), true).with_routes(false, |_, native| {
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("empty legacy attempt");
        assert!(has_step(&fill::reachable(&system), StepKind::Attempt));
    });
    let correlated = Fixture::new("", &controls("related by Owns (k, k)", ""), true);
    correlated.with_routes(false, |_, native| {
        let result = PackageProtocolProgram::with_memory(&native.model.simulation.input,
            match native.model.simulation.input.protocol_definition("P").expect("P") {
                fsl_eval::simulation::model::ProtocolDefinition::Package(form) => *form,
                _ => panic!("native route"),
            }, native.memory.clone(), &crate::route::TestRoot::new().exec());
        assert!(matches!(result, Err(PackageProgramRefusal::CorrelationProvenance(cause)) if cause.as_str() == "unavailable_correlation_provenance"));
    });
    let free = Fixture::new("", &controls("", ""), true);
    free.with_routes(false, |_, native| {
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("empty legacy group");
        assert!(has_step(&fill::reachable(&system), StepKind::Receive));
    });
    let emission = fsl_package::emit(
        &correlated.checked,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("emission");
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(PACKAGE, correlated.model.as_slice())
        .expect("evidence");
    let mut malformed: Json = serde_json::from_slice(emission.package().bytes()).expect("JSON");
    malformed["protocol_correlation_occurrences"][0]["canonical_index"] = json!(999);
    assert!(
        !matches!(
            filament_contract_model::read_checked_package_bounded(
                &serde_json::to_vec(&malformed).expect("bytes"),
                CheckedPackageReadLimits::bounded(),
                &evidence,
                fixture_bounds(),
                fixture_storage(),
            ),
            CheckedPackageDispatchResult::AdmittedV2(_)
        ),
        "malformed carrier remains a strict reader refusal"
    );
}

#[trace("FR-940-AC-6", "FR-731-AC-1", "FR-1048-AC-1")]
#[test]
fn a_false_recommendation_premise_filters_the_call_without_refusing_the_form() {
    let fixture = Fixture::new("", "recommend Work by w on M::Cell::touch contracts [] as (advice: Boolean) related by Other (k, k) { true };", true);
    assert!(!has_step(&fixture.graph(), StepKind::Recommend));
}

#[trace("FR-940-AC-6", "FR-731-AC-1", "FR-1048-AC-8")]
#[test]
fn an_unrelated_weak_parallel_does_not_refuse_correlation_and_sc_override_executes() {
    for control in [controls("related by Owns (k, k)", ""), "attempt Tx by w on M::Cell::touch contracts [] as (worked: Boolean) related by Owns (k, k) { true };".to_owned()] {
    let run = format!("{control} parallel Background memory sc {{ branch idle sequence Idle {{ check OK using v {{ true }}; }} branch other sequence Other {{ check AlsoOK using v {{ true }}; }} }} join all [idle, other];");
    let fixture = Fixture::new("", &run, true);
    fixture.with_routes(true, |_, native| {
        let definition = native
            .model
            .simulation
            .input
            .protocol_definition("P")
            .expect("P");
        let fsl_eval::simulation::model::ProtocolDefinition::Package(form) = definition else {
            panic!("native")
        };
        for model in [MemoryModelName::Tso, MemoryModelName::Ra] {
            let selection = [MemorySelection {
                parallel: "P::Main::Background".to_owned(),
                model,
            }];
            PackageProtocolProgram::new(&native.model.simulation.input, "P", &selection, &crate::route::TestRoot::new().exec())
                .expect("an unrelated weak parallel does not change the control's eligibility");
        }
        let sc = ResolvedMemory::resolve_package(
            &form,
            &[MemorySelection {
                parallel: "P::Main::Background".to_owned(),
                model: MemoryModelName::Sc,
            }],
        )
        .expect("SC override");
        assert!(
            PackageProtocolProgram::with_memory(&native.model.simulation.input, *form, sc, &crate::route::TestRoot::new().exec()).is_ok()
        );
    });
    }
}

fn witness(fixture: &Fixture) -> fsl_replay::TemporalCounterexample<ProtocolTransition> {
    let outcome = fsl_analyze::model_check::check_protocol(
        fsl_analyze::model_check::ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: fixture.subject(),
            item: fsl_replay::ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: fsl_replay::ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("bounded check");
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("false finish has a real deadlock");
    };
    *counterexample
}

#[derive(Clone, Copy)]
enum ReplayExpectation<'a> {
    Reproduced,
    Related(&'a str),
    NotEnabled,
}

fn replay_both(
    fixture: &Fixture,
    payload: fsl_replay::TemporalCounterexample<ProtocolTransition>,
    expected: ReplayExpectation<'_>,
) {
    use fsl_replay::{ModelTraceObservation, ModelTraceRefusal, ReplayLimits, ReplayRefusal};
    let unit = fill::unit_text_with("", &fixture.body);
    let make_wire = || {
        crate::model_settle_support::request(
            &fixture.checked,
            &[],
            &fixture.model,
            fixture.documents.snapshots.iter(),
            unit.as_bytes(),
        )
    };
    let (node, occurrence) = crate::model_settle_support::protocol_anchor(&fixture.checked, "P");
    let envelope = crate::model_settle_support::envelope_at(payload, node, occurrence);
    let subject = fixture.subject();
    let trace = fsl_replay::ProtocolTraceSubject {
        model: fsl_replay::ModelTraceSubject {
            timed: None,
            stutter_closure: false,
            initial: subject.model.simulation.initial.clone(),
            universes: subject.model.simulation.universes.clone(),
            expansion: subject.model.simulation.limits.expansion,
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: Vec::new(),
        memory: subject.memory.clone(),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let check = |result: Result<fsl_replay::ModelTraceReplayResult, ReplayRefusal>| match (
        expected, result,
    ) {
        (ReplayExpectation::Reproduced, Ok(result)) => assert!(matches!(
            result.settlement(),
            ModelTraceObservation::Reproduced { .. }
        )),
        (ReplayExpectation::Related(alias), Err(ReplayRefusal::ModelTrace(refusal))) => {
            assert_eq!(refusal.code(), fsl_foundation::Code::InvalidRuntimeInput);
            assert_eq!(refusal.cause(), "invalid-value");
            assert!(
                matches!(&*refusal, ModelTraceRefusal::ProtocolRelatedBy { step: 0, node, relationship }
                    if node == "Main/Tx" && relationship == alias),
                "{refusal:?}"
            );
        }
        (ReplayExpectation::NotEnabled, Err(ReplayRefusal::ModelTrace(refusal))) => {
            assert!(
                matches!(
                    &*refusal,
                    ModelTraceRefusal::ProtocolNotEnabled { step: 0, .. }
                ),
                "{refusal:?}"
            );
        }
        (_, other) => panic!("replay result: {other:?}"),
    };
    check(crate::model_intake_support::replay_protocol_trace(
        make_wire(),
        &trace,
        &envelope,
        None,
        ReplayLimits::default(),
    ));
    let emission = fsl_package::emit(
        &fixture.checked,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("emission");
    let admitted = crate::protocol_projection::admitted(&fixture.checked, PACKAGE, &fixture.model);
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows")
    .to_bytes(&admitted, fixture_bounds(), fixture_storage())
    .expect("identity bytes");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("equality rows")
    .to_bytes(&admitted, fixture_bounds(), fixture_storage())
    .expect("equality bytes");
    let mut native = make_wire();
    native.byte_provision.clear();
    let packages = crate::model_intake_support::packages_for_wire(&native);
    check(fsl_replay::replay_protocol_trace_from_package(
        fsl_replay::ReplayRequestInput {
            wire: native,
            packages: &packages,
        },
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identities,
            equality: Some(&equality),
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        },
        &trace,
        &envelope,
        fsl_replay::ReplayControls {
            reference_budget: None,
            replay_limits: ReplayLimits::default(),
            ctx: &mut crate::route::TestRoot::new().exec(),
        },
    ));
}

#[test]
#[trace("TC-3215", "FR-1048-AC-8")]
fn package_protocol_forms_weak_replay_retains_authored_alias_order_and_constraint_precedence() {
    for model in ["sc", "tso", "ra"] {
        let background = format!(
            "parallel Background memory {model} {{
            branch a sequence A {{ check OK using v {{ true }}; }}
            branch b sequence B {{ check AlsoOK using v {{ true }}; }}
        }} join all [a, b];"
        );
        let run = |premises: &str| {
            format!(
                "{} {background}",
                controls(premises, "related by Owns (k, k)")
            )
        };
        let passing = Fixture::new(
            "",
            &run("related by owns (k, k) related by Owns (k, k) related by owns (k, k)"),
            true,
        );
        let valid = witness(&passing);
        assert_eq!(valid.prefix[0].transition.kind(), StepKind::Send);
        replay_both(
            &passing,
            valid.fixture_copy(),
            ReplayExpectation::Reproduced,
        );
        for (premises, owns, alias) in [
            (
                "related by owns (k, k) related by Owns (k, k) related by owns (k, k)",
                false,
                "owns",
            ),
            (
                "related by owns (k, k) related by Other (k, k) related by owns (k, k)",
                true,
                "Other",
            ),
            (
                "related by Other (k, k) related by owns (k, k) related by Other (k, k)",
                true,
                "Other",
            ),
        ] {
            let fixture = Fixture::new("", &run(premises), owns);
            let mut forged = witness(&fixture);
            assert!(forged.prefix.is_empty());
            forged.prefix.push(
                valid.prefix[0]
                    .copy_within(fixture_bounds(), fixture_storage())
                    .expect("bounded step"),
            );
            replay_both(&fixture, forged, ReplayExpectation::Related(alias));
        }
        let blocked = run("related by owns (k, k)").replace("{ tx }", "{ false }");
        let fixture = Fixture::new("", &blocked, false);
        let mut forged = witness(&fixture);
        assert!(forged.prefix.is_empty());
        forged.prefix.push(
            valid.prefix[0]
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("bounded step"),
        );
        replay_both(&fixture, forged, ReplayExpectation::NotEnabled);
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-1")]
fn package_protocol_forms_recommendation_replay_refuses_altered_arguments() {
    let run = "recommend Advice by w on M::Cell::choose contracts [Chosen]
        as (advice: Boolean) related by Owns (k, k) { true };";
    let fixture = |argument| {
        Fixture::with_prelude(
            "",
            "",
            run,
            true,
            &format!("pre Chosen using v on M::Cell::choose {{ n = {argument} }}\n"),
            filament_semantic_value::checking::CheckMode::Linked,
        )
    };
    let original = fixture(0);
    let valid = witness(&original);
    let original_step = &valid.prefix[0].transition;
    assert_eq!(original_step.kind(), StepKind::Recommend);
    let original_record = original_step.recommendation().expect("recommendation");
    assert_eq!(original_record.arguments.len(), 1);
    replay_both(
        &original,
        valid.fixture_copy(),
        ReplayExpectation::Reproduced,
    );

    let foreign = fixture(1);
    let alternate = witness(&foreign);
    let foreign_step = &alternate.prefix[0].transition;
    let foreign_record = foreign_step
        .recommendation()
        .expect("foreign recommendation");
    assert_ne!(original_record.arguments, foreign_record.arguments);
    let mut forged = valid;
    forged.prefix[0].transition = forged.prefix[0]
        .transition
        .clone()
        .with_recommendation_arguments_from(foreign_step);
    let altered = forged.prefix[0]
        .transition
        .recommendation()
        .expect("altered recommendation");
    assert_eq!(altered.arguments, foreign_record.arguments);
    assert_eq!(altered.node, original_record.node);
    assert_eq!(altered.operation, original_record.operation);
    assert_eq!(altered.receiver, original_record.receiver);
    replay_both(&original, forged, ReplayExpectation::NotEnabled);
}

#[trace("FR-731-AC-2", "FR-731-AC-3", "FR-940-AC-6", "FSpec-FR-831")]
#[test]
fn sc_attempt_replay_preserves_authored_alias_order_and_failure_precedence() {
    let run = attempt(
        "related by owns (k, k) related by Owns (k, k) related by owns (k, k)",
        "true",
    );
    let passing = attempt_fixture("", &run, true);
    let valid = witness(&passing);
    assert_eq!(valid.prefix[0].transition.kind(), StepKind::Attempt);
    replay_both(
        &passing,
        valid.fixture_copy(),
        ReplayExpectation::Reproduced,
    );
    for (run, owns, expected) in [
        (run.clone(), false, ReplayExpectation::Related("owns")),
        (
            attempt(
                "related by owns (k, k) related by Other (k, k) related by owns (k, k)",
                "true",
            ),
            true,
            ReplayExpectation::Related("Other"),
        ),
        (
            run.replace("{ true }", "{ false }"),
            false,
            ReplayExpectation::NotEnabled,
        ),
        (
            format!("check Stop using v {{ false }}; {run}"),
            false,
            ReplayExpectation::NotEnabled,
        ),
    ] {
        let fixture = attempt_fixture("", &run, owns);
        let mut forged = witness(&fixture);
        assert!(forged.prefix.is_empty());
        forged.prefix.push(
            valid.prefix[0]
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("bounded step"),
        );
        replay_both(&fixture, forged, expected);
    }
}

#[trace("FR-731-AC-1", "FR-940-AC-6")]
#[test]
fn sc_attempt_package_analysis_executes_after_source_removal() {
    use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};
    let fixture = attempt_fixture("", &attempt("related by Owns (k, k)", "true"), true);
    let ws = Workspace::new("attempt-correlation-source-absent");
    let request = request_over(
        &ws,
        &fill::unit_text_with("", &fixture.body),
        &fixture.model,
        &fixture
            .documents
            .snapshots
            .values()
            .cloned()
            .collect::<Vec<_>>(),
        json!({"invocation": crate::analyze_cli_support::function_invocation(), "items": [{"claim": "P", "kind": "temporal-satisfaction", "temporal": {
            "item_kind": "deadlock-freedom", "subject": {"protocol": {
                "protocol": "P", "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
                "roles": {"w": {"type": "model-binding", "selection": "test/fill"}}
            }}
        }}]}),
    );
    let source = analyze(&request);
    assert_eq!(label(&source.item(0)), "refuted");
    let document: Json =
        serde_json::from_slice(&std::fs::read(&request).expect("request")).expect("JSON");
    let (members, _) = package_selection(&ws, &document["request"]);
    let request = ws.write(
        "package-analyze.json",
        &serde_json::to_vec(&json!({"format": "native-analyze/1", "request": members}))
            .expect("request bytes"),
    );
    std::fs::remove_file(ws.path("program.fsl")).expect("source removed before package read");
    let sources = ws.path("handoff/sources");
    if sources.exists() {
        std::fs::remove_dir_all(sources).expect("source copies removed");
    }
    let native = analyze(&request);
    assert_eq!(native.exit, source.exit);
    assert_eq!(label(&native.item(0)), "refuted");
}

#[trace("FR-731-AC-2", "FR-731-AC-3", "FR-940-AC-6", "FSpec-FR-831")]
#[test]
fn replay_reports_first_authored_alias_including_repeated_canonical_premises() {
    let run = controls(
        "related by owns (k, k) related by Owns (k, k) related by owns (k, k)",
        "related by Owns (k, k)",
    );
    let passing = Fixture::new("", &run, true);
    passing.with_routes(true, |_, native| {
        let admitted = native
            .model
            .simulation
            .input
            .admitted_package()
            .expect("admitted");
        let fsl_eval::simulation::model::ProtocolDefinition::Package(form) = native
            .model
            .simulation
            .input
            .protocol_definition("P")
            .expect("P")
        else {
            panic!("native")
        };
        let tx = form
            .controls
            .iter()
            .find(|control| control.path.last().is_some_and(|name| name == "Tx"))
            .expect("Tx");
        let clauses = admitted
            .protocol_correlation_clauses(&tx.node.node_id)
            .expect("authored rows");
        assert_eq!(
            clauses
                .iter()
                .map(|row| (row.alias.as_ref(), row.source_ordinal))
                .collect::<Vec<_>>(),
            vec![("owns", 0), ("Owns", 1), ("owns", 2)]
        );
        assert!(clauses
            .iter()
            .all(|row| row.canonical_index == clauses[0].canonical_index));
    });
    let valid = witness(&passing);
    assert_eq!(valid.prefix[0].transition.kind(), StepKind::Send);
    assert!(valid
        .prefix
        .iter()
        .any(|step| step.transition.kind() == StepKind::Receive));
    replay_both(
        &passing,
        valid.fixture_copy(),
        ReplayExpectation::Reproduced,
    );
    let failing = Fixture::new("", &run, false);
    let mut forged = witness(&failing);
    assert!(forged.prefix.is_empty());
    replay_both(
        &failing,
        forged.fixture_copy(),
        ReplayExpectation::Reproduced,
    );
    forged.prefix.push(
        valid.prefix[0]
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("bounded step"),
    );
    replay_both(&failing, forged, ReplayExpectation::Related("owns"));
    for blocked in [
        run.replace("{ tx }", "{ false }"),
        format!("check Stop using v {{ false }}; {run}"),
    ] {
        let fixture = Fixture::new("", &blocked, false);
        let mut forged = witness(&fixture);
        assert!(forged.prefix.is_empty());
        forged.prefix.push(
            valid.prefix[0]
                .copy_within(fixture_bounds(), fixture_storage())
                .expect("bounded step"),
        );
        replay_both(&fixture, forged, ReplayExpectation::NotEnabled);
    }
    let mixed = controls(
        "related by owns (k, k) related by Other (k, k) related by owns (k, k)",
        "related by Owns (k, k)",
    );
    let fixture = Fixture::new("", &mixed, true);
    fixture.with_routes(true, |_, native| {
        let admitted = native
            .model
            .simulation
            .input
            .admitted_package()
            .expect("admitted");
        let fsl_eval::simulation::model::ProtocolDefinition::Package(form) = native
            .model
            .simulation
            .input
            .protocol_definition("P")
            .expect("P")
        else {
            panic!("native")
        };
        let tx = form
            .controls
            .iter()
            .find(|control| control.path.last().is_some_and(|name| name == "Tx"))
            .expect("Tx");
        let clauses = admitted
            .protocol_correlation_clauses(&tx.node.node_id)
            .expect("authored rows");
        assert_eq!(clauses.len(), 3);
        assert_eq!(clauses[0].alias.as_ref(), "owns");
        assert_eq!(clauses[1].alias.as_ref(), "Other");
        assert_ne!(clauses[0].canonical_index, clauses[1].canonical_index);
        assert_eq!(clauses[0].canonical_index, clauses[2].canonical_index);
    });
    assert!(
        !has_step(&fixture.graph(), StepKind::Send),
        "the later false premise disables Tx after the true Owns premise"
    );
    let mut forged = witness(&fixture);
    assert!(forged.prefix.is_empty());
    forged.prefix.push(
        valid.prefix[0]
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("bounded step"),
    );
    replay_both(&fixture, forged, ReplayExpectation::Related("Other"));
    let swapped = controls(
        "related by Other (k, k) related by owns (k, k) related by owns (k, k)",
        "related by Owns (k, k)",
    );
    let swapped = Fixture::new("", &swapped, true);
    assert!(!has_step(&swapped.graph(), StepKind::Send));
}

/// FR-205-AC-17, partial evidence: the map from an item's effect read targets
/// to the effect nodes of a protocol, on the package route (`CheckedNodeId`
/// targets) and the source route (no package identities). The expected values
/// are derived by hand from the rule that only an exact set of effect
/// controls narrows the read set and every other case reads every effect.
/// The protocol `P` has the attempt `Tx` and its effect `Applied`.
#[test]
#[trace("FR-205-AC-17")]
fn the_effect_read_map_narrows_only_an_exact_set_of_effect_nodes() {
    use filament_contract_model::CheckedNodePathSegment;
    use fsl_eval::simulation::model::ProtocolDefinition;
    use fsl_eval::simulation::protocol::EffectReads;
    use std::collections::BTreeSet;

    let run = format!(
        "{} effect Applied of Main::Tx as (applied: Boolean) {{ applied }};",
        attempt("", "true")
    );
    let fixture = attempt_fixture("", &run, true);
    let source_controls: Vec<_> = fixture
        .checked
        .checked()
        .protocol("P")
        .expect("P checks")
        .controls()
        .controls()
        .iter()
        .map(|control| {
            (
                control.node(),
                control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect,
            )
        })
        .collect();
    let source_effect = source_controls
        .iter()
        .find(|(_, effect)| *effect)
        .expect("the source Applied effect")
        .0;
    let source_other = source_controls
        .iter()
        .find(|(_, effect)| !*effect)
        .expect("a source control that is no effect")
        .0;
    fixture.with_routes(true, |source, native| {
        let ProtocolDefinition::Package(form) = native
            .model
            .simulation
            .input
            .protocol_definition("P")
            .expect("P")
        else {
            panic!("native")
        };
        let control = |name: &str| {
            form.controls
                .iter()
                .find(|control| control.path.last().is_some_and(|last| last == name))
                .unwrap_or_else(|| panic!("{name}"))
        };
        let (tx, applied) = (control("Tx"), control("Applied"));
        let mut absent = applied.node.node_id.clone();
        absent
            .path
            .push(CheckedNodePathSegment::Name("Absent".into()));

        let program = PackageProtocolProgram::new(
            &native.model.simulation.input,
            "P",
            &[],
            &crate::route::TestRoot::new().exec(),
        )
        .expect("the package program builds");
        assert_eq!(
            program.protocol_node_of(&applied.node.node_id),
            Some(applied.id)
        );
        assert_eq!(program.protocol_node_of(&tx.node.node_id), Some(tx.id));
        assert_eq!(program.protocol_node_of(&absent), None);
        assert!(program.is_effect(applied.id));
        assert!(!program.is_effect(tx.id));

        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let package = ProtocolSystem::new_package(
            ModelSystem::new(native.model.simulation.clone(), &mut exec).expect("native model"),
            native,
            Sc,
            &mut exec,
        )
        .expect("the package system builds");
        let only_applied = EffectReads::Nodes(BTreeSet::from([applied.id]));
        // An exact set with no targets reads no effect.
        assert_eq!(
            package.effect_reads_of_targets([], true),
            EffectReads::none()
        );
        // An inexact set reads every effect, whatever its targets.
        assert_eq!(package.effect_reads_of_targets([], false), EffectReads::All);
        assert_eq!(
            package.effect_reads_of_targets([&applied.node.node_id], false),
            EffectReads::All
        );
        // The effect node alone narrows to that node.
        assert_eq!(
            package.effect_reads_of_targets([&applied.node.node_id], true),
            only_applied
        );
        // A target that is no effect node, or names no control, reads every effect.
        assert_eq!(
            package.effect_reads_of_targets([&tx.node.node_id], true),
            EffectReads::All
        );
        assert_eq!(
            package.effect_reads_of_targets([&applied.node.node_id, &tx.node.node_id], true),
            EffectReads::All
        );
        assert_eq!(
            package.effect_reads_of_targets([&absent], true),
            EffectReads::All
        );
        // The same rule by protocol node.
        assert_eq!(
            package.effect_reads_of_nodes(&BTreeSet::from([applied.id])),
            only_applied
        );
        assert_eq!(
            package.effect_reads_of_nodes(&BTreeSet::from([tx.id])),
            EffectReads::All
        );
        assert_eq!(
            package.effect_reads_of_nodes(&BTreeSet::new()),
            EffectReads::none()
        );

        // The source route has no package node identities: only an exact,
        // empty target list narrows, and nodes are matched by protocol node.
        let source_system = fill::concrete_sc_system(source);
        assert_eq!(
            source_system.effect_reads_of_targets([], true),
            EffectReads::none()
        );
        assert_eq!(
            source_system.effect_reads_of_targets([], false),
            EffectReads::All
        );
        assert_eq!(
            source_system.effect_reads_of_targets([&applied.node.node_id], true),
            EffectReads::All
        );
        assert_eq!(
            source_system.effect_reads_of_nodes(&BTreeSet::from([source_effect])),
            EffectReads::Nodes(BTreeSet::from([source_effect]))
        );
        assert_eq!(
            source_system.effect_reads_of_nodes(&BTreeSet::from([source_other])),
            EffectReads::All
        );
    });
}

/// FR-205-AC-17: the package route reads a clause's step reads from the
/// admitted package, by field. The clause captures the message of `Tx` (a
/// send) and the delivery of `Rx` (a receive), so the expected sets are
/// derived by hand: the message set is the `Tx` node alone, the delivery set
/// the `Rx` node alone, no effect, and every read resolved. A swap of the two
/// sets fails the equality.
#[test]
#[trace("FR-205-AC-17")]
fn the_package_route_reports_message_and_delivery_reads_by_field() {
    use fsl_eval::simulation::model::ProtocolDefinition;
    use fsl_eval::simulation::protocol::StepReads;
    use std::collections::BTreeSet;

    let clause = "temporal Reads using t0 over (k: M::Cell) clock \"model-steps\" on origin \
        { capture m: Option<filament::protocol::Message> = filament::protocol::message(P::Tx); \
        capture d: Option<filament::protocol::Delivery> = filament::protocol::delivery(P::Rx); \
        always holds(k.v = 0) }\n";
    let fixture = Fixture::with_prelude(
        "",
        "",
        &controls("", ""),
        true,
        clause,
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let key = fixture.checked.checked().temporal_clauses()[0].identity();
    fixture.with_routes(true, |_, native| {
        let ProtocolDefinition::Package(form) = native
            .model
            .simulation
            .input
            .protocol_definition("P")
            .expect("P")
        else {
            panic!("native")
        };
        let node = |name: &str| {
            form.controls
                .iter()
                .find(|control| control.path.last().is_some_and(|last| last == name))
                .unwrap_or_else(|| panic!("{name}"))
                .node
                .node_id
                .clone()
        };
        let model = ModelSystem::new(
            native.model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("native model");
        assert_eq!(
            model
                .package_clause_step_reads(key, &crate::route::TestRoot::new().exec())
                .expect("bounded step reads"),
            StepReads::Package {
                message: BTreeSet::from([node("Tx")]),
                delivery: BTreeSet::from([node("Rx")]),
                effect: BTreeSet::new(),
                exact: true,
            }
        );
    });
}
