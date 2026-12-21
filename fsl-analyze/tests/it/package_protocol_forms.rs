// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-3215: protocol forms execute from their admitted handoff alone.

use crate::fill::CellStarts as _;
use std::collections::BTreeSet;
use std::path::Path;

use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc, StepKind};
use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Run, Workspace, HANDOFF,
};

pub(crate) fn package_without_sources(ws: &Workspace, path: &Path) -> Run {
    let document: Value =
        serde_json::from_slice(&std::fs::read(path).expect("source request")).expect("JSON");
    let (members, _) = package_selection(ws, &document["request"]);
    ws.write(
        "program.fsl",
        b"these bytes are deliberately not native FSL",
    );
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources before package execution");
    analyze(
        &ws.write(
            "package-only.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

fn request(ws: &Workspace, body: &str, protocol: &str, roles: &[&str]) -> std::path::PathBuf {
    let mut documents = crate::fill::documents();
    documents.start("s0", &[("c", 0)]);
    let roles = roles
        .iter()
        .map(|role| {
            (
                (*role).to_owned(),
                json!({"type": "model-binding", "selection": "test/fill"}),
            )
        })
        .collect::<serde_json::Map<_, _>>();
    request_over(
        ws,
        &crate::fill::unit_text(body),
        &crate::fill::document(),
        &documents.snapshots.into_values().collect::<Vec<_>>(),
        json!({"invocation": crate::analyze_cli_support::function_invocation(), "subject": {"protocol": {"protocol": protocol,
            "over": {"reference": {"population": "ix://test/fill/cells", "key": "c"}},
            "roles": roles}},
            "items": [{"claim": protocol, "kind": "temporal-satisfaction",
                "temporal": {"item_kind": "deadlock-freedom"}}]}),
    )
}

fn assert_parity(ws: &Workspace, path: &Path, expected: &str) -> Value {
    let source = analyze(path);
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    let package = package_without_sources(ws, path);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.item(0), source.item(0), "{}", package.document());
    if expected == "refuted" {
        assert_eq!(package.item(0)["replay"]["reproduced"], true);
    }
    package.item(0)
}

fn with_case_routes(
    case: &crate::protocol_system::Case,
    protocol: &str,
    inspect: impl FnOnce(
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &[fsl_package::TemporalClockSelection],
    ),
) {
    with_routes(&case.checked, || case.subject(protocol), protocol, inspect);
}

/// The source and package routes of `protocol` over `checked`, each given
/// its own subject by `subject`.
pub(crate) fn with_routes<'c>(
    checked: &'c fsl_package::CheckedPackage,
    subject: impl Fn() -> fsl_eval::model_subject::ProtocolSubject<'c>,
    protocol: &str,
    inspect: impl FnOnce(
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &fsl_eval::model_subject::ProtocolSubject<'_>,
        &[fsl_package::TemporalClockSelection],
    ),
) {
    let source = subject();
    let graph = checked.checker_record();
    let clocks = graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .flat_map(|(protocol, facts)| {
            (0..protocol.obligations().compensations().len())
                .map(move |index| facts.compensation_span(index))
        })
        .map(|span| {
            fsl_package::temporal_clock_selection(
                graph.source().clone(),
                span.expect("the checker keeps the span of each template"),
                fsl_package::ClockConfiguration::Timed { unit: "s".into() },
            )
        })
        .collect::<Vec<_>>();
    let emission = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&clocks),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("the checked protocol emits");
    let mut evidence = emission.evidence().clone();
    for (identity, document) in source.model.simulation.packages.iter() {
        evidence
            .insert_domain_package_document(
                identity.clone(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .expect("domain evidence");
    }
    let admitted = match filament_contract_model::read_checked_package_bounded(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence,
        fixture_bounds(),
        fixture_storage(),
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the actual emitted package admits: {other:?}"),
    };
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("equality witness");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("admitted supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        source.model.simulation.packages,
        source.model.simulation.limits.normalization,
        witness_bounds,
        &witness_storage,
    )
    .expect("package model input");
    let mut package = subject();
    package.model.simulation.input = input.input();
    package.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named(protocol)
            .expect("protocol selection")
            .expect("protocol"),
        &[],
    )
    .expect("package memory");
    assert!(package.model.simulation.source_package().is_none());
    inspect(&source, &package, &clocks);
}

pub(crate) fn copied_subject<'a>(
    route: &fsl_eval::model_subject::ProtocolSubject<'a>,
) -> fsl_eval::model_subject::ProtocolSubject<'a> {
    use fsl_replay_base::test_support::FixtureCheckedCopy;
    fsl_eval::model_subject::ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation: route.model.simulation.clone(),
            proof_bounds: route.model.proof_bounds.iter().map(FixtureCheckedCopy::fixture_copy).collect(),
        },
        protocol: route.protocol.clone(),
        over: route.over.clone(),
        roles: route.roles.clone(),
        capacities: route.capacities.clone(),
        memory: route.memory.clone(),
    }
}

fn with_graphs(
    body: &str,
    protocol: &str,
    inspect: impl FnOnce(
        &ProtocolSystem<'_, Sc>,
        &[crate::fill::Reached],
        &ProtocolSystem<'_, Sc>,
        &[crate::fill::Reached],
    ),
) {
    let case = crate::protocol_system::Case::new(body, &[0]);
    with_case_routes(&case, protocol, |source, package, _| {
        let source_root = crate::route::TestRoot::new();
        let mut source_exec = source_root.exec();
        let source_system = ProtocolSystem::new(
            ModelSystem::new(
                source.model.simulation.clone(),
                &mut source_exec,
            )
            .expect("source model"),
            source,
            Sc,
            &mut source_exec,
        )
        .expect("source protocol")
        .with_max_live_instances(2);
        let package_root = crate::route::TestRoot::new();
        let mut package_exec = package_root.exec();
        let package_system = ProtocolSystem::new_package(
            ModelSystem::new(
                package.model.simulation.clone(),
                &mut package_exec,
            )
            .expect("package model"),
            package,
            Sc,
            &mut package_exec,
        )
        .expect("package protocol")
        .with_max_live_instances(2);
        let source_states = crate::fill::reachable(&source_system);
        let package_states = crate::fill::reachable(&package_system);
        let canonical = |states: &[crate::fill::Reached]| {
            let mut rows = states
                .iter()
                .map(|state| {
                    let mut steps = state
                        .steps
                        .iter()
                        .map(|(step, next)| {
                            (
                                filament_canonical::to_vec(
                                    step,
                                    filament_canonical::Limits::new(u64::MAX),
                                )
                                .expect("transition identity"),
                                states[*next].key.as_bytes().to_vec(),
                            )
                        })
                        .collect::<Vec<_>>();
                    steps.sort();
                    (state.key.as_bytes().to_vec(), steps)
                })
                .collect::<Vec<_>>();
            rows.sort();
            rows
        };
        assert_eq!(canonical(&package_states), canonical(&source_states));
        for state in &source_states {
            let other = package_states
                .iter()
                .find(|other| other.key == state.key)
                .expect("matching package state");
            for (step, _) in &state.steps {
                assert_eq!(
                    source_system
                        .footprints(&state.state, &[step], &mut source_exec)
                        .expect("source footprint"),
                    package_system
                        .footprints(&other.state, &[step], &mut package_exec)
                        .expect("package footprint")
                );
                assert_eq!(
                    source_system.binders(&state.state).expect("source binders"),
                    package_system
                        .binders(&other.state)
                        .expect("package binders")
                );
            }
        }
        inspect(
            &source_system,
            &source_states,
            &package_system,
            &package_states,
        );
    });
}

#[test]
#[trace("TC-3215", "FR-1048-AC-2")]
fn effects_events_commits_and_fences_execute_across_loop_iterations() {
    let ws = Workspace::new("protocol-forms-effect-loop");
    let run = format!(
        "sequence Main {{ repeat Retry by w visible () max 2 while {{ true }}
         sequence Body {{ {} effect Applied of Main::Retry::Body::T as (applied: Boolean) {{ applied }};
         event Seen by w as (seen: Boolean) {{ applied and seen }};
         commit Committed by w as (committed: Boolean) {{ seen and committed }};
         fence Barrier ordering seq_cst; }} exhausted sequence End {{ }} }}",
        crate::fill::attempt("T", "touch", "TouchPre", "t", "true")
    );
    let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "false");
    with_graphs(&body, "P", |_, _, _, states| {
        let ordinals = states
            .iter()
            .flat_map(|state| &state.steps)
            .filter_map(|(step, _)| step.business_effect().map(|effect| effect.ordinal()))
            .collect::<BTreeSet<_>>();
        assert_eq!(ordinals, BTreeSet::from([0, 1]));
        for kind in [StepKind::Attempt, StepKind::Event, StepKind::Fence] {
            assert!(
                states
                    .iter()
                    .flat_map(|state| &state.steps)
                    .any(|(step, _)| step.kind() == kind),
                "missing {kind:?}"
            );
        }
    });
    let path = request(&ws, &body, "P", &["w"]);
    let item = assert_parity(&ws, &path, "refuted");
    let prefix = item["counterexample"]["prefix"].as_array().expect("prefix");
    assert_eq!(
        prefix
            .iter()
            .filter(|step| step["transition"]["node"] == "Main/Retry/Body/Applied")
            .count(),
        2,
        "the same static effect executes in both loop iterations"
    );
}

fn compensation_request(ws: &Workspace, body: &str) -> std::path::PathBuf {
    let path = request(ws, body, "Pay", &["w"]);
    let unit = crate::fill::unit_text_with(
        "profile t0 = \"filament.temporal.event-position.false-extension/v1\";\n\
         profile ti = \"filament.temporal.infinite-trace/v1\";\n",
        body,
    );
    ws.write("program.fsl", unit.as_bytes());
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    document["request"]["clocks"] = json!({"c": {
        "kind": "event_position", "sequence_authority": "compensation-events"
    }});
    ws.write("analyze.json", document.to_string().as_bytes());
    path
}

#[test]
#[trace("TC-3215", "FR-1048-AC-3")]
fn compensation_with_two_attempts_executes_from_the_handoff() {
    for expected in ["proved", "refuted"] {
        let ws = Workspace::new(&format!("protocol-forms-compensation-{expected}"));
        let mut body =
            crate::protocol_compensation::pay("true").replace("attempts 1 of", "attempts 2 of");
        if expected == "refuted" {
            body = body
                .replace(
                    crate::protocol_compensation::FAIL,
                    "event Fail by w as (failed: Boolean) { failed };",
                )
                .replace(
                    "finish Done as (d: Boolean) { d }",
                    "finish Done as (d: Boolean) { false }",
                );
        }
        let path = compensation_request(&ws, &body);
        let item = assert_parity(&ws, &path, expected);
        if expected == "refuted" {
            assert!(
                item["counterexample"]["prefix"]
                    .as_array()
                    .expect("counterexample prefix")
                    .iter()
                    .any(|step| matches!(
                        step["transition"]["step"].as_str(),
                        Some("cattempt" | "cfail" | "ctimeout" | "cexpire" | "cend")
                    )),
                "the reproduced counterexample traverses the compensation: {item}"
            );
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-3", "FR-1048-AC-4")]
fn nested_loop_proofs_keep_source_ordinals_after_templates_and_reverse_authored_branches() {
    let repeat = |name| {
        format!(
            "repeat {name} by w visible () invariant {{ true }} variant {{ 1 }}
        while {{ false }} sequence Body{name} {{ event Progress{name} by w
            as (progress{name}: Boolean) {{ true }}; }}"
        )
    };
    let extra = format!(
        "parallel Extra {{
        branch z sequence Z {{ choice Route by w visible () {{
            case z when {{ true }} sequence Zed {{ {} }}
            case a when {{ false }} sequence Alpha {{ check Unused using v {{ true }}; }}
        }} }}
        branch a sequence A {{ {} }}
    }} join all [z, a];",
        repeat("First"),
        repeat("Second")
    );
    let run = crate::protocol_compensation::pay_run(&extra)
        .replace("contracts [IncPre, IncPost]", "contracts []");
    let mut first_ordinals = Vec::new();
    for defaults in [false, true] {
        let (template, authored, profiles) = if defaults {
            (
                String::new(),
                "\ntemporal Safe using t0 over (k: M::Cell) clock \"model-steps\" on origin { always holds(true) }\n",
                "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
            )
        } else {
            (
                crate::protocol_compensation::refund(
                    "Main::Paid",
                    "touch",
                    2,
                    "false",
                    "never",
                    "true",
                ),
                "",
                "profile t0 = \"filament.temporal.event-position.false-extension/v1\";\n",
            )
        };
        let body = crate::fill::protocol("Pay", &template, &run, "true") + authored;
        let checked = crate::fill::package_with(profiles, &body);
        let protocol = checked.checked().protocol("Pay").expect("Pay");
        let repeats = ["First", "Second"].map(|name| {
            protocol
                .controls()
                .controls()
                .iter()
                .find(|control| control.name() == name)
                .expect("authored repeat")
        });
        assert!(repeats[0].node().index() < repeats[1].node().index());
        first_ordinals.push(repeats[0].node().index());
        let expected = repeats
            .iter()
            .flat_map(|repeat| {
                [
                    (
                        u64::try_from(repeat.node().index()).expect("ordinal"),
                        "loop-invariant",
                    ),
                    (
                        u64::try_from(repeat.node().index()).expect("ordinal"),
                        "loop-termination",
                    ),
                ]
            })
            .collect::<Vec<_>>();
        let ws = Workspace::new(&format!("package-nested-proof-ordinals-{defaults}"));
        let path = if defaults {
            request(&ws, &body, "Pay", &["w"])
        } else {
            compensation_request(&ws, &body)
        };
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        if defaults {
            document["request"]
                .as_object_mut()
                .expect("request")
                .remove("items");
        } else {
            document["request"]["items"] = Value::Array(
                repeats
                    .iter()
                    .flat_map(|repeat| {
                        ["loop-invariant", "loop-termination"].map(|kind| {
                            json!({
                                "claim": format!("Pay::{}", repeat.path().join("::")),
                                "kind": "temporal-satisfaction",
                                "temporal": {"item_kind": kind}
                            })
                        })
                    })
                    .collect(),
            );
        }
        ws.write("analyze.json", document.to_string().as_bytes());
        let source = analyze(&path);
        let result = source.document();
        if defaults {
            assert_eq!(result["items"][0]["claim_name"], "Safe", "{result}");
            assert_eq!(label(&result["items"][0]), "proved", "{result}");
        }
        let actual = result["items"]
            .as_array()
            .expect("items")
            .iter()
            .filter(|item| {
                item["request"]["temporal"]["item_kind"]
                    .as_str()
                    .is_some_and(|kind| kind.starts_with("loop-"))
            })
            .map(|item| {
                assert_eq!(label(item), "proved", "{item}");
                (
                    item["request"]["claim"]["occurrence"]["ordinal"]
                        .as_u64()
                        .expect("ordinal"),
                    item["request"]["temporal"]["item_kind"]
                        .as_str()
                        .expect("kind"),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(actual, expected, "{result}");
        let package = package_without_sources(&ws, &path);
        assert_eq!(package.exit, source.exit, "{}", package.document());
        assert_eq!(package.document()["items"], result["items"]);
    }
    assert!(
        first_ordinals[0] > first_ordinals[1],
        "leading compensation declarations contribute to explicit proof ordinals"
    );
}

#[test]
#[trace("TC-3215", "FR-1048-AC-4")]
fn same_named_loop_proofs_in_sibling_cases_keep_distinct_source_ordinals() {
    let repeat = || {
        "repeat Shared by w visible () invariant { true } variant { 1 }
        while { false } sequence Body { event Progress by w
            as (progress: Boolean) { true }; }"
    };
    let extra = format!(
        "parallel Extra {{
        branch z sequence Z {{ choice Route by w visible () {{
            case z when {{ true }} sequence Zed {{ {} }}
            case a when {{ false }} sequence Alpha {{ {} }}
        }} }}
        branch a sequence A {{ event Done by w as (done: Boolean) {{ true }}; }}
    }} join all [z, a];",
        repeat(),
        repeat()
    );
    let run = crate::protocol_compensation::pay_run(&extra)
        .replace("contracts [IncPre, IncPost]", "contracts []");
    let authored = "\ntemporal Safe using t0 over (k: M::Cell) clock \"model-steps\" on origin { always holds(true) }\n";
    let body = crate::fill::protocol("Pay", "", &run, "true") + authored;
    let checked = crate::fill::package_with(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
        &body,
    );
    let protocol = checked.checked().protocol("Pay").expect("Pay");
    let repeated_controls = protocol
        .controls()
        .controls()
        .iter()
        .filter(|control| control.name() == "Shared")
        .collect::<Vec<_>>();
    assert_eq!(
        repeated_controls.len(),
        2,
        "both case-local repeats are present"
    );
    let mut expected = repeated_controls
        .iter()
        .flat_map(|control| {
            let ordinal = u64::try_from(control.node().index()).expect("ordinal");
            [ordinal, ordinal]
        })
        .collect::<Vec<_>>();
    expected.sort_unstable();

    let ws = Workspace::new("package-same-name-sibling-case-loop-ordinals");
    let path = request(&ws, &body, "Pay", &["w"]);
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    document["request"]
        .as_object_mut()
        .expect("request")
        .remove("items");
    ws.write("analyze.json", document.to_string().as_bytes());
    let source = analyze(&path);
    let result = source.document();
    let actual = result["items"]
        .as_array()
        .expect("items")
        .iter()
        .filter(|item| {
            item["request"]["temporal"]["item_kind"]
                .as_str()
                .is_some_and(|kind| kind.starts_with("loop-"))
        })
        .map(|item| {
            item["request"]["claim"]["occurrence"]["ordinal"]
                .as_u64()
                .expect("ordinal")
        })
        .collect::<Vec<_>>();
    assert_eq!(
        actual, expected,
        "case-local ordinals must not join by path"
    );
    let package = package_without_sources(&ws, &path);
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.document()["items"], result["items"]);
}

#[test]
#[trace("TC-3215", "FR-1048-AC-3")]
#[trace("FR-217-AC-12")]
fn compensation_graphs_preserve_attempt_facts_and_all_instance_summaries() {
    let mut attempt_outcomes = BTreeSet::new();
    let mut aggregate_facts = BTreeSet::new();
    let mut summaries = BTreeSet::new();
    let mut failed_then_successful = false;
    let mut closed_without_fact = false;
    let bodies = [
        crate::protocol_compensation::pay("true"),
        crate::protocol_compensation::pay("false").replace(
            "retry (e: M::Attempt, l: M::Attempt) { false }",
            "retry (e: M::Attempt, l: M::Attempt) { true }",
        ),
        crate::protocol_outcomes::partial_recovery_unit(),
    ];
    for body in bodies {
        let body = body.replace("attempts 1 of", "attempts 2 of");
        with_graphs(&body, "Pay", |_, _, system, states| {
            for state in states {
                for (step, _) in &state.steps {
                    if let Some(outcome) = step.compensation_outcome() {
                        attempt_outcomes.insert(outcome.to_owned());
                    }
                }
                let key = crate::protocol_compensation::key_json(system, state);
                let entries = crate::protocol_compensation::entries(&key, "control");
                let registrations = entries
                    .iter()
                    .filter(|(identity, _)| identity["type"] == "registration")
                    .map(|(_, value)| value)
                    .collect::<Vec<_>>();
                for registration in &registrations {
                    let attempts = registration["attempts"]
                        .as_array()
                        .expect("attempt records");
                    assert!(
                        attempts.len() <= 2,
                        "third attempt admitted: {registration}"
                    );
                    if let Some(fact) = registration["recovery"].as_str() {
                        aggregate_facts.insert(fact.to_owned());
                    }
                    failed_then_successful |= attempts
                        .iter()
                        .any(|attempt| attempt["outcome"] == "failed")
                        && attempts.iter().any(|attempt| {
                            attempt["outcome"] == "successful" && attempt["retry_of"] == "1"
                        });
                }
                closed_without_fact |= state
                    .steps
                    .iter()
                    .any(|(step, _)| step.kind() == StepKind::Finish)
                    && !registrations.is_empty()
                    && registrations.iter().all(|registration| {
                        registration.get("recovery").is_none()
                            && registration["attempts"]
                                .as_array()
                                .expect("attempts")
                                .is_empty()
                    });
                for (identity, value) in &entries {
                    if identity["type"] == "protocol-instance" {
                        if let Some(summary) = value["recovery_summary"].as_str() {
                            for (step, _) in &state.steps {
                                if step.kind() == StepKind::Finish {
                                    assert_eq!(step.finished_recovery_summary(), Some(summary));
                                    let transition =
                                        fsl_replay::shared_wire::protocol_transition_wire(step)
                                            .expect("a finish has a transition identity");
                                    assert!(transition.get("recovery_summary").is_none());
                                }
                            }
                            summaries.insert(summary.to_owned());
                        }
                    }
                }
            }
        });
    }
    assert_eq!(
        attempt_outcomes,
        BTreeSet::from([
            "failed".to_owned(),
            "successful".to_owned(),
            "timed-out".to_owned(),
        ])
    );
    assert_eq!(
        aggregate_facts,
        BTreeSet::from([
            "pending".to_owned(),
            "successful".to_owned(),
            "failed".to_owned(),
            "timed-out".to_owned(),
        ])
    );
    assert_eq!(
        summaries,
        BTreeSet::from([
            "partially-recovered".to_owned(),
            "recovered".to_owned(),
            "unrecovered".to_owned(),
            "untriggered".to_owned(),
            "pending".to_owned(),
        ])
    );
    assert!(
        failed_then_successful,
        "a successful retry retains its failed predecessor"
    );
    assert!(
        closed_without_fact,
        "an untriggered registration closes without an aggregate fact"
    );
}

#[test]
#[trace("TC-3215", "FR-1048-AC-3")]
fn a_compensation_replay_fault_fails_only_its_item_beside_a_normal_sibling() {
    use filament_semantic_value::catalog::InternalFault;
    use fsl_analyze::model_check::{check_protocol, ProtocolCheckRequest};
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::{
        settle_protocol_check, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
        ReplayRefusal, ResultLabel,
    };

    let body = crate::protocol_compensation::pay("true")
        .replace("attempts 1 of", "attempts 2 of")
        .replace(
            "finish Done as (d: Boolean) { d }",
            "finish Done as (d: Boolean) { false }",
        )
        + &crate::fill::protocol("Safe", "", "sequence Main { }", "true");
    let case = crate::protocol_system::Case::new(&body, &[0]);
    with_case_routes(&case, "Pay", |source, package, clocks| {
        let mut expected = None;
        for route in [source, package] {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = crate::route::TestRoot::new();
            let mut exec = root.exec();
            let limits = ModelCheckLimits::default();
            let check = |subject: fsl_eval::model_subject::ProtocolSubject<'_>| {
                let temporal_clock_selections =
                    if subject.model.simulation.source_package().is_some() {
                        clocks
                    } else {
                        &[]
                    };
                check_protocol(
                    ProtocolCheckRequest {
                        workers: 1,
                        temporal_clock_selections,
                        subject,
                        item: ModelCheckItem::DeadlockFreedom,
                        constraint: None,
                        max_depth: None,
                        fingerprint: None,
                        spill_memory_ceiling_bytes: None,
                        max_store_buffer: None,
                        max_messages: None,
                        max_live_instances: None,
                        limits,
                        ignore_memory_constraints: false,
                    },
                    &mut root.exec(),
                )
                .expect("the admitted item executes")
            };
            let outcome = check(copied_subject(route));
            let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
                panic!("the false finish produces a real compensation witness: {outcome:?}");
            };
            assert!(counterexample
                .prefix
                .iter()
                .any(|step| step.transition.business_effect().is_some()));
            let certificate = fsl_analyze::model_check::protocol_certificate_request(
                copied_subject(route),
                &exec,
                if route.model.simulation.source_package().is_some() {
                    clocks
                } else {
                    &[]
                },
                ModelCheckItem::DeadlockFreedom,
                None,
                None,
                None,
                None,
            )
            .expect("the bounded certificate request does not stop")
            .expect("the protocol item names its package");
            let failed = settle_protocol_check(
                outcome,
                fsl_replay::ProtocolSettlementRequest {
                    limits: &limits,
                    certificate: &certificate,
                    clocks: fsl_replay::SettlementClockSelection::Configured(
                        certificate.temporal_clock_selections.to_vec(),
                    ),
                    replay: Err(ReplayRefusal::Fault(InternalFault::new(
                        "test",
                        "compensation-replay-port",
                    ))),
                },
                &mut output_admission,
                &mut exec,
            )
            .expect("the fixture native construction succeeds");
            assert_eq!(failed.label(), ResultLabel::Failed);

            let mut sibling = copied_subject(route);
            sibling.protocol = "Safe".to_owned();
            let safe = check(copied_subject(&sibling));
            assert!(matches!(safe, ModelCheckOutcome::Holds { .. }));
            let sibling_certificate = fsl_analyze::model_check::protocol_certificate_request(
                sibling,
                &exec,
                certificate.temporal_clock_selections,
                ModelCheckItem::DeadlockFreedom,
                None,
                None,
                None,
                None,
            )
            .expect("bounded sibling certificate request")
            .expect("the sibling names its package");
            let normal = settle_protocol_check(
                safe,
                fsl_replay::ProtocolSettlementRequest {
                    limits: &limits,
                    certificate: &sibling_certificate,
                    clocks: fsl_replay::SettlementClockSelection::Configured(
                        sibling_certificate.temporal_clock_selections.to_vec(),
                    ),
                    replay: Err(ReplayRefusal::Fault(InternalFault::new(
                        "test",
                        "proof-replay-not-demanded",
                    ))),
                },
                &mut output_admission,
                &mut exec,
            )
            .expect("the fixture native construction succeeds");
            assert_eq!(normal.label(), ResultLabel::Proved);
            let backend_name = fsl_analyze::model_check::manifest::BACKEND_ID;
            output_admission
                .admit_projected_nodes(2)
                .expect("the paired request admits both backend identity holders");
            let backend = BackendId::new(backend_name);
            let mut records = [
                fsl_replay::model_terminal(failed, RequestIndex::new(0), backend.clone())
                    .expect("failed item"),
                fsl_replay::model_terminal(normal, RequestIndex::new(1), backend)
                    .expect("normal sibling"),
            ];
            let document =
                fsl_analyze::analyze::analyze_document(&mut records, &[], &exec, &mut output_admission)
                    .expect("both items remain in the document");
            let wire: serde_json::Value = serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&document)
                    .expect("edge writer emits document JSON"),
            )
            .expect("document JSON");
            assert_eq!(wire["items"][0]["result"], "failed", "{wire}");
            assert_eq!(wire["items"][1]["result"], "proved", "{wire}");
            if let Some(expected) = &expected {
                assert_eq!(&wire, expected);
            } else {
                expected = Some(wire);
            }
        }
    });
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn scope_and_until_lifetimes_execute_from_the_handoff() {
    for lifetime in ["workflow", "scope", "until(r.v = 1)"] {
        let ws = Workspace::new(&format!("protocol-forms-lifetime-{lifetime}"));
        let run = "sequence Main { attempt Work by r on M::Cell::touch contracts [TouchPre]
                   as (worked: Boolean) { true }; }";
        let body = crate::protocol_roles::unit(
            crate::protocol_roles::ORIGIN,
            &crate::protocol_roles::role(2, lifetime),
            "",
            run,
        );
        let path = request(&ws, &body, "R", &["w"]);
        assert_parity(&ws, &path, "proved");
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn scoped_role_retirement_and_actor_identities_match_at_each_control_boundary() {
    let work = "event Work by r as (worked: Boolean) { worked };";
    for run in [
        format!("sequence Main {{ {work} }}"),
        format!("sequence Main {{ repeat Twice by w visible () max 2 while {{ true }}
            sequence Body {{ {work} }} exhausted sequence Done {{ }} }}"),
        format!("parallel Main {{ branch worker sequence Body {{ {work} }}
            branch idle sequence Other {{ check OK using v {{ true }}; }} }} join all [worker, idle];"),
    ] {
        let body = crate::protocol_roles::unit(crate::protocol_roles::ORIGIN,
            &crate::protocol_roles::role(1, "scope"), "", &run);
        with_graphs(&body, "R", |_, _, system, states| {
            assert!(states.iter().any(|state| crate::protocol_roles::statuses(system, state)
                .values().any(|status| status == "retired")), "scope must retire before finish");
            let actors = states.iter().flat_map(|state| &state.steps)
                .filter(|(step, _)| step.kind() == StepKind::Event)
                .map(|(step, _)| step.actor().expect("the role's event has an actor"))
                .collect::<Vec<_>>();
            assert!(!actors.is_empty());
            assert!(actors.iter().all(|actor| actor.role == "r" && actor.object.object().as_str() == "c"));
            assert!(states.iter().flat_map(|state| &state.steps)
                .all(|(step, _)| step.kind() != StepKind::Retire), "scope retirement is part of the ending step");
        });
    }
    let body = crate::protocol_roles::unit(
        crate::protocol_roles::ORIGIN,
        &crate::protocol_roles::role(1, "until(r.v >= 1)"),
        "",
        "sequence Main { attempt Work by r on M::Cell::inc contracts [IncPre, IncPost]
         as (worked: Boolean) { true }; }",
    );
    with_graphs(&body, "R", |_, _, system, states| {
        assert!(states
            .iter()
            .flat_map(|state| &state.steps)
            .any(|(step, _)| step.kind() == StepKind::Retire));
        for state in states {
            if crate::protocol_roles::statuses(system, state)
                .get("c")
                .is_some_and(|status| status == "retired")
            {
                assert!(
                    state
                        .steps
                        .iter()
                        .all(|(step, _)| step.kind() != StepKind::Spawn),
                    "the retired object cannot be spawned again"
                );
            }
        }
    });
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn on_each_instance_bounds_preserve_counts_and_one_obligation_identity() {
    let body = crate::protocol_roles::unit(
        crate::protocol_roles::EACH,
        "",
        "",
        "sequence Main { attempt Work by w on M::Cell::touch contracts [TouchPre]
         as (worked: Boolean) { true }; }",
    );
    let mut identity = None;
    let mut reached = Vec::new();
    for maximum in [1, 2] {
        let ws = Workspace::new(&format!("package-on-each-bound-{maximum}"));
        let path = request(&ws, &body, "R", &["w"]);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        document["request"]["items"] = json!([{"claim": "R", "kind": "temporal-satisfaction", "temporal": {
            "item_kind": "deadlock-freedom",
            "limits": {"max_live_instances": maximum}
        }}]);
        ws.write("analyze.json", document.to_string().as_bytes());
        let item = assert_parity(&ws, &path, "inconclusive");
        assert_eq!(
            item["record"]["cause"]["kind"], "instance-bound-reached",
            "{item}"
        );
        assert_eq!(
            item["record"]["cause"]["bound"], "max_live_instances",
            "{item}"
        );
        assert_eq!(item["record"]["cause"]["value"], maximum, "{item}");
        let mut obligation = item["request"].clone();
        assert!(
            !obligation["claim"].is_null(),
            "the request names its obligation: {item}"
        );
        obligation["temporal"]
            .as_object_mut()
            .expect("temporal request")
            .remove("limits");
        if let Some(expected) = &identity {
            assert_eq!(
                &obligation, expected,
                "a method bound is outside the obligation identity"
            );
        } else {
            identity = Some(obligation);
        }
        let states = item["record"]["cause"]["states"]
            .as_u64()
            .expect("reached states");
        assert!(states > 0);
        reached.push(states);
    }
    assert_ne!(
        reached[0], reached[1],
        "different live bounds change the reachable state count"
    );
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn unenumerable_activation_records_preserve_the_source_refusal() {
    use fsl_eval::simulation::protocol::{ProtocolRefusal, Unsupported};

    for (record_type, enumerable) in [
        ("Integer", false),
        ("Option<Integer>", false),
        ("Text[0, 8; nfc]", true),
    ] {
        let body = crate::protocol_roles::unit(
            &format!("on each (trigger: {record_type}) when (true)"),
            "",
            "",
            "sequence Main { event Work by w as (worked: Boolean) { worked }; }",
        );
        let case = crate::protocol_system::Case::new(&body, &[0]);
        with_case_routes(&case, "R", |source, package, _| {
            let source_root = crate::route::TestRoot::new();
            let mut source_exec = source_root.exec();
            let source = ProtocolSystem::new(
                ModelSystem::new(
                    source.model.simulation.clone(),
                    &mut source_exec,
                )
                .expect("source model"),
                source,
                Sc,
                &mut source_exec,
            );
            let package_root = crate::route::TestRoot::new();
            let mut package_exec = package_root.exec();
            let package = ProtocolSystem::new_package(
                ModelSystem::new(
                    package.model.simulation.clone(),
                    &mut package_exec,
                )
                .expect("package model"),
                package,
                Sc,
                &mut package_exec,
            );
            if enumerable {
                source.expect("the admitted source trigger is enumerable");
                package.expect("the admitted package trigger is enumerable");
                return;
            }
            let source = source.err().expect("the source trigger is unenumerable");
            let package = package.err().expect("the package trigger is unenumerable");
            assert_eq!(
                source,
                ProtocolRefusal::Unsupported(Unsupported::UnenumerableRecord)
            );
            assert_eq!(package, source);
        });
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-5")]
fn an_undefined_until_predicate_refutes_each_selected_protocol_item_at_its_locus() {
    use fsl_analyze::model_check::{check_protocol, ProtocolCheckRequest};
    use fsl_replay::{
        CounterexampleKind, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, UndefinedLocus,
    };

    let run = "sequence Main { repeat Retry by w visible () invariant { true }
        variant { 1 } while { true } sequence Body {
        attempt Work by r on M::Cell::touch contracts [TouchPre] as (worked: Boolean) { true };
        } }";
    let body = crate::protocol_roles::unit(
        crate::protocol_roles::ORIGIN,
        &crate::protocol_roles::role(1, "until(q(0) = 0)"),
        "",
        run,
    );
    let case = crate::protocol_system::Case::with_kernel_remainder(&body, &[0]);
    let repeat = case
        .checked
        .checked()
        .protocol("R")
        .expect("R")
        .controls()
        .controls()
        .iter()
        .find(|control| control.name() == "Retry")
        .expect("Retry")
        .node();
    with_case_routes(&case, "R", |source, package, _| {
        for item in [
            ModelCheckItem::DeadlockFreedom,
            ModelCheckItem::LoopInvariant { repeat },
            ModelCheckItem::LoopTermination { repeat },
        ] {
            let mut expected = None;
            for route in [source, package] {
                let subject = copied_subject(route);
                let outcome = check_protocol(
                    ProtocolCheckRequest {
                        workers: 1,
                        temporal_clock_selections: &[],
                        subject,
                        item,
                        constraint: None,
                        max_depth: None,
                        fingerprint: None,
                        spill_memory_ceiling_bytes: None,
                        max_store_buffer: None,
                        max_messages: None,
                        max_live_instances: Some(2),
                        limits: ModelCheckLimits::default(),
                        ignore_memory_constraints: false,
                    },
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("the protocol check runs");
                let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
                    panic!("an undefined lifetime predicate must refute: {outcome:?}");
                };
                let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind
                else {
                    panic!("the cause retains undefined evaluation: {counterexample:?}");
                };
                assert!(
                    matches!(&undefined.site.locus, UndefinedLocus::Protocol(node) if node == "r"),
                    "the undefined lifetime names its role predicate: {undefined:?}"
                );
                if let Some(expected) = &expected {
                    match (&outcome, expected) {
                        (ModelCheckOutcome::Violated { counterexample: actual, .. }, ModelCheckOutcome::Violated { counterexample: expected, .. }) => {
                            assert_eq!(actual.initial_state, expected.initial_state);
                            assert_eq!(actual.over_binding, expected.over_binding);
                            assert_eq!(actual.kind, expected.kind);
                            assert_eq!(actual.prefix.len(), expected.prefix.len());
                            assert_eq!(actual.lasso, expected.lasso);
                        }
                        _ => panic!("both routes must return violated outcomes: {outcome:?} vs {expected:?}"),
                    }
                } else {
                    expected = Some(outcome);
                }
            }
        }
    });
}

#[test]
#[trace("TC-3215", "FR-1048-AC-6")]
fn symbolic_capacity_binding_survives_overwritten_source_and_deleted_handoff_sources() {
    for (capacity, expected) in [(1, "refuted"), (2, "proved")] {
        let ws = Workspace::new(&format!("protocol-forms-capacity-{capacity}"));
        let members = "channel Order from w to w carries Boolean ordering unordered
                       delivery exactly-once-premise capacity symbolic(Bound) overflow block;";
        let run = "sequence Main {
            send First via Order as (txone: Boolean) { txone };
            send Second via Order as (txtwo: Boolean) { txtwo };
            receive GotFirst via Order of First as (gotfirst: Boolean) { gotfirst };
            receive GotSecond via Order of Second as (gotsecond: Boolean) { gotsecond };
        }";
        let body = crate::fill::protocol("P", members, run, "true");
        let path = request(&ws, &body, "P", &["w"]);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        document["request"]["subject"]["protocol"]["capacities"] =
            json!({"Bound": capacity.to_string()});
        ws.write("analyze.json", document.to_string().as_bytes());
        let item = assert_parity(&ws, &path, expected);
        assert_eq!(
            item["request"]["temporal"]["subject"]["protocol"]["capacities"]["Bound"],
            capacity.to_string(),
            "the obligation retains the capacity binding: {item}"
        );
        if capacity == 1 {
            assert_eq!(
                item["counterexample"]["blocked"][0]["cause"]["type"],
                "full-queue"
            );
            assert_eq!(
                item["counterexample"]["blocked"][0]["cause"]["channel"],
                "P::Order"
            );
        }
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-6")]
fn malformed_capacity_text_refuses_the_same_item_before_exploration() {
    for value in ["01", "-1", "+1", "1.0", "x", ""] {
        let ws = Workspace::new("package-malformed-capacity");
        let body = crate::fill::protocol(
            "P",
            "channel Order from w to w carries Boolean ordering unordered
             delivery exactly-once-premise capacity symbolic(Bound) overflow block;",
            "sequence Main { send First via Order as (txone: Boolean) { txone }; }",
            "true",
        );
        let path = request(&ws, &body, "P", &["w"]);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        document["request"]["subject"]["protocol"]["capacities"] = json!({"Bound": value});
        ws.write("analyze.json", document.to_string().as_bytes());
        let source = analyze(&path);
        let package = package_without_sources(&ws, &path);
        assert_eq!(package.exit, source.exit);
        assert_eq!(package.document()["items"], source.document()["items"]);
        let item = package.item(0);
        assert_eq!(item["category"], "refusal", "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "invalid-value",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["detail"]["capacity"], "Bound",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["detail"]["value"], value,
            "{item}"
        );
        assert!(item.get("exploration").is_none(), "{item}");
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-7")]
fn quorum_two_cancels_or_continues_the_outstanding_third_branch() {
    for (outstanding, expected) in [("cancel", "proved"), ("continue", "refuted")] {
        let ws = Workspace::new(&format!("protocol-forms-quorum-{outstanding}"));
        let run = format!(
            "parallel Both {{ branch a {} branch b {} branch blocked {} }}
             join quorum(2) [a, b, blocked] outstanding {outstanding};",
            crate::fill::attempt("A", "touch", "TouchPre", "a", "true"),
            crate::fill::attempt("B", "touch", "TouchPre", "b", "true"),
            crate::fill::attempt("Blocked", "setTwo", "TwoPre, TwoPost", "blocked", "true")
        );
        let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "true");
        let path = request(&ws, &body, "P", &["w"]);
        assert_parity(&ws, &path, expected);
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-7")]
fn quorum_joins_at_the_second_distinct_completion_and_applies_its_outstanding_rule() {
    use fsl_eval::simulation::protocol::{ProtocolThreadDisposition, ThreadPath};
    for outstanding in ["cancel", "continue"] {
        let run = format!(
            "parallel Main {{ branch a {} branch b {} branch c {} }}
            join quorum(2) [a, b, c] outstanding {outstanding};",
            crate::fill::attempt("A", "touch", "TouchPre", "a", "true"),
            crate::fill::attempt("B", "touch", "TouchPre", "b", "true"),
            crate::fill::attempt("C", "touch", "TouchPre", "c", "true")
        );
        let body = crate::fill::contracts("false") + &crate::fill::protocol("P", "", &run, "true");
        with_graphs(&body, "P", |_, _, system, states| {
            let mut second_completion = false;
            for state in states {
                let threads = system.threads(&state.state).expect("threads");
                let completed = threads
                    .iter()
                    .filter(|thread| {
                        thread.path != ThreadPath::root(0)
                            && thread.disposition == ProtocolThreadDisposition::Completed
                    })
                    .count();
                if completed < 2 {
                    assert!(state
                        .steps
                        .iter()
                        .all(|(step, _)| step.kind() != StepKind::Join));
                }
                for (_, next) in state
                    .steps
                    .iter()
                    .filter(|(step, _)| step.kind() == StepKind::Join)
                {
                    assert!(completed >= 2);
                    if completed != 2 {
                        continue;
                    }
                    second_completion = true;
                    let threads = system
                        .threads(&states[*next].state)
                        .expect("joined threads");
                    let live_children = threads
                        .iter()
                        .filter(|thread| {
                            thread.path != ThreadPath::root(0)
                                && thread.disposition == ProtocolThreadDisposition::Running
                        })
                        .count();
                    let can_attempt = states[*next]
                        .steps
                        .iter()
                        .any(|(step, _)| step.kind() == StepKind::Attempt);
                    if outstanding == "cancel" {
                        assert_eq!(live_children, 0);
                        assert!(!can_attempt, "a cancelled branch cannot take another step");
                    } else {
                        assert_eq!(live_children, 1);
                        assert!(
                            can_attempt,
                            "the outstanding branch still takes its attempt"
                        );
                    }
                }
            }
            assert!(
                second_completion,
                "the join is reachable at exactly the second completion"
            );
        });
    }
}

#[test]
#[trace("TC-3215", "FR-1048-AC-7")]
fn predicate_join_executes_from_the_original_package_function() {
    let ws = Workspace::new("package-predicate-boundary");
    let run = format!(
        "parallel Main {{ branch a {} branch b {} }}
        join predicate(enough) [a, b] outstanding cancel;",
        crate::fill::attempt("A", "touch", "TouchPre", "a", "true"),
        crate::fill::attempt("B", "touch", "TouchPre", "b", "true")
    );
    let body = crate::fill::contracts("false")
        + "function enough using v(a: Boolean, b: Boolean): Boolean pure { a or b }\n"
        + &crate::fill::protocol("P", "", &run, "true");
    let path = request(&ws, &body, "P", &["w"]);
    assert_parity(&ws, &path, "proved");
}

/// FR-1051-AC-20, FSpec FR-430 "Scheduler constraints" (ADR-027 PA-3): the
/// fairness set of a protocol with a compensation template holds one
/// `scheduler` member for the template on both routes, and the two routes
/// build the same set. The package route once built none for the template.
#[test]
#[trace("FR-1051-AC-20")]
fn both_routes_carry_the_scheduler_member_of_a_compensation_template() {
    use fsl_eval::simulation::protocol::{FairnessOrigin, ProtocolTarget};
    let body = crate::protocol_compensation::pay("true");
    let case = crate::protocol_system::Case::new(&body, &[0]);
    with_case_routes(&case, "Pay", |source, package, _| {
        let source_root = crate::route::TestRoot::new();
        let mut source_exec = source_root.exec();
        let from_source = ProtocolSystem::new(
            ModelSystem::new(
                source.model.simulation.clone(),
                &mut source_exec,
            )
            .expect("source model"),
            source,
            Sc,
            &mut source_exec,
        )
        .expect("source protocol")
        .fairness_set(&[])
        .expect("the source set builds");
        let package_root = crate::route::TestRoot::new();
        let mut package_exec = package_root.exec();
        let from_package = ProtocolSystem::new_package(
            ModelSystem::new(
                package.model.simulation.clone(),
                &mut package_exec,
            )
            .expect("package model"),
            package,
            Sc,
            &mut package_exec,
        )
        .expect("package protocol")
        .fairness_set(&[])
        .expect("the package set builds");
        let templates = |set: &[fsl_eval::simulation::protocol::ProtocolFairness]| {
            set.iter()
                .filter(|member| {
                    member.origin() == FairnessOrigin::Scheduler
                        && matches!(member.target(), ProtocolTarget::CompensationTemplate { .. })
                })
                .map(|member| member.target().clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            templates(&from_source),
            [ProtocolTarget::CompensationTemplate {
                template: "Pay::Refund".to_owned()
            }]
        );
        assert_eq!(from_package, from_source);
    });
}

/// Authored protocol targets resolve to the same fairness set on both routes.
#[test]
#[trace("FR-212-AC-3")]
fn the_package_route_resolves_an_authored_protocol_target_as_source_does() {
    let (body, target) =
        crate::scheduler_fairness::chatter_without_clause_and_its_authored_target();
    let case = crate::protocol_system::Case::new(&body, &[0]);
    with_case_routes(&case, "Chatter", |source, package, _| {
        let source_root = crate::route::TestRoot::new();
        let mut source_exec = source_root.exec();
        let source_system = ProtocolSystem::new(
            ModelSystem::new(
                source.model.simulation.clone(),
                &mut source_exec,
            )
            .expect("source model"),
            source,
            Sc,
            &mut source_exec,
        )
        .expect("source protocol");
        let from_source = source_system
            .fairness_set_with_targets(&[], std::slice::from_ref(&target))
            .expect("the source route resolves the target");
        assert!(from_source.iter().any(|member| matches!(
            member.target(),
            fsl_eval::simulation::protocol::ProtocolTarget::Branch { branch, .. } if branch == "s"
        )));
        let package_root = crate::route::TestRoot::new();
        let mut package_exec = package_root.exec();
        let package_system = ProtocolSystem::new_package(
            ModelSystem::new(
                package.model.simulation.clone(),
                &mut package_exec,
            )
            .expect("package model"),
            package,
            Sc,
            &mut package_exec,
        )
        .expect("package protocol");
        let from_package = package_system
            .fairness_set_with_targets(&[], std::slice::from_ref(&target))
            .expect("the package route resolves the target");
        assert_eq!(from_package, from_source);
    });
}

/// FR-1051-AC-20, FR-1051-AC-21: the closure checker admits a protocol's
/// symbolic capacities by one rule on both routes. A subject that leaves a
/// capacity its channel names unbound is refused by the source route and by
/// the package route with the same refusal; a subject that binds it is not
/// refused by either, and the two routes agree.
#[test]
#[trace("FR-1051-AC-20", "FR-1051-AC-21")]
fn the_closure_checker_admits_capacities_by_one_rule_on_both_routes() {
    use fsl_eval::simulation::protocol::{CapacityRefusal, ProtocolRefusal};
    use fsl_replay::{
        check_protocol_closure, ClosureCertificate, ModelCheckItem, ModelCheckLimits,
    };

    let members = "channel Order from w to w carries Boolean ordering unordered
                   delivery exactly-once-premise capacity symbolic(Bound) overflow block;";
    let run = "sequence Main {
        send First via Order as (txone: Boolean) { txone };
        receive GotFirst via Order of First as (gotfirst: Boolean) { gotfirst };
    }";
    let body = crate::fill::protocol("P", members, run, "true");
    let outcomes = |bindings: &[(&str, u64)]| {
        let case = crate::protocol_system::Case::new(&body, &[0]).bound(bindings);
        let mut seen = Vec::new();
        with_case_routes(&case, "P", |source, package, clocks| {
            for route in [source, package] {
                let root = crate::route::TestRoot::new();
                let mut exec = root.exec();
                let request = fsl_analyze::model_check::protocol_certificate_request(
                    copied_subject(route),
                    &exec,
                    if route.model.simulation.source_package().is_some() {
                        clocks
                    } else {
                        &[]
                    },
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the bounded certificate request does not stop")
                .expect("the protocol item names its package");
                let result = check_protocol_closure(
                    &request,
                    &ClosureCertificate { states: Vec::new() },
                    &ModelCheckLimits::default(),
                    &mut exec,
                );
                seen.push(match result {
                    Err(fsl_replay::ClosureRefusal::Protocol(ProtocolRefusal::Capacity(
                        CapacityRefusal::Missing { name },
                    ))) => format!("missing:{name}"),
                    Ok(check) => format!("accepted:{check:?}"),
                    Err(other) => format!("other:{other:?}"),
                });
            }
        });
        seen
    };
    // Outside the rule: both routes refuse the unbound capacity by name.
    assert_eq!(
        outcomes(&[]),
        ["missing:Bound", "missing:Bound"],
        "both routes refuse the unbound capacity with the same refusal"
    );
    // Inside the rule: both routes admit the honest binding, and agree.
    let bound = outcomes(&[("Bound", 2)]);
    assert!(
        bound.iter().all(|seen| seen.starts_with("accepted:")),
        "an honest binding is admitted on both routes: {bound:?}"
    );
    assert_eq!(bound[1], bound[0], "the two routes agree");
}

#[test]
#[trace("FR-1048-AC-7")]
fn a_package_predicate_join_refutation_retains_deciding_evidence_and_reproduced_replay() {
    let ws = Workspace::new("package-predicate-refutation");
    let run = format!(
        "parallel Main {{ branch a {} branch b {} }}
         join predicate(both) [a, b] outstanding continue;",
        crate::fill::attempt("A", "touch", "TouchPre", "a", "true"),
        crate::fill::attempt("Blocked", "setTwo", "TwoPre, TwoPost", "b", "true")
    );
    let body = crate::fill::contracts("false")
        + "function both using v(a: Boolean, b: Boolean): Boolean pure { a and b }\n"
        + &crate::fill::protocol("P", "", &run, "true");
    let path = request(&ws, &body, "P", &["w"]);
    let item = assert_parity(&ws, &path, "refuted");
    assert_eq!(item["replay"]["reproduced"], true);
    let prefix = item["counterexample"]["prefix"]
        .as_array()
        .expect("deciding prefix");
    assert!(
        prefix
            .iter()
            .any(|step| step["transition"]["step"] == "attempt"),
        "a real branch completes before the predicate remains false: {item}"
    );
    assert!(
        !item["counterexample"]["blocked"]
            .as_array()
            .expect("blocked evidence")
            .is_empty(),
        "the deadlock has deciding blocked evidence: {item}"
    );
}
