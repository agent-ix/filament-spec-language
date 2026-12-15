// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-383-AC-8: S4 emits and reads back compensation templates.

use super::child_composite::fixture;
use super::*;
use filament_semantic_value::checking::CheckMode;
use fsl_semantics::check::SemanticCheckRefusal;

fn emitted_compensation_unit() -> (Emission, Value, Read) {
    emitted_unit("", "true", "false").expect("unit checks")
}

/// The unit with `declarations` before `Flow`, whose `Partial` template's
/// trigger guard is `guard` and retry relation is `retry`.
pub(super) fn unit_text(declarations: &str, guard: &str, retry: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = {package:?};\n\
         {declarations}\n\
         protocol Flow using p over (input: M::Ledger) on origin {{\n\
         role R on M::Ledger;\n\
         compensate Full for Main::Applied as (fwd: M::Money) by R \
           on M::Ledger::pay using t clock \"c\" {{\n\
           capture saved: M::Money = fwd;\n\
           activate first (trigA: M::Money) when {{ trigA = saved }} {{\n\
             capture activatedA: M::Money = trigA;\n\
           }}\n\
           within [0, 10]; attempts 1 of M::Money;\n\
           retry (earlyA: M::Money, lateA: M::Money) {{ false }};\n\
           commit Main::Finalized; recover (recA: M::Money) {{ recA = saved }};\n\
         }}\n\
         compensate Partial for Main::Applied as (partial: M::Money) by R \
           on M::Ledger::pay using t clock \"c\" {{\n\
           activate first (trigB: M::Money) when {{ {guard} }} {{ }}\n\
           within [0, 10]; attempts 1 of M::Money;\n\
           retry (earlyB: M::Money, lateB: M::Money) {{ {retry} }};\n\
           commit never; recover (recB: M::Money) {{ true }};\n\
         }}\n\
         run sequence Main {{\n\
           attempt Update by R on M::Ledger::pay contracts [] \
             as (tried: M::Money) {{ true }};\n\
           effect Applied of Update as (applied: M::Money) {{ true }};\n\
           commit Finalized by R as (committed: Boolean) {{ true }};\n\
         }}\n\
         finish End as (outcome: Boolean) {{ true }};\n}}\n",
        package = fixture::PACKAGE,
    )
}

/// [`unit_text`] checked and emitted, with the check's refusals when it has
/// any.
pub(super) fn emitted_unit(
    declarations: &str,
    guard: &str,
    retry: &str,
) -> Result<(Emission, Value, Read), Vec<SemanticCheckRefusal>> {
    emitted_text(&unit_text(declarations, guard, retry))
}

fn emitted_text(unit: &str) -> Result<(Emission, Value, Read), Vec<SemanticCheckRefusal>> {
    emitted_text_with(
        unit,
        &filament_contract_model::ClockConfiguration::EventPosition {
            sequence_authority: "compensation-events".into(),
        },
    )
}

/// [`emitted_text`] with every clock-configured declaration selecting `clock`.
fn emitted_text_with(
    unit: &str,
    clock: &filament_contract_model::ClockConfiguration,
) -> Result<(Emission, Value, Read), Vec<SemanticCheckRefusal>> {
    emitted_text_with_clocks(unit, &|_| clock.clone())
}

fn emitted_text_with_clocks(
    unit: &str,
    clock: &impl Fn(
        filament_checked::model::temporal::TemporalProfile,
    ) -> filament_contract_model::ClockConfiguration,
) -> Result<(Emission, Value, Read), Vec<SemanticCheckRefusal>> {
    let (graph, owner) = checked_prepared(unit)?;
    let mut selections = graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .flat_map(|(protocol, facts)| {
            protocol
                .obligations()
                .compensations()
                .iter()
                .enumerate()
                .filter(|(_, template)| template.temporal_profile().is_some())
                .map(|(index, template)| {
                    crate::emit::temporal_clock_selection(
                        graph.source().clone(),
                        facts.compensation_span(index).expect("a template span"),
                        clock(template.temporal_profile().expect("selected profile")),
                    )
                })
        })
        .collect::<Vec<_>>();
    selections.extend(
        graph
            .checked()
            .protocols()
            .iter()
            .zip(graph.protocol_facts())
            .flat_map(|(protocol, facts)| {
                protocol
                    .awaits()
                    .iter()
                    .enumerate()
                    .filter_map(|(index, awaited)| {
                        awaited.profile().map(|profile| {
                            crate::emit::temporal_clock_selection(
                                graph.source().clone(),
                                facts.await_span(index).expect("an await span"),
                                clock(profile),
                            )
                        })
                    })
            }),
    );
    selections.extend(
        graph
            .checked().temporal_clauses()
            .iter()
            .filter(|temporal| {
                matches!(
                    temporal.clause().profile(),
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
                )
            })
            .map(|temporal| {
                crate::emit::temporal_clock_selection(
                    graph.source().clone(),
                    crate::emit::tests::temporal_span(&graph, temporal),
                    clock(temporal.clause().profile()),
                )
            }),
    );
    let package = crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission =
        super::temporal_clause::emit_selected(&package, &selections, crate::EmitLimits::fixture())
            .expect("unit emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    let document = crate::emit::tests::wire_bytes(&fixture::document()).unwrap();
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .expect("fresh evidence key");
    let read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    Ok((emission, wire, read))
}

fn checked_graph(
    unit: &str,
) -> Result<fsl_semantics::check::SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    checked_prepared(unit).map(|(graph, _owner)| graph)
}

pub(super) fn checked_prepared(
    unit: &str,
) -> Result<
    (
        fsl_semantics::check::SourceCheckedGraph,
        crate::UseEmissionBudget,
    ),
    Vec<SemanticCheckRefusal>,
> {
    let document =
        crate::emit::tests::wire_bytes(&fixture::document()).expect("fixture serializes");
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    check_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    )
}

/// FR-892-AC-1 (TC-2525): one package may bind a compensation template, an
/// awaited event and a required temporal clause to clock configurations.
#[trace("TC-2525", "FR-892-AC-1", "FR-383-AC-70")]
#[test]
fn a_compensation_and_a_timed_await_emit_together() {
    let temporal = "temporal Due using t over (c: M::Ledger) clock \"model-steps\" on origin { always[0,120] true }\n";
    let mut unit = unit_text(temporal, "true", "false");
    unit = unit.replace(
        "role R on M::Ledger;\n",
        "role R on M::Ledger;\nrequires temporal Due;\n",
    );
    unit = unit.replace(
        "effect Applied of Update as (applied: M::Money) { true };\n",
        "effect Applied of Update as (applied: M::Money) { true };\n\
         event Started by R as (started: Boolean) { true };\n\
         await Wait after Started using t clock \"model-steps\" within [0, 120] \
           match event Seen by R as (seen: Boolean) { true }; \
           then sequence Continued { } timeout sequence TimedOut { }\n",
    );

    let (emission, wire, read) = emitted_text(&unit).expect("the timed unit checks and emits");
    assert!(
        matches!(read, Read::Verified { .. }),
        "I2 admits the package: {read:?}"
    );
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes");
    assert!(nodes
        .iter()
        .any(|node| node["semantic_form"] == "compensation"));
    let awaited = nodes
        .iter()
        .find(|node| {
            node["semantic_form"] == "control"
                && node["body"]["operation"]["member"]["operator"] == "await"
        })
        .expect("the awaited control node");
    assert!(nodes
        .iter()
        .any(|node| node["semantic_form"] == "temporal_clause"));
    let due = nodes
        .iter()
        .find(|node| node["semantic_form"] == "temporal_clause")
        .expect("the required temporal clause");
    let clause = nodes
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .expect("the protocol clause");
    let requirement = clause["body"]["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .find(|argument| argument["name"] == "requirements")
        .expect("the requirements member");
    assert_eq!(requirement["value"]["members"][0]["target"], due["node_id"]);
    let bindings = wire["temporal_bindings"]
        .as_array()
        .expect("clock bindings");
    let await_bindings = bindings
        .iter()
        .filter(|row| row["declaration"] == awaited["node_id"])
        .collect::<Vec<_>>();
    assert_eq!(await_bindings.len(), 1, "the await has one clock binding");
    assert_eq!(await_bindings[0]["clock_name"], "model-steps");
    assert_eq!(
        await_bindings[0]["clock"],
        json!({"kind": "event_position", "sequence_authority": "compensation-events"})
    );
    assert_eq!(
        bindings.len(),
        4,
        "both templates, the await and required clause bind clock model-steps"
    );
    assert_eq!(emission.omitted(), []);
}

/// FR-892-AC-4 (TC-2525): omitting all clock selections still refuses a timed
/// package and identifies the declaration that needs one.
#[trace("TC-2525", "FR-892-AC-4")]
#[test]
fn the_missing_clock_message_names_the_template() {
    let temporal = "temporal Due using t over (c: M::Ledger) clock \"model-steps\" on origin { always[0,120] true }\n";
    let mut unit = unit_text(temporal, "true", "false");
    unit = unit.replace(
        "role R on M::Ledger;\n",
        "role R on M::Ledger;\nrequires temporal Due;\n",
    );
    unit = unit.replace(
        "effect Applied of Update as (applied: M::Money) { true };\n",
        "effect Applied of Update as (applied: M::Money) { true };\n\
         event Started by R as (started: Boolean) { true };\n\
         await Wait after Started using t clock \"model-steps\" within [0, 120] \
           match event Seen by R as (seen: Boolean) { true }; \
           then sequence Continued { } timeout sequence TimedOut { }\n",
    );
    let (graph, owner) = checked_prepared(&unit).expect("the timed unit checks");
    let package = crate::link_prepared(graph, owner).expect("the owner links");
    let refusal = crate::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(&crate::EmitRequest {
                temporal_selections: Some(&[]),
                ..crate::EmitRequest::new(crate::EmitLimits::fixture())
            })
        })
        .expect_err("a timed unit requires clock selections");
    assert!(matches!(
        refusal,
        crate::emit::EmitRefusal::MissingTemporalClockSelection { .. }
    ));
    let message = refusal.to_string();
    assert!(
        message.contains("compensate template `Flow::Full`"),
        "{message}"
    );
    assert!(!message.contains("temporal declaration"), "{message}");
}

/// FR-892-AC-4 (TC-2525): with the compensation and required clause selected,
/// a missing await selection names the await itself.
#[trace("TC-2525", "FR-892-AC-4")]
#[test]
fn a_missing_await_clock_names_the_await() {
    let temporal = "temporal Due using t over (c: M::Ledger) clock \"model-steps\" on origin { always[0,120] true }\n";
    let mut unit = unit_text(temporal, "true", "false");
    unit = unit.replace(
        "role R on M::Ledger;\n",
        "role R on M::Ledger;\nrequires temporal Due;\n",
    );
    unit = unit.replace(
        "effect Applied of Update as (applied: M::Money) { true };\n",
        "effect Applied of Update as (applied: M::Money) { true };\n\
         event Started by R as (started: Boolean) { true };\n\
         await Wait after Started using t clock \"model-steps\" within [0, 120] \
           match event Seen by R as (seen: Boolean) { true }; \
           then sequence Continued { } timeout sequence TimedOut { }\n",
    );
    let (graph, owner) = checked_prepared(&unit).expect("the timed unit checks");
    let clock = filament_contract_model::ClockConfiguration::EventPosition {
        sequence_authority: "compensation-events".into(),
    };
    let mut selections = graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .flat_map(|(protocol, facts)| {
            protocol
                .obligations()
                .compensations()
                .iter()
                .enumerate()
                .filter(|(_, template)| template.temporal_profile().is_some())
                .map(|(index, _)| {
                    crate::emit::temporal_clock_selection(
                        graph.source().clone(),
                        facts.compensation_span(index).expect("a template span"),
                        clock.clone(),
                    )
                })
        })
        .collect::<Vec<_>>();
    selections.extend(
        graph
            .checked().temporal_clauses()
            .iter()
            .filter(|temporal| {
                matches!(
                    temporal.clause().profile(),
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
                )
            })
            .map(|temporal| {
                crate::emit::temporal_clock_selection(
                    graph.source().clone(),
                    crate::emit::tests::temporal_span(&graph, temporal),
                    clock.clone(),
                )
            }),
    );
    let package = crate::link_prepared(graph, owner).expect("the owner links");
    let refusal = crate::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(&crate::EmitRequest {
                temporal_selections: Some(&selections),
                ..crate::EmitRequest::new(crate::EmitLimits::fixture())
            })
        })
        .expect_err("the await has no selected clock");
    let message = refusal.to_string();
    assert!(message.contains("await Flow::Wait"), "{message}");
}

#[trace("FR-383-AC-70", "FR-508-AC-3")]
#[test]
fn each_compensation_keeps_its_own_profile_in_both_header_orders() {
    use filament_checked::model::temporal::TemporalProfile;
    use filament_contract_model::ClockConfiguration;

    let timed = "profile u = \"filament.temporal.timed/v1\";\n";
    let event = "profile t = \"filament.temporal.event-position.false-extension/v1\";\n";
    let clock = |profile| match profile {
        TemporalProfile::Timed => ClockConfiguration::Timed { unit: "s".into() },
        TemporalProfile::EventPositionFalseExtension => ClockConfiguration::EventPosition {
            sequence_authority: "compensation-events".into(),
        },
        other => panic!("the fixture selects only its two profiles: {other:?}"),
    };
    let mut original = None;
    for header in [format!("{event}{timed}"), format!("{timed}{event}")] {
        let unit = unit_text("", "true", "false")
            .replace(event, &header)
            .replace(
                "on M::Ledger::pay using t clock",
                "on M::Ledger::pay using u clock",
            )
            .replacen(
                "on M::Ledger::pay using u clock",
                "on M::Ledger::pay using t clock",
                1,
            );
        let (emission, wire, read) = emitted_text_with_clocks(&unit, &clock).expect("unit checks");
        super::source_objects::assert_published_checked_package_schema(emission.package().bytes());
        assert!(matches!(read, Read::Verified { .. }), "{read:?}");
        let nodes = wire["semantic_graph"]["nodes"].as_array().expect("nodes");
        let templates = nodes
            .iter()
            .filter(|node| node["semantic_form"] == "compensation")
            .collect::<Vec<_>>();
        assert_eq!(templates.len(), 2);
        for template in &templates {
            let name = template["declaration"]["qualified_name"]
                .as_array()
                .expect("declaration")
                .last()
                .expect("name");
            let identity = if name == "Full" {
                "filament.temporal.event-position.false-extension/v1"
            } else {
                assert_eq!(name, "Partial");
                "filament.temporal.timed/v1"
            };
            let definition = json!({"authority": "agent-ix", "identity": identity});
            assert_eq!(template["body"]["temporal_profile"], definition);
            assert!(wire["lock"]["profile_selections"]
                .as_array()
                .expect("selections")
                .iter()
                .any(|row| row["role"] == "temporal_profile" && row["definition"] == definition));
        }
        let snapshot = templates.into_iter().cloned().collect::<Vec<_>>();
        if let Some(expected) = &original {
            assert_eq!(
                &snapshot, expected,
                "header order does not select a control's profile"
            );
        } else {
            original = Some(snapshot);
        }
    }
}

#[trace("FR-383-AC-70", "FR-264-AC-6")]
#[test]
fn governing_profile_bytes_obey_the_original_callers_exact_output_allowance() {
    let unit = unit_text("", "true", "false").replace(
        "filament.temporal.event-position.false-extension/v1",
        "filament.temporal.timed/v1",
    );
    let (graph, owner) = checked_prepared(&unit).expect("the genuine source checks");
    let package = crate::link_prepared(graph, owner).expect("the original owner links");
    let emit = |bound| {
        crate::emit(
            &package,
            &crate::EmitRequest {
                temporal_selections: Some(&[]),
                through_original_operation: true,
                ..crate::EmitRequest::new(crate::EmitLimits::new(bound))
            },
        )
    };
    let original = emit(1 << 32).expect("the package emits");
    let document = wire(&original);
    let templates = document["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["semantic_form"] == "compensation")
        .collect::<Vec<_>>();
    assert_eq!(templates.len(), 2);
    assert!(templates
        .iter()
        .all(|node| node["body"]["temporal_profile"].is_object()));
    let required = u64::try_from(original.package().bytes().len()).expect("byte count");
    let exact = emit(required).expect("the exact canonical allowance emits");
    assert_eq!(exact.package().bytes(), original.package().bytes());
    for bound in [0, required - 1] {
        let refusal = emit(bound).expect_err("no partial package may escape");
        let EmitRefusal::OutputLimit(limit) = refusal else {
            panic!("the original output allowance must stop emission: {refusal:?}");
        };
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
    }
}

/// FR-383-AC-20, TC-1063 row 8i: a compensation retains its temporal-profile
/// requirement even when no temporal clause is present; the package without
/// the selection is `missing_declaration`/`missing-selection`.
#[trace("FR-383-AC-20", "TC-1063")]
#[test]
fn a_compensation_without_a_selected_temporal_profile_is_refused_by_i2() {
    let unit = unit_text("", "true", "false")
        .replace(
            "temporal Due using t over (c: M::Ledger) clock \"steps\" on origin { always true }\n",
            "",
        )
        .replace("requires temporal Due;\n", "");
    let (emission, mut wire, read) = emitted_text(&unit).expect("unit checks");
    assert!(
        matches!(read, Read::Verified { .. }),
        "positive control: {read:?}"
    );
    wire["lock"]["profile_selections"]
        .as_array_mut()
        .expect("lock selections")
        .retain(|selection| selection["role"] != "temporal_profile");
    let mut evidence = read_evidence(&emission);
    let document = crate::emit::tests::wire_bytes(&fixture::document()).unwrap();
    evidence
        .insert_domain_package_document(package_identity(&document), document.as_slice())
        .unwrap();
    let outcome = read_v2(&jcs(&wire), library(), V2ReadLimits::fixture(), &evidence);
    let Read::Refused(crate::read::V2ReadRefusal::Envelope { refusal, .. }) = outcome else {
        panic!("missing temporal selection must refuse: {outcome:?}");
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::MissingDeclaration
    );
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::MissingSelection)
    );
    // The reader refuses at the first compensation node, wherever the
    // declared graph order places it.
    let first = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["semantic_form"] == "compensation")
        .expect("a compensation node");
    assert_eq!(
        refusal.loci[0].path.as_ref().map(|path| path.as_str()),
        Some(format!("/semantic_graph/nodes/{first}").as_str())
    );
}

#[trace("FR-383-AC-8", "TC-1061")]
#[test]
fn full_and_partial_compensation_templates_emit_and_read_back() {
    let (_, wire, read) = emitted_compensation_unit();
    assert!(
        matches!(read, Read::Verified { .. }),
        "I2 admits the compensation package: {read:?}"
    );

    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let templates: Vec<&Value> = nodes
        .iter()
        .filter(|node| node["semantic_form"] == "compensation")
        .collect();
    assert_eq!(templates.len(), 2);
    let clause = nodes
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .unwrap();
    let args = clause["body"]["arguments"].as_array().unwrap();
    let listed = args
        .iter()
        .find(|arg| arg["name"] == "compensations")
        .unwrap();
    assert_eq!(listed["value"]["members"].as_array().unwrap().len(), 2);

    for template in &templates {
        let names: Vec<&str> = template["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .map(|arg| arg["name"].as_str().unwrap())
            .collect();
        assert_eq!(
            names,
            [
                "forward",
                "forward_binder",
                "role",
                "operation",
                "clock",
                "registration_captures",
                "trigger",
                "activation_captures",
                "within",
                "attempts",
                "retry",
                "commit",
                "recovery",
            ]
        );
    }
    let full = templates
        .iter()
        .find(|node| node["declaration"]["qualified_name"][2] == "Full")
        .unwrap();
    let args = full["body"]["arguments"].as_array().unwrap();
    assert_eq!(args[5]["value"]["members"].as_array().unwrap().len(), 1);
    assert_eq!(args[7]["value"]["members"].as_array().unwrap().len(), 1);
    assert_eq!(args[11]["value"]["members"].as_array().unwrap().len(), 1);
    let partial = templates
        .iter()
        .find(|node| node["declaration"]["qualified_name"][2] == "Partial")
        .unwrap();
    assert_eq!(
        partial["body"]["arguments"][11]["value"]["members"],
        json!([]),
        "commit never is the absent commit reference"
    );
}

/// QSL-1131, QSL-851, FR-880: a compensation template's guard and retry
/// relation are bodies like any other. One that calls a function is emitted
/// and admitted, and so is one that refers to a protocol directly, whatever
/// the other protocol's `finish` binder is called.
#[test]
fn a_compensation_body_calls_a_function_or_refers_to_a_protocol() {
    let other = "protocol Other using p over (input: M::Ledger) on origin {\n\
                 role R on M::Ledger;\nrun sequence Main { }\n\
                 finish End as (done: Boolean) { true };\n}\n";
    let ok = "function ok using v(): Boolean pure { true }\n";
    let (_, _, read) = emitted_unit(ok, "ok()", "ok()").expect("calls check");
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    for (guard, retry) in [("protocol Other", "false"), ("true", "protocol Other")] {
        let (_, _, read) = emitted_unit(other, guard, retry)
            .unwrap_or_else(|refusals| panic!("{guard} {retry}: {refusals:?}"));
        assert!(
            matches!(read, Read::Verified { .. }),
            "{guard} {retry}: {read:?}"
        );
    }
}

/// The `(name, level)` of the `parameter` node `reference` names.
fn parameter<'w>(nodes: &'w [Value], reference: &Value) -> (&'w str, &'w str) {
    let node = nodes
        .iter()
        .find(|node| node["node_id"] == reference["target"])
        .unwrap_or_else(|| panic!("{reference} names a node"));
    assert_eq!(node["semantic_form"], "parameter", "{node}");
    let members = &node["body"]["members"];
    (
        members[0]["value"]["value"].as_str().unwrap(),
        members[1]["value"]["value"].as_str().unwrap(),
    )
}

/// QSL-1555: a query binder written inside a compensation body is lowered
/// as the `parameter` its source names. A `sum` in each of the `Partial`
/// trigger guard, retry relation and recovery predicate binds `g`, `r` and
/// `line`, and an activation capture of `Full` that reads the registration
/// capture `saved` reads `saved`'s own parameter, not the protocol input's.
#[trace("FR-383-AC-8", "TC-1061")]
#[test]
fn a_sum_binder_in_a_recovery_predicate_is_a_parameter_named_by_its_source() {
    let unit = unit_text(
        "type Total = Integer;",
        "sum<Total>(g in trigB.lines: g.amount_minor) >= 0",
        "sum<Total>(r in lateB.lines: r.amount_minor) >= 0",
    )
    .replace(
        "activate first (trigB: M::Money)",
        "activate first (trigB: M::Lines)",
    )
    .replace(
        "attempts 1 of M::Money;\nretry (earlyB: M::Money, lateB: M::Money)",
        "attempts 1 of M::Lines;\nretry (earlyB: M::Lines, lateB: M::Lines)",
    )
    .replace(
        "recover (recB: M::Money) { true }",
        "recover (recB: M::Lines) { sum<Total>(line in recB.lines: line.amount_minor) >= 0 }",
    )
    .replace(
        "capture activatedA: M::Money = trigA;",
        "capture activatedA: M::Money = saved;",
    );
    let (_, wire, _) =
        emitted_text(&unit).unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let nodes = nodes(&wire);
    let template = |name: &str| {
        nodes
            .iter()
            .find(|node| {
                node["semantic_form"] == "compensation"
                    && node["declaration"]["qualified_name"][2] == name
            })
            .unwrap_or_else(|| panic!("the template {name}"))
    };
    let argument = |template: &'_ Value, name: &str| -> Value {
        template["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .find(|argument| argument["name"] == name)
            .unwrap_or_else(|| panic!("the argument {name}"))["value"]
            .clone()
    };

    let sums: Vec<&Value> = nodes
        .iter()
        .filter(|node| {
            node["body"]["operation"]["identity"] == "filament.op.collection.sum.integer"
        })
        .collect();
    let mut bound: Vec<&Value> = sums
        .iter()
        .map(|sum| {
            let binding = &sum["body"]["arguments"][1];
            assert_eq!(binding["term"], "binding", "{sum}");
            &binding["name"]
        })
        .collect();
    bound.sort_by_key(|name| name.as_str());
    assert_eq!(bound, [&json!("g"), &json!("line"), &json!("r")]);
    for name in ["g", "line", "r"] {
        let parameters: Vec<&Value> = nodes
            .iter()
            .filter(|node| {
                node["semantic_form"] == "parameter"
                    && node["body"]["members"][0]["value"]["value"] == name
            })
            .collect();
        assert_eq!(
            parameters.len(),
            1,
            "one parameter node `{name}`: {parameters:?}"
        );
    }

    let recovery = argument(template("Partial"), "recovery");
    assert_eq!(
        parameter(nodes, &recovery["members"][0]["value"]).0,
        "recB",
        "{recovery}"
    );

    let activation = argument(template("Full"), "activation_captures");
    let capture = &activation["members"][0];
    assert_eq!(
        parameter(nodes, &capture["members"][0]["value"]).0,
        "activatedA"
    );
    let read = &capture["members"][1]["value"];
    assert_eq!(parameter(nodes, read), ("saved", "2"), "{capture}");
}

/// FR-640-AC-15 (TC-1660): under the `timed` profile a template's and an
/// await's clock selections are checked and consumed, and the package binds no
/// clock to either.
#[trace("TC-1660", "FR-640-AC-15", "FR-383-AC-70")]
#[test]
fn a_timed_protocol_clock_selection_is_checked_and_writes_no_row() {
    let unit = unit_text("", "true", "false")
        .replace(
            "filament.temporal.event-position.false-extension/v1",
            "filament.temporal.timed/v1",
        )
        .replace(
            "effect Applied of Update as (applied: M::Money) { true };\n",
            "effect Applied of Update as (applied: M::Money) { true };\n\
             event Started by R as (started: Boolean) { true };\n\
             await Wait after Started using t clock \"c\" within [0, 120] \
               match event Seen by R as (seen: Boolean) { true }; \
               then sequence Continued { } timeout sequence TimedOut { }\n",
        );
    let graph = checked_graph(&unit).expect("the timed unit checks");
    let source = graph.source().clone();
    let spans: Vec<_> = graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .flat_map(|(protocol, facts)| {
            let templates = protocol.obligations().compensations().len();
            let awaits = protocol.awaits().len();
            (0..templates)
                .map(|index| facts.compensation_span(index).expect("a template span"))
                .chain((0..awaits).map(|index| facts.await_span(index).expect("an await span")))
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(spans.len(), 3, "two templates and one await");
    let package = CheckedPackage::link(graph);
    let select = |span, clock: &filament_contract_model::ClockConfiguration| {
        crate::emit::temporal_clock_selection(source.clone(), span, clock.clone())
    };
    let emit_selected = |selections: &[crate::emit::TemporalClockSelection]| {
        crate::emit(
            &package,
            &crate::EmitRequest {
                temporal_selections: Some(selections),
                ..crate::EmitRequest::new(crate::EmitLimits::fixture())
            },
        )
    };
    let emit = |clock: Option<filament_contract_model::ClockConfiguration>| {
        let selections: Vec<_> = clock
            .iter()
            .flat_map(|clock| spans.iter().map(|span| select(*span, clock)))
            .collect();
        emit_selected(&selections)
    };

    let timed = filament_contract_model::ClockConfiguration::Timed { unit: "s".into() };
    for clock in [Some(timed.clone()), None] {
        let emission = emit(clock).expect("a timed protocol emits");
        assert_eq!(emission.omitted(), []);
        assert_eq!(wire(&emission).get("temporal_bindings"), None);
        let document =
            crate::emit::tests::wire_bytes(&fixture::document()).expect("fixture serializes");
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire(&emission)["lock"]["required_features"]
            .as_array()
            .expect("features")
        {
            evidence.support_feature(feature.as_str().expect("a feature"));
        }
        evidence
            .insert_domain_package_document(package_identity(&document), document.as_slice())
            .expect("fresh evidence key");
        let read = read_v2(
            emission.package().bytes(),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        );
        assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    }

    let event_position = filament_contract_model::ClockConfiguration::EventPosition {
        sequence_authority: "compensation-events".into(),
    };
    let refusal = emit(Some(event_position.clone()))
        .expect_err("an event-position clock under the timed profile");
    assert!(
        matches!(
            refusal,
            crate::emit::EmitRefusal::TemporalClockProfileMismatch { .. }
        ),
        "{refusal:?}"
    );

    // Each declaration's selection is checked although it takes no row: the
    // other selections stay valid and the refusal names the one at fault.
    for (at, span) in spans.iter().enumerate() {
        let valid: Vec<_> = spans.iter().map(|span| select(*span, &timed)).collect();
        let mut empty_unit = valid.clone();
        empty_unit[at].clock =
            filament_contract_model::ClockConfiguration::Timed { unit: "".into() };
        let mut other_definition = valid;
        other_definition[at].definition = select(*span, &event_position).definition;
        for (selections, field) in [(empty_unit, "unit"), (other_definition, "definition")] {
            assert_eq!(
                emit_selected(&selections).expect_err("an invalid timed selection"),
                crate::emit::EmitRefusal::InvalidTemporalClockValue {
                    source_ref: source.clone(),
                    span: *span,
                    field,
                }
            );
        }
    }
}

/// QSL-4605, FR-322-AC-294, FR-322-AC-305: two compensations under the
/// timestamped-event profile on clock `line-clock`, beside an authored
/// temporal clause under the infinite-trace profile on clock `model-steps`,
/// which configures no clock. The writer emits one `timestamped_event`
/// `temporal_bindings` row per compensation and none for the clause, and the
/// strict reader admits the package: a compensation row's kind is the one the
/// compensation's clock-configured `temporal_profile` selection determines,
/// whatever other `temporal_profile` selection the lock carries for the clause
/// (FR-322 `lock`: lock order supplies no association).
#[trace("FR-383-AC-70", "FSpec-FR-322-AC-294", "FSpec-FR-322-AC-305")]
#[test]
fn a_compensation_beside_an_infinite_trace_clause_reads_back() {
    let unit = unit_text(
        "temporal Once using inf over (c: M::Ledger) clock \"model-steps\" on origin \
         { always[0,1] true }\n",
        "true",
        "false",
    )
    .replace(
        "profile t = \"filament.temporal.event-position.false-extension/v1\";",
        "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";",
    )
    .replace("clock \"c\"", "clock \"line-clock\"");
    let clock = filament_contract_model::ClockConfiguration::TimestampedEvent {
        timestamp_unit: "s".into(),
    };
    let (_, wire, read) = emitted_text_with(&unit, &clock).expect("the unit checks and emits");
    let selected = wire["lock"]["profile_selections"]
        .as_array()
        .expect("lock selections")
        .iter()
        .filter(|selection| selection["role"] == "temporal_profile")
        .map(|selection| selection["definition"]["identity"].clone())
        .collect::<Vec<_>>();
    assert_eq!(selected.len(), 2, "{selected:?}");
    let templates = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["semantic_form"] == "compensation")
        .collect::<Vec<_>>();
    assert_eq!(templates.len(), 2);
    for template in templates {
        assert_eq!(
            template["body"]["temporal_profile"],
            json!({
                "authority": "agent-ix",
                "identity": "filament.temporal.timestamped-event.finite-window/v1"
            })
        );
    }
    let bindings = wire["temporal_bindings"]
        .as_array()
        .expect("clock bindings");
    assert_eq!(bindings.len(), 2, "one row per compensation: {bindings:?}");
    for row in bindings {
        assert_eq!(row["clock_name"], "line-clock", "{row}");
        assert_eq!(
            row["clock"],
            json!({"kind": "timestamped_event", "timestamp_unit": "s"}),
            "{row}"
        );
    }
    assert!(
        matches!(read, Read::Verified { .. }),
        "the strict reader admits the package: {read:?}"
    );
}
