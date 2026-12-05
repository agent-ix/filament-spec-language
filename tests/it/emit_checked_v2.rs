// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `emit_checked_v2` runnable producer: it emits the bytes the spine's
//! producer emits for a source, those bytes read back through Contract IR's
//! strict checked-package v2 reader (the reader FSL's I2 read delegates to),
//! and a source the producer refuses exits nonzero with a diagnostic. Every
//! expectation is derived from the producer or the reader; no digest or byte
//! is frozen.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

use filament_contract_model::{
    ApplicationOperator, CheckedNodeId, CheckedOccurrenceRole, CheckedPackageEvidence,
    CheckedPackageReadLimits, CheckedPackageSidecarsRef, CheckedPackageV2,
    CheckedPackageV2ReadResult, CheckedSemanticNodeV2, CheckedTerm,
};
use fsl_command::emit_checked_v2::{emit, run, Error, Request};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::DependencyInput;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn args(items: &[&Path]) -> Vec<OsString> {
    items
        .iter()
        .map(|item| item.as_os_str().to_owned())
        .collect()
}

/// The explicit package name every emission here passes.
const PACKAGE_NAME: &str = "fixture";

/// `items` after the required `--package-name` flag.
fn with_name(items: &[&Path]) -> Vec<OsString> {
    let mut command = strings(&["--package-name", PACKAGE_NAME]);
    command.extend(args(items));
    command
}

fn strings(items: &[&str]) -> Vec<OsString> {
    items.iter().map(OsString::from).collect()
}

/// `tests/fixtures/spine-model.native`
/// (`crate::support::spine_model::unit`), written to `directory` for the
/// runnable output to read.
fn spine_model_source(directory: &Path) -> PathBuf {
    let path = directory.join("spine-model.native");
    std::fs::write(&path, crate::support::spine_model::unit()).unwrap();
    path
}

/// IR's strict read of `bytes`, supplied `documents` as domain evidence.
pub(crate) fn read_back(bytes: &[u8], documents: &[&[u8]]) -> CheckedPackageV2 {
    let wire: Value = serde_json::from_slice(bytes).expect("the output is JSON");
    assert_eq!(wire["contract_version"], "filament.checked-package/v2");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    for (identity, document) in fsl_model_intake::package_input(documents.iter().copied())
        .unwrap()
        .iter()
    {
        evidence
            .insert_domain_package_document(
                identity.as_str(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .expect("a fresh evidence key");
    }
    match CheckedPackageV2::read(bytes, CheckedPackageReadLimits::bounded(), &evidence) {
        CheckedPackageV2ReadResult::Admitted(package) => *package,
        other => panic!("strict IR admission failed: {other:?}"),
    }
}

/// The package name the oracle derives from the source label.
fn producer_name(path: &Path) -> String {
    format!("source:{}", path.display())
}

/// The producer's own bytes for `source` over `documents`, by the spine's
/// four operations rather than by the runnable output.
///
/// The bytes carry the source's labels and display path, so the oracle is
/// given the labels the runnable output derives from `path`.
pub(crate) fn producer_bytes(path: &Path, source: &str, documents: &[&[u8]]) -> Vec<u8> {
    crate::support::front_end::emitted(
        SourceIdentity::new("local", format!("source:{}", path.display())),
        &path.display().to_string(),
        source.as_bytes(),
        &fsl_model_intake::package_input(documents.iter().copied()).unwrap(),
        &DependencyInput::default(),
    )
    .expect("the producer emits")
    .package()
    .bytes()
    .to_vec()
}

/// The checked-package v2 bytes of the spine fixtures, from the runnable
/// output, are the producer's bytes and read back admitted; `--out` writes the
/// same bytes the default stdout carries.
#[test]
fn the_output_is_the_producers_bytes_and_reads_back() {
    let source = crate::support::spine_model::unit();
    let document = crate::support::spine_model::DOCUMENT;
    let directory = tempfile::tempdir().unwrap();
    let out = directory.path().join("package.json");
    let model = Path::new("tests/fixtures/spine-model.semantic-ir.json");
    let program = spine_model_source(directory.path());
    let program = program.as_path();
    let oracle_name = producer_name(program);

    let mut stdout = Vec::new();
    let mut command = strings(&["--package-name", &oracle_name, "--model"]);
    command.extend(args(&[model, program]));
    run(&command, &mut stdout).expect("the fixture emits");
    assert!(!stdout.is_empty());
    assert_eq!(stdout, producer_bytes(program, &source, &[document]));
    read_back(&stdout, &[document]);

    let mut elsewhere = Vec::new();
    let mut command = strings(&["--package-name", &oracle_name, "--out"]);
    command.extend(args(&[&out]));
    command.extend(strings(&["--model"]));
    command.extend(args(&[model, program]));
    run(&command, &mut elsewhere).expect("--out emits");
    assert!(elsewhere.is_empty(), "--out leaves stdout empty");
    assert_eq!(std::fs::read(&out).unwrap(), stdout);
}

const SWITCH_MODEL: &str = "examples/switch-transition/switch.semantic-ir.json";
const SWITCH_SOURCE: &str = "examples/switch-transition/switch.native";

/// The switch source.
fn switch_source() -> String {
    std::fs::read_to_string("examples/switch-transition/switch.native").unwrap()
}

/// The FSL-owned Boolean Switch pair (`examples/switch-transition/`): the
/// derived Boolean model-field transition (FR-105-AC-13) is emitted from the
/// checked-in source and domain model, and the package reads back admitted
/// through IR's strict reader. The producer's `state_transition` node is found
/// by shape and not by a frozen id.
#[test]
fn the_switch_example_pair_emits_a_transition_and_is_admitted() {
    let model = Path::new("examples/switch-transition/switch.semantic-ir.json");
    let program = Path::new("examples/switch-transition/switch.native");
    let document = std::fs::read(model).unwrap();
    let source = switch_source();
    let mut command = strings(&["--package-name", &producer_name(program), "--model"]);
    command.extend(args(&[model, program]));
    let bytes = emit(&Request::parse(&command).unwrap()).expect("the transition form emits");
    assert_eq!(bytes, producer_bytes(program, &source, &[&document]));
    read_back(&bytes, &[&document]);
    let wire: Value = serde_json::from_slice(&bytes).unwrap();
    let transitions = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["node_tag"] == "state" && node["semantic_form"] == "transition")
        .count();
    assert_eq!(transitions, 1, "one derived transition for (set, on)");
}

/// The admitted graph node `id` names.
fn node<'a>(package: &'a CheckedPackageV2, id: &CheckedNodeId) -> &'a CheckedSemanticNodeV2 {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == id)
        .expect("a referenced node is in the graph")
}

/// The target of a `reference` term.
fn target(term: &CheckedTerm) -> &CheckedNodeId {
    match term {
        CheckedTerm::Reference { target } => target,
        other => panic!("expected a reference, found {other:?}"),
    }
}

/// A text literal member `name` of a parameter's aggregate body.
fn parameter_name(node: &CheckedSemanticNodeV2) -> String {
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        panic!("a parameter body is an aggregate");
    };
    members
        .iter()
        .find_map(|member| match member {
            CheckedTerm::Binding { name, value, .. } if name.as_ref() == "name" => match &**value {
                CheckedTerm::Literal { value, .. } => value.as_str().map(str::to_owned),
                _ => None,
            },
            _ => None,
        })
        .expect("a parameter names itself")
}

/// IR FR-067-AC-7, FSL-authored half, composed from the FSL side: the emitted
/// Switch package is read through IR's public strict reader and its typed
/// `state_transition` application is asserted, never the wire JSON. The
/// expectations come from the model file (the `Switch` type, its Boolean `on`
/// field and Boolean `set(flag)` operation) and from the rendered source (the
/// `post` clause body `self.on` and its byte region); no node id, digest or
/// count is frozen. FSL reads IR only through `filament-contract-model`'s public
/// reader, so there is no IR to FSL dependency.
#[trace(
    "TC-1271",
    "FR-105-AC-13",
    "FR-531-AC-65",
    "FR-531-AC-66",
    "FSpec-FR-322-AC-559"
)]
#[test]
fn the_switch_transition_reads_back_typed_subject_input_post_claim_and_source() {
    let model = Path::new(SWITCH_MODEL);
    let program = Path::new(SWITCH_SOURCE);
    let document = std::fs::read(model).unwrap();
    let source = switch_source();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[model, program]));
    let bytes = emit(&Request::parse(&command).unwrap()).expect("the transition form emits");
    let wire = fsl_semantics::check::wire_id::resolved_package_value(&bytes)
        .expect("the original emitted graph's operand slots resolve");
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let claims: Vec<_> = wire["claim_names"]
        .as_array()
        .expect("the authored postcondition has a name row")
        .iter()
        .filter(|row| row["name"] == "Q1" && row["occurrence"]["role"] == "claim")
        .collect();
    let [claim] = claims.as_slice() else {
        panic!("one authored Q1 claim row: {claims:?}");
    };
    let post_wire = nodes
        .iter()
        .find(|node| node["node_id"] == claim["declaration"])
        .expect("Q1 names its own emitted clause node");
    assert_eq!(post_wire["node_tag"], "state");
    assert_eq!(post_wire["semantic_form"], "state_clause");
    assert!(post_wire["occurrences"]
        .as_array()
        .unwrap()
        .contains(&claim["occurrence"]));

    // FR-341 selects argument 2; the authored self.on lowers to projection,
    // then dereference, ending at the self parameter.
    let condition = &post_wire["body"]["arguments"][2];
    assert_eq!(condition["term"], "reference");
    let projection = nodes
        .iter()
        .find(|node| node["node_id"] == condition["target"])
        .expect("the actual condition reference selects its projection");
    assert_eq!(
        projection["body"]["operation"]["identity"],
        "filament.op.record.project"
    );
    let projected = &projection["body"]["arguments"][0];
    assert_eq!(projected["term"], "reference");
    let dereference = nodes
        .iter()
        .find(|node| node["node_id"] == projected["target"])
        .expect("the projection's actual operand selects its dereference");
    assert_eq!(
        dereference["body"]["operation"]["identity"],
        "filament.op.model.deref"
    );
    let receiver = &dereference["body"]["arguments"][0];
    assert_eq!(receiver["term"], "reference");
    let self_parameter = nodes
        .iter()
        .find(|node| node["node_id"] == receiver["target"])
        .expect("the dereference reads the self parameter");
    assert_eq!(self_parameter["node_tag"], "value");
    assert_eq!(self_parameter["semantic_form"], "parameter");

    let uses = wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("the original emission retains authored consuming-use rows");
    let selected: Vec<_> = uses
        .iter()
        .filter(|row| row["root"]["declaration"] == claim["declaration"])
        .collect();
    assert_eq!(
        selected.len(),
        2,
        "Q1's authored self.on requires projection and dereference visits: {uses:?}"
    );
    let spans: Vec<_> = source.match_indices("self.on").collect();
    let [(start, body)] = spans.as_slice() else {
        panic!("one authored self.on expression: {spans:?}");
    };
    let start = u64::try_from(*start).unwrap();
    let end = start + u64::try_from(body.len()).unwrap();
    let source_map = wire["source_map"].as_array().unwrap();
    for (visit, (row, application)) in selected.iter().zip([projection, dereference]).enumerate() {
        assert_eq!(row["root"]["occurrence"], claim["occurrence"]["ordinal"]);
        assert_eq!(row["root"]["slot"], json!({"kind": "state_condition"}));
        assert_eq!(row["visit"], u64::try_from(visit).unwrap());
        assert_eq!(row["application"], application["node_id"]);
        assert_eq!(row["occurrence"]["role"], "expression");
        assert!(application["occurrences"]
            .as_array()
            .unwrap()
            .contains(&row["occurrence"]));
        let entries: Vec<_> = source_map
            .iter()
            .filter(|entry| {
                entry["node_id"] == row["application"]
                    && entry["role"] == row["occurrence"]["role"]
                    && entry["ordinal"] == row["occurrence"]["ordinal"]
            })
            .collect();
        let [entry] = entries.as_slice() else {
            panic!("one source-map entry for the selected expression occurrence: {entries:?}");
        };
        assert!(entry["regions"]
            .as_array()
            .unwrap()
            .contains(&row["region"]));
        assert_eq!(row["region"]["start"], start);
        assert_eq!(row["region"]["end"], end);
        assert_eq!(row["region"]["source"]["authority"], "local");
        assert_eq!(
            row["region"]["source"]["identity"],
            format!("source:{}", program.display())
        );
        assert_eq!(
            row["region"]["source"],
            claim["declaration_region"]["source"]
        );
        assert!(start >= claim["declaration_region"]["start"].as_u64().unwrap());
        assert!(end <= claim["declaration_region"]["end"].as_u64().unwrap());
    }
    let package = read_back(&bytes, &[&document]);

    // The model file's own declarations, so nothing here is a copied literal.
    let model_json: Value = serde_json::from_slice(&document).unwrap();
    let switch = &model_json["types"][0];
    assert_eq!(switch["displayName"], "Switch");
    let field = switch["fields"]
        .as_array()
        .unwrap()
        .iter()
        .find(|field| field["name"] == "on")
        .expect("the Switch has an `on` field");
    assert_eq!(field["typeRef"], "ix://filament/native/Boolean");
    let operation = &switch["operations"][0];
    assert_eq!(operation["name"], "set");
    let params = operation["params"].as_array().unwrap();
    assert_eq!(params.len(), 1, "one ordered Boolean input");
    assert_eq!(params[0]["typeRef"], "ix://filament/native/Boolean");

    let transitions: Vec<_> = package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| {
            matches!(
                node.body,
                CheckedTerm::Application {
                    operator: ApplicationOperator::StateTransition,
                    ..
                }
            )
        })
        .collect();
    assert_eq!(transitions.len(), 1, "one typed transition application");
    let transition = transitions[0];
    let CheckedTerm::Application {
        arguments,
        result_type,
        ..
    } = &transition.body
    else {
        unreachable!("filtered to an application");
    };

    // The five bindings, in the reader's published order.
    let bindings: Vec<(&str, &CheckedTerm)> = arguments
        .iter()
        .map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. } => (name.as_ref(), &**value),
            other => panic!("a transition argument is a binding: {other:?}"),
        })
        .collect();
    let names: Vec<&str> = bindings.iter().map(|(name, _)| *name).collect();
    assert_eq!(names, ["anchor", "subject", "inputs", "pre", "post"]);
    let [anchor, subject, inputs, pre, post] = [0, 1, 2, 3, 4].map(|at| bindings[at].1);

    // The Boolean result type, the same node the `on` field resolves to.
    let boolean = node(&package, result_type);
    assert_eq!(boolean.semantic_form.as_ref(), "boolean");
    assert_eq!(transition.semantic_type, *result_type);

    // Anchor: the model's `set` operation.
    let anchor = node(&package, target(anchor));
    assert_eq!(anchor.semantic_form.as_ref(), "operation_anchor");
    let CheckedTerm::OperationAnchorBody(anchor_body) = &anchor.body else {
        panic!("an anchor body is a typed operation anchor");
    };
    assert_eq!(anchor_body.execution_point, None, "a no-point anchor");
    let anchored = anchor_body.members.iter().find_map(|member| match member {
        CheckedTerm::Binding { name, value, .. } if name.as_ref() == "operation" => {
            match &**value {
                CheckedTerm::Literal { value, .. } => value.as_str(),
                _ => None,
            }
        }
        _ => None,
    });
    assert_eq!(anchored, operation["name"].as_str());

    // Subject: the actual `Switch.on` field projection, typed Boolean, whose
    // declaration is the `Switch` model type.
    let subject = node(&package, target(subject));
    assert_eq!(
        subject.semantic_type, *result_type,
        "the subject is Boolean"
    );
    let CheckedTerm::Application { operation, .. } = &subject.body else {
        panic!("the subject is a typed projection application");
    };
    let (declaration, field_name) = operation
        .projection_field()
        .expect("admitted operation views")
        .expect("the subject projects a field");
    assert_eq!(Some(field_name), field["name"].as_str());
    let owner = node(&package, declaration);
    assert_eq!(owner.semantic_form.as_ref(), "object_type");
    assert!(
        matches!(
            &owner.owner,
            Some(filament_contract_model::CheckedNodeOwner::Model { node, .. })
                if Some(&**node) == switch["identity"].as_str()
        ),
        "the subject's field belongs to the Switch: {:?}",
        owner.owner
    );

    // Inputs: the ordered Boolean `flag`, in the model's declared order.
    let CheckedTerm::Aggregate { members, .. } = inputs else {
        panic!("inputs are an ordered aggregate");
    };
    let flags: Vec<(String, &CheckedNodeId)> = members
        .iter()
        .map(|member| {
            let parameter = node(&package, target(member));
            (parameter_name(parameter), &parameter.semantic_type)
        })
        .collect();
    let declared: Vec<&str> = params.iter().map(|p| p["name"].as_str().unwrap()).collect();
    assert_eq!(
        flags
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        declared
    );
    assert!(
        flags.iter().all(|(_, ty)| *ty == result_type),
        "every input is Boolean"
    );

    // Pre-state: the source states no `pre` clause, so none is bound.
    assert_eq!(
        pre,
        &CheckedTerm::aggregate(vec![]),
        "the source states no pre clause"
    );

    // Post-state: the `post` clause, a Boolean result over `self.on`.
    let post = node(&package, target(post));
    assert_eq!(post.semantic_form.as_ref(), "state_clause");
    assert_eq!(
        post.semantic_type, *result_type,
        "the post result is Boolean"
    );
    let CheckedTerm::Application { operation, .. } = &post.body else {
        panic!("the post clause is a typed application");
    };
    assert_eq!(
        operation.state_clause_kind().expect("admitted views"),
        Some(filament_contract_model::StateClauseKind::Postcondition)
    );

    // The package holds exactly two requirement rows: the operation frame's
    // generated one, then Q1's.
    let [frame_requirement, post_requirement] = package.requirement_items() else {
        panic!(
            "exactly two requirement rows, the frame's and Q1's: {:?}",
            package.requirement_items()
        );
    };
    assert_eq!(
        node(&package, &frame_requirement.claim)
            .semantic_form
            .as_ref(),
        "frame"
    );
    assert_eq!(
        frame_requirement.occurrence.role,
        CheckedOccurrenceRole::Generated
    );
    assert_eq!(frame_requirement.occurrence.ordinal, 0);
    assert_eq!(
        frame_requirement.kind,
        filament_contract_model::CapabilityKind::OperationContract
    );
    assert_eq!(
        frame_requirement.extent,
        filament_contract_model::RequirementExtent::Bounded
    );
    let Some(filament_contract_model::RequirementRecord::OperationContract(frame_record)) =
        &frame_requirement.record
    else {
        panic!("the frame's bounded operation-contract row names its typed record");
    };
    assert_eq!(
        node(&package, &frame_record.node).semantic_form.as_ref(),
        "operation_contract"
    );
    assert_eq!(frame_record.result_bound, *result_type);
    assert!(!frame_record.invariant);
    assert_eq!(frame_record.operation.as_ref(), Some(&anchor.node_id));
    assert!(frame_record.model_objects.is_empty());
    assert!(frame_record.populations.is_empty());

    // The producer's bounded operation-contract request for Q1 carries the
    // exact record node that the strict reader joined into this typed row.
    assert_eq!(post_requirement.claim, post.node_id);
    assert_eq!(
        post_requirement.occurrence.role,
        CheckedOccurrenceRole::Claim
    );
    assert_eq!(post_requirement.occurrence.ordinal, 0);
    assert_eq!(
        post_requirement.kind,
        filament_contract_model::CapabilityKind::OperationContract
    );
    assert_eq!(
        post_requirement.extent,
        filament_contract_model::RequirementExtent::Bounded
    );
    let Some(filament_contract_model::RequirementRecord::OperationContract(record)) =
        &post_requirement.record
    else {
        panic!("Q1's bounded operation-contract row names its typed record");
    };
    let record_node = node(&package, &record.node);
    assert_eq!(record_node.semantic_form.as_ref(), "operation_contract");
    assert_eq!(
        record.result_bound, *result_type,
        "the record's result bound is the transition's Boolean result type"
    );
    assert_eq!(
        node(&package, &record.result_bound).semantic_form.as_ref(),
        "boolean",
        "the operation-contract result bound is Boolean"
    );
    assert!(!record.invariant, "Q1 is a postcondition, not an invariant");
    assert_eq!(record.operation.as_ref(), Some(&anchor.node_id));
    assert_eq!(record.model_objects, std::slice::from_ref(&owner.node_id));
    assert!(record.populations.is_empty());

    // The claim occurrence, and the source region it points at.
    assert_eq!(transition.occurrences.len(), 1);
    assert_eq!(transition.occurrences[0].role, CheckedOccurrenceRole::Claim);
    // The source states one `post` clause, so this is the first occurrence of
    // the Claim role on the node; ordinals count a role's repeats from zero.
    let ordinal = transition.occurrences[0].ordinal;
    assert_eq!(ordinal, 0, "the first Claim occurrence has ordinal 0");
    let rows: Vec<_> = package
        .source_map()
        .iter()
        .filter(|row| row.node_id == transition.node_id && row.role == CheckedOccurrenceRole::Claim)
        .collect();
    assert_eq!(rows.len(), 1, "one source row for the claim occurrence");
    assert_eq!(rows[0].ordinal, ordinal);
    let [region] = rows[0].regions.as_slice() else {
        panic!("one source region");
    };
    let body = "self.on";
    let clause = source.find("post Q1").expect("the post clause");
    let open = clause + source[clause..].find('{').expect("the clause body") + 1;
    let start = open + (source[open..].len() - source[open..].trim_start().len());
    assert_eq!(
        (region.start, region.end),
        (start as u64, (start + body.len()) as u64),
        "the region is the post clause body in the rendered source"
    );
    assert_eq!(&source[start..start + body.len()], body);
    assert_eq!(&*region.source.authority, "local");
    assert_eq!(
        &*region.source.identity,
        format!("source:{}", program.display())
    );
    // The post clause is the same claim occurrence at the same region.
    let post_row = package
        .source_map()
        .iter()
        .find(|row| row.node_id == post.node_id && row.role == CheckedOccurrenceRole::Claim)
        .expect("the post clause's claim row");
    assert_eq!(post_row.regions, rows[0].regions);

    // Read -> typed re-encode -> read: the public typed writer's output
    // admits again and the re-read carries the same typed graph (so the same
    // transition, subject, inputs, post and occurrences), the same source
    // rows and the same package name. Only what the writer guarantees is
    // asserted: that its bytes are a fixed point of read then write.
    let written = encode(&package);
    let again = read_back(&written, &[&document]);
    assert_eq!(again.graph(), package.graph());
    assert_eq!(again.source_map(), package.source_map());
    assert_eq!(again.checked_term_data(), package.checked_term_data());
    assert_eq!(again.requirement_items(), package.requirement_items());
    assert_eq!(again.name(), package.name());
    assert_eq!(encode(&again), written, "write/read/write is stable");
}

/// The package re-encoded by IR's public typed writer.
fn encode(read: &CheckedPackageV2) -> Vec<u8> {
    let operation_effects = read.operation_effects().map(|rows| {
        rows.map(|row| filament_contract_model::CheckedOperationEffectRow {
            document: row.document().into(),
            declaring: row.declaring().clone(),
            operation: row.operation().into(),
            effect: row.effect().clone(),
            provenance: row.provenance().clone(),
        })
        .collect::<Vec<_>>()
    });
    let schedulability_claims = read
        .schedulability_claims()
        .map(
            |claim| filament_contract_model::CheckedSchedulabilityClaimRow {
                declaration: claim.declaration().clone(),
                occurrence: claim.occurrence().ordinal,
                task_set: claim.task_set().into(),
                release_bindings: claim
                    .release_bindings()
                    .map(
                        |binding| filament_contract_model::CheckedSchedulabilityReleaseBinding {
                            task_name: binding.task_name().into(),
                            selected_model_identity: binding.selected_model_identity().into(),
                            operation_declaring_identity: binding
                                .operation_declaring_identity()
                                .clone(),
                            operation_member: binding.operation_member().into(),
                        },
                    )
                    .collect(),
                mode_switch_bindings: claim
                    .mode_switch_bindings()
                    .map(|binding| {
                        filament_contract_model::CheckedSchedulabilityModeSwitchBinding {
                            selected_model_identity: binding.selected_model_identity().into(),
                            operation_declaring_identity: binding
                                .operation_declaring_identity()
                                .clone(),
                            operation_member: binding.operation_member().into(),
                        }
                    })
                    .collect(),
            },
        )
        .collect::<Vec<_>>();
    filament_contract_model::encode_checked_package_v2_with_requirement_items(
        read.name(),
        read.lock(),
        &read.graph().to_owned_wire(),
        filament_contract_model::CheckedPackageSourceCorrespondenceRef {
            source_map: read.source_map(),
            refinement_step_rows: read.refinement_step_rows(),
        },
        CheckedPackageSidecarsRef {
            checked_term_data: read.checked_term_data(),
            temporal_bindings: None,
            temporal_clause_names: None,
            claim_names: read.claim_names(),
            operation_effects: operation_effects.as_deref(),
            operation_bodies: read.operation_body_rows(),
            schedulability_claims: (!schedulability_claims.is_empty())
                .then_some(schedulability_claims.as_slice()),
        },
        (!read.requirement_items().is_empty()).then_some(read.requirement_items()),
        read.capability_report(),
        read.diagnostics(),
        filament_canonical::Limits::new(1 << 24),
    )
    .expect("the typed writer encodes an admitted package")
}

/// Input order: a test-local copy of the Switch model whose `set` takes two
/// Boolean parameters, `flag` then `other`, is emitted (no file or digest committed) and the typed transition's
/// `inputs` aggregate names them in the declared order.
#[test]
fn the_typed_inputs_keep_the_declared_order_of_two_parameters() {
    let mut model: Value = serde_json::from_slice(&std::fs::read(SWITCH_MODEL).unwrap()).unwrap();
    let operation = &mut model["types"][0]["operations"][0];
    let mut second = operation["params"][0].clone();
    second["identity"] = json!("ix://test/orders/Switch/set/other");
    second["name"] = json!("other");
    let inputs = second["origin"]["generated"].as_object_mut().unwrap();
    inputs["generatorIdentity"] = json!("ix://test/orders/Switch/set/other");
    inputs["inputIdentities"] = json!(["ix://test/orders/Switch/set/other"]);
    operation["params"].as_array_mut().unwrap().push(second);
    let declared: Vec<String> = operation["params"]
        .as_array()
        .unwrap()
        .iter()
        .map(|param| param["name"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(declared, ["flag", "other"]);

    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("switch2.semantic-ir.json");
    let document = serde_json::to_vec(&model).unwrap();
    std::fs::write(&path, &document).unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[&path, Path::new(SWITCH_SOURCE)]));
    let bytes = emit(&Request::parse(&command).unwrap()).expect("the two-input form emits");
    let package = read_back(&bytes, &[&document]);
    let transition = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "transition")
        .expect("the transition");
    let CheckedTerm::Application { arguments, .. } = &transition.body else {
        panic!("a typed transition application");
    };
    let CheckedTerm::Binding { name, value, .. } = &arguments[2] else {
        panic!("the third binding");
    };
    assert_eq!(name.as_ref(), "inputs");
    let CheckedTerm::Aggregate { members, .. } = &**value else {
        panic!("inputs are an ordered aggregate");
    };
    let names: Vec<String> = members
        .iter()
        .map(|member| parameter_name(node(&package, target(member))))
        .collect();
    assert_eq!(names, declared, "the inputs keep the declared order");
}

/// Fail closed: the typed readback is not a fallback to a generic term. A
/// transition whose bindings are reordered, or whose claim occurrence is
/// another role, is refused by the strict reader instead of admitting as a
/// differently shaped term.
#[test]
fn a_malformed_switch_transition_is_refused_not_read_as_a_generic_term() {
    let model = Path::new(SWITCH_MODEL);
    let document = std::fs::read(model).unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[model, Path::new(SWITCH_SOURCE)]));
    let bytes = emit(&Request::parse(&command).unwrap()).unwrap();
    let wire: Value = serde_json::from_slice(&bytes).unwrap();
    let position = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["node_tag"] == "state" && node["semantic_form"] == "transition")
        .expect("the transition node");

    let refused = |mutate: &dyn Fn(&mut Value)| {
        let mut wire = wire.clone();
        mutate(&mut wire["semantic_graph"]["nodes"][position]);
        let bytes = serde_json::to_vec(&wire).unwrap();
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire["lock"]["required_features"].as_array().unwrap() {
            evidence.support_feature(feature.as_str().unwrap());
        }
        for (identity, document) in fsl_model_intake::package_input([document.as_slice()])
            .unwrap()
            .iter()
        {
            evidence
                .insert_domain_package_document(
                    identity.as_str(),
                    document.to_json_bytes().into_boxed_slice(),
                )
                .unwrap();
        }
        CheckedPackageV2::read(&bytes, CheckedPackageReadLimits::bounded(), &evidence)
    };
    // Control: the unmutated node admits through the same path.
    assert!(matches!(
        refused(&|_| {}),
        CheckedPackageV2ReadResult::Admitted(_)
    ));
    for (label, mutate) in [
        (
            "subject and inputs swapped",
            (&|node: &mut Value| node["body"]["arguments"].as_array_mut().unwrap().swap(1, 2))
                as &dyn Fn(&mut Value),
        ),
        (
            "claim occurrence replaced by a declaration",
            &|node: &mut Value| node["occurrences"][0]["role"] = json!("declaration"),
        ),
    ] {
        let result = refused(mutate);
        assert!(
            matches!(result, CheckedPackageV2ReadResult::Refused(_)),
            "{label}: {result:?}"
        );
    }
}

/// A source the producer refuses (its `model` is not supplied) writes no bytes
/// and fails with the refusing stage's nonzero exit code; a malformed command
/// line and an unreadable file fail the same way.
#[test]
fn a_refused_source_writes_nothing_and_exits_nonzero() {
    let directory = tempfile::tempdir().unwrap();
    let program = spine_model_source(directory.path());
    let mut stdout = Vec::new();
    let refusal = run(&with_name(&[&program]), &mut stdout).expect_err("the model is not supplied");
    assert!(matches!(refusal, Error::Producer(_)), "{refusal:?}");
    assert_ne!(refusal.exit_code(), 0);
    assert!(!refusal.to_string().is_empty());
    assert!(stdout.is_empty());

    for bad in [
        strings(&[]),
        strings(&["--package-name", PACKAGE_NAME, "--model"]),
        strings(&["--package-name", PACKAGE_NAME, "--bogus", "x"]),
        strings(&[
            "--package-name",
            PACKAGE_NAME,
            "--library",
            "no-equals",
            "x",
        ]),
        strings(&["--package-name", PACKAGE_NAME, "a.native", "b.native"]),
        strings(&["a.native"]),
    ] {
        let refusal = run(&bad, &mut stdout).expect_err("a malformed command line");
        assert!(matches!(refusal, Error::Usage), "{bad:?}: {refusal:?}");
        assert_ne!(refusal.exit_code(), 0);
    }
    let missing = run(
        &strings(&[
            "--package-name",
            PACKAGE_NAME,
            "/nonexistent/emit-checked-v2.native",
        ]),
        &mut stdout,
    )
    .expect_err("an unreadable file");
    assert!(matches!(missing, Error::Read { .. }), "{missing:?}");
    assert_ne!(missing.exit_code(), 0);
    assert!(stdout.is_empty());
}

/// The ceiling: a source of exactly the source-size ceiling emits, one byte
/// more is the producer's size refusal (exit 22, no bytes, without the
/// producer's `--limit` hint, which names a flag this tool lacks); an
/// over-ceiling domain package or library file is an explicit refusal naming
/// the file, exit 20, never truncated.
#[test]
fn the_size_ceiling_is_exact_and_over_cap_inputs_refuse_explicitly() {
    use fsl_foundation::source::MAX_SOURCE_BYTES;
    let directory = tempfile::tempdir().unwrap();
    let mut text = std::fs::read_to_string("tests/fixtures/spine-compile.native").unwrap();
    assert!(text.len() < MAX_SOURCE_BYTES);
    text.push('\n');
    text.push_str(&" ".repeat(MAX_SOURCE_BYTES - text.len()));
    assert_eq!(text.len(), MAX_SOURCE_BYTES);
    let program = directory.path().join("at-cap.native");
    std::fs::write(&program, &text).unwrap();
    let mut stdout = Vec::new();
    run(&with_name(&[&program]), &mut stdout).expect("a source at the ceiling emits");
    assert!(!stdout.is_empty());

    let over = directory.path().join("over-cap.native");
    std::fs::write(&over, format!("{text} ")).unwrap();
    let mut refused = Vec::new();
    let refusal = run(&with_name(&[&over]), &mut refused).expect_err("one byte over the ceiling");
    assert!(matches!(refusal, Error::Producer(_)), "{refusal:?}");
    assert_eq!(refusal.exit_code(), 22, "{refusal}");
    assert!(!refusal.to_string().contains("--limit"), "{refusal}");
    assert!(refused.is_empty());

    let model = directory.path().join("big.semantic-ir.json");
    std::fs::write(&model, vec![b' '; MAX_SOURCE_BYTES + 1]).unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[&model, &program]));
    let refusal = run(&command, &mut refused).expect_err("an over-cap model file");
    assert!(matches!(refusal, Error::TooLarge { .. }), "{refusal:?}");
    assert_eq!(refusal.exit_code(), 20);
    assert!(
        refusal.to_string().contains("big.semantic-ir.json"),
        "{refusal}"
    );
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--library"]);
    command.push(OsString::from(format!("lib={}", model.display())));
    command.extend(args(&[&program]));
    let refusal = run(&command, &mut refused).expect_err("an over-cap library file");
    assert!(matches!(refusal, Error::TooLarge { .. }), "{refusal:?}");
    assert!(refused.is_empty());
}

/// Accepted execution points (FR-104-AC-15) supplied with
/// `--execution-points` reach the emitted state clause, the bytes differ from
/// the point-free emission, and IR's strict reader admits them; an unknown
/// clause, a clause kind that does not accept the point and a malformed file
/// each write no bytes and exit nonzero.
#[test]
fn accepted_execution_points_are_emitted_and_bad_points_refuse() {
    let model = Path::new("examples/switch-transition/switch.semantic-ir.json");
    let program = Path::new("examples/switch-transition/switch.native");
    let document = std::fs::read(model).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let points = |text: &str| {
        let file = directory.path().join(format!("points-{:x}.json", {
            use std::hash::{Hash, Hasher};
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            text.hash(&mut hasher);
            hasher.finish()
        }));
        std::fs::write(&file, text).unwrap();
        file
    };
    let command = |extra: &[&Path]| {
        let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
        command.extend(args(&[model]));
        for file in extra {
            command.extend(strings(&["--execution-points"]));
            command.extend(args(&[file]));
        }
        command.extend(args(&[program]));
        command
    };

    let plain = emit(&Request::parse(&command(&[])).unwrap()).expect("point-free emits");
    let accepted = points(r#"{"Q1": {"kind": "post", "operation": "set"}}"#);
    let mut stdout = Vec::new();
    run(&command(&[&accepted]), &mut stdout).expect("the accepted point emits");
    assert_ne!(stdout, plain, "the point changes the emitted bytes");
    read_back(&stdout, &[&document]);
    let wire: Value = serde_json::from_slice(&stdout).unwrap();
    let clause = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["semantic_form"] == "state_clause")
        .expect("the state clause node");
    assert_eq!(
        clause["body"]["operation"]["member"]["execution_point"],
        json!({"kind": "post", "operation": "set"}),
    );
    let bare: Value = serde_json::from_slice(&plain).unwrap();
    assert!(bare["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "state_clause")
        .all(|node| node["body"]["operation"]["member"]["execution_point"].is_null()));

    // (file text, refused by the checker rather than by the points reader)
    for (text, producer) in [
        (
            r#"{"NotAClause": {"kind": "post", "operation": "set"}}"#,
            true,
        ),
        (r#"{"Q1": {"kind": "pre", "operation": "set"}}"#, true),
        (
            r#"{"Q1": {"kind": "post", "operation": "not a name!"}}"#,
            true,
        ),
        (r#"{"Q1": {"kind": "sideways"}}"#, false),
        (
            r#"{"Q1": {"kind": "post", "operation": "set"}, "Q1": {"kind": "post", "operation": "set"}}"#,
            false,
        ),
        ("{}", false),
        (
            r#"{"Q1": {"kind": "post", "operation": "set", "extra": 1}}"#,
            false,
        ),
        ("not json", false),
    ] {
        let mut refused = Vec::new();
        let refusal = run(&command(&[&points(text)]), &mut refused).expect_err(text);
        if producer {
            assert!(matches!(refusal, Error::Producer(_)), "{text}: {refusal:?}");
        } else {
            assert!(
                matches!(refusal, Error::Points { .. }),
                "{text}: {refusal:?}"
            );
            assert_eq!(refusal.exit_code(), 20, "{text}");
        }
        assert_ne!(refusal.exit_code(), 0);
        assert!(refused.is_empty(), "{text}");
    }
}

/// Several accepted points in one file each reach their own clause: the
/// example source plus a second clause, both over operation `set`.
#[test]
fn several_accepted_execution_points_each_reach_their_clause() {
    let model = Path::new("examples/switch-transition/switch.semantic-ir.json");
    let document = std::fs::read(model).unwrap();
    let source = switch_source() + "pre Q0 using v on M::Switch::set { true }\n";
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("two-clauses.native");
    std::fs::write(&program, source).unwrap();
    let file = directory.path().join("points.json");
    std::fs::write(
        &file,
        r#"{"Q0": {"kind": "pre", "operation": "set"}, "Q1": {"kind": "post", "operation": "set"}}"#,
    )
    .unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[model]));
    command.extend(strings(&["--execution-points"]));
    command.extend(args(&[&file, &program]));
    let mut stdout = Vec::new();
    run(&command, &mut stdout).expect("both points emit");
    read_back(&stdout, &[&document]);
    let wire: Value = serde_json::from_slice(&stdout).unwrap();
    let mut points: Vec<String> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "state_clause")
        .map(|node| node["body"]["operation"]["member"]["execution_point"].to_string())
        .collect();
    points.sort();
    let mut expected = vec![
        json!({"kind": "pre", "operation": "set"}).to_string(),
        json!({"kind": "post", "operation": "set"}).to_string(),
    ];
    expected.sort();
    assert_eq!(points, expected, "each clause carries its own point");
}

/// A points file over the file ceiling is an explicit refusal naming it
/// (exit 20), never truncated.
#[test]
fn an_over_cap_points_file_is_refused_explicitly() {
    use fsl_foundation::source::MAX_SOURCE_BYTES;
    let directory = tempfile::tempdir().unwrap();
    let points = directory.path().join("big-points.json");
    std::fs::write(&points, vec![b' '; MAX_SOURCE_BYTES + 1]).unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[Path::new(
        "examples/switch-transition/switch.semantic-ir.json",
    )]));
    command.extend(strings(&["--execution-points"]));
    command.extend(args(&[&points]));
    command.extend(args(&[Path::new(
        "examples/switch-transition/switch.native",
    )]));
    let mut stdout = Vec::new();
    let refusal = run(&command, &mut stdout).expect_err("an over-cap points file");
    assert!(matches!(refusal, Error::TooLarge { .. }), "{refusal:?}");
    assert_eq!(refusal.exit_code(), 20);
    assert!(refusal.to_string().contains("big-points.json"), "{refusal}");
    assert!(stdout.is_empty());
}

/// FR-058-AC-1: the FSL-owned `adjust` operation of the switch example
/// carries a precondition `P1` and a postcondition `Q2`; accepted execution
/// points bind each to `adjust`, the emitted package reads back, and the
/// state clause nodes carry exactly those two points.
#[test]
fn the_adjust_operation_emits_distinct_pre_and_post_clauses_with_their_points() {
    let model = Path::new(SWITCH_MODEL);
    let program = Path::new("examples/switch-transition/adjust.native");
    let document = std::fs::read(model).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("points.json");
    std::fs::write(
        &file,
        r#"{"P1": {"kind": "pre", "operation": "adjust"}, "Q2": {"kind": "post", "operation": "adjust"}}"#,
    )
    .unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[model]));
    command.extend(strings(&["--execution-points"]));
    command.extend(args(&[&file, program]));
    let mut stdout = Vec::new();
    run(&command, &mut stdout).expect("the adjust clauses emit");
    read_back(&stdout, &[&document]);
    let wire: Value = serde_json::from_slice(&stdout).unwrap();
    let mut points: Vec<String> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "state_clause")
        .map(|node| node["body"]["operation"]["member"]["execution_point"].to_string())
        .collect();
    points.sort();
    let mut expected = vec![
        json!({"kind": "pre", "operation": "adjust"}).to_string(),
        json!({"kind": "post", "operation": "adjust"}).to_string(),
    ];
    expected.sort();
    assert_eq!(
        points, expected,
        "P1 is the pre point and Q2 the post point"
    );
}

/// Emit the switch `adjust` source with only `points` bound and return the
/// execution point (`null` when unbound) of every state clause node, sorted.
fn adjust_points_with_only(points: &str) -> Vec<String> {
    let model = Path::new(SWITCH_MODEL);
    let program = Path::new("examples/switch-transition/adjust.native");
    let document = std::fs::read(model).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("points.json");
    std::fs::write(&file, points).unwrap();
    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[model]));
    command.extend(strings(&["--execution-points"]));
    command.extend(args(&[&file, program]));
    let mut stdout = Vec::new();
    run(&command, &mut stdout).expect("the bound clause emits");
    read_back(&stdout, &[&document]);
    let wire: Value = serde_json::from_slice(&stdout).unwrap();
    let mut points: Vec<String> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "state_clause")
        .map(|node| node["body"]["operation"]["member"]["execution_point"].to_string())
        .collect();
    points.sort();
    points
}

/// FR-058-AC-1: binding only the precondition point `P1` emits a package that
/// reads back with that point on the precondition clause and none on the
/// postcondition clause.
#[test]
fn binding_only_the_precondition_point_emits_and_reads_back() {
    assert_eq!(
        adjust_points_with_only(r#"{"P1": {"kind": "pre", "operation": "adjust"}}"#),
        vec![
            "null".to_string(),
            json!({"kind": "pre", "operation": "adjust"}).to_string(),
        ],
    );
}

/// FR-058-AC-1: binding only the postcondition point `Q2` emits a package that
/// reads back with that point on the postcondition clause and none on the
/// precondition clause.
#[test]
fn binding_only_the_postcondition_point_emits_and_reads_back() {
    assert_eq!(
        adjust_points_with_only(r#"{"Q2": {"kind": "post", "operation": "adjust"}}"#),
        vec![
            "null".to_string(),
            json!({"kind": "post", "operation": "adjust"}).to_string(),
        ],
    );
}

/// FR-337-AC-15 through the command line: a `--clock-selections` entry that
/// names a `temporal` clause by its authored name is joined to the parsed
/// clause before S3, so a `duration` window written in the model's `s` and
/// `ms` emits both bounds in the selected clock unit, `past[0 M::s, 300000
/// M::ms]` as `0` and `300000` of `M::ms`.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn a_clock_selection_by_clause_name_converts_a_duration_window_to_the_clock_unit() {
    let directory = tempfile::tempdir().unwrap();
    let mut document: Value =
        serde_json::from_slice(crate::support::spine_model::DOCUMENT).expect("the fixture is JSON");
    let origin = document["types"][0]["origin"].clone();
    let time = "ix://acme/orders/dimension/Time";
    let second = "ix://acme/orders/unit/s";
    let millisecond = "ix://acme/orders/unit/ms";
    document["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    document["units"] = json!([
        {"identity": second, "name": "s", "dimension": time, "scale": "1", "offset": "0",
         "origin": origin},
        {"identity": millisecond, "name": "ms", "dimension": time, "target": second,
         "scale": "1/1000", "offset": "0", "origin": origin},
    ]);
    let model = directory.path().join("model.semantic-ir.json");
    std::fs::write(&model, serde_json::to_vec(&document).unwrap()).unwrap();
    let source = directory.path().join("window.native");
    std::fs::write(
        &source,
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
         model M = \"acme/orders\";\n\
         record Sample { v: Int[0, 9]; }\n\
         temporal Window using t over (e: Sample) clock \"plant-ms\" on origin \
         { always[0,3] (count over past[0 M::s, 300000 M::ms] >= 1) }\n",
    )
    .unwrap();
    let clocks = directory.path().join("clocks.json");
    std::fs::write(
        &clocks,
        json!({"Window": {"kind": "timestamped_event", "timestamp_unit": millisecond}}).to_string(),
    )
    .unwrap();

    let mut command = strings(&["--package-name", PACKAGE_NAME, "--model"]);
    command.extend(args(&[&model]));
    command.extend(strings(&["--clock-selections"]));
    command.extend(args(&[&clocks, &source]));
    let mut stdout = Vec::new();
    run(&command, &mut stdout).unwrap_or_else(|error| panic!("the window emits: {error}"));

    let wire: Value = serde_json::from_slice(&stdout).expect("the package is JSON");
    let nodes = wire["semantic_graph"]["nodes"].as_array().expect("nodes");
    let [aggregate] = nodes
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one aggregate node");
    };
    let members = aggregate["body"]["arguments"][0]["members"]
        .as_array()
        .expect("members");
    for (name, value) in [("lower", "0"), ("upper", "300000")] {
        let bound = &members
            .iter()
            .find(|member| member["name"] == name)
            .unwrap_or_else(|| panic!("a binding {name}"))["value"];
        assert_eq!(bound["value"], value, "{name}");
        assert_eq!(
            bound["type"]["path"],
            json!(["scalar_type", "unit", millisecond]),
            "{name}"
        );
    }
}
