// SPDX-License-Identifier: AGPL-3.0-or-later
//! Corpus consumers for the evidence and lineage contracts decided in STD-778.

use std::collections::{BTreeMap, BTreeSet};

use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use super::{Execution, Failure, Inputs, Partition};
use crate::qualification::InputKind;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Identity {
    kind: String,
    name: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Edge {
    relation: String,
    from: Identity,
    to: Identity,
    scope: String,
    provenance: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Attachment {
    format: String,
    nodes: Vec<Identity>,
    edges: Vec<Edge>,
}

type Key = (String, String);

fn key(identity: &Identity) -> Key {
    (identity.kind.clone(), identity.name.clone())
}

fn pair_allowed(relation: &str, from: &str, to: &str) -> bool {
    match relation {
        "derived-from" => {
            matches!(from, "claim" | "evidence" | "package")
                && matches!(
                    to,
                    "assumption" | "claim" | "clause" | "source-document" | "artifact" | "evidence"
                )
        }
        "evaluates" => from == "run" && to == "semantic-subject",
        "implements" => from == "implementation" && matches!(to, "clause" | "claim"),
        "generated-by" => {
            (from == "run" && to == "method-provider")
                || (matches!(from, "artifact" | "evidence") && to == "run")
        }
        "replays" => from == "run" && to == "run",
        "supports" | "contradicts" => from == "evidence" && to == "claim",
        "decides" => from == "decision" && to == "claim",
        _ => false,
    }
}

fn refusal(code: &'static str, cause: &'static str, member: String) -> Value {
    json!({"code":code,"cause":cause,"member":member})
}

fn decode_refusal(member: impl Into<String>) -> Value {
    refusal("qualification_input", "corpus-decode", member.into())
}

fn derived_path(start: &Key, target: &Key, edges: &BTreeMap<Key, Vec<Key>>) -> bool {
    let mut pending = vec![start.clone()];
    let mut visited = BTreeSet::new();
    while let Some(current) = pending.pop() {
        if &current == target {
            return true;
        }
        if visited.insert(current.clone()) {
            pending.extend(edges.get(&current).into_iter().flatten().cloned());
        }
    }
    false
}

/// Evaluate one strict evidence attachment and preserve the standard's
/// document-order refusal point.
#[implements("FSpec-FR-310-AC-4", "FSpec-FR-310-AC-5", "FSpec-FR-310-AC-6")]
fn attach(request: Attachment) -> Value {
    if request.format != "evidence-attachment/1" {
        return decode_refusal("/format");
    }
    const KINDS: &[&str] = &[
        "source-document",
        "package",
        "model-binding",
        "clause",
        "claim",
        "assumption",
        "semantic-subject",
        "implementation",
        "method-provider",
        "run",
        "artifact",
        "evidence",
        "decision",
    ];
    let mut nodes = BTreeSet::new();
    let mut claims = BTreeMap::new();
    for (index, node) in request.nodes.iter().enumerate() {
        if !KINDS.contains(&node.kind.as_str()) || node.name.trim().is_empty() {
            return decode_refusal(format!("/nodes/{index}"));
        }
        let identity = key(node);
        if !nodes.insert(identity.clone()) {
            return refusal(
                "invalid_evidence_attachment",
                "duplicate-identity",
                format!("/nodes/{index}"),
            );
        }
        if node.kind == "claim" {
            claims.insert(node.name.clone(), identity);
        }
    }

    let mut derived = BTreeMap::<Key, Vec<Key>>::new();
    let mut generated = BTreeSet::<Key>::new();
    let mut supported = BTreeMap::<Key, BTreeSet<Key>>::new();
    let mut decided = BTreeMap::<Key, BTreeSet<Key>>::new();
    for (index, edge) in request.edges.iter().enumerate() {
        const RELATIONS: &[&str] = &[
            "derived-from",
            "evaluates",
            "implements",
            "generated-by",
            "replays",
            "supports",
            "contradicts",
            "decides",
        ];
        if !RELATIONS.contains(&edge.relation.as_str()) {
            return refusal(
                "invalid_evidence_attachment",
                "unsupported-relation",
                format!("/edges/{index}/relation"),
            );
        }
        for (identity, member) in [(&edge.from, "from"), (&edge.to, "to")] {
            if !nodes.contains(&key(identity)) {
                return refusal(
                    "invalid_evidence_attachment",
                    "unknown-identity",
                    format!("/edges/{index}/{member}"),
                );
            }
        }
        if !pair_allowed(&edge.relation, &edge.from.kind, &edge.to.kind) {
            return refusal(
                "invalid_evidence_attachment",
                "kind-mismatch",
                format!("/edges/{index}/to"),
            );
        }
        if edge.scope.trim().is_empty() || edge.provenance.trim().is_empty() {
            return refusal(
                "qualification_input",
                "corpus-decode",
                format!("/edges/{index}"),
            );
        }
        let from = key(&edge.from);
        let to = key(&edge.to);
        match edge.relation.as_str() {
            "derived-from" => derived.entry(from).or_default().push(to),
            "generated-by" if edge.from.kind == "evidence" && edge.to.kind == "run" => {
                generated.insert(from);
            }
            "supports" => supported.entry(to).or_default().insert(from),
            "decides" => decided.entry(to).or_default().insert(from),
            _ => {}
        }
    }

    let claims = claims
        .into_iter()
        .map(|(name, claim)| {
            let evidence = supported
                .get(&claim)
                .into_iter()
                .flatten()
                .filter(|identity| {
                    generated.contains(*identity) && !derived_path(identity, &claim, &derived)
                })
                .cloned()
                .collect::<Vec<_>>();
            if evidence.is_empty() {
                return json!({"claim":{"kind":"claim","name":name},"state":"unresolved","reason":"no-independent-evidence"});
            }
            let Some(decision) = decided.get(&claim).and_then(|items| items.first()) else {
                return json!({"claim":{"kind":"claim","name":name},"state":"unresolved","reason":"no-decision"});
            };
            json!({
                "claim":{"kind":"claim","name":name},
                "state":"discharged",
                "decision":{"kind":"decision","name":decision.1},
                "evidence":evidence.iter().map(|item| json!({"kind":"evidence","name":item.1})).collect::<Vec<_>>(),
            })
        })
        .collect::<Vec<_>>();
    json!({"format":"evidence-attachment-result/1","claims":claims})
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Transform {
    identity: String,
    #[serde(default)]
    options: serde_json::Map<String, Value>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Revision {
    id: String,
    parent: Option<String>,
    run: String,
    transformation: Option<Transform>,
    #[serde(default)]
    assignments: Vec<Assignment>,
    domain_valid: bool,
    failure: String,
    redacted: Vec<String>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Assignment {
    name: String,
    value: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Lineage {
    format: String,
    claim: String,
    revisions: Vec<Revision>,
}

#[implements("FSpec-FR-312-AC-4", "FSpec-FR-312-AC-5", "FSpec-FR-312-AC-6")]
fn lineage(request: Lineage) -> Value {
    if request.format != "counterexample-lineage/1" || request.claim.trim().is_empty() {
        return decode_refusal("/format");
    }
    let mut prior = BTreeMap::<String, &Revision>::new();
    let mut ids = Vec::with_capacity(request.revisions.len());
    let mut limitations = Vec::new();
    for (index, revision) in request.revisions.iter().enumerate() {
        let path = format!("/revisions/{index}");
        if revision.id.trim().is_empty() || revision.run.trim().is_empty() {
            return decode_refusal(format!("{path}/id"));
        }
        if index == 0 {
            if revision.parent.is_some() || revision.transformation.is_some() {
                return refusal(
                    "invalid_counterexample_lineage",
                    "unknown-parent",
                    format!("{path}/parent"),
                );
            }
        } else {
            let Some(parent_id) = revision
                .parent
                .as_deref()
                .filter(|id| prior.contains_key(*id))
            else {
                return refusal(
                    "invalid_counterexample_lineage",
                    "unknown-parent",
                    format!("{path}/parent"),
                );
            };
            let parent = prior[parent_id];
            let Some(transform) = revision.transformation.as_ref() else {
                return refusal(
                    "invalid_counterexample_lineage",
                    "unknown-parent",
                    format!("{path}/transformation"),
                );
            };
            if !matches!(
                transform.identity.as_str(),
                "shrink" | "normalize" | "translate" | "redact" | "replay"
            ) {
                return decode_refusal(format!("{path}/transformation/identity"));
            }
            if transform.identity != "redact" && !revision.domain_valid {
                return refusal(
                    "invalid_counterexample_lineage",
                    "domain-invalid",
                    format!("{path}/domain_valid"),
                );
            }
            if revision.failure != parent.failure {
                return refusal(
                    "invalid_counterexample_lineage",
                    "verdict-changed",
                    format!("{path}/failure"),
                );
            }
            if !revision.redacted.is_empty() {
                limitations.push(json!({
                    "claims":[request.claim],
                    "fields":revision.redacted,
                    "revision":revision.id,
                }));
            }
        }
        if prior.insert(revision.id.clone(), revision).is_some() {
            return decode_refusal(format!("{path}/id"));
        }
        ids.push(revision.id.clone());
        if revision
            .assignments
            .iter()
            .any(|assignment| assignment.name.trim().is_empty() || assignment.value.is_empty())
        {
            return decode_refusal(format!("{path}/assignments"));
        }
    }
    let replay_qualified = limitations.is_empty();
    json!({"format":"counterexample-lineage-result/1","claim":request.claim,"revisions":ids,"limitations":limitations,"replay_qualified":replay_qualified})
}

fn parse_input<T: for<'de> Deserialize<'de>>(inputs: &Inputs<'_>) -> Result<(&str, T), Failure> {
    let (file, bytes) = inputs.one(InputKind::Input)?;
    let value = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode(&file.path, message))?;
    let request = serde_json::from_value(value)
        .map_err(|error| Failure::decode(&file.path, error.to_string()))?;
    Ok((&file.path, request))
}

pub(super) fn attach_evidence(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (_, request) = parse_input::<Attachment>(inputs)?;
    Ok(Execution {
        actual: fsl_command::unique_json::Deep::new(attach(request)),
        bytes: None,
        partition: Partition::Result,
    })
}

pub(super) fn counterexample_lineage(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (_, request) = parse_input::<Lineage>(inputs)?;
    Ok(Execution {
        actual: fsl_command::unique_json::Deep::new(lineage(request)),
        bytes: None,
        partition: Partition::Result,
    })
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Renderer {
    form: String,
    profile: String,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ViewRequest {
    format: String,
    package: Value,
    view: String,
    subject: Value,
    traversal: Option<String>,
    filter: Option<String>,
    projection: Option<String>,
    bound: u64,
    renderer: Renderer,
}

fn view_refusal(cause: &'static str, member: &'static str, value: Value) -> Execution {
    Execution {
        actual: fsl_command::unique_json::Deep::new(json!({
            "code":"invalid_view_request",
            "cause":cause,
            "member":member,
            "value":value,
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

fn source_regions(emission: &fsl_package::Emission, node: &filament_exact::NodeKey) -> Value {
    Value::Array(
        emission
            .source_map()
            .occurrences(node)
            .map(|(occurrence, regions)| {
                json!({
                    "occurrence":occurrence.to_string(),
                    "regions":regions.iter().filter_map(|region| serde_json::to_value(region).ok()).collect::<Vec<_>>(),
                })
            })
            .collect(),
    )
}

fn contains_json(container: &Value, sought: &Value) -> bool {
    if container == sought {
        return true;
    }
    match container {
        Value::Array(items) => items.iter().any(|item| contains_json(item, sought)),
        Value::Object(members) => members.values().any(|item| contains_json(item, sought)),
        _ => false,
    }
}

fn render_refusal(cause: fsl_inspect::RenderCause) -> Execution {
    let code = filament_semantic_value::catalog::CatalogCoded::catalog_code(&cause);
    let fields =
        filament_semantic_value::catalog::CatalogCoded::catalog_fields(&cause).unwrap_or_default();
    Execution {
        actual: fsl_command::unique_json::Deep::new(json!({
            "code":code.code(),
            "cause":code.cause(),
            "details":fields,
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

/// Read a native source into the producer's checked package, then select and
/// render the requested typed fsl-inspect view.
#[implements("FSpec-FR-304-AC-4", "FSpec-FR-304-AC-5", "FSpec-FR-304-AC-6")]
pub(super) fn view(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (request_file, request_bytes) = inputs.one(InputKind::Input)?;
    let request_value = fsl_command::unique_json::read(request_bytes)
        .map_err(|message| Failure::decode(&request_file.path, message))?;
    let request: ViewRequest = serde_json::from_value(request_value.clone())
        .map_err(|error| Failure::decode(&request_file.path, error.to_string()))?;
    if request.format != "view-request/1" {
        return Err(Failure::decode(
            &request_file.path,
            "expected view-request/1",
        ));
    }
    if !matches!(
        request.view.as_str(),
        "package" | "node" | "outcome" | "counterexample" | "trace" | "state-graph"
    ) {
        return Ok(view_refusal(
            "unknown-view-kind",
            "/view",
            json!(request.view),
        ));
    }
    if request.bound == 0 {
        return Ok(view_refusal(
            "invalid-bound",
            "/bound",
            json!(request.bound),
        ));
    }
    if request.traversal.is_some() || request.filter.is_some() || request.projection.is_some() {
        return Err(Failure::decode(
            &request_file.path,
            "the package and node views currently admit only their default query selectors",
        ));
    }
    if request.renderer.profile.is_empty() {
        return Err(Failure::decode(
            &request_file.path,
            "renderer profile must be nonempty",
        ));
    }
    let form = match request.renderer.form.as_str() {
        "json" => fsl_inspect::RenderForm::Json,
        "text" => fsl_inspect::RenderForm::Text,
        "dot" => fsl_inspect::RenderForm::Dot,
        _ => {
            return Err(Failure::decode(
                &request_file.path,
                "renderer form is outside the closed set",
            ));
        }
    };
    let (source, source_bytes) = inputs.one(InputKind::Source)?;
    let identity =
        fsl_foundation::SourceIdentity::new("agent-ix", format!("qualification:{}", source.path));
    let cancel = fsl_replay::Cancel::new();
    let limits = fsl_replay::spine::SpineLimits::default();
    let parsed = fsl_replay::spine::parse(
        &fsl_replay::spine::ParseRequest {
            source: &identity,
            path: &source.path,
            bytes: source_bytes,
        },
        limits.source,
        &cancel,
    )
    .map_err(|error| Failure::decode(&source.path, error.to_string()))?;
    let packages = fsl_semantics::model::intake::package_input(inputs.models())
        .map_err(|error| Failure::decode("/input/files", error.to_string()))?;
    let admitted = fsl_replay::spine::select(parsed.value(), &packages, limits.model, &cancel)
        .map_err(|error| Failure::decode("/input/files", error.to_string()))?;
    let checked = fsl_replay::spine::check(
        parsed.value(),
        "qualification".to_owned(),
        admitted.value(),
        &fsl_replay::spine::DependencyInput::default(),
        limits,
        &cancel,
    )
    .map_err(|error| Failure::decode(&source.path, error.to_string()))?;
    let emitted = fsl_replay::spine::package(checked.value(), limits.package, &cancel)
        .map_err(|error| Failure::decode(&source.path, error.to_string()))?
        .into_value();
    let package_value: Value = serde_json::from_slice(emitted.package().bytes())
        .map_err(|error| Failure::decode(&source.path, error.to_string()))?;
    if !contains_json(&package_value, &request.package) {
        return Ok(view_refusal(
            "unknown-view-subject",
            "/subject",
            request.subject,
        ));
    }
    let sources = fsl_inspect::RenderSources::from_sources(emitted.sources().iter().cloned())
        .with_source_map(alloc::sync::Arc::new(
            emitted.emission().source_map().clone(),
        ));
    let inspection = fsl_inspect::inspect_package(
        checked.value().package(),
        emitted.emission(),
        fsl_inspect::InspectLimits::default(),
        &cancel,
    );
    let mut view = match inspection {
        Ok(view) => view.into_value(),
        Err(fsl_foundation::diagnostic::StageFailure::Refused(cause)) => {
            if matches!(cause, fsl_inspect::InspectCause::UnknownNode { .. }) {
                return Ok(view_refusal(
                    "unknown-view-subject",
                    "/subject",
                    request.subject,
                ));
            }
            return Err(Failure::decode("/subject", cause.to_string()));
        }
        Err(error) => return Err(Failure::decode("/subject", error.to_string())),
    };
    if request.view != "package" {
        return Ok(view_refusal(
            "unknown-view-subject",
            "/subject",
            request.subject,
        ));
    }
    if request.subject != request.package {
        return Ok(view_refusal(
            "unknown-view-subject",
            "/subject",
            request.subject,
        ));
    }
    let fsl_inspect::View::Package(package_view) = &mut view else {
        return Err(Failure::decode(
            "/view",
            "package inspection returned another view kind",
        ));
    };
    let limit = usize::try_from(request.bound).unwrap_or(usize::MAX);
    let complete = package_view.exports.len() <= limit;
    let omitted = package_view
        .exports
        .iter()
        .skip(limit)
        .map(|node| json!({"kind":"node","name":node.key().to_string()}))
        .collect::<Vec<_>>();
    let mut regions = serde_json::Map::new();
    for node in package_view.exports.iter().take(limit) {
        regions.insert(
            node.key().to_string(),
            source_regions(emitted.emission(), &node.key()),
        );
    }
    package_view.exports.truncate(limit);
    package_view.dependencies.clear();
    package_view.model_selections = &[];
    package_view.requirements.clear();
    package_view.capability_report = &[];
    let rendered = match fsl_inspect::render_view(
        &view,
        form,
        &sources,
        fsl_replay::RenderLimits::default(),
        &cancel,
    ) {
        Ok(rendered) => rendered,
        Err(fsl_foundation::diagnostic::StageFailure::Refused(cause)) => {
            return Ok(render_refusal(cause));
        }
        Err(error) => return Err(Failure::decode("/bound", error.to_string())),
    };
    let bytes = rendered.bytes().to_vec();
    Ok(Execution {
        actual: fsl_command::unique_json::Deep::new(json!({
            "format":"view-result/1",
            "complete":complete,
            "rendered":rendered.as_str(),
            "regions":regions,
            "omitted":omitted,
        })),
        bytes: Some(bytes),
        partition: if complete {
            Partition::Result
        } else {
            Partition::Incomplete
        },
    })
}

#[cfg(test)]
mod tests {
    use super::{attach, lineage, view, Attachment, Lineage};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn run_view(
        view_kind: &str,
        subject: Value,
        form: &str,
        bound: u64,
    ) -> Result<super::super::Execution, super::super::Failure> {
        const SOURCE: &[u8] = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\ntype Digit = Int[0, 9];\nfunction first using v(x: Digit): Digit pure { x }\nfunction second using v(x: Digit): Digit pure { x }\n";
        let input_file = super::super::InputFile {
            kind: super::super::InputKind::Input,
            path: "inputs/view.json".to_owned(),
        };
        let source_file = super::super::InputFile {
            kind: super::super::InputKind::Source,
            path: "inputs/native.native".to_owned(),
        };
        let request = serde_json_canonicalizer::to_vec(&json!({
            "format":"view-request/1",
            "package":"qualification",
            "view":view_kind,
            "subject":subject,
            "traversal":null,
            "filter":null,
            "projection":null,
            "bound":bound,
            "renderer":{"form":form,"profile":"filament.inspect-view/v1"},
        }))
        .unwrap();
        let inputs = super::super::Inputs {
            files: vec![(&input_file, request), (&source_file, SOURCE.to_vec())],
            unreadable_bytes: Vec::new(),
        };
        view(&inputs)
    }

    fn attachment(cycle: bool, mismatch: bool) -> Attachment {
        let mut value = json!({
            "format":"evidence-attachment/1",
            "nodes":[
                {"kind":"claim","name":"c1"},
                {"kind":"evidence","name":"e1"},
                {"kind":"run","name":"r1"},
                {"kind":"decision","name":"d1"}
            ],
            "edges":[
                {"relation":"generated-by","from":{"kind":"evidence","name":"e1"},"to":{"kind":"run","name":"r1"},"scope":"c1","provenance":"fixture"},
                {"relation":"supports","from":{"kind":"evidence","name":"e1"},"to":{"kind":"claim","name":"c1"},"scope":"c1","provenance":"fixture"},
                {"relation":"decides","from":{"kind":"decision","name":"d1"},"to":{"kind":"claim","name":"c1"},"scope":"c1","provenance":"fixture"}
            ]
        });
        if cycle {
            value["nodes"]
                .as_array_mut()
                .unwrap()
                .push(json!({"kind":"artifact","name":"a1"}));
            value["edges"].as_array_mut().unwrap().push(json!({"relation":"derived-from","from":{"kind":"evidence","name":"e1"},"to":{"kind":"claim","name":"c1"},"scope":"c1","provenance":"fixture"}));
        }
        if mismatch {
            value["edges"][0]["to"]["kind"] = Value::String("claim".to_owned());
        }
        serde_json::from_value(value).unwrap()
    }

    #[test]
    #[trace("FSpec-FR-310-AC-4")]
    fn attachment_discharges_only_independently_generated_evidence() {
        let result = attach(attachment(false, false));
        assert_eq!(result["format"], "evidence-attachment-result/1");
        assert_eq!(result["claims"][0]["state"], "discharged");
        assert_eq!(result["claims"][0]["evidence"][0]["name"], "e1");
        let unresolved = attach(attachment(true, false));
        assert_eq!(unresolved["claims"][0]["reason"], "no-independent-evidence");
    }

    #[test]
    #[trace("FSpec-FR-310-AC-5", "FSpec-FR-310-AC-6")]
    fn attachment_refuses_first_bad_endpoint_pair() {
        let result = attach(attachment(false, true));
        assert_eq!(result["code"], "invalid_evidence_attachment");
        assert_eq!(result["cause"], "kind-mismatch");
        assert_eq!(result["member"], "/edges/0/to");
    }

    fn lineage_request(redact: bool, invalid_domain: bool, changed_failure: bool) -> Lineage {
        let transform = if redact { "redact" } else { "shrink" };
        let value = json!({
            "format":"counterexample-lineage/1",
            "claim":"even-holds",
            "revisions":[
                {"id":"r0","parent":null,"run":"run-1","transformation":null,"assignments":[{"name":"x","value":"7"}],"domain_valid":true,"failure":"even-violated","redacted":[]},
                {"id":"r1","parent":"r0","run":"run-1","transformation":{"identity":transform,"options":{}},"assignments":[{"name":"x","value":"1"}],"domain_valid":!invalid_domain,"failure":if changed_failure { "odd-violated" } else { "even-violated" },"redacted":if redact { vec!["x"] } else { vec![] }}
            ]
        });
        serde_json::from_value(value).unwrap()
    }

    #[test]
    #[trace("FSpec-FR-312-AC-4", "FSpec-FR-312-AC-6")]
    fn lineage_preserves_redaction_as_a_non_replayable_limitation() {
        let result = lineage(lineage_request(true, false, false));
        assert_eq!(result["revisions"], json!(["r0", "r1"]));
        assert_eq!(result["replay_qualified"], false);
        assert_eq!(result["limitations"][0]["fields"], json!(["x"]));
    }

    #[test]
    #[trace("FSpec-FR-312-AC-5")]
    fn lineage_refuses_domain_invalid_and_verdict_changed_revisions() {
        let domain = lineage(lineage_request(false, true, false));
        assert_eq!(domain["cause"], "domain-invalid");
        assert_eq!(domain["member"], "/revisions/1/domain_valid");
        let verdict = lineage(lineage_request(false, false, true));
        assert_eq!(verdict["cause"], "verdict-changed");
    }

    #[test]
    #[trace("FSpec-FR-304-AC-4")]
    fn view_renders_the_selected_package_with_identity_regions() {
        let result = run_view("package", json!("qualification"), "json", 100).unwrap();
        assert_eq!(result.actual["format"], "view-result/1");
        assert_eq!(result.actual["complete"], true);
        assert!(result.actual["rendered"]
            .as_str()
            .unwrap()
            .contains("first"));
        assert!(!result.actual["regions"].as_object().unwrap().is_empty());
    }

    #[test]
    #[trace("FSpec-FR-304-AC-5")]
    fn view_refuses_unknown_subject_and_unsupported_render_form() {
        let unknown = run_view("package", json!("missing-node"), "json", 100).unwrap();
        assert_eq!(unknown.actual["code"], "invalid_view_request");
        assert_eq!(unknown.actual["cause"], "unknown-view-subject");
        assert_eq!(unknown.actual["member"], "/subject");

        let unsupported = run_view("package", json!("qualification"), "dot", 100).unwrap();
        assert_eq!(unsupported.actual["code"], "invalid_render_context");
        assert_eq!(unsupported.actual["cause"], "unsupported-render-form");
        assert_eq!(unsupported.actual["details"]["view"], "package");
        assert_eq!(unsupported.actual["details"]["form"], "dot");
    }

    #[test]
    #[trace("FSpec-FR-304-AC-6")]
    fn view_returns_an_incomplete_frontier_when_the_bound_is_exhausted() {
        let result = run_view("package", json!("qualification"), "json", 1).unwrap();
        assert_eq!(result.actual["complete"], false);
        assert_eq!(result.actual["omitted"].as_array().unwrap().len(), 1);
        assert!(matches!(
            result.partition,
            super::super::Partition::Incomplete
        ));
        assert!(result.actual["rendered"]
            .as_str()
            .unwrap()
            .contains("first"));
    }
}
