// SPDX-License-Identifier: AGPL-3.0-or-later
//! Corpus consumers for the evidence and lineage contracts decided in STD-778.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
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
            "supports" => {
                supported.entry(to).or_default().insert(from);
            }
            "decides" => {
                decided.entry(to).or_default().insert(from);
            }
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

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Transform {
    identity: String,
    #[serde(default)]
    options: serde_json::Map<String, Value>,
}

#[derive(Debug, Deserialize, Serialize)]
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

#[derive(Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Assignment {
    name: String,
    value: String,
}

#[derive(Debug, Deserialize, Serialize)]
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
        if revision.failure.trim().is_empty() {
            return decode_refusal(format!("{path}/failure"));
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

fn parse_input<'a, T: for<'de> Deserialize<'de>>(
    inputs: &'a Inputs<'a>,
) -> Result<(&'a str, T), Failure> {
    let (file, bytes) = inputs.one(InputKind::Input)?;
    let _ = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode(&file.path, message))?;
    let request = serde_json::from_slice(bytes)
        .map_err(|error| Failure::decode(&file.path, error.to_string()))?;
    Ok((&file.path, request))
}

pub(super) fn attach_evidence(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (_, request) = parse_input::<Attachment>(inputs)?;
    Ok(Execution {
        actual: fsl_foundation::unique_json::Deep::new(attach(request)),
        bytes: None,
        partition: Partition::Result,
    })
}

pub(super) fn counterexample_lineage(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (_, request) = parse_input::<Lineage>(inputs)?;
    Ok(Execution {
        actual: fsl_foundation::unique_json::Deep::new(lineage(request)),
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
        actual: fsl_foundation::unique_json::Deep::new(json!({
            "code":"invalid_view_request",
            "cause":cause,
            "member":member,
            "value":value,
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

#[implements("FSpec-FR-304-AC-4")]
fn source_regions(emission: &fsl_package::Emission, node: &filament_exact::NodeKey) -> Value {
    Value::Array(
        emission
            .source_map()
            .occurrences(node)
            .map(|(occurrence, regions)| {
                json!({
                    "occurrence":occurrence.to_string(),
                    "regions":regions.iter().map(region_value).collect::<Vec<_>>(),
                })
            })
            .collect(),
    )
}

fn region_value(region: &fsl_foundation::source::provenance::SourceRegion) -> Value {
    json!({
        "source_authority":region.source().authority(),
        "source_identity":region.source().identity(),
        "start":region.start(),
        "end":region.end(),
    })
}

fn render_refusal(cause: fsl_inspect::RenderCause) -> Execution {
    let code = filament_semantic_value::catalog::CatalogCoded::catalog_code(&cause);
    let fields =
        filament_semantic_value::catalog::CatalogCoded::catalog_fields(&cause).unwrap_or_default();
    Execution {
        actual: fsl_foundation::unique_json::Deep::new(json!({
            "code":code.code(),
            "cause":code.cause(),
            "details":fields,
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

#[implements("FSpec-FR-304-AC-5")]
fn inspect_refusal(cause: fsl_inspect::InspectCause) -> Execution {
    let code = filament_semantic_value::catalog::CatalogCoded::catalog_code(&cause);
    let fields =
        filament_semantic_value::catalog::CatalogCoded::catalog_fields(&cause).unwrap_or_default();
    Execution {
        actual: fsl_foundation::unique_json::Deep::new(json!({
            "code":code.code(),
            "cause":code.cause(),
            "details":fields,
        })),
        bytes: None,
        partition: Partition::Result,
    }
}

#[implements("FSpec-FR-304-AC-6")]
fn take_entries<T>(
    entries: &mut Vec<T>,
    kind: &'static str,
    remaining: &mut usize,
    omitted: &mut Vec<Value>,
    identity: impl Fn(&T) -> String,
) {
    let keep = entries.len().min(*remaining);
    omitted.extend(
        entries
            .iter()
            .skip(keep)
            .map(|entry| json!({"kind":kind,"name":identity(entry)})),
    );
    entries.truncate(keep);
    *remaining -= keep;
}

#[implements("FSpec-FR-304-AC-6")]
fn take_slice<'a, T>(
    entries: &mut &'a [T],
    kind: &'static str,
    remaining: &mut usize,
    omitted: &mut Vec<Value>,
    identity: impl Fn(&T) -> String,
) {
    let keep = entries.len().min(*remaining);
    omitted.extend(
        entries
            .iter()
            .skip(keep)
            .map(|entry| json!({"kind":kind,"name":identity(entry)})),
    );
    *entries = &entries[..keep];
    *remaining -= keep;
}

#[implements("FSpec-FR-304-AC-6")]
fn bound_package_view(view: &mut fsl_inspect::View<'_>, bound: u64) -> Vec<Value> {
    let mut remaining = usize::try_from(bound).unwrap_or(usize::MAX);
    let mut omitted = Vec::new();
    let fsl_inspect::View::Package(package) = view else {
        return omitted;
    };
    take_entries(
        &mut package.dependencies,
        "dependency",
        &mut remaining,
        &mut omitted,
        |(identity, _)| identity.to_string(),
    );
    take_slice(
        &mut package.model_selections,
        "model-selection",
        &mut remaining,
        &mut omitted,
        |model| model.identity.clone(),
    );
    take_entries(
        &mut package.exports,
        "node",
        &mut remaining,
        &mut omitted,
        |node| node.key().to_string(),
    );
    take_entries(
        &mut package.requirements,
        "requirement",
        &mut remaining,
        &mut omitted,
        |(key, _)| key.to_string(),
    );
    take_slice(
        &mut package.capability_report,
        "capability",
        &mut remaining,
        &mut omitted,
        |capability| capability.feature.to_string(),
    );
    omitted
}

#[implements("FSpec-FR-304-AC-6")]
fn bound_node_view(view: &mut fsl_inspect::View<'_>, bound: u64) -> Vec<Value> {
    let mut remaining = usize::try_from(bound).unwrap_or(usize::MAX);
    let mut omitted = Vec::new();
    let fsl_inspect::View::Node(node) = view else {
        return omitted;
    };
    let mut bounded_occurrences = Vec::with_capacity(node.occurrences.len());
    for occurrence in std::mem::take(&mut node.occurrences) {
        if remaining == 0 {
            omitted.push(json!({"kind":"occurrence","name":occurrence.key.to_string()}));
            omitted.extend(occurrence.regions.iter().map(|region| {
                json!({
                    "kind":"region",
                    "occurrence":occurrence.key.to_string(),
                    "source":region.source(),
                    "start":region.start(),
                    "end":region.end(),
                })
            }));
            continue;
        }
        remaining -= 1;
        let keep_regions = occurrence.regions.len().min(remaining);
        omitted.extend(occurrence.regions.iter().skip(keep_regions).map(|region| {
            json!({
                "kind":"region",
                "occurrence":occurrence.key.to_string(),
                "source":region.source(),
                "start":region.start(),
                "end":region.end(),
            })
        }));
        remaining -= keep_regions;
        bounded_occurrences.push(fsl_inspect::OccurrenceView {
            key: occurrence.key,
            regions: &occurrence.regions[..keep_regions],
        });
    }
    node.occurrences = bounded_occurrences;
    take_entries(
        &mut node.requirements,
        "requirement",
        &mut remaining,
        &mut omitted,
        |(key, _)| key.to_string(),
    );
    omitted
}

#[implements("FSpec-FR-304-AC-5")]
fn view_subject_refusal(subject: Value) -> Execution {
    view_refusal("unknown-view-subject", "/subject", subject)
}

/// Read a native source into the producer's checked package, then select and
/// render the requested typed fsl-inspect view.
#[implements("FSpec-FR-304-AC-4", "FSpec-FR-304-AC-5", "FSpec-FR-304-AC-6")]
pub(super) fn view(inputs: &Inputs<'_>) -> Result<Execution, Failure> {
    let (request_file, request_bytes) = inputs.one(InputKind::Input)?;
    let _ = fsl_foundation::unique_json::read(request_bytes)
        .map_err(|message| Failure::decode(&request_file.path, message))?;
    let request: ViewRequest = serde_json::from_slice(request_bytes)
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
            "only the default view selectors are supported",
        ));
    }
    if request.renderer.profile != "filament.inspect-view/v1" {
        return Err(Failure::decode(
            "/renderer/profile",
            "the renderer profile must match the fsl-inspect view format",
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
    if form == fsl_inspect::RenderForm::Dot
        && matches!(
            request.view.as_str(),
            "package" | "node" | "outcome" | "counterexample"
        )
    {
        let view_kind = match request.view.as_str() {
            "package" => "package",
            "node" => "node",
            "outcome" => "outcome",
            "counterexample" => "counterexample",
            _ => unreachable!(),
        };
        return Ok(render_refusal(fsl_inspect::RenderCause::UnsupportedForm {
            view: view_kind,
            form: "dot",
        }));
    }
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
    .map_err(|error| Failure::decode(&source.path, format!("{error:?}")))?;
    let packages = fsl_model_intake::package_input(inputs.models())
        .map_err(|error| Failure::decode("/input/files", format!("{error:?}")))?;
    let admitted = fsl_replay::spine::select(parsed.value(), &packages, limits.model, &cancel)
        .map_err(|error| Failure::decode("/input/files", format!("{error:?}")))?;
    let checked = fsl_replay::spine::check(
        parsed.value(),
        fsl_replay::spine::UnitCheckOptions::new(
            "qualification".to_owned(),
            admitted.value(),
            &fsl_replay::spine::DependencyInput::default(),
            limits,
            &cancel,
        ),
    )
    .map_err(|error| Failure::decode(&source.path, format!("{error:?}")))?;
    let emitted = fsl_replay::spine::package(checked.value(), limits.package, &cancel)
        .map_err(|error| Failure::decode(&source.path, format!("{error:?}")))?
        .into_value();
    if request.package != json!("qualification") {
        return Ok(view_subject_refusal(request.package));
    }
    let sources = fsl_inspect::RenderSources::from_sources(emitted.sources().iter().cloned())
        .with_source_map(Arc::new(emitted.emission().source_map().clone()));
    let mut regions = serde_json::Map::new();
    let (view, omitted) = match request.view.as_str() {
        "package" => {
            if request.subject != request.package {
                return Ok(view_subject_refusal(request.subject));
            }
            let inspected = fsl_inspect::inspect_package(
                checked.value().package(),
                emitted.emission(),
                fsl_inspect::InspectLimits::default(),
                &cancel,
            );
            let mut view = match inspected {
                Ok(view) => view.into_value(),
                Err(fsl_foundation::diagnostic::StageFailure::Refused(cause)) => {
                    return Ok(inspect_refusal(cause));
                }
                Err(error) => return Err(Failure::decode("/subject", format!("{error:?}"))),
            };
            let omitted = bound_package_view(&mut view, request.bound);
            if let fsl_inspect::View::Package(package) = &view {
                for node in &package.exports {
                    regions.insert(
                        node.key().to_string(),
                        source_regions(emitted.emission(), &node.key()),
                    );
                }
            }
            (view, omitted)
        }
        other => {
            let subject = request.subject.as_str().unwrap_or_default();
            let node = checked
                .value()
                .package()
                .checker_record()
                .semantic_graph()
                .nodes()
                .find(|node| node.key().to_string() == subject);
            let Some(node) = node else {
                return Ok(view_subject_refusal(request.subject));
            };
            match other {
                "node" => {
                    let selector = fsl_inspect::NodeSelector::Node(node.key());
                    let inspected = fsl_inspect::inspect_node(
                        checked.value().package(),
                        emitted.emission(),
                        &selector,
                        fsl_inspect::InspectLimits::default(),
                        &cancel,
                    );
                    let mut view = match inspected {
                        Ok(view) => view.into_value(),
                        Err(fsl_foundation::diagnostic::StageFailure::Refused(cause)) => {
                            if matches!(cause, fsl_inspect::InspectCause::UnknownNode { .. }) {
                                return Ok(view_subject_refusal(request.subject));
                            }
                            return Ok(inspect_refusal(cause));
                        }
                        Err(error) => {
                            return Err(Failure::decode("/subject", format!("{error:?}")))
                        }
                    };
                    let omitted = bound_node_view(&mut view, request.bound);
                    if let fsl_inspect::View::Node(node_view) = &view {
                        regions.insert(
                            node.key().to_string(),
                            Value::Array(node_view.occurrences.iter().map(|occurrence| json!({
                                "occurrence":occurrence.key.to_string(),
                                "regions":occurrence.regions.iter().map(region_value).collect::<Vec<_>>(),
                            })).collect()),
                        );
                    }
                    (view, omitted)
                }
                "state-graph" => {
                    let inspected = fsl_inspect::inspect_state_graph::<(), (), (), ()>(
                        None,
                        fsl_inspect::InspectLimits::default(),
                        &cancel,
                    );
                    return match inspected {
                        Err(fsl_foundation::diagnostic::StageFailure::Refused(cause)) => {
                            Ok(inspect_refusal(cause))
                        }
                        Err(error) => Err(Failure::decode("/subject", format!("{error:?}"))),
                        Ok(_) => unreachable!("no retained graph was supplied"),
                    };
                }
                "outcome" | "counterexample" | "trace" => {
                    return Ok(inspect_refusal(
                        fsl_inspect::InspectCause::IncompatibleSelection {
                            selector: other.to_owned(),
                        },
                    ));
                }
                _ => unreachable!("closed view kinds were validated"),
            }
        }
    };
    let complete = omitted.is_empty();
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
        Err(error) => return Err(Failure::decode("/bound", format!("{error:?}"))),
    }
    .into_value();
    let bytes = rendered.bytes().to_vec();
    Ok(Execution {
        actual: fsl_foundation::unique_json::Deep::new(json!({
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
        run_view_with_profile(view_kind, subject, form, bound, "filament.inspect-view/v1")
    }

    fn run_view_with_profile(
        view_kind: &str,
        subject: Value,
        form: &str,
        bound: u64,
        profile: &str,
    ) -> Result<super::super::Execution, super::super::Failure> {
        const SOURCE: &[u8] = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\ntype Digit = Int[0, 9];\nfunction calculate using v(x: Digit): Digit pure { x }\nfunction evaluate using v(x: Digit): Digit pure { x }\n";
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
            "renderer":{"form":form,"profile":profile},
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
                {"kind":"claim","name":"r1"},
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
    #[trace("FSpec-FR-312-AC-4")]
    fn lineage_refuses_an_empty_scoped_failure() {
        for index in 0..2 {
            let mut request: Value =
                serde_json::to_value(lineage_request(false, false, false)).unwrap();
            request["revisions"][index]["failure"] = json!("");
            let result = lineage(serde_json::from_value(request).unwrap());
            assert_eq!(result["code"], "qualification_input");
            assert_eq!(result["cause"], "corpus-decode");
            assert_eq!(result["member"], format!("/revisions/{index}/failure"));
        }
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
            .contains("calculate"));
        assert!(!result.actual["regions"].as_object().unwrap().is_empty());
    }

    #[test]
    #[trace("FSpec-FR-304-AC-4")]
    fn view_renders_a_valid_node_subject_through_the_typed_inspector() {
        let package = run_view("package", json!("qualification"), "json", 100).unwrap();
        let rendered: Value =
            serde_json::from_str(package.actual["rendered"].as_str().unwrap()).unwrap();
        let node_key = rendered["view"]["data"]["exports"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["declaration"] == json!(["calculate"]))
            .unwrap()["key"]
            .clone();
        let node = run_view("node", node_key.clone(), "json", 100).unwrap();
        let rendered: Value =
            serde_json::from_str(node.actual["rendered"].as_str().unwrap()).unwrap();
        assert_eq!(rendered["view"]["kind"], "node");
        assert_eq!(
            rendered["view"]["data"]["node"]["declaration"],
            json!(["calculate"])
        );

        let unsupported = run_view("node", node_key, "dot", 100).unwrap();
        assert_eq!(unsupported.actual["code"], "invalid_render_context");
        assert_eq!(unsupported.actual["cause"], "unsupported-render-form");
        assert_eq!(unsupported.actual["details"]["view"], "node");
        assert_eq!(unsupported.actual["details"]["form"], "dot");
    }

    #[test]
    #[trace("FSpec-FR-304-AC-4", "FSpec-FR-304-AC-5")]
    fn view_keeps_known_view_kinds_separate_from_unknown_subjects() {
        let package = run_view("package", json!("qualification"), "json", 100).unwrap();
        let rendered: Value =
            serde_json::from_str(package.actual["rendered"].as_str().unwrap()).unwrap();
        let node_key = rendered["view"]["data"]["exports"][0]["key"].clone();

        let outcome = run_view("outcome", node_key.clone(), "json", 100).unwrap();
        assert_eq!(outcome.actual["code"], "inspection_refused");
        assert_eq!(outcome.actual["cause"], "incompatible-selection");

        let graph = run_view("state-graph", node_key, "dot", 100).unwrap();
        assert_eq!(graph.actual["code"], "inspection_refused");
        assert_eq!(graph.actual["cause"], "unavailable-retained-content");
    }

    #[test]
    #[trace("FSpec-FR-304-AC-4")]
    fn view_rejects_a_renderer_profile_the_view_does_not_serialize_under() {
        let failure = run_view_with_profile(
            "package",
            json!("qualification"),
            "json",
            100,
            "filament.inspect-view/v9",
        )
        .unwrap_err();
        assert_eq!(failure.pointer, "/renderer/profile");
        assert_eq!(failure.cause, Some("corpus-decode"));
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
        let complete = run_view("package", json!("qualification"), "json", 100).unwrap();
        let complete_view: Value =
            serde_json::from_str(complete.actual["rendered"].as_str().unwrap()).unwrap();
        let data = &complete_view["view"]["data"];
        let mut all_facts = Vec::new();
        all_facts.extend(
            data["dependencies"]
                .as_array()
                .unwrap()
                .iter()
                .map(|name| json!({"kind":"dependency","name":name})),
        );
        all_facts.extend(
            data["model_selections"]
                .as_array()
                .unwrap()
                .iter()
                .map(|name| json!({"kind":"model-selection","name":name})),
        );
        all_facts.extend(
            data["exports"]
                .as_array()
                .unwrap()
                .iter()
                .map(|node| json!({"kind":"node","name":node["key"]})),
        );
        all_facts.extend(
            data["requirements"]
                .as_array()
                .unwrap()
                .iter()
                .map(|requirement| {
                    let occurrence = &requirement["occurrence"];
                    json!({
                        "kind":"requirement",
                        "name":format!(
                            "({}, {}, {})",
                            occurrence["node"].as_str().unwrap(),
                            occurrence["role"].as_str().unwrap(),
                            occurrence["ordinal"].as_u64().unwrap(),
                        ),
                    })
                }),
        );
        all_facts.extend(
            data["capability_report"]
                .as_array()
                .unwrap()
                .iter()
                .map(|entry| json!({"kind":"capability","name":entry["feature"]})),
        );
        let expected_omitted = all_facts.iter().skip(1).cloned().collect::<Vec<_>>();
        let result = run_view("package", json!("qualification"), "json", 1).unwrap();
        assert_eq!(result.actual["complete"], false);
        assert_eq!(result.actual["omitted"], json!(expected_omitted));
        assert!(matches!(
            result.partition,
            super::super::Partition::Incomplete
        ));
        assert!(result.actual["rendered"]
            .as_str()
            .unwrap()
            .contains("calculate"));
        let bounded_view: Value =
            serde_json::from_str(result.actual["rendered"].as_str().unwrap()).unwrap();
        for member in ["dependencies", "model_selections", "requirements"] {
            assert_eq!(
                bounded_view["view"]["data"][member],
                complete_view["view"]["data"][member]
            );
        }
    }
}
