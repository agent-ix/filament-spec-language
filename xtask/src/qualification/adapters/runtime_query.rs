// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage original query facts/artifacts and invoke their actual owning readers.

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

use filament_observation::authority::{self, bundle, query, Context, History};
use filament_observation::AdmissionOutcome;
use fsl_command::unique_json::Deep;
use ix_trace_rs::implements;
use serde::Deserialize;
use serde_json::{json, Value};

use super::super::Expected;
use super::runtime_query_components_input::ComponentsInput;
use super::runtime_query_context_input::{ContextInput, NativeRefusal};
use super::runtime_query_input::QuerySelectionInput;
use super::{panic_to_tool, Execution, Failure, InputFile, InputKind, Inputs, Partition};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct QueryInput {
    fixture: String,
    context: String,
    components: String,
    bundle: String,
    lineage: String,
    children: Vec<()>,
    query: QuerySelectionInput,
    authority_limits: [usize; 13],
    query_limits: [usize; 6],
}

/// Native stage results retain their original owner payload and do not claim
/// query execution when producer, observation or a strict artifact read fails.
#[derive(Debug)]
pub(super) enum QueryRefusal {
    Construction(NativeRefusal),
    Observation(AdmissionOutcome),
    Components(authority::Error),
    Bundle(authority::Error),
    LineageOrQuery(authority::Error),
}

/// Diagnostics remain tool failures: these native context outcomes have no
/// complete fixture result projection and cannot settle as semantic negatives.
#[implements("FR-1063-AC-1")]
fn construction_diagnostic(error: &NativeRefusal) -> String {
    match error {
        NativeRefusal::Producer(error) => format!("producer admission: {error}"),
        NativeRefusal::Reference(error) => reference_diagnostic(error),
        NativeRefusal::Authority(error) => format!(
            "context authority construction: {}: {}; usage={}",
            error.code().as_str(),
            error.detail(),
            json!(error.usage())
        ),
    }
}

#[implements("FR-1063-AC-1")]
fn reference_diagnostic(error: &filament_observation::ReferenceRefusal) -> String {
    use filament_observation::ReferenceRefusal;
    match error {
        ReferenceRefusal::Empty(component) => format!("runtime reference has empty {component:?}"),
        ReferenceRefusal::ForeignAuthority => {
            "runtime reference has foreign producer authority".to_owned()
        }
        ReferenceRefusal::WrongSubjectKind => "runtime reference crosses subject kinds".to_owned(),
        ReferenceRefusal::UnknownRelationshipDeclaration { identity } => {
            format!("runtime reference names unknown relationship declaration {identity}")
        }
        ReferenceRefusal::ReversedEndpoints => {
            "runtime reference reverses declared relationship endpoints".to_owned()
        }
        ReferenceRefusal::WrongEndpointKind { endpoint } => {
            format!("runtime relationship has wrong {endpoint:?} endpoint kind")
        }
    }
}

#[implements("FR-1063-AC-1")]
fn subject_diagnostic(subject: &filament_observation::QualifiedSubject) -> String {
    let authority = subject.authority();
    json!({
        "authority": {
            "bundle_identity": authority.bundle_identity,
            "bundle_revision": authority.bundle_revision,
            "digest": authority.digest,
        },
        "kind": subject.kind().as_bytes(),
        "identity": subject.identity().as_bytes(),
    })
    .to_string()
}

#[implements("FR-1063-AC-1")]
fn required_relationship_diagnostic(
    required: &filament_observation::RequiredRelationship,
) -> String {
    format!(
        "{} from {} to {}",
        required.declaration_identity(),
        subject_diagnostic(required.source()),
        subject_diagnostic(required.target())
    )
}

#[implements("FR-1063-AC-1")]
fn admission_diagnostic(outcome: &AdmissionOutcome) -> String {
    use filament_observation::{IncompleteReason, RefusalCause};
    match outcome {
        AdmissionOutcome::Available { observation } => format!(
            "available observation unexpectedly reached unmapped context path: package={:?}; producer={:?}; binding={:?}; subject={}; relationships={:?}; required_relationships={:?}; scope={:?}; records={:?}; limits={:?}",
            observation.package(), observation.producer(), observation.binding(),
            subject_diagnostic(observation.expected_subject()), observation.relationships(),
            observation.required_relationships(), observation.scope(), observation.records(), observation.limits()
        ),
        AdmissionOutcome::Incomplete { reasons } => {
            let reasons = reasons
                .iter()
                .map(|reason| match reason {
                    IncompleteReason::MissingValuation { record } => {
                        format!("missing valuation for {}", record.as_str())
                    }
                    IncompleteReason::MissingMembership => "missing membership".to_owned(),
                    IncompleteReason::MissingRelationship { required } => format!(
                        "missing relationship {}",
                        required_relationship_diagnostic(required)
                    ),
                    IncompleteReason::IncompleteRelationshipExtent { required } => format!(
                        "explicitly incomplete relationship extent {}",
                        required_relationship_diagnostic(required)
                    ),
                    IncompleteReason::MissingClosure => "missing closure".to_owned(),
                })
                .collect::<Vec<_>>();
            format!("observation admission incomplete: {}", reasons.join("; "))
        }
        AdmissionOutcome::Refused { cause } => {
            let cause = match cause {
                RefusalCause::InvalidSelection(field) => format!("invalid {field:?} selection"),
                RefusalCause::ProducerVersion => "unsupported producer version".to_owned(),
                RefusalCause::BindingMismatch { record, field } => {
                    format!("record {} mismatches {field:?} binding", record.as_str())
                }
                RefusalCause::SubjectMismatch { record } => {
                    format!("record {} mismatches subject", record.as_str())
                }
                RefusalCause::InvalidReference(error) => reference_diagnostic(error),
                RefusalCause::RelationshipIdentityContradiction { identity } => format!(
                    "contradicted relationship identity {:?}",
                    identity.as_bytes()
                ),
                RefusalCause::RelationshipConflict { required } => format!(
                    "conflicting relationship {}",
                    required_relationship_diagnostic(required)
                ),
                RefusalCause::AmbiguousRelationship { required } => format!(
                    "ambiguous relationship {}",
                    required_relationship_diagnostic(required)
                ),
                RefusalCause::ClockMismatch { record } => {
                    format!("record {} mismatches clock", record.as_str())
                }
                RefusalCause::InvalidWindow => "invalid selected window".to_owned(),
                RefusalCause::ResourceLimit { limit } => {
                    format!("observation retention limit {limit:?} exceeded")
                }
                RefusalCause::DuplicateRecord { record } => {
                    format!("duplicate record {}", record.as_str())
                }
                RefusalCause::DuplicateMember { record } => {
                    format!("duplicate member record {}", record.as_str())
                }
                RefusalCause::MemberRecordMismatch { member, record } => format!(
                    "member {} mismatches record {}",
                    member.as_str(),
                    record.as_str()
                ),
                RefusalCause::DerivedIdentityMismatch { artifact } => {
                    format!("derived {artifact:?} identity mismatch")
                }
            };
            format!("observation admission refused: {cause}")
        }
    }
}

#[implements("FR-1063-AC-1")]
fn relative(base: &str, reference: &str) -> Result<String, Failure> {
    let base = super::safe_input_path(base, "/input/files")?;
    let reference = super::safe_input_path(reference, "/fixture")?;
    base.parent()
        .unwrap_or(Path::new(""))
        .join(reference)
        .into_os_string()
        .into_string()
        .map_err(|_| Failure::decode("/fixture", "input path is not UTF-8"))
}

/// Resolve only original already-listed provisions, before any filesystem open.
#[implements("FR-1063-AC-1")]
fn provision<'a>(
    inputs: &'a Inputs<'_>,
    file: &InputFile,
    reference: &str,
) -> Result<&'a [u8], Failure> {
    let path = relative(&file.path, reference)?;
    if let Some((_, message)) = inputs
        .unreadable_bytes
        .iter()
        .find(|(name, _)| *name == path)
    {
        return Err(Failure::io(&path, message.clone()));
    }
    inputs
        .files
        .iter()
        .find(|(candidate, _)| candidate.path == path)
        .map(|(_, bytes)| bytes.as_slice())
        .ok_or_else(|| {
            Failure::decode(
                "/input/files",
                format!("query fixture references unlisted input {path}"),
            )
        })
}

#[implements("FR-1063-AC-1")]
fn read(bytes: &[u8]) -> Result<QueryInput, Failure> {
    let _ = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode("/fixture", message))?;
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    let input: QueryInput = fsl_foundation::serde_object::from_object(&mut decoder)
        .map_err(|error| Failure::decode("/fixture", error.to_string()))?;
    if input.fixture != fsl_conformance::runtime_owner_input::CLOSED_POPULATION_QUERY
        || !input.children.is_empty()
    {
        return Err(Failure::decode(
            "/fixture",
            "this query fixture requires its original initial head without direct children",
        ));
    }
    Ok(input)
}

#[implements("FR-1063-AC-1")]
fn evaluate<R>(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    complete: impl Fn(
        Result<Result<query::Evaluation, QueryRefusal>, Failure>,
        Option<Context<'_>>,
        Option<&bundle::LineageView>,
    ) -> R,
) -> R {
    macro_rules! ingress {
        ($operation:expr) => {
            match panic_to_tool(|| $operation) {
                Ok(value) => value,
                Err(failure) => return complete(Err(failure), None, None),
            }
        };
    }
    let input = ingress!(read(bytes));
    let context_bytes = ingress!(provision(inputs, file, &input.context));
    let context_input = ingress!(ContextInput::read(context_bytes));
    let components_bytes = ingress!(provision(inputs, file, &input.components));
    let components_input = ingress!(ComponentsInput::read(components_bytes));
    let producer = ingress!(relative(&input.context, &context_input.producer));
    let mut references = vec![
        input.context.clone(),
        input.components.clone(),
        input.bundle.clone(),
        input.lineage.clone(),
        producer.clone(),
    ];
    let mut component_references = Vec::new();
    for path in components_input.references() {
        let reference = ingress!(relative(&input.components, &path));
        references.push(reference.clone());
        component_references.push((path, reference));
    }
    for reference in &references {
        ingress!(provision(inputs, file, reference));
    }
    let directory = ingress!(super::listed_request_directory(
        inputs,
        file,
        bytes,
        &references
    ));
    let request_path = ingress!(super::safe_input_path(&file.path, "/input/files"));
    let root = directory
        .path()
        .join(request_path.parent().unwrap_or(Path::new("")));
    let open = |reference: &str| {
        fs::read(root.join(reference)).map_err(|error| Failure::io(reference, error.to_string()))
    };
    let producer_bytes = ingress!(open(&producer));
    let original_bundle = ingress!(open(&input.bundle));
    let original_lineage = ingress!(open(&input.lineage));
    let mut component_bytes = BTreeMap::new();
    for (path, reference) in component_references {
        component_bytes.insert(path, ingress!(open(&reference)));
    }
    let limits = super::runtime_authority::observation_limits(input.authority_limits);
    let outcome = match ingress!(context_input.admit(&producer_bytes, limits)) {
        Ok(outcome) => outcome,
        Err(error) => return complete(Ok(Err(QueryRefusal::Construction(error))), None, None),
    };
    let observation = match outcome {
        AdmissionOutcome::Available { observation } => observation,
        other => return complete(Ok(Err(QueryRefusal::Observation(other))), None, None),
    };
    let (authority, subject, revision) = context_input.selections();
    let context = Context::new(
        History::batch(&observation),
        &authority,
        &subject,
        revision,
        None,
    );
    let [max_input_bytes, max_members, max_arithmetic_steps, max_work, max_state_bytes, max_output_bytes] =
        input.query_limits;
    let query_limits = query::Limits {
        max_input_bytes,
        max_members,
        max_arithmetic_steps,
        max_work,
        max_state_bytes,
        max_output_bytes,
    };
    let report = components_input.build(context, limits, &component_bytes, |components| {
        let components = match components {
            Err(failure) => return complete(Err(failure), Some(context), None),
            Ok(Err(error)) => {
                return complete(
                    Ok(Err(QueryRefusal::Components(error))),
                    Some(context),
                    None,
                )
            }
            Ok(Ok(components)) => components,
        };
        let selection = bundle::Selection::new(components, vec![]);
        let head = match panic_to_tool(|| {
            Ok(bundle::read(
                &original_bundle,
                context,
                &selection,
                None,
                limits,
            ))
        }) {
            Err(failure) => return complete(Err(failure), Some(context), None),
            Ok(Err(error)) => {
                return complete(Ok(Err(QueryRefusal::Bundle(error))), Some(context), None)
            }
            Ok(Ok(head)) => head,
        };
        // Perform the original shared composition's actual two owner calls in
        // this retained frame, so neither native lineage nor context escapes it.
        let lineage =
            match panic_to_tool(|| Ok(bundle::read_lineage(&original_lineage, &head, &[], limits)))
            {
                Err(failure) => return complete(Err(failure), Some(context), None),
                Ok(Err(error)) => {
                    return complete(
                        Ok(Err(QueryRefusal::LineageOrQuery(error))),
                        Some(context),
                        None,
                    )
                }
                Ok(Ok(lineage)) => lineage,
            };
        let native = panic_to_tool(|| {
            Ok(query::evaluate(&lineage, &input.query.0, query_limits)
                .map_err(QueryRefusal::LineageOrQuery))
        });
        let report = complete(native, Some(context), Some(&lineage));
        drop(lineage);
        drop(head);
        drop(selection);
        report
    });
    drop(observation);
    drop(directory);
    report
}

#[implements("FR-1063-AC-1")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(
    inputs: &'a Inputs<'_>,
) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    let mut selected = None;
    let mut other = false;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let document = fsl_command::unique_json::read(bytes)
            .map_err(|message| Failure::decode(&file.path, message))?;
        if document.get("fixture").and_then(Value::as_str)
            == Some(fsl_conformance::runtime_owner_input::CLOSED_POPULATION_QUERY)
        {
            if selected.is_some() {
                return Err(Failure::decode(
                    "/input/files",
                    "multiple closed-population query fixtures",
                ));
            }
            selected = Some((*file, bytes.as_slice()));
        } else {
            other |= fsl_conformance::runtime_owner_input::selects(&document);
        }
        other |= document
            .get("format")
            .and_then(Value::as_str)
            .is_some_and(|format| matches!(format, "native-run/1" | "native-analyze/1"));
    }
    if selected.is_some()
        && (other
            || inputs
                .files
                .iter()
                .any(|(file, _)| file.kind == InputKind::Call))
    {
        return Err(Failure::decode(
            "/input/files",
            "query, other owner fixtures, native requests and call inputs are exclusive",
        ));
    }
    Ok(selected)
}

#[implements("FR-1063-AC-2", "FR-1063-AC-3")]
pub(super) fn with_settlement<R>(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    expected: &Expected,
    settle: impl Fn(
        Result<Execution, Failure>,
        Option<&Result<query::Evaluation, QueryRefusal>>,
        Option<Context<'_>>,
        Option<&bundle::LineageView>,
    ) -> R,
) -> R {
    if !matches!(expected, Expected::Value { .. }) {
        return settle(
            Err(Failure::decode(
                "/expected",
                "query fixtures require a complete expected value",
            )),
            None,
            None,
            None,
        );
    }
    evaluate(
        inputs,
        file,
        bytes,
        |result, context, lineage| match result {
            Err(failure) => settle(Err(failure), None, context, lineage),
            Ok(native) => {
                let projected = panic_to_tool(|| observe(&native));
                let report = settle(projected, Some(&native), context, lineage);
                drop(native);
                report
            }
        },
    )
}

#[implements("FR-1063-AC-2", "FR-1063-AC-3")]
#[implements("FR-350-AC-31")]
fn observe(native: &Result<query::Evaluation, QueryRefusal>) -> Result<Execution, Failure> {
    match native {
        Ok(evaluation) => {
            let bytes = evaluation.bytes().to_vec();
            let wire = std::str::from_utf8(&bytes)
                .map_err(|error| Failure::decode("/fixture/comparison", error.to_string()))?;
            let usage = evaluation.usage();
            let actual = Deep::new(
                json!({"owner":"closed-population-query","variant":"evaluated","payload":{"native_bytes":wire,"identity":evaluation.identity().as_str(),"usage":{"input_bytes":usage.input_bytes,"members":usage.members,"occurrences":usage.occurrences,"arithmetic_steps":usage.arithmetic_steps,"work":usage.work,"state_bytes":usage.state_bytes,"output_bytes":usage.output_bytes}}}),
            );
            Ok(Execution {
                actual,
                bytes: Some(bytes),
                partition: Partition::Result,
                category: None,
                native: None,
            })
        }
        Err(error) => {
            let (stage,error) = match error {
                QueryRefusal::Components(error)=>("components",error),
                QueryRefusal::Bundle(error)=>("bundle",error),
                QueryRefusal::LineageOrQuery(error)=>("lineage-or-query",error),
                QueryRefusal::Construction(error) => return Err(Failure::decode(
                    "/fixture/comparison", format!("native context-construction payload has no complete query-result observation mapping; {}", construction_diagnostic(error)))),
                QueryRefusal::Observation(outcome) => return Err(Failure::decode(
                    "/fixture/comparison", format!("native observation-admission payload has no complete query-result observation mapping; {}", admission_diagnostic(outcome)))),
            };
            let actual = Deep::new(
                json!({"owner":"closed-population-query","stage":stage,"error":{"code":error.code().as_str(),"detail":error.detail(),"usage":error.usage()}}),
            );
            Ok(Execution {
                actual,
                bytes: None,
                partition: Partition::Result,
                category: None,
                native: None,
            })
        }
    }
}
