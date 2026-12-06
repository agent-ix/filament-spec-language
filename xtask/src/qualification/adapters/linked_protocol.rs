// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native compilation and admitted-package role ownership readback.

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use fsl_command::command::{self, RequestOverrides, RunCause, RunLimits};
use fsl_command::unique_json::Deep;
use fsl_foundation::wire_format::WireFormat;
use fsl_semantics::check::{CheckCause, ProtocolAnchorCause};
use serde::Serialize;

use super::{Execution, Failure, Inputs, Partition};

#[derive(Serialize)]
struct RoleProjection {
    protocol: String,
    role: String,
    model_member: MemberProjection,
}

#[derive(Serialize)]
struct MemberProjection {
    package: String,
    node: String,
}

#[derive(Serialize)]
struct AdmittedProjection {
    status: &'static str,
    roles: Vec<RoleProjection>,
}

#[derive(Serialize)]
struct RefusedProjection<'a> {
    status: &'static str,
    kind: &'static str,
    role: &'a str,
    context: &'a str,
    source: fsl_foundation::SourceIdentity,
    span: ByteSpan,
}

#[derive(Serialize)]
struct ByteSpan {
    start: u64,
    end: u64,
}

#[implements("FR-350-AC-69", "FR-350-AC-73")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    operands: &[String],
    caller: &fsl_replay::CallerLimits,
) -> Result<Execution, Failure> {
    let (file, bytes) = super::native_run::request(inputs, WireFormat::CompileRequest)?
        .ok_or_else(|| Failure::decode("/input/files", "requires one native-compile/1 request"))?;
    let directory = super::listed_request_directory(inputs, file, bytes, &[])?;
    let settings = fsl_foundation::setting::parse_operands(operands.iter().map(String::as_str))
        .map_err(|error| Failure::decode("/limits", error.to_string()))?;
    let mut stages = BTreeMap::new();
    let mut accounting = BTreeMap::new();
    for (setting, bound) in settings {
        match setting {
            fsl_foundation::SettingName::Stage(setting) => {
                stages.insert(setting, bound);
            }
            fsl_foundation::SettingName::Accounting(setting) => {
                accounting.insert(setting, bound);
            }
        }
    }
    let overrides = RequestOverrides {
        limits: (!stages.is_empty()).then_some(&stages),
        accounting: (!accounting.is_empty()).then_some(&accounting),
        ..RequestOverrides::default()
    };
    let outcome = match command::compile_outcome_with_limits_and_overrides(
        &directory.path().join(&file.path),
        RunLimits::default(),
        &overrides,
    ) {
        Ok(outcome) => outcome,
        Err(error) => {
            let RunCause::Spine(failure) = &error.cause else {
                return Err(Failure::decode("/request", error.to_string()));
            };
            let fsl_replay::spine::CompileRefusal::Check { refusals } = &failure.refusal else {
                return Err(Failure::decode("/request", error.to_string()));
            };
            let located = refusals.head();
            let CheckCause::ProtocolAnchor(cause) = located.refusal.cause.as_ref() else {
                return Err(Failure::decode("/request", error.to_string()));
            };
            let ProtocolAnchorCause::MissingRoleType { role, context, .. } = &**cause else {
                return Err(Failure::decode("/request", error.to_string()));
            };
            let region = located.region.as_ref().ok_or_else(|| {
                Failure::decode(
                    "/request",
                    "missing-role-type returned no original source region",
                )
            })?;
            return projection(RefusedProjection {
                status: "refused",
                kind: "missing-role-type",
                role,
                context,
                source: fsl_foundation::SourceIdentity::new(
                    region.source().authority(),
                    region.source().identity(),
                ),
                span: ByteSpan {
                    start: region.start(),
                    end: region.end(),
                },
            });
        }
    };
    let models = fsl_model_intake::package_input(inputs.models())
        .map_err(|error| Failure::decode("/request/models", format!("{error:?}")))?;
    let evidence = fsl_package::checked_package_evidence(&models, &BTreeMap::new())
        .map_err(|error| Failure::decode("/request/models", format!("{error:?}")))?;
    let limits = caller.spine.imports;
    let mut budget = limits
        .native_join_limits()
        .budget()
        .with_read_storage_limit(limits.read_storage_bytes);
    let package = fsl_package::admit_checked_package_with_evidence(
        outcome.package_bytes(),
        &evidence,
        limits,
        &mut budget,
    )
    .map_err(|error| Failure::decode("/package", format!("{error:?}")))?;
    let occurrences = fsl_package::protocol_occurrence_schemas_from_read(&package)
        .map_err(|error| Failure::decode("/package", error.to_string()))?;
    let checked = package.resolved_graph();
    let ids: Vec<_> = checked
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect();
    let graph =
        fsl_semantics::check::wire_id::WireGraph::with_operand_rows(&ids, &checked.operand_rows)
            .map_err(|error| Failure::decode("/package", error.to_string()))?;
    let mut roles = Vec::new();
    for occurrence in occurrences {
        let declaration = graph
            .index_of(&occurrence.schema.workflow)
            .and_then(|index| usize::try_from(index).ok())
            .and_then(|index| checked.nodes.get(index))
            .and_then(|node| node.declaration.as_ref())
            .ok_or_else(|| Failure::decode("/package", "workflow has no original declaration"))?;
        let protocol = declaration
            .qualified_name
            .iter()
            .map(AsRef::as_ref)
            .collect::<Vec<&str>>()
            .join(".");
        for role in occurrence.schema.roles {
            let member = role.model_member.ok_or_else(|| {
                Failure::decode(
                    "/package",
                    "linked protocol role has no selected model member",
                )
            })?;
            roles.push(RoleProjection {
                protocol: protocol.clone(),
                role: role.path.last().cloned().ok_or_else(|| {
                    Failure::decode("/package", "role has no original declaration path")
                })?,
                model_member: MemberProjection {
                    package: member.package,
                    node: member.node,
                },
            });
        }
    }
    roles.sort_by(|a, b| (&a.protocol, &a.role).cmp(&(&b.protocol, &b.role)));
    projection(AdmittedProjection {
        status: "admitted",
        roles,
    })
}

#[implements("FR-350-AC-69", "FR-350-AC-73")]
fn projection(value: impl Serialize) -> Result<Execution, Failure> {
    let actual =
        serde_json::to_value(value).map_err(|error| Failure::decode("", error.to_string()))?;
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qualification::{InputFile, InputKind};
    use ix_trace_rs::trace;

    fn comparison_fails(
        files: &[InputFile],
        expected: serde_json::Value,
        actual: serde_json::Value,
    ) {
        use crate::qualification::{
            CapabilityOutcome, ConsumerType, Expected, Input, Operation, Subject, Vector,
            VectorApplicability, VectorOutcome,
        };
        let vector = Vector {
            id: "linked-owner-mutation".to_owned(),
            capability_id: "linked".to_owned(),
            class: "positive".to_owned(),
            mutation_of: None,
            subject: Subject {
                consumer_type: ConsumerType::Tool,
                operation: serde_json::from_value::<Operation>(serde_json::json!(
                    "linked-protocol"
                ))
                .unwrap(),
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
                value: fsl_command::unique_json::Deep::new(expected),
            },
        };
        let (report, _) = crate::qualification::settle_execution(
            &vector,
            Ok(super::Execution {
                actual: fsl_command::unique_json::Deep::new(actual),
                bytes: None,
                partition: super::Partition::Result,
            }),
        );
        assert_eq!(report.outcome, VectorOutcome::Failed);
        assert_eq!(
            crate::qualification::settle(&[(vector.id, report.outcome)]),
            CapabilityOutcome::Failed
        );
    }

    fn candidate(request: &str, reverse: bool) -> (Vec<InputFile>, Vec<Vec<u8>>) {
        let root = "proposals/conformance-corpus-v1/drafts/protocol-residuals/";
        let prefix = format!("{root}inputs/");
        let files = filament_specification::published_files(&prefix);
        let mut names = Vec::new();
        let mut contents = Vec::new();
        for (path, bytes) in files {
            let name = path.strip_prefix(&format!("{root}inputs/")).unwrap();
            if !name.starts_with("linked-") || (name.ends_with("compile.json") && name != request) {
                continue;
            }
            let kind = if name == request {
                InputKind::Input
            } else if name.ends_with("model.json") {
                InputKind::Model
            } else {
                InputKind::Source
            };
            let mut bytes = bytes.to_vec();
            if name == request && reverse {
                let mut document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
                document["request"]["models"]
                    .as_array_mut()
                    .unwrap()
                    .reverse();
                document["request"]["program"]
                    .as_array_mut()
                    .unwrap()
                    .reverse();
                bytes = serde_json::to_vec(&document).unwrap();
            }
            names.push(InputFile {
                kind,
                path: name.to_owned(),
            });
            contents.push(bytes);
        }
        assert!(
            names.iter().any(|file| file.path == request),
            "reviewed residual fixture is published"
        );
        (names, contents)
    }

    #[test]
    #[trace(
        "FR-350-AC-69",
        "FR-350-AC-73",
        "FSpec-FR-465-AC-11",
        "FSpec-FR-465-AC-12"
    )]
    fn native_linked_readback_keeps_original_port_owners_in_either_listing_order() {
        let expected = filament_specification::published_file("proposals/conformance-corpus-v1/drafts/protocol-residuals/expected/linked-positive.json").unwrap();
        let expected: serde_json::Value = serde_json::from_slice(expected).unwrap();
        for reverse in [false, true] {
            let (files, bytes) = candidate("linked-compile.json", reverse);
            let inputs = Inputs {
                files: files.iter().zip(bytes).collect(),
                unreadable_bytes: Vec::new(),
            };
            let result = execute(&inputs, &[], &fsl_replay::CallerLimits::default())
                .expect("actual native compile and strict package readback");
            assert_eq!(&*result.actual, &expected, "reverse={reverse}");
            let mut foreign = expected.clone();
            foreign["roles"][0]["model_member"]["package"] = serde_json::json!("test/plant-b");
            comparison_fails(&files, foreign, (*result.actual).clone());
            let mut swapped = expected.clone();
            swapped["roles"][0]["model_member"]["node"] =
                serde_json::json!("ix://test/plant-b/PumpOut");
            comparison_fails(&files, swapped, (*result.actual).clone());
        }
    }

    #[test]
    #[trace("FR-350-AC-69", "FR-350-AC-73", "FSpec-FR-050-AC-4")]
    fn native_linked_missing_role_retains_original_source_and_byte_region() {
        let expected = filament_specification::published_file("proposals/conformance-corpus-v1/drafts/protocol-residuals/expected/linked-missing.json").unwrap();
        let expected: serde_json::Value = serde_json::from_slice(expected).unwrap();
        let (files, bytes) = candidate("linked-missing-compile.json", false);
        let inputs = Inputs {
            files: files.iter().zip(bytes).collect(),
            unreadable_bytes: Vec::new(),
        };
        let result = execute(&inputs, &[], &fsl_replay::CallerLimits::default())
            .expect("native missing member refusal");
        assert_eq!(&*result.actual, &expected);
        let mut foreign = expected.clone();
        foreign["source"]["identity"] = serde_json::json!("b");
        assert_ne!(&*result.actual, &foreign);
    }
}
