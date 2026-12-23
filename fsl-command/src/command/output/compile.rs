// SPDX-License-Identifier: AGPL-3.0-or-later
//! Command details for the original compiler denial across run and replay.

use super::{clock_selection_refusal, replay_unknown_edition_details, types};
use crate::command::{replay::ReplayFailure, SpineFailure};
use filament_semantic_value::catalog::CatalogCoded;
use ix_trace_rs::implements;
use serde_json::Value;

// The command envelope keeps the source path and span alongside the E4
// catalog fields. The outcome document carries its locus separately.
#[implements("FR-255-AC-1", "FR-255-AC-50")]
fn emission_fields(
    refusal: &fsl_replay::spine::CompileRefusal,
) -> Option<serde_json::Map<String, Value>> {
    if !refusal.limit()?.setting().is_emission_limit() {
        return None;
    }
    Some(
        refusal
            .limit()?
            .catalog_fields()?
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.into()))
            .collect(),
    )
}

#[implements("FR-255-AC-1", "FR-255-AC-50")]
pub(super) fn spine_failure_details(failure: &SpineFailure) -> (types::Stage, types::Details<'_>) {
    (
        types::Stage::Spine(failure.refusal.stage()),
        match clock_selection_refusal(&failure.refusal) {
            Some(refusal) => {
                let (cause, clock) =
                    fsl_package_base::internal::clock_selection_refusal_fields(refusal);
                let declaration =
                    fsl_package_base::internal::clock_selection_refusal_declaration(refusal);
                let (declaration_name, profile) = declaration.map_or((None, None), |at| {
                    let (name, profile) =
                        fsl_package_base::internal::clock_selection_declaration_fields(at);
                    (Some(name), Some(profile))
                });
                types::Details::ClockSelection {
                    cause: fsl_package_base::internal::clock_selection_cause_as_str(*cause),
                    clock,
                    declaration: declaration_name,
                    profile: profile.map(|profile| profile.identity()),
                    source: &failure.source,
                    path: &failure.path,
                    span: failure.span,
                }
            }
            None => match failure.refusal.imported_check_origin() {
                Some(Some((path, source_identity, span))) => types::Details::ImportedSpine {
                    path,
                    span,
                    source_identity,
                },
                Some(None) => types::Details::Empty {},
                None => types::Details::Spine {
                    source: &failure.source,
                    path: &failure.path,
                    span: failure.span,
                    emission: emission_fields(&failure.refusal),
                },
            },
        },
    )
}

#[implements("FR-255-AC-1", "FR-255-AC-50", "FR-267-AC-35")]
pub(super) fn run_failure_details(
    refusal: &fsl_replay::spine::RunRefusal,
) -> (types::Stage, types::Details<'_>) {
    (
        // The command envelope uses the owning request for a stageless stop.
        refusal
            .stage()
            .map_or(types::Stage::Request, types::Stage::SpineRun),
        match refusal {
            fsl_replay::spine::RunRefusal::Compile(compile) => {
                emission_fields(compile).map_or(types::Details::Empty {}, types::Details::Object)
            }
            // FR-049-AC-2: the object and the attribute the call's entry
            // refused; no member of FR-286's closed `details` vocabulary.
            fsl_replay::spine::RunRefusal::ObjectEnvironment(record)
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED =>
            {
                types::Details::Object(
                    record
                        .fields
                        .iter()
                        .map(|(name, value)| {
                            ((*name).to_owned(), serde_json::Value::String(value.clone()))
                        })
                        .collect(),
                )
            }
            fsl_replay::spine::RunRefusal::ObjectEnvironment(record) => {
                types::Details::ObjectEnvironment {
                    object: record.fields.get("object").map(String::as_str),
                    field: record.fields.get("field").map(String::as_str),
                }
            }
            // FR-286 "Diagnostic details": the one closed object the
            // outcome diagnostic carries too.
            other => other
                .details()
                .map_or(types::Details::Empty {}, types::Details::Object),
        },
    )
}

#[implements(
    "FR-026-AC-3",
    "FR-026-AC-4",
    "FR-267-AC-35",
    "FR-267-AC-36",
    "FR-267-AC-37"
)]
#[ix_trace_rs::string_edge]
#[implements("FR-255-AC-1", "FR-255-AC-50")]
pub(super) fn replay_failure_details(
    failure: &ReplayFailure,
) -> (types::Stage, types::Details<'_>) {
    if let fsl_replay::ReplayRefusal::Recompile { refusal, .. }
    | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } = &failure.refusal
    {
        if let Some(details) = emission_fields(refusal) {
            return (
                types::Stage::Spine(refusal.stage()),
                types::Details::Object(details),
            );
        }
    }
    let stage = if replay_unknown_edition_details(&failure.refusal).is_some() {
        types::Stage::Native(fsl_foundation::Phase::Profile)
    } else {
        match &failure.refusal {
            fsl_replay::ReplayRefusal::Recompile { refusal, .. }
            | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => {
                types::Stage::Spine(refusal.stage())
            }
            _ => types::Stage::Request,
        }
    };
    let details = replay_unknown_edition_details(&failure.refusal).map_or(
        types::Details::Empty {},
        |(phase, code, path)| {
            types::Details::Object(serde_json::Map::from_iter([
                ("phase".to_owned(), Value::String(phase)),
                ("code".to_owned(), Value::String(code)),
                ("path".to_owned(), Value::String(path)),
            ]))
        },
    );
    (stage, details)
}

#[cfg(test)]
mod tests {
    use crate::command::{RunCause, RunError};
    use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
    use fsl_foundation::{diagnostic::LimitExceeded, Setting};
    use fsl_package::{EmitRefusal, LinkRefusal};
    use fsl_replay::spine::{CompileRefusal, NestedRefusal, RunRefusal};
    use fsl_replay::{Operation, OutcomeDocument, ReplayRefusal};
    use fsl_semantics::library::LibraryName;
    use ix_trace_rs::trace;

    fn limit() -> LimitExceeded {
        LimitExceeded::new(Setting::EmitUseLocationStorage, 9, 11)
    }

    fn emit() -> EmitRefusal {
        EmitRefusal::UseLocationLimit {
            limit: limit(),
            locus: fsl_semantics::check::SourceUseLocus::Root(0),
        }
    }

    fn dependency(denial: Option<EmitRefusal>) -> CompileRefusal {
        CompileRefusal::Dependency {
            path: vec![LibraryName::new("lib/a".to_owned()).unwrap()],
            refusal: NestedRefusal::new(CompileRefusal::Link(LinkRefusal::DependencyEmission {
                identity: LibraryName::new("lib/b".to_owned()).unwrap(),
                refusal: denial.map(Box::new),
            })),
        }
    }

    fn replay(refusal: ReplayRefusal) -> RunCause {
        let outcome = OutcomeDocument::from_replay_refusal_at(&refusal, Some("replay.json"));
        RunCause::Replay(Box::new(crate::command::replay::ReplayFailure {
            refusal,
            outcome,
        }))
    }

    fn run(refusal: CompileRefusal) -> RunCause {
        RunCause::SpineRun(Box::new(RunRefusal::Compile(Box::new(refusal))))
    }

    #[test]
    #[trace("FR-255-AC-1", "FR-255-AC-50", "FSpec-FR-461-AC-1")]
    fn e4_limit_fields_survive_compile_and_replay_wrappers() {
        let expected = serde_json::json!({
            "kind":"logical-storage-exceeded", "bound":"9", "actual":"11",
            "setting":"emit.use_location_storage"
        });
        let reached = dependency(Some(emit())).causes()[0]
            .stop
            .clone()
            .unwrap();
        assert_eq!(reached.setting, Some("emit.use_location_storage"));
        assert_eq!(reached.bound, Some(9));
        let check = |cause| {
            let operation = if matches!(cause, RunCause::Replay(_)) {
                Operation::Replay
            } else {
                Operation::Execute
            };
            let failure = RunError::new(operation, cause, crate::Sources::default());
            let rendered = failure.value().unwrap();
            assert_eq!(rendered["code"], "stage_limit_exceeded");
            assert_eq!(rendered["cause"], expected["kind"]);
            assert_eq!(rendered["stage"], "emit");
            assert_eq!(rendered["details"], expected);
            let bytes =
                crate::outcome_format::outcome_document_bytes(&failure.outcome_document()).unwrap();
            let read = fsl_replay::read_outcome_document(&bytes).expect("E4 outcome");
            assert_eq!(read.operation(), operation);
            let diagnostic = &read.diagnostics()[0];
            assert_eq!(diagnostic["details"], expected);
            assert_eq!(diagnostic["cause"], expected["kind"]);
            diagnostic["locus"].clone()
        };
        let located = || {
            let region =
                SourceRegion::new(RawSourceRef::new("test", "unit.native").unwrap(), 3, 9).unwrap();
            CompileRefusal::Emit(emit(), Some(region))
        };
        let expected_region = serde_json::json!({
            "kind":"region","source":{"authority":"test","identity":"unit.native"},"start":3,"end":9
        });
        assert_eq!(check(run(located())), expected_region);
        for with_results in [false, true] {
            let recompile = |compile, pointer| {
                let refusal = Box::new(compile);
                replay(if with_results {
                    ReplayRefusal::RecompileWithProtocolResults {
                        refusal,
                        pointer,
                        protocol_results: Vec::new(),
                    }
                } else {
                    ReplayRefusal::Recompile { refusal, pointer }
                })
            };
            assert_eq!(check(recompile(located(), None)), expected_region);
            let pointer = check(recompile(located(), Some("/dependencies/0".to_owned())));
            assert_eq!(pointer["kind"], "document");
            assert_eq!(pointer["path"], "replay.json");
            assert_eq!(pointer["pointer"], "/request/dependencies/0");
            assert!(check(recompile(CompileRefusal::Emit(emit(), None), None)).is_null());
        }
        for cause in [
            run(CompileRefusal::Limit(limit())),
            run(dependency(Some(emit()))),
            replay(ReplayRefusal::Recompile {
                refusal: Box::new(dependency(Some(emit()))),
                pointer: None,
            }),
            replay(ReplayRefusal::RecompileWithProtocolResults {
                refusal: Box::new(CompileRefusal::Link(LinkRefusal::SourceCapture(emit()))),
                protocol_results: Vec::new(),
                pointer: None,
            }),
        ] {
            assert!(check(cause).is_null());
        }
    }

    #[test]
    #[trace("FR-255-AC-50", "FSpec-FR-461-AC-1")]
    fn dependency_emission_limit_renders_original_counts() {
        for denial in [false, true] {
            let wrapped = || dependency(denial.then(emit));
            for (operation, cause) in [
                (Operation::Execute, run(wrapped())),
                (
                    Operation::Replay,
                    replay(ReplayRefusal::Recompile {
                        refusal: Box::new(wrapped()),
                        pointer: None,
                    }),
                ),
            ] {
                let failure = RunError::new(operation, cause, crate::Sources::default());
                let rendered = failure.value().unwrap();
                let bytes =
                    crate::outcome_format::outcome_document_bytes(&failure.outcome_document())
                        .unwrap();
                let read = fsl_replay::read_outcome_document(&bytes).expect("dependency outcome");
                let diagnostic = &read.diagnostics()[0];
                for value in [&rendered, diagnostic] {
                    let message = value["message"].as_str().unwrap();
                    assert!(
                        message.contains("lib/a") && message.contains("lib/b"),
                        "{value}"
                    );
                    if denial {
                        assert_eq!(value["code"], "stage_limit_exceeded");
                        assert!(
                            message.contains(
                                "E4 consuming-use metadata logical storage limit 9 reached (11)"
                            ),
                            "{message}"
                        );
                        assert!(
                            message.contains("--limit emit.use_location_storage=<n>"),
                            "{message}"
                        );
                        assert_eq!(
                            message.contains("stage_limits"),
                            operation == Operation::Replay,
                            "{message}"
                        );
                    } else {
                        assert_eq!(value["code"], "unsupported_projection");
                        assert!(
                            message.contains("does not emit a complete package"),
                            "{message}"
                        );
                        assert!(!message.contains("--limit"), "{message}");
                        assert!(value["details"].get("setting").is_none());
                    }
                }
            }
        }
    }
}
