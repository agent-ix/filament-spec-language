// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-491: the facade's state-clause evaluation entry. [`evaluate_clause`]
//! evaluates one authored state clause at one observation and returns a typed
//! [`ClauseEvaluation`] (`Completed`, `Undefined`, `Refused` or `Incomplete`).
//!
//! It is built on FR-109's `spine::run_clause` (the `Clause` selection) and
//! reuses its admission (FR-106) and evaluation (FR-107) unchanged. A
//! consumer reaches this module's items through the `fsl_replay` root and
//! never names [`crate::spine`] (ADR-011 FB-05, T-12 rule (a)).
//!
//! The observation is of the clause's own kind (FR-106 check 2): an invariant
//! is evaluated at a [`ClauseObservation::Current`] snapshot, a precondition
//! at a [`ClauseObservation::PreCall`] one. A mismatch is a refusal, never a
//! guess. The request supplies the snapshot document's bytes and the result
//! carries no identity of any document, package or source.

use std::collections::BTreeMap;

use filament_exact::{Cancel, Identifier, ValueLimits};
use filament_semantic_value::catalog::Category;
use fsl_foundation::{Code, SourceIdentity};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, ObservationLimits, SelectedAnchor, SelectedObject,
    SnapshotValue,
};

use crate::spine::clause::{run_clause, ClauseDisposition, ClauseRunRefusal};
use fsl_replay_spine::spine::{
    CallIncomplete, CallOutcome, CallValue, ClauseRunRequest, ClauseRunSelection, ClauseRunSource,
    ClauseRunStage, DependencyInput, RunRefusal, SpineLimits, SuppliedObservation,
};
use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
use ix_trace_rs::implements;

/// The observation a clause is evaluated at, of the clause's own kind. Each
/// variant carries the exact bytes of one `filament.state.snapshot/v1` document.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum ClauseObservation {
    /// An invariant's or constraint's current snapshot.
    Current {
        /// The snapshot document's bytes.
        snapshot: Vec<u8>,
        /// The selected anchor.
        anchor: SelectedAnchor,
        /// The self object; `None` for a state machine's context.
        self_object: Option<SelectedObject>,
    },
    /// A precondition's pre-call observation: the operation's pre state, the
    /// self object and the parameter values, before the operation runs.
    PreCall {
        /// The pre snapshot document's bytes.
        snapshot: Vec<u8>,
        /// The self object; `None` for a state machine's context.
        self_object: Option<SelectedObject>,
        /// Each declared parameter's value, by parameter name.
        parameters: BTreeMap<Identifier, SnapshotValue>,
    },
}

/// One clause evaluation: the unit, the clause and the observation.
#[derive(Debug)]
pub struct ClauseEvaluationRequest {
    /// The unit's four FR-001 labels.
    pub source: SourceIdentity,
    /// The package manifest's top-level name; never derived from source.
    pub package_name: String,
    /// The unit's display path; only displayed, never opened.
    pub path: String,
    /// The unit's source bytes.
    pub bytes: Vec<u8>,
    /// The domain package documents the unit selects, as supplied.
    pub packages: ModelPackageInput,
    /// The unit's dependency input.
    pub dependencies: DependencyInput,
    /// The authored state clause's declared name.
    pub clause: String,
    /// The observation to evaluate at.
    pub observation: ClauseObservation,
    /// The spine's stage limits.
    pub limits: SpineLimits,
    /// FR-106's observation limits, including `observation.input_bytes`.
    pub observation_limits: ObservationLimits,
    /// The value limits every value of the evaluation fits.
    pub accounting: ValueLimits,
    /// The handle the evaluation polls. The caller arms its deadline before
    /// the request runs.
    pub cancel: Cancel,
}

/// Why no value was computed (the `Refused` result).
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ClauseRefusal {
    /// The unit's source is empty.
    EmptySource,
    /// The observation bytes are not a readable `filament.state.snapshot/v1`
    /// document.
    UnreadableObservation,
    /// The observation is of the wrong kind for the clause (`wrong_snapshot`,
    /// `wrong-observation`): an invariant read at a pre-call observation or a
    /// precondition at a current one.
    WrongObservation,
    /// The unit names no state clause `name`.
    MissingClause {
        /// The requested clause name.
        name: String,
    },
    /// A refusal with a catalog code and cause: a compile refusal, an
    /// admission refusal, or an evaluation refusal.
    Coded {
        /// The stage that refused.
        stage: ClauseRunStage,
        /// The ADR-013 O-16 category.
        category: Category,
        /// The catalog code.
        code: &'static str,
        /// The catalog cause, empty when the stage names none.
        cause: &'static str,
    },
    /// A broken invariant of FSL itself.
    Fault {
        /// The stage that raised it.
        stage: &'static str,
        /// The invariant that broke.
        invariant: &'static str,
    },
}

/// Why the evaluation could not finish (the `Incomplete` result).
#[derive(Debug)]
#[non_exhaustive]
pub enum ClauseIncomplete {
    /// A family reported semantic incomplete details rather than a meter denial.
    Family(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// A value bound, a storage bound or a cancellation stopped the
    /// evaluation; the value carries its stop record.
    Accounting(CallIncomplete),
    /// The evaluation's inputs stopped at a resource bound or a cancel
    /// before a value was computed.
    Stopped {
        /// The catalog code.
        code: &'static str,
    },
    /// The original kernel stop that has no portable record.
    KernelStop(filament_exact::Stop),
    /// The observation lacks evidence the clause reads (an incomplete
    /// population or an unresolved closure), at admission, or its snapshot
    /// exceeds `observation.input_bytes` (`resource_exhausted`,
    /// `observation-input-bytes`) and is not read.
    Observation {
        /// The catalog code.
        code: &'static str,
        /// The catalog cause.
        cause: &'static str,
    },
}

/// The typed result of [`evaluate_clause`].
#[derive(Debug)]
#[non_exhaustive]
pub enum ClauseEvaluation {
    /// The clause evaluated: `true` when it holds at the observation,
    /// `false` when it does not.
    Completed(bool),
    /// The clause is undefined at the observation, for the reason's tabled
    /// spelling.
    Undefined {
        /// The reason's tabled spelling.
        reason: &'static str,
        /// The scanner's scalar index when the reason is malformed-number.
        detail: Option<fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail>,
    },
    /// The request was refused before a value was computed.
    Refused(ClauseRefusal),
    /// The evaluation could not finish.
    Incomplete(Box<ClauseIncomplete>),
}

/// FR-491: evaluate `request.clause` at `request.observation`.
pub fn evaluate_clause(request: ClauseEvaluationRequest) -> ClauseEvaluation {
    let ClauseEvaluationRequest {
        source,
        package_name,
        path,
        bytes,
        packages,
        dependencies,
        clause,
        observation,
        limits,
        observation_limits,
        accounting,
        cancel,
    } = request;
    if bytes.is_empty() {
        return ClauseEvaluation::Refused(ClauseRefusal::EmptySource);
    }
    let (snapshot_bytes, input) = match observation {
        ClauseObservation::Current {
            snapshot,
            anchor,
            self_object,
        } => (
            snapshot,
            Select::Current {
                anchor,
                self_object,
            },
        ),
        ClauseObservation::PreCall {
            snapshot,
            self_object,
            parameters,
        } => (
            snapshot,
            Select::PreCall {
                self_object,
                parameters,
            },
        ),
    };
    if u64::try_from(snapshot_bytes.len())
        .map_or(true, |len| len > observation_limits.document_bytes)
    {
        return ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Observation {
            code: Code::ResourceExhausted.as_str(),
            cause: "observation-input-bytes",
        }));
    }
    let supplied = match SuppliedObservation::from_document("snapshot", snapshot_bytes) {
        Ok(supplied) if is_snapshot_format(&supplied.format) => supplied,
        _ => return ClauseEvaluation::Refused(ClauseRefusal::UnreadableObservation),
    };
    let reference = supplied.reference.clone();
    let input = match input {
        Select::Current {
            anchor,
            self_object,
        } => ClauseSelectionInput::Current {
            snapshot: reference.clone(),
            anchor,
            self_object,
        },
        Select::PreCall {
            self_object,
            parameters,
        } => ClauseSelectionInput::PreCall {
            snapshot: reference.clone(),
            self_object,
            parameters,
        },
    };
    let run = ClauseRunRequest {
        clocks: Default::default(),
        package_name,
        source: ClauseRunSource::Program {
            identity: source,
            path,
            bytes,
        },
        packages,
        dependencies,
        snapshots: BTreeMap::from([(reference, supplied.bytes)]),
        invocations: BTreeMap::new(),
        selection: ClauseRunSelection::Clause(ClauseSelection {
            name: clause,
            input,
        }),
        limits,
        observation_limits,
        accounting,
        cancel,
    };
    match run_clause(run) {
        Ok(report) => settle(report.disposition),
        Err(ClauseRunRefusal::EmptySource) => ClauseEvaluation::Refused(ClauseRefusal::EmptySource),
    }
}

/// The observation half, before its snapshot is read.
enum Select {
    Current {
        anchor: SelectedAnchor,
        self_object: Option<SelectedObject>,
    },
    PreCall {
        self_object: Option<SelectedObject>,
        parameters: BTreeMap<Identifier, SnapshotValue>,
    },
}

fn coded(
    stage: ClauseRunStage,
    category: Category,
    code: &'static str,
    cause: &'static str,
) -> ClauseEvaluation {
    ClauseEvaluation::Refused(ClauseRefusal::Coded {
        stage,
        category,
        code,
        cause,
    })
}

/// Whether a supplied observation document declares the snapshot format. The
/// format member is the wire spelling of the document's identity.
#[ix_trace_rs::string_edge]
fn is_snapshot_format(format: &str) -> bool {
    format == "filament.state.snapshot/v1"
}

/// Whether an admission refusal is the coded `wrong_snapshot` /
/// `wrong-observation` refusal, whose code and cause are the catalog spellings
/// the admission record carries.
#[ix_trace_rs::string_edge]
fn is_wrong_observation(record: &AdmissionRecord) -> bool {
    record.catalog.code() == Code::WrongSnapshot.as_str()
        && record.catalog.cause() == "wrong-observation"
}

/// A disposition a `Clause` selection over a program source never reaches.
fn unreachable_disposition() -> ClauseEvaluation {
    ClauseEvaluation::Refused(ClauseRefusal::Fault {
        stage: "clause-evaluation",
        invariant: "clause-selection-disposition",
    })
}

#[implements("FR-491-AC-3")]
fn settle(mut disposition: ClauseDisposition) -> ClauseEvaluation {
    let stage = disposition.stage();
    let category = disposition.category();
    match &mut disposition {
        ClauseDisposition::Evaluate(_) => match disposition
            .take_evaluation()
            .expect("matched evaluation disposition")
        {
            CallOutcome::Completed(CallValue::Boolean(value)) => ClauseEvaluation::Completed(value),
            CallOutcome::Undefined { reason, detail, .. } => {
                ClauseEvaluation::Undefined { reason, detail }
            }
            CallOutcome::Incomplete(incomplete) => {
                ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Accounting(incomplete)))
            }
            CallOutcome::FamilyIncomplete(cause) => {
                ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Family(cause)))
            }
            CallOutcome::RelationshipIncomplete(_) | CallOutcome::RelationshipLimit(_) => {
                ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Stopped {
                    code: "incomplete-relationship-correlation",
                }))
            }
            CallOutcome::Refused(refusal) => {
                let (fsl_replay_spine::spine::CallRefusal::Record { code, .. }
                | fsl_replay_spine::spine::CallRefusal::Family { code, .. }) = &refusal;
                coded(stage, category, code.code(), code.cause())
            }
            CallOutcome::Completed(_) => unreachable_disposition(),
        },
        ClauseDisposition::Compile(refusal) => coded(
            stage,
            category,
            refusal.code().as_str(),
            refusal.cause().unwrap_or(""),
        ),
        ClauseDisposition::MissingName { name } => {
            ClauseEvaluation::Refused(ClauseRefusal::MissingClause {
                name: std::mem::take(name),
            })
        }
        ClauseDisposition::PackageAdmission(failure) => match failure.as_ref() {
            filament_eval::CallAdmissionFailure::Refused(admission) => coded(
                stage,
                category,
                admission.record.catalog.code(),
                admission.record.catalog.cause(),
            ),
            filament_eval::CallAdmissionFailure::Incomplete(admission) => {
                ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Observation {
                    code: admission.record.catalog.code(),
                    cause: admission.record.catalog.cause(),
                }))
            }
        },
        ClauseDisposition::Admit(AdmissionFailure::Refused(record)) => {
            if is_wrong_observation(record) {
                ClauseEvaluation::Refused(ClauseRefusal::WrongObservation)
            } else {
                coded(
                    stage,
                    category,
                    record.catalog.code(),
                    record.catalog.cause(),
                )
            }
        }
        ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Refused(record),
            ..
        } => {
            if is_wrong_observation(record) {
                ClauseEvaluation::Refused(ClauseRefusal::WrongObservation)
            } else {
                coded(
                    stage,
                    category,
                    record.catalog.code(),
                    record.catalog.cause(),
                )
            }
        }
        ClauseDisposition::Admit(AdmissionFailure::Incomplete(record)) => {
            ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Observation {
                code: record.catalog.code(),
                cause: record.catalog.cause(),
            }))
        }
        ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Incomplete(record),
            ..
        } => ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Observation {
            code: record.catalog.code(),
            cause: record.catalog.cause(),
        })),
        ClauseDisposition::Admit(AdmissionFailure::Fault(fault))
        | ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Fault(fault),
            ..
        }
        | ClauseDisposition::EvaluateFault(fault) => {
            ClauseEvaluation::Refused(ClauseRefusal::Fault {
                stage: fault.stage(),
                invariant: fault.invariant(),
            })
        }
        ClauseDisposition::Admit(AdmissionFailure::Stopped(stop))
        | ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Stopped(stop),
            ..
        } => ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Stopped {
            code: fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop)
                .0
                .as_str(),
        })),
        ClauseDisposition::Admit(AdmissionFailure::Recorded(record))
        | ClauseDisposition::SnapshotAdmission {
            failure: AdmissionFailure::Recorded(record),
            ..
        } => ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Stopped {
            code: fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record)
                .0
                .as_str(),
        })),
        // A refusal of the evaluation's own inputs (a dangling reference, a
        // value of the wrong kind, a supplied-value or storage stop): its
        // catalog code, as `Coded`, or `Incomplete` when it is a resource
        // stop (category incomplete).
        ClauseDisposition::ArgumentRefusal(refusal) => {
            if let RunRefusal::KernelStop(stop) = refusal.as_ref() {
                return ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::KernelStop(
                    stop.clone(),
                )));
            }
            let code = refusal.code().as_str();
            if category == Category::Incomplete {
                ClauseEvaluation::Incomplete(Box::new(ClauseIncomplete::Stopped { code }))
            } else {
                coded(stage, category, code, "")
            }
        }
        ClauseDisposition::UseSource { .. }
        | ClauseDisposition::ConsumingSlot { .. }
        | ClauseDisposition::UnknownLanguage { .. }
        | ClauseDisposition::ExtractionClauseCount { .. }
        | ClauseDisposition::NotAPredicate { .. }
        | ClauseDisposition::FrameViolation(_)
        | ClauseDisposition::OperationContractViolation(_)
        | ClauseDisposition::Temporal(_)
        | ClauseDisposition::TemporalRefusal(_)
        | ClauseDisposition::TraceRefused(_)
        | ClauseDisposition::ProgressContradiction(_)
        | ClauseDisposition::TemporalValuation(_) => unreachable_disposition(),
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// The original partial clause is evaluated only after genuine Kernel preparation.
    #[trace("TC-1274", "FR-491-AC-4")]
    #[test]
    fn a_clause_with_no_value_at_the_observation_is_undefined() {
        use filament_semantic_value::checking::CheckMode;
        use serde_json::json;

        let evaluate = |version: i64| {
            let population = "ix://example/config-version/config_history";
            let reference = fsl_semantics::model::observation::DocumentRef {
                authority: "t".to_owned(),
                identity: "ix://t/current".to_owned(),
            };
            let snapshot = json!({
                "format":"filament.state.snapshot/v1",
                "identity":{"authority":"t","identity":"ix://t/current"},
                "observation":"current", "model":{"identity":"example/config-version"},
                "anchor":{"kind":"handler","name":"validate"},
                "populations":[{"population":population,"complete":true,"objects":[{
                    "key":"root","type":"ix://example/config-version/ConfigVersion",
                    "fields":{"versionNumber":{"integer":version.to_string()},"parent":{"absent":{}}}
                }]}]
            }).to_string().into_bytes();
            let source = b"language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.model.complete/v1\";\n\
                model Config = \"example/config-version\";\n\
                function quotient using v(x: Integer): Integer pure { 10 mod x }\n\
                invariant Quotient using v on Config::ConfigVersion at current { quotient(self.versionNumber) >= 0 }\n";
            let request = ClauseRunRequest {
                clocks: Default::default(),
                source: ClauseRunSource::Program {
                    identity: SourceIdentity::new("a", "u"),
                    path: "unit.native".to_owned(),
                    bytes: source.to_vec(),
                },
                package_name: "fixture".to_owned(),
                packages: {
                    let fixture = fsl_replay_base::test_support::FixtureContext::new();
                    fsl_model_intake::package_input(
                        [
                            include_bytes!("../../examples/config-version/model.semantic-ir.json")
                                .as_slice(),
                        ],
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .unwrap()
                },
                dependencies: DependencyInput::default(),
                snapshots: BTreeMap::from([(reference.clone(), snapshot)]),
                invocations: BTreeMap::new(),
                selection: ClauseRunSelection::Clause(ClauseSelection {
                    name: "Quotient".to_owned(),
                    input: ClauseSelectionInput::Current {
                        snapshot: reference,
                        anchor: SelectedAnchor {
                            kind: fsl_semantics::model::observation::AnchorKind::Handler,
                            name: "validate".to_owned(),
                        },
                        self_object: Some(SelectedObject {
                            population: fsl_semantics::model::key::PopulationKey::decode(
                                population.to_owned(),
                            ),
                            key: "root".to_owned(),
                        }),
                    },
                }),
                limits: SpineLimits::default(),
                observation_limits: ObservationLimits::default(),
                accounting: fsl_replay_base::test_support::scalar_limits(),
                cancel: filament_exact::Cancel::new(),
            };
            let modes = BTreeMap::from([("quotient".to_owned(), CheckMode::Kernel)]);
            let report = crate::spine::clause::run_clause_with_function_modes(request, &[], &modes)
                .expect("the checked clause reports its actual evaluation");
            settle(report.disposition)
        };
        let result = evaluate(0);
        assert!(
            matches!(
                result,
                ClauseEvaluation::Undefined {
                    reason: "division-by-zero",
                    detail: None,
                }
            ),
            "{result:?}"
        );
        let defined = evaluate(1);
        assert!(
            matches!(defined, ClauseEvaluation::Completed(true)),
            "{defined:?}"
        );
    }

    /// FR-491-AC-4: an S6a `Undefined` outcome of the clause is the typed
    /// `Undefined` result, carrying the reason's tabled spelling, and is
    /// neither a value nor a refusal.
    #[trace("TC-1274", "FR-491-AC-4")]
    #[test]
    fn an_undefined_evaluation_settles_as_undefined() {
        let undefined = settle(ClauseDisposition::Evaluate(CallOutcome::Undefined {
            detail: None,
            operation: None,
            reason: "division-by-zero",
            location: None,
        }));
        assert!(
            matches!(
                undefined,
                ClauseEvaluation::Undefined {
                    reason: "division-by-zero",
                    detail: None,
                }
            ),
            "{undefined:?}"
        );
        let holds = settle(ClauseDisposition::Evaluate(CallOutcome::Completed(
            CallValue::Boolean(true),
        )));
        assert!(
            matches!(holds, ClauseEvaluation::Completed(true)),
            "{holds:?}"
        );
    }

    #[test]
    #[trace("FSpec-FR-478-AC-13")]
    fn the_clause_outcome_retains_the_malformed_number_scalar_index() {
        let detail = fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail {
            scalar_index: fsl_foundation::scalar_wire::U64String(3),
        };
        let outcome = settle(ClauseDisposition::Evaluate(CallOutcome::Undefined {
            reason: "malformed-number",
            detail: Some(detail),
            operation: Some("filament.op.string.to_integer"),
            location: None,
        }));
        assert!(matches!(outcome, ClauseEvaluation::Undefined {
            reason: "malformed-number",
            detail: Some(found),
        } if found == detail));
    }

    /// FR-491-AC-7: a refusal of the evaluation's inputs settles by its own
    /// cause, not as a fault.
    #[trace("TC-1274", "FR-491-AC-7")]
    #[test]
    fn an_input_refusal_settles_by_its_cause() {
        use fsl_replay_spine::spine::RunRefusal;
        let dangling = settle(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::DanglingReference { position: 0 },
        )));
        assert!(
            matches!(
                dangling,
                ClauseEvaluation::Refused(ClauseRefusal::Coded {
                    stage: ClauseRunStage::Admit,
                    code: "dangling_reference",
                    ..
                })
            ),
            "{dangling:?}"
        );
        let wrong_kind = settle(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::WrongValueKind { position: 1 },
        )));
        assert!(
            matches!(
                wrong_kind,
                ClauseEvaluation::Refused(ClauseRefusal::Coded {
                    code: "invalid_runtime_input",
                    ..
                })
            ),
            "{wrong_kind:?}"
        );
        let stopped = settle(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::Cancelled(filament_exact::CancelCause::Requested),
        )));
        assert!(
            matches!(
                &stopped,
                ClauseEvaluation::Incomplete(incomplete)
                    if matches!(incomplete.as_ref(), ClauseIncomplete::Stopped { code: "cancelled" })
            ),
            "{stopped:?}"
        );
    }
}
