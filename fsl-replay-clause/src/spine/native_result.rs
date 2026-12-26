// SPDX-License-Identifier: AGPL-3.0-or-later
//! Translate higher clause decisions to native wire values.

use crate::spine::clause::ClauseDisposition;
use fsl_foundation::diagnostic::{Code, Locus};
use fsl_replay_base::outcome::locus::OutcomeLocus;
use fsl_replay_base::result::wire::temporal::TemporalWire;
use fsl_replay_spine::spine::call::RunRefusalExt as _;
use fsl_replay_spine::spine::native_result::wire::{
    Category, Disposition, FrameWitnessRecord, InternalFault, ModelLimits, OperationContract,
    Outcome, OutcomeValue, RefusalRecord,
};
use fsl_replay_spine::spine::native_result::{
    temporal, wire, ClauseItemSource, ExtractionRecord, ItemRecord, NativeClauseRun,
    NativeRunResultError,
};
use fsl_replay_spine::spine::{
    CallLocation, CallLocusRecord, FieldValue, Located, RefusalLocus, RunSpan,
};
use fsl_replay_spine::spine::{CallOutcome, CallRefusal, CallValue};
use fsl_replay_spine::spine::{CompileRefusal, RunRefusal};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

mod clause_report;

fn record_stop(stop: filament_exact::Stop) -> NativeRunResultError {
    NativeRunResultError::from_kernel(stop, fsl_replay_spine::route::BUILDER_BYTES_SETTING)
}

/// An occurrence locus is spelled under the originating wire limits.
fn outcome_locus(
    locus: &Locus,
    wire: &fsl_foundation::identity_text::WireLimits<'_>,
) -> Result<OutcomeLocus, NativeRunResultError> {
    OutcomeLocus::of(locus, wire.bounds, wire.storage).map_err(record_stop)
}

/// The writer's fixed wire limits: it has no caller route.
fn wire_limits() -> fsl_foundation::identity_text::WireLimits<'static> {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    fsl_foundation::identity_text::WireLimits::new(bounds, storage)
}

trait ClauseDispositionWire: Sized {
    fn of(
        value: &ClauseDisposition,
        counterexample: Option<
            &fsl_replay_base::model_check::counterexample::ClauseRunCounterexample,
        >,
        selection: Option<&fsl_replay_spine::spine::ClauseRunSelection>,
        refused_at: Option<u64>,
        output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
        wire: &fsl_foundation::identity_text::WireLimits<'_>,
    ) -> Result<Self, NativeRunResultError>;
}

/// Preserve the missing-name refusal and explain ordinary clause selection.
#[implements("FR-710-AC-16")]
fn missing_name_refusal(
    name: &str,
    selection: Option<&fsl_replay_spine::spine::ClauseRunSelection>,
) -> RefusalRecord {
    use fsl_replay_spine::spine::ClauseRunSelection;

    let mut refusal = RefusalRecord::new(Code::MissingDeclaration.as_str(), Some("missing-name"))
        .fields(BTreeMap::from([("name", name.to_owned())]));
    if matches!(
        selection,
        Some(ClauseRunSelection::Clause(_) | ClauseRunSelection::ClauseWithPath { .. })
    ) {
        refusal.message = Some(format!(
            "`{name}` names no unit state clause; only unit state clauses are selected by name \
             (FR-366). For model type invariants, put \
             {{\"value_invariants\":{{\"snapshot\":\"current\"}}}} in items.selections."
        ));
    }
    refusal
}

impl ClauseDispositionWire for Disposition {
    #[implements("FR-531-AC-69")]
    #[implements("FR-267-AC-14")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-710-AC-16")]
    fn of(
        value: &ClauseDisposition,
        counterexample: Option<
            &fsl_replay_base::model_check::counterexample::ClauseRunCounterexample,
        >,
        selection: Option<&fsl_replay_spine::spine::ClauseRunSelection>,
        refused_at: Option<u64>,
        mut output_owner: Option<&mut fsl_foundation::budget::OutputAdmission>,
        wire: &fsl_foundation::identity_text::WireLimits<'_>,
    ) -> Result<Self, NativeRunResultError> {
        let mut result = Disposition::new(value.stage(), Category::of(value.category()), None);
        result.truth = value.truth();
        match value.semantic() {
            ClauseDisposition::ConsumingSlot { .. } => {
                unreachable!("semantic strips slot wrappers")
            }
            ClauseDisposition::UseSource { failure, .. } => {
                let catalog = failure.catalog_code();
                result.refusal = Some(RefusalRecord::new(catalog.code(), Some(catalog.cause())));
            }
            ClauseDisposition::Compile(refusal) => {
                let mut record = RefusalRecord::new(refusal.code().as_str(), refusal.cause());
                record.locus = refusal
                    .region()
                    .map(|region| RefusalLocus::from(OutcomeLocus::of_region(region)));
                let mut source: &CompileRefusal = refusal.as_ref();
                while let CompileRefusal::Dependency { refusal, .. } = source {
                    source = refusal.as_ref();
                }
                if let Some(fields) = source.fields() {
                    record = record.fields(fields);
                }
                if let CompileRefusal::Limit(limit) = source {
                    record.locus = limit
                        .locus()
                        .map(|locus| outcome_locus(locus, wire))
                        .transpose()?
                        .map(RefusalLocus::from);
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::UnknownLanguage { language } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::UnknownLanguage.as_str(), None)
                        .fields(BTreeMap::from([("language", language.clone())])),
                );
            }
            ClauseDisposition::ExtractionClauseCount { actual } => {
                result.refusal = Some(
                    RefusalRecord::new(Code::ExtractionClauseCount.as_str(), None)
                        .fields(BTreeMap::from([("actual", actual.to_string())])),
                );
            }
            ClauseDisposition::MissingName { name } => {
                result.refusal = Some(missing_name_refusal(name, selection));
            }
            ClauseDisposition::NotAPredicate {
                name,
                actual,
                result_type_locus,
            } => {
                let mut refusal =
                    RefusalRecord::new(Code::IllTyped.as_str(), Some("type-mismatch"))
                        .fields(BTreeMap::from([("name", name.clone())]));
                refusal.message = Some(format!(
                    "function `{name}` returns `{actual}`; a claim selection needs a function whose result is `Boolean`"
                ));
                refusal.locus = result_type_locus.as_ref().map(|(file, span)| {
                    RefusalLocus::Located(Located::Native {
                        file: file.clone(),
                        span: RunSpan::from(*span),
                    })
                });
                result.refusal = Some(refusal);
            }
            ClauseDisposition::PackageAdmission(failure) => {
                let (filament_eval::CallAdmissionFailure::Refused(admission)
                | filament_eval::CallAdmissionFailure::Incomplete(admission)) = failure.as_ref();
                let record = &admission.record;
                result.refusal = Some(
                    RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                        .fields(record.fields.clone()),
                );
            }
            ClauseDisposition::Admit(failure) => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
                // The routes carry a stopped admission as its stop record
                // (`stopped_disposition`); one here is a broken invariant.
                fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_) => {
                    result.internal_fault = Some(InternalFault::new(
                        "clause",
                        "a-stopped-admission-is-carried-as-a-stop-record",
                    ));
                }
            },
            ClauseDisposition::SnapshotAdmission {
                failure,
                document,
                path,
            } => match failure {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                    let mut refusal =
                        RefusalRecord::new(record.catalog.code(), Some(record.catalog.cause()))
                            .fields(record.fields.clone());
                    refusal.locus = fsl_replay_base::outcome::locus::snapshot_admission_locus(
                        record,
                        document,
                        path.as_deref(),
                    )
                    .map(RefusalLocus::from);
                    result.refusal = Some(refusal);
                }
                fsl_semantics::model::observation::AdmissionFailure::Fault(fault) => {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                }
                // The routes carry a stopped admission as its stop record
                // (`stopped_disposition`); one here is a broken invariant.
                fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_) => {
                    result.internal_fault = Some(InternalFault::new(
                        "clause",
                        "a-stopped-admission-is-carried-as-a-stop-record",
                    ));
                }
            },
            ClauseDisposition::ArgumentRefusal(refusal) => {
                if let RunRefusal::Fault(fault) = refusal.as_ref() {
                    result.internal_fault =
                        Some(InternalFault::new(fault.stage(), fault.invariant()));
                    return Ok(result);
                }
                // A carried stop is the run's outcome, never a refusal.
                if let RunRefusal::Stopped(record) = refusal.as_ref() {
                    result.outcome = Some(Outcome::stopped(record));
                    return Ok(result);
                }
                if let RunRefusal::KernelStop(stop) = refusal.as_ref() {
                    return Err(record_stop(stop.clone()));
                }
                let cause = match refusal.as_ref() {
                    RunRefusal::Cancelled(_)
                    | RunRefusal::Supplied(_)
                    | RunRefusal::Reference(_)
                        if refusal.cancel_cause().is_some() =>
                    {
                        refusal.execution_cause()
                    }
                    RunRefusal::SourceEnum(error) => RunRefusal::source_enum_cause(error),
                    RunRefusal::ReferenceCatalog(error) => {
                        fsl_replay_spine::spine::run_value::catalog_error_cause(error)
                    }
                    RunRefusal::Reference(error) => {
                        fsl_replay_spine::spine::run_value::reference_error_cause(error)
                    }
                    RunRefusal::Compile(compile) => compile.cause(),
                    RunRefusal::DanglingReference { .. } => {
                        Some("absent-target-in-complete-population")
                    }
                    RunRefusal::Fault(_) => None,
                    RunRefusal::SourceNotSupplied { .. } => Some("missing-member"),
                    RunRefusal::Argument { defect, .. } => Some(defect.cause),
                    RunRefusal::UnsupportedParameter { .. } | RunRefusal::PackageProjection(_) => {
                        Some("unsupported-feature")
                    }
                    RunRefusal::MissingDeclaration { .. }
                    | RunRefusal::RunTokenExhausted
                    | RunRefusal::UnsupportedResult { .. }
                    | RunRefusal::UnknownParameter { .. }
                    | RunRefusal::DuplicateArgument { .. }
                    | RunRefusal::UnboundParameter { .. }
                    | RunRefusal::WrongValueKind { .. }
                    | RunRefusal::Admission { .. }
                    | RunRefusal::UnsupportedHelper(_)
                    | RunRefusal::PrepareLimit(_)
                    | RunRefusal::RelationshipRequest { .. }
                    | RunRefusal::Stopped(_)
                    | RunRefusal::KernelStop(_)
                    | RunRefusal::Cancelled(_) => None,
                    RunRefusal::Unsupported(entry) => Some(entry.catalog_code().cause()),
                    RunRefusal::Supplied(stop) => fsl_eval::value::supplied_stop_cause(stop),
                    RunRefusal::ObjectEnvironment(record) => Some(record.catalog.cause()),
                    RunRefusal::PopulationIncomplete { incomplete, .. } => {
                        Some(incomplete.cause.as_str())
                    }
                    // A storage refusal is an environment failure, never a
                    // stop: it names no allocation cause.
                    RunRefusal::Storage { .. } => None,
                };
                let mut record = RefusalRecord::new(refusal.code().as_str(), cause);
                match refusal.as_ref() {
                    RunRefusal::SourceEnum(error) => {
                        let fields: BTreeMap<&'static str, String> = match error.as_ref() {
                            fsl_package_base::SourceEnumCatalogError::Native(error) => {
                                let mut fields =
                                    BTreeMap::from([("code", error.code().as_str().to_owned())]);
                                if let Some(locus) = error.locus() {
                                    fields.insert("locus", format!("{locus:?}"));
                                }
                                fields
                            }
                            fsl_package_base::SourceEnumCatalogError::UnsupportedSourceScope(
                                scope,
                            ) => BTreeMap::from([
                                (
                                    "declaration",
                                    serde_json::to_string(scope.declaration())
                                        .expect("admitted enum declaration metadata serializes"),
                                ),
                                (
                                    "qualified_declaration",
                                    serde_json::to_string(scope.qualified_declaration())
                                        .expect("qualified enum declaration text serializes"),
                                ),
                            ]),
                            fsl_package_base::SourceEnumCatalogError::Allocation
                            | fsl_package_base::SourceEnumCatalogError::InvalidJoinedInvariant {
                                ..
                            }
                            | fsl_package_base::SourceEnumCatalogError::ConflictingMember {
                                ..
                            }
                            | fsl_package_base::SourceEnumCatalogError::MissingNativePermission
                            | fsl_package_base::SourceEnumCatalogError::MissingIdentityWitness => {
                                BTreeMap::new()
                            }
                        };
                        if !fields.is_empty() {
                            record = record.fields(fields);
                        }
                    }
                    RunRefusal::Reference(error) => {
                        let fields = match error.as_ref() {
                            fsl_replay_base::reference_codec::ReferenceCodecError::Native {
                                cause, ..
                            } => match cause {
                                fsl_semantics::model::observation::AdmissionFailure::Refused(
                                    admission,
                                )
                                | fsl_semantics::model::observation::AdmissionFailure::Incomplete(
                                    admission,
                                ) => admission.fields.clone(),
                                fsl_semantics::model::observation::AdmissionFailure::Fault(_)
                                | fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_) => {
                                    BTreeMap::new()
                                }
                            },
                            fsl_replay_base::reference_codec::ReferenceCodecError::HelperUnavailable {
                                ..
                            }
                            | fsl_replay_base::reference_codec::ReferenceCodecError::IdentityCopy {
                                ..
                            }
                            | fsl_replay_base::reference_codec::ReferenceCodecError::Universe { .. }
                            | fsl_replay_base::reference_codec::ReferenceCodecError::Transition { .. }
                            | fsl_replay_base::reference_codec::ReferenceCodecError::Refused { .. }
                            | fsl_replay_base::reference_codec::ReferenceCodecError::Key { .. } => {
                                BTreeMap::new()
                            }
                        };
                        let mut fields = fields;
                        if let Some((helper, tracking)) =
                            fsl_replay_spine::spine::run_value::references::reference_helper_details(
                                error,
                            )
                        {
                            fields.insert("helper", helper.to_owned());
                            fields.insert("tracking", tracking.to_owned());
                        }
                        fields.insert(
                            "path",
                            fsl_replay_spine::spine::run_value::reference_error_pointer(error)
                                .to_owned(),
                        );
                        record = record.fields(fields);
                    }
                    RunRefusal::Compile(compile) => {
                        record.locus = compile
                            .region()
                            .map(|region| RefusalLocus::from(OutcomeLocus::of_region(region)));
                    }
                    RunRefusal::MissingDeclaration { function }
                    | RunRefusal::UnsupportedResult { function, .. } => {
                        record = record.fields(BTreeMap::from([("function", function.clone())]));
                    }
                    RunRefusal::UnknownParameter { parameter }
                    | RunRefusal::DuplicateArgument { parameter }
                    | RunRefusal::UnboundParameter { parameter } => {
                        record = record.fields(BTreeMap::from([("parameter", parameter.clone())]));
                    }
                    RunRefusal::Argument { position, defect } => {
                        let mut fields = BTreeMap::from([
                            ("position", position.to_string()),
                            ("path", defect.path.clone()),
                        ]);
                        if let Some(violated) = &defect.unit_bound {
                            fields.insert("constraint", violated.constraint.clone());
                            fields.insert("keyword", violated.keyword.to_owned());
                            fields.insert("bound", violated.bound.clone());
                        }
                        record = record.fields(fields);
                    }
                    RunRefusal::WrongValueKind { position }
                    | RunRefusal::UnsupportedParameter { position } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    RunRefusal::Admission { position, refusal } => {
                        let mut fields = BTreeMap::from([("position", position.to_string())]);
                        match &refusal.cause {
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignModelSelection {
                                actual,
                                expected,
                            } => match actual {
                                fsl_semantics::model::refusal::OfferedSelection::Document(
                                    model_identity,
                                ) => {
                                    fields.insert("model_identity", model_identity.clone());
                                    fields.insert("expected", format_model_selection(expected));
                                }
                                fsl_semantics::model::refusal::OfferedSelection::Population(
                                    population,
                                ) => {
                                    fields.insert("population", format_declaration_key(population));
                                    fields.insert("expected", format_model_selection(expected));
                                }
                            },
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignType {
                                member,
                                type_name,
                            } => {
                                fields.insert("member", member.clone());
                                fields.insert("type", format_declaration_key(type_name));
                            }
                            fsl_semantics::model::normalize::ModelRefusalCause::ForeignUniverse {
                                required,
                                supplied,
                                ..
                            } => {
                                fields.insert("required", required.clone());
                                fields.insert("supplied", supplied.clone());
                            }
                            _ => {}
                        }
                        record = record.fields(fields);
                    }
                    RunRefusal::DanglingReference { position }
                    | RunRefusal::Storage { position, .. } => {
                        record =
                            record.fields(BTreeMap::from([("position", position.to_string())]));
                    }
                    RunRefusal::ObjectEnvironment(admission) => {
                        record = record.fields(admission.fields.clone());
                    }
                    RunRefusal::PopulationIncomplete {
                        position,
                        incomplete,
                    } => {
                        let mut fields = BTreeMap::new();
                        fields.insert("cause", incomplete.cause.as_str().to_owned());
                        fields.insert("position", position.to_string());
                        record = record.fields(fields);
                    }
                    RunRefusal::SourceNotSupplied { .. } => {
                        record = record.fields(BTreeMap::from([("field", "sources".to_owned())]));
                    }
                    RunRefusal::RelationshipRequest { member } => {
                        record = record.fields(BTreeMap::from([("path", member.clone())]));
                    }
                    // A stop returned above; a catalog refusal names no fields.
                    RunRefusal::Stopped(_)
                    | RunRefusal::KernelStop(_)
                    | RunRefusal::ReferenceCatalog(_) => {}
                    RunRefusal::PackageProjection(view) => {
                        let mut fields = BTreeMap::from([
                            ("package", view.package().to_owned()),
                            ("reason", view.reason().name()),
                        ]);
                        if let Some(key) = view.locus().key() {
                            let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
                            let text =
                                key.to_identity_text(bounds, storage).map_err(record_stop)?;
                            fields.insert("node", text.as_str().to_owned());
                        }
                        record = record.fields(fields);
                    }
                    RunRefusal::Unsupported(entry) => {
                        let payload = entry.payload();
                        let mut fields = BTreeMap::from([("backend", payload.backend.to_owned())]);
                        if let Some(construct) = payload.construct {
                            fields.insert("construct", construct.to_owned());
                        }
                        if let Some(name) =
                            fsl_replay_spine::spine::call::untranslatable_construct_name(entry)
                        {
                            fields.insert("construct_name", name);
                        }
                        if let Some(location) = payload.location {
                            let wire_location = match location {
                                filament_eval::UntranslatableLocation::Expression(location) => {
                                    serde_json::to_string(&CallLocation::from(location)).ok()
                                }
                                filament_eval::UntranslatableLocation::FunctionParameter {
                                    function,
                                    slot,
                                } => Some(serde_json::json!({
                                    "kind": "function-parameter",
                                    "function": format!("{function:?}"),
                                    "slot": slot,
                                }).to_string()),
                            };
                            if let Some(value) = wire_location {
                                fields.insert("location", value);
                            }
                        }
                        record = record.fields(fields);
                    }
                    RunRefusal::PrepareLimit(limit) => {
                        record = record.fields(BTreeMap::from([
                            ("setting", limit.setting.name().to_owned()),
                            ("bound", limit.bound.to_string()),
                            ("actual", limit.actual.to_string()),
                        ]));
                    }
                    RunRefusal::Fault(_)
                    | RunRefusal::RunTokenExhausted
                    | RunRefusal::Cancelled(_)
                    | RunRefusal::Supplied(_)
                    | RunRefusal::UnsupportedHelper(_) => {}
                }
                result.refusal = Some(record);
            }
            ClauseDisposition::Evaluate(outcome) => match outcome {
                CallOutcome::Completed(CallValue::Boolean(value)) => {
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Boolean { value: *value },
                    });
                }
                CallOutcome::Completed(CallValue::Integer(value)) => {
                    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
                    let decimal = value
                        .to_decimal_text(bounds, storage)
                        .map_err(record_stop)?;
                    result.outcome = Some(Outcome::Completed {
                        value: OutcomeValue::Integer {
                            decimal: decimal.as_str().to_owned(),
                        },
                    });
                }
                CallOutcome::Completed(CallValue::Reference(_) | CallValue::Written(_)) => {
                    result.category = Category::InternalFailure;
                    result.internal_fault = Some(InternalFault::new(
                        "native-result",
                        "clause-completes-reference",
                    ));
                }
                CallOutcome::Refused(refusal) => {
                    result.outcome = Some(match refusal {
                        CallRefusal::Record {
                            code,
                            fields,
                            locus,
                            location,
                        } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: Some(wire::text_fields(fields)),
                            locus: locus.as_ref().map(|locus| CallLocusRecord {
                                file: locus.file.clone(),
                                span: RunSpan::from(locus.span),
                            }),
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                        CallRefusal::Family { code, location } => Outcome::Refused {
                            code: code.code().to_owned(),
                            cause: code.cause().to_owned(),
                            fields: None,
                            locus: None,
                            location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                        },
                    });
                }
                CallOutcome::Undefined { reason, .. } => {
                    result.outcome = Some(Outcome::undefined(reason));
                }
                CallOutcome::Incomplete(incomplete) => {
                    result.outcome = Some(Outcome::stopped(&incomplete.stop));
                }
                CallOutcome::FamilyIncomplete(cause) => {
                    let fields = cause
                        .projected_fields()
                        .map_err(NativeRunResultError::IncompleteProjection)?
                        .map(|fields| {
                            let owner = output_owner
                                .as_deref_mut()
                                .ok_or(fsl_replay_base::result::CauseCodecError::OutputAdmissionUnavailable)?;
                            fsl_replay_base::result::projected_fields_json(fields, owner, wire)
                        })
                        .transpose()
                        .map_err(NativeRunResultError::Witness)?;
                    let value_path = cause
                        .source_value_path()
                        .map(|path| {
                            fsl_replay_base::result::runtime_value_path_json(
                                path,
                                output_owner.as_deref_mut(),
                                wire,
                            )
                        })
                        .transpose()?;
                    result.outcome = Some(Outcome::FamilyIncomplete {
                        code: cause.code.clone(),
                        cause: cause.cause.clone(),
                        fields,
                        occurrence_index: cause.occurrence_index,
                        value_path,
                    });
                }
                CallOutcome::RelationshipIncomplete(_) => {
                    result.outcome = Some(Outcome::incomplete("relationship-correlation"));
                }
                CallOutcome::RelationshipLimit(limit) => {
                    result.outcome = Some(Outcome::incomplete(limit));
                }
            },
            ClauseDisposition::FrameViolation(witness) => {
                let mut record = RefusalRecord::new(witness.code.as_str(), Some(witness.cause));
                record.frame_witness = Some(FrameWitnessRecord::from(witness.as_ref()));
                result.refusal = Some(record);
            }
            ClauseDisposition::OperationContractViolation(witness) => {
                result.outcome = Some(Outcome::Completed {
                    value: OutcomeValue::Boolean { value: false },
                });
                result.operation_contract = Some(OperationContract::from(witness));
            }
            ClauseDisposition::EvaluateFault(fault) => {
                result.internal_fault = Some(InternalFault::new(fault.stage(), fault.invariant()));
            }
            // A valuation is read by the TL cross-evaluation (FR-931), never
            // written as a clause-run result.
            ClauseDisposition::TemporalValuation(_) => {
                result.internal_fault = Some(InternalFault::new(
                    "clause-run",
                    "a-valuation-is-not-a-clause-run-result",
                ));
            }
            ClauseDisposition::Temporal(verdict) => {
                let (wire, outcome) =
                    temporal::verdict_wire(verdict, counterexample, output_owner, *wire)?;
                // FR-267: an `Undefined` that is a violation does not hold.
                if matches!(wire, TemporalWire::Undefined { .. }) {
                    result.truth = Some(false);
                }
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = outcome;
            }
            ClauseDisposition::TemporalRefusal(
                fsl_replay_spine::spine::TemporalTraceRefusal::PopulationRefused {
                    refusal, ..
                },
            ) => {
                let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
                let spelling = fsl_foundation::diagnostic::Spelling::new(bounds, storage);
                if let Some(record) =
                    fsl_foundation::diagnostic::kernel_refusal_record(refusal, None, &spelling)
                        .map_err(record_stop)?
                {
                    result.outcome = Some(Outcome::refused(
                        record.code().code(),
                        record.code().cause(),
                        Some(record.fields()),
                    ));
                } else {
                    result.internal_fault = Some(InternalFault::new(
                        "temporal",
                        "population-refusal-has-a-catalog-record",
                    ));
                }
            }
            ClauseDisposition::TemporalRefusal(
                fsl_replay_spine::spine::TemporalTraceRefusal::NativeConstruction(
                    fsl_replay_spine::spine::NativeConstructionFailure::Allocation {
                        requested,
                        location,
                    },
                ),
            ) => {
                let fields = BTreeMap::from([("requested", requested.to_string())]);
                let code = fsl_foundation::diagnostic::ALLOCATION_FAILED;
                result.outcome = Some(Outcome::Refused {
                    code: code.code().to_owned(),
                    cause: code.cause().to_owned(),
                    fields: Some(wire::text_fields(&fields)),
                    locus: None,
                    location: location.as_ref().map(|at| Box::new(CallLocation::from(at))),
                });
            }
            ClauseDisposition::TemporalRefusal(refusal) => match temporal::refusal_wire(refusal) {
                Some((wire, outcome)) => {
                    result.temporal = Some(serde_json::to_value(wire)?);
                    result.outcome = Some(outcome);
                }
                None => {
                    if let fsl_replay_spine::spine::TemporalTraceRefusal::Encoding(error) = refusal
                    {
                        use filament_semantic_value::catalog::CatalogCoded;
                        let catalog = refusal.catalog_code();
                        let fields = match error {
                            fsl_replay_spine::spine::IdentityEncodingRefusal::Limit(limit) => {
                                limit.catalog_fields().unwrap_or_default()
                            }
                            fsl_replay_spine::spine::IdentityEncodingRefusal::Allocation {
                                requested,
                            } => BTreeMap::from([("requested", requested.to_string())]),
                            fsl_replay_spine::spine::IdentityEncodingRefusal::NoEncoding(
                                reason,
                            ) => BTreeMap::from([("reason", reason.clone())]),
                        };
                        result.outcome = Some(Outcome::refused(
                            catalog.code(),
                            catalog.cause(),
                            Some(&fields),
                        ));
                    }
                    if let fsl_replay_spine::spine::TemporalTraceRefusal::Fault(fault) = refusal {
                        result.internal_fault =
                            Some(InternalFault::new(fault.stage(), fault.invariant()));
                    }
                }
            },
            ClauseDisposition::TraceRefused(refusal) => {
                let mut fields = BTreeMap::from([
                    (
                        "reason".to_owned(),
                        FieldValue::Text(refusal.reason.to_owned()),
                    ),
                    (
                        "profile".to_owned(),
                        FieldValue::Text(refusal.profile.to_owned()),
                    ),
                ]);
                if !refusal.expected.is_empty() {
                    fields.insert(
                        "expected".to_owned(),
                        FieldValue::List(
                            refusal
                                .expected
                                .iter()
                                .map(|kind| (*kind).to_owned())
                                .collect(),
                        ),
                    );
                }
                if let Some(supplied) = refusal.supplied {
                    fields.insert("supplied".to_owned(), FieldValue::Text(supplied.to_owned()));
                }
                if let Some(position) = refusal.position {
                    fields.insert(
                        "position".to_owned(),
                        FieldValue::Text(position.to_string()),
                    );
                }
                if let Some(pointer) =
                    selection.and_then(|selection| selection.request_pointer(refusal.reason))
                {
                    fields.insert("request_pointer".to_owned(), FieldValue::Text(pointer));
                }
                let mut record =
                    RefusalRecord::new(Code::InvalidRuntimeInput.as_str(), Some("invalid-value"));
                record.fields = Some(fields);
                record.message = Some(refusal.message.clone());
                record.locus = refusal
                    .locus
                    .as_ref()
                    .map(|region| RefusalLocus::from(OutcomeLocus::of_region(region)));
                result.refusal = Some(record);
            }
            ClauseDisposition::ProgressContradiction(refusal) => {
                let (wire, outcome) = temporal::contradiction_wire(refusal);
                result.temporal = Some(serde_json::to_value(wire)?);
                result.outcome = Some(outcome);
            }
        }
        // FR-267-AC-14: a refused `holds` condition is a temporal row with
        // its position; the same refusal record remains in `outcome`.
        if let (Some(position), ClauseDisposition::Evaluate(CallOutcome::Refused(_))) =
            (refused_at, value)
        {
            result.temporal = Some(serde_json::to_value(TemporalWire::ConditionRefused {
                position,
            })?);
        }
        Ok(result)
    }
}

fn format_declaration_key(key: &filament_checked::key::DeclarationKey) -> String {
    format!("{}/{}", key.package, key.node)
}

fn format_model_selection(
    selection: &filament_checked::model::domain_package::DomainPackageRef,
) -> String {
    selection.identity.clone()
}

/// FR-641-AC-8: the limits member of a run over `selection`: a `model`
/// trace's effective `expansion.max_candidates`, and nothing for any other
/// trace or selection.
fn run_limits(
    selection: Option<&fsl_replay_spine::spine::ClauseRunSelection>,
) -> Option<ModelLimits> {
    match selection? {
        fsl_replay_spine::spine::ClauseRunSelection::Temporal {
            trace: fsl_replay_spine::spine::TraceInput::Model { max_candidates, .. },
            ..
        } => Some(ModelLimits {
            max_candidates: max_candidates.to_string(),
        }),
        _ => None,
    }
}

/// The clause-run document `bytes` holds, decoded as the one declared type and
/// written again, canonically.
#[cfg(test)]
pub(super) fn reencode_clause_document(bytes: &[u8]) -> Vec<u8> {
    use filament_canonical::Limits;
    use fsl_replay_spine::spine::native_result::wire::ClauseRunDocument;
    let document: ClauseRunDocument =
        serde_json::from_slice(bytes).expect("the declared type reads the writer's bytes");
    let json = serde_json::to_vec(&document).expect("the declared type writes");
    let parsed = filament_canonical::read(&json, u64::MAX).expect("canonical read");
    filament_canonical::to_vec(&parsed.root(), Limits::new(u64::MAX)).expect("canonical write")
}
