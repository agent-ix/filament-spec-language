// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original admitted-input failures retain their command catalog and bound.

use super::*;
use fsl_analyze::analyze::document::PendingFamily;
use fsl_package::UnreadModelForm;
use ix_trace_rs::implements;

#[implements("FR-620-AC-21")]
#[implements("FR-940-AC-83", "FR-254-AC-16", "FR-254-AC-17")]
#[implements("FR-753-AC-11")]
pub(in crate::command) fn package_run_cause(
    failure: PackageRunError,
    package: &str,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    match failure {
        PackageRunError::ModelTestPreparation(error) => {
            crate::command::model_based_test::model_input_error(*error, route_ctx)
        }
        PackageRunError::Policy(policy) => RunCause::AnalyzeNotYetImplemented {
            member: "package",
            detail: format!(": {policy}"),
            locus: None,
            item: None,
        },
        PackageRunError::Input(refusal) => package_input_refusal(refusal, package, |stop| {
            super::super::ctx_stop(route_ctx, stop)
        }),
        PackageRunError::HybridOccurrenceCount(refusal) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidPackage,
            cause: Some("invalid-value".to_owned()),
            pointer: None,
            message: refusal.to_string(),
        },
        PackageRunError::ClauseBuild { node, refusal } => {
            package_clause_refusal(node, *refusal, route_ctx)
        }
        PackageRunError::SourceOperationEffect(refusal) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidPackage,
            cause: refusal.operation_effect_cause().map(str::to_owned),
            pointer: None,
            message: refusal.to_string(),
        },
        PackageRunError::Pending(pending) => {
            if let PendingFamily::ModelForm(form) = pending.family {
                if let Some(refusal) = missing_model_identities(form) {
                    return refusal;
                }
            }
            RunCause::AnalyzeNotYetImplemented {
                member: "package",
                detail: pending.detail(),
                locus: pending.locus(),
                item: pending.item.map(Box::new),
            }
        }
        PackageRunError::Document(error) => document_cause(error),
        PackageRunError::Composition { node, refusal } => {
            package_composition_cause(&node, *refusal)
        }
    }
}

/// Missing package forms can still use source settlement. An imported use
/// refusal or a preparation failure is final, including codec errors that
/// have no native stop.
#[implements("FR-531-AC-69", "FR-940-AC-67", "FR-940-AC-65")]
#[implements("FR-752-AC-25")]
pub(super) fn admitted_forms_do_not_cover(failure: &PackageRunError) -> bool {
    use fsl_eval::simulation::model::PendingPackageForm;
    match failure {
        PackageRunError::Pending(_) | PackageRunError::Policy(_) => true,
        PackageRunError::Input(
            PendingPackageForm::InvalidBinding
            | PendingPackageForm::ImportedUse(_)
            | PendingPackageForm::Preparation(_),
        ) => false,
        PackageRunError::Input(PendingPackageForm::World(failure)) => !matches!(
            failure.as_ref(),
            fsl_package::BareSelectionFailure::NativeJoin(_)
        ),
        PackageRunError::Input(_) => true,
        _ => false,
    }
}

/// Retain the original admission, limit or invariant class of an input that
/// could not rebuild from the admitted package.
#[implements("FR-1044-AC-16", "FR-940-AC-76")]
#[implements("FR-753-AC-11")]
#[implements("FR-531-AC-69")]
pub(in crate::command) fn package_input_refusal(
    refusal: fsl_eval::simulation::model::PendingPackageForm,
    package: &str,
    stop_cause: impl Fn(filament_exact::Stop) -> RunCause,
) -> RunCause {
    package_input_refusal_inner(refusal, package, &stop_cause)
}

fn package_input_refusal_inner(
    refusal: fsl_eval::simulation::model::PendingPackageForm,
    package: &str,
    stop_cause: &dyn Fn(filament_exact::Stop) -> RunCause,
) -> RunCause {
    use fsl_eval::simulation::model::PendingPackageForm;
    let message = if pending_has_stop(&refusal) {
        "bounded package input stopped".to_owned()
    } else {
        refusal.to_string()
    };
    match refusal {
        PendingPackageForm::Stopped(record) => RunCause::SpineRun(Box::new(
            fsl_replay::spine::RunRefusal::Stopped(Box::new(record)),
        )),
        PendingPackageForm::Allocation { requested_bytes } => RunCause::NativeConstruction {
            requested: requested_bytes,
            location: None,
        },
        PendingPackageForm::Fault(code) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::from_code(code.code())
                .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
            cause: Some(code.cause().to_owned()),
            pointer: None,
            message,
        },
        PendingPackageForm::PlanProjection(original) => {
            use fsl_package::{
                BareProtocolPreparationError as Projection, PlanSynthesisReadFailure as Plan,
            };
            match original {
                Plan::Input(original) => preparation_cause(original),
                Plan::Shape(fsl_semantics::check::PackagePlanAdmissionFailure::FieldProduct(
                    original,
                )) => package_input_refusal_inner(
                    PendingPackageForm::Model(original),
                    package,
                    stop_cause,
                ),
                Plan::Shape(_) => RunCause::AnalyzePackage {
                    code: fsl_foundation::Code::InvalidModelBinding,
                    cause: Some("malformed-declaration".to_owned()),
                    pointer: Some("/request/synthesis/declaration".to_owned()),
                    message,
                },
                Plan::Projection(Projection::Identity(original)) => preparation_cause(
                    fsl_package::input_preparation::InputPreparationFailure::Codec(original),
                ),
                Plan::Projection(Projection::Selection(original)) => package_input_refusal_inner(
                    PendingPackageForm::World(Box::new(original)),
                    package,
                    stop_cause,
                ),
                Plan::Projection(Projection::ForeignWorld) => package_input_refusal_inner(
                    PendingPackageForm::InvalidBinding,
                    package,
                    stop_cause,
                ),
                Plan::Projection(Projection::Native(original)) => match *original {
                    fsl_foundation::budget::DiagnosticStop::Allocation { requested, .. } => {
                        RunCause::NativeConstruction {
                            requested,
                            location: None,
                        }
                    }
                    fsl_foundation::budget::DiagnosticStop::Budget(
                        fsl_foundation::budget::BudgetStop::Cancelled(cause),
                    ) => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(
                        cause,
                    ))),
                    fsl_foundation::budget::DiagnosticStop::Budget(
                        fsl_foundation::budget::BudgetStop::Kernel(stop),
                    ) => stop_cause(stop),
                    fsl_foundation::budget::DiagnosticStop::Budget(
                        fsl_foundation::budget::BudgetStop::Limit(limit),
                    ) => RunCause::AnalyzePackage {
                        code: fsl_foundation::Code::StageLimitExceeded,
                        cause: Some(limit.kind().catalog_cause().to_owned()),
                        pointer: None,
                        message: format!("stage_limit_exceeded: {}", limit.setting()),
                    },
                    _ => RunCause::AnalyzePackage {
                        code: fsl_foundation::Code::RuntimeInvariant,
                        cause: Some("established-invariant-broken".to_owned()),
                        pointer: None,
                        message,
                    },
                },
            }
        }
        PendingPackageForm::InvalidBinding => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidModelBinding,
            cause: Some("malformed-declaration".to_owned()),
            pointer: Some("/package".to_owned()),
            message,
        },
        PendingPackageForm::ImportedUse(failure) => reference_output_cause(Box::new(
            fsl_replay::ReferenceOutputError::UseSource(failure),
        )),
        PendingPackageForm::Preparation(failure) => preparation_cause(*failure),
        PendingPackageForm::Task(failure) => match *failure {
            fsl_package::TaskInputRefusal::Preparation(failure) => {
                preparation_cause(failure.into())
            }
            fsl_package::TaskInputRefusal::Graph(failure) => preparation_cause(failure.into()),
            fsl_package::TaskInputRefusal::Codec(failure) => preparation_cause(failure.into()),
            fsl_package::TaskInputRefusal::Native(failure) => native_join_cause(failure),
            fsl_package::TaskInputRefusal::Cancelled(cause) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
            }
            failure => RunCause::AnalyzePackage {
                code: fsl_foundation::Code::InvalidRuntimeInput,
                cause: Some("invalid-value".to_owned()),
                pointer: None,
                message: failure.to_string(),
            },
        },
        PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
        ) => stop_cause(stop),
        PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        ) => super::super::ctx_stop_record(record),
        PendingPackageForm::Model(failure) => RunCause::AnalyzeRefused(Box::new(
            fsl_analyze::analyze::AnalyzeRefusal::Binding(failure),
        )),
        PendingPackageForm::World(failure) | PendingPackageForm::Reward(failure) => {
            let failure = match *failure {
                fsl_package::BareSelectionFailure::NativeJoin(failure) => {
                    // World preparation runs on the route's storage, so its denied
                    // charge is that owner's stop, not a join limit.
                    if let Some(stop) = failure.stop().cloned() {
                        return RunCause::NativeStop(stop);
                    }
                    return native_join_cause(*failure);
                }
                fsl_package::BareSelectionFailure::Slot(
                    fsl_package::SlotSelectionFailure::Stopped(stop),
                ) => {
                    return stop_cause(stop);
                }
                failure => failure,
            };
            let (code, cause) = match failure.into_view(package) {
                Ok(view) => {
                    let (code, cause) = view.catalog();
                    (
                        fsl_foundation::Code::from_code(code)
                            .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
                        cause,
                    )
                }
                Err(fsl_package::SlotSelectionFailure::Fault(fault)) => {
                    let catalog = fault.catalog_code();
                    (fsl_foundation::Code::RuntimeInvariant, catalog.cause())
                }
                Err(fsl_package::SlotSelectionFailure::Stopped(stop)) => {
                    return stop_cause(stop);
                }
                Err(
                    fsl_package::SlotSelectionFailure::MissingNode(_)
                    | fsl_package::SlotSelectionFailure::MalformedNode(_)
                    | fsl_package::SlotSelectionFailure::MissingMember { .. },
                ) => (
                    fsl_foundation::Code::RuntimeInvariant,
                    "established-invariant-broken",
                ),
            };
            RunCause::AnalyzePackage {
                code,
                cause: Some(cause.to_owned()),
                pointer: None,
                message,
            }
        }
        PendingPackageForm::Operations(failure) => {
            let catalog = failure
                .errors()
                .first()
                .map(|error| error.cause.catalog_code());
            RunCause::AnalyzePackage {
                code: catalog
                    .and_then(|catalog| fsl_foundation::Code::from_code(catalog.code()))
                    .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
                cause: catalog.map(|catalog| catalog.cause().to_owned()),
                pointer: None,
                message,
            }
        }
        PendingPackageForm::Form { form, .. } => {
            missing_model_identities(form).unwrap_or_else(|| RunCause::AnalyzeNotYetImplemented {
                member: "package",
                item: None,
                detail: format!(": the {} form has no package form yet", form.name()),
                locus: None,
            })
        }
        PendingPackageForm::MultipleTimedPreconditions { node, count } => {
            RunCause::AnalyzeAmbiguousTimedPrecondition { node, count }
        }
        PendingPackageForm::MultipleTimedPostconditions { node, count } => {
            RunCause::AnalyzeAmbiguousTimedPostcondition { node, count }
        }
        refusal @ (PendingPackageForm::TimedProjection(_)
        | PendingPackageForm::ProbabilisticNodes(_)
        | PendingPackageForm::Probabilistic(_)
        | PendingPackageForm::SourceModel(_)) => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: Some("established-invariant-broken".to_owned()),
            pointer: None,
            message: refusal.to_string(),
        },
    }
}

fn pending_has_stop(refusal: &fsl_eval::simulation::model::PendingPackageForm) -> bool {
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_package::{
        BareProtocolPreparationError as Projection, PlanSynthesisReadFailure as Plan,
    };
    match refusal {
        PendingPackageForm::PlanProjection(Plan::Input(original)) => original.stop().is_some(),
        PendingPackageForm::PlanProjection(Plan::Shape(
            fsl_semantics::check::PackagePlanAdmissionFailure::FieldProduct(
                fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
                | fsl_semantics::model::observation::AdmissionFailure::Recorded(_),
            ),
        )) => true,
        PendingPackageForm::PlanProjection(Plan::Projection(Projection::Identity(
            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_),
        ))) => true,
        PendingPackageForm::PlanProjection(Plan::Projection(Projection::Selection(
            fsl_package::BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Stopped(_)),
        ))) => true,
        PendingPackageForm::PlanProjection(Plan::Projection(Projection::Native(original))) => {
            matches!(
                original.as_ref(),
                fsl_foundation::budget::DiagnosticStop::Budget(
                    fsl_foundation::budget::BudgetStop::Cancelled(_)
                        | fsl_foundation::budget::BudgetStop::Kernel(_)
                        | fsl_foundation::budget::BudgetStop::Limit(_)
                )
            )
        }
        PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(_)
            | fsl_semantics::model::observation::AdmissionFailure::Recorded(_),
        ) => true,
        PendingPackageForm::Preparation(original) => original.stop().is_some(),
        PendingPackageForm::Task(original) => matches!(
            original.as_ref(),
            fsl_package::TaskInputRefusal::Cancelled(_)
                | fsl_package::TaskInputRefusal::Preparation(_)
                | fsl_package::TaskInputRefusal::Graph(
                    fsl_package_base::wire_id::NativeWireGraphError::Funding(_)
                        | fsl_package_base::wire_id::NativeWireGraphError::Preparation(
                            fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_),
                        ),
                )
                | fsl_package::TaskInputRefusal::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::Stopped(_),
                )
        ),
        PendingPackageForm::World(original) | PendingPackageForm::Reward(original) => matches!(
            original.as_ref(),
            fsl_package::BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Stopped(_))
        ),
        _ => false,
    }
}

/// Enumeration and variant readers require joined rows from the handoff.
#[implements("FR-1039-AC-23")]
fn missing_model_identities(form: UnreadModelForm) -> Option<RunCause> {
    match form {
        UnreadModelForm::Enumeration | UnreadModelForm::Variant => Some(RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidPackage,
            cause: Some("missing-file".to_owned()),
            pointer: Some("/request/package".to_owned()),
            message: format!(
                "required evidence from identities.json is missing for the {} form. \
                 Select the complete checked handoff with package.directory.",
                form.name(),
            ),
        }),
        UnreadModelForm::State
        | UnreadModelForm::TimedModel
        | UnreadModelForm::TimedGuardFamilies
        | UnreadModelForm::Hybrid
        | UnreadModelForm::SourceObject => None,
    }
}

/// Preserve the original native first stop through the shared input boundary.
#[implements("FR-940-AC-67", "FR-940-AC-76")]
#[implements("FR-753-AC-11")]
pub(in crate::command) fn preparation_cause(
    failure: fsl_package::input_preparation::InputPreparationFailure,
) -> RunCause {
    let (code, cause) = failure.catalog();
    if let Some(limit) = failure.limit() {
        return RunCause::AnalyzePackage {
            code: fsl_foundation::Code::StageLimitExceeded,
            cause: Some(limit.kind().catalog_cause().to_owned()),
            pointer: None,
            message: format!(
                "stage_limit_exceeded: {} bound {} reached at {}",
                limit.setting(),
                limit.configured_bound(),
                limit.actual(),
            ),
        };
    }
    if let Some(stop) = failure.stop() {
        return input_stop_cause(
            stop.clone(),
            "bounded package input preparation stopped".to_owned(),
        );
    }
    let message = failure.to_string();
    RunCause::AnalyzePackage {
        code,
        cause: cause.map(str::to_owned),
        pointer: None,
        message,
    }
}

/// Preserve a kernel stop as a typed command cause at an input boundary that
/// has no evaluator context from which to build a portable stop record.
pub(in crate::command) fn input_stop_cause(
    stop: filament_exact::Stop,
    _message: String,
) -> RunCause {
    use filament_exact::{PhysicalStop, Stop};
    match stop {
        Stop::Cancelled { cause } => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
        }
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            RunCause::NativeConstruction {
                requested: requested_bytes,
                location: None,
            }
        }
        other @ (Stop::ValueLimit { .. }
        | Stop::Physical(
            PhysicalStop::WorkspaceLimit { .. } | PhysicalStop::Capacity { .. },
        )
        | Stop::Semantic(_)) => RunCause::NativeStop(other),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_package::input_preparation::InputPreparation;
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    fn codec_resource_failures_are_terminal_but_missing_forms_allow_source() {
        let fixture = FixtureContext::new();
        let route_ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        use fsl_package::input_preparation::InputPreparationFailure;
        use fsl_package_base::wire_id::WireGraphPreparationError as Codec;
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());

        let allocation = Vec::<u8>::new().try_reserve(usize::MAX).unwrap_err();
        for codec in [Codec::Allocation(allocation), Codec::SizeOverflow] {
            let failure = InputPreparationFailure::Codec(codec);
            assert!(failure.stop().is_none());
            let original = failure.to_string();
            let error = PackageRunError::Input(PendingPackageForm::Preparation(Box::new(failure)));
            assert!(!admitted_forms_do_not_cover(&error));
            let RunCause::AnalyzePackage {
                code,
                cause,
                message,
                ..
            } = package_run_cause(error, "test", &exec)
            else {
                panic!("codec failures must retain their package cause");
            };
            assert_eq!(code, fsl_foundation::Code::ResourceExhausted);
            assert_eq!(cause, None);
            assert_eq!(message, original);
        }

        let missing = PackageRunError::Input(PendingPackageForm::Form {
            form: fsl_package::UnreadModelForm::TimedGuardFamilies,
            node: fsl_package::CheckedNodeId {
                package: "test".into(),
                path: Vec::new(),
                ordinal: 1,
            },
        });
        assert!(admitted_forms_do_not_cover(&missing));
    }

    #[test]
    #[trace("FR-531-AC-69", "FR-940-AC-67")]
    fn imported_use_and_preparation_stops_never_retry_over_source() {
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "imported-operation-clauses",
        };
        let mut input = InputPreparation::new(&bounds, &storage, locus);
        input.reserve_bytes(1).unwrap();
        let stop = input.reserve_bytes(1).unwrap_err();
        let denial = PackageRunError::Input(PendingPackageForm::Preparation(Box::new(stop.into())));
        assert!(!admitted_forms_do_not_cover(&denial));
        assert_eq!(
            package_run_cause(denial, "test", &exec).code().as_str(),
            "stage_limit_exceeded"
        );

        let failure = PackageRunError::Input(PendingPackageForm::ImportedUse(Box::new(
            fsl_package::UseSourceRefusal::SizeOverflow,
        )));
        assert!(!admitted_forms_do_not_cover(&failure));
        let RunCause::AnalyzePackage { cause, pointer, .. } =
            package_run_cause(failure, "test", &exec)
        else {
            panic!("imported consuming-use failure must retain its package cause");
        };
        assert_eq!(cause.as_deref(), Some("size-overflow"));
        assert_eq!(pointer.as_deref(), Some("/checked_term_data/use_locations"));

        codec_resource_failures_are_terminal_but_missing_forms_allow_source();
    }
}
