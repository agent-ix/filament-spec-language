// SPDX-License-Identifier: AGPL-3.0-or-later
//! The catalog code, cause and locus of each [`ReplayRefusal`].

use std::borrow::Cow;

use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::CatalogCoded;
use filament_semantic_value::supplied_stop::SuppliedCause;
use fsl_eval::temporal::TemporalRefusal;
use fsl_eval::value::{input_refusal_code, supplied_stop_cause, supplied_stop_code};
use fsl_foundation::Code;
use fsl_replay_base::shared_wire::diagnostic::{stop_catalog, stop_record_catalog};
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::value::environment_stage::{membership_failure_cause, membership_failure_code};
use ix_trace_rs::implements;

use super::{PackageReadRefusal, ReplayRefusal};
use crate::outcome::hint::MissingSelection;
use crate::request::ReplayRequestRefusal;

fn cancellation_label(cause: filament_exact::CancelCause) -> &'static str {
    match cause {
        filament_exact::CancelCause::Requested => "requested",
        filament_exact::CancelCause::Deadline => "deadline",
    }
}

/// Preserve the native key operation's established denial categories.
#[implements("FR-1051-AC-43", "FR-991-AC-5")]
fn native_protocol_key_catalog(
    original: &fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal,
) -> (Code, Option<&str>) {
    use fsl_eval::simulation::model::ModelKeyError as K;
    use fsl_foundation::diagnostic::EncodingRefusal as E;
    use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal as P;
    match original {
        P::Stopped { stop, .. } => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
            (code, Some(cause))
        }
        P::Key(K::Stopped(stop)) => {
            let (code, cause) = stop_catalog(stop);
            (code, Some(cause))
        }
        P::RecordedStop(record) => {
            let (code, cause) =
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record);
            (code, Some(cause))
        }
        P::Key(K::Encoding(E::Limit(limit))) => (
            Code::from_code(limit.catalog_code().code()).unwrap_or(Code::RuntimeInvariant),
            Some(limit.catalog_code().cause()),
        ),
        P::Key(K::Encoding(E::Allocation { .. })) => (
            Code::ResourceExhausted,
            Some(fsl_foundation::diagnostic::ALLOCATION_FAILED.cause()),
        ),
        P::Key(K::SizeOverflow) => (Code::ResourceExhausted, Some("insufficient-next-charge")),
        P::Key(
            K::Unsupported(_)
            | K::Encoding(E::NoEncoding(_))
            | K::Origins(_)
            | K::Transition(_)
            | K::TransitionIdentity(_),
        ) => (Code::UnsupportedConstruct, Some("not-yet-implemented")),
        P::Key(K::Fault(fault)) => (
            Code::from_code(fault.catalog_code().code()).unwrap_or(Code::RuntimeInvariant),
            Some(fault.catalog_code().cause()),
        ),
        _ => (Code::RuntimeInvariant, Some("established-invariant-broken")),
    }
}

/// Project the package reader's existing input, storage and malformed categories.
/// Plain package reads admit no reservation callback; an admission denial or a
/// different canonical stage limit here has no request owner to reinterpret.
#[implements("FR-1051-AC-43")]
fn package_wire_read_catalog(
    error: &filament_canonical::ReadError,
) -> (Code, Option<&'static str>) {
    use filament_canonical::{LimitKind, ReadError};
    match error {
        ReadError::Limit(limit) if limit.kind == LimitKind::InputBytes => {
            (Code::StageLimitExceeded, Some("input-bytes-exceeded"))
        }
        ReadError::Allocation { .. } | ReadError::ReservationDenied { .. } => {
            (Code::ResourceExhausted, None)
        }
        ReadError::Malformed { .. }
        | ReadError::NumberOutOfRange { .. }
        | ReadError::DuplicateName { .. } => (Code::InvalidPackage, None),
        ReadError::Limit(_) | ReadError::AdmissionDenied { .. } => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
        // The native error is non-exhaustive; retain future payloads without
        // interpreting an unknown denial as malformed input or exhaustion.
        _ => (Code::RuntimeInvariant, Some("established-invariant-broken")),
    }
}

fn native_clause_catalog(
    original: &fsl_eval::simulation::model::PendingClauseForm,
) -> filament_semantic_value::catalog::CatalogCode {
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::model::PendingClauseForm as Pending;
    use fsl_package_read::BareClauseFormRefusal as Form;
    use fsl_package_read::BareClauseRefusal as Read;
    use fsl_semantics::source::PackageClauseRefusal as Build;
    let stopped = |stop: &filament_exact::Stop| {
        let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
        CatalogCode::new(code.as_str(), cause)
    };
    match original {
        Pending::Use(Form::Use(error)) => error.catalog_code(),
        Pending::Use(Form::Native(error)) => match error.stop() {
            Some(stop) => stopped(stop),
            None => CatalogCode::new(Code::InvalidPackage.as_str(), "invalid-value"),
        },
        Pending::Use(Form::Allocation(_) | Form::NativeAllocation { .. }) => {
            fsl_foundation::diagnostic::ALLOCATION_FAILED
        }
        Pending::ReferenceExecutionUnavailable => CatalogCode::new(
            Code::RuntimeInvariant.as_str(),
            "reference-execution-unavailable",
        ),
        Pending::Read(Read::Stopped(stop))
        | Pending::Use(Form::Form(Read::Stopped(stop)))
        | Pending::Build(Build::Stopped(stop))
        | Pending::Build(Build::Domains(fsl_semantics::family::ClassifyFailure::Stopped(stop))) => {
            stopped(stop)
        }
        Pending::Read(Read::Selection(error))
        | Pending::Use(Form::Form(Read::Selection(error))) => match error.stop() {
            Some(stop) => stopped(stop),
            None => CatalogCode::new(Code::InvalidPackage.as_str(), "invalid-value"),
        },
        Pending::Build(
            Build::Horizon(limit)
            | Build::Domains(fsl_semantics::family::ClassifyFailure::Limit(limit)),
        ) => limit.catalog_code(),
        Pending::Build(Build::Domains(fsl_semantics::family::ClassifyFailure::Fault(error))) => {
            error.catalog_code()
        }
        Pending::Read(Read::Pending { .. }) | Pending::Build(Build::Profile(_)) => {
            CatalogCode::new("unsupported_construct", "not-yet-implemented")
        }
        _ => CatalogCode::new("invalid_package", "invalid-value"),
    }
}

#[cfg(test)]
mod native_clause_catalog_tests {
    use super::native_clause_catalog;
    use filament_exact::{PhysicalStop, Stop};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::model::PendingClauseForm as Pending;
    use fsl_package_read::{BareClauseRefusal, BareSelectionFailure, SlotSelectionFailure};
    use fsl_semantics::source::PackageClauseRefusal;

    #[test]
    fn clause_read_build_and_selection_stops_keep_the_shared_catalog_pair() {
        let stop = Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 37,
        });
        let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(&stop);
        let expected = CatalogCode::new(code.as_str(), cause);
        let selection = BareClauseRefusal::Selection(BareSelectionFailure::Slot(
            SlotSelectionFailure::Stopped(stop.clone()),
        ));
        let cases = [
            Pending::Read(BareClauseRefusal::Stopped(stop.clone())),
            Pending::Build(PackageClauseRefusal::Stopped(stop.clone())),
            Pending::Read(selection),
        ];

        for pending in cases {
            assert_eq!(
                native_clause_catalog(&pending),
                expected,
                "every raw Stop source uses the shared stop catalog pair"
            );
        }
    }
}

/// Preserve the native allocation catalogue; a caller-built nonallocation
/// mapping refusal is invalid request data and never a replay decision.
fn initial_mapping_catalog(
    original: &fsl_replay_base::proof_result::refinement_values::MappingUndetermined,
) -> filament_semantic_value::catalog::CatalogCode {
    use fsl_replay_base::proof_result::refinement_values::EvalFailure;
    if let EvalFailure::Evaluation(outcome) = &original.cause {
        if let Some(stop) = outcome.allocation_stop() {
            return stop.catalog_code();
        }
    }
    filament_semantic_value::catalog::CatalogCode::new("invalid_runtime_input", "invalid-value")
}

use crate::shared_wire::diagnostic::output_admission_catalog;
use crate::spine;

#[implements("FR-630-AC-13", "FR-940-AC-76", "FR-531-AC-69")]
#[implements("FR-1051-AC-43")]
fn native_package_input_catalog(
    refusal: &fsl_eval::simulation::model::PendingPackageForm,
) -> (Code, Option<&'static str>) {
    use fsl_eval::simulation::model::PendingPackageForm as Input;
    use fsl_package_read::bare_slot::BareSelectionFailure as Selection;
    use fsl_package_read::protocol_selection::SlotSelectionFailure as Slot;
    let native_catalog = |failure: &fsl_package_base::NativeJoinFailure| {
        failure.limit().map_or(
            (Code::RuntimeInvariant, Some("established-invariant-broken")),
            |limit| {
                (
                    Code::from_code(limit.catalog_code().code()).unwrap_or(Code::RuntimeInvariant),
                    Some(limit.catalog_code().cause()),
                )
            },
        )
    };
    match refusal {
        Input::InvalidBinding => (Code::InvalidModelBinding, Some("malformed-declaration")),
        Input::ImportedUse(failure) => (
            Code::from_code(failure.catalog_code().code()).unwrap_or(Code::RuntimeInvariant),
            Some(failure.catalog_cause()),
        ),
        Input::Preparation(failure) => failure.catalog(),
        Input::PlanProjection(_) => (Code::InvalidRuntimeInput, Some("invalid-value")),
        Input::Task(failure) => match failure.as_ref() {
            fsl_package_read::TaskInputRefusal::Preparation(stop)
            | fsl_package_read::TaskInputRefusal::Graph(
                fsl_package_base::wire_id::NativeWireGraphError::Funding(stop),
            ) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                (code, Some(cause))
            }
            fsl_package_read::TaskInputRefusal::Graph(_)
            | fsl_package_read::TaskInputRefusal::Codec(_) => {
                (Code::RuntimeInvariant, Some("established-invariant-broken"))
            }

            fsl_package_read::TaskInputRefusal::Cancelled(cause) => (
                Code::Cancelled,
                Some(match cause {
                    filament_exact::CancelCause::Requested => "requested",
                    filament_exact::CancelCause::Deadline => "deadline",
                }),
            ),
            fsl_package_read::TaskInputRefusal::Task(_)
            | fsl_package_read::TaskInputRefusal::Operation(_)
            | fsl_package_read::TaskInputRefusal::Missing(_)
            | fsl_package_read::TaskInputRefusal::ModelIdentity => {
                (Code::InvalidRuntimeInput, Some("invalid-value"))
            }
            fsl_package_read::TaskInputRefusal::Native(failure) => native_catalog(failure),
        },
        Input::Model(AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)) => (
            Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
            Some(record.catalog.cause()),
        ),
        Input::Model(AdmissionFailure::Fault(_)) => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
        Input::Model(AdmissionFailure::Stopped(stop)) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
            (code, Some(cause))
        }
        Input::Model(AdmissionFailure::Recorded(record)) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record);
            (code, Some(cause))
        }
        Input::Stopped(stop) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop);
            (code, Some(cause))
        }
        Input::Allocation { .. } | Input::Fault(_) => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
        Input::Operations(refusal) => {
            let Some(catalog) = refusal
                .errors()
                .first()
                .map(|error| error.cause.catalog_code())
            else {
                return (Code::RuntimeInvariant, Some("established-invariant-broken"));
            };
            (
                Code::from_code(catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(catalog.cause()),
            )
        }
        Input::World(failure) | Input::Reward(failure) => match failure.as_ref() {
            Selection::NativeJoin(failure) => native_catalog(failure),
            Selection::Unsupported(view)
            | Selection::FunctionParameterType { view, .. }
            | Selection::FunctionResultType { view, .. } => {
                let (code, cause) = view.catalog();
                (
                    Code::from_code(code).unwrap_or(Code::RuntimeInvariant),
                    Some(cause),
                )
            }
            Selection::Identity(_) | Selection::Equality(_) => {
                (Code::UnknownRequiredFeature, Some("unsupported-feature"))
            }
            Selection::AmbiguousClaimName { .. } => {
                (Code::InvalidRuntimeInput, Some("invalid-value"))
            }
            Selection::Slot(Slot::Fault(fault)) => {
                let catalog = fault.catalog_code();
                (
                    Code::from_code(catalog.code()).unwrap_or(Code::RuntimeInvariant),
                    Some(catalog.cause()),
                )
            }
            Selection::Slot(
                Slot::MissingNode(_) | Slot::MalformedNode(_) | Slot::MissingMember { .. },
            ) => (Code::InvalidRuntimeInput, Some("invalid-value")),
            Selection::Slot(Slot::Stopped(stop)) => {
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                (code, Some(cause))
            }
        },
        Input::Form { .. }
        | Input::MultipleTimedPreconditions { .. }
        | Input::MultipleTimedPostconditions { .. }
        | Input::Probabilistic(_) => (Code::UnsupportedConstruct, Some("not-yet-implemented")),
        Input::SourceModel(_) | Input::TimedProjection(_) | Input::ProbabilisticNodes(_) => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
    }
}

impl ReplayRefusal {
    /// The refusal of a subject that is not simulated. A cancel, deadline or
    /// limit reached during the subject's admission is the stop it arose as,
    /// never a claim about the trace.
    #[implements("FR-255-AC-1", "FR-1051-AC-43")]
    pub fn not_simulated(refusal: fsl_eval::simulation::NotSimulated) -> Self {
        use fsl_eval::simulation::{ExpansionFailure, NotSimulated};
        match refusal {
            NotSimulated::Stopped(stop)
            | NotSimulated::KernelFailure(ExpansionFailure::Stopped(stop)) => {
                Self::Stopped(Box::new(stop))
            }
            other => Self::ModelTrace(Box::new(
                crate::trace_refusal::ModelTraceRefusal::NotSimulated(Box::new(other)),
            )),
        }
    }

    /// Return the original output-owner refusal, including one retained by a
    /// protocol witness cause codec.
    #[implements("FR-286-AC-21")]
    pub fn output_admission_failure(
        &self,
    ) -> Option<&fsl_foundation::budget::OutputAdmissionFailure> {
        match self {
            Self::OutputAdmission(failure) => Some(failure),
            Self::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    failure,
                ),
            ) => Some(failure),
            Self::WitnessCodec(error) => error.output_admission_failure(),
            _ => None,
        }
    }
}

impl super::ReplayAllocation for ReplayRefusal {
    /// Borrow the original native or codec physical allocation request.
    /// Output-owner denials retain their separate typed payloads.
    #[implements("FR-286-AC-43")]
    #[implements("FR-255-AC-1")]
    fn native_allocation_requested(&self) -> Option<usize> {
        match self {
            Self::NativeProtocolKey(original) => match original.as_ref() {
                fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                    ),
                ) => Some(*requested),
                _ => None,
            },
            Self::ReplayMaterializationHostAllocationFailed { requested } => Some(*requested),
            Self::PackageWireRead(filament_canonical::ReadError::Allocation { requested }) => {
                Some(*requested)
            }
            Self::WitnessCodec(error) => error.native_allocation_requested(),
            Self::ValueMaterialization(stop)
            | Self::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Stopped(stop),
            ) => fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(stop),
            Self::Admission(failure) => failure.allocation_requested(),
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(outcome)) => outcome
                .allocation_stop()
                .and_then(|stop| stop.allocation_requested()),
            Self::ModelTrace(refusal) => match refusal.as_ref() {
                crate::trace_refusal::ModelTraceRefusal::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ) => Some(*requested),
                crate::trace_refusal::ModelTraceRefusal::NotSimulated(refusal) => {
                    refusal.allocation_requested()
                }
                crate::trace_refusal::ModelTraceRefusal::Identity(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ) => Some(*requested),
                _ => None,
            },
            Self::NativeExpansion(stop) => stop.allocation_requested(),
            Self::InitialMapping(original) => match &original.cause {
                fsl_replay_base::proof_result::refinement_values::EvalFailure::Evaluation(
                    outcome,
                ) => outcome
                    .allocation_stop()
                    .and_then(|stop| stop.allocation_requested()),
                _ => None,
            },
            _ => None,
        }
    }
}

impl ReplayRefusal {
    /// The catalog code of this refusal: the request's, the recompile
    /// stage's or S6a admission's own where one refused, and the executor's
    /// otherwise.
    #[implements("FR-531-AC-69")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn code(&self) -> Code {
        match self {
            Self::NativeProtocolKey(original) => native_protocol_key_catalog(original).0,
            Self::NativeClause(original) => Code::from_code(native_clause_catalog(original).code())
                .unwrap_or(Code::RuntimeInvariant),
            Self::NativeClausePreparation(original) => native_package_input_catalog(original).0,
            Self::InitialMapping(original) => {
                Code::from_code(initial_mapping_catalog(original).code())
                    .unwrap_or(Code::RuntimeInvariant)
            }
            Self::NativeExpansion(stop) => {
                Code::from_code(stop.catalog_code().code()).unwrap_or(Code::RuntimeInvariant)
            }
            Self::Provision(refusal) => refusal.code(),
            Self::FamilyIncomplete(cause) => {
                Code::from_code(&cause.code).unwrap_or(Code::RuntimeInvariant)
            }
            Self::ConsumingUse { failure, .. } => {
                Code::from_code(failure.catalog_code().code()).unwrap_or(Code::RuntimeInvariant)
            }
            Self::Request(refusal) => refusal.code(),
            Self::Package(refusal) => refusal.code(),
            Self::PackageWithIdentity { refusal, .. } => refusal.code(),
            Self::PackageEvidence(refusal) => refusal.code(),
            Self::LimitAboveReader(_) => Code::InvalidRequest,
            Self::RuntimeValuePathComparison(failure) => {
                runtime_value_path_comparison_catalog(failure).0
            }
            Self::ValueMaterialization(failure) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure).0
            }
            Self::WitnessCodec(error) => error.catalog().0,
            Self::CertificateRetention { failure, .. } => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure).0
            }
            Self::OutputAdmission(failure) => output_admission_catalog(failure).0,
            Self::ReplayMaterializationHostAllocationFailed { .. } => {
                replay_materialization_catalog(ReplayMaterializationFailure::HostAllocation).0
            }
            Self::ReplayMaterializationReservationSizeOverflow => {
                replay_materialization_catalog(
                    ReplayMaterializationFailure::ReservationSizeOverflow,
                )
                .0
            }
            Self::SourceCount(_) => Code::InvalidRequest,
            Self::PackageSources(_) => Code::InvalidPackage,
            Self::PackageRead(PackageReadRefusal::Malformed) => Code::InvalidPackage,
            Self::PackageRead(PackageReadRefusal::Allocation) => Code::ResourceExhausted,
            Self::PackageWireRead(error) => package_wire_read_catalog(error).0,
            Self::CatalogPackage(refusal) => refusal.code,
            Self::CatalogUnavailable(_) => Code::RuntimeInvariant,
            Self::DependencySources { .. } => Code::InvalidPackage,
            Self::InvalidPackageName(_) => Code::InvalidRequest,
            Self::Recompile { refusal, .. } => refusal.code(),
            Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.code(),
            Self::DomainPackages(refusal) => refusal.code,
            Self::DependencySelections(_) => Code::InvalidPackage,
            Self::DependencyInput(refusal) => refusal.code(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::ClaimOccurrence { .. } => Code::MissingDeclaration,
            Self::UnknownOwner { .. } => Code::MissingImport,
            Self::NotImportable { .. } => Code::IllTyped,
            Self::ImportedFunctionTarget { .. } => Code::InvalidRuntimeInput,
            Self::MissingFairnessPremise { .. } => Code::UnsupportedProjection,
            Self::ObservedTemporalMismatch { .. } => Code::StaleDependency,
            Self::ModelGraphMismatch { .. } => Code::StaleDependency,
            Self::ModelGraphEvidence { .. } => Code::InvalidRuntimeInput,
            Self::ObservedTemporalInput(_) => Code::InvalidRuntimeInput,
            Self::ObservedTemporalRefusal(TemporalRefusal::PopulationRefused { .. }) => {
                Code::CardinalityOutOfBound
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(_)) => {
                Code::ResourceExhausted
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::Encoding(error)) => match error {
                fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                    Code::ResourceExhausted
                }
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                    Code::InvalidRuntimeInput
                }
            },
            Self::ObservedTemporalRefusal(TemporalRefusal::Fault(_)) => Code::RuntimeInvariant,
            Self::ObservedTemporalRefusal(_) => Code::InvalidRuntimeInput,
            Self::WrongReplayTarget { .. } => Code::InvalidRuntimeInput,
            Self::WrongObservedTemporalTarget { .. } | Self::WrongObservedTemporalSource => {
                Code::InvalidRuntimeInput
            }
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Code::InvalidRuntimeInput,
            Self::MalformedOperationTarget { .. } => Code::InvalidModelBinding,
            Self::AmbiguousOperation { .. } => Code::AmbiguousDeclaration,
            Self::FrameIdentity(_)
            | Self::ClauseIdentity(_)
            | Self::ScalarIdentity(_)
            | Self::TargetMismatch { .. } => Code::StaleDependency,
            Self::UnknownClause { .. } | Self::UnknownRefinement { .. } => Code::MissingDeclaration,
            Self::RefinementSubject(refusal) => {
                use fsl_replay_base::refinement::vocabulary::{
                    ProtocolSystemsRefusal as Open, SubjectRefusal as Subject,
                };
                match &**refusal {
                    Open::Subject(Subject::Admission(failure)) => match &**failure {
                        AdmissionFailure::Refused(record)
                        | AdmissionFailure::Incomplete(record) => {
                            Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant)
                        }
                        AdmissionFailure::Fault(_) => Code::RuntimeInvariant,
                        AdmissionFailure::Stopped(stop) => {
                            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
                        }
                        AdmissionFailure::Recorded(record) => {
                            fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0
                        }
                    },
                    Open::Subject(Subject::Stopped(stop)) => {
                        Code::from_code(stop.catalog_code().code())
                            .unwrap_or(Code::RuntimeInvariant)
                    }
                    Open::Subject(Subject::InitialStateLimit(_)) => Code::ResourceExhausted,
                    Open::Subject(Subject::ProtocolSubject | Subject::ProtocolAbstractSide) => {
                        Code::UnsupportedConstruct
                    }
                    Open::Subject(Subject::NoModels | Subject::NoUniverse) => {
                        Code::InvalidModelBinding
                    }
                    Open::Subject(Subject::InitialEncoding) => Code::RuntimeInvariant,
                    Open::Subject(Subject::InitialConstruction(refusal)) => refusal.code(),
                    Open::Capacity(refusal) => refusal.code(),
                    Open::Protocol(refusal) => refusal.code(),
                    Open::Package(refusal) => native_package_input_catalog(refusal).0,
                    Open::BudgetUnavailable => Code::RuntimeInvariant,
                    Open::UnboundCapacity(_) => Code::InvalidRuntimeInput,
                }
            }
            Self::UnusedObjectEnvironment | Self::UnusedProfileSelections { .. } => {
                Code::InvalidRuntimeInput
            }
            Self::ForeignReference { .. } => Code::ForeignReference,
            Self::UnitBound { defect, .. } => defect.code,
            Self::ObjectEnvironment(failure) => failure.code(),
            Self::ParityBound(refusal) => refusal.code(),
            Self::WrongObservation { .. } => Code::WrongSnapshot,
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
            Self::Admission(AdmissionFailure::Fault(_)) => Code::RuntimeInvariant,
            Self::Admission(AdmissionFailure::Stopped(stop)) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            Self::Admission(AdmissionFailure::Recorded(record)) => {
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0
            }
            Self::UnfairLasso { .. }
            | Self::UnknownParameter(_)
            | Self::DuplicateArgument(_)
            | Self::UnboundParameter(_)
            | Self::Witness { .. }
            | Self::NotAPredicate { .. }
            | Self::NotAValueFunction { .. } => Code::InvalidRuntimeInput,
            Self::Input(refusal) => input_refusal_code(refusal),
            Self::NativePayload { .. } => Code::InvalidRuntimeInput,
            Self::Storage { failure, .. } => membership_failure_code(failure),
            Self::Supplied(stop) => supplied_stop_code(stop),
            Self::UnsupportedHelper(_) => Code::UnsupportedConstruct,
            Self::Stopped(record) => stop_record_catalog(record).0,
            Self::ModelTrace(refusal) => refusal.code(),
            Self::HybridTrace(_) => Code::InvalidRuntimeInput,
            Self::HybridCertificate(_) => Code::InvalidRuntimeInput,
            Self::Fault(_) => Code::RuntimeInvariant,
        }
    }

    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` refusal says is missing, `None`
    /// for every other refusal.
    pub fn selection(&self) -> Option<MissingSelection> {
        match self {
            Self::Request(ReplayRequestRefusal::IncompleteByteProvision { .. }) => {
                Some(MissingSelection::ByteProvision)
            }
            Self::Package(refusal) | Self::PackageWithIdentity { refusal, .. }
                if refusal.code() == Code::MissingImport =>
            {
                Some(MissingSelection::PackageReference)
            }
            Self::Recompile { refusal, .. }
            | Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.selection(),
            Self::DomainPackages(refusal) => MissingSelection::of_model_refusal(refusal),
            Self::UnknownOwner { .. } => Some(MissingSelection::FunctionOwner),
            _ => None,
        }
    }

    /// The catalog cause tag under [`Self::code`], where the refusing stage
    /// or request check names one.
    #[implements("FR-531-AC-69")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-276-AC-7")]
    pub fn cause(&self) -> Option<&str> {
        match self {
            Self::NativeProtocolKey(original) => native_protocol_key_catalog(original).1,
            Self::NativeClause(original) => Some(native_clause_catalog(original).cause()),
            Self::NativeClausePreparation(original) => native_package_input_catalog(original).1,
            Self::InitialMapping(original) => Some(initial_mapping_catalog(original).cause()),
            Self::NativeExpansion(stop) => Some(stop.catalog_code().cause()),
            Self::Provision(_) => None,
            Self::FamilyIncomplete(cause) => Some(&cause.cause),
            Self::ConsumingUse { failure, .. } => Some(failure.catalog_cause()),
            Self::Request(refusal) => refusal.cause(),
            Self::Package(refusal) | Self::PackageWithIdentity { refusal, .. } => {
                if refusal.code() == Code::MissingImport {
                    Some("missing-selection")
                } else {
                    refusal.cause()
                }
            }
            Self::PackageEvidence(_) => None,
            Self::Recompile { refusal, .. } => refusal.cause(),
            Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.cause(),
            Self::DomainPackages(refusal) => Some(refusal.cause.as_str()),
            Self::DependencySelections(_) => Some("invalid-value"),
            Self::PackageSources(_) => Some("invalid-value"),
            Self::PackageRead(_) => None,
            Self::PackageWireRead(error) => package_wire_read_catalog(error).1,
            Self::CatalogUnavailable(_) => Some("operation-catalog-unavailable"),
            Self::CatalogPackage(refusal) => refusal.reader_cause(),
            Self::DependencySources { .. } => Some("invalid-value"),
            Self::DependencyInput(refusal) => refusal.cause(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::ClaimOccurrence { .. }
            | Self::UnknownClause { .. }
            | Self::UnknownRefinement { .. } => Some("missing-name"),
            Self::RefinementSubject(refusal) => {
                use fsl_replay_base::refinement::vocabulary::{
                    ProtocolSystemsRefusal as Open, SubjectRefusal as Subject,
                };
                match &**refusal {
                    Open::Subject(Subject::Admission(failure)) => match &**failure {
                        AdmissionFailure::Refused(record)
                        | AdmissionFailure::Incomplete(record) => Some(record.catalog.cause()),
                        AdmissionFailure::Fault(_) => None,
                        AdmissionFailure::Stopped(stop) => Some(
                            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1,
                        ),
                        AdmissionFailure::Recorded(record) => {
                            Some(fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).1)
                        }
                    },
                    Open::Subject(Subject::Stopped(stop)) => Some(stop.catalog_code().cause()),
                    Open::Subject(Subject::InitialStateLimit(_)) => {
                        Some("insufficient-next-charge")
                    }
                    Open::Subject(Subject::ProtocolSubject | Subject::ProtocolAbstractSide) => {
                        Some("not-yet-implemented")
                    }
                    Open::Subject(Subject::NoModels | Subject::NoUniverse) => Some("invalid-value"),
                    Open::Subject(Subject::InitialEncoding) | Open::UnboundCapacity(_) => None,
                    Open::Subject(Subject::InitialConstruction(refusal)) => Some(refusal.cause()),
                    Open::Capacity(refusal) => Some(refusal.cause()),
                    Open::Protocol(refusal) => Some(refusal.cause()),
                    Open::Package(refusal) => native_package_input_catalog(refusal).1,
                    Open::BudgetUnavailable => Some("established-invariant-broken"),
                }
            }
            Self::UnknownOwner { .. } => Some("missing-selection"),
            Self::NotImportable { .. } => Some("operator-ineligible"),
            Self::ImportedFunctionTarget { .. } => Some("unknown-member"),
            Self::MissingFairnessPremise { .. } => Some("missing-fairness-premise"),
            Self::ObservedTemporalMismatch { .. } => Some("content-mismatch"),
            Self::ModelGraphMismatch { .. } => Some("content-mismatch"),
            Self::ModelGraphEvidence { .. } => Some("invalid-value"),
            Self::ObservedTemporalInput(_) => Some("invalid-value"),
            Self::ObservedTemporalRefusal(TemporalRefusal::PopulationRefused { .. }) => {
                Some("above-maximum")
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(_)) => {
                Some("allocation-failed")
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::Encoding(error)) => Some(match error {
                fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => "input-bytes-exceeded",
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                    "allocation-failed"
                }
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => "invalid-value",
            }),
            Self::ObservedTemporalRefusal(TemporalRefusal::Fault(_)) => None,
            Self::ObservedTemporalRefusal(_) => Some("invalid-value"),
            Self::FrameIdentity(_)
            | Self::ClauseIdentity(_)
            | Self::ScalarIdentity(_)
            | Self::TargetMismatch { .. } => Some("content-mismatch"),
            Self::WrongReplayTarget { .. } => Some("unknown-member"),
            Self::WrongObservedTemporalTarget { .. } => Some("unknown-member"),
            Self::WrongObservedTemporalSource => Some("invalid-value"),
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Some("invalid-value"),
            Self::MalformedOperationTarget { .. } => Some("malformed-declaration"),
            Self::AmbiguousOperation { .. } => Some("ambiguous-name"),
            Self::WrongObservation { .. } => Some("wrong-observation"),
            Self::ModelTrace(refusal) => Some(refusal.cause()),
            Self::HybridTrace(_) => Some("invalid-value"),
            Self::HybridCertificate(refusal) => Some(refusal.code.as_str()),
            Self::UnusedObjectEnvironment | Self::UnusedProfileSelections { .. } => {
                Some("unknown-member")
            }
            Self::ForeignReference { .. } => Some("foreign-universe"),
            Self::UnitBound { defect, .. } => Some(defect.cause),
            Self::ObjectEnvironment(failure) => failure.cause(),
            Self::Input(refusal) => Some(refusal.cause()),
            Self::NativePayload { .. } | Self::UnfairLasso { .. } => Some("invalid-value"),
            Self::Storage { failure, .. } => membership_failure_cause(failure),
            Self::Supplied(stop) => {
                use filament_semantic_value::supplied_stop::SuppliedCause;
                match &stop.cause {
                    SuppliedCause::Cancelled(cause) => Some(cancellation_label(*cause)),
                    SuppliedCause::Input { .. }
                    | SuppliedCause::Storage(_)
                    | SuppliedCause::Capacity(_)
                    | SuppliedCause::Limit(_) => supplied_stop_cause(stop),
                }
            }
            Self::Stopped(record) => Some(stop_record_catalog(record).1),
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Some(record.catalog.cause()),
            Self::Admission(AdmissionFailure::Stopped(stop)) => {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).1)
            }
            Self::Admission(AdmissionFailure::Recorded(record)) => {
                Some(fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).1)
            }
            Self::LimitAboveReader(_)
            | Self::SourceCount(_)
            | Self::InvalidPackageName(_)
            | Self::Admission(AdmissionFailure::Fault(_))
            | Self::UnknownParameter(_)
            | Self::DuplicateArgument(_)
            | Self::UnboundParameter(_)
            | Self::Witness { .. }
            | Self::NotAPredicate { .. }
            | Self::NotAValueFunction { .. }
            | Self::ParityBound(_)
            | Self::UnsupportedHelper(_)
            | Self::Fault(_) => None,
            Self::RuntimeValuePathComparison(failure) => {
                Some(runtime_value_path_comparison_catalog(failure).1)
            }
            Self::ValueMaterialization(failure) => {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure).1)
            }
            Self::WitnessCodec(error) => Some(error.catalog().1),
            Self::CertificateRetention { failure, .. } => {
                Some(fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure).1)
            }
            Self::OutputAdmission(failure) => Some(output_admission_catalog(failure).1),
            Self::ReplayMaterializationHostAllocationFailed { .. } => {
                Some(replay_materialization_catalog(ReplayMaterializationFailure::HostAllocation).1)
            }
            Self::ReplayMaterializationReservationSizeOverflow => Some(
                replay_materialization_catalog(
                    ReplayMaterializationFailure::ReservationSizeOverflow,
                )
                .1,
            ),
        }
    }

    /// Per-protocol results retained by a compile-stage refusal, when the
    /// stage could attribute the result to protocol declarations.
    pub fn protocol_results(&self) -> Option<&[spine::ProtocolResult]> {
        match self {
            Self::RecompileWithProtocolResults {
                protocol_results, ..
            } => Some(protocol_results),
            Self::RefinementInternals {
                protocol_results, ..
            } => protocol_results.as_deref(),
            _ => None,
        }
    }

    /// The RFC 6901 pointer of a refusal that names a request or observed
    /// counterexample member. The member names are the wire's, so this is a
    /// string edge.
    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-69")]
    pub fn pointer(&self) -> Option<Cow<'static, str>> {
        match self {
            Self::NativeProtocolKey(_) => None,
            Self::NativeClause(_) | Self::NativeClausePreparation(_) => None,
            Self::PackageWireRead(
                filament_canonical::ReadError::NumberOutOfRange { pointer, .. }
                | filament_canonical::ReadError::DuplicateName { pointer, .. },
            ) => Some(Cow::Owned(pointer.clone())),
            Self::InitialMapping(_) => None,
            Self::NativeExpansion(_) => None,
            Self::Provision(_) => None,
            Self::ConsumingUse { .. } => Some(Cow::Borrowed("/checked_term_data/use_locations")),
            Self::Recompile {
                pointer: Some(pointer),
                ..
            } => Some(Cow::Owned(pointer.clone())),
            Self::Recompile { .. } => None,
            Self::RecompileWithProtocolResults {
                pointer: Some(pointer),
                ..
            } => Some(Cow::Owned(pointer.clone())),
            Self::Request(refusal) => refusal
                .pointer()
                .map(|pointer| Cow::Owned(pointer.to_owned())),
            // A host fault claims no artifact locus (FR-096-AC-24).
            Self::Package(refusal) => (refusal.code() != fsl_foundation::Code::RuntimeInvariant)
                .then(|| Cow::Owned(refusal.pointer())),
            Self::PackageWithIdentity { refusal, .. } => (refusal.code()
                != fsl_foundation::Code::RuntimeInvariant)
                .then(|| Cow::Owned(refusal.pointer())),
            Self::ModelTrace(refusal) => match refusal.as_ref() {
                crate::trace_refusal::ModelTraceRefusal::NativeWire { pointer } => {
                    Some(Cow::Owned(pointer.clone()))
                }
                _ => None,
            },
            Self::RefinementInternals { pointer, .. } => Some(Cow::Owned(pointer.clone())),
            Self::WrongReplayTarget { target, .. } => target
                .member()
                .ok()
                .map(|member| Cow::Borrowed(member.pointer())),
            Self::HybridTrace(refusal) => Some(Cow::Owned(refusal.pointer.to_string())),
            Self::HybridCertificate(refusal) => Some(Cow::Owned(refusal.pointer.clone())),
            Self::WrongObservedTemporalTarget { .. } => {
                Some(Cow::Borrowed("/replay/observed_counterexample"))
            }
            Self::WrongObservedTemporalSource => Some(Cow::Borrowed("/replay/source")),
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Some(Cow::Borrowed("/replay/source")),
            Self::ObservedTemporalMismatch { member } => Some(match *member {
                "clause_node" => Cow::Borrowed("/replay/observed_counterexample/clause_node"),
                "occurrence_key" => Cow::Borrowed("/replay/observed_counterexample/occurrence_key"),
                "fairness" => Cow::Borrowed("/replay/observed_counterexample/fairness"),
                "interval" => Cow::Borrowed("/replay/observed_counterexample/interval"),
                "profile_selections" => Cow::Borrowed("/replay/profile_selections"),
                "obligation_identity" => Cow::Borrowed("/replay/obligation_identity"),
                _ => Cow::Borrowed("/replay/source"),
            }),
            Self::ModelGraphMismatch { member } => Some(match *member {
                "claim_identity" | "clause_node" => {
                    Cow::Borrowed("/replay/source/model_graph/clause_node")
                }
                "occurrence_key" => Cow::Borrowed("/replay/source/model_graph/occurrence_key"),
                "profile_selections" => Cow::Borrowed("/replay/profile_selections"),
                "declared_domains" => Cow::Borrowed("/replay/declared_domains"),
                "undefined_locus" => {
                    Cow::Borrowed("/replay/source/model_graph/undefined/where/locus")
                }
                _ => Cow::Borrowed("/replay/obligation_identity"),
            }),
            Self::ModelGraphEvidence { pointer } => Some(Cow::Owned(format!(
                "/replay/source/model_graph/evidence{pointer}"
            ))),
            Self::ObservedTemporalInput(located) => Some(Cow::Owned(located.at.clone())),
            Self::PackageSources(_) => Some(Cow::Borrowed("/package/lock/sources")),
            Self::CatalogPackage(refusal) => refusal
                .pointer
                .as_deref()
                .map(|pointer| Cow::Owned(pointer.to_owned())),
            Self::CatalogUnavailable(_) => None,
            Self::DependencySelections(_) => Some(Cow::Borrowed("/dependencies")),
            Self::DependencySources { index, .. } => {
                Some(Cow::Owned(format!("/dependencies/{index}/sources")))
            }
            _ => None,
        }
    }

    /// The input refusal this refusal carries, whether it stopped before
    /// any phase budget or inside the supplied-value conversion or
    /// admission phase: the original kind and parameter either way.
    pub fn input_refusal(&self) -> Option<&InputRefusal> {
        if let Self::Input(refusal) = self {
            return Some(refusal);
        }
        if let Self::Supplied(stop) = self {
            if let SuppliedCause::Input { refusal, .. } = &stop.cause {
                return Some(refusal);
            }
        }
        None
    }
}

fn runtime_value_path_comparison_catalog(
    failure: &fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure,
) -> (Code, &'static str) {
    use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure as CompareFailure;

    match failure {
        CompareFailure::Admission(failure) => output_admission_catalog(failure),
        CompareFailure::Stopped(stop) => {
            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop)
        }
        CompareFailure::IncomparableMapKey => (Code::InvalidRuntimeInput, "invalid-value"),
        CompareFailure::InvalidStepRank => (Code::RuntimeInvariant, "established-invariant-broken"),
    }
}

#[derive(Clone, Copy)]
enum ReplayMaterializationFailure {
    HostAllocation,
    ReservationSizeOverflow,
}

fn replay_materialization_catalog(failure: ReplayMaterializationFailure) -> (Code, &'static str) {
    match failure {
        ReplayMaterializationFailure::HostAllocation => {
            (Code::ResourceExhausted, "allocation-failed")
        }
        ReplayMaterializationFailure::ReservationSizeOverflow => {
            (Code::ResourceExhausted, "reservation-size-overflow")
        }
    }
}
