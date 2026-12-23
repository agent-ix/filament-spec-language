// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original shared completion result, owning native causes before encoding.

use filament_eval::SessionLimits;
use filament_exact::{NodeKey, Origin};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::budget::{
    BudgetStop, DiagnosticBudget, DiagnosticCause, DiagnosticGrant, DiagnosticProjectionError,
    DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream, DiagnosticWireError,
};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, LoadBufferingWarning};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::implements;

use super::super::{driver, native};
use super::source_factory::Production;
use super::{LoadBufferingDiagnostics, SetupStop};
use crate::simulation::protocol::{MemoryModel, ProtocolSystem};

/// One original native warning stream before its owning cause codec runs.
///
/// The native result and prepared point move together. A later preparation
/// refusal remains separate from an earlier native stop. This value allocates
/// no sharing envelope, implements no native Clone/Eq/Serialize, and carries
/// no replacement allowance or fabricated projected cause.
#[must_use = "retain the original completion, native cause and any validated warning prefix"]
pub struct OwnedDiagnosticStream<Where> {
    stream: DiagnosticWarningStream<ModelTransition, SetupStop>,
    point: Option<Where>,
    later_preparation: Option<SetupStop>,
    family_projection_failure: Option<super::family_projection::FamilyProjectionError>,
    // Original request metadata only. This never constructs an accounting owner.
    request_grant: Option<DiagnosticGrant>,
    wire_projection_failure: Option<DiagnosticWireError>,
}

impl<Where> OwnedDiagnosticStream<Where> {
    /// Move a genuine completed native frontier into the original shared stream.
    /// No cause is fabricated: an incomplete result, retained point or later
    /// preparation record is returned as this entire original owner unchanged.
    /// The caller chooses the cause type because Complete contains no cause.
    ///
    /// # Errors
    /// Returns the original owner when no lossless Complete move is available.
    #[allow(
        clippy::result_large_err,
        reason = "Return the entire native stop without allocating after denial"
    )]
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub fn try_into_complete<Cause>(
        self,
    ) -> Result<DiagnosticWarningStream<ModelTransition, Cause>, Self> {
        match self {
            Self {
                stream: DiagnosticWarningStream::Complete { warnings, usage },
                point: None,
                later_preparation: None,
                family_projection_failure: None,
                wire_projection_failure: None,
                request_grant: _,
            } => Ok(DiagnosticWarningStream::Complete { warnings, usage }),
            original => Err(original),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn from_production(production: Production<Where>, usage: DiagnosticUsage) -> Self {
        let (warnings, stop, point, later_preparation) = match production {
            Ok((driver::Completion { warnings, stop }, point)) => {
                (warnings, stop.map(SetupStop::driver), point, None)
            }
            Err((preparation, Some(completion), point)) => match completion.stop {
                Some(original) => (
                    completion.warnings,
                    Some(SetupStop::driver(original)),
                    point,
                    Some(*preparation),
                ),
                None => (completion.warnings, Some(*preparation), point, None),
            },
            Err((preparation, None, point)) => (Vec::new(), Some(*preparation), point, None),
        };
        let stream = match stop {
            Some(cause) => DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage,
            },
            None => DiagnosticWarningStream::Complete { warnings, usage },
        };
        Self {
            stream,
            point,
            later_preparation,
            family_projection_failure: None,
            request_grant: None,
            wire_projection_failure: None,
        }
    }

    /// Consume a representable finalized native stop into the shared cause
    /// owner using this stream's original grant metadata. This performs no
    /// funding, polling, allocation, native getter or later projection work.
    /// Raw/unmapped causes and every operational failure remain owned on Err.
    ///
    /// # Errors
    /// Returns the entire original stream, with an exact wire refusal when
    /// validation cannot preserve its original native cause and prepared point.
    #[allow(
        clippy::result_large_err,
        reason = "Move the entire original stream after a codec refusal"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
    pub fn try_into_projected(
        self,
    ) -> Result<DiagnosticWarningStream<ModelTransition, DiagnosticCause<Where>>, Self> {
        match self {
            Self {
                stream: DiagnosticWarningStream::Complete { warnings, usage },
                point: None,
                later_preparation: None,
                family_projection_failure: None,
                wire_projection_failure: None,
                request_grant: _,
            } => Ok(DiagnosticWarningStream::Complete { warnings, usage }),
            Self {
                stream:
                    DiagnosticWarningStream::Incomplete {
                        warnings,
                        cause,
                        usage,
                    },
                point,
                later_preparation: None,
                family_projection_failure: None,
                wire_projection_failure: None,
                request_grant: Some(grant),
            } => match project_setup_cause(cause, point, &grant) {
                Ok(cause) => Ok(DiagnosticWarningStream::Incomplete {
                    warnings,
                    cause,
                    usage,
                }),
                Err((cause, point, wire_projection_failure)) => Err(Self {
                    stream: DiagnosticWarningStream::Incomplete {
                        warnings,
                        cause,
                        usage,
                    },
                    point,
                    later_preparation: None,
                    family_projection_failure: None,
                    request_grant: Some(grant),
                    wire_projection_failure,
                }),
            },
            original => Err(original),
        }
    }

    /// The exact failed shared-wire validation, separate from the native stop.
    /// Borrowing it cannot retry projection or authorize accounting work.
    #[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
    pub fn wire_projection_error(&self) -> Option<&DiagnosticWireError> {
        self.wire_projection_failure.as_ref()
    }

    /// Whether the real native frontier completed without a preparation stop.
    #[implements("FR-226-AC-16")]
    pub fn is_complete(&self) -> bool {
        matches!(&self.stream, DiagnosticWarningStream::Complete { .. })
    }

    /// The existing original transition pairs, borrowed without copying them.
    #[implements("FR-226-AC-6")]
    pub fn warnings(&self) -> &[LoadBufferingWarning<ModelTransition>] {
        match &self.stream {
            DiagnosticWarningStream::Complete { warnings, .. }
            | DiagnosticWarningStream::Incomplete { warnings, .. } => warnings,
        }
    }

    /// The cumulative original owner snapshot captured at this production.
    #[implements("FR-226-AC-13")]
    pub fn usage(&self) -> DiagnosticUsage {
        match &self.stream {
            DiagnosticWarningStream::Complete { usage, .. }
            | DiagnosticWarningStream::Incomplete { usage, .. } => *usage,
        }
    }

    /// The actual pre-admitted point returned by the native invocation, if any.
    #[implements("FR-226-AC-6")]
    pub fn point(&self) -> Option<&Where> {
        self.point.as_ref()
    }

    /// A later preparation failure did not replace an earlier native cause.
    #[implements("FR-226-AC-16")]
    pub fn has_later_preparation_stop(&self) -> bool {
        self.later_preparation.is_some()
    }

    /// A controlled family projection failed separately from the original
    /// native stop. The original box, point and prefix remain in this owner.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn has_family_projection_failure(&self) -> bool {
        self.family_projection_failure.is_some()
    }

    /// Borrow an original diagnostic allowance stop when this stream owns
    /// one. Other native/semantic causes remain intact and return None; no
    /// catalog conversion, current-limit lookup, formatting or poll occurs.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn budget_stop(&self) -> Option<&BudgetStop> {
        let DiagnosticWarningStream::Incomplete { cause, .. } = &self.stream else {
            return None;
        };
        match cause {
            SetupStop::Native(original) => native_budget_stop(original.as_ref()),
            SetupStop::Driver(original) => driver_budget_stop(original.as_ref()),
            _ => None,
        }
    }

    /// Borrow the actual detecting evaluation when this stop owns one.
    /// Other original driver/preparation causes remain owned in this stream.
    #[implements("FR-226-AC-16")]
    pub fn native_evaluation(&self) -> Option<&DiagnosticEvaluation<ReferenceOrigins>> {
        let DiagnosticWarningStream::Incomplete { cause, .. } = &self.stream else {
            return None;
        };
        let native = match cause {
            SetupStop::Native(original) => original.as_ref(),
            SetupStop::Driver(driver) => match driver.as_ref() {
                driver::Stop::Native(original) => original.as_ref(),
                _ => return None,
            },
            _ => return None,
        };
        match native {
            native::Stop::Evaluation(original) => Some(original.as_ref()),
            _ => None,
        }
    }
}

/// Keep the original wrapper when its native evaluation cannot be encoded.
#[allow(
    clippy::result_large_err,
    reason = "Preserve the original stop and point without post-stop allocation"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
fn project_setup_cause<Where>(
    original: SetupStop,
    point: Option<Where>,
    grant: &DiagnosticGrant,
) -> Result<DiagnosticCause<Where>, (SetupStop, Option<Where>, Option<DiagnosticWireError>)> {
    match original {
        SetupStop::Native(original) => project_native_cause(*original, point, grant)
            .map_err(|(original, point, error)| (SetupStop::native(original), point, error)),
        SetupStop::Driver(original) => project_driver_cause(*original, point, grant)
            .map_err(|(original, point, error)| (SetupStop::driver(original), point, error)),
        original => Err((original, point, None)),
    }
}

/// Move an original budget leaf and restore its exact native wrapper if the
/// shared codec rejects an adverse setting or negative next-charge record.
#[allow(
    clippy::result_large_err,
    reason = "Restore original ownership after a wire refusal without allocation"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
fn project_budget_cause<Where, Original>(
    stop: BudgetStop,
    point: Option<Where>,
    grant: &DiagnosticGrant,
    restore: impl FnOnce(BudgetStop) -> Original,
) -> Result<DiagnosticCause<Where>, (Original, Option<Where>, Option<DiagnosticWireError>)> {
    DiagnosticCause::from_budget_preserving(stop, point, grant)
        .map_err(|(error, stop, point)| (restore(stop), point, Some(error)))
}

/// Only already-owned budget leaves use their shared native wire branch.
/// Every other native record stays original until its own codec is grounded.
#[allow(
    clippy::result_large_err,
    reason = "Return the original unknown native stop without allocation"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
fn project_native_cause<Where>(
    original: native::Stop,
    point: Option<Where>,
    grant: &DiagnosticGrant,
) -> Result<DiagnosticCause<Where>, (native::Stop, Option<Where>, Option<DiagnosticWireError>)> {
    use super::super::admission::ProjectionStop;
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    match original {
        native::Stop::Projection(ProjectionStop::Owned(stop)) => {
            project_budget_cause(stop, point, grant, |stop| {
                native::Stop::Projection(ProjectionStop::Owned(stop))
            })
        }
        native::Stop::Source(super::super::source::SourceStop::Projection(
            ProjectionStop::Owned(stop),
        )) => project_budget_cause(stop, point, grant, |stop| {
            native::Stop::Source(super::super::source::SourceStop::Projection(
                ProjectionStop::Owned(stop),
            ))
        }),
        native::Stop::Package(super::super::package::Stop::Projection(ProjectionStop::Owned(
            stop,
        ))) => project_budget_cause(stop, point, grant, |stop| {
            native::Stop::Package(super::super::package::Stop::Projection(
                ProjectionStop::Owned(stop),
            ))
        }),
        native::Stop::Frame(DiagnosticFrameError::Budget(stop)) => {
            project_budget_cause(stop, point, grant, |stop| {
                native::Stop::Frame(DiagnosticFrameError::Budget(stop))
            })
        }
        native::Stop::Package(super::super::package::Stop::Frame(
            DiagnosticFrameError::Budget(stop),
        )) => project_budget_cause(stop, point, grant, |stop| {
            native::Stop::Package(super::super::package::Stop::Frame(
                DiagnosticFrameError::Budget(stop),
            ))
        }),
        native::Stop::Evaluation(original) => project_stopped_evaluation(*original, point, grant)
            .map_err(|(original, point, error)| (native::Stop::evaluation(original), point, error)),
        native::Stop::Observation(
            fsl_semantics::model::observation::ObservationPreparationError::Native(original),
        ) => {
            use fsl_semantics::model::observation::AdmissionFailure;
            let stop = match original {
                AdmissionFailure::Refused(record) => DiagnosticStop::AdmissionRefused(record),
                AdmissionFailure::Incomplete(record) => DiagnosticStop::AdmissionStepLimit(record),
                AdmissionFailure::Fault(original) => DiagnosticStop::Fault(original),
                original @ (AdmissionFailure::Stopped(_) | AdmissionFailure::Recorded(_)) => {
                    return Err((
                        native::Stop::Observation(
                            fsl_semantics::model::observation::ObservationPreparationError::Native(
                                original,
                            ),
                        ),
                        point,
                        None,
                    ));
                }
            };
            DiagnosticCause::from_native_preserving(stop, point, grant).map_err(
                |(error, stop, point)| {
                    let original = match stop {
                        DiagnosticStop::AdmissionRefused(record) => {
                            AdmissionFailure::Refused(record)
                        }
                        DiagnosticStop::AdmissionStepLimit(record) => {
                            AdmissionFailure::Incomplete(record)
                        }
                        DiagnosticStop::Fault(original) => AdmissionFailure::Fault(original),
                        _ => unreachable!("observation codec restores its admission owner"),
                    };
                    (
                        native::Stop::Observation(
                            fsl_semantics::model::observation::ObservationPreparationError::Native(
                                original,
                            ),
                        ),
                        point,
                        Some(error),
                    )
                },
            )
        }
        original => Err((original, point, None)),
    }
}

/// This is the actual driver's budget-wrapper policy, with no post-stop lookup.
#[allow(
    clippy::result_large_err,
    reason = "Return the original unknown driver stop without allocation"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
fn project_driver_cause<Where>(
    original: driver::Stop,
    point: Option<Where>,
    grant: &DiagnosticGrant,
) -> Result<DiagnosticCause<Where>, (driver::Stop, Option<Where>, Option<DiagnosticWireError>)> {
    use super::super::admission::ProjectionStop;
    match original {
        driver::Stop::Projection(ProjectionStop::Owned(stop)) => {
            project_budget_cause(stop, point, grant, |stop| {
                driver::Stop::Projection(ProjectionStop::Owned(stop))
            })
        }
        driver::Stop::Control(super::super::control::ControlStop::Admission(
            ProjectionStop::Owned(stop),
        )) => project_budget_cause(stop, point, grant, |stop| {
            driver::Stop::Control(super::super::control::ControlStop::Admission(
                ProjectionStop::Owned(stop),
            ))
        }),
        driver::Stop::Queue(super::super::queue::QueueStop::Admission(ProjectionStop::Owned(
            stop,
        ))) => project_budget_cause(stop, point, grant, |stop| {
            driver::Stop::Queue(super::super::queue::QueueStop::Admission(
                ProjectionStop::Owned(stop),
            ))
        }),
        driver::Stop::Witness(super::super::witness::WitnessStop::Admission(
            ProjectionStop::Owned(stop),
        )) => project_budget_cause(stop, point, grant, |stop| {
            driver::Stop::Witness(super::super::witness::WitnessStop::Admission(
                ProjectionStop::Owned(stop),
            ))
        }),
        driver::Stop::Native(original) => project_native_cause(*original, point, grant)
            .map_err(|(original, point, error)| (driver::Stop::native(original), point, error)),
        driver::Stop::Witness(super::super::witness::WitnessStop::Comparison(original)) => {
            project_native_cause(*original, point, grant).map_err(|(original, point, error)| {
                (
                    driver::Stop::Witness(super::super::witness::WitnessStop::Comparison(
                        Box::new(original),
                    )),
                    point,
                    error,
                )
            })
        }
        original => Err((original, point, None)),
    }
}

/// The shared codec returns the SAME leaf and point on every refusal. Keep
/// its original detecting Location/locus beside them until validation succeeds.
type StoppedEvaluationProjection<Where> = Result<
    DiagnosticCause<Where>,
    (
        DiagnosticEvaluation<ReferenceOrigins>,
        Option<Where>,
        Option<DiagnosticWireError>,
    ),
>;
#[allow(
    clippy::result_large_err,
    reason = "Restore the original native evaluation by move after refusal"
)]
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
fn project_stopped_evaluation<Where>(
    original: DiagnosticEvaluation<ReferenceOrigins>,
    point: Option<Where>,
    grant: &DiagnosticGrant,
) -> StoppedEvaluationProjection<Where> {
    match original {
        DiagnosticEvaluation::Stopped {
            cause,
            location,
            locus,
        } => DiagnosticCause::from_native_preserving(cause, point, grant).map_err(
            |(error, cause, point)| {
                (
                    DiagnosticEvaluation::Stopped {
                        cause,
                        location,
                        locus,
                    },
                    point,
                    Some(error),
                )
            },
        ),
        original => Err((original, point, None)),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn native_budget_stop(original: &native::Stop) -> Option<&BudgetStop> {
    use super::super::admission::ProjectionStop;
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    match original {
        native::Stop::Projection(ProjectionStop::Owned(stop))
        | native::Stop::Source(super::super::source::SourceStop::Projection(
            ProjectionStop::Owned(stop),
        ))
        | native::Stop::Package(super::super::package::Stop::Projection(ProjectionStop::Owned(
            stop,
        )))
        | native::Stop::Frame(DiagnosticFrameError::Budget(stop))
        | native::Stop::Package(super::super::package::Stop::Frame(
            DiagnosticFrameError::Budget(stop),
        )) => Some(stop),
        native::Stop::Evaluation(evaluation)
            if let DiagnosticEvaluation::Stopped {
                cause: fsl_foundation::budget::DiagnosticStop::Budget(stop),
                ..
            } = evaluation.as_ref() =>
        {
            Some(stop)
        }
        _ => None,
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn driver_budget_stop(original: &driver::Stop) -> Option<&BudgetStop> {
    use super::super::admission::ProjectionStop;
    match original {
        driver::Stop::Projection(ProjectionStop::Owned(stop))
        | driver::Stop::Control(super::super::control::ControlStop::Admission(
            ProjectionStop::Owned(stop),
        ))
        | driver::Stop::Queue(super::super::queue::QueueStop::Admission(ProjectionStop::Owned(
            stop,
        )))
        | driver::Stop::Witness(super::super::witness::WitnessStop::Admission(
            ProjectionStop::Owned(stop),
        )) => Some(stop),
        driver::Stop::Native(stop) => native_budget_stop(stop.as_ref()),
        driver::Stop::Witness(super::super::witness::WitnessStop::Comparison(stop)) => {
            native_budget_stop(stop.as_ref())
        }
        _ => None,
    }
}

impl<Where> core::fmt::Debug for OwnedDiagnosticStream<Where> {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        // This describes the owner without invoking an opaque native cause's
        // potentially allocating Debug or using it as a wire representation.
        formatter
            .debug_struct("OwnedDiagnosticStream")
            .field("complete", &self.is_complete())
            .field("warning_count", &self.warnings().len())
            .field("usage", &self.usage())
            .field("has_prepared_point", &self.point.is_some())
            .field(
                "has_later_preparation_stop",
                &self.later_preparation.is_some(),
            )
            .field(
                "has_family_projection_failure",
                &self.family_projection_failure.is_some(),
            )
            .field(
                "has_wire_projection_failure",
                &self.wire_projection_failure.is_some(),
            )
            .finish_non_exhaustive()
    }
}

impl LoadBufferingDiagnostics<'_> {
    /// Finalize ONLY this request's freshly produced native stream. This is
    /// not an adoption/projection port for an arbitrary externally held stream.
    /// The original semantic stop wins if its owning native hook cannot project.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn finish_production<Where>(
        &self,
        production: Production<Where>,
    ) -> OwnedDiagnosticStream<Where> {
        let OwnedDiagnosticStream {
            stream,
            point,
            later_preparation,
            family_projection_failure: _,
            request_grant: _,
            wire_projection_failure: _,
        } = OwnedDiagnosticStream::from_production(production, self.owner.usage());
        let mut family_projection_failure = None;
        let mut project = |original| match original {
            original @ (DiagnosticEvaluation::FamilyRefused { .. }
            | DiagnosticEvaluation::FamilyUndefined { .. }
            | DiagnosticEvaluation::FamilyIncomplete { .. }) => {
                match self.project_native_evaluation(original) {
                    Ok(projected) => projected,
                    Err((original, failure)) => {
                        family_projection_failure = Some(failure);
                        original
                    }
                }
            }
            original => original,
        };
        let stream = match stream {
            DiagnosticWarningStream::Incomplete {
                warnings, cause, ..
            } => {
                let cause = match cause {
                    SetupStop::Native(original) => match *original {
                        native::Stop::Evaluation(original) => {
                            SetupStop::native(native::Stop::evaluation(project(*original)))
                        }
                        original => SetupStop::native(original),
                    },
                    SetupStop::Driver(boxed) => match *boxed {
                        driver::Stop::Native(original) => match *original {
                            native::Stop::Evaluation(original) => SetupStop::driver(
                                driver::Stop::native(native::Stop::evaluation(project(*original))),
                            ),
                            original => SetupStop::driver(driver::Stop::native(original)),
                        },
                        other => SetupStop::driver(other),
                    },
                    original => original,
                };
                DiagnosticWarningStream::Incomplete {
                    warnings,
                    cause,
                    usage: self.owner.usage(),
                }
            }
            original => original,
        };
        OwnedDiagnosticStream {
            stream,
            point,
            later_preparation,
            family_projection_failure,
            request_grant: Some(*self.grant),
            wire_projection_failure: None,
        }
    }

    /// The real unprepared finalizer has no original model/execution context.
    /// Retain its existing fixed native availability cause, never derive a
    /// diagnostic cause from the independently settled main refusal. Explicit
    /// original request policy is lent even though no VM/identity work can run.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn produce_unavailable_context<Where>(
        &self,
        _identity: IdentityLimits,
        _session: SessionLimits,
    ) -> OwnedDiagnosticStream<Where> {
        self.finish_production(Ok((super::source_factory::context_unavailable(), None)))
    }

    /// The real model-prepared finalizer retains a model but no admitted
    /// execution products. Move its genuine cached failure first; do not
    /// initialize absent FIRST/O or run an alternate preparation/evaluator.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn produce_unprepared_model_context<Where>(
        &self,
        mut model: crate::simulation::model::ModelSystem<'_>,
        _identity: IdentityLimits,
        session: SessionLimits,
    ) -> OwnedDiagnosticStream<Where> {
        let production = if matches!(model.prepared_precheck_context(), Some(Err(_))) {
            match native::prepare_precheck_observation(
                &mut model,
                &mut self.producers.borrow_mut(),
                session,
            ) {
                Err(original) => Err(super::source_factory::before(original)),
                Ok(()) => Err(super::source_factory::before(super::point_fault(
                    "the-original-failed-o-cache-is-moved-by-its-native-owner",
                ))),
            }
        } else if let Some(cause) = model.take_diagnostic_stop() {
            Err(super::source_factory::before(native::Stop::evaluation(
                DiagnosticEvaluation::Stopped {
                    cause,
                    location: None,
                    locus: None,
                },
            )))
        } else {
            Ok((super::source_factory::context_unavailable(), None))
        };
        self.finish_production(production)
    }

    /// Consume the original constructor-minted preparation after its semantic
    /// verdict is settled. Genuine missing execution context is Incomplete;
    /// original reached execution products continue through the SAME factory.
    /// `max_live_instances` is the actual native request policy, never derived
    /// from scalar/session allowance. The callbacks only prepare point/output.
    #[allow(
        clippy::result_large_err,
        clippy::too_many_arguments,
        reason = "Keep original native constructor owners and stream by move"
    )]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn produce_preparation_with_output<Where, Output>(
        &self,
        preparation: crate::simulation::protocol::ProtocolPreparation<'_>,
        max_live_instances: u64,
        identity: IdentityLimits,
        session: SessionLimits,
        mut project: impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        mut prepare_output: impl FnMut(&DiagnosticBudget) -> Result<Output, BudgetStop>,
    ) -> (OwnedDiagnosticStream<Where>, Option<Output>) {
        let (production, output) = self.run_preparation_with_output(
            preparation,
            max_live_instances,
            identity,
            session,
            &mut project,
            &mut prepare_output,
        );
        (self.finish_production(production), output)
    }

    /// Consume the original settled protocol system and execute its real native
    /// Source or strict-package producer. `project` only prepares the point
    /// column; `prepare` only reserves the result owner's output storage.
    /// Neither callback supplies H evaluation or a completion oracle.
    ///
    /// Cached native failures precede output reservation. Genuine independent
    /// empty shortcuts use no output token. Once admitted, the token is kept
    /// through later setup and frontier stops. Every failure returns an owned
    /// Incomplete stream, preserving any original validated prefix and point.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn produce_with_output<Where, M: MemoryModel, Output>(
        &self,
        system: ProtocolSystem<'_, M>,
        identity: IdentityLimits,
        session: SessionLimits,
        project: &mut impl FnMut(
            &NodeKey,
            &Origin,
            &DiagnosticBudget,
        ) -> Result<Where, DiagnosticProjectionError>,
        prepare: &mut impl FnMut(&DiagnosticBudget) -> Result<Output, BudgetStop>,
    ) -> (OwnedDiagnosticStream<Where>, Option<Output>) {
        let (production, output) =
            self.run_system_with_output(system, identity, session, project, prepare);
        (self.finish_production(production), output)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod recovery_tests;

#[cfg(test)]
mod family_projection_tests;

#[cfg(test)]
mod projected_tests;
