// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native checked-body production from the exact correlated readable frame.

use filament_checked::model::protocol::CheckedProtocolNodeKeys;
use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_eval::SessionLimits;
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, ProtocolFrame};
use fsl_semantics::model::object_environment::{ObjectEnvironment, ReferenceOrigins};

use filament_checked::CheckedBody;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::producer::Producers;
use crate::simulation::model::{ModelEvaluator, ModelKeyError};
use crate::simulation::protocol::ProtocolRefusal;
use fsl_foundation::diagnostic::EncodingRefusal;

pub(super) enum SourceStop {
    Projection(ProjectionStop),
    Invariant(ProtocolRefusal),
}
impl core::fmt::Debug for SourceStop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Projection(original) => {
                formatter.debug_tuple("Projection").field(original).finish()
            }
            Self::Invariant(original) => {
                formatter.debug_tuple("Invariant").field(original).finish()
            }
        }
    }
}
impl From<ProjectionStop> for SourceStop {
    fn from(stop: ProjectionStop) -> Self {
        Self::Projection(stop)
    }
}

/// Execute the real source evaluator. `slots` is either the native readable
/// runtime projection, the ordered capture prefix, or the native guard frame;
/// its order is determined by that production site, never binder-name lookup.
/// Missing inputs stay lazy native reads. Only the original failing read can
/// turn an unavailable root into an incomplete context.
pub(super) struct Source<'a> {
    pub(super) evaluator: &'a dyn ModelEvaluator,
    pub(super) keys: &'a CheckedProtocolNodeKeys,
    pub(super) observation: &'a ObjectEnvironment,
    pub(super) session: SessionLimits,
    pub(super) identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub(super) owner: &'a DiagnosticBudget,
}

impl Source<'_> {
    #[cfg(test)]
    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate(
        &self,
        body: &CheckedBody,
        slots: &[Binding],
        producers: &mut Producers<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, SourceStop> {
        self.evaluate_using(body, slots, producers, None)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate_with_points(
        &self,
        body: &CheckedBody,
        slots: &[Binding],
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, SourceStop> {
        points.clear_invocation();
        self.evaluate_using(body, slots, producers, Some(points))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_using(
        &self,
        body: &CheckedBody,
        slots: &[Binding],
        producers: &mut Producers<'_>,
        points: Option<&crate::value::PreparedDiagnosticPoints<'_>>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, SourceStop> {
        let Self {
            evaluator,
            keys,
            observation,
            session,
            identity,
            owner,
        } = self;
        let mut selected = None;
        for expression in keys.expressions() {
            work(owner, 1)?;
            if expression.location() == body.root().location() {
                selected = Some(expression);
                break;
            }
        }
        let selected = selected.ok_or_else(|| {
            SourceStop::Invariant(ProtocolRefusal::fault(
                "a-checked-protocol-body-has-its-lowered-expression-binders",
            ))
        })?;
        let count = body.frame_slots(slots.len());
        let mut frame = super::driver::capacity(count, owner)?;
        let mut origins = super::driver::capacity(count, owner)?;
        let frame_entry = u64::try_from(std::mem::size_of::<Option<filament_exact::Value>>())
            .map_err(|_| overflow())?;
        let origin_entry =
            u64::try_from(std::mem::size_of::<ReferenceOrigins>()).map_err(|_| overflow())?;
        for binding in slots {
            work(owner, 1)?;
            let (value, origin) = match binding {
                Binding::Produced(index) => producers.frame_value(*index)?.ok_or_else(|| {
                    SourceStop::Invariant(ProtocolRefusal::fault(
                        "a-frame-producer-belongs-to-its-request",
                    ))
                })?,
                Binding::Rejected | Binding::Unvisited => (None, ReferenceOrigins::default()),
            };
            super::driver::push_ready(&mut frame, value, frame_entry, owner)?;
            super::driver::push_ready(&mut origins, origin, origin_entry, owner)?;
        }
        while frame.len() < count {
            super::driver::push_ready(&mut frame, None, frame_entry, owner)?;
        }
        while origins.len() < count {
            super::driver::push_ready(
                &mut origins,
                ReferenceOrigins::default(),
                origin_entry,
                owner,
            )?;
        }
        let mut unavailable = BTreeMap::new();
        for binder in selected.binders() {
            work(owner, 1)?;
            match slots.get(binder.level()) {
                Some(Binding::Produced(_)) => {}
                Some(Binding::Rejected | Binding::Unvisited) | None => {
                    // This is the already existing native unavailable-source
                    // channel. Its marker is not emitted: the exact Binding is
                    // resolved below only if this binder is actually read.
                    producers.retain_node(binder.node())?;
                    owner.retain(256 + 8 + 8).map_err(ProjectionStop::Owned)?;
                    work(
                        owner,
                        unavailable.len().checked_add(1).ok_or_else(overflow)?,
                    )?;
                    unavailable.insert(
                        binder.level(),
                        (binder.node().clone(), unavailable_marker()),
                    );
                }
            }
        }
        let frame = ProtocolFrame {
            frame,
            reference_origins: origins,
            unavailable,
            // The private diagnostic entry does not return the ordinary
            // per-binder log. Actual unavailable identities remain above.
            binder_slots: BTreeMap::new(),
        };
        let native = match points {
            Some(points) => evaluator
                .evaluate_protocol_slot_with_points_diagnostic(
                    body,
                    frame,
                    observation,
                    (
                        &mut super::admission::diagnostic_context(owner),
                        *session,
                        *identity,
                    ),
                    owner,
                    points,
                )
                .map_err(frame_projection_stop)?,
            None => evaluator
                .evaluate_protocol_slot_diagnostic(
                    body,
                    frame,
                    observation,
                    (
                        &mut super::admission::diagnostic_context(owner),
                        *session,
                        *identity,
                    ),
                    owner,
                )
                .map_err(|fault| SourceStop::Invariant(ProtocolRefusal::Fault(fault)))?,
        };
        resolve_availability(native, slots)
    }
}

/// Resolve only the existing supplying producer state at the ACTUAL native
/// detecting slot. This continuation owns no budget or point lookup.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn resolve_availability(
    native: DiagnosticEvaluation<ReferenceOrigins>,
    slots: &[Binding],
) -> Result<DiagnosticEvaluation<ReferenceOrigins>, SourceStop> {
    match native {
        DiagnosticEvaluation::Unavailable {
            slot,
            cause,
            location,
            ..
        } if cause == unavailable_marker() => {
            // This is the actual slot captured by the detecting native
            // read, not a post-stop search of copied binder identities.
            let availability = match slots.get(slot) {
                Some(Binding::Rejected) => {
                    DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                }
                Some(Binding::Unvisited) | None => {
                    DiagnosticContextUnavailable::DependencyUnvisited
                }
                Some(Binding::Produced(_)) => {
                    return Err(SourceStop::Invariant(ProtocolRefusal::fault(
                        "an-unavailable-native-read-has-an-unavailable-producer",
                    )))
                }
            };
            Ok(DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(availability),
                location,
                locus: None,
            })
        }
        other => Ok(other),
    }
}

fn unavailable_marker() -> CatalogCode {
    CatalogCode::new("unavailable_observation", "missing-required-artifact")
}
fn work(owner: &DiagnosticBudget, units: usize) -> Result<(), ProjectionStop> {
    let units = u64::try_from(units).map_err(|_| overflow())?;
    owner
        .bounds()
        .poll()
        .map_err(fsl_foundation::budget::BudgetStop::from)
        .map_err(ProjectionStop::Owned)
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
fn allocation(requested: usize) -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
        requested,
    }))
}

fn frame_projection_stop(
    original: fsl_foundation::diagnostic::DiagnosticFrameError,
) -> ProjectionStop {
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    match original {
        DiagnosticFrameError::Budget(original) => ProjectionStop::Owned(original),
        DiagnosticFrameError::Allocation { requested } => allocation(requested),
        DiagnosticFrameError::SizeOverflow => overflow(),
        DiagnosticFrameError::Fault(original) => ProjectionStop::Fault(original),
    }
}

#[cfg(test)]
#[path = "source/availability_tests.rs"]
mod availability_tests;
