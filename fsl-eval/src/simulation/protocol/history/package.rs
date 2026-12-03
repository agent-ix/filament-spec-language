// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared admitted-package expressions over actual producer-owned roots.

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_eval::SessionLimits;
use filament_exact::NodeKey;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
use fsl_package::{BareSlot, BareWorld, ReaderProtocolProjection};
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::source::ProtocolNodeId;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver;
use super::producer::Producers;
use crate::simulation::model::{ModelSimState, ModelSystem};
use crate::simulation::protocol::package_program::PackageControl;
use crate::simulation::protocol::ProtocolRefusal;
use crate::value::ProtocolSlot;

/// These are the products of the original package owner's paid preparation.
/// The cache, original world and model table outlive every native frame use.
pub(super) struct PreparedSlot {
    pub(super) descriptor: ProtocolSlot,
    pub(super) slot: BareSlot,
    pub(super) projection: ReaderProtocolProjection,
}

pub(super) struct Expressions<'a> {
    pub(super) model: &'a ModelSystem<'a>,
    pub(super) observed: &'a ModelSimState,
    pub(super) observation: &'a fsl_semantics::model::observation::Observation,
    pub(super) prepared: &'a [PreparedSlot],
    pub(super) operation_clauses: &'a [crate::value::ProjectedClause],
    pub(super) binder_keys: &'a [Option<NodeKey>],
    pub(super) controls: &'a BTreeMap<ProtocolNodeId, PackageControl>,
    pub(super) finish: Option<&'a ProtocolSlot>,
    pub(super) session: SessionLimits,
    pub(super) identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub(super) owner: &'a DiagnosticBudget,
}

pub(super) enum Stop {
    Projection(ProjectionStop),
    Frame(DiagnosticFrameError),
    Invariant(ProtocolRefusal),
}
impl From<ProjectionStop> for Stop {
    fn from(value: ProjectionStop) -> Self {
        Self::Projection(value)
    }
}
impl From<DiagnosticFrameError> for Stop {
    fn from(value: DiagnosticFrameError) -> Self {
        Self::Frame(value)
    }
}

impl Expressions<'_> {
    pub(super) fn context(&self) -> Result<(&BareWorld, &ClockDeclarationTable), Stop> {
        self.model
            .precheck_package_context((self.observed, self.observation))
            .map_err(|original| Stop::Frame(DiagnosticFrameError::Fault(original)))
    }

    pub(super) fn control_slot(&self, node: ProtocolNodeId) -> Result<Option<&ProtocolSlot>, Stop> {
        driver::work(
            self.owner,
            self.controls
                .len()
                .checked_add(1)
                .ok_or_else(driver::overflow)?,
        )?;
        self.controls
            .get(&node)
            .map(|control| control.constraint.as_ref())
            .ok_or_else(|| {
                Stop::Invariant(ProtocolRefusal::fault(
                    "a-package-diagnostic-control-is-admitted",
                ))
            })
    }

    pub(super) fn selected(&self, descriptor: &ProtocolSlot) -> Result<&PreparedSlot, Stop> {
        for prepared in self.prepared {
            driver::work(
                self.owner,
                prepared
                    .descriptor
                    .member
                    .len()
                    .checked_add(descriptor.member.len())
                    .and_then(|n| n.checked_add(1))
                    .ok_or_else(driver::overflow)?,
            )?;
            if prepared.descriptor.member == descriptor.member
                && prepared.descriptor.index == descriptor.index
                && crate::value::native_frame_keys_equal(
                    &prepared.descriptor.node,
                    &descriptor.node,
                    self.owner,
                )?
            {
                return Ok(prepared);
            }
        }
        Err(Stop::Invariant(ProtocolRefusal::fault(
            "a-package-diagnostic-slot-has-its-paid-preparation",
        )))
    }

    /// Values and unavailable subtree metadata enter the original native
    /// Machine by move. There is no conversion to the external supply format.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate_with_points(
        &self,
        descriptor: &ProtocolSlot,
        slots: &[Binding],
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        points.clear_invocation();
        self.evaluate_using_keys(descriptor, slots, self.binder_keys, producers, points)
    }

    /// A channel-key expression has the original channel's one record binder.
    /// Use that selected source identity, without substituting the send node's
    /// differently scoped binder or assuming its global numeric slot.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate_channel_key_with_points(
        &self,
        descriptor: &ProtocolSlot,
        payload: Binding,
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        points.clear_invocation();
        let prepared = self.selected(descriptor)?;
        match prepared.slot.sources() {
            [] => self.evaluate_using_keys(descriptor, &[], &[], producers, points),
            [source] => {
                producers.retain_node(source.binder())?;
                let keys = [Some(source.binder().clone())];
                self.evaluate_using_keys(descriptor, &[payload], &keys, producers, points)
            }
            _ => Err(Stop::Invariant(ProtocolRefusal::fault(
                "a-channel-key-has-only-its-declared-record-binder",
            ))),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_using_keys(
        &self,
        descriptor: &ProtocolSlot,
        slots: &[Binding],
        keys: &[Option<NodeKey>],
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        let prepared = self.selected(descriptor)?;
        if slots.len() != keys.len() {
            return Err(Stop::Invariant(ProtocolRefusal::fault(
                "a-package-native-frame-is-aligned-to-program-binders",
            )));
        }
        let mut frame = driver::capacity(slots.len(), self.owner)?;
        let mut origins = driver::capacity(slots.len(), self.owner)?;
        let mut unavailable = BTreeMap::new();
        for (index, (binding, key)) in slots.iter().zip(keys).enumerate() {
            driver::work(self.owner, 1)?;
            let (value, actual_origins) = match binding {
                Binding::Produced(producer) => {
                    producers.frame_value(*producer)?.ok_or_else(|| {
                        Stop::Invariant(ProtocolRefusal::fault(
                            "a-package-frame-producer-belongs-to-its-request",
                        ))
                    })?
                }
                Binding::Rejected | Binding::Unvisited => (None, ReferenceOrigins::default()),
            };
            driver::push_ready(&mut frame, value, 16, self.owner)?;
            driver::push_ready(&mut origins, actual_origins, 256, self.owner)?;
            if let Some(key) = key {
                if !matches!(binding, Binding::Produced(_)) {
                    producers.retain_node(key)?;
                    self.owner
                        .retain(256 + 8 + 8)
                        .map_err(ProjectionStop::Owned)?;
                    driver::work(
                        self.owner,
                        unavailable
                            .len()
                            .checked_add(1)
                            .ok_or_else(driver::overflow)?,
                    )?;
                    unavailable.insert(index, (key.clone(), marker()));
                }
            }
        }
        let frame = ProtocolFrame {
            frame,
            reference_origins: origins,
            unavailable,
            binder_slots: BTreeMap::new(),
        };
        let original = producers.with_copy_inputs(|admission| {
            self.model
                .evaluate_precheck_package_frame_with_points_diagnostic(
                    (self.observed, self.observation),
                    (&prepared.slot, &prepared.projection),
                    frame,
                    (self.session, self.identity),
                    self.owner,
                    (points, admission),
                )
        })??;
        let DiagnosticEvaluation::Unavailable {
            slot,
            binder,
            cause,
            location,
        } = original
        else {
            return Ok(original);
        };
        if cause != marker() {
            return Ok(DiagnosticEvaluation::Unavailable {
                slot,
                binder,
                cause,
                location,
            });
        }
        let unavailable = match slots.get(slot) {
            Some(Binding::Rejected) => {
                DiagnosticContextUnavailable::RequiredProducerContextUnavailable
            }
            Some(Binding::Unvisited) => DiagnosticContextUnavailable::DependencyUnvisited,
            Some(Binding::Produced(_)) => {
                return Err(Stop::Invariant(ProtocolRefusal::fault(
                    "an-unavailable-native-read-has-an-unavailable-package-producer",
                )))
            }
            None => {
                return Err(Stop::Invariant(ProtocolRefusal::fault(
                    "an-unavailable-package-read-names-its-admitted-binder",
                )))
            }
        };
        Ok(DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::ContextUnavailable(unavailable),
            location,
            locus: None,
        })
    }
}

fn marker() -> filament_semantic_value::catalog::CatalogCode {
    filament_semantic_value::catalog::CatalogCode::new(
        "unavailable_observation",
        "missing-required-artifact",
    )
}
