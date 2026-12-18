// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared admitted-package expressions over actual producer-owned roots.

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_eval::SessionLimits;
use filament_exact::NodeKey;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticContextUnavailable, DiagnosticStop};
use fsl_foundation::diagnostic::{DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame};
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_package_read::{BareSlot, BareWorld};
use fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable;
use fsl_semantics::model::object_environment::ReferenceOrigins;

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
    pub(super) joins: &'a [ReaderProtocolProjection],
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
impl core::fmt::Debug for Stop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Projection(original) => {
                formatter.debug_tuple("Projection").field(original).finish()
            }
            Self::Frame(original) => formatter.debug_tuple("Frame").field(original).finish(),
            Self::Invariant(original) => {
                formatter.debug_tuple("Invariant").field(original).finish()
            }
        }
    }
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
    /// Evaluate the original prepared join arena with the same context and points.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate_join_with_points(
        &self,
        function: &NodeKey,
        arguments: Vec<filament_exact::Value>,
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        for projection in self.joins {
            driver::work(self.owner, 1)?;
            let Some(key) = projection.selected_function_node() else {
                continue;
            };
            if !crate::value::native_frame_keys_equal(key, function, self.owner)? {
                continue;
            }
            let context = self.context()?;
            return producers
                .with_copy_inputs(|budget| {
                    crate::value::evaluate_prepared_package_join_with_points_diagnostic(
                        context,
                        projection,
                        arguments,
                        (self.session, self.identity),
                        self.owner,
                        (points, budget),
                    )
                })
                .map_err(Stop::Projection)?
                .map_err(Stop::Frame);
        }
        Err(Stop::Invariant(ProtocolRefusal::fault(
            "package-join-has-its-paid-preparation",
        )))
    }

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
        self.evaluate_using_keys(
            self.selected(descriptor)?,
            slots,
            self.binder_keys.iter().map(Option::as_ref),
            producers,
            points,
        )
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
            [] => self.evaluate_using_keys(prepared, &[], [].into_iter(), producers, points),
            [source] => self.evaluate_using_keys(
                prepared,
                &[payload],
                [Some(source.binder())].into_iter(),
                producers,
                points,
            ),
            _ => Err(Stop::Invariant(ProtocolRefusal::fault(
                "a-channel-key-has-only-its-declared-record-binder",
            ))),
        }
    }

    /// Evaluate a compensation or role predicate using its own admitted stage binders.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn evaluate_stage_with_points(
        &self,
        descriptor: &ProtocolSlot,
        slots: &[Binding],
        keys: &[NodeKey],
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        self.evaluate_using_keys(
            self.selected(descriptor)?,
            slots,
            keys.iter().map(Some),
            producers,
            points,
        )
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn evaluate_using_keys<'key>(
        &self,
        prepared: &PreparedSlot,
        slots: &[Binding],
        keys: impl ExactSizeIterator<Item = Option<&'key NodeKey>> + Clone,
        producers: &mut Producers<'_>,
        points: &crate::value::PreparedDiagnosticPoints<'_>,
    ) -> Result<DiagnosticEvaluation<ReferenceOrigins>, Stop> {
        if slots.len() != keys.len() {
            return Err(Stop::Invariant(ProtocolRefusal::fault(
                "a-package-native-frame-is-aligned-to-program-binders",
            )));
        }
        let sources = prepared.slot.sources();
        let mut frame = ProtocolFrame {
            frame: driver::capacity(sources.len(), self.owner)?,
            reference_origins: driver::capacity(sources.len(), self.owner)?,
            unavailable: BTreeMap::new(),
            binder_slots: BTreeMap::new(),
        };
        let mut selected = driver::capacity(sources.len(), self.owner)?;
        for source in sources {
            let mut chosen = None;
            let binder = source.binder();
            for (binding, key) in slots.iter().copied().zip(keys.clone()) {
                driver::work(self.owner, 1)?;
                let Some(key) = key else { continue };
                if !crate::value::native_frame_keys_equal(binder, key, self.owner)? {
                    continue;
                }
                // The same canonical binder can occur in disjoint scopes.
                // The live occurrence wins over an unvisited sibling.
                match (chosen, binding) {
                    (Some(Binding::Produced(_)), Binding::Produced(_)) => {
                        return Err(Stop::Invariant(ProtocolRefusal::fault(
                            "a-package-native-frame-binder-has-one-live-occurrence",
                        )));
                    }
                    (None | Some(Binding::Unvisited), _) | (_, Binding::Produced(_)) => {
                        chosen = Some(binding);
                    }
                    (Some(Binding::Rejected | Binding::Produced(_)), _) => {}
                }
            }
            let binding = chosen.ok_or_else(|| {
                Stop::Invariant(ProtocolRefusal::fault(
                    "a-package-native-frame-binder-belongs-to-its-stage",
                ))
            })?;
            let (value, origins) = match binding {
                Binding::Produced(producer) => {
                    producers.frame_value(producer)?.ok_or_else(|| {
                        Stop::Invariant(ProtocolRefusal::fault(
                            "a-package-frame-producer-belongs-to-its-request",
                        ))
                    })?
                }
                Binding::Rejected | Binding::Unvisited => (None, ReferenceOrigins::default()),
            };
            let index = frame.frame.len();
            driver::push_ready(&mut frame.frame, value, 16, self.owner)?;
            driver::push_ready(&mut frame.reference_origins, origins, 256, self.owner)?;
            driver::push_ready(&mut selected, binding, 16, self.owner)?;
            producers.retain_node(binder)?;
            self.owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
            driver::work(
                self.owner,
                index.checked_add(1).ok_or_else(driver::overflow)?,
            )?;
            frame.binder_slots.insert(index, binder.clone());
            if !matches!(binding, Binding::Produced(_)) {
                self.owner
                    .retain(256 + 8 + 8)
                    .map_err(ProjectionStop::Owned)?;
                driver::work(
                    self.owner,
                    frame
                        .unavailable
                        .len()
                        .checked_add(1)
                        .ok_or_else(driver::overflow)?,
                )?;
                frame.unavailable.insert(index, (binder.clone(), marker()));
            }
        }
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
        let unavailable = match selected.get(slot) {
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
