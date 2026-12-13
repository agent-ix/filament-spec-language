// SPDX-License-Identifier: AGPL-3.0-or-later
//! The warning a terminal record and an item's accounting keep.

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use super::cross_check_vocabulary::tool_name;
use super::{CrossCheckRun, TerminalRecord};
use crate::shared_wire::TransitionIdentity;

/// A warning a terminal record keeps, in FSpec FR-331's `Warning` spelling.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(tag = "code", deny_unknown_fields)]
pub enum RecordedWarningView<T> {
    /// An actual replay hint about a stronger, unauthored fairness premise.
    #[serde(rename = "fairness.strong-would-exclude")]
    StrongFairnessWouldExclude(crate::result::wire::fairness::StrongFairnessHint),
    /// A relaxed load followed by a store to another shared location under RA.
    #[serde(rename = "memory.load-buffering-shape")]
    LoadBufferingShape {
        /// The load application's canonical transition identity.
        load: T,
        /// The store application's canonical transition identity.
        store: T,
    },
    /// FSpec FR-349: the SMT result was settled with no cross-check.
    #[serde(rename = "cross-check-absent")]
    CrossCheckAbsent {
        /// The cross-checking tool that did not run.
        #[serde(deserialize_with = "tool_name")]
        tool: String,
    },
    /// A borrowed canonical view of an already admitted native pair.
    #[serde(untagged, skip_deserializing)]
    RetainedLoadBuffering(
        #[serde(serialize_with = "serialize_retained_warning")] super::RetainedLoadBufferingWarning,
    ),
}

/// The same warning format with owned decoded transition identities.
pub type RecordedWarning = RecordedWarningView<TransitionIdentity<'static>>;

#[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
fn serialize_retained_warning<S: serde::Serializer>(
    warning: &super::RetainedLoadBufferingWarning,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    let (load, store) = warning.pair();
    RecordedWarningView::LoadBufferingShape {
        load: TransitionIdentity::borrowed(load),
        store: TransitionIdentity::borrowed(store),
    }
    .serialize(serializer)
}

impl<'a> RecordedWarningView<TransitionIdentity<'a>> {
    /// Whether this warning names the original load-buffering producer.
    #[implements("FR-226-AC-6")]
    pub fn is_load_buffering(&self) -> bool {
        matches!(
            self,
            Self::LoadBufferingShape { .. } | Self::RetainedLoadBuffering(_)
        )
    }

    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    fn load_pair(
        &self,
    ) -> Option<(
        &filament_semantic_value::model_transition::ModelTransition,
        &filament_semantic_value::model_transition::ModelTransition,
    )> {
        match self {
            Self::LoadBufferingShape { load, store } => Some((load.model(), store.model())),
            Self::RetainedLoadBuffering(source) => Some(source.pair()),
            Self::StrongFairnessWouldExclude(_) | Self::CrossCheckAbsent { .. } => None,
        }
    }

    /// Compare retained load identities under the originating output owner.
    /// The old StrongFairness and absent-cross-check comparisons are preserved;
    /// they do not acquire a new global funding claim (QSL-3899 scope ruling).
    ///
    /// # Errors
    /// Returns the actual cumulative work denial before comparing source bytes.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-87")]
    pub fn equal_using(
        &self,
        other: &Self,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<bool, fsl_foundation::budget::OutputAdmissionFailure> {
        match (self.load_pair(), other.load_pair()) {
            (Some((left_load, left_store)), Some((right_load, right_store))) => Ok(
                super::warning_retention::transitions_equal(left_load, right_load, owner)?
                    && super::warning_retention::transitions_equal(left_store, right_store, owner)?,
            ),
            (Some(_), None) | (None, Some(_)) => {
                owner.admit_work(1)?;
                Ok(false)
            }
            (None, None) => Ok(match (self, other) {
                (
                    Self::StrongFairnessWouldExclude(left),
                    Self::StrongFairnessWouldExclude(right),
                ) => left == right,
                (Self::CrossCheckAbsent { tool: left }, Self::CrossCheckAbsent { tool: right }) => {
                    left == right
                }
                _ => false,
            }),
        }
    }

    /// Retained warning storage and payload bytes, without writing an encoding.
    #[implements("FR-069-AC-4", "FR-226-AC-6")]
    pub(super) fn measured_bytes(&self) -> u128 {
        let fixed = u128::try_from(std::mem::size_of::<Self>()).unwrap_or(u128::MAX);
        match self {
            Self::StrongFairnessWouldExclude(hint) => {
                let operation = hint.suggested.operation();
                let declaring_type = operation.declaring_type();
                let constraint = declaring_type.owner_chain().iter().fold(
                    u128::try_from(operation.name().len()).unwrap_or(u128::MAX),
                    |bytes, key| {
                        bytes.saturating_add(
                            u128::try_from(std::mem::size_of::<
                                filament_exact::OriginalDeclarationKey,
                            >())
                            .unwrap_or(u128::MAX)
                            .saturating_add(
                                u128::try_from(key.package().len()).unwrap_or(u128::MAX),
                            )
                            .saturating_add(u128::try_from(key.node().len()).unwrap_or(u128::MAX)),
                        )
                    },
                );
                let identity = hint
                    .identity
                    .as_ref()
                    .map(crate::shared_wire::TransitionIdentity::borrowed);
                fixed
                    .saturating_add(constraint)
                    .saturating_add(identity.as_ref().map_or(
                        0,
                        crate::shared_wire::TransitionIdentity::retained_payload_bytes,
                    ))
            }
            Self::LoadBufferingShape { load, store } => fixed
                .saturating_add(load.retained_payload_bytes())
                .saturating_add(store.retained_payload_bytes()),
            Self::RetainedLoadBuffering(source) => {
                let (load, store) = source.pair();
                fixed
                    .saturating_add(TransitionIdentity::borrowed(load).retained_payload_bytes())
                    .saturating_add(TransitionIdentity::borrowed(store).retained_payload_bytes())
            }
            Self::CrossCheckAbsent { tool } => {
                fixed.saturating_add(u128::try_from(tool.len()).unwrap_or(u128::MAX))
            }
        }
    }
}

impl<A> super::TerminalStorage<A> {
    /// The warning of a record settled with no cross-check.
    #[implements("FR-290-AC-16")]
    pub fn cross_check_warning(&self) -> Option<RecordedWarning> {
        match &self.cross_check {
            Some(CrossCheckRun::Absent { tool }) => {
                Some(RecordedWarning::CrossCheckAbsent { tool: tool.clone() })
            }
            Some(CrossCheckRun::Ran(_)) | None => None,
        }
    }
}
