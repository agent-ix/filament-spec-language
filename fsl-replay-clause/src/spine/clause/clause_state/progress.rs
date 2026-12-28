// SPDX-License-Identifier: AGPL-3.0-or-later
//! Metadata-only progress admission for carried monitors.

use std::collections::BTreeSet;

use filament_semantic_value::catalog::InternalFault;
use serde::{Deserialize, Serialize};

use super::{
    canonical_order, AdmittedPosition, ClauseRefusal, ClauseState, ClauseTraceKind, Seen,
};
use crate::spine::clause::temporal::{progress_refusal, sample_fingerprint_with};
use crate::spine::clause::ClauseDisposition;
use fsl_eval::temporal::ProgressLedger;
use fsl_replay_base::transactions::VecJournal;
use fsl_replay_spine::spine::progress::{LedgerBinding, ObservedPosition, ProgressAssertion};
use fsl_replay_spine::spine::{NativeConstructionFailure, TemporalTraceRefusal};
use fsl_replay_spine::spine::trace_input::{
    document_identity, indexed_sample, sample_index, TimestampedOrderKey,
};
use fsl_replay_spine::spine::SAMPLE_AUTHORITY;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

fn allocation_failure(requested: usize) -> Box<ClauseDisposition> {
    Box::new(ClauseDisposition::TemporalRefusal(
        TemporalTraceRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested,
            location: None,
        }),
    ))
}

fn journal_failure(error: fsl_replay_base::transactions::JournalError) -> Box<ClauseDisposition> {
    match error {
        fsl_replay_base::transactions::JournalError::Allocation {
            requested_bytes, ..
        } => allocation_failure(requested_bytes),
        fsl_replay_base::transactions::JournalError::InvalidRange => {
            Box::new(ClauseDisposition::EvaluateFault(InternalFault::new(
                "clause-state",
                "progress-transaction-range-is-valid",
            )))
        }
    }
}

/// Position metadata retained solely for real progress assertions after
/// settlement. No atom, aggregate or clause evaluator runs through this type.
#[derive(Clone)]
pub struct ClauseProgress {
    timestamped: bool,
    first: u64,
    fixed: usize,
    positions: Vec<Seen>,
}

/// The progress scalars and vector undo spans needed to restore one monitor
/// call that later refused or was cancelled.
pub struct ClauseProgressMark {
    first: u64,
    fixed: usize,
    positions: VecJournal<Seen>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Wire {
    format: String,
    timestamped: bool,
    first: u64,
    fixed: usize,
    positions: Vec<PositionWire>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct PositionWire {
    authority: String,
    identity: String,
    stamp: u64,
    order: Option<OrderWire>,
    absent: Vec<u64>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OrderWire {
    authority: String,
    key: i64,
}

impl ClauseProgress {
    /// Record the current state so a later failed monitor call can restore it.
    #[implements("FR-643-AC-29")]
    pub fn mark(&self) -> ClauseProgressMark {
        ClauseProgressMark {
            first: self.first,
            fixed: self.fixed,
            positions: VecJournal::new(&self.positions),
        }
    }

    /// Restore the state recorded by [`Self::mark`].
    #[implements("FR-643-AC-29")]
    pub fn restore(&mut self, mark: ClauseProgressMark) {
        self.first = mark.first;
        self.fixed = mark.fixed;
        mark.positions.rollback(&mut self.positions);
    }

    pub(super) fn new(state: &ClauseState<'_>) -> Self {
        let covered = state.progress.map_or(0, |progress| {
            state
                .seen
                .iter()
                .take_while(|position| position.stamp <= progress.watermark)
                .count()
        });
        Self {
            timestamped: state.open.kind == ClauseTraceKind::Timestamped,
            first: state
                .identity_base
                .saturating_add(u64::try_from(covered).unwrap_or(u64::MAX)),
            fixed: state
                .evaluated
                .map_or(0, |(seen, _)| seen.saturating_sub(covered)),
            positions: state.seen[covered..].to_vec(),
        }
    }

    /// The identities retained pending the next real assertion.
    pub fn retained(&self) -> u64 {
        u64::try_from(self.positions.len()).unwrap_or(u64::MAX)
    }

    /// Check that a checkpoint drops only positions the real ledger covers,
    /// and preserves the metadata of the state that decided the clause.
    ///
    /// # Errors
    /// `StateMismatch` for an invented covered prefix or sorting boundary.
    #[ix_trace_rs::string_edge]
    pub fn validate_checkpoint(
        &self,
        decided: Option<&Self>,
        ledger: Option<&ProgressLedger>,
        opening: Option<&ProgressLedger>,
        binding: &LedgerBinding,
    ) -> Result<(), ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        let entry = ledger.and_then(|ledger| ledger.entry(binding));
        let opening_watermark = opening
            .and_then(|ledger| ledger.entry(binding))
            .map(|entry| entry.watermark());
        let covered_count = entry.map_or(0, |entry| {
            if let Some(boundary) = entry.monitor_boundary() {
                return entry
                    .monitor_positions()
                    .filter(|(position, _)| position.stamp <= entry.watermark())
                    .map(|(_, ordinal)| ordinal.saturating_add(1))
                    .max()
                    .unwrap_or(boundary.first_position)
                    .max(boundary.first_position);
            }
            u64::try_from(
                entry
                    .covered()
                    .filter(|position| {
                        position.stamp <= entry.watermark()
                            && opening_watermark.is_none_or(|watermark| position.stamp > watermark)
                    })
                    // FR-502 retains historical rows from partial assertions.
                    // Reordered sample indices may therefore occur at several
                    // stamps; they remain one logical position of the prefix.
                    // Snapshot identities keep their distinct stamps.
                    .map(|position| {
                        let stamp = position.fingerprint.is_none().then_some(position.stamp);
                        (position.identity.clone(), stamp)
                    })
                    .collect::<BTreeSet<_>>()
                    .len(),
            )
            .unwrap_or(u64::MAX)
        });
        if self.first != 0 && self.first != covered_count {
            return Err(mismatch());
        }
        if let Some(decided) = decided {
            let fixed = if self.first == 0 { decided.fixed } else { 0 };
            if self.fixed != fixed || self.positions.get(..fixed) != decided.positions.get(..fixed)
            {
                return Err(mismatch());
            }
            let mut pending = self.positions.clone();
            let mut covered = entry
                .map(|entry| entry.covered().collect::<Vec<_>>())
                .unwrap_or_default();
            for position in &decided.positions {
                if let Some(index) = pending.iter().position(|held| held == position) {
                    pending.remove(index);
                    continue;
                }
                let Some(entry) = entry.filter(|entry| position.stamp <= entry.watermark()) else {
                    return Err(mismatch());
                };
                if entry
                    .monitor_boundary()
                    .is_some_and(|boundary| position.stamp <= boundary.expired_through)
                    && !entry.covered().any(|held| held.stamp == position.stamp)
                {
                    continue;
                }
                let fingerprint = if position.reference.authority == SAMPLE_AUTHORITY {
                    match indexed_sample(&position.reference) {
                        Some((_, fingerprint)) => fingerprint.map(str::to_owned),
                        None => Some(
                            sample_fingerprint_with(&position.reference.identity, &position.absent)
                                .map_err(ClauseRefusal::Fault)?,
                        ),
                    }
                } else {
                    None
                };
                let found = covered
                    .iter()
                    .position(|held| {
                        held.stamp == position.stamp
                            && held.stamp <= entry.watermark()
                            && held.fingerprint == fingerprint
                            && (fingerprint.is_some()
                                || held.identity == document_identity(&position.reference))
                    })
                    .ok_or_else(mismatch)?;
                covered.remove(found);
            }
        }
        for (offset, position) in self.positions.iter().take(self.fixed).enumerate() {
            let entry = entry.ok_or_else(mismatch)?;
            if position.stamp > entry.watermark() {
                return Err(mismatch());
            }
            let fingerprint = indexed_sample(&position.reference)
                .and_then(|(_, fingerprint)| fingerprint.map(str::to_owned));
            if indexed_sample(&position.reference).is_some_and(|(index, _)| {
                index
                    != self
                        .first
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX))
            }) || !entry.covered().any(|held| {
                held.stamp == position.stamp
                    && held.identity == document_identity(&position.reference)
                    && held.fingerprint == fingerprint
            }) {
                return Err(mismatch());
            }
        }
        Ok(())
    }

    /// Append an already admitted observation, without reading its value.
    #[implements("FR-643-AC-29")]
    pub fn observe(
        &mut self,
        position: &AdmittedPosition<'_>,
        mark: &mut ClauseProgressMark,
    ) -> Result<(), ClauseRefusal> {
        let mut absent = position.absent.clone();
        absent.sort_unstable();
        absent.dedup();
        mark.positions
            .push(
                &mut self.positions,
                Seen {
                    reference: position.reference.clone(),
                    stamp: position.stamp,
                    order_key: position.order_key.clone(),
                    absent,
                },
            )
            .map_err(|error| match error {
                fsl_replay_base::transactions::JournalError::Allocation {
                    requested_bytes, ..
                } => ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
                    requested: requested_bytes,
                    location: None,
                }),
                fsl_replay_base::transactions::JournalError::InvalidRange => {
                    super::refusal::fault("progress-transaction-range-is-valid")
                }
            })
    }

    /// Retain an indexed record observation for a later real progress
    /// assertion without keeping its sample text.
    #[implements("FR-643-AC-25", "FR-643-AC-29")]
    pub fn observe_record_position(
        &mut self,
        position: &AdmittedPosition<'_>,
        mark: &mut ClauseProgressMark,
    ) -> Result<(), ClauseRefusal> {
        let fingerprint = sample_fingerprint_with(&position.reference.identity, &position.absent)
            .map_err(ClauseRefusal::Fault)?;
        mark.positions
            .push(
                &mut self.positions,
                Seen {
                    reference: sample_index(position.stamp, Some(&fingerprint)),
                    stamp: position.stamp,
                    order_key: None,
                    absent: position.absent.clone(),
                },
            )
            .map_err(|error| match error {
                fsl_replay_base::transactions::JournalError::Allocation {
                    requested_bytes, ..
                } => ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
                    requested: requested_bytes,
                    location: None,
                }),
                fsl_replay_base::transactions::JournalError::InvalidRange => {
                    super::refusal::fault("progress-transaction-range-is-valid")
                }
            })
    }

    /// Validate a real assertion using FR-502's existing admission, retaining
    /// canonical metadata only for positions still beyond its watermark.
    ///
    /// # Errors
    /// The native progress contradiction, capacity limit, fingerprint fault,
    /// or the original typed allocation failure. Neither this tracker nor the
    /// input ledger changes on refusal.
    #[implements("FR-643-AC-29")]
    #[ix_trace_rs::string_edge]
    pub fn admit(
        &mut self,
        ledger: &ProgressLedger,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        (retained_identities, covered_positions): (u64, u64),
        mark: &mut ClauseProgressMark,
    ) -> Result<ProgressLedger, Box<ClauseDisposition>> {
        let mut order = Vec::new();
        order.try_reserve_exact(self.positions.len()).map_err(|_| {
            allocation_failure(
                self.positions
                    .len()
                    .saturating_mul(std::mem::size_of::<usize>()),
            )
        })?;
        order.extend(0..self.positions.len());
        if self.timestamped {
            order[self.fixed..].sort_unstable_by(|left, right| {
                canonical_order(&self.positions[*left], &self.positions[*right])
                    .then_with(|| left.cmp(right))
            });
        }
        let mut observed = Vec::new();
        observed.try_reserve_exact(order.len()).map_err(|_| {
            allocation_failure(
                order
                    .len()
                    .saturating_mul(std::mem::size_of::<ObservedPosition>()),
            )
        })?;
        for (offset, index) in order.iter().copied().enumerate() {
            let position = &self.positions[index];
            let reference = if position.reference.authority == SAMPLE_AUTHORITY
                && indexed_sample(&position.reference).is_none()
            {
                let fingerprint =
                    sample_fingerprint_with(&position.reference.identity, &position.absent)
                        .map_err(|fault| Box::new(ClauseDisposition::EvaluateFault(fault)))?;
                let index = self
                    .first
                    .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                sample_index(index, Some(&fingerprint))
            } else {
                position.reference.clone()
            };
            observed.push(ObservedPosition {
                identity: document_identity(&reference),
                stamp: position.stamp,
                fingerprint: indexed_sample(&reference)
                    .and_then(|(_, fingerprint)| fingerprint.map(str::to_owned)),
            });
        }
        let updated = ledger
            .admit_monitor_window(
                binding,
                assertion,
                self.first,
                &observed,
                |offset| {
                    order
                        .get(offset)
                        .and_then(|index| self.positions.get(*index))?
                        .order_key
                        .as_ref()
                        .map(|key| fsl_eval::temporal::OrderKey {
                            authority: key.authority.clone(),
                            key: key.key,
                        })
                },
                (retained_identities, covered_positions),
            )
            .map_err(progress_refusal)?;
        let covered = order
            .iter()
            .take_while(|index| self.positions[**index].stamp <= assertion.watermark)
            .count();
        if self.timestamped {
            let end = self.positions.len();
            mark.positions
                .permute_then_remove(
                    &mut self.positions,
                    self.fixed..end,
                    &order,
                    0..covered,
                )
                .map_err(journal_failure)?;
        } else {
            mark.positions
                .remove(&mut self.positions, 0..covered)
                .map_err(journal_failure)?;
        }
        self.first = self
            .first
            .saturating_add(u64::try_from(covered).unwrap_or(u64::MAX));
        self.fixed = 0;
        Ok(updated)
    }

    /// Serialize the metadata independently of the frozen deciding state.
    ///
    /// # Errors
    /// An internal fault if the typed metadata cannot be serialized.
    pub fn to_bytes(&self) -> Result<Vec<u8>, ClauseRefusal> {
        let wire = Wire {
            format: fsl_foundation::wire_format::WireFormat::ClauseProgress
                .as_str()
                .to_owned(),
            timestamped: self.timestamped,
            first: self.first,
            fixed: self.fixed,
            positions: self
                .positions
                .iter()
                .map(|p| PositionWire {
                    authority: p.reference.authority.clone(),
                    identity: p.reference.identity.clone(),
                    stamp: p.stamp,
                    order: p.order_key.as_ref().map(|o| OrderWire {
                        authority: o.authority.clone(),
                        key: o.key,
                    }),
                    absent: p.absent.clone(),
                })
                .collect(),
        };
        serde_json::to_vec(&wire).map_err(|_| super::refusal::fault("progress-state-serializes"))
    }

    /// Read the closed metadata checkpoint, subject to its identity capacity.
    ///
    /// # Errors
    /// `StateMismatch` for malformed, oversized or inconsistent metadata.
    #[ix_trace_rs::string_edge]
    pub fn from_bytes(
        bytes: &[u8],
        kind: ClauseTraceKind,
        seen: u64,
        capacity: u64,
    ) -> Result<Self, ClauseRefusal> {
        let wire: Wire = serde_json::from_slice(bytes).map_err(|_| ClauseRefusal::StateMismatch)?;
        if wire.format != fsl_foundation::wire_format::WireFormat::ClauseProgress.as_str()
            || wire.timestamped != (kind == ClauseTraceKind::Timestamped)
            || wire
                .first
                .checked_add(u64::try_from(wire.positions.len()).unwrap_or(u64::MAX))
                != Some(seen)
            || wire.fixed > wire.positions.len()
            || u64::try_from(wire.positions.len()).unwrap_or(u64::MAX) > capacity
            || wire
                .positions
                .iter()
                .any(|p| p.absent.windows(2).any(|pair| pair[0] >= pair[1]))
        {
            return Err(ClauseRefusal::StateMismatch);
        }
        Ok(Self {
            timestamped: wire.timestamped,
            first: wire.first,
            fixed: wire.fixed,
            positions: wire
                .positions
                .into_iter()
                .map(|p| Seen {
                    reference: DocumentRef {
                        authority: p.authority,
                        identity: p.identity,
                    },
                    stamp: p.stamp,
                    order_key: p.order.map(|o| TimestampedOrderKey {
                        authority: o.authority,
                        key: o.key,
                    }),
                    absent: p.absent,
                })
                .collect(),
        })
    }
}
