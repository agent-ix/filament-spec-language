// SPDX-License-Identifier: AGPL-3.0-or-later
//! Metadata-only progress admission for carried monitors.

use std::collections::BTreeSet;
use std::fmt::Write as _;

use filament_semantic_value::catalog::InternalFault;
use serde::{Deserialize, Serialize};

use super::{canonical_order, AdmittedPosition, ClauseRefusal, ClauseState, ClauseTraceKind, Seen};
use crate::spine::clause::temporal::{
    progress_refusal, sample_fingerprint_with_fallible, SampleFingerprintFailure,
};
use crate::spine::clause::ClauseDisposition;
use fsl_eval::temporal::ProgressLedger;
use fsl_replay_base::transactions::JournalPushError;
use fsl_replay_base::transactions::VecJournal;
use fsl_replay_spine::spine::progress::{LedgerBinding, ObservedPosition, ProgressAssertion};
use fsl_replay_spine::spine::trace_input::{indexed_sample, TimestampedOrderKey};
use fsl_replay_spine::spine::SAMPLE_AUTHORITY;
use fsl_replay_spine::spine::{NativeConstructionFailure, TemporalTraceRefusal};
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

fn journal_clause_refusal(error: fsl_replay_base::transactions::JournalError) -> ClauseRefusal {
    match error {
        fsl_replay_base::transactions::JournalError::Allocation {
            requested_bytes, ..
        } => ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested: requested_bytes,
            location: None,
        }),
        fsl_replay_base::transactions::JournalError::InvalidRange => {
            super::refusal::fault("progress-transaction-range-is-valid")
        }
    }
}

fn copy_string(value: &str) -> Result<String, ClauseRefusal> {
    let mut copy = String::new();
    copy.try_reserve_exact(value.len()).map_err(|_| {
        ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested: value.len(),
            location: None,
        })
    })?;
    copy.push_str(value);
    Ok(copy)
}

fn copy_positions(values: &[u64]) -> Result<Vec<u64>, ClauseRefusal> {
    let mut copy = Vec::new();
    let requested = values.len().saturating_mul(std::mem::size_of::<u64>());
    copy.try_reserve_exact(values.len()).map_err(|_| {
        ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested,
            location: None,
        })
    })?;
    copy.extend_from_slice(values);
    Ok(copy)
}

fn copy_reference(reference: &DocumentRef) -> Result<DocumentRef, ClauseRefusal> {
    Ok(DocumentRef {
        authority: copy_string(&reference.authority)?,
        identity: copy_string(&reference.identity)?,
    })
}

fn copy_order_key(key: &TimestampedOrderKey) -> Result<TimestampedOrderKey, ClauseRefusal> {
    Ok(TimestampedOrderKey {
        authority: copy_string(&key.authority)?,
        key: key.key,
    })
}

fn decimal_digits(mut value: u64) -> usize {
    let mut digits = 1;
    while value >= 10 {
        value /= 10;
        digits += 1;
    }
    digits
}

fn copy_sample_index(index: u64, fingerprint: &str) -> Result<DocumentRef, ClauseRefusal> {
    let mut identity = String::new();
    let requested = decimal_digits(index)
        .saturating_add(1)
        .saturating_add(fingerprint.len());
    identity.try_reserve_exact(requested).map_err(|_| {
        ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
            requested,
            location: None,
        })
    })?;
    write!(&mut identity, "{index}#{fingerprint}")
        .map_err(|_| super::refusal::fault("sample-index-writes-to-reserved-string"))?;
    Ok(DocumentRef {
        authority: copy_string(SAMPLE_AUTHORITY)?,
        identity,
    })
}

fn document_identity(
    reference: &DocumentRef,
    canonical_sample_index: Option<u64>,
) -> Result<String, Box<ClauseDisposition>> {
    let index = if reference.authority == SAMPLE_AUTHORITY {
        indexed_sample(reference)
            .map(|(index, _)| index)
            .or(canonical_sample_index)
    } else {
        None
    };
    let identity_len = index.map_or(reference.identity.len(), decimal_digits);
    let authority_len = reference.authority.len();
    let requested = decimal_digits(u64::try_from(authority_len).unwrap_or(u64::MAX))
        .saturating_add(1)
        .saturating_add(authority_len)
        .saturating_add(decimal_digits(
            u64::try_from(identity_len).unwrap_or(u64::MAX),
        ))
        .saturating_add(1)
        .saturating_add(identity_len);
    let mut identity = String::new();
    identity
        .try_reserve_exact(requested)
        .map_err(|_| allocation_failure(requested))?;
    write!(&mut identity, "{authority_len}:").map_err(|_| allocation_failure(requested))?;
    identity.push_str(&reference.authority);
    write!(&mut identity, "{identity_len}:").map_err(|_| allocation_failure(requested))?;
    if let Some(index) = index {
        write!(&mut identity, "{index}").map_err(|_| allocation_failure(requested))?;
    } else {
        identity.push_str(&reference.identity);
    }
    Ok(identity)
}

fn copy_string_for_admit(value: &str) -> Result<String, Box<ClauseDisposition>> {
    let mut copy = String::new();
    copy.try_reserve_exact(value.len())
        .map_err(|_| allocation_failure(value.len()))?;
    copy.push_str(value);
    Ok(copy)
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

fn same_wire_position(left: &Seen, right: &Seen) -> bool {
    left.reference == right.reference
        && left.stamp == right.stamp
        && left.order_key == right.order_key
        && left.absent == right.absent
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
    pub fn restore(&mut self, mut mark: ClauseProgressMark) {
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
            let Some(saved_fixed) = self.positions.get(..fixed) else {
                return Err(mismatch());
            };
            let Some(decided_fixed) = decided.positions.get(..fixed) else {
                return Err(mismatch());
            };
            if self.fixed != fixed
                || !saved_fixed
                    .iter()
                    .zip(decided_fixed)
                    .all(|(saved, decided)| same_wire_position(saved, decided))
            {
                return Err(mismatch());
            }
            let mut pending = self.positions.clone();
            let mut covered = entry
                .map(|entry| entry.covered().collect::<Vec<_>>())
                .unwrap_or_default();
            for position in &decided.positions {
                if let Some(index) = pending
                    .iter()
                    .position(|held| same_wire_position(held, position))
                {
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
                            sample_fingerprint_with_fallible(
                                &position.reference.identity,
                                &position.absent,
                            )
                            .map_err(|failure| match failure {
                                SampleFingerprintFailure::Allocation(requested) => {
                                    ClauseRefusal::NativeConstruction(
                                        NativeConstructionFailure::Allocation {
                                            requested,
                                            location: None,
                                        },
                                    )
                                }
                                SampleFingerprintFailure::Fault(fault) => {
                                    ClauseRefusal::Fault(fault)
                                }
                            })?,
                        ),
                    }
                } else {
                    None
                };
                let identity =
                    document_identity(&position.reference, None).map_err(|_| mismatch())?;
                let found = covered
                    .iter()
                    .position(|held| {
                        held.stamp == position.stamp
                            && held.stamp <= entry.watermark()
                            && held.fingerprint == fingerprint
                            && (fingerprint.is_some() || held.identity == identity)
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
            let identity = document_identity(&position.reference, None).map_err(|_| mismatch())?;
            let fingerprint = indexed_sample(&position.reference)
                .and_then(|(_, fingerprint)| fingerprint.map(str::to_owned));
            if indexed_sample(&position.reference).is_some_and(|(index, _)| {
                index
                    != self
                        .first
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX))
            }) || !entry.covered().any(|held| {
                held.stamp == position.stamp
                    && held.identity == identity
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
        let slot = u64::try_from(self.positions.len()).unwrap_or(u64::MAX);
        mark.positions
            .push_with(&mut self.positions, || {
                let mut absent = copy_positions(&position.absent)?;
                absent.sort_unstable();
                absent.dedup();
                let fingerprint = indexed_sample(&position.reference)
                    .and_then(|(_, fingerprint)| fingerprint)
                    .map(super::fallible_clone_text)
                    .transpose()?;
                Ok(Seen {
                    slot,
                    fingerprint,
                    reference: copy_reference(&position.reference)?,
                    stamp: position.stamp,
                    order_key: position
                        .order_key
                        .as_ref()
                        .map(copy_order_key)
                        .transpose()?,
                    absent,
                })
            })
            .map_err(|error| match error {
                JournalPushError::Reservation(error) => journal_clause_refusal(error),
                JournalPushError::Payload(refusal) => refusal,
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
        let slot = u64::try_from(self.positions.len()).unwrap_or(u64::MAX);
        mark.positions
            .push_with(&mut self.positions, || {
                let fingerprint = sample_fingerprint_with_fallible(
                    &position.reference.identity,
                    &position.absent,
                )
                .map_err(|failure| match failure {
                    SampleFingerprintFailure::Allocation(requested) => {
                        ClauseRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
                            requested,
                            location: None,
                        })
                    }
                    SampleFingerprintFailure::Fault(fault) => ClauseRefusal::Fault(fault),
                })?;
                Ok(Seen {
                    slot,
                    fingerprint: Some(super::fallible_clone_text(&fingerprint)?),
                    reference: copy_sample_index(position.stamp, &fingerprint)?,
                    stamp: position.stamp,
                    order_key: None,
                    absent: copy_positions(&position.absent)?,
                })
            })
            .map_err(|error| match error {
                JournalPushError::Reservation(error) => journal_clause_refusal(error),
                JournalPushError::Payload(refusal) => refusal,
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
        let mut order_keys = Vec::new();
        order_keys.try_reserve_exact(order.len()).map_err(|_| {
            allocation_failure(
                order
                    .len()
                    .saturating_mul(std::mem::size_of::<Option<fsl_eval::temporal::OrderKey>>()),
            )
        })?;
        for (offset, index) in order.iter().copied().enumerate() {
            let position = &self.positions[index];
            let canonical_sample_index = if position.reference.authority == SAMPLE_AUTHORITY
                && indexed_sample(&position.reference).is_none()
            {
                Some(
                    self.first
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX)),
                )
            } else {
                None
            };
            let fingerprint = if canonical_sample_index.is_some() {
                Some(
                    sample_fingerprint_with_fallible(
                        &position.reference.identity,
                        &position.absent,
                    )
                    .map_err(|failure| match failure {
                        SampleFingerprintFailure::Allocation(requested) => {
                            allocation_failure(requested)
                        }
                        SampleFingerprintFailure::Fault(fault) => {
                            Box::new(ClauseDisposition::EvaluateFault(fault))
                        }
                    })?,
                )
            } else {
                indexed_sample(&position.reference)
                    .and_then(|(_, fingerprint)| fingerprint)
                    .map(copy_string_for_admit)
                    .transpose()?
            };
            observed.push(ObservedPosition {
                identity: document_identity(&position.reference, canonical_sample_index)?,
                stamp: position.stamp,
                fingerprint,
            });
            order_keys.push(
                position
                    .order_key
                    .as_ref()
                    .map(|key| {
                        Ok::<_, Box<ClauseDisposition>>(fsl_eval::temporal::OrderKey {
                            authority: copy_string_for_admit(&key.authority)?,
                            key: key.key,
                        })
                    })
                    .transpose()?,
            );
        }
        let updated = ledger
            .admit_monitor_window(
                binding,
                assertion,
                self.first,
                &observed,
                |offset| order_keys.get_mut(offset).and_then(Option::take),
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
                .permute_then_remove(&mut self.positions, self.fixed..end, &order, 0..covered)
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
                .enumerate()
                .map(|(offset, p)| {
                    let reference = DocumentRef {
                        authority: p.authority,
                        identity: p.identity,
                    };
                    let fingerprint = indexed_sample(&reference)
                        .and_then(|(_, fingerprint)| fingerprint.map(str::to_owned));
                    Seen {
                        slot: wire
                            .first
                            .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX)),
                        fingerprint,
                        reference,
                        stamp: p.stamp,
                        order_key: p.order.map(|o| TimestampedOrderKey {
                            authority: o.authority,
                            key: o.key,
                        }),
                        absent: p.absent,
                    }
                })
                .collect(),
        })
    }
}
