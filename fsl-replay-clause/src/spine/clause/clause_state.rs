// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820: a temporal clause advanced one position at a time from carried
//! evaluation state.
//!
//! A [`ClauseState`] reads each admitted record sample once, when it arrives,
//! into its letter (`fsl_eval::temporal::LetterTape`): the value of every
//! atom of the clause there, a window aggregate's included, which reads the
//! samples of its window while they are still held. Every later evaluation
//! is FR-330's own run over the letters, so each report is the batch report
//! over the prefix by construction, and the state holds a sample by value
//! only while a window aggregate of the newest position reads it or where a
//! reading did not reduce to a letter. Each position's identity is kept for
//! the counterexample the clause may still report.
//!
//! A `Progressed` or `Timestamped` trace's finite-window evaluation (FR-501),
//! and FR-504's open-scope reading behind `decided`, are carried between
//! steps (`CarriedWindow`): each evaluation reads only the positions an open
//! activation can still read. A `Timestamped` trace's letters take their
//! canonical order once progress covers them.
//!
//! Snapshot positions are admitted once and read into letters as well
//! (`snapshot`): the state keeps a snapshot's bytes only where a decisive
//! record can still read it, counted in [`ClauseState::retained`].

mod progress;
mod refusal;
mod snapshot;

pub use progress::{ClauseProgress, ClauseProgressMark};
pub use refusal::ClauseRefusal;

use std::cell::{Cell, OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::sync::Arc;

use filament_checked::model::temporal::AggregateWindow;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::{Activation, BinaryTemporal, FormulaNode, UnaryTemporal};
use filament_exact::{Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    push_sample, read_sample_letter, read_sample_stop, CarriedWindow, ClauseStream,
    InsufficientData, LetterTape, ObservedRun, TapeEntry, TapeLetter, TapeReading, TemporalOutcome,
    TemporalOutcomeView,
};
use fsl_foundation::serde_object::Object;
use fsl_foundation::source::Source;
use fsl_package_base::number::ExactRational;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_record_sample, DocumentProvision, DocumentRef, ObservationLimits,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value as Json};

use super::package_authentication::PackageAuthentication;
use super::temporal::{
    clause_trace_binding, run_package_temporal_over, streamed_sample_report, AdmissionMark,
    CarriedAdmission, PackageTemporalRequest, TapeInput, TemporalBounds,
};
use super::temporal::{
    run_package_temporal_with_readers, run_package_temporal_with_timestamped_view,
    with_subject_counterexample_from, ValueActivations, ValueReaders,
};
use super::trace_subject::{
    decisive_reach, push_subject_sample, read_subject_letter, reread_subject_stop, subject_report,
    SubjectSamples,
};
use super::{
    ClauseDisposition, ClauseRunReport, ClauseRunUsage, ConsequentSourceEvents, TemporalVerdict,
};
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_eval::temporal::ProgressLedger;
use fsl_replay_spine::spine::progress::{
    ProgressAssertion, ProgressClosure, ProgressCompleteness, ProgressLowerBoundary,
};
use fsl_replay_spine::spine::trace_input::{
    indexed_sample, sample_index, sample_position, LateInputs, OverObject, TimedObservation,
    TimestampedCover, TimestampedMissingValuation, TimestampedObservation,
    TimestampedObservationRef, TimestampedObservationSource, TimestampedObservationSourceRef,
    TimestampedOrderKey, TimestampedReadView, TimestampedWindow, TraceInput,
};

/// The format member of [`ClauseState::to_bytes`].
pub const CLAUSE_STATE_FORMAT: &str = fsl_foundation::wire_format::WireFormat::ClauseState.as_str();

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct TimedCheckpoint<Stamps> {
    stamps: Stamps,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    origin: Option<ExactRational>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    searching: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    primary: Option<TimedPrimary>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    cursor: Option<usize>,
    #[serde(deserialize_with = "Option::deserialize")]
    through: Option<ExactRational>,
    /// The activations still open of a clause read for later breaches (FR-643
    /// "Later breaches"); `null` for any other.
    #[serde(deserialize_with = "Option::deserialize")]
    open: Option<Vec<usize>>,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum TimedPrimary {
    False {
        at: u64,
    },
    Undefined {
        at: u64,
        #[serde(skip_serializing_if = "Option::is_none")]
        activation: Option<u64>,
        #[serde(skip_serializing_if = "Option::is_none")]
        atom: Option<usize>,
    },
}

/// The kind of trace a carried clause state reads (FR-641).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseTraceKind {
    /// A finite trace or prefix.
    Finite,
    /// A finite event-position or fixed-sample trace with progress.
    Progressed,
    /// A timestamped-event trace with progress.
    Timestamped,
    /// A pointwise timed trace with exact rational stamps (FR-642).
    Timed,
}

impl ClauseTraceKind {
    fn carries_progress(self) -> bool {
        matches!(self, Self::Progressed | Self::Timestamped)
    }
}

/// The limits each evaluation of a carried clause state runs under.
#[derive(Clone, Copy, Debug)]
pub struct CarriedClauseLimits {
    /// The limits admission re-normalizes the domain packages under.
    pub model: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// FR-106's observation limits.
    pub observation: ObservationLimits,
    /// FR-194's window limit.
    pub max_window_values: u64,
    /// FR-255 `progress.covered_positions`: the most positions the ledger
    /// covers, each record sample's content fingerprint with it (FR-993).
    pub covered_positions: u64,
}

/// FR-820's opening request: the members FR-641 gives the trace kind, as the
/// batch request (FR-330) carries them, and what each run reads.
#[derive(Clone)]
pub struct ClauseOpen<'a> {
    /// The trace kind.
    pub kind: ClauseTraceKind,
    /// Whether the first position is an authoritative origin.
    pub lower_boundary: ProgressLowerBoundary,
    /// The binding asserted by a clock-bearing trace.
    pub binding: Option<TraceBinding>,
    /// How a `Timestamped` trace's stamps cover time.
    pub cover: Option<TimestampedCover>,
    /// The progress ledger the trace starts from (FR-502).
    pub ledger: Option<ProgressLedger>,
    /// The sources the package was checked from.
    pub sources: &'a [Source],
    /// What a clock-bearing trace is authenticated against; `None` reads it
    /// unauthenticated, as a `Finite` trace needs no binding.
    pub authentication: Option<Arc<PackageAuthentication>>,
    /// FR-056's package input.
    pub packages: &'a ModelPackageInput,
    /// The object a model-subject clause's `over` parameter names.
    pub over: Option<OverObject>,
    /// The limits of each run.
    pub limits: CarriedClauseLimits,
}

/// One position the caller admitted once (FR-106, FR-641).
#[derive(Debug)]
pub struct AdmittedPosition<'p> {
    /// The position's identity.
    pub reference: DocumentRef,
    /// Its stamp: the tick of a `Timestamped` trace, else its index.
    pub stamp: u64,
    /// Its order key, for a `Timestamped` trace.
    pub order_key: Option<TimestampedOrderKey>,
    /// The admitted value.
    pub value: AdmittedValue<'p>,
    /// The atom nodes of the clause the observation holds no valuation of
    /// (FR-641 `missing` entries of this position; FR-194).
    pub absent: Vec<u64>,
}

/// An admitted position's value.
#[derive(Debug)]
pub enum AdmittedValue<'p> {
    /// A record sample of a declared record trace subject.
    Sample(Value),
    /// A snapshot document's bytes.
    Snapshot(&'p [u8]),
}

/// What one call of a carried clause state returns (FR-820 Outputs).
#[derive(Clone, Debug)]
pub struct Advance {
    /// The clause's report over the positions seen, under the latest
    /// progress or timed completeness boundary.
    pub report: Arc<ClauseRunReport>,
    /// The definite verdict of the clause's profile over the positions seen,
    /// when it has one: FR-504's open-scope reading of an event-position or
    /// fixed-sample clause with a decisive basis, an infinite-trace
    /// violation, a decisive finite-window verdict, or a timed violation
    /// (undefined evaluations included).
    pub decided: Option<Arc<ClauseRunReport>>,
    /// The breaches the call found of a clause read for later ones
    /// ([`ClauseState::follow_breaches`]), in the order they are reported.
    pub breaches: Vec<Arc<ClauseRunReport>>,
    /// Whether no later breach is possible, once later ones are read for.
    pub finished: bool,
}

/// What [`ClauseState::follow_breaches`] found over the positions seen.
#[derive(Debug)]
pub struct LaterBreaches {
    /// The position of the breach that settled the clause.
    pub first: Option<u64>,
    /// The other breaches, in the order they are reported.
    pub reports: Vec<Arc<ClauseRunReport>>,
    /// Whether no later breach is possible.
    pub finished: bool,
}

/// A decision on the current report, or the separate open-scope reading.
enum ClauseDecision {
    Current,
    Open(Box<ClauseRunReport>),
}

/// Share the call's report and decision with the caller. A stopped reading
/// never reaches here: [`construction_result`] refuses it, so a decision is
/// the report itself or a completed open-scope reading.
#[implements("FR-643-AC-12", "FR-820-AC-3")]
fn finish_advance(report: ClauseRunReport, decision: Option<ClauseDecision>) -> Advance {
    let report = Arc::new(report);
    let decided = decision.map(|decision| match decision {
        ClauseDecision::Current => Arc::clone(&report),
        ClauseDecision::Open(open) => Arc::from(open),
    });
    Advance {
        report,
        decided,
        breaches: Vec::new(),
        finished: false,
    }
}

/// The position a violation, an undefined value included, names.
fn breach_position(report: &ClauseRunReport) -> Option<u64> {
    match &report.disposition {
        ClauseDisposition::Temporal(
            TemporalVerdict::Violated { at } | TemporalVerdict::Undefined { at, .. },
        ) => Some(*at),
        _ => None,
    }
}

/// How a state reads its positions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Reading {
    /// FR-330-AC-17's trace-subject letters (a finite event-position trace).
    Subject,
    /// FR-330's observed letters over record samples.
    Observed,
    /// FR-820's streaming evaluation of an infinite-trace clause over a
    /// `Finite` trace of record samples.
    Streamed,
    /// FR-820: snapshot positions (`over` names a model object), each
    /// admitted once and read into its letter.
    Snapshot,
    /// Every position held by value.
    Values,
    /// FR-330 refuses the run before it reads a position: an infinite-trace
    /// clause over a `Finite` trace of record samples with a window aggregate
    /// or a ledger, or a profile that does not read a `Finite` trace. The
    /// refusal names no position, so one position stands for the prefix and
    /// no position is held.
    Refused,
}

impl Reading {
    fn name(self) -> &'static str {
        match self {
            Self::Subject => "subject",
            Self::Observed => "observed",
            Self::Streamed => "streamed",
            Self::Snapshot => "snapshot",
            Self::Values => "values",
            Self::Refused => "refused",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Seen {
    /// Stable key for position-keyed side tables. `reference` is cited at its
    /// current logical position; this slot follows the observation on reorder.
    slot: u64,
    /// Cached content fingerprint for timestamped sample identities.
    fingerprint: Option<String>,
    reference: DocumentRef,
    stamp: u64,
    order_key: Option<TimestampedOrderKey>,
    /// The atom nodes the observation holds no valuation of (FR-641
    /// `missing`), sorted and without repeats.
    absent: Vec<u64>,
}

/// A disposable canonical listing for provisional timestamped evaluations.
/// It survives semantic rollback because it is derived from the retained
/// pending-order index and cached observation fingerprints.
struct ProvisionalTraceCache {
    trace: TraceInput,
    dirty_from: usize,
    canonical_identities: Vec<(usize, String)>,
    /// Derived from the same listing. Never part of asserted progress,
    /// eviction, serialization or a transaction's semantic snapshot.
    preview: Option<CarriedWindow>,
}

struct SeenTimestampedReadSource<'a> {
    seen: &'a [Seen],
    from: usize,
    pending_order: &'a [usize],
    canonical_identities: &'a [(usize, String)],
    projection_cursor: Cell<Option<usize>>,
    #[cfg(feature = "test-support")]
    fail_progress_reservation: bool,
}

impl TimestampedObservationSource for SeenTimestampedReadSource<'_> {
    fn len(&self) -> usize {
        self.seen.len()
    }

    fn get(&self, index: usize) -> Option<TimestampedObservationRef<'_>> {
        let source = if index < self.from {
            index
        } else {
            *self.pending_order.get(index.checked_sub(self.from)?)?
        };
        let position = self.seen.get(source)?;
        let cursor = self.projection_cursor.get();
        let projected = if cursor.is_none_or(|cursor| {
            self.canonical_identities
                .get(cursor)
                .is_some_and(|(at, _)| *at > index)
        }) {
            let slot = self
                .canonical_identities
                .partition_point(|(at, _)| *at < index);
            self.projection_cursor.set(Some(slot));
            self.canonical_identities
                .get(slot)
                .filter(|(at, _)| *at == index)
        } else {
            let mut slot = cursor.expect("the cursor was checked as present");
            while self
                .canonical_identities
                .get(slot)
                .is_some_and(|(at, _)| *at < index)
            {
                slot = slot.saturating_add(1);
            }
            self.projection_cursor.set(Some(slot));
            self.canonical_identities
                .get(slot)
                .filter(|(at, _)| *at == index)
        }
        .map(|(_, identity)| identity.as_str());
        Some(TimestampedObservationRef {
            authority: projected.map_or(position.reference.authority.as_str(), |_| {
                fsl_replay_spine::spine::SAMPLE_AUTHORITY
            }),
            identity: projected.unwrap_or(position.reference.identity.as_str()),
            stamp: position.stamp,
            order_key: position.order_key.as_ref(),
        })
    }

    fn fail_progress_reservation(&self, _requested_bytes: usize) -> bool {
        #[cfg(feature = "test-support")]
        {
            self.fail_progress_reservation
        }
        #[cfg(not(feature = "test-support"))]
        {
            false
        }
    }
}

/// A read-only logical order over the stable tape. Provisional timestamped
/// runs address the canonical tail through `pending_order` while checkpoints
/// continue to serialize `seen` and the tape in arrival order.
#[derive(Debug)]
struct PendingTapeReadView<'a> {
    tape: &'a LetterTape,
    identity_base: u64,
    pending_from: usize,
    pending_order: &'a [usize],
    ordered: bool,
}

impl PendingTapeReadView<'_> {
    fn source_position(&self, position: u64) -> Option<u64> {
        let offset = usize::try_from(position.checked_sub(self.identity_base)?).ok()?;
        if self.ordered && offset >= self.pending_from {
            return self
                .pending_order
                .get(offset - self.pending_from)
                .and_then(|source| self.identity_base.checked_add(u64::try_from(*source).ok()?));
        }
        Some(position)
    }
}

impl fsl_eval::temporal::TapeReadView for PendingTapeReadView<'_> {
    fn entry(&self, position: u64) -> Option<&TapeEntry> {
        self.tape.entry(self.source_position(position)?)
    }

    fn position_base(&self) -> usize {
        self.tape.position_base()
    }

    fn len(&self) -> usize {
        self.tape.len()
    }

    fn letter(&self, position: u64) -> Option<&TapeLetter> {
        self.tape.letter(self.source_position(position)?)
    }

    fn object(
        &self,
        position: u64,
    ) -> Option<&fsl_semantics::model::object_environment::ObjectEnvironment> {
        self.tape.object(self.source_position(position)?)
    }
}

/// FR-501 "Canonical order" of two positions, as the batch run orders a
/// `Timestamped` trace: ascending stamp, then order authority and key (a
/// keyed position before an unkeyed one), then identity.
fn canonical_order(left: &Seen, right: &Seen) -> std::cmp::Ordering {
    fn key(seen: &Seen) -> Option<(&str, i64)> {
        seen.order_key
            .as_ref()
            .map(|order| (order.authority.as_str(), order.key))
    }
    left.stamp
        .cmp(&right.stamp)
        .then_with(|| match (key(left), key(right)) {
            (Some(left), Some(right)) => left.cmp(&right),
            (Some(_), None) => std::cmp::Ordering::Less,
            (None, Some(_)) => std::cmp::Ordering::Greater,
            (None, None) => std::cmp::Ordering::Equal,
        })
        .then_with(|| left.reference.cmp(&right.reference))
}

#[implements("FR-501-AC-18", "FR-643-AC-29")]
fn position_precedes_seen(position: &AdmittedPosition<'_>, seen: &Seen) -> bool {
    fn key(order: Option<&TimestampedOrderKey>) -> Option<(&str, i64)> {
        order.map(|order| (order.authority.as_str(), order.key))
    };
    position
        .stamp
        .cmp(&seen.stamp)
        .then_with(|| {
            match (
                key(position.order_key.as_ref()),
                key(seen.order_key.as_ref()),
            ) {
                (Some(left), Some(right)) => left.cmp(&right),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => std::cmp::Ordering::Equal,
            }
        })
        .then_with(|| position.reference.cmp(&seen.reference))
        .is_lt()
}

#[implements("FR-643-AC-29")]
fn pending_read_dirty_watermark(current: Option<u64>, dirty: u64) -> Option<u64> {
    current.map(|watermark| watermark.min(dirty))
}

trait LogicalSlotLookup<T> {
    fn logical_get(&self, slot: &u64) -> Option<&T>;
}

impl<T> LogicalSlotLookup<T> for snapshot::SlotRows<T> {
    fn logical_get(&self, slot: &u64) -> Option<&T> {
        self.get(slot)
    }
}

impl<T> LogicalSlotLookup<T> for BTreeMap<u64, T> {
    fn logical_get(&self, slot: &u64) -> Option<&T> {
        self.get(slot)
    }
}

#[implements("FR-643-AC-29")]
fn logical_map_entries<'a, T>(
    values: &'a impl LogicalSlotLookup<T>,
    positions: impl Iterator<Item = &'a Seen>,
    base: u64,
) -> Vec<(u64, &'a T)> {
    positions
        .enumerate()
        .filter_map(|(offset, position)| {
            values.logical_get(&position.slot).map(|value| {
                (
                    base.saturating_add(u64::try_from(offset).unwrap_or(u64::MAX)),
                    value,
                )
            })
        })
        .collect()
}

fn allocation_refusal(requested: usize) -> ClauseRefusal {
    ClauseRefusal::NativeConstruction(super::NativeConstructionFailure::Allocation {
        requested,
        location: None,
    })
}

#[cfg(feature = "test-support")]
fn document_reference_payload_capacity_bytes(reference: &DocumentRef) -> usize {
    reference
        .authority
        .capacity()
        .saturating_add(reference.identity.capacity())
}

/// Undo storage for a canonicalized sample's only changed field.
struct SeenReferenceUndoJournal {
    entries: Vec<(usize, DocumentRef)>,
    #[cfg(feature = "test-support")]
    profiled_capacity_bytes: usize,
    #[cfg(feature = "test-support")]
    profiled_payload_capacity_bytes: usize,
}

impl SeenReferenceUndoJournal {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            #[cfg(feature = "test-support")]
            profiled_capacity_bytes: 0,
            #[cfg(feature = "test-support")]
            profiled_payload_capacity_bytes: 0,
        }
    }

    fn try_reserve_exact(
        &mut self,
        additional: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.entries.try_reserve_exact(additional)?;
        #[cfg(feature = "test-support")]
        if fsl_replay_base::transactions::capacity_profile_enabled() {
            let outer_bytes = self
                .entries
                .capacity()
                .saturating_mul(std::mem::size_of::<(usize, DocumentRef)>());
            let total_bytes = outer_bytes.saturating_add(self.profiled_payload_capacity_bytes);
            fsl_replay_base::transactions::adjust_live_residual_mark_capacity(
                self.profiled_capacity_bytes,
                total_bytes,
            );
            self.profiled_capacity_bytes = total_bytes;
            fsl_replay_base::transactions::record_reference_undo_capacity(
                outer_bytes,
                self.profiled_payload_capacity_bytes,
            );
        }
        Ok(())
    }

    fn push(&mut self, at: usize, reference: DocumentRef) {
        #[cfg(feature = "test-support")]
        let payload_bytes = document_reference_payload_capacity_bytes(&reference);
        self.entries.push((at, reference));
        #[cfg(feature = "test-support")]
        if fsl_replay_base::transactions::capacity_profile_enabled() {
            let outer_bytes = self
                .entries
                .capacity()
                .saturating_mul(std::mem::size_of::<(usize, DocumentRef)>());
            self.profiled_payload_capacity_bytes = self
                .profiled_payload_capacity_bytes
                .checked_add(payload_bytes)
                .expect("profiled reference payload capacity does not overflow");
            let total_bytes = outer_bytes
                .checked_add(self.profiled_payload_capacity_bytes)
                .expect("profiled reference undo capacity does not overflow");
            fsl_replay_base::transactions::adjust_live_residual_mark_capacity(
                self.profiled_capacity_bytes,
                total_bytes,
            );
            self.profiled_capacity_bytes = total_bytes;
            fsl_replay_base::transactions::record_reference_undo_capacity(
                outer_bytes,
                self.profiled_payload_capacity_bytes,
            );
        }
    }
}

impl Drop for SeenReferenceUndoJournal {
    fn drop(&mut self) {
        #[cfg(feature = "test-support")]
        fsl_replay_base::transactions::adjust_live_residual_mark_capacity(
            self.profiled_capacity_bytes,
            0,
        );
    }
}

#[implements("FR-643-AC-29")]
fn fallible_clone_text(text: &str) -> Result<String, ClauseRefusal> {
    let mut cloned = String::new();
    cloned
        .try_reserve_exact(text.len())
        .map_err(|_| allocation_refusal(text.len()))?;
    cloned.push_str(text);
    Ok(cloned)
}

#[implements("FR-501-AC-21", "FR-643-AC-29")]
fn fallible_sample_reference(index: u64, fingerprint: &str) -> Result<DocumentRef, ClauseRefusal> {
    Ok(DocumentRef {
        authority: fallible_clone_text(fsl_replay_spine::spine::SAMPLE_AUTHORITY)?,
        identity: fallible_sample_identity(index, fingerprint)?,
    })
}

fn fallible_sample_identity(index: u64, fingerprint: &str) -> Result<String, ClauseRefusal> {
    let requested = 20_usize.saturating_add(1).saturating_add(fingerprint.len());
    let mut identity = String::new();
    identity
        .try_reserve_exact(requested)
        .map_err(|_| allocation_refusal(requested))?;
    write!(&mut identity, "{index}#{fingerprint}")
        .map_err(|_| refusal::fault("sample-reference-is-formattable"))?;
    Ok(identity)
}

#[implements("FR-501-AC-21", "FR-643-AC-29")]
fn fingerprint_refusal(failure: super::temporal::SampleFingerprintFailure) -> ClauseRefusal {
    match failure {
        super::temporal::SampleFingerprintFailure::Allocation(requested) => {
            allocation_refusal(requested)
        }
        super::temporal::SampleFingerprintFailure::Fault(fault) => ClauseRefusal::Fault(fault),
    }
}

fn journal_refusal(error: fsl_replay_base::transactions::JournalError) -> ClauseRefusal {
    match error {
        fsl_replay_base::transactions::JournalError::Allocation {
            requested_bytes, ..
        } => allocation_refusal(requested_bytes),
        fsl_replay_base::transactions::JournalError::InvalidRange => {
            refusal::fault("canonical-seen-permutation-in-range")
        }
    }
}

fn tape_journal_refusal(error: fsl_eval::temporal::TapeJournalError) -> ClauseRefusal {
    match error {
        fsl_eval::temporal::TapeJournalError::Allocation { requested_bytes } => {
            allocation_refusal(requested_bytes)
        }
        fsl_eval::temporal::TapeJournalError::InvalidRange => {
            refusal::fault("canonical-tape-permutation-in-range")
        }
    }
}

/// FR-820's carried state of one clause over one trace.
pub struct ClauseState<'a> {
    package: &'a fsl_package::CheckedPackage,
    node: &'a CheckedTemporalClauseNode,
    /// Named model populations used by snapshot admission, prepared once at open.
    named_populations: Vec<String>,
    open: ClauseOpen<'a>,
    reading: Reading,
    seen: Vec<Seen>,
    /// Pending positions in stable canonical order, as absolute seen indices.
    pending_order: Vec<usize>,
    /// The earliest canonical position changed by the newest pending
    /// insertion. `None` means the current suffix is already admitted.
    pending_dirty_from: Option<usize>,
    /// Whether the pending canonical permutation is currently the identity.
    pending_identity: bool,
    /// Cached inverse swaps for the pending tail's canonical order. Provisional
    /// reads reuse them until a late insertion changes that order.
    pending_swaps: Vec<(usize, usize)>,
    pending_swaps_dirty: bool,
    /// A restored legacy tail needs one full normalization; later insertions
    /// move only the newly appended row across its affected span.
    pending_requires_full_normalization: bool,
    temporary_permutation: Option<(usize, usize, usize)>,
    /// Snapshot provisional runs resolve pending positions through the
    /// canonical index instead of physically sorting their tape.
    snapshot_order_view: bool,
    timed_stamps: Vec<ExactRational>,
    /// The trace origin after the timed reader has forgotten its first stamp.
    timed_origin: Option<ExactRational>,
    timed_searching: bool,
    timed_primary: Option<TimedPrimary>,
    through: Option<ExactRational>,
    tape: fsl_replay_spine::spine_eval_api::SpineEvalLetterTape,
    /// The samples held by value, by position.
    values: BTreeMap<u64, Value>,
    /// The positions held by value because a reading there did not reduce.
    pinned: BTreeSet<u64>,
    /// The captures fixed at the origin activation.
    captures: Vec<Value>,
    snapshots: DocumentProvision,
    progress: Option<ProgressAssertion>,
    /// The ledger each run starts from.
    ledger: Option<ProgressLedger>,
    report: Arc<ClauseRunReport>,
    /// The positions seen and the progress the latest report read.
    evaluated: Option<(usize, Option<ProgressAssertion>)>,
    /// The carried evaluation of a streamed reading.
    stream: Option<fsl_replay_spine::spine_eval_api::SpineEvalClauseStream>,
    /// The position at which a streamed reading stopped, held by value so
    /// its stop is read again for each report.
    stop: Option<(u64, Value)>,
    /// The atom values a trace-subject stream read at the positions its
    /// decisive aggregate may still read, by node and position.
    atom_values: BTreeMap<(usize, u64), Option<bool>>,
    /// The last atom a trace-subject stream read short of data.
    undefined_atom: Option<usize>,
    /// The first undefined reading a trace-subject stream met.
    first_undefined: Option<fsl_replay_spine::spine_eval_api::SpineEvalFirstUndefined>,
    /// The latest position's undefined reading, drained into this call's events.
    fresh_undefined: Option<fsl_replay_spine::spine_eval_api::SpineEvalFirstUndefined>,
    /// A monitor's finite identity evidence window, when this reading can evict it.
    identity_limit: Option<u64>,
    /// The monitor's published evidence window, independently of live values.
    evidence_limit: Option<u64>,
    monitor_progress: Option<u64>,
    /// The original stamp of a finite-window trace after it forgets position zero.
    progress_origin: Option<u64>,
    /// Whether the monitor has frozen the primary finite-window report.
    progress_following: bool,
    /// Exact quiet primary summaries at the last physical eviction.
    progress_checkpoint: Option<[Option<fsl_eval::temporal::WindowProgressState>; 2]>,
    /// The absolute trace position of `seen[0]`.
    identity_base: u64,
    /// The greatest admitted tick, including the uncovered timestamped tail.
    newest_stamp: Option<u64>,
    /// Recent identity-only letters of the streamed finite monitor.
    streamed_identities: std::collections::VecDeque<Seen>,
    /// A monitor slot already owns the immutable deciding report.
    stream_following: bool,
    /// The canonical text of each record sample held by value, by
    /// position, for a state that cites its samples by index.
    texts: snapshot::SlotRows<String>,
    /// FR-820: the carried finite-window evaluation of the report's run over
    /// a `Progressed` or `Timestamped` trace.
    window: RefCell<fsl_replay_spine::spine_eval_api::SpineEvalCarriedWindow>,
    /// FR-820: the carried finite-window evaluation of FR-504's open-scope
    /// reading, which `decided` reports.
    open_window: RefCell<fsl_replay_spine::spine_eval_api::SpineEvalCarriedWindow>,
    monitor_window: RefCell<Option<fsl_eval::temporal::WindowMonitor>>,
    value_activations: Option<RefCell<ValueActivations>>,
    /// The snapshot document the latest advance added, which a restore
    /// removes again.
    fresh_snapshot: Option<DocumentRef>,
    /// What a snapshot state read of its positions besides the tape.
    objects: snapshot::SnapshotRead,
    /// The decisive atom of a snapshot state's activation violated for
    /// good, once its descent found it.
    snapshot_cache: RefCell<
        Option<(
            u64,
            Option<fsl_replay_spine::spine_eval_api::SpineEvalDecisiveAtom>,
        )>,
    >,
    /// First seen position whose snapshot bytes may need a policy update.
    snapshot_prune_cursor: usize,
    /// The floor/decisive-position policy used by the prior byte-prune pass.
    snapshot_prune_policy: Option<(Option<u64>, Option<Option<u64>>)>,
    /// FR-820: what the report's runs admitted of the trace and the ledger.
    admission: RefCell<CarriedAdmission>,
    /// FR-820: what FR-504's open-scope runs admitted of the trace.
    open_admission: RefCell<CarriedAdmission>,
    /// FR-820: what the report's runs valued of a timed clause's trace.
    timed: RefCell<fsl_eval::temporal::TimedCarry>,
    /// FR-820: what FR-504's open-scope runs valued of a timed clause's trace.
    open_timed: RefCell<fsl_eval::temporal::TimedCarry>,
    /// FR-820: the trace the report's runs read, listed once per position.
    trace: RefCell<Option<TraceInput>>,
    /// Canonical timestamped listing for provisional reads. `dirty_from` is
    /// the first output offset changed by a new or reordered pending row.
    provisional_trace: RefCell<Option<ProvisionalTraceCache>>,
    /// FR-820: the trace FR-504's open-scope runs read, listed the same way.
    open_trace: RefCell<Option<TraceInput>>,
    /// The clause's emitted binding used by each open-scope reading.
    open_binding: OnceCell<TraceBinding>,
}

/// FR-820 "No partial state": what [`ClauseState::restore`] puts back, the
/// state before mutations made with this mark. The positions and letters the state appends are
/// kept as their counts, so a mark costs the bounded part of the state, not
/// the trace. The values it holds are copies reserved under the call's
/// bounds.
pub struct ClauseMark {
    seen: usize,
    newest_stamp: Option<u64>,
    streamed_identities: usize,
    timed_stamps: usize,
    timed_searching: bool,
    timed_primary: Option<TimedPrimary>,
    through: Option<ExactRational>,
    tape: usize,
    snapshots: usize,
    fresh_snapshot: Option<DocumentRef>,
    values: BTreeMap<u64, Value>,
    pinned: BTreeSet<u64>,
    captures: Vec<Value>,
    progress: Option<ProgressAssertion>,
    ledger: Option<ProgressLedger>,
    report: Arc<ClauseRunReport>,
    stream_following: bool,
    progress_following: bool,
    progress_checkpoint: Option<[Option<fsl_eval::temporal::WindowProgressState>; 2]>,
    value_activations: Option<ValueActivations>,
    evaluated: Option<(usize, Option<ProgressAssertion>)>,
    stream: Option<fsl_replay_spine::spine_eval_api::SpineEvalClauseStream>,
    stop: Option<(u64, Value)>,
    atom_values: BTreeMap<(usize, u64), Option<bool>>,
    undefined_atom: Option<usize>,
    first_undefined: Option<fsl_replay_spine::spine_eval_api::SpineEvalFirstUndefined>,
    text_journal: fsl_replay_base::transactions::VecJournal<(u64, String)>,
    /// Reversible in-place ordering and append edits for the seen positions.
    seen_journal: fsl_replay_base::transactions::VecJournal<Seen>,
    /// Previous document references for canonicalized seen rows. These are
    /// restored before `seen_journal` reverses the row permutation.
    seen_reference_journal: SeenReferenceUndoJournal,
    /// Reversible tape ordering and replacements for this transaction.
    tape_journal: fsl_eval::temporal::TapeJournal,
    /// Inverse edits to the stable pending-tail index.
    pending_order_journal: fsl_replay_base::transactions::VecJournal<usize>,
    pending_identity: bool,
    pending_dirty_from: Option<usize>,
    pending_requires_full_normalization: bool,
    window: fsl_replay_spine::spine_eval_api::SpineEvalCarriedWindow,
    open_window: fsl_replay_spine::spine_eval_api::SpineEvalCarriedWindow,
    monitor_window: Option<fsl_eval::temporal::WindowMonitor>,
    objects_over: Option<Result<filament_exact::ObjectReference, snapshot::OverMiss>>,
    objects_stop: Option<u64>,
    snapshot_bytes_journal: fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
    snapshot_bytes_counts: (usize, usize),
    snapshot_failed_journal: fsl_replay_base::transactions::VecJournal<(
        u64,
        fsl_semantics::model::observation::AdmissionFailure,
    )>,
    snapshot_environment_journal: fsl_replay_base::transactions::VecJournal<(
        u64,
        fsl_semantics::model::object_environment::ObjectEnvironment,
    )>,
    /// Snapshot admission and row reservations prepared before any monitor
    /// clause advances its semantic state.
    prepared_snapshot: Option<Option<snapshot::PreparedSnapshot>>,
    prepared_position_failure: Option<(
        u64,
        Box<fsl_semantics::model::observation::AdmissionFailure>,
    )>,
    snapshot_cache: Option<(
        u64,
        Option<fsl_replay_spine::spine_eval_api::SpineEvalDecisiveAtom>,
    )>,
    snapshot_prune_cursor: usize,
    snapshot_prune_policy: Option<(Option<u64>, Option<Option<u64>>)>,
    #[cfg(feature = "test-support")]
    fail_snapshot_environment_reservation: bool,
    #[cfg(feature = "test-support")]
    fail_tape_append_reservation: bool,
    #[cfg(feature = "test-support")]
    fail_timestamped_progress_reservation: bool,
    admission: AdmissionMark,
    open_admission: AdmissionMark,
    timed: fsl_eval::temporal::TimedCarryMark,
    open_timed: fsl_eval::temporal::TimedCarryMark,
}

#[cfg(feature = "test-support")]
impl ClauseMark {
    /// Inject a failure at the next snapshot environment row reservation.
    #[doc(hidden)]
    pub fn fail_snapshot_environment_reservation(&mut self) {
        self.fail_snapshot_environment_reservation = true;
    }

    /// Inject a failure at the next tape append reservation.
    #[doc(hidden)]
    pub fn fail_tape_append_reservation(&mut self) {
        self.fail_tape_append_reservation = true;
    }

    /// Inject a failure at the borrowed progress-position reservation.
    #[doc(hidden)]
    pub fn fail_timestamped_progress_reservation(&mut self) {
        self.fail_timestamped_progress_reservation = true;
    }
}

impl ClauseMark {
    /// Take the failure row prepared for one stable snapshot slot.
    #[doc(hidden)]
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub fn take_prepared_position_failure(
        &mut self,
    ) -> Option<(
        u64,
        Box<fsl_semantics::model::observation::AdmissionFailure>,
    )> {
        self.prepared_position_failure.take()
    }
}

/// The `pending` report of a clause no evaluation has read yet.
pub fn pending_report() -> ClauseRunReport {
    let verdict = TemporalVerdict::Pending;
    ClauseRunReport {
        binding: None,
        basis: verdict.basis(),
        disposition: ClauseDisposition::Temporal(verdict),
        usage: ClauseRunUsage::default(),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        ledger: None,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    }
}

/// The stream's state bytes as the raw JSON member the clause state document
/// embeds. The member stays text, never a `serde_json::Value`, so a deep
/// checkpoint is not walked, cloned or dropped recursively (ADR-030 D-1.1).
fn stream_json(bytes: &[u8]) -> Option<Box<serde_json::value::RawValue>> {
    serde_json::value::RawValue::from_string(String::from_utf8(bytes.to_vec()).ok()?).ok()
}

/// The clause state document: its members written in member-name order, the
/// stream member carried as raw text.
#[implements("FR-356-AC-5")]
fn document_bytes(members: Json, stream: Box<serde_json::value::RawValue>) -> Option<Vec<u8>> {
    let Json::Object(members) = members else {
        return None;
    };
    let mut document: BTreeMap<String, Box<serde_json::value::RawValue>> = BTreeMap::new();
    for (name, member) in members {
        document.insert(name, serde_json::value::to_raw_value(&member).ok()?);
    }
    document.insert("stream".to_owned(), stream);
    serde_json::to_vec(&document).ok()
}

/// A clause state document split into its members other than the stream, and
/// the stream member's raw text. Neither the stream nor its text is parsed.
#[implements("FR-356-AC-5")]
fn split_document(
    bytes: &[u8],
) -> Option<(
    serde_json::Map<String, Json>,
    Box<serde_json::value::RawValue>,
)> {
    let mut members: BTreeMap<String, Box<serde_json::value::RawValue>> =
        serde_json::from_slice(bytes).ok()?;
    let stream = members.remove("stream")?;
    let mut others = serde_json::Map::new();
    for (name, member) in members {
        others.insert(name, serde_json::from_str(member.get()).ok()?);
    }
    Some((others, stream))
}

/// FR-330-AC-18: the identity of the record sample at `index`, its index.
fn index_reference(index: u64) -> DocumentRef {
    DocumentRef {
        authority: fsl_replay_spine::spine::SAMPLE_AUTHORITY.to_owned(),
        identity: index.to_string(),
    }
}

/// A physical construction failure advances no clause state and caches no
/// verdict; nor does a stop of the call: a run the call's bounds, storage
/// or cancel stopped is the call's refusal, carried as its record.
#[implements("FR-643-AC-12", "FR-820-AC-3")]
fn construction_result(mut report: ClauseRunReport) -> Result<ClauseRunReport, ClauseRefusal> {
    if let Some(refusal) = report_stop(&report) {
        return Err(refusal);
    }
    if let ClauseDisposition::TemporalRefusal(
        fsl_replay_spine::spine::TemporalTraceRefusal::PopulationRefused { position, refusal },
    ) = &report.disposition
    {
        return Err(ClauseRefusal::PopulationRefused {
            position: *position,
            refusal: refusal.clone(),
        });
    }
    match report.disposition.take_native_construction() {
        Some(failure) => Err(ClauseRefusal::NativeConstruction(failure)),
        None => Ok(report),
    }
}

/// The stop a run's report carries, as the call's refusal.
fn report_stop(report: &ClauseRunReport) -> Option<ClauseRefusal> {
    match &report.disposition {
        ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record)) => {
            Some(ClauseRefusal::Stopped((**record).clone()))
        }
        ClauseDisposition::ArgumentRefusal(refusal) => match refusal.as_ref() {
            fsl_replay_spine::spine::RunRefusal::Stopped(record) => {
                Some(ClauseRefusal::Stopped((**record).clone()))
            }
            fsl_replay_spine::spine::RunRefusal::KernelStop(stop) => {
                Some(ClauseRefusal::NativeConstruction(
                    fsl_replay_spine::spine::NativeConstructionFailure::KernelStop(stop.clone()),
                ))
            }
            fsl_replay_spine::spine::RunRefusal::Cancelled(cause) => {
                Some(ClauseRefusal::Cancelled(*cause))
            }
            _ => None,
        },
        _ => None,
    }
}

fn cancelled(ctx: &EvalContext<'_>) -> Result<(), ClauseRefusal> {
    match ctx.bounds().cancel().cause() {
        Some(cause) => Err(ClauseRefusal::Cancelled(cause)),
        None => Ok(()),
    }
}

/// The exact rational of a timed stamp, under the call's bounds.
fn timed_value(
    value: ExactRational,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Rational, ClauseRefusal> {
    completed(
        ctx,
        filament_exact::finish_rational_arithmetic(
            i128::from(value.numerator()),
            i128::from(value.denominator()),
            None,
            ctx.bounds(),
        ),
    )
}

/// The order of two timed stamps: their denominators are positive, so the
/// cross products order them exactly, and each fits in 128 bits.
fn timed_order(left: ExactRational, right: ExactRational) -> std::cmp::Ordering {
    (i128::from(left.numerator()) * i128::from(right.denominator()))
        .cmp(&(i128::from(right.numerator()) * i128::from(left.denominator())))
}

/// A kernel outcome of the call, its stop carried.
fn completed<T>(
    ctx: &EvalContext<'_>,
    outcome: filament_exact::Outcome<T>,
) -> Result<T, ClauseRefusal> {
    match outcome {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Stopped(stop) => Err(refusal::stopped(ctx, stop)),
    }
}

/// The exact rational of the integer `value`, under the call's bounds.
fn integer_rational(
    ctx: &EvalContext<'_>,
    value: i128,
) -> Result<filament_exact::Rational, ClauseRefusal> {
    completed(
        ctx,
        filament_exact::finish_rational_arithmetic(value, 1, None, ctx.bounds()),
    )
}

/// A copy of `value` the state keeps, reserved under the call's bounds.
fn copy_value(ctx: &EvalContext<'_>, value: &Value) -> Result<Value, ClauseRefusal> {
    value
        .checked_copy(ctx.bounds())
        .map_err(|stop| refusal::stopped(ctx, stop))
}

/// Whether the finite-window report of `report` has a decisive basis.
fn decisive_window(report: &ClauseRunReport) -> bool {
    report
        .finite_window
        .as_ref()
        .is_some_and(|window| window.basis().is_decisive())
}

impl<'a> ClauseState<'a> {
    /// Return the stable side-table key for the current logical position.
    /// Timestamped canonicalization moves the `Seen` row, not its key.
    #[implements("FR-643-AC-29")]
    fn position_slot(&self, position: u64) -> u64 {
        let offset = position
            .checked_sub(self.identity_base)
            .and_then(|offset| usize::try_from(offset).ok());
        offset
            .and_then(|offset| self.seen.get(offset))
            .map_or(position, |seen| seen.slot)
    }

    #[implements("FR-643-AC-29")]
    fn first_text_position(&self) -> Option<u64> {
        self.streamed_identities
            .iter()
            .chain(self.seen.iter())
            .enumerate()
            .find_map(|(offset, seen)| {
                self.texts.contains_key(&seen.slot).then(|| {
                    self.identity_base
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX))
                })
            })
            .or_else(|| self.texts.keys().min().copied())
    }

    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    fn first_failed_position(&self) -> Option<u64> {
        if self.objects.failed.is_empty() {
            return None;
        }
        if self.snapshot_order_view {
            let from = self.evaluated.map_or(0, |(seen, _)| seen);
            for offset in 0..from.min(self.seen.len()) {
                if self
                    .seen
                    .get(offset)
                    .is_some_and(|seen| self.objects.failed.contains_key(&seen.slot))
                {
                    return Some(
                        self.identity_base
                            .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX)),
                    );
                }
            }
            for (rank, source) in self.pending_order.iter().copied().enumerate() {
                if self
                    .seen
                    .get(source)
                    .is_some_and(|seen| self.objects.failed.contains_key(&seen.slot))
                {
                    return Some(self.identity_base.saturating_add(
                        u64::try_from(from.saturating_add(rank)).unwrap_or(u64::MAX),
                    ));
                }
            }
            return None;
        }
        self.streamed_identities
            .iter()
            .chain(self.seen.iter())
            .enumerate()
            .find_map(|(offset, seen)| {
                self.objects.failed.contains_key(&seen.slot).then(|| {
                    self.identity_base
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX))
                })
            })
            .or_else(|| self.objects.failed.keys().min().copied())
    }

    /// FR-820: open the carried state of `clause` over a trace of
    /// `request.kind`.
    ///
    /// # Errors
    ///
    /// A fault for a clause the package does not declare.
    #[implements("FR-643-AC-10")]
    pub fn open(
        package: &'a fsl_package::CheckedPackage,
        clause: &'a CheckedTemporalClauseNode,
        request: &ClauseOpen<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ClauseRefusal> {
        Self::open_in(package, clause, request, ctx)
    }

    /// [`Self::open`] under the caller's route context.
    fn open_in(
        package: &'a fsl_package::CheckedPackage,
        clause: &'a CheckedTemporalClauseNode,
        request: &ClauseOpen<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ClauseRefusal> {
        let declared = package
            .checked()
            .temporal_clauses()
            .iter()
            .any(|node| std::ptr::eq(node, clause));
        if !declared {
            return Err(refusal::fault("clause-is-declared-in-the-package"));
        }
        if fsl_eval::temporal::observed_root_atom(clause.clause()).is_some() {
            let binding_refusal = || ClauseRefusal::ClockBinding {
                clause: clause.clause().name().to_owned(),
            };
            let authentication = request
                .authentication
                .as_deref()
                .ok_or_else(binding_refusal)?;
            let authority = clause_trace_binding(
                package,
                clause.clause().name(),
                authentication.temporal(),
                ctx,
            )
            .map_err(|stop| refusal::stopped(ctx, stop))?
            .ok_or_else(binding_refusal)?;
            if !matches!(
                authority.parameters,
                fsl_package::ClockConfiguration::EventPosition { .. }
            ) || request
                .binding
                .as_ref()
                .is_some_and(|given| given != &authority)
                || (request.kind == ClauseTraceKind::Progressed && request.binding.is_none())
            {
                return Err(binding_refusal());
            }
        }
        let sampled =
            request.over.is_none() && matches!(clause.clause().over().1, ValueType::Composite(_));
        let aggregates = clause
            .clause()
            .formula()
            .nodes()
            .iter()
            .any(|node| matches!(node, FormulaNode::Aggregate));
        let reading = match (sampled, request.kind, clause.clause().profile()) {
            (true, ClauseTraceKind::Timed, _) => Reading::Observed,
            (false, ClauseTraceKind::Timed, _) => Reading::Snapshot,
            // A `Finite` snapshot trace's report is the stream's, for the
            // profiles the stream reads; FR-330 refuses a ledger there before
            // it admits a snapshot. A clause whose `over` is not a reference is
            // refused before admission too.
            (false, kind, profile)
                if request.over.is_some()
                    && matches!(clause.clause().over().1, ValueType::Reference(_))
                    && (kind != ClauseTraceKind::Finite
                        || (request.ledger.is_none()
                            && matches!(
                                profile,
                                TemporalProfile::InfiniteTrace
                                    | TemporalProfile::EventPositionFalseExtension
                                    | TemporalProfile::FixedSampleFalseExtension
                            ))) =>
            {
                Reading::Snapshot
            }
            (false, ..) => Reading::Values,
            (true, ClauseTraceKind::Finite, TemporalProfile::EventPositionFalseExtension)
                if fsl_eval::temporal::observed_root_atom(clause.clause()).is_some() =>
            {
                Reading::Streamed
            }
            (true, ClauseTraceKind::Finite, TemporalProfile::EventPositionFalseExtension) => {
                Reading::Subject
            }
            // FR-330 refuses a window aggregate and a ledger on this route
            // before it evaluates; those runs keep the batch reading.
            (
                true,
                ClauseTraceKind::Finite,
                TemporalProfile::InfiniteTrace | TemporalProfile::FixedSampleFalseExtension,
            ) if !aggregates && request.ledger.is_none() => Reading::Streamed,
            (
                true,
                ClauseTraceKind::Finite,
                TemporalProfile::InfiniteTrace
                | TemporalProfile::TimestampedEventFiniteWindow
                | TemporalProfile::Timed,
            ) => Reading::Refused,
            (true, ..) => Reading::Observed,
        };
        // FR-860: an atom that reads a capture has a value per activation,
        // which a streamed letter shared by every activation cannot carry:
        // such a clause is read from the positions held by value, each run
        // binding every activation's own captures.
        let formula = clause.clause().formula();
        let reads_captures = (0..formula.nodes().len())
            .filter_map(|index| formula.node_id(index))
            .any(|atom| clause.atom_reads_captures(atom));
        let per_activation = reads_captures
            && matches!(
                clause.clause().activation(),
                filament_checked::model::temporal::Activation::Each { .. }
            );
        let reading = match reading {
            Reading::Streamed if reads_captures => Reading::Values,
            Reading::Subject if per_activation => Reading::Values,
            Reading::Snapshot
                if reads_captures
                    && !(request.kind == ClauseTraceKind::Timed
                        && Self::timed_capture_frontier(clause)
                        || request.kind.carries_progress()
                            && Self::future_capture_activations(clause)) =>
            {
                Reading::Values
            }
            other => other,
        };
        let stream = match reading {
            Reading::Streamed | Reading::Subject => {
                match ClauseStream::open(clause.clause(), ctx) {
                    Ok(Ok(stream)) => Some(stream),
                    // A stop while opening is the opening's refusal.
                    Ok(Err(stop)) => return Err(refusal::stream(stop)),
                    Err(_) => return Err(refusal::fault("infinite-trace-clause-streams")),
                }
            }
            // A snapshot stream carries the report of a `Finite` trace and
            // the descent floor of every trace with a decisive record; a
            // profile it does not read is refused by the run before any
            // position is read.
            Reading::Snapshot if request.kind != ClauseTraceKind::Timestamped => {
                match ClauseStream::open(clause.clause(), ctx) {
                    Ok(Ok(stream)) => Some(stream),
                    Ok(Err(stop)) => return Err(refusal::stream(stop)),
                    Err(_) => None,
                }
            }
            Reading::Observed | Reading::Values | Reading::Snapshot | Reading::Refused => None,
        };
        let mut window = CarriedWindow::default();
        if request.kind == ClauseTraceKind::Progressed
            && fsl_eval::temporal::observed_root_atom(clause.clause()).is_some()
        {
            window.track_observed_root();
        }
        Ok(Self {
            stream,
            stop: None,
            package,
            node: clause,
            named_populations: fsl_semantics::source::named_populations(clause),
            open: request.clone(),
            reading,
            seen: Vec::new(),
            pending_order: Vec::new(),
            pending_dirty_from: None,
            pending_identity: true,
            pending_swaps: Vec::new(),
            pending_swaps_dirty: false,
            pending_requires_full_normalization: false,
            temporary_permutation: None,
            snapshot_order_view: false,
            timed_stamps: Vec::new(),
            timed_origin: None,
            timed_searching: false,
            timed_primary: None,
            through: None,
            tape: LetterTape::new(),
            values: BTreeMap::new(),
            pinned: BTreeSet::new(),
            captures: Vec::new(),
            snapshots: DocumentProvision::new(),
            progress: None,
            ledger: request.ledger.clone(),
            report: Arc::new(pending_report()),
            evaluated: None,
            atom_values: BTreeMap::new(),
            undefined_atom: None,
            first_undefined: None,
            fresh_undefined: None,
            identity_limit: None,
            evidence_limit: None,
            monitor_progress: None,
            progress_origin: None,
            progress_following: false,
            progress_checkpoint: None,
            value_activations: None,
            identity_base: 0,
            newest_stamp: None,
            streamed_identities: std::collections::VecDeque::new(),
            stream_following: false,
            texts: snapshot::SlotRows::default(),
            fresh_snapshot: None,
            window: RefCell::new(window),
            open_window: RefCell::new(CarriedWindow::default()),
            monitor_window: RefCell::new(None),
            objects: snapshot::SnapshotRead::default(),
            snapshot_cache: RefCell::new(None),
            snapshot_prune_cursor: 0,
            snapshot_prune_policy: None,
            admission: RefCell::new(CarriedAdmission::default()),
            open_admission: RefCell::new(CarriedAdmission::default()),
            timed: RefCell::new(fsl_eval::temporal::TimedCarry::default()),
            open_timed: RefCell::new(fsl_eval::temporal::TimedCarry::default()),
            trace: RefCell::new(None),
            provisional_trace: RefCell::new(None),
            open_trace: RefCell::new(None),
            open_binding: OnceCell::new(),
        })
    }

    /// FR-820 "No partial state": the state as it is now, for
    /// [`Self::restore`] to put back after later marked mutations. The values it
    /// holds are copied under the state's value limits and `cancel`.
    ///
    /// # Errors
    ///
    /// The stop of a copy; the state is unchanged.
    #[implements("FR-820-AC-3")]
    pub fn mark(&self, ctx: &EvalContext<'_>) -> Result<ClauseMark, ClauseRefusal> {
        self.mark_in(ctx, true)
    }

    /// Mark an observation transaction. Pending timestamped order and tape
    /// edits are retained as inverse journals, including late arrivals.
    #[implements("FR-643-AC-29")]
    pub fn mark_for_observation(
        &self,
        _stamp: u64,
        ctx: &EvalContext<'_>,
    ) -> Result<ClauseMark, ClauseRefusal> {
        self.mark_in(ctx, false)
    }

    /// [`Self::mark`] under the call's route context.
    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    fn mark_in(
        &self,
        ctx: &EvalContext<'_>,
        _preserve_timestamped_tail: bool,
    ) -> Result<ClauseMark, ClauseRefusal> {
        let values = self
            .values
            .iter()
            .map(|(index, value)| Ok((*index, copy_value(ctx, value)?)))
            .collect::<Result<BTreeMap<_, _>, ClauseRefusal>>()?;
        let captures = self
            .captures
            .iter()
            .map(|value| copy_value(ctx, value))
            .collect::<Result<Vec<_>, _>>()?;
        let stop = match &self.stop {
            Some((index, value)) => Some((*index, copy_value(ctx, value)?)),
            None => None,
        };
        let mark = ClauseMark {
            seen: self.seen.len(),
            newest_stamp: self.newest_stamp,
            streamed_identities: self.streamed_identities.len(),
            timed_stamps: self.timed_stamps.len(),
            timed_searching: self.timed_searching,
            timed_primary: self.timed_primary,
            through: self.through,
            tape: self.tape.len(),
            snapshots: self.snapshots.len(),
            fresh_snapshot: self.fresh_snapshot.clone(),
            values,
            pinned: self.pinned.clone(),
            captures,
            progress: self.progress,
            ledger: self.ledger.clone(),
            report: Arc::clone(&self.report),
            stream_following: self.stream_following,
            progress_following: self.progress_following,
            progress_checkpoint: self.progress_checkpoint.clone(),
            value_activations: self
                .value_activations
                .as_ref()
                .map(|scan| scan.borrow().clone()),
            evaluated: self.evaluated,
            stream: self.stream.clone(),
            stop,
            atom_values: self.atom_values.clone(),
            undefined_atom: self.undefined_atom,
            first_undefined: self.first_undefined.clone(),
            text_journal: fsl_replay_base::transactions::VecJournal::new(self.texts.as_slice()),
            seen_journal: fsl_replay_base::transactions::VecJournal::new(&self.seen),
            seen_reference_journal: SeenReferenceUndoJournal::new(),
            tape_journal: fsl_eval::temporal::TapeJournal::new(&self.tape),
            pending_order_journal: fsl_replay_base::transactions::VecJournal::new(
                &self.pending_order,
            ),
            pending_identity: self.pending_identity,
            pending_dirty_from: self.pending_dirty_from,
            pending_requires_full_normalization: self.pending_requires_full_normalization,
            window: self.window.borrow().clone(),
            open_window: self.open_window.borrow().clone(),
            monitor_window: self.monitor_window.borrow().clone(),
            objects_over: self.objects.over.clone(),
            objects_stop: self.objects.stop,
            snapshot_bytes_journal: fsl_replay_base::transactions::VecJournal::new(
                self.objects.bytes.as_slice(),
            ),
            snapshot_bytes_counts: self.objects.bytes.counts(),
            snapshot_failed_journal: fsl_replay_base::transactions::VecJournal::new(
                self.objects.failed.as_slice(),
            ),
            snapshot_environment_journal: fsl_replay_base::transactions::VecJournal::new(
                self.objects.environments.as_slice(),
            ),
            prepared_snapshot: None,
            prepared_position_failure: None,
            snapshot_cache: *self.snapshot_cache.borrow(),
            snapshot_prune_cursor: self.snapshot_prune_cursor,
            snapshot_prune_policy: self.snapshot_prune_policy,
            #[cfg(feature = "test-support")]
            fail_snapshot_environment_reservation: false,
            #[cfg(feature = "test-support")]
            fail_tape_append_reservation: false,
            #[cfg(feature = "test-support")]
            fail_timestamped_progress_reservation: false,
            admission: self.admission.borrow().mark(),
            open_admission: self.open_admission.borrow().mark(),
            timed: self.timed.borrow().mark(),
            open_timed: self.open_timed.borrow().mark(),
        };
        Ok(mark)
    }

    /// FR-820 "No partial state": put back the state `mark` was taken of,
    /// undoing marked advance and assertion calls that received this mark.
    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    pub fn restore(&mut self, mark: ClauseMark) {
        self.restore_mark(mark, false);
    }

    fn restore_mark(&mut self, mark: ClauseMark, preserve_provisional_cache: bool) {
        let invalidated_pending_suffix = self.pending_dirty_from.is_some();
        let pending_requires_full_normalization = self.pending_requires_full_normalization;
        self.fresh_undefined = None;
        let mut mark = mark;
        self.snapshot_order_view = false;
        let temporarily_permuted = self.temporary_permutation.take();
        if let Some((from, tape_from, length)) = temporarily_permuted {
            // First undo tape replacements performed against canonical slots,
            // then reverse the reusable permutation without allocating.
            mark.tape_journal.rollback(&mut self.tape);
            for &(left, right) in self.pending_swaps.iter().rev() {
                self.seen.swap(from + left, from + right);
                let result = self
                    .tape
                    .swap_positions(tape_from, length, &[(left, right)]);
                debug_assert!(result.is_ok());
            }
        }
        // Canonicalization changes references after applying the seen/tape
        // permutation. Restore those references in canonical coordinates
        // first, then let the journal move the rows back to arrival order.
        for (at, reference) in mark.seen_reference_journal.entries.drain(..).rev() {
            if let Some(position) = self.seen.get_mut(at) {
                position.reference = reference;
            } else {
                debug_assert!(false, "reference undo index remains in seen rows");
            }
        }
        mark.seen_journal.rollback(&mut self.seen);
        if temporarily_permuted.is_none() {
            mark.tape_journal.rollback(&mut self.tape);
        }
        mark.pending_order_journal.rollback(&mut self.pending_order);
        self.seen.truncate(mark.seen);
        self.newest_stamp = mark.newest_stamp;
        self.streamed_identities.truncate(mark.streamed_identities);
        self.timed_stamps.truncate(mark.timed_stamps);
        self.timed_searching = mark.timed_searching;
        self.timed_primary = mark.timed_primary;
        self.through = mark.through;
        self.tape.truncate(mark.tape);
        if self.snapshots.len() > mark.snapshots {
            if let Some(reference) = self.fresh_snapshot.take() {
                self.snapshots.remove(&reference);
            }
        }
        self.fresh_snapshot = mark.fresh_snapshot;
        self.values = mark.values;
        self.pinned = mark.pinned;
        self.captures = mark.captures;
        self.progress = mark.progress;
        self.ledger = mark.ledger;
        self.report = mark.report;
        self.stream_following = mark.stream_following;
        self.progress_following = mark.progress_following;
        self.progress_checkpoint = mark.progress_checkpoint;
        self.value_activations = mark.value_activations.map(RefCell::new);
        self.evaluated = mark.evaluated;
        self.pending_identity = mark.pending_identity;
        self.pending_dirty_from = mark.pending_dirty_from;
        self.pending_requires_full_normalization = if preserve_provisional_cache {
            pending_requires_full_normalization
        } else {
            mark.pending_requires_full_normalization
        };
        self.stream = mark.stream;
        self.stop = mark.stop;
        self.atom_values = mark.atom_values;
        self.undefined_atom = mark.undefined_atom;
        self.first_undefined = mark.first_undefined;
        mark.text_journal.rollback(&mut self.texts.rows);
        self.window.replace(mark.window);
        self.open_window.replace(mark.open_window);
        self.monitor_window.replace(mark.monitor_window);
        self.objects
            .bytes
            .rollback(mark.snapshot_bytes_journal, mark.snapshot_bytes_counts);
        mark.snapshot_failed_journal
            .rollback(&mut self.objects.failed.rows);
        mark.snapshot_environment_journal
            .rollback(&mut self.objects.environments.rows);
        if !preserve_provisional_cache {
            self.objects.over = mark.objects_over;
            self.objects.provisional_reads.rows.clear();
            self.objects.provisional_read_watermark = None;
        }
        self.objects.stop = mark.objects_stop;
        self.snapshot_cache.replace(mark.snapshot_cache);
        self.snapshot_prune_cursor = mark.snapshot_prune_cursor;
        self.snapshot_prune_policy = mark.snapshot_prune_policy;
        if preserve_provisional_cache {
            let keep = self.provisional_trace.borrow().as_ref().map_or(0, |cache| {
                usize::try_from(self.identity_base)
                    .unwrap_or(usize::MAX)
                    .saturating_add(cache.dirty_from)
            });
            self.admission.get_mut().restore_trace_prefix(
                mark.admission,
                keep,
                !invalidated_pending_suffix,
            );
            self.open_admission.get_mut().restore_trace_prefix(
                mark.open_admission,
                keep,
                !invalidated_pending_suffix,
            );
        } else {
            self.admission.get_mut().restore(mark.admission);
            self.open_admission.get_mut().restore(mark.open_admission);
        }
        self.timed.get_mut().restore(mark.timed);
        self.open_timed.get_mut().restore(mark.open_timed);
        if !preserve_provisional_cache {
            drop(self.provisional_trace.replace(None));
            self.pending_swaps_dirty = true;
        }
        truncate_listing(&mut self.trace, self.seen.len());
        truncate_listing(&mut self.open_trace, self.seen.len());
    }

    /// The ledger each later run starts from: a monitor carries one ledger
    /// across its clauses (FR-643).
    pub fn carry_ledger(&mut self, ledger: Option<ProgressLedger>) {
        self.ledger = ledger;
    }

    /// Keep only the position metadata needed by later progress assertions,
    /// independently of a settled clause's frozen report and evaluation.
    pub fn progress_tracker(&self) -> ClauseProgress {
        ClauseProgress::new(self)
    }

    /// The farthest offset a window aggregate of the clause reads back.
    fn window_reach(&self) -> Option<u64> {
        self.node
            .clause()
            .aggregates()
            .values()
            .filter_map(|aggregate| match &aggregate.window() {
                AggregateWindow::Positions { upper, .. } => Some(*upper),
                AggregateWindow::Duration(_) => None,
            })
            .max()
    }

    /// FR-820: advance the state by `position`.
    ///
    /// # Errors
    ///
    /// A cancelled call or a contradiction; the state is unchanged.
    #[implements("FR-643-AC-10", "FR-820-AC-2", "FR-820-AC-3")]
    pub fn advance(
        &mut self,
        position: AdmittedPosition<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Advance, ClauseRefusal> {
        self.advance_in(position, ctx)
    }

    /// [`Self::advance`] under the call's route context.
    fn advance_in(
        &mut self,
        position: AdmittedPosition<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Advance, ClauseRefusal> {
        let mut mark = self.mark_in(ctx, false)?;
        let result = self.advance_marked(position, ctx, &mut mark);
        if result.is_err() {
            self.restore(mark);
        }
        result
    }

    /// Advance under the monitor's retained transaction mark. The mark owns
    /// the seen and tape undo journals until the monitor commits or rolls back.
    #[implements("FR-643-AC-10", "FR-820-AC-2", "FR-820-AC-3", "FR-643-AC-29")]
    pub fn advance_marked(
        &mut self,
        mut position: AdmittedPosition<'_>,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        cancelled(ctx)?;
        if self.open.kind == ClauseTraceKind::Timed
            && self.timed_stamps.len() != self.seen.len().saturating_add(1)
        {
            return Err(refusal::fault("timed-advance-carries-an-exact-stamp"));
        }
        // FR-194: only a timestamped state evaluates absent valuations; any
        // other kind would drop or fingerprint them without reading them.
        if !position.absent.is_empty() && self.open.kind != ClauseTraceKind::Timestamped {
            return Err(refusal::fault("absent-valuations-need-a-timestamped-trace"));
        }
        let mut prepared_snapshot = match mark.prepared_snapshot.take() {
            Some(prepared) => prepared,
            None => self.prepare_snapshot_advance(&position, ctx, mark)?,
        };
        if self.reading == Reading::Streamed {
            return self.advance_streamed(position, ctx, mark);
        }
        #[cfg(feature = "test-support")]
        mark.tape_journal
            .reserve_append_with_test_failure(&mut self.tape, 1, mark.fail_tape_append_reservation)
            .map_err(tape_journal_refusal)?;
        #[cfg(not(feature = "test-support"))]
        mark.tape_journal
            .reserve_append(&mut self.tape, 1)
            .map_err(tape_journal_refusal)?;
        let index = self.position_count();
        self.fresh_snapshot = match &position.value {
            AdmittedValue::Snapshot(_) if self.reading == Reading::Snapshot => None,
            AdmittedValue::Snapshot(bytes) => {
                let fresh = !self.snapshots.contains_key(&position.reference);
                self.snapshots
                    .insert(position.reference.clone(), bytes.to_vec());
                fresh.then(|| position.reference.clone())
            }
            AdmittedValue::Sample(_) => None,
        };
        let mut absent = std::mem::take(&mut position.absent);
        absent.sort_unstable();
        absent.dedup();
        let fingerprint = if self.open.kind == ClauseTraceKind::Timestamped
            && self.reading == Reading::Observed
            && position.reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY
        {
            Some(
                super::temporal::sample_fingerprint_with_fallible(
                    &position.reference.identity,
                    &absent,
                )
                .map_err(fingerprint_refusal)?,
            )
        } else {
            None
        };
        let reference = match self.cite(index, position.reference, &absent, mark) {
            Ok(reference) => reference,
            Err(refusal) => return Err(refusal),
        };
        mark.seen_journal
            .push(
                &mut self.seen,
                Seen {
                    slot: index,
                    fingerprint,
                    reference,
                    stamp: position.stamp,
                    order_key: position.order_key,
                    absent,
                },
            )
            .map_err(journal_refusal)?;
        if self.open.kind == ClauseTraceKind::Timestamped
            && matches!(self.reading, Reading::Observed | Reading::Snapshot)
        {
            self.queue_pending_order(self.seen.len() - 1, mark)?;
        }
        self.newest_stamp = Some(
            self.newest_stamp
                .map_or(position.stamp, |stamp| stamp.max(position.stamp)),
        );
        let read = (|| {
            match position.value {
                AdmittedValue::Sample(sample) => self.read(index, sample, ctx, mark)?,
                AdmittedValue::Snapshot(_) if self.reading == Reading::Snapshot => {
                    if let Some(prepared) = prepared_snapshot.take() {
                        self.push_snapshot(
                            index,
                            prepared,
                            &mut mark.snapshot_bytes_journal,
                            &mut mark.snapshot_failed_journal,
                            &mut mark.snapshot_environment_journal,
                        )?;
                    }
                    // A `Timestamped` trace's positions are read once progress
                    // covers them, in canonical order (`order_covered`).
                    if self.open.kind != ClauseTraceKind::Timestamped {
                        self.read_pending(
                            index,
                            ctx,
                            &mut mark.tape_journal,
                            &mut mark.snapshot_bytes_journal,
                            &mut mark.snapshot_failed_journal,
                            &mut mark.snapshot_environment_journal,
                            false,
                        )?;
                    }
                }
                AdmittedValue::Snapshot(_) => {}
            }
            Ok(())
        })();
        let evaluated = read
            .and_then(|()| cancelled(ctx))
            .and_then(|()| self.evaluate(self.progress, false, ctx, mark));
        if evaluated.is_ok() {
            self.drop_position_window_samples(index, mark)?;
        }
        evaluated
    }

    /// Prepare snapshot admissions and every side-table append before a
    /// monitor advances any clause state.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub fn preflight_snapshot_marked(
        &mut self,
        position: &AdmittedPosition<'_>,
        ctx: &EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<(), ClauseRefusal> {
        let prepared = self.prepare_snapshot_advance(position, ctx, mark)?;
        mark.prepared_position_failure = prepared.as_ref().and_then(|prepared| {
            prepared
                .position_failure(self.position_count())
                .map(|(slot, failure)| (slot, Box::new(failure.clone())))
        });
        mark.prepared_snapshot = Some(prepared);
        Ok(())
    }

    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    fn prepare_snapshot_advance(
        &mut self,
        position: &AdmittedPosition<'_>,
        ctx: &EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<Option<snapshot::PreparedSnapshot>, ClauseRefusal> {
        match (&position.value, self.reading) {
            (AdmittedValue::Snapshot(bytes), Reading::Snapshot)
                if self.open.kind == ClauseTraceKind::Timestamped
                    || self.objects.failed.is_empty() =>
            {
                let from = self
                    .evaluated
                    .map_or(0, |(evaluated, _)| evaluated)
                    .min(self.seen.len());
                let pending_tail = self.seen.get(from..).unwrap_or_default();
                let insertion = if self.pending_order.len() == pending_tail.len() {
                    self.pending_order.partition_point(|source| {
                        !position_precedes_seen(position, &self.seen[*source])
                    })
                } else {
                    pending_tail
                        .iter()
                        .filter(|seen| !position_precedes_seen(position, seen))
                        .count()
                };
                let pending_scan_from =
                    (insertion < pending_tail.len()).then_some(from.saturating_add(insertion));
                let origin_override = self.open.kind == ClauseTraceKind::Timestamped
                    && self.identity_base == 0
                    && from == 0
                    && insertion == 0
                    && !self.seen.is_empty();
                let prepared = self.prepare_snapshot(
                    bytes,
                    ctx,
                    position,
                    origin_override,
                    pending_scan_from,
                )?;
                self.objects.bytes.reserve_one()?;
                let additional_failures = usize::from(prepared.failure.is_some())
                    .saturating_add(prepared.pending_failures.len());
                self.objects
                    .failed
                    .reserve_additional(additional_failures)?;
                #[cfg(feature = "test-support")]
                self.objects
                    .environments
                    .reserve_one_with_test_failure(mark.fail_snapshot_environment_reservation)?;
                #[cfg(not(feature = "test-support"))]
                self.objects.environments.reserve_one()?;
                mark.snapshot_bytes_journal
                    .reserve_edits(1)
                    .map_err(journal_refusal)?;
                mark.snapshot_failed_journal
                    .reserve_edits(additional_failures)
                    .map_err(journal_refusal)?;
                mark.snapshot_environment_journal
                    .reserve_edits(1)
                    .map_err(journal_refusal)?;
                Ok(Some(prepared))
            }
            _ => Ok(None),
        }
    }

    /// Maintain the canonical index for the unevaluated suffix. The ordinary
    /// monotone append inserts at the end; late rows move indices only.
    #[implements("FR-501-AC-20", "FR-501-AC-21", "FR-643-AC-29")]
    fn queue_pending_order(
        &mut self,
        index: usize,
        mark: &mut ClauseMark,
    ) -> Result<(), ClauseRefusal> {
        let from = self.evaluated.map_or(0, |(seen, _)| seen).min(index);
        let expected = index.saturating_sub(from);
        if self.pending_order.len() != expected {
            if !self.pending_order.is_empty() {
                return Err(refusal::fault("pending-order-index-matches-tail"));
            }
            let requested = expected.saturating_mul(std::mem::size_of::<usize>());
            self.pending_order
                .try_reserve_exact(expected)
                .map_err(|_| allocation_refusal(requested))?;
            self.pending_order.extend(from..index);
            self.pending_order.sort_unstable_by(|left, right| {
                canonical_order(&self.seen[*left], &self.seen[*right]).then_with(|| left.cmp(right))
            });
            self.pending_identity = self
                .pending_order
                .iter()
                .enumerate()
                .all(|(offset, position)| *position == from + offset);
            self.pending_requires_full_normalization = !self.pending_identity;
            self.pending_swaps_dirty = !self.pending_identity;
        }
        let insertion = self.pending_order.partition_point(|other| {
            canonical_order(&self.seen[*other], &self.seen[index])
                .then_with(|| other.cmp(&index))
                .is_le()
        });
        let was_end = insertion == self.pending_order.len();
        mark.pending_order_journal
            .insert(&mut self.pending_order, insertion, index)
            .map_err(journal_refusal)?;
        if !was_end {
            self.pending_identity = false;
            self.pending_swaps_dirty = true;
            let dirty = from.saturating_add(insertion);
            self.pending_dirty_from = Some(
                self.pending_dirty_from
                    .map_or(dirty, |previous| previous.min(dirty)),
            );
            if self.reading == Reading::Snapshot {
                let dirty = self
                    .streamed_identities
                    .len()
                    .saturating_add(from)
                    .saturating_add(insertion);
                self.snapshot_prune_cursor = self.snapshot_prune_cursor.min(dirty);
            }
            if self.identity_base == 0
                && from == 0
                && insertion == 0
                && self.reading == Reading::Snapshot
            {
                self.objects.over = None;
                self.objects.provisional_reads.rows.clear();
            }
            let dirty = self
                .identity_base
                .saturating_add(u64::try_from(from.saturating_add(insertion)).unwrap_or(u64::MAX));
            self.objects.provisional_read_watermark =
                pending_read_dirty_watermark(self.objects.provisional_read_watermark, dirty);
        }
        if let Some(cache) = self.provisional_trace.borrow_mut().as_mut() {
            cache.dirty_from = cache.dirty_from.min(from.saturating_add(insertion));
        }
        Ok(())
    }

    /// Prepare the pending-tail permutation once after a late insertion.
    /// End-only appends keep the old swaps valid because the new row remains
    /// at the end of canonical order.
    #[implements("FR-501-AC-20", "FR-643-AC-29")]
    fn prepare_pending_swaps(&mut self, from: usize, tail_len: usize) -> Result<(), ClauseRefusal> {
        let mut journal = fsl_replay_base::transactions::VecJournal::new(&self.seen);
        let prepared = if self.pending_requires_full_normalization {
            journal.prepare_permutation(&self.seen, from..from + tail_len, &self.pending_order)
        } else {
            let destination = self
                .pending_dirty_from
                .map(|dirty| dirty.saturating_sub(from))
                .filter(|destination| *destination < tail_len)
                .ok_or_else(|| refusal::fault("pending-insertion-rank-is-recorded"))?;
            journal.prepare_move_to(
                &self.seen,
                from..from + tail_len,
                tail_len.saturating_sub(1),
                destination,
            )
        }
        .map_err(journal_refusal)?;
        let swaps = prepared.swaps();
        let requested = swaps
            .len()
            .saturating_mul(std::mem::size_of::<(usize, usize)>());
        self.pending_swaps
            .try_reserve_exact(swaps.len().saturating_sub(self.pending_swaps.len()))
            .map_err(|_| allocation_refusal(requested))?;
        self.pending_swaps.clear();
        self.pending_swaps.extend_from_slice(swaps);
        self.pending_swaps_dirty = false;
        Ok(())
    }

    /// Advance a timed clause with the observation's exact stamp.
    ///
    /// # Errors
    /// A cancelled or refused evaluation leaves the state unchanged.
    #[implements("FR-643-AC-10", "FR-643-AC-4", "FR-643-AC-29")]
    pub fn advance_timed(
        &mut self,
        position: AdmittedPosition<'_>,
        stamp: ExactRational,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Advance, ClauseRefusal> {
        if self.open.kind != ClauseTraceKind::Timed {
            return Err(refusal::fault("timed-stamp-needs-timed-state"));
        }
        let mut mark = self.mark_in(ctx, false)?;
        let result = self.advance_timed_marked(position, stamp, ctx, &mut mark);
        if result.is_err() {
            self.restore(mark);
        }
        result
    }

    /// Advance a timed clause under a monitor-owned transaction mark.
    #[implements("FR-643-AC-10", "FR-643-AC-4", "FR-643-AC-29")]
    pub fn advance_timed_marked(
        &mut self,
        position: AdmittedPosition<'_>,
        stamp: ExactRational,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        if self.open.kind != ClauseTraceKind::Timed {
            return Err(refusal::fault("timed-stamp-needs-timed-state"));
        }
        self.timed_stamps.push(stamp);
        // A newer observation covers the old boundary strictly, without
        // claiming that all observations at the new stamp are recorded.
        self.through = None;
        self.advance_marked(position, ctx, mark)
    }

    /// Read the timed prefix under a new completeness boundary.
    ///
    /// # Errors
    /// A cancelled or refused evaluation leaves the state unchanged.
    #[implements("FR-643-AC-10", "FR-643-AC-4")]
    pub fn assert_through(
        &mut self,
        through: ExactRational,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Advance, ClauseRefusal> {
        if self.open.kind != ClauseTraceKind::Timed {
            return Err(refusal::fault("through-needs-timed-state"));
        }
        cancelled(ctx)?;
        let mut mark = self.mark_in(ctx, true)?;
        self.through = Some(through);
        match self.evaluate(None, false, ctx, &mut mark) {
            Ok(advance) => Ok(advance),
            Err(refusal) => {
                self.restore(mark);
                Err(refusal)
            }
        }
    }

    /// FR-330-AC-18, FR-643 "Retained state": whether the state cites each
    /// record sample by its index as it arrives, holding a sample's text only
    /// while it holds the sample by value. A `Timestamped` observed state
    /// names a sample by its text until progress covers it, because the
    /// sample's value orders it among the positions of its stamp (FR-501
    /// "Canonical order"); [`Self::order_covered`] then cites it by index.
    /// A snapshot is cited by its labels, and the values reading holds every
    /// position by value.
    fn indexed(&self) -> bool {
        match self.reading {
            Reading::Subject | Reading::Streamed | Reading::Refused => true,
            Reading::Observed => self.open.kind != ClauseTraceKind::Timestamped,
            Reading::Values => self.bounded_future_capture_samples(),
            Reading::Snapshot => false,
        }
    }

    /// Whether a streamed state also reads each sample into its letter: FR-504's
    /// open-scope reading of a fixed-sample clause (`decided`) is carried over
    /// the letters, as the trace-subject reading's is.
    fn lettered(&self) -> bool {
        self.reading == Reading::Streamed
            && self.node.clause().profile() == TemporalProfile::FixedSampleFalseExtension
    }

    fn finite_record_tape(&self) -> bool {
        self.open.kind == ClauseTraceKind::Finite
            && (self.reading == Reading::Subject || self.lettered())
    }

    /// A closed future-only activation leaves no value that a newer
    /// activation can read. Sample identities have a separate retention window.
    fn bounded_future_capture_samples(&self) -> bool {
        let clause = self.node.clause();
        self.evidence_limit.is_some()
            && self.open.kind == ClauseTraceKind::Finite
            && self.reading == Reading::Values
            && self.open.over.is_none()
            && matches!(clause.over().1, ValueType::Composite(_))
            && clause.profile().is_bounded()
            && Self::future_capture_activations(self.node)
    }

    fn future_capture_activations(node: &CheckedTemporalClauseNode) -> bool {
        matches!(node.clause().activation(), Activation::Each { .. }) && Self::future_formula(node)
    }

    fn timed_capture_frontier(node: &CheckedTemporalClauseNode) -> bool {
        let formula = node.clause().formula();
        (matches!(node.clause().activation(), Activation::Each { .. })
            || matches!(
                formula.nodes().get(formula.root().index()),
                Some(FormulaNode::Unary {
                    operator: UnaryTemporal::Always,
                    ..
                })
            ))
            && Self::future_formula(node)
    }

    fn future_formula(node: &CheckedTemporalClauseNode) -> bool {
        let clause = node.clause();
        clause.formula().nodes().iter().all(|node| {
            !matches!(
                node,
                FormulaNode::Aggregate
                    | FormulaNode::Unary {
                        operator: UnaryTemporal::Once | UnaryTemporal::Historically,
                        ..
                    }
                    | FormulaNode::Binary {
                        operator: BinaryTemporal::Since | BinaryTemporal::Triggered,
                        ..
                    }
            )
        })
    }

    fn timed_local_captures(&self) -> bool {
        self.open.kind == ClauseTraceKind::Timed
            && self.observed_captures()
            && Self::timed_capture_frontier(self.node)
    }

    fn progress_local_captures(&self) -> bool {
        self.open.kind.carries_progress()
            && self.observed_captures()
            && Self::future_capture_activations(self.node)
    }

    fn observed_captures(&self) -> bool {
        !self.node.clause().captures().is_empty()
            && matches!(self.reading, Reading::Observed | Reading::Snapshot)
    }

    pub(super) fn timed_origin_captures(&self) -> bool {
        self.timed_local_captures() && matches!(self.node.clause().activation(), Activation::Origin)
    }

    /// The identity the state keeps for the position `index` the caller names
    /// `reference`: its index, keeping the sample's text while it is held, for
    /// an indexed state.
    #[implements(
        "FR-501-AC-18",
        "FR-501-AC-19",
        "FR-501-AC-20",
        "FR-501-AC-21",
        "FR-643-AC-29"
    )]
    #[ix_trace_rs::string_edge]
    fn cite(
        &mut self,
        index: u64,
        reference: DocumentRef,
        absent: &[u64],
        mark: &mut ClauseMark,
    ) -> Result<DocumentRef, ClauseRefusal> {
        if !self.indexed() || reference.authority != fsl_replay_spine::spine::SAMPLE_AUTHORITY {
            return Ok(reference);
        }
        // FR-993: a progress-carrying trace's ledger entry carries the
        // sample's content fingerprint beside its index.
        let fingerprint = if self.open.kind.carries_progress() {
            Some(
                super::temporal::sample_fingerprint_with(&reference.identity, absent)
                    .map_err(ClauseRefusal::Fault)?,
            )
        } else {
            None
        };
        let cited = sample_index(index, fingerprint.as_deref());
        // A refused run reads no sample, so its text is never needed.
        if self.reading != Reading::Refused {
            let slot = self.position_slot(index);
            self.texts
                .insert_journaled(&mut mark.text_journal, slot, reference.identity)?;
        }
        Ok(cited)
    }

    /// FR-820: advance a streamed reading by `position`. The sample is read
    /// once into the stream, which keeps no position by value; only a
    /// position whose reading stopped is held, so each report reads its stop
    /// again.
    #[implements("FR-643-AC-12", "FR-820-AC-3")]
    fn advance_streamed(
        &mut self,
        position: AdmittedPosition<'_>,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        mark.tape_journal
            .reserve_append(&mut self.tape, 1)
            .map_err(tape_journal_refusal)?;
        let index = self.position_count();
        if index == u64::MAX {
            return Err(refusal::fault("position-count-in-u64"));
        }
        let AdmittedValue::Sample(sample) = position.value else {
            return Err(refusal::fault("streamed-position-is-a-sample"));
        };
        let mut stream = self.stream.clone();
        // The position at which the reading first stops is held by value;
        // the sample moves there once every read of it is done.
        let mut stops_here = false;
        let mut stop_text = None;
        let mut undefined = None;
        if let Some(carried) = stream.as_mut() {
            // A stop of the call is its refusal: the state is unchanged.
            let read = push_sample(self.package, self.node, carried, &sample, ctx)
                .map_err(refusal::stream)?;
            if !read.is_empty() && self.stop.is_none() {
                stops_here = true;
                if self.indexed() {
                    stop_text = Some(position.reference.identity.clone());
                }
            }
            if carried.tracks_breaches() {
                undefined = read.undefined;
            }
        }
        let mut held_text = None;
        let mut letter = None;
        if self.lettered() {
            let entry = read_sample_letter(self.package, self.node, &sample, ctx)
                .map_err(refusal::letter)?;
            // A sample the letter did not reduce is held, and its text with it.
            if matches!(entry, TapeEntry::Held(_)) {
                held_text = Some(position.reference.identity.clone());
            }
            letter = Some(entry);
        }
        let fresh_stop = stops_here.then_some((index, sample));
        // A streamed reading reads a `Finite` trace, which carries no ledger.
        let reference = if self.indexed() {
            sample_index(index, None)
        } else {
            position.reference
        };
        let open_window = self.open_window.borrow().clone();
        let tape = self.tape.len();
        if let Some(entry) = letter {
            self.tape.push(entry);
        }
        self.push_streamed_identity(Seen {
            slot: index,
            fingerprint: None,
            reference,
            stamp: position.stamp,
            order_key: position.order_key,
            absent: Vec::new(),
        });
        let unwind = |state: &mut Self, refusal: ClauseRefusal| {
            if state.identity_limit.is_some() && !state.lettered() {
                state.streamed_identities.pop_back();
            } else {
                state.seen.pop();
            }
            state.tape.truncate(tape);
            state.open_window.replace(open_window.clone());
            Err(refusal)
        };
        let stop = fresh_stop.as_ref().or(self.stop.as_ref());
        let report = match self.streamed_report(stream.as_mut(), stop, ctx) {
            Ok(report) => report,
            Err(refusal) => return unwind(self, refusal),
        };
        let report = match construction_result(report) {
            Ok(report) => report,
            Err(refusal) => return unwind(self, refusal),
        };
        let decided = cancelled(ctx).and_then(|()| {
            if self.stream_following {
                Ok(None)
            } else {
                self.decided(&report, None, ctx)
            }
        });
        let decided = match decided {
            Ok(decided) => decided,
            Err(refusal) => return unwind(self, refusal),
        };
        let mut advance = finish_advance(report, decided);
        if let Some(stream) = &mut stream {
            self.positional_breaches(stream.take_breaches(), &mut advance);
            advance.finished = stream.breach_tracking_finished();
        }
        if let Some(undefined) = undefined {
            advance
                .breaches
                .push(Arc::new(self.undefined_breach(undefined, ctx)));
        }
        self.stream = stream;
        if let Some(fresh) = fresh_stop {
            self.stop = Some(fresh);
        }
        if let (Some((at, _)), Some(text)) = (self.stop.as_ref(), stop_text) {
            let slot = self.position_slot(*at);
            self.texts
                .insert_journaled(&mut mark.text_journal, slot, text)?;
        }
        if let Some(text) = held_text {
            let slot = self.position_slot(index);
            self.texts
                .insert_journaled(&mut mark.text_journal, slot, text)?;
        }
        self.report = Arc::clone(&advance.report);
        self.evaluated = Some((self.seen.len(), None));
        Ok(advance)
    }

    /// FR-330's report over the positions seen, from the stream's outcome.
    fn streamed_report(
        &self,
        mut stream: Option<&mut ClauseStream>,
        stop: Option<&(u64, Value)>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ClauseRunReport, ClauseRefusal> {
        let result = match stream.as_deref_mut() {
            Some(stream) => stream.outcome(ctx),
            None => Err(fsl_eval::temporal::TemporalRefusal::Fault(
                InternalFault::new("clause-state", "streamed-state-has-its-stream"),
            )),
        };
        if self.stream_following
            && matches!(
                &result,
                Ok(TemporalOutcomeView::Owned(
                    TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_)
                ))
            )
        {
            // Per-activation outcomes are published from the carried queue.
            // There is no need to build the frozen primary's prefix again.
            return Ok(pending_report());
        }
        let read = stop
            .map(|(index, sample)| read_sample_stop(self.package, self.node, sample, *index, ctx))
            .unwrap_or_default();
        let inactive = stream.as_deref().is_some_and(ClauseStream::inactive)
            && matches!(
                result,
                Ok(TemporalOutcomeView::Owned(TemporalOutcome::Holds))
            );
        let observed = ObservedRun {
            inactive,
            result,
            stopped: read.stopped,
            undefined: read.undefined,
            decisive: None,
            captures: Vec::new(),
        };
        let monitor = self.monitor_prefix(
            observed
                .undefined
                .as_ref()
                .map(|first| first.position.index()),
        );
        // The trace lists every position seen; its identities are copied
        // once, for the report's counterexample.
        let mut report = streamed_sample_report(
            self.package,
            self.open.sources,
            self.node,
            observed,
            ClauseRunUsage::default(),
            ctx,
            monitor,
            || {
                TraceInput::Finite(
                    self.retained_evidence(0)
                        .map(|position| position.reference.clone())
                        .collect(),
                )
            },
        );
        if let Some(at) = stream.as_deref().and_then(ClauseStream::violated) {
            if fsl_eval::temporal::observed_root_atom(self.node.clause()).is_some() {
                super::trace_subject::observed_root_decisive(self.node, &mut report, at, ctx);
            }
        }
        Ok(report)
    }

    /// Read the sample at `index` into its letter, and drop the samples no
    /// window still reads.
    fn read(
        &mut self,
        index: u64,
        sample: Value,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<(), ClauseRefusal> {
        match self.reading {
            Reading::Values | Reading::Streamed | Reading::Snapshot | Reading::Refused => {}
            Reading::Observed => {
                let entry = if index == 0 && self.timed_origin_captures() {
                    TapeEntry::Held(
                        fsl_eval::temporal::share_value(ctx, &sample).map_err(refusal::letter)?,
                    )
                } else {
                    read_sample_letter(self.package, self.node, &sample, ctx)
                        .map_err(refusal::letter)?
                };
                // A sample read into its letter is not held, nor its text.
                if matches!(entry, TapeEntry::Read(_)) {
                    let slot = self.position_slot(index);
                    self.texts.remove_journaled(&mut mark.text_journal, &slot)?;
                }
                self.tape.push(entry);
            }
            Reading::Subject => {
                self.values.insert(index, sample);
                let reach = self.window_reach();
                self.push_subject(index, reach, ctx)?;
                let read = read_subject_letter(
                    self.package,
                    self.node,
                    SubjectSamples::Tape {
                        tape: &self.tape,
                        values: &self.values,
                        captures: &self.captures,
                        len: index.saturating_add(1),
                    },
                    index,
                    self.open.limits.max_window_values,
                    ctx,
                )
                .map_err(refusal::letter)?;
                match read {
                    Some((letter, captures)) => {
                        if let (0, Some(captures)) = (index, captures) {
                            self.captures = captures;
                        }
                        self.tape.push(TapeEntry::Read(letter));
                    }
                    None => {
                        // The run reads this sample again, and an aggregate
                        // there reads its window: both stay held.
                        let from = index.saturating_sub(reach.unwrap_or(0));
                        self.pinned.extend(from..=index);
                        if let Some(sample) = self.values.get(&index) {
                            let held = fsl_eval::temporal::share_value(ctx, sample)
                                .map_err(refusal::letter)?;
                            self.tape.push(TapeEntry::Held(held));
                        }
                    }
                }
                // The window of the newest position stays held: the next
                // position's aggregates read all of it but its oldest sample.
                let keep_from = match reach {
                    Some(reach) => index.saturating_sub(reach),
                    None => index.saturating_add(1),
                };
                let pinned = &self.pinned;
                self.values
                    .retain(|position, _| *position >= keep_from || pinned.contains(position));
                let values = &self.values;
                for (offset, position) in self
                    .streamed_identities
                    .iter()
                    .chain(self.seen.iter())
                    .enumerate()
                {
                    let logical = self
                        .identity_base
                        .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                    if !values.contains_key(&logical) {
                        self.texts
                            .remove_journaled(&mut mark.text_journal, &position.slot)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// A progressed event-position aggregate has an immutable past window.
    #[implements("FR-820-AC-2")]
    fn position_windows(&self) -> bool {
        self.reading == Reading::Observed
            && self.open.kind == ClauseTraceKind::Progressed
            && self.node.clause().profile() == TemporalProfile::EventPositionFalseExtension
            && self.window_reach().is_some()
    }

    /// The sampled aggregate routes whose value reader supplies a finite
    /// past-window frontier.
    fn progress_record_aggregates(&self) -> bool {
        let clause = self.node.clause();
        self.reading == Reading::Observed
            && clause.captures().is_empty()
            && !clause.aggregates().is_empty()
            && (self.position_windows()
                || self.open.kind == ClauseTraceKind::Timestamped
                    && clause.horizon().is_some()
                    && clause.aggregates().values().all(|aggregate| {
                        matches!(aggregate.window(), AggregateWindow::Duration(_))
                    }))
    }

    /// Drop window members only after the call succeeds: a refused or cancelled
    /// call must leave the preceding tape's values available for rollback.
    #[implements("FR-820-AC-2", "FR-820-AC-3", "FR-643-AC-29")]
    fn drop_position_window_samples(
        &mut self,
        index: u64,
        mark: &mut ClauseMark,
    ) -> Result<(), ClauseRefusal> {
        if !self.position_windows() {
            return Ok(());
        }
        let keep_from = index.saturating_sub(self.window_reach().unwrap_or(0));
        let base = self.tape.position_base();
        let dropped: Vec<_> = self
            .tape
            .entries()
            .iter()
            .take(
                usize::try_from(keep_from)
                    .unwrap_or(usize::MAX)
                    .saturating_sub(base),
            )
            .enumerate()
            .filter(|(_, entry)| matches!(entry, TapeEntry::Anchored(..)))
            .map(|(position, _)| base.saturating_add(position))
            .collect();
        for position in dropped {
            if let Some(TapeEntry::Anchored(_, letter)) =
                self.tape.entry(u64::try_from(position).unwrap_or(u64::MAX))
            {
                let letter = letter.clone();
                mark.tape_journal
                    .replace(&mut self.tape, position, TapeEntry::Read(letter))
                    .map_err(tape_journal_refusal)?;
                let logical = u64::try_from(position).unwrap_or(u64::MAX);
                let slot = self.position_slot(logical);
                self.texts.remove_journaled(&mut mark.text_journal, &slot)?;
            }
        }
        Ok(())
    }

    /// FR-820: read the sample at `index`, which `values` holds, into the
    /// trace-subject stream, keep the atom values its decisive
    /// aggregate may still read, and pin the window of a position at which the
    /// reading stopped, so the stop is read again from the state's bytes.
    fn push_subject(
        &mut self,
        index: u64,
        reach: Option<u64>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let Some(stream) = self.stream.as_mut() else {
            return Ok(());
        };
        let stopped = stream.stopped();
        match push_subject_sample(
            self.package,
            self.node,
            stream,
            &self.values,
            &self.captures,
            self.open.limits.max_window_values,
            ctx,
        ) {
            Ok(read) => {
                if let Some(captures) = read.captures {
                    self.captures = captures;
                }
                if read.undefined_atom.is_some() {
                    self.undefined_atom = read.undefined_atom;
                }
                if stream.tracks_breaches() {
                    self.fresh_undefined.clone_from(&read.first_undefined);
                }
                if self.first_undefined.is_none() {
                    self.first_undefined = read.first_undefined;
                }
                if let Some((lower, upper)) = decisive_reach(self.node) {
                    self.atom_values.extend(read.atom_values);
                    let from = index.saturating_sub(upper);
                    let decided = stream
                        .violated()
                        .map(|at| (at.saturating_add(lower), at.saturating_add(upper)));
                    self.atom_values.retain(|(_, position), _| {
                        *position >= from
                            || decided
                                .is_some_and(|(start, end)| *position >= start && *position <= end)
                    });
                }
                if stopped.is_none() && stream.stopped() == Some(index) {
                    let from = index.saturating_sub(reach.unwrap_or(0));
                    self.pinned.extend(from..=index);
                }
            }
            // A stop of the call is its refusal: the state is unchanged.
            Err(stop) => return Err(refusal::stream(stop)),
        }
        Ok(())
    }

    /// FR-330-AC-17's report over the positions seen, from the trace-subject
    /// stream's outcome.
    fn subject_stream_report(&mut self, ctx: &mut EvalContext<'_>) -> ClauseRunReport {
        let result = match &mut self.stream {
            Some(stream) => stream.outcome(ctx),
            None => Err(fsl_eval::temporal::TemporalRefusal::Fault(
                InternalFault::new("clause-state", "subject-state-has-its-stream"),
            )),
        };
        let inactive = self.stream.as_ref().is_some_and(ClauseStream::inactive)
            && matches!(
                result,
                Ok(TemporalOutcomeView::Owned(TemporalOutcome::Holds))
            );
        if self.stream_following
            && matches!(
                result,
                Ok(TemporalOutcomeView::Owned(
                    TemporalOutcome::Violated { .. } | TemporalOutcome::Undefined(_)
                ))
            )
        {
            return pending_report();
        }
        let mut report = subject_report(
            self.node,
            result,
            inactive,
            self.undefined_atom,
            &self.atom_values,
            ClauseRunUsage::default(),
            ctx,
        );
        if matches!(
            report.disposition,
            ClauseDisposition::Temporal(
                TemporalVerdict::Violated { .. } | TemporalVerdict::Undefined { .. }
            )
        ) {
            let trace = TraceInput::Finite(
                self.retained_evidence(0)
                    .map(|position| position.reference.clone())
                    .collect(),
            );
            let prefix = self.monitor_prefix(
                self.first_undefined
                    .as_ref()
                    .map(|value| value.position.index()),
            );
            with_subject_counterexample_from(
                self.node,
                &trace,
                &mut report,
                self.first_undefined.clone(),
                prefix,
            );
        }
        report
    }

    /// FR-820: advance the state by a progress assertion, with no position.
    ///
    /// # Errors
    ///
    /// A cancelled call or a contradiction; the state is unchanged.
    pub fn assert_progress(
        &mut self,
        progress: &ProgressAssertion,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Advance, ClauseRefusal> {
        cancelled(ctx)?;
        let mut mark = self.mark_in(ctx, true)?;
        match self.assert_progress_marked(progress, ctx, &mut mark) {
            Ok(advance) => Ok(advance),
            Err(refusal) => {
                self.restore(mark);
                Err(refusal)
            }
        }
    }

    /// Apply progress under the surrounding monitor transaction mark.
    /// The caller retains the mark until the whole monitor call commits.
    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    pub fn assert_progress_marked(
        &mut self,
        progress: &ProgressAssertion,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        cancelled(ctx)?;
        let advance = match self.evaluate(Some(*progress), true, ctx, mark) {
            Ok(advance) => advance,
            Err(refusal) => return Err(refusal),
        };
        self.progress = Some(*progress);
        Ok(advance)
    }

    /// FR-820: the trace of the first `seen` positions as `shape` names them
    /// (`shape` lists no position), kept in `cell` between runs so a run
    /// lists only the positions added since the last one. A carried listing
    /// that is not a prefix of the positions seen is listed again.
    #[implements("FR-643-AC-10")]
    fn carried_trace<'c>(
        &self,
        cell: &'c RefCell<Option<TraceInput>>,
        seen: usize,
        mut shape: TraceInput,
        ctx: &EvalContext<'_>,
    ) -> Result<std::cell::Ref<'c, TraceInput>, ClauseRefusal> {
        let positions = self.seen.get(..seen).unwrap_or(&self.seen);
        {
            let mut held = cell.borrow_mut();
            match (&mut shape, held.take()) {
                (
                    TraceInput::Progressed { trace: list, .. },
                    Some(TraceInput::Progressed { trace: kept, .. }),
                )
                | (TraceInput::Finite(list), Some(TraceInput::Finite(kept))) => *list = kept,
                (
                    TraceInput::Timestamped {
                        observations: list, ..
                    },
                    Some(TraceInput::Timestamped {
                        observations: kept, ..
                    }),
                ) => *list = kept,
                (
                    TraceInput::Timed { prefix: list, .. },
                    Some(TraceInput::Timed { prefix: kept, .. }),
                ) => *list = kept,
                _ => {}
            }
            let prefix = |listed: usize, same: &dyn Fn(usize) -> bool| {
                if listed <= positions.len() && listed.checked_sub(1).is_none_or(same) {
                    listed
                } else {
                    0
                }
            };
            match &mut shape {
                TraceInput::Progressed { trace: list, .. } | TraceInput::Finite(list) => {
                    let keep = prefix(list.len(), &|at| {
                        list.get(at) == positions.get(at).map(|p| &p.reference)
                    });
                    list.truncate(keep);
                    list.extend(
                        positions
                            .get(keep..)
                            .unwrap_or(&[])
                            .iter()
                            .map(|p| p.reference.clone()),
                    );
                }
                TraceInput::Timestamped {
                    observations,
                    window,
                    ..
                } => {
                    // FR-194: the observations the state holds name the atoms
                    // they hold no valuation of.
                    window.missing_valuations = positions
                        .iter()
                        .enumerate()
                        .flat_map(|(index, position)| {
                            position
                                .absent
                                .iter()
                                .map(move |atom| TimestampedMissingValuation {
                                    position: self
                                        .identity_base
                                        .saturating_add(u64::try_from(index).unwrap_or(u64::MAX)),
                                    atom: *atom,
                                })
                        })
                        .collect();
                    let keep = prefix(observations.len(), &|at| match (
                        observations.get(at),
                        positions.get(at),
                    ) {
                        (Some(listed), Some(position)) => {
                            listed.document == position.reference
                                && listed.stamp == position.stamp
                                && listed.order_key == position.order_key
                        }
                        _ => false,
                    });
                    observations.truncate(keep);
                    observations.extend(positions.get(keep..).unwrap_or(&[]).iter().map(
                        |position| TimestampedObservation {
                            document: position.reference.clone(),
                            stamp: position.stamp,
                            order_key: position.order_key.clone(),
                        },
                    ));
                }
                TraceInput::Timed { prefix, .. } => {
                    // The listed positions stay while the last of them is
                    // still the state's position at its place; the rest are
                    // listed again.
                    let listed = prefix.len();
                    let last_is_current = match listed.checked_sub(1) {
                        None => true,
                        Some(at) => {
                            match (prefix.get(at), positions.get(at), self.timed_stamps.get(at)) {
                                (Some(kept), Some(position), Some(stamp)) => {
                                    kept.document == position.reference
                                        && kept.stamp == timed_value(*stamp, ctx)?
                                }
                                _ => false,
                            }
                        }
                    };
                    let keep = if listed <= positions.len() && last_is_current {
                        listed
                    } else {
                        0
                    };
                    prefix.truncate(keep);
                    for (position, stamp) in positions.iter().zip(&self.timed_stamps).skip(keep) {
                        prefix.push(TimedObservation {
                            document: position.reference.clone(),
                            stamp: timed_value(*stamp, ctx)?,
                        });
                    }
                }
                TraceInput::Lasso { .. } | TraceInput::Model { .. } => {}
            }
            *held = Some(shape);
        }
        std::cell::Ref::filter_map(cell.borrow(), Option::as_ref)
            .map_err(|_| refusal::fault("carried-trace-is-held"))
    }

    /// The provisional timestamped trace is a derived cache over stable
    /// pending-order indices. A monotone append adds one observation; a late
    /// insertion invalidates only the canonical suffix it shifts.
    #[implements("FR-501-AC-20", "FR-501-AC-21", "FR-643-AC-29")]
    fn provisional_timestamped_trace(
        &mut self,
        assertion: ProgressAssertion,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let seen = self.seen.len();
        let from = self.evaluated.map_or(0, |(count, _)| count).min(seen);
        let expected = seen.saturating_sub(from);
        if self.pending_order.len() != expected {
            if !self.pending_order.is_empty() {
                return Err(refusal::fault("pending-order-index-matches-tail"));
            }
            let requested = expected.saturating_mul(std::mem::size_of::<usize>());
            self.pending_order
                .try_reserve_exact(expected)
                .map_err(|_| allocation_refusal(requested))?;
            self.pending_order.extend(from..seen);
            self.pending_order.sort_unstable_by(|left, right| {
                canonical_order(&self.seen[*left], &self.seen[*right]).then_with(|| left.cmp(right))
            });
            self.pending_identity = self
                .pending_order
                .iter()
                .enumerate()
                .all(|(offset, position)| *position == from + offset);
            self.pending_requires_full_normalization = !self.pending_identity;
            self.pending_swaps_dirty = !self.pending_identity;
        }
        let mut cached = self.provisional_trace.borrow_mut();
        if cached.is_none() {
            *cached = Some(ProvisionalTraceCache {
                trace: self.trace_shape(assertion, ctx)?,
                dirty_from: 0,
                canonical_identities: Vec::new(),
                preview: None,
            });
        }
        let cache = cached
            .as_mut()
            .ok_or_else(|| refusal::fault("provisional-trace-cache-is-present"))?;
        let TraceInput::Timestamped {
            progress, window, ..
        } = &mut cache.trace
        else {
            return Err(refusal::fault("provisional-trace-is-timestamped"));
        };
        let dirty = cache.dirty_from.min(seen);
        let retained_preview_end = |preview: &CarriedWindow| {
            preview
                .provisional_len()
                .and_then(|end| end.checked_sub(usize::try_from(self.identity_base).ok()?))
        };
        if *progress != assertion
            || cache.preview.as_ref().is_some_and(|preview| {
                retained_preview_end(preview).is_none_or(|end| {
                    end > dirty || end == 0 || end >= seen || {
                        // Equal stamps can extend a zero-width window, even when
                        // the caller supplied a key that sorts after every peer.
                        let prior = self.provisional_source_index(from, end - 1);
                        let next = self.provisional_source_index(from, end);
                        self.seen[prior].stamp >= self.seen[next].stamp
                    }
                })
            })
        {
            cache.preview = None;
        }
        *progress = assertion;
        let projection_keep = cache
            .canonical_identities
            .partition_point(|(at, _)| *at < dirty);
        cache.canonical_identities.truncate(projection_keep);

        let missing = &mut window.missing_valuations;
        let missing_keep = missing.partition_point(|entry| {
            entry.position
                < self
                    .identity_base
                    .saturating_add(u64::try_from(dirty).unwrap_or(u64::MAX))
        });
        missing.truncate(missing_keep);
        let mut missing_additional = 0_usize;
        let mut projected_additional = 0_usize;
        for offset in dirty..seen {
            let source = self.provisional_source_index(from, offset);
            let position = self
                .seen
                .get(source)
                .ok_or_else(|| refusal::fault("provisional-order-index-in-seen"))?;
            missing_additional = missing_additional.saturating_add(position.absent.len());
            let absolute = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            if position.reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY
                && !indexed_sample(&position.reference).is_some_and(|(index, fingerprint)| {
                    index == absolute && fingerprint == position.fingerprint.as_deref()
                })
            {
                projected_additional = projected_additional.saturating_add(1);
            }
        }
        if projected_additional != 0 {
            cache
                .canonical_identities
                .try_reserve(projected_additional)
                .map_err(|_| {
                    allocation_refusal(projected_additional.saturating_mul(std::mem::size_of::<(
                        usize,
                        String,
                    )>(
                    )))
                })?;
        }
        missing.try_reserve(missing_additional).map_err(|_| {
            allocation_refusal(
                missing_additional
                    .saturating_mul(std::mem::size_of::<TimestampedMissingValuation>()),
            )
        })?;
        for offset in dirty..seen {
            let source = self.provisional_source_index(from, offset);
            let position = self
                .seen
                .get(source)
                .ok_or_else(|| refusal::fault("provisional-order-index-in-seen"))?;
            let absolute = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            if position.reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY
                && !indexed_sample(&position.reference).is_some_and(|(index, fingerprint)| {
                    index == absolute && fingerprint == position.fingerprint.as_deref()
                })
            {
                let fingerprint = position
                    .fingerprint
                    .as_deref()
                    .ok_or_else(|| refusal::fault("timestamped-sample-fingerprint-is-cached"))?;
                let identity = fallible_sample_identity(absolute, fingerprint)?;
                cache.canonical_identities.push((offset, identity));
            }
            let logical = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            missing.extend(
                position
                    .absent
                    .iter()
                    .map(|atom| TimestampedMissingValuation {
                        position: logical,
                        atom: *atom,
                    }),
            );
        }
        cache.dirty_from = seen;
        #[cfg(feature = "test-support")]
        if fsl_replay_base::transactions::capacity_profile_enabled() {
            let outer_bytes = cache
                .canonical_identities
                .capacity()
                .saturating_mul(std::mem::size_of::<(usize, String)>());
            let payload_bytes = cache
                .canonical_identities
                .iter()
                .map(|(_, identity)| identity.capacity())
                .fold(0_usize, usize::saturating_add);
            fsl_replay_base::transactions::record_canonical_identity_capacity(
                outer_bytes,
                payload_bytes,
            );
        }
        drop(cached);
        Ok(())
    }

    fn provisional_source_index(&self, from: usize, output: usize) -> usize {
        if output < from {
            output
        } else {
            self.pending_order
                .get(output - from)
                .copied()
                .unwrap_or(usize::MAX)
        }
    }

    /// The trace of the first `seen` positions under `assertion`, as the
    /// report's run reads it.
    fn trace_of(
        &self,
        seen: usize,
        assertion: ProgressAssertion,
        ctx: &EvalContext<'_>,
    ) -> Result<std::cell::Ref<'_, TraceInput>, ClauseRefusal> {
        self.carried_trace(&self.trace, seen, self.trace_shape(assertion, ctx)?, ctx)
    }

    /// The trace under `assertion`, listing no position.
    #[implements("FR-643-AC-10")]
    fn trace_shape(
        &self,
        assertion: ProgressAssertion,
        ctx: &EvalContext<'_>,
    ) -> Result<TraceInput, ClauseRefusal> {
        let refs = Vec::new;
        Ok(match (self.open.kind, self.open.binding.as_ref()) {
            (ClauseTraceKind::Timed, binding) => TraceInput::Timed {
                prefix: Vec::new(),
                repeat: Vec::new(),
                period: None,
                through: self
                    .through
                    .map(|through| timed_value(through, ctx))
                    .transpose()?,
                binding: binding.cloned().map(Box::new),
            },
            (ClauseTraceKind::Progressed, Some(binding)) => TraceInput::Progressed {
                trace: refs(),
                progress: assertion,
                lower_boundary: self.open.lower_boundary,
                binding: binding.clone(),
            },
            (ClauseTraceKind::Timestamped, binding) => TraceInput::Timestamped {
                observations: Vec::new(),
                progress: assertion,
                window: Box::new(TimestampedWindow {
                    binding: binding.cloned(),
                    authoritative_origin: matches!(
                        self.open.lower_boundary,
                        ProgressLowerBoundary::AuthoritativeOrigin
                    ),
                    cover: self.open.cover,
                    missing_valuations: Vec::new(),
                    late: LateInputs::default(),
                }),
            },
            _ => TraceInput::Finite(refs()),
        })
    }

    fn open_assertion() -> ProgressAssertion {
        ProgressAssertion {
            watermark: 0,
            completeness: ProgressCompleteness::Incomplete,
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        }
    }

    /// Real fixed-sample observations establish their own positions in a
    /// live prefix. The temporary reading inherits closure and supplies no
    /// completeness beyond the observed samples.
    #[implements("FR-643-AC-20")]
    fn live_sample_prefix(
        &self,
        assertion: Option<ProgressAssertion>,
    ) -> Option<ProgressAssertion> {
        if self.open.kind != ClauseTraceKind::Progressed
            || (self.node.clause().profile() != TemporalProfile::FixedSampleFalseExtension
                && !self.progressed_observed_root())
        {
            return None;
        }
        let last = self.seen.last()?.stamp;
        if assertion.is_some_and(|held| {
            held.scope == ProgressClosure::Closed
                || (held.watermark >= last
                    && !matches!(held.completeness,
                        ProgressCompleteness::Complete { through } if through < last))
        }) {
            return None;
        }
        Some(ProgressAssertion {
            watermark: last,
            completeness: ProgressCompleteness::Incomplete,
            ..assertion.unwrap_or_else(Self::open_assertion)
        })
    }

    fn progressed_observed_root(&self) -> bool {
        self.open.kind == ClauseTraceKind::Progressed
            && fsl_eval::temporal::observed_root_atom(self.node.clause()).is_some()
    }

    /// Whether `assertion` covers every position seen. Explicit complete
    /// closure may cover newer event positions than the retained watermark.
    #[implements("FR-643-AC-16")]
    fn evaluable(&self, assertion: Option<ProgressAssertion>) -> bool {
        if self.seen.is_empty() {
            return false;
        }
        if !self.open.kind.carries_progress() {
            return true;
        }
        let newest = self.newest_stamp.unwrap_or(0);
        assertion.is_some_and(|assertion| {
            assertion.watermark >= newest
                || (self.open.kind == ClauseTraceKind::Progressed
                    && self.node.clause().profile() == TemporalProfile::EventPositionFalseExtension
                    && assertion.scope == ProgressClosure::Closed
                    && assertion.execution == ProgressClosure::Closed
                    && matches!(assertion.completeness,
                        ProgressCompleteness::Complete { through } if through >= newest))
        })
    }

    /// FR-330's run over the first `seen` positions, as `trace` names them.
    /// `open` is FR-504's open-scope reading, which starts from no ledger and
    /// reads every aggregate letter.
    #[implements("FR-194-AC-3", "FR-643-AC-12")]
    fn run(
        &self,
        trace: &TraceInput,
        seen: usize,
        open: bool,
        ctx: &mut EvalContext<'_>,
    ) -> ClauseRunReport {
        self.run_with_activation_close(trace, seen, open, false, None, ctx)
    }

    fn run_with_activation_close(
        &self,
        trace: &TraceInput,
        seen: usize,
        open: bool,
        closing: bool,
        timestamped_view: Option<&TimestampedReadView<'_>>,
        ctx: &mut EvalContext<'_>,
    ) -> ClauseRunReport {
        let value_suffix;
        let mut value_base = 0;
        let trace = if self.bounded_future_capture_samples() {
            let Some(first) = self.first_text_position() else {
                let mut report = pending_report();
                if !self.stream_following {
                    let verdict = if self
                        .value_activations
                        .as_ref()
                        .is_some_and(|scan| scan.borrow().active())
                    {
                        TemporalVerdict::Holds
                    } else {
                        TemporalVerdict::Inactive
                    };
                    report.basis = verdict.basis();
                    report.disposition = ClauseDisposition::Temporal(verdict);
                }
                return report;
            };
            value_base = first;
            let from =
                usize::try_from(first.saturating_sub(self.identity_base)).unwrap_or(usize::MAX);
            value_suffix = TraceInput::Finite(
                self.seen[from..]
                    .iter()
                    .filter_map(|position| self.texts.get(&position.slot))
                    .map(|text| sample_position(text))
                    .collect(),
            );
            &value_suffix
        } else {
            trace
        };
        let request = PackageTemporalRequest {
            package: self.package,
            packages: self.open.packages,
            model_limits: self.open.limits.model,
            snapshots: &self.snapshots,
            observation_limits: self.open.limits.observation,
            name: self.node.clause().name(),
            trace,
            over: self.open.over.as_ref(),
            ledger: if open { None } else { self.ledger.as_ref() },
            sources: self.open.sources,
            authentication: self
                .open
                .authentication
                .as_deref()
                .map(PackageAuthentication::temporal),
            bounds: TemporalBounds {
                covered_positions: self.open.limits.covered_positions,
                max_window_values: self.open.limits.max_window_values,
            },
        };
        let window = if open && !self.progressed_observed_root() {
            &self.open_window
        } else {
            &self.window
        };
        let admission = if open {
            &self.open_admission
        } else {
            &self.admission
        };
        let timed = if open { &self.open_timed } else { &self.timed };
        if self.reading == Reading::Snapshot {
            let mut report = self.with_snapshot_tape(|snapshot| {
                let tape = Some(TapeInput {
                    tape: &self.tape,
                    view: None,
                    values: &self.values,
                    captures: &self.captures,
                    open_aggregates: open,
                    window: Some(window),
                    snapshot: Some(snapshot),
                    admission: Some(admission),
                    timed: Some(timed),
                    listing_base: self.identity_base,
                    origin_stamp: self.progress_origin.unwrap_or(0),
                    evidence_base: self.evidence_base(),
                    monitor_progress: self.monitor_progress,
                });
                match timestamped_view {
                    Some(view) => {
                        run_package_temporal_with_timestamped_view(&request, tape, None, view, ctx)
                    }
                    None => run_package_temporal_over(&request, tape, ctx),
                }
            });
            self.expire_observed_prefix(&mut report);
            return report;
        }
        let shorter;
        let tape = match self.reading {
            Reading::Values | Reading::Snapshot => None,
            Reading::Streamed if !(open && self.lettered()) => None,
            Reading::Subject | Reading::Observed | Reading::Streamed | Reading::Refused => {
                let tape = if seen < self.tape.entries().len() {
                    let mut prefix = LetterTape::starting_at(self.tape.position_base());
                    for entry in &self.tape.entries()[..seen] {
                        prefix.push(entry.clone());
                    }
                    shorter = prefix;
                    &shorter
                } else {
                    &self.tape
                };
                Some(tape)
            }
        };
        let tape_view = tape.map(|tape| PendingTapeReadView {
            tape,
            identity_base: self.identity_base,
            pending_from: self.evaluated.map_or(0, |(seen, _)| seen),
            pending_order: &self.pending_order,
            ordered: self.snapshot_order_view,
        });
        let tape_input = tape_view.as_ref().map(|tape| TapeInput {
            tape: tape.tape,
            view: Some(tape),
            values: &self.values,
            captures: &self.captures,
            open_aggregates: open,
            window: Some(window),
            snapshot: None,
            admission: Some(admission),
            timed: Some(timed),
            listing_base: self.identity_base,
            origin_stamp: self.progress_origin.unwrap_or(0),
            evidence_base: self.evidence_base(),
            monitor_progress: self.monitor_progress,
        });
        let values = (self.reading == Reading::Values).then(|| ValueReaders {
            window,
            admission,
            timed,
            identities: self.evidence_limit,
            finite: if matches!(trace, TraceInput::Finite(_)) {
                self.value_activations.as_ref()
            } else {
                None
            },
            base: value_base,
            closing,
            settled: self.stream_following,
        });
        let timestamped_view =
            timestamped_view.filter(|_| matches!(trace, TraceInput::Timestamped { .. }));
        let mut report = match timestamped_view {
            Some(view) => {
                run_package_temporal_with_timestamped_view(&request, tape_input, values, view, ctx)
            }
            None => run_package_temporal_with_readers(&request, tape_input, values, ctx),
        };
        if self.bounded_future_capture_samples() {
            self.publish_value_suffix(&mut report, value_base);
        } else {
            self.expire_observed_prefix(&mut report);
        }
        report
    }

    /// The sampled evaluator uses positions local to the live value suffix.
    /// Publication uses the original absolute positions and retained identities.
    fn publish_value_suffix(&self, report: &mut ClauseRunReport, base: u64) {
        use fsl_replay_base::model_check::counterexample::{
            ClauseRunCounterexample, ObservedTemporalKind, ObservedTemporalStep,
        };
        if let Some(at) = &mut report.refused_at {
            *at = at.saturating_add(base);
        }
        if let ClauseDisposition::Temporal(verdict) = &mut report.disposition {
            match verdict {
                TemporalVerdict::Violated { at }
                | TemporalVerdict::Undefined { at, .. }
                | TemporalVerdict::PendingWindow { at, .. }
                | TemporalVerdict::PendingNextEvent { at }
                | TemporalVerdict::Indeterminate { at, .. }
                | TemporalVerdict::ActivationIncomplete { at, .. } => {
                    *at = at.saturating_add(base);
                }
                TemporalVerdict::Inactive
                    if self
                        .value_activations
                        .as_ref()
                        .is_some_and(|scan| scan.borrow().active()) =>
                {
                    *verdict = TemporalVerdict::Holds;
                }
                _ => {}
            }
        }
        let Some(ClauseRunCounterexample::Observed(evidence)) = &mut report.counterexample else {
            return;
        };
        let at = evidence.trace_position.index().saturating_add(base);
        evidence.trace_position = fsl_eval::temporal::TemporalPosition::new(at);
        let undefined = matches!(
            evidence.kind,
            ObservedTemporalKind::UndefinedEvaluation { .. }
        );
        let end = if undefined {
            at.saturating_add(1)
        } else {
            self.position_count()
        };
        let first = self.evidence_base().min(end);
        evidence.prefix = self
            .retained_evidence(first)
            .take(usize::try_from(end - first).unwrap_or(usize::MAX))
            .map(|entry| ObservedTemporalStep {
                document: entry.reference.clone(),
            })
            .collect();
        evidence.omitted_prefix = std::num::NonZeroU64::new(first);
        if undefined && at < first {
            evidence.omitted_undefined_document = Some(sample_index(at, None));
        }
    }

    /// A fallback evaluation can still read older values. Its evidence must
    /// begin at the same identity boundary as a physically re-based reading.
    fn expire_observed_prefix(&self, report: &mut ClauseRunReport) {
        use fsl_replay_base::model_check::counterexample::{
            ClauseRunCounterexample, ObservedTemporalKind,
        };
        let first = self.evidence_base();
        if first == 0 {
            return;
        }
        let Some(ClauseRunCounterexample::Observed(evidence)) = &mut report.counterexample else {
            return;
        };
        if evidence.omitted_prefix.is_some() || evidence.loop_start.is_some() {
            return;
        }
        let removed = usize::try_from(first)
            .unwrap_or(usize::MAX)
            .min(evidence.prefix.len());
        if let ObservedTemporalKind::UndefinedEvaluation { .. } = evidence.kind {
            let at = evidence.trace_position.index();
            if at < first {
                evidence.omitted_undefined_document = usize::try_from(at)
                    .ok()
                    .and_then(|index| evidence.prefix.get(index))
                    .map(|step| step.document.clone());
            }
        }
        evidence.prefix.drain(..removed);
        evidence.omitted_prefix =
            std::num::NonZeroU64::new(u64::try_from(removed).unwrap_or(u64::MAX));
    }

    fn run_with_monitor_window(
        &self,
        trace: &TraceInput,
        seen: usize,
        open: bool,
        ctx: &mut EvalContext<'_>,
    ) -> ClauseRunReport {
        let carry = if open {
            &self.open_window
        } else {
            &self.window
        };
        carry
            .borrow_mut()
            .replace_monitor(self.monitor_window.replace(None));
        let report = self.run_with_activation_close(trace, seen, open, false, None, ctx);
        self.monitor_window
            .replace(carry.borrow_mut().replace_monitor(None));
        report
    }

    fn run_with_monitor_window_view(
        &self,
        trace: &TraceInput,
        seen: usize,
        timestamped_view: &TimestampedReadView<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> ClauseRunReport {
        let carry = &self.window;
        carry
            .borrow_mut()
            .replace_monitor(self.monitor_window.replace(None));
        let report =
            self.run_with_activation_close(trace, seen, false, false, Some(timestamped_view), ctx);
        self.monitor_window
            .replace(carry.borrow_mut().replace_monitor(None));
        report
    }

    /// Read the current prefix without freezing the still-uncovered tail's
    /// canonical order or discarding values a later observation can read.
    #[implements("FR-643-AC-12", "FR-820-AC-3", "FR-643-AC-29")]
    fn provisional_advance(
        &mut self,
        assertion: Option<ProgressAssertion>,
        asserting_progress: bool,
        ctx: &mut EvalContext<'_>,
        _transaction: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        let sample_prefix = self.live_sample_prefix(assertion);
        let reading = sample_prefix.or(assertion);
        // The provisional timestamped evaluation calls `order_covered` and
        // then restores its input order; preserve the tail for that rollback.
        let mut mark = self.mark_in(ctx, false)?;
        #[cfg(feature = "test-support")]
        {
            mark.fail_timestamped_progress_reservation =
                _transaction.fail_timestamped_progress_reservation;
        }
        let evaluated = (|| {
            let provisional_assertion = reading.unwrap_or_else(Self::open_assertion);
            let report = {
                // Observing an uncovered prefix asserts no progress. In
                // particular, the default open assertion must not regress a
                // carried watermark or compare a partial re-delivery with
                // its covered fingerprints. Explicit progress checks both.
                let ledger = if asserting_progress {
                    None
                } else {
                    self.ledger
                        .take()
                        .or_else(|| sample_prefix.and_then(|_| self.report.ledger.clone()))
                };
                let mut report = if self.open.kind == ClauseTraceKind::Timestamped {
                    let validated_prefix = self
                        .provisional_trace
                        .borrow()
                        .as_ref()
                        .map_or(0, |cache| cache.dirty_from.min(self.seen.len()));
                    // Seed the canonical index before a resumed state uses it,
                    // then build the cache while it addresses source slots.
                    self.provisional_timestamped_trace(provisional_assertion, ctx)?;
                    self.order_covered(ctx, &mut mark, false)?;
                    self.provisional_timestamped_trace(provisional_assertion, ctx)?;
                    let mut cached = self.provisional_trace.borrow_mut();
                    let cache = cached
                        .as_mut()
                        .ok_or_else(|| refusal::fault("provisional-trace-cache-is-present"))?;
                    let TraceInput::Timestamped {
                        progress, window, ..
                    } = &cache.trace
                    else {
                        return Err(refusal::fault("provisional-trace-is-timestamped"));
                    };
                    let from = self
                        .evaluated
                        .map_or(0, |(count, _)| count)
                        .min(self.seen.len());
                    let source = SeenTimestampedReadSource {
                        seen: &self.seen,
                        from,
                        pending_order: &self.pending_order,
                        canonical_identities: &cache.canonical_identities,
                        projection_cursor: Cell::new(None),
                        #[cfg(feature = "test-support")]
                        fail_progress_reservation: mark.fail_timestamped_progress_reservation,
                    };
                    let view = TimestampedReadView {
                        source: TimestampedObservationSourceRef::Borrowed(&source),
                        progress: *progress,
                        validated_prefix,
                        window,
                        source_indices: None,
                        effective_arrivals: None,
                    };
                    // Evaluate through the ordinary carried reader. The
                    // transaction restores the authorized window separately.
                    let preview = cache
                        .preview
                        .take()
                        .unwrap_or_else(|| self.window.borrow().provisional_copy());
                    let committed = self.window.replace(preview);
                    let report = self.run_with_monitor_window_view(
                        &cache.trace,
                        self.seen.len(),
                        &view,
                        ctx,
                    );
                    let preview = self.window.replace(committed);
                    let absolute_seen = usize::try_from(self.identity_base)
                        .ok()
                        .and_then(|base| base.checked_add(self.seen.len()));
                    if preview.provisional_len() == absolute_seen {
                        cache.preview = Some(preview);
                    }
                    report
                } else {
                    self.order_covered(ctx, &mut mark, false)?;
                    let trace = self.trace_of(self.seen.len(), provisional_assertion, ctx)?;
                    self.run(&trace, self.seen.len(), false, ctx)
                };
                if sample_prefix.is_some() || (assertion.is_none() && ledger.is_some()) {
                    report.ledger = ledger;
                }
                report
            };
            let report = construction_result(report)?;
            cancelled(ctx)?;
            let mut report = report;
            if let Some(refusal) = report.disposition.take_progress_refusal() {
                return Err(ClauseRefusal::Contradiction(refusal));
            }
            let decided = self.decided(&report, reading, ctx)?;
            let mut advance = finish_advance(report, decided);
            self.window_breaches(&mut advance, ctx);
            Ok(advance)
        })();
        let monitor_window = self.monitor_window.replace(None);
        let root = (self.progressed_observed_root() && evaluated.is_ok())
            .then(|| self.window.borrow().clone());
        self.restore_mark(
            mark,
            self.open.kind == ClauseTraceKind::Timestamped && evaluated.is_ok(),
        );
        // Keep the derived canonical listing across the semantic rollback;
        // pending-order edits invalidate only their changed output suffix.
        let advance = evaluated?;
        // `provisional_timestamped_trace` has rebuilt and admitted this
        // changed suffix. Consume this insertion's dirty rank so a later
        // append does not repeatedly invalidate the same prefix.
        self.pending_dirty_from = None;
        if let Some(root) = root {
            self.window.replace(root);
        }
        self.monitor_window.replace(monitor_window);
        self.report = Arc::clone(&advance.report);
        Ok(advance)
    }

    /// Evaluate the clause over every position seen under `assertion`, and
    /// keep the report.
    #[implements("FR-643-AC-12", "FR-820-AC-3", "FR-643-AC-29")]
    fn evaluate(
        &mut self,
        assertion: Option<ProgressAssertion>,
        asserting_progress: bool,
        ctx: &mut EvalContext<'_>,
        transaction: &mut ClauseMark,
    ) -> Result<Advance, ClauseRefusal> {
        if !asserting_progress && self.live_sample_prefix(assertion).is_some() {
            return self.provisional_advance(assertion, false, ctx, transaction);
        }
        if !self.evaluable(assertion) {
            if self.open.kind == ClauseTraceKind::Timestamped && !self.seen.is_empty() {
                return self.provisional_advance(assertion, asserting_progress, ctx, transaction);
            }
            // FR-643 "Settling": an event-position verdict needs no
            // watermark, so a position past the last assertion is read now.
            if self.open.kind == ClauseTraceKind::Progressed
                && !self.seen.is_empty()
                && self.node.clause().profile() == TemporalProfile::EventPositionFalseExtension
            {
                let report = self.open_scope(assertion, ctx)?;
                // The open reading asserts its own completeness: the ledger
                // stays the one the caller's assertions built.
                let mut advance = match report {
                    Some(mut report) => {
                        report.ledger.clone_from(&self.ledger);
                        finish_advance(report, Some(ClauseDecision::Current))
                    }
                    None => Advance {
                        report: Arc::clone(&self.report),
                        decided: None,
                        breaches: Vec::new(),
                        finished: false,
                    },
                };
                self.window_breaches(&mut advance, ctx);
                self.report = Arc::clone(&advance.report);
                return Ok(advance);
            }
            return Ok(Advance {
                report: Arc::clone(&self.report),
                decided: None,
                breaches: Vec::new(),
                finished: false,
            });
        }
        self.order_covered(ctx, transaction, true)?;
        let seen = self.seen.len();
        let report = match self.reading {
            Reading::Subject => self.subject_stream_report(ctx),
            Reading::Snapshot if self.open.kind == ClauseTraceKind::Finite => {
                self.snapshot_finite_report(ctx)
            }
            Reading::Refused => self.refused_report(ctx)?,
            Reading::Observed | Reading::Streamed | Reading::Values | Reading::Snapshot => {
                let trace =
                    self.trace_of(seen, assertion.unwrap_or_else(Self::open_assertion), ctx)?;
                if self.open.kind == ClauseTraceKind::Timestamped
                    || assertion.is_some_and(|progress| progress.scope == ProgressClosure::Closed)
                {
                    self.run_with_monitor_window(&trace, seen, false, ctx)
                } else {
                    self.run(&trace, seen, false, ctx)
                }
            }
        };
        let report = construction_result(report)?;
        cancelled(ctx)?;
        let mut report = report;
        if let Some(refusal) = report.disposition.take_progress_refusal() {
            return Err(ClauseRefusal::Contradiction(refusal));
        }
        let following = self.timed.borrow().reads_breaches();
        let decided = if following || self.stream_following || self.bounded_future_capture_samples()
        {
            None
        } else {
            self.decided(&report, assertion, ctx)?
        };
        // Stage the cache replacements until every read and the final
        // cancellation check pass; a stop of a read is the call's refusal.
        let cache = self.drop_unread_window_samples(assertion, seen, &report, ctx)?;
        cancelled(ctx)?;
        let mut advance = finish_advance(report, decided);
        if following {
            use fsl_eval::temporal::ObservedLocus;
            use fsl_replay_base::model_check::counterexample::{
                ClauseRunCounterexample, ObservedTemporalKind,
            };

            advance.breaches = self.found_breaches(&advance.report);
            // Every operand of an origin always uses the same captures.
            // If an initializer was undefined, no later operand can run.
            let origin_capture_failed = self.timed_origin_captures()
                && advance
                    .breaches
                    .iter()
                    .any(|breach| match &breach.counterexample {
                        Some(ClauseRunCounterexample::Observed(evidence)) => matches!(
                            evidence.kind,
                            ObservedTemporalKind::UndefinedEvaluation {
                                locus: ObservedLocus::Capture(_),
                                ..
                            }
                        ),
                        _ => false,
                    });
            advance.finished = matches!(
                advance.report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Holds)
            ) || origin_capture_failed;
            if self.timed_searching {
                if let Some(first) = advance.breaches.first() {
                    self.timed_primary = match first.disposition {
                        ClauseDisposition::Temporal(TemporalVerdict::Violated { at }) => {
                            Some(TimedPrimary::False { at })
                        }
                        ClauseDisposition::Temporal(TemporalVerdict::Undefined { at, .. }) => {
                            let activation =
                                self.timed.borrow().undefined_activation(at).map(|anchor| {
                                    if matches!(self.node.clause().activation(), Activation::Origin)
                                    {
                                        0
                                    } else {
                                        anchor
                                    }
                                });
                            let atom = match first.counterexample.as_ref() {
                                Some(ClauseRunCounterexample::Observed(evidence)) => {
                                    match &evidence.kind {
                                        ObservedTemporalKind::UndefinedEvaluation {
                                            locus: ObservedLocus::Atom(atom),
                                            ..
                                        } => Some(atom.index()),
                                        _ => None,
                                    }
                                }
                                _ => None,
                            };
                            Some(TimedPrimary::Undefined {
                                at,
                                activation,
                                atom,
                            })
                        }
                        _ => None,
                    };
                    if let Some(primary) = self.timed_primary {
                        let report = match primary {
                            TimedPrimary::False { at } => {
                                Arc::new(self.first_timed_violation(at, first))
                            }
                            TimedPrimary::Undefined { .. } => Arc::clone(first),
                        };
                        advance.report = Arc::clone(&report);
                        advance.decided = Some(report);
                    }
                }
            }
        } else if self.open.kind == ClauseTraceKind::Finite {
            let positions = self
                .stream
                .as_mut()
                .map_or_else(Vec::new, ClauseStream::take_breaches);
            self.positional_breaches(positions, &mut advance);
            advance.finished = self
                .stream
                .as_ref()
                .is_some_and(ClauseStream::breach_tracking_finished);
            if let Some(undefined) = self.fresh_undefined.take() {
                advance
                    .breaches
                    .push(Arc::new(self.undefined_breach(undefined, ctx)));
            }
        }
        self.window_breaches(&mut advance, ctx);
        for (index, entry) in cache {
            if matches!(entry, TapeEntry::Read(_)) {
                let position = u64::try_from(index).unwrap_or(u64::MAX);
                let slot = self.position_slot(position);
                self.texts
                    .remove_journaled(&mut transaction.text_journal, &slot)?;
            }
            transaction
                .tape_journal
                .replace(&mut self.tape, index, entry)
                .map_err(tape_journal_refusal)?;
        }
        if self.position_windows() {
            if let Some(index) = self.position_count().checked_sub(1) {
                self.drop_position_window_samples(index, transaction)?;
            }
        }
        if self.reading == Reading::Snapshot && self.objects.failed.is_empty() {
            // The report found the decisive atom of a violation for good.
            self.drop_unread_bytes(&mut transaction.snapshot_bytes_journal)?;
        }
        self.report = Arc::clone(&advance.report);
        self.evaluated = Some((seen, assertion));
        if !self.pending_order.is_empty() {
            let length = self.pending_order.len();
            transaction
                .pending_order_journal
                .remove(&mut self.pending_order, 0..length)
                .map_err(journal_refusal)?;
        }
        self.pending_identity = true;
        self.pending_dirty_from = None;
        self.pending_swaps.clear();
        self.pending_swaps_dirty = false;
        Ok(advance)
    }

    /// FR-643 "Later breaches": the reports of the breaches the latest run
    /// found, `report` its own: the violated positions ascending, then the
    /// undefined value the run stopped at.
    #[implements("FR-643-AC-18")]
    fn found_breaches(&self, report: &Arc<ClauseRunReport>) -> Vec<Arc<ClauseRunReport>> {
        let violated = self.timed.borrow_mut().take_violated();
        let mut reports: Vec<_> = violated
            .into_iter()
            .map(|at| Arc::new(self.breach_report(at, report)))
            .collect();
        if breach_position(report).is_some() {
            reports.push(Arc::clone(report));
        }
        reports
    }

    /// The report of the formula violated at `at`, by the run that gave
    /// `report`: its counterexample lists the positions from `at` on.
    fn breach_report(&self, at: u64, report: &ClauseRunReport) -> ClauseRunReport {
        use fsl_replay_base::model_check::counterexample::{
            ObservedTemporalCounterexample, ObservedTemporalKind, ObservedTemporalStep,
        };
        let verdict = TemporalVerdict::Violated { at };
        let clause = self.node.clause();
        let prefix = self
            .retained_evidence(at)
            .enumerate()
            .map(|(index, position)| {
                let document =
                    if position.reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY {
                        let absolute = at
                            .max(self.evidence_base())
                            .saturating_add(u64::try_from(index).unwrap_or(u64::MAX));
                        sample_index(absolute, None)
                    } else {
                        position.reference.clone()
                    };
                ObservedTemporalStep { document }
            })
            .collect();
        ClauseRunReport {
            basis: verdict.basis(),
            disposition: ClauseDisposition::Temporal(verdict),
            usage: report.usage.clone(),
            counterexample: Some(
                ObservedTemporalCounterexample {
                    omitted_prefix: std::num::NonZeroU64::new(
                        self.evidence_base().saturating_sub(at),
                    ),
                    omitted_undefined_document: None,
                    prefix,
                    loop_start: None,
                    fairness: clause.fairness().to_vec(),
                    interval: fsl_replay_engine::observed_counterexample::step_interval(clause),
                    kind: ObservedTemporalKind::Formula,
                    trace_position: fsl_eval::temporal::TemporalPosition::new(at),
                }
                .into(),
            ),
            authenticated_temporal_selection: report.authenticated_temporal_selection.clone(),
            ..pending_report()
        }
    }

    fn first_timed_violation(&self, at: u64, report: &ClauseRunReport) -> ClauseRunReport {
        let origin = matches!(
            self.node.clause().activation(),
            filament_checked::model::temporal::Activation::Origin
        );
        let position = if origin { 0 } else { at };
        let mut report = self.breach_report(0, report);
        report.disposition =
            ClauseDisposition::Temporal(TemporalVerdict::Violated { at: position });
        if let Some(
            fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(
                evidence,
            ),
        ) = &mut report.counterexample
        {
            evidence.trace_position = fsl_eval::temporal::TemporalPosition::new(position);
        }
        report
    }

    fn positional_breaches(&self, positions: Vec<u64>, advance: &mut Advance) {
        advance.breaches = positions
            .into_iter()
            .map(|position| Arc::new(self.breach_report(position, &advance.report)))
            .collect();
    }

    fn window_breaches(&self, advance: &mut Advance, ctx: &EvalContext<'_>) {
        let found = if self.progressed_observed_root() {
            self.window.borrow_mut().take_observed_breaches()
        } else if let Some(monitor) = self.monitor_window.borrow_mut().as_mut() {
            advance.finished = monitor.finished();
            monitor.take_breaches()
        } else if let Some(scan) = &self.value_activations {
            scan.borrow_mut().take_breaches()
        } else {
            return;
        };
        advance.breaches.extend(
            found
                .into_iter()
                .map(|breach| Arc::new(self.observed_breach(breach, &advance.report, ctx))),
        );
        if advance.decided.is_none() && !self.progressed_observed_root() {
            if let Some(first) = advance.breaches.first() {
                let primary = match first.disposition {
                    ClauseDisposition::Temporal(TemporalVerdict::Violated { at })
                        if self.bounded_future_capture_samples() && !self.stream_following =>
                    {
                        if let Some(scan) = &self.value_activations {
                            scan.borrow_mut().primary_false = Some(at);
                        }
                        Arc::new(self.first_timed_violation(at, first))
                    }
                    _ => Arc::clone(first),
                };
                advance.report = Arc::clone(&primary);
                advance.decided = Some(primary);
            }
        }
    }

    fn observed_breach(
        &self,
        breach: fsl_eval::temporal::ObservedWindowBreach,
        report: &ClauseRunReport,
        ctx: &EvalContext<'_>,
    ) -> ClauseRunReport {
        use fsl_eval::temporal::ObservedWindowBreach;
        match breach {
            ObservedWindowBreach::Violated(at) => self.breach_report(at, report),
            ObservedWindowBreach::Undefined(undefined) => self.undefined_breach(undefined, ctx),
        }
    }

    fn undefined_breach(
        &self,
        undefined: fsl_replay_spine::spine_eval_api::SpineEvalFirstUndefined,
        ctx: &EvalContext<'_>,
    ) -> ClauseRunReport {
        let monitor = self.monitor_prefix(Some(undefined.position.index()));
        let result = fsl_eval::temporal::TemporalOutcome::Undefined(
            fsl_eval::temporal::UndefinedEvaluation {
                at: undefined.position,
                cause: undefined.cause.clone(),
            },
        );
        streamed_sample_report(
            self.package,
            self.open.sources,
            self.node,
            ObservedRun {
                inactive: false,
                result: Ok(TemporalOutcomeView::Owned(result)),
                stopped: None,
                undefined: Some(undefined),
                decisive: None,
                captures: Vec::new(),
            },
            ClauseRunUsage::default(),
            ctx,
            monitor,
            || {
                TraceInput::Finite(
                    self.retained_evidence(0)
                        .map(|entry| entry.reference.clone())
                        .collect(),
                )
            },
        )
    }

    /// Report new breaches that only the profile's end-of-input reading decides.
    ///
    /// # Errors
    /// A stop of the closed-tail evaluation.
    #[implements("FR-820-AC-9", "FSpec-FR-114-AC-7")]
    pub fn finish_breaches(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ClauseRunReport>, ClauseRefusal> {
        if self.open.kind != ClauseTraceKind::Finite {
            return Ok(Vec::new());
        }
        if let Some(scan) = &self.value_activations {
            let old = scan.borrow().clone();
            let trace = self.trace_of(self.seen.len(), Self::open_assertion(), ctx)?;
            let report =
                self.run_with_activation_close(&trace, self.seen.len(), false, true, None, ctx);
            let found = scan.replace(old).take_breaches();
            let report = construction_result(report)?;
            return Ok(found
                .into_iter()
                .map(|breach| self.observed_breach(breach, &report, ctx))
                .collect());
        }
        let Some(stream) = &self.stream else {
            return Ok(Vec::new());
        };
        let positions = stream.finish_breaches(ctx).map_err(|error| match error {
            fsl_eval::temporal::TemporalRefusal::Stopped(record) => ClauseRefusal::Stopped(*record),
            fsl_eval::temporal::TemporalRefusal::Fault(fault) => ClauseRefusal::Fault(fault),
            _ => refusal::fault("finite-monitor-close-uses-checked-operands"),
        })?;
        Ok(positions
            .into_iter()
            .map(|at| self.breach_report(at, &self.report))
            .collect())
    }

    /// Start tracking reportable breaches before a monitor's first observation.
    #[implements("FR-820-AC-9", "FR-643-AC-18")]
    pub fn track_breaches(&mut self) {
        if self.timed_local_captures() {
            self.timed.get_mut().read_breaches();
            self.timed_searching = true;
        }
        if self.open.kind == ClauseTraceKind::Finite {
            if let Some(stream) = &mut self.stream {
                stream.track_breaches();
            }
            if self.reading == Reading::Values && self.tracks_value_activations() {
                self.value_activations.get_or_insert_with(Default::default);
            }
        }
        if self.progressed_observed_root() {
            self.window.get_mut().track_observed_root();
        } else if self.open.kind.carries_progress() {
            self.monitor_window
                .replace(Some(fsl_eval::temporal::WindowMonitor::default()));
        }
    }

    fn tracks_value_activations(&self) -> bool {
        use filament_checked::model::temporal::Activation;
        let clause = self.node.clause();
        matches!(clause.activation(), Activation::Each { .. })
            || matches!(
                clause
                    .formula()
                    .nodes()
                    .get(clause.formula().root().index()),
                Some(FormulaNode::Unary {
                    operator: UnaryTemporal::Always,
                    ..
                })
            )
    }

    /// FR-643 "Later breaches": read on for every breach of a violated
    /// clause that can have another, starting with those the positions seen
    /// already show. `None`, and no change, for any other clause.
    ///
    /// # Errors
    ///
    /// What reading the positions seen refuses; the caller restores the state.
    #[implements("FR-643-AC-18")]
    pub fn follow_breaches(
        &mut self,
        advance: &Advance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<LaterBreaches>, ClauseRefusal> {
        use filament_checked::model::temporal::Activation;
        let clause = self.node.clause();
        let formula = clause.formula();
        let each = matches!(clause.activation(), Activation::Each { .. });
        let always = matches!(
            formula.nodes().get(formula.root().index()),
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Always,
                ..
            })
        );
        let decided = advance.decided.as_ref().unwrap_or(&self.report);
        let Some(settled) = breach_position(decided) else {
            return Ok(None);
        };
        if !(each || always) {
            return Ok(None);
        }
        let undefined = matches!(
            decided.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Undefined { .. })
        );
        if self.progressed_observed_root()
            || self.monitor_window.borrow().is_some()
            || self.value_activations.is_some()
            || self.open.kind == ClauseTraceKind::Finite
                && self
                    .stream
                    .as_ref()
                    .is_some_and(ClauseStream::tracks_breaches)
        {
            let mut reports = advance.breaches.clone();
            let first = reports.iter().position(|report| {
                let candidate = breach_position(report);
                let candidate_undefined = matches!(
                    report.disposition,
                    ClauseDisposition::Temporal(TemporalVerdict::Undefined { .. })
                );
                candidate_undefined == undefined
                    && candidate.is_some()
                    && (!(each || undefined) || candidate == Some(settled))
            });
            let first = first.and_then(|index| breach_position(&reports.remove(index)));
            self.resume_later_breaches();
            return Ok(Some(LaterBreaches {
                first: first.or(Some(settled)),
                reports,
                finished: advance.finished,
            }));
        }
        if self.open.kind != ClauseTraceKind::Timed {
            return Ok(None);
        }
        if let Some(primary) = self.timed_primary.take() {
            self.timed_searching = false;
            let at = match primary {
                TimedPrimary::False { at } | TimedPrimary::Undefined { at, .. } => at,
            };
            return Ok(Some(LaterBreaches {
                first: Some(at),
                reports: advance.breaches.iter().skip(1).cloned().collect(),
                finished: advance.finished,
            }));
        }
        self.timed.get_mut().read_breaches();
        let seen = self.seen.len();
        let report = {
            let trace = self.trace_of(seen, Self::open_assertion(), ctx)?;
            self.run(&trace, seen, false, ctx)
        };
        let report = Arc::new(construction_result(report)?);
        cancelled(ctx)?;
        if !matches!(
            report.disposition,
            ClauseDisposition::Temporal(
                TemporalVerdict::Pending
                    | TemporalVerdict::Holds
                    | TemporalVerdict::Undefined { .. }
            )
        ) {
            return Err(refusal::fault("a-violated-clause-reads-on"));
        }
        let mut reports = self.found_breaches(&report);
        // An activation at the origin is violated at its own position, which
        // is not where its `always` fails.
        let first = if each || undefined {
            Some(settled)
        } else {
            reports.iter().find_map(|report| breach_position(report))
        };
        if let Some(index) = reports
            .iter()
            .position(|report| breach_position(report) == first)
        {
            reports.remove(index);
        }
        Ok(Some(LaterBreaches {
            first,
            reports,
            finished: matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Holds)
            ),
        }))
    }

    /// Whether the state is read for later breaches.
    pub fn follows_breaches(&self) -> bool {
        self.progressed_observed_root()
            || self.timed.borrow().reads_breaches()
            || self.monitor_window.borrow().is_some()
            || self.value_activations.is_some()
            || self
                .stream
                .as_ref()
                .is_some_and(ClauseStream::tracks_breaches)
    }

    /// FR-820 "Summarized positions": a `Timestamped` clause with a window
    /// aggregate holds a sample by value only while a window can still read
    /// it. Progress complete through `T` admits no later position at a stamp
    /// at or below `T`, so no later anchor reads a stamp below `T - b`, `b` the
    /// farthest age of any aggregate window; an evaluated sample below that
    /// stamp is dropped from the tape and its text with it. A position at such
    /// a stamp is not admitted after the completeness that covers it, so a
    /// window never reads a position the state dropped. A clause whose run
    /// stopped on a condition keeps its samples: each report reads the stop
    /// again.
    #[implements("FR-820-AC-2", "FR-194-AC-3", "FR-643-AC-12", "FR-820-AC-3")]
    fn drop_unread_window_samples(
        &self,
        assertion: Option<ProgressAssertion>,
        evaluated: usize,
        report: &ClauseRunReport,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(usize, TapeEntry)>, ClauseRefusal> {
        use filament_exact::{OrderedOperands, OrderingOperator, Rational};
        // A stopped reading already names its first cause. Its values remain
        // held; speculative cache work must not replace that cause.
        if !matches!(report.disposition, ClauseDisposition::Temporal(_))
            || report.refused_at.is_some()
            || matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Undefined { .. })
            )
            || report.category() == filament_semantic_value::catalog::Category::Incomplete
        {
            return Ok(Vec::new());
        }
        if self.position_windows() {
            return self.summarize_position_windows(ctx);
        }
        let Some(assertion) = assertion else {
            return Ok(Vec::new());
        };
        if self.open.kind != ClauseTraceKind::Timestamped || self.reading != Reading::Observed {
            return Ok(Vec::new());
        }
        let ProgressCompleteness::Complete { through } = assertion.completeness else {
            return Ok(Vec::new());
        };
        let mut reach: Option<Rational> = None;
        for aggregate in self.node.clause().aggregates().values() {
            let AggregateWindow::Duration(window) = &aggregate.window() else {
                return Ok(Vec::new());
            };
            let farther = match reach.as_ref() {
                None => true,
                Some(farthest) => completed(
                    ctx,
                    filament_exact::order_numbers(
                        OrderingOperator::Greater,
                        OrderedOperands::Rationals(window.upper(), farthest),
                        ctx.bounds(),
                    ),
                )?,
            };
            if farther {
                reach = Some(
                    window
                        .upper()
                        .checked_copy(ctx.bounds(), ctx.builder())
                        .map_err(|stop| refusal::stopped(ctx, stop))?,
                );
            }
        }
        // An activation still open reads the atoms of every position through its
        // horizon, and each atom its own window: the farthest back a later read
        // goes is the horizon, the window, and the cover's widening below the
        // covered stamp.
        let (Some(reach), Some(horizon)) = (reach, self.node.clause().horizon()) else {
            return Ok(Vec::new());
        };
        let widening = match self.open.cover {
            None | Some(TimestampedCover::Exact) => 0,
            Some(
                TimestampedCover::Counter { uncertainty }
                | TimestampedCover::Bounded { uncertainty },
            ) => uncertainty.saturating_add(1),
        };
        let covered = assertion.watermark.min(through);
        // Positions below `anchors` are read as anchors by no open activation;
        // samples below `samples` are read as window members by no later
        // anchor (the newest closed anchor is one tick below `anchors`, and its
        // window reaches `reach` further back).
        // Both bounds are exact: `anchors` is an integer, and `samples` is
        // `anchors - 1 - reach`. Each fits in 128 bits.
        let anchors = i128::from(covered) - i128::from(horizon.saturating_add(widening));
        let samples = completed(
            ctx,
            filament_exact::evaluate_rational_arithmetic(
                filament_exact::RationalArithmetic::Subtract(
                    &integer_rational(ctx, anchors - 1)?,
                    &reach,
                ),
                None,
                ctx.bounds(),
            ),
        )?;
        let evaluated = evaluated.min(self.seen.len());
        let admission = self.admission.borrow();
        let Some(trace) = admission.trace_ref() else {
            return Ok(Vec::new());
        };
        let absent: Vec<(u64, u64)> = self
            .seen
            .iter()
            .enumerate()
            .flat_map(|(index, position)| {
                let index = self
                    .identity_base
                    .saturating_add(u64::try_from(index).unwrap_or(u64::MAX));
                position.absent.iter().map(move |atom| (index, *atom))
            })
            .collect();
        let mut replacements = Vec::new();
        for index in 0..evaluated {
            let Some(position) = self.seen.get(index) else {
                continue;
            };
            let at = self
                .identity_base
                .saturating_add(u64::try_from(index).unwrap_or(u64::MAX));
            let absolute = usize::try_from(at).unwrap_or(usize::MAX);
            match self.tape.entries().get(index) {
                // The atoms of an anchor no activation reads again are read
                // now, while its window's samples are held.
                Some(TapeEntry::Held(sample)) if i128::from(position.stamp) < anchors => {
                    if let Some(letter) = fsl_eval::temporal::read_anchor_letter(
                        self.package,
                        self.node,
                        &self.tape,
                        trace,
                        at,
                        fsl_eval::temporal::WindowValuations {
                            absent: &absent,
                            classes: &[],
                            silent_from: None,
                            max_window_values: self.open.limits.max_window_values,
                        },
                        ctx,
                    )
                    .map_err(refusal::stream)?
                    {
                        replacements.push((absolute, TapeEntry::Anchored(sample.clone(), letter)));
                    }
                }
                Some(TapeEntry::Anchored(_, letter)) => {
                    let below = completed(
                        ctx,
                        filament_exact::order_numbers(
                            OrderingOperator::Less,
                            OrderedOperands::Rationals(
                                &integer_rational(ctx, i128::from(position.stamp))?,
                                &samples,
                            ),
                            ctx.bounds(),
                        ),
                    )?;
                    if below {
                        replacements.push((absolute, TapeEntry::Read(letter.clone())));
                    }
                }
                _ => {}
            }
        }
        Ok(replacements)
    }

    /// Freeze the letters of position windows after a successful evaluation.
    /// Later positions cannot change these atoms, even when the input is open.
    #[implements(
        "FR-194-AC-2",
        "FR-194-AC-3",
        "FR-820-AC-2",
        "FR-643-AC-12",
        "FR-820-AC-3"
    )]
    fn summarize_position_windows(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(usize, TapeEntry)>, ClauseRefusal> {
        let admission = self.admission.borrow();
        let Some(trace) = admission.trace_ref() else {
            return Ok(Vec::new());
        };
        let mut replacements = Vec::new();
        for index in self.tape.position_base()..self.tape.len() {
            let position = u64::try_from(index).unwrap_or(u64::MAX);
            let Some(TapeEntry::Held(sample)) = self.tape.entry(position) else {
                continue;
            };
            if let Some(letter) = fsl_eval::temporal::read_anchor_letter(
                self.package,
                self.node,
                &self.tape,
                trace,
                position,
                fsl_eval::temporal::WindowValuations {
                    absent: &[],
                    classes: &[],
                    silent_from: None,
                    max_window_values: self.open.limits.max_window_values,
                },
                ctx,
            )
            .map_err(refusal::stream)?
            {
                let sample = sample.clone();
                replacements.push((index, TapeEntry::Anchored(sample, letter)));
            }
        }
        Ok(replacements)
    }

    /// FR-330's report of a refused reading. The run refuses before it reads
    /// a position, and the refusal names none, so the run over the first
    /// position is the run over every prefix: each step does the same bounded
    /// work and holds no position.
    #[implements("FR-643-AC-12")]
    fn refused_report(&self, ctx: &mut EvalContext<'_>) -> Result<ClauseRunReport, ClauseRefusal> {
        let trace = TraceInput::Finite(vec![index_reference(0)]);
        let report = self.run(&trace, 1, false, ctx);
        // A stopped run is the call's refusal, never a broken invariant.
        if let Some(refusal) = report_stop(&report) {
            return Err(refusal);
        }
        if report.category() != filament_semantic_value::catalog::Category::Refusal {
            return Err(refusal::fault("finite-sample-reading-is-refused"));
        }
        Ok(report)
    }

    /// FR-501 "Canonical order": a `Timestamped` trace's positions since the
    /// last evaluation, which the progress now covers, take their canonical
    /// order on the tape and in the positions seen, so the carried evaluation
    /// reads them at the positions the batch run gives them. Every earlier
    /// position is stamped below them (FR-643 "Order").
    #[implements(
        "FR-501-AC-18",
        "FR-501-AC-19",
        "FR-501-AC-20",
        "FR-501-AC-21",
        "FR-643-AC-29"
    )]
    #[ix_trace_rs::string_edge]
    fn order_covered(
        &mut self,
        ctx: &mut EvalContext<'_>,
        mark: &mut ClauseMark,
        canonicalize_samples: bool,
    ) -> Result<(), ClauseRefusal> {
        if canonicalize_samples {
            drop(self.provisional_trace.replace(None));
        }
        if self.open.kind != ClauseTraceKind::Timestamped
            || !matches!(self.reading, Reading::Observed | Reading::Snapshot)
        {
            return Ok(());
        }
        let from = self
            .evaluated
            .map_or(0, |(seen, _)| seen)
            .min(self.seen.len());
        let Some(tail) = self.seen.get(from..) else {
            return Ok(());
        };
        let tail_len = tail.len();
        if self.pending_order.len() != tail_len {
            if !self.pending_order.is_empty() {
                return Err(refusal::fault("pending-order-index-matches-tail"));
            }
            let requested = tail_len.saturating_mul(std::mem::size_of::<usize>());
            self.pending_order
                .try_reserve_exact(tail_len)
                .map_err(|_| allocation_refusal(requested))?;
            self.pending_order.extend(from..self.seen.len());
            self.pending_order.sort_unstable_by(|left, right| {
                canonical_order(&self.seen[*left], &self.seen[*right]).then_with(|| left.cmp(right))
            });
            self.pending_identity = self
                .pending_order
                .iter()
                .enumerate()
                .all(|(offset, position)| *position == from + offset);
            self.pending_requires_full_normalization = !self.pending_identity;
        }
        let first = self
            .identity_base
            .saturating_add(u64::try_from(from).unwrap_or(u64::MAX));
        self.snapshot_order_view =
            !canonicalize_samples && matches!(self.reading, Reading::Observed | Reading::Snapshot);
        let changed = !self.pending_identity;
        let mut replacement_count = 0_usize;
        if canonicalize_samples && self.reading == Reading::Observed {
            for at in 0..tail_len {
                let place = first.saturating_add(u64::try_from(at).unwrap_or(u64::MAX));
                let old = *self
                    .pending_order
                    .get(at)
                    .ok_or_else(|| refusal::fault("pending-order-has-every-tail-index"))?;
                let Some(position) = self.seen.get(old) else {
                    return Err(refusal::fault("pending-order-index-in-seen"));
                };
                if position.reference.authority != fsl_replay_spine::spine::SAMPLE_AUTHORITY {
                    continue;
                }
                if self.pending_identity
                    && indexed_sample(&position.reference)
                        .is_some_and(|(index, fingerprint)| index == place && fingerprint.is_some())
                {
                    continue;
                }
                if position.fingerprint.is_none() {
                    return Err(refusal::fault("timestamped-sample-fingerprint-is-cached"));
                }
                replacement_count = replacement_count.saturating_add(1);
            }
            let reference_undo_bytes =
                replacement_count.saturating_mul(std::mem::size_of::<(usize, DocumentRef)>());
            mark.seen_reference_journal
                .try_reserve_exact(replacement_count)
                .map_err(|_| allocation_refusal(reference_undo_bytes))?;
        }
        // Both journals reserve their inverse swaps before either vector is
        // touched. Their apply methods cannot allocate or fail.
        if changed {
            if canonicalize_samples {
                mark.pending_order_journal
                    .reserve_edits(tail_len)
                    .map_err(journal_refusal)?;
                #[cfg(feature = "test-support")]
                let seen_permutation = mark
                    .seen_journal
                    .prepare_permutation_with_external_scratch(
                        &self.seen,
                        from..self.seen.len(),
                        &self.pending_order,
                        0,
                    )
                    .map_err(journal_refusal)?;
                #[cfg(not(feature = "test-support"))]
                let seen_permutation = mark
                    .seen_journal
                    .prepare_permutation(&self.seen, from..self.seen.len(), &self.pending_order)
                    .map_err(journal_refusal)?;
                #[cfg(feature = "test-support")]
                let tape_permutation = mark
                    .tape_journal
                    .prepare_swaps_with_external_scratch(
                        &self.tape,
                        usize::try_from(first).unwrap_or(usize::MAX),
                        tail_len,
                        seen_permutation.swaps(),
                        seen_permutation.scratch_capacity_bytes(),
                    )
                    .map_err(tape_journal_refusal)?;
                #[cfg(not(feature = "test-support"))]
                let tape_permutation = mark
                    .tape_journal
                    .prepare_swaps(
                        &self.tape,
                        usize::try_from(first).unwrap_or(usize::MAX),
                        tail_len,
                        seen_permutation.swaps(),
                    )
                    .map_err(tape_journal_refusal)?;
                #[cfg(feature = "test-support")]
                {
                    fsl_replay_base::transactions::record_scratch_capacity(
                        seen_permutation.scratch_capacity_bytes(),
                    );
                }
                mark.seen_journal
                    .apply_permutation(&mut self.seen, seen_permutation);
                mark.tape_journal
                    .apply_permutation(&mut self.tape, tape_permutation);
            } else if self.reading != Reading::Snapshot && !self.snapshot_order_view {
                if self.temporary_permutation.is_some() {
                    return Err(refusal::fault("one-temporary-order-per-provisional-read"));
                }
                if self.pending_swaps_dirty {
                    self.prepare_pending_swaps(from, tail_len)?;
                }
                let tape_from = usize::try_from(first)
                    .map_err(|_| refusal::fault("timestamped-tape-position-fits-usize"))?;
                self.tape
                    .swap_positions(tape_from, tail_len, &self.pending_swaps)
                    .map_err(tape_journal_refusal)?;
                for &(left, right) in &self.pending_swaps {
                    self.seen.swap(from + left, from + right);
                }
                self.temporary_permutation = Some((from, tape_from, tail_len));
            }
            // The carried admission holds the positions before them only.
            if let Some(dirty) = self.pending_dirty_from {
                let absolute = self
                    .identity_base
                    .saturating_add(u64::try_from(dirty).unwrap_or(u64::MAX));
                let keep = usize::try_from(absolute).unwrap_or(usize::MAX);
                self.admission.get_mut().truncate(keep);
                self.open_admission.get_mut().truncate(keep);
            }
            truncate_listing(&mut self.trace, from);
            truncate_listing(&mut self.open_trace, from);
        }
        if canonicalize_samples && self.reading == Reading::Observed {
            for at in 0..tail_len {
                let place = first.saturating_add(u64::try_from(at).unwrap_or(u64::MAX));
                let Some(position) = self.seen.get(from + at) else {
                    return Err(refusal::fault("canonical-sample-position-in-seen"));
                };
                if position.reference.authority != fsl_replay_spine::spine::SAMPLE_AUTHORITY {
                    continue;
                }
                if self.pending_identity
                    && indexed_sample(&position.reference)
                        .is_some_and(|(index, fingerprint)| index == place && fingerprint.is_some())
                {
                    continue;
                }
                let fingerprint = position
                    .fingerprint
                    .as_deref()
                    .ok_or_else(|| refusal::fault("timestamped-sample-fingerprint-is-cached"))?;
                let cited = fallible_sample_reference(place, fingerprint)?;
                let slot = position.slot;
                let old_position = self
                    .identity_base
                    .saturating_add(u64::try_from(from + at).unwrap_or(u64::MAX));
                let held = self.tape.entry(old_position).is_some_and(|entry| {
                    matches!(entry, TapeEntry::Held(_) | TapeEntry::Anchored(..))
                });
                if held {
                    let text = fallible_clone_text(&position.reference.identity)?;
                    self.texts
                        .insert_journaled(&mut mark.text_journal, slot, text)?;
                }
                let position = self
                    .seen
                    .get_mut(from + at)
                    .ok_or_else(|| refusal::fault("canonical-sample-position-in-seen"))?;
                let previous = std::mem::replace(&mut position.reference, cited);
                mark.seen_reference_journal.push(from + at, previous);
            }
        }
        if self.reading == Reading::Snapshot {
            self.read_pending(
                first,
                ctx,
                &mut mark.tape_journal,
                &mut mark.snapshot_bytes_journal,
                &mut mark.snapshot_failed_journal,
                &mut mark.snapshot_environment_journal,
                !canonicalize_samples,
            )?;
        }
        if changed && canonicalize_samples {
            for offset in 0..tail_len {
                let canonical = from.saturating_add(offset);
                mark.pending_order_journal
                    .replace(&mut self.pending_order, offset, canonical)
                    .map_err(journal_refusal)?;
            }
            self.pending_identity = true;
            self.pending_requires_full_normalization = false;
            self.pending_dirty_from = None;
            self.pending_swaps.clear();
            self.pending_swaps_dirty = false;
        }
        Ok(())
    }

    /// The definite verdict of the clause's profile over the positions seen.
    #[implements("FR-643-AC-10", "FR-643-AC-12")]
    fn decided(
        &self,
        report: &ClauseRunReport,
        assertion: Option<ProgressAssertion>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ClauseDecision>, ClauseRefusal> {
        if fsl_eval::temporal::observed_root_atom(self.node.clause()).is_some() {
            return Ok(matches!(
                report.disposition,
                ClauseDisposition::Temporal(
                    TemporalVerdict::Violated { .. } | TemporalVerdict::Undefined { .. }
                )
            )
            .then_some(ClauseDecision::Current));
        }
        Ok(match self.node.clause().profile() {
            TemporalProfile::InfiniteTrace => matches!(
                report.disposition,
                ClauseDisposition::Temporal(
                    TemporalVerdict::Violated { .. }
                        | TemporalVerdict::Undefined { .. }
                        | TemporalVerdict::Holds
                        | TemporalVerdict::Inactive
                )
            )
            .then_some(ClauseDecision::Current),
            TemporalProfile::TimestampedEventFiniteWindow => {
                let closed = assertion.is_some_and(|a| a.scope == ProgressClosure::Closed)
                    && matches!(
                        report.disposition,
                        ClauseDisposition::Temporal(
                            TemporalVerdict::Violated { .. } | TemporalVerdict::Holds
                        )
                    );
                (decisive_window(report) || closed).then_some(ClauseDecision::Current)
            }
            // No guard has been true yet: a later position may still activate
            // the clause, so the open scope decides nothing.
            TemporalProfile::EventPositionFalseExtension
            | TemporalProfile::FixedSampleFalseExtension
                if matches!(
                    report.disposition,
                    ClauseDisposition::Temporal(TemporalVerdict::Inactive)
                ) =>
            {
                None
            }
            TemporalProfile::EventPositionFalseExtension
            | TemporalProfile::FixedSampleFalseExtension => self
                .open_scope(assertion, ctx)?
                .map(|report| ClauseDecision::Open(Box::new(report))),
            TemporalProfile::Timed => matches!(
                report.disposition,
                ClauseDisposition::Temporal(
                    TemporalVerdict::Violated { .. } | TemporalVerdict::Undefined { .. }
                )
            )
            .then_some(ClauseDecision::Current),
        })
    }

    /// FR-504's open-scope reading of the positions seen, when it is
    /// definite (a decisive basis). A fixed-sample clause over a
    /// `Progressed` trace reads under the latest `assertion` with scope
    /// `open`, so silent samples up to `min(W, through)` count; every other
    /// reading has `S = n - 1`. With no emission the reading is
    /// unauthenticated, as a `Finite` trace needs no binding.
    #[implements("FR-643-AC-12")]
    fn open_scope(
        &self,
        assertion: Option<ProgressAssertion>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ClauseRunReport>, ClauseRefusal> {
        let clause = self.node.clause();
        let binding = match (self.open.authentication.as_deref(), self.open_binding.get()) {
            (_, Some(binding)) => {
                ctx.bounds()
                    .poll()
                    .map_err(|stop| refusal::stopped(ctx, stop))?;
                binding.clone()
            }
            (Some(authentication), None) => {
                let binding = clause_trace_binding(
                    self.package,
                    clause.name(),
                    authentication.temporal(),
                    ctx,
                )
                .map_err(|stop| refusal::stopped(ctx, stop))?
                .ok_or_else(|| refusal::fault("closed-trace-clause-has-a-clock-row"))?;
                if self.monitor_progress.is_some() {
                    let _ = self.open_binding.set(binding.clone());
                }
                binding
            }
            (None, None) => TraceBinding {
                profile: clause.profile().identity().into(),
                clock_name: clause.clock().into(),
                parameters: fsl_package::ClockConfiguration::EventPosition {
                    sequence_authority: clause.clock().into(),
                },
            },
        };
        let Some(last) = self.position_count().checked_sub(1) else {
            return Ok(None);
        };
        let progress = match (clause.profile(), self.open.kind, assertion) {
            (
                TemporalProfile::FixedSampleFalseExtension,
                ClauseTraceKind::Progressed,
                Some(held),
            ) => ProgressAssertion {
                scope: ProgressClosure::Open,
                ..held
            },
            _ => ProgressAssertion {
                watermark: last,
                completeness: ProgressCompleteness::Complete { through: last },
                scope: ProgressClosure::Open,
                execution: ProgressClosure::Open,
            },
        };
        let trace = self.carried_trace(
            &self.open_trace,
            self.seen.len(),
            TraceInput::Progressed {
                trace: Vec::new(),
                progress,
                lower_boundary: self.open.lower_boundary,
                binding,
            },
            ctx,
        )?;
        let report = if assertion.is_none_or(|progress| progress.scope == ProgressClosure::Open) {
            self.run_with_monitor_window(&trace, self.seen.len(), true, ctx)
        } else {
            self.run(&trace, self.seen.len(), true, ctx)
        };
        // A stopped open-scope reading is the call's refusal, and so is one
        // that faulted: it is not an undecided clause.
        let report = construction_result(report)?;
        cancelled(ctx)?;
        if matches!(report.disposition, ClauseDisposition::EvaluateFault(_)) {
            return Err(report
                .disposition
                .into_evaluation_fault()
                .map_or_else(|| refusal::fault("open-scope-fault"), ClauseRefusal::Fault));
        }
        Ok(decisive_window(&report).then_some(report))
    }

    /// FR-820: the latest report.
    pub fn report(&self) -> Arc<ClauseRunReport> {
        Arc::clone(&self.report)
    }

    /// The position of the first snapshot whose FR-106 admission failed, as
    /// distinct from the clause's own admit refusals (an `over` that names no
    /// object). `None` for a state that holds no failed snapshot admission.
    #[implements("FR-350-AC-35")]
    pub fn failed_admission_position(&self) -> Option<u64> {
        self.first_failed_position()
    }

    /// Whether stable slot `slot` has its own FR-106 failure row.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub fn failed_admission_at_slot(&self, slot: u64) -> bool {
        self.objects.failed.contains_key(&slot)
    }

    /// The newest exact stamp and completeness boundary of a timed state.
    /// Non-timed states carry neither and return `None`.
    #[implements("FR-643-AC-4")]
    pub fn timed_bounds(&self) -> Option<(Option<ExactRational>, Option<ExactRational>)> {
        (self.open.kind == ClauseTraceKind::Timed)
            .then(|| (self.timed_stamps.last().copied(), self.through))
    }

    /// FR-820: the number of admitted positions the state holds by value.
    pub fn retained(&self) -> u64 {
        if self.timed_local_captures() && self.identity_limit.is_some() {
            let first = u64::try_from(self.timed.borrow().required_base()).unwrap_or(u64::MAX);
            return self.retained_capture_values(first);
        }
        match self.reading {
            Reading::Values if self.bounded_future_capture_samples() => self
                .value_activations
                .as_ref()
                .map_or(self.position_count(), |scan| {
                    self.position_count()
                        .saturating_sub(scan.borrow().needed_from())
                }),
            Reading::Values => u64::try_from(self.seen.len()).unwrap_or(u64::MAX),
            Reading::Observed => self.tape.held().saturating_add(self.uncovered_texts()),
            Reading::Refused => 0,
            Reading::Snapshot => self.objects.retained(),
            Reading::Streamed => u64::from(self.stop.is_some()).saturating_add(self.tape.held()),
            Reading::Subject => u64::try_from(self.values.len()).unwrap_or(u64::MAX),
        }
    }

    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    fn retained_capture_values(&self, first: u64) -> u64 {
        let count = if self.reading == Reading::Snapshot {
            self.seen
                .iter()
                .enumerate()
                .filter(|(offset, seen)| {
                    self.identity_base
                        .saturating_add(u64::try_from(*offset).unwrap_or(u64::MAX))
                        >= first
                        && self.objects.bytes.contains_key(&seen.slot)
                })
                .count()
        } else {
            self.seen
                .iter()
                .enumerate()
                .filter(|(offset, seen)| {
                    self.identity_base
                        .saturating_add(u64::try_from(*offset).unwrap_or(u64::MAX))
                        >= first
                        && self.texts.contains_key(&seen.slot)
                })
                .count()
        };
        u64::try_from(count).unwrap_or(u64::MAX)
    }

    /// The `Timestamped` positions progress does not cover yet whose sample
    /// is read into its letter but still named by its text, which orders it
    /// (FR-501 "Canonical order"): each holds that value.
    #[ix_trace_rs::string_edge]
    fn uncovered_texts(&self) -> u64 {
        if self.open.kind != ClauseTraceKind::Timestamped {
            return 0;
        }
        let from = self.evaluated.map_or(0, |(seen, _)| seen);
        let count = self
            .seen
            .iter()
            .zip(self.tape.entries())
            .skip(from)
            .filter(|(position, entry)| {
                position.reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY
                    && matches!(entry, TapeEntry::Read(_))
            })
            .count();
        u64::try_from(count).unwrap_or(u64::MAX)
    }

    /// FR-820: the number of position identities the state keeps for the
    /// counterexample it may still report. FR-330's counterexample lists every
    /// position of the prefix it was run over, so an unsettled clause cites
    /// each position seen.
    pub fn cited(&self) -> u64 {
        u64::try_from(
            self.seen
                .len()
                .saturating_add(self.streamed_identities.len()),
        )
        .unwrap_or(u64::MAX)
    }

    /// The number of admitted observations, including expired identities.
    pub fn position_count(&self) -> u64 {
        self.identity_base.saturating_add(self.cited())
    }

    /// Set the identity window for a monitor-only carried reading.
    pub fn limit_identities(&mut self, limit: u64) {
        self.evidence_limit = Some(limit);
        if self.bounded_future_capture_samples() {
            self.identity_limit = Some(limit);
        }
        if self.reading == Reading::Streamed && !self.lettered() {
            if self.identity_limit.is_none() {
                self.streamed_identities.extend(self.seen.drain(..));
            }
            self.identity_limit = Some(limit);
        }
        if self.finite_record_tape() {
            self.identity_limit = Some(limit);
            self.monitor_progress = Some(limit);
        }
        if self.reading == Reading::Snapshot
            && self.open.kind == ClauseTraceKind::Finite
            && self.stream.is_some()
            && self.node.clause().captures().is_empty()
        {
            self.identity_limit = Some(limit);
        }
        if self.open.kind == ClauseTraceKind::Timed
            && matches!(self.reading, Reading::Observed | Reading::Snapshot)
            && (self.node.clause().captures().is_empty() || self.timed_local_captures())
        {
            self.identity_limit = Some(limit);
        }
        if self.open.kind.carries_progress() {
            self.monitor_progress = Some(limit);
            if self.progress_record_aggregates()
                || matches!(self.reading, Reading::Observed | Reading::Snapshot)
                    && self.node.clause().aggregates().is_empty()
                    && (self.node.clause().captures().is_empty() || self.progress_local_captures())
            {
                self.identity_limit = Some(limit);
            }
        }
    }

    /// The monitor has retained the first report and resumes the live reader.
    pub fn resume_later_breaches(&mut self) {
        if self.identity_limit.is_some()
            && matches!(
                self.reading,
                Reading::Streamed | Reading::Snapshot | Reading::Subject
            )
            && self.open.kind == ClauseTraceKind::Finite
        {
            self.stream_following = true;
            self.progress_checkpoint = None;
        }
        if self.value_activations.is_some() {
            self.stream_following = true;
        }
        if self.identity_limit.is_some() && self.open.kind.carries_progress() {
            self.progress_following = true;
            self.progress_checkpoint = None;
        }
    }

    fn evidence_base(&self) -> u64 {
        self.evidence_limit.map_or(self.identity_base, |limit| {
            self.identity_base
                .max(self.position_count().saturating_sub(limit))
        })
    }

    fn push_streamed_identity(&mut self, seen: Seen) {
        if self.identity_limit.is_some() && self.reading == Reading::Streamed && !self.lettered() {
            self.streamed_identities.push_back(seen);
        } else {
            self.seen.push(seen);
        }
    }

    fn retained_evidence(&self, from: u64) -> impl Iterator<Item = &Seen> {
        let offset = from
            .max(self.evidence_base())
            .saturating_sub(self.identity_base);
        self.streamed_identities
            .iter()
            .chain(self.seen.iter())
            .skip(usize::try_from(offset).unwrap_or(usize::MAX))
    }

    fn monitor_prefix(
        &self,
        undefined: Option<u64>,
    ) -> fsl_replay_engine::observed_counterexample::MonitorPrefix {
        let first = self.evidence_base();
        let undefined_document = undefined.filter(|at| *at < first).and_then(|at| {
            if self.reading == Reading::Snapshot {
                let offset = usize::try_from(at.checked_sub(self.identity_base)?).ok()?;
                self.seen
                    .get(offset)
                    .map(|position| position.reference.clone())
            } else {
                Some(sample_index(at, None))
            }
        });
        fsl_replay_engine::observed_counterexample::MonitorPrefix {
            first,
            undefined_document,
            ..Default::default()
        }
    }

    /// Forget evicted identities after a monitor has committed the whole call.
    #[implements("FSpec-FR-364-AC-30", "FR-643-AC-29")]
    pub fn evict_identities(&mut self) {
        self.admission.get_mut().prune_committed_checkpoints();
        self.open_admission.get_mut().prune_committed_checkpoints();
        if self.progressed_observed_root() {
            let floor = self.window.get_mut().position_base();
            let newest =
                usize::try_from(self.position_count().saturating_sub(1)).unwrap_or(usize::MAX);
            self.evict_progress_positions(floor.min(newest));
            return;
        }
        if self.bounded_future_capture_samples() {
            let Some(scan) = self.value_activations.as_mut() else {
                return;
            };
            let needed = scan.get_mut().needed_from();
            scan.get_mut().forget_undefined_before(needed);
            for (offset, position) in self.seen.iter().enumerate() {
                let logical = self
                    .identity_base
                    .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                if logical < needed {
                    self.texts.remove(&position.slot);
                }
            }
            let base = self.evidence_base();
            let drop = usize::try_from(base - self.identity_base).unwrap_or(self.seen.len());
            if drop != 0 {
                for position in self.seen.iter().take(drop) {
                    self.texts.remove(&position.slot);
                }
                self.snapshot_prune_cursor = self.snapshot_prune_cursor.saturating_sub(drop);
                self.seen.drain(..drop);
                self.identity_base = base;
                self.trace.replace(None);
                self.evaluated = Some((self.seen.len(), None));
            }
            return;
        }
        if self.identity_limit.is_some() && self.finite_record_tape() {
            let live_floor = self.values.keys().next().copied().unwrap_or(u64::MAX);
            let floor = usize::try_from(live_floor).unwrap_or(usize::MAX);
            if self.stream_following {
                self.evict_progress_positions(floor);
            } else if self.evidence_base() > self.identity_base {
                self.evict_quiet_progress(floor);
            }
            return;
        }
        if self.identity_limit.is_some()
            && self.reading == Reading::Snapshot
            && self.open.kind == ClauseTraceKind::Finite
        {
            self.evict_finite_snapshots();
            return;
        }
        if self.open.kind == ClauseTraceKind::Timed
            && matches!(self.reading, Reading::Observed | Reading::Snapshot)
            && (self.node.clause().captures().is_empty() || self.timed_local_captures())
        {
            self.start_timed_window();
            let timed = self.timed.get_mut();
            timed.forget_before(timed.stamp_count());
            if self.identity_limit.is_some() {
                if self.timed_local_captures() {
                    let first = self.timed.get_mut().required_base();
                    self.evict_capture_values(first);
                }
                self.evict_timed_positions();
                return;
            }
        }
        let aggregates = self.progress_record_aggregates();
        if self.monitor_progress.is_some()
            && (self.node.clause().aggregates().is_empty() || aggregates)
        {
            let mut scan = self
                .monitor_window
                .borrow()
                .as_ref()
                .map(fsl_eval::temporal::WindowMonitor::position_base)
                .unwrap_or(usize::MAX);
            if aggregates {
                // A reader can need aggregate windows older than the oldest
                // formula anchor. Keep those observations and their timestamps.
                let first_value = self
                    .first_text_position()
                    .map_or(usize::MAX, |at| usize::try_from(at).unwrap_or(usize::MAX));
                scan = scan.min(first_value);
            } else {
                self.admission
                    .get_mut()
                    .forget_before(self.window.get_mut().position_base().min(scan));
                self.open_admission
                    .get_mut()
                    .forget_before(self.open_window.get_mut().position_base().min(scan));
            }
            if self.progress_following {
                self.evict_progress_positions(scan);
            } else if matches!(self.reading, Reading::Observed | Reading::Snapshot)
                && self.identity_limit.is_some()
                && self.evidence_base() > self.identity_base
            {
                self.evict_quiet_progress(scan);
            }
            return;
        }
        if self.identity_limit.is_none() {
            return;
        }
        let base = self.evidence_base();
        let drop_count =
            usize::try_from(base.saturating_sub(self.identity_base)).unwrap_or(self.seen.len());
        if drop_count == 0 {
            return;
        }
        let stopped = self.stop.as_ref().map(|(position, _)| *position);
        for (offset, position) in self.streamed_identities.iter().take(drop_count).enumerate() {
            let logical = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            if Some(logical) != stopped {
                self.texts.remove(&position.slot);
            }
        }
        self.snapshot_prune_cursor = self.snapshot_prune_cursor.saturating_sub(drop_count);
        self.streamed_identities.drain(..drop_count);
        self.identity_base = base;
        self.evaluated = Some((self.streamed_identities.len(), None));
    }

    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    fn evict_timed_positions(&mut self) {
        let base = self
            .evidence_base()
            .min(u64::try_from(self.timed.get_mut().position_base()).unwrap_or(u64::MAX));
        let drop_count =
            usize::try_from(base.saturating_sub(self.identity_base)).unwrap_or(self.seen.len());
        if drop_count == 0 {
            return;
        }
        self.objects.provisional_reads.rows.clear();
        self.objects.provisional_read_watermark = None;
        if self.timed_origin.is_none() {
            self.timed_origin = self.timed_stamps.first().copied();
        }
        for position in self.seen.iter().take(drop_count) {
            self.texts.remove(&position.slot);
            self.objects.bytes.remove(&position.slot);
            self.objects.environments.remove(&position.slot);
        }
        self.snapshot_prune_cursor = self.snapshot_prune_cursor.saturating_sub(drop_count);
        self.seen.drain(..drop_count);
        self.timed_stamps.drain(..drop_count);
        self.tape
            .forget_before(usize::try_from(base).unwrap_or(usize::MAX));
        for listing in [self.trace.get_mut(), self.open_trace.get_mut()] {
            if let Some(TraceInput::Timed { prefix, .. }) = listing {
                prefix.drain(..drop_count.min(prefix.len()));
            }
        }
        self.identity_base = base;
        self.evaluated = Some((self.seen.len(), None));
    }

    /// The activation cursor never returns to these tape slots.
    fn evict_capture_values(&mut self, first: usize) {
        let first = u64::try_from(first).unwrap_or(u64::MAX);
        let position_count = self.seen.len();
        for offset in 0..position_count {
            let logical = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            if logical < first {
                if let Some(position) = self.seen.get(offset) {
                    if self.reading == Reading::Snapshot {
                        self.objects.bytes.remove(&position.slot);
                        self.objects.environments.remove(&position.slot);
                    } else {
                        self.texts.remove(&position.slot);
                    }
                }
                if let Ok(at) = usize::try_from(logical) {
                    self.tape
                        .replace(at, TapeEntry::Read(TapeLetter::default()));
                }
            }
        }
    }

    fn start_timed_window(&mut self) {
        // Prepare the independent activation reader while the original
        // prefix is still available, before the next call crosses the window.
        if self.timed.get_mut().reads_breaches()
            || self
                .identity_limit
                .is_none_or(|limit| self.position_count() < limit)
        {
            return;
        }
        if !matches!(
            self.report.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Pending)
        ) {
            return;
        }
        let clause = self.node.clause();
        let multiple = matches!(
            clause.activation(),
            filament_checked::model::temporal::Activation::Each { .. }
        ) || matches!(
            clause
                .formula()
                .nodes()
                .get(clause.formula().root().index()),
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Always,
                ..
            })
        );
        if multiple {
            self.timed.get_mut().read_breaches();
            self.timed_searching = true;
        }
    }

    fn evict_quiet_progress(&mut self, scan: usize) {
        let (Some(main), Some(open)) = (
            self.window.get_mut().progress_state(),
            self.open_window.get_mut().progress_state(),
        ) else {
            return;
        };
        let summaries = [main, open];
        let Some(summary_floor) = summaries
            .iter()
            .flatten()
            .map(fsl_eval::temporal::WindowProgressState::position_base)
            .min()
        else {
            return;
        };
        if self.evict_progress_positions(scan.min(summary_floor)) {
            self.progress_checkpoint = Some(summaries);
        }
    }

    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    fn evict_progress_positions(&mut self, scan: usize) -> bool {
        let established = if self.progressed_observed_root() {
            // The root summarizes actual observations as soon as they are
            // accepted. The window cursor below tracks asserted progress.
            u64::try_from(self.window.get_mut().position_base()).unwrap_or(u64::MAX)
        } else {
            self.identity_base.saturating_add(
                u64::try_from(self.evaluated.map_or(0, |(seen, _)| seen)).unwrap_or(u64::MAX),
            )
        };
        let base = self
            .evidence_base()
            .min(u64::try_from(scan).unwrap_or(u64::MAX))
            .min(established)
            .min(self.position_count().saturating_sub(1));
        let drop_count =
            usize::try_from(base.saturating_sub(self.identity_base)).unwrap_or(self.seen.len());
        if drop_count == 0 {
            return false;
        }
        self.objects.provisional_reads.rows.clear();
        self.objects.provisional_read_watermark = None;
        std::mem::drop(self.provisional_trace.replace(None));
        if self.progress_origin.is_none() {
            self.progress_origin = self.seen.first().map(|position| position.stamp);
        }
        let stopped = self.stop.as_ref().map(|(at, _)| *at);
        for (offset, position) in self.seen.iter().take(drop_count).enumerate() {
            let logical = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            if Some(logical) != stopped {
                self.texts.remove(&position.slot);
            }
            self.objects.bytes.remove(&position.slot);
            self.objects.environments.remove(&position.slot);
        }
        self.snapshot_prune_cursor = self.snapshot_prune_cursor.saturating_sub(drop_count);
        self.seen.drain(..drop_count);
        self.tape
            .forget_before(usize::try_from(base).unwrap_or(usize::MAX));
        for listing in [self.trace.get_mut(), self.open_trace.get_mut()] {
            match listing {
                Some(TraceInput::Finite(trace)) => {
                    trace.drain(..drop_count.min(trace.len()));
                }
                Some(TraceInput::Progressed { trace, .. }) => {
                    trace.drain(..drop_count.min(trace.len()));
                }
                Some(TraceInput::Timestamped { observations, .. }) => {
                    observations.drain(..drop_count.min(observations.len()));
                }
                _ => {}
            }
        }
        self.identity_base = base;
        self.evaluated = self
            .evaluated
            .map(|(seen, assertion)| (seen.saturating_sub(drop_count), assertion));
        // Pending indices address the physical `seen` vector. Evicting a
        // committed prefix shifts every retained pending row by the same
        // amount; discard anything that was itself evicted.
        self.pending_order
            .retain(|position| *position >= drop_count);
        for position in &mut self.pending_order {
            *position -= drop_count;
        }
        let pending_start = self.evaluated.map_or(0, |(seen, _)| seen);
        self.pending_identity = self
            .pending_order
            .iter()
            .enumerate()
            .all(|(offset, position)| *position == pending_start + offset);
        self.pending_swaps.clear();
        self.pending_swaps_dirty = true;
        let base = usize::try_from(base).unwrap_or(usize::MAX);
        for (window, admission) in [
            (self.window.get_mut(), self.admission.get_mut()),
            (self.open_window.get_mut(), self.open_admission.get_mut()),
        ] {
            if window.position_base() < base {
                *window = CarriedWindow::default();
                admission.reset_listing();
            } else {
                admission.forget_before(base);
            }
        }
        true
    }

    #[implements("FR-820-AC-3", "FR-643-AC-29")]
    fn evict_finite_snapshots(&mut self) {
        let Some(stream) = &self.stream else {
            return;
        };
        let newest = self.position_count().saturating_sub(1);
        let floor = if self.stream_following || self.snapshot_origin_atom().is_some() {
            newest
        } else {
            stream.descent_floor().min(newest)
        };
        let floor = if self.stream_following {
            floor
        } else {
            self.objects.stop.map_or(floor, |at| floor.min(at))
        };
        let base = self.evidence_base().min(floor);
        let drop =
            usize::try_from(base.saturating_sub(self.identity_base)).unwrap_or(self.seen.len());
        if drop == 0 {
            return;
        }
        self.objects.provisional_reads.rows.clear();
        self.objects.provisional_read_watermark = None;
        for position in self.seen.iter().take(drop) {
            self.objects.bytes.remove(&position.slot);
            self.objects.environments.remove(&position.slot);
        }
        self.snapshot_prune_cursor = self.snapshot_prune_cursor.saturating_sub(drop);
        self.seen.drain(..drop);
        self.tape
            .forget_before(usize::try_from(base).unwrap_or(usize::MAX));
        self.identity_base = base;
        self.evaluated = self
            .evaluated
            .map(|(seen, progress)| (seen.saturating_sub(drop), progress));
    }

    /// FR-820: the state's bytes, read back by [`Self::from_bytes`].
    ///
    /// # Errors
    ///
    /// A fault when a capture's value has no state form.
    #[implements("FR-643-AC-4")]
    pub fn to_bytes(&self, ctx: &EvalContext<'_>) -> Result<Vec<u8>, ClauseRefusal> {
        let skip = if self.reading == Reading::Streamed && !self.lettered() {
            usize::try_from(self.evidence_base().saturating_sub(self.identity_base))
                .unwrap_or(usize::MAX)
        } else {
            0
        };
        let positions: Vec<Json> = self
            .streamed_identities
            .iter()
            .chain(self.seen.iter())
            .skip(skip)
            .enumerate()
            .map(|(index, position)| {
                let letter = match self.tape.entries().get(index) {
                    Some(TapeEntry::Read(letter) | TapeEntry::Anchored(_, letter)) => {
                        letter_json(letter)
                    }
                    Some(TapeEntry::Held(_) | TapeEntry::Object(_) | TapeEntry::ObjectSlot(_))
                    | None => Json::Null,
                };
                let document = match self.reading {
                    Reading::Snapshot => self.objects.bytes.get(&position.slot),
                    _ => self.snapshots.get(&position.reference),
                };
                // FR-993: a sample's identity is its index; its content
                // fingerprint is a member of its own, never part of the identity.
                let (identity, fingerprint) = match indexed_sample(&position.reference) {
                    Some((index, fingerprint)) => (index.to_string(), fingerprint),
                    None => (position.reference.identity.clone(), None),
                };
                json!({
                    "authority": position.reference.authority,
                    "identity": identity,
                    "fingerprint": fingerprint,
                    "stamp": position.stamp,
                    "absent": position.absent,
                    "order_key": position.order_key.as_ref().map(|key|
                        json!({"authority": key.authority, "key": key.key})),
                    "letter": letter,
                    "document": document
                        .map(|bytes| String::from_utf8_lossy(bytes).into_owned()),
                })
            })
            .collect();
        let timed = self.timed.borrow();
        let captures = if self.timed_origin_captures() {
            timed.origin_captures()
        } else {
            &self.captures
        }
        .iter()
        .map(|value| {
            capture_json(value, ctx)?.ok_or_else(|| refusal::fault("capture-has-a-state-form"))
        })
        .collect::<Result<Vec<_>, _>>()?;
        let observed_checkpoint =
            if self.progressed_observed_root() && self.identity_base != 0 {
                Some(self.window.borrow().observed_checkpoint().ok_or_else(|| {
                    refusal::fault("observed-root-retains-its-progress-checkpoint")
                })?)
            } else {
                None
            };
        let stream = match &self.stream {
            Some(stream) => stream
                .to_state()
                .and_then(|bytes| stream_json(&bytes))
                .ok_or_else(|| refusal::fault("stream-has-a-state-form"))?,
            None if observed_checkpoint.is_some() => {
                let (_, bytes) = observed_checkpoint
                    .as_ref()
                    .ok_or_else(|| refusal::fault("observed-root-has-a-state-form"))?;
                stream_json(bytes).ok_or_else(|| refusal::fault("stream-has-a-state-form"))?
            }
            None => {
                stream_json(b"null").ok_or_else(|| refusal::fault("stream-has-a-state-form"))?
            }
        };
        let mut document = json!({
            "format": CLAUSE_STATE_FORMAT,
            "clause": self.node.clause().name(),
            "reading": self.reading.name(),
            "positions": positions,
            "values": self.values.keys().collect::<Vec<_>>(),
            "texts": logical_map_entries(
                &self.texts,
                self.streamed_identities.iter().chain(self.seen.iter()),
                self.identity_base,
            )
            .into_iter()
            .map(|(position, text)| json!([position, text]))
            .collect::<Vec<_>>(),
            // A stop is refused, never carried in the state: the member is
            // always `null`.
            "exhausted": Json::Null,
            "stop": self.stop.as_ref().map(|(index, _)| *index).or(self.objects.stop),
            "pinned": self.pinned.iter().collect::<Vec<_>>(),
            "atoms": self.atom_values.iter().map(|((atom, position), value)|
                json!([atom, position, value])).collect::<Vec<_>>(),
            "undefined_atom": self.undefined_atom,
            "captures": captures,
            "progress": self.progress.map(assertion_json),
            "evaluated": self.evaluated.map(|(seen, assertion)| json!({
                "seen": seen,
                "progress": assertion.map(assertion_json),
            })),
        });
        if let Some(limit) = self.evidence_limit {
            let base = if self.reading == Reading::Streamed && !self.lettered() {
                self.evidence_base()
            } else {
                self.identity_base
            };
            document["identity_window"] = json!({"base": base, "limit": limit});
            if self.reading == Reading::Streamed && !self.lettered() {
                document["evaluated"]["seen"] = json!(positions.len());
            }
        }
        if let Some(origin) = self.progress_origin {
            document["progress_origin"] = json!(origin);
        }
        if self.reading == Reading::Snapshot
            && (self.identity_base > 0
                || (self.timed_local_captures() || self.progress_local_captures())
                    && matches!(self.objects.over, Some(Ok(_))))
        {
            let Some(Ok(over)) = &self.objects.over else {
                return Err(refusal::fault("snapshot-suffix-retains-its-binding"));
            };
            document["snapshot_over"] = capture_json(&Value::Reference(over.clone()), ctx)?
                .ok_or_else(|| refusal::fault("snapshot-binding-has-a-state-form"))?;
            if self.open.kind == ClauseTraceKind::Finite && self.stream_following {
                document["snapshot_following"] = Json::Bool(true);
            }
        }
        if let Some((summary, _)) = observed_checkpoint {
            document["progress_checkpoint"] = serde_json::to_value([Some(summary), None])
                .map_err(|_| refusal::fault("observed-root-progress-serializes"))?;
        } else if let Some(summaries) = &self.progress_checkpoint {
            document["progress_checkpoint"] = serde_json::to_value(summaries)
                .map_err(|_| refusal::fault("window-primary-summary-serializes"))?;
        }
        if let Some(monitor) = self.monitor_window.borrow().as_ref() {
            document["monitor_window"] = monitor
                .state()
                .map_err(|_| refusal::fault("monitor-window-has-a-state-form"))?;
        }
        if let Some(scan) = &self.value_activations {
            document["value_activations"] = serde_json::to_value(&*scan.borrow())
                .map_err(|_| refusal::fault("value-activations-serialize"))?;
        }
        if self.open.kind == ClauseTraceKind::Timed {
            document["timed"] = serde_json::to_value(TimedCheckpoint {
                stamps: self.timed_stamps.as_slice(),
                origin: self.timed_origin,
                searching: self.timed_searching,
                primary: self.timed_primary,
                cursor: {
                    let carry = self.timed.borrow();
                    let cursor = carry.activation_cursor();
                    (carry.reads_breaches()
                        && u64::try_from(cursor).ok() != Some(self.position_count()))
                    .then_some(cursor)
                },
                through: self.through,
                open: {
                    let carry = self.timed.borrow();
                    carry.reads_breaches().then(|| carry.open_activations())
                },
            })
            .map_err(|_| refusal::fault("timed-state-serializes"))?;
        }
        document_bytes(document, stream).ok_or_else(|| refusal::fault("state-serializes"))
    }

    /// FR-820: read back a state [`Self::to_bytes`] wrote for `clause`, under
    /// the same opening request. Its report is the evaluation the original
    /// last made over the letters. A timed undefined reading uses its
    /// original activation and the position where the value was read.
    ///
    /// # Errors
    ///
    /// [`ClauseRefusal::StateMismatch`] for bytes that are not this clause's
    /// closed `filament.clause-state/2`.
    #[ix_trace_rs::string_edge]
    #[implements("FR-643-AC-4", "FR-820-AC-3")]
    pub fn from_bytes(
        package: &'a fsl_package::CheckedPackage,
        clause: &'a CheckedTemporalClauseNode,
        request: &ClauseOpen<'a>,
        bytes: &[u8],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        let mut state = Self::open_in(package, clause, request, ctx)?;
        let (object, stream_member) = split_document(bytes).ok_or_else(mismatch)?;
        let stream_text = stream_member.get();
        const MEMBERS: [&str; 14] = [
            "exhausted",
            "texts",
            "atoms",
            "undefined_atom",
            "format",
            "stop",
            "clause",
            "reading",
            "positions",
            "values",
            "pinned",
            "captures",
            "progress",
            "evaluated",
        ];
        let timed = request.kind == ClauseTraceKind::Timed;
        let monitor_window = object.get("monitor_window");
        let identity_window = object.get("identity_window");
        let progress_origin = object.get("progress_origin");
        let progress_checkpoint = object.get("progress_checkpoint");
        let snapshot_over = object.get("snapshot_over");
        let snapshot_following = object.get("snapshot_following");
        let value_activations = object.get("value_activations");
        if object.len()
            != MEMBERS.len()
                + usize::from(timed)
                + usize::from(monitor_window.is_some())
                + usize::from(identity_window.is_some())
                + usize::from(progress_origin.is_some())
                + usize::from(progress_checkpoint.is_some())
                + usize::from(snapshot_over.is_some())
                + usize::from(snapshot_following.is_some())
                + usize::from(value_activations.is_some())
            || MEMBERS.iter().any(|member| !object.contains_key(*member))
            || timed != object.contains_key("timed")
            || object["format"] != CLAUSE_STATE_FORMAT
            || object["clause"] != clause.clause().name()
            || object["reading"] != state.reading.name()
            || (monitor_window.is_some() && !request.kind.carries_progress())
            || (progress_checkpoint.is_some() && progress_origin.is_none())
        {
            return Err(mismatch());
        }
        if let Some(window) = identity_window {
            let window = window
                .as_object()
                .filter(|members| members.len() == 2)
                .ok_or_else(mismatch)?;
            let base = window
                .get("base")
                .and_then(Json::as_u64)
                .ok_or_else(mismatch)?;
            let limit = window
                .get("limit")
                .and_then(Json::as_u64)
                .ok_or_else(mismatch)?;
            state.limit_identities(limit);
            if state.identity_limit.is_none() && base != 0 {
                return Err(mismatch());
            }
            state.identity_base = base;
        }
        if (request.kind.carries_progress() || state.finite_record_tape())
            && state.identity_base > 0
        {
            if request.kind.carries_progress()
                && monitor_window.is_none()
                && !state.progressed_observed_root()
            {
                return Err(mismatch());
            }
            state.progress_origin = Some(
                progress_origin
                    .and_then(Json::as_u64)
                    .ok_or_else(mismatch)?,
            );
            state.tape = LetterTape::starting_at(
                usize::try_from(state.identity_base).map_err(|_| mismatch())?,
            );
        } else if progress_origin.is_some() {
            return Err(mismatch());
        }
        if (state.reading == Reading::Snapshot
            && state.identity_base > 0
            && snapshot_over.is_none())
            || (snapshot_over.is_some()
                && (state.reading != Reading::Snapshot
                    || state.identity_base == 0
                        && !(state.timed_local_captures() || state.progress_local_captures())))
        {
            return Err(mismatch());
        }
        if let Some(saved) = snapshot_over {
            let Some(Value::Reference(over)) = capture_of(package, saved, ctx)? else {
                return Err(mismatch());
            };
            if request
                .over
                .as_ref()
                .is_none_or(|object| over.object().as_str() != object.key)
            {
                return Err(mismatch());
            }
            state.objects.over = Some(Ok(over));
        }
        if let Some(following) = snapshot_following {
            if following.as_bool() != Some(true)
                || request.kind != ClauseTraceKind::Finite
                || snapshot_over.is_none()
            {
                return Err(mismatch());
            }
            state.stream_following = true;
        }
        if request.kind == ClauseTraceKind::Finite && snapshot_over.is_some() {
            state.tape = LetterTape::starting_at(
                usize::try_from(state.identity_base).map_err(|_| mismatch())?,
            );
        }
        let mut open_activations = None;
        let mut timed_cursor = None;
        if timed {
            let Object(timing): Object<TimedCheckpoint<Vec<ExactRational>>> =
                serde_json::from_value(object["timed"].clone()).map_err(|_| mismatch())?;
            state.timed_stamps = timing.stamps;
            state.timed_origin = timing.origin;
            state.timed_searching = timing.searching;
            state.timed_primary = timing.primary;
            state.through = timing.through;
            open_activations = timing.open;
            timed_cursor = timing.cursor;
            if state.identity_base > 0 {
                let origin = state.timed_origin.ok_or_else(mismatch)?;
                let base = usize::try_from(state.identity_base).map_err(|_| mismatch())?;
                if origin.numerator() < 0
                    || open_activations.is_none()
                    || state
                        .timed_stamps
                        .first()
                        .is_none_or(|first| timed_order(origin, *first).is_gt())
                {
                    return Err(mismatch());
                }
                state.tape = LetterTape::starting_at(base);
                state
                    .timed
                    .get_mut()
                    .restore_origin(base, timed_value(origin, ctx)?);
            } else if state.timed_origin.is_some() {
                return Err(mismatch());
            }
            if state.timed_stamps.iter().any(|stamp| stamp.numerator() < 0)
                || !state
                    .timed_stamps
                    .windows(2)
                    .all(|pair| timed_order(pair[0], pair[1]).is_le())
                || state.through.is_some_and(|through| {
                    through.numerator() < 0
                        || state
                            .timed_stamps
                            .last()
                            .is_some_and(|stamp| timed_order(through, *stamp).is_lt())
                })
            {
                return Err(mismatch());
            }
        }
        let record = match &clause.clause().over().1 {
            ValueType::Composite(record) => Some(record.clone()),
            _ => None,
        };
        // A held sample is admitted again from its canonical text: the text
        // the state holds for it, or the identity of a position a reading
        // that runs the batch evaluation again names by its text.
        let mut texts = BTreeMap::new();
        for entry in object["texts"].as_array().ok_or_else(mismatch)? {
            let index = entry[0].as_u64().ok_or_else(mismatch)?;
            let text = entry[1].as_str().ok_or_else(mismatch)?;
            let copied = fallible_clone_text(text)?;
            texts.insert(index, copied.clone());
            state.texts.insert_fallible(index, copied)?;
        }
        let admit = |index: u64,
                     reference: &DocumentRef,
                     ctx: &EvalContext<'_>|
         -> Result<Value, ClauseRefusal> {
            let record = record.as_ref().ok_or_else(mismatch)?;
            let text = texts.get(&index).unwrap_or(&reference.identity);
            admit_record_sample(
                package.checked().scope().types(),
                record,
                text.as_bytes(),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|failure| match failure {
                fsl_semantics::model::observation::RecordFailure::Stopped(stop) => {
                    refusal::stopped(ctx, stop)
                }
                fsl_semantics::model::observation::RecordFailure::Record(_) => mismatch(),
            })
        };
        // A held sample is shared on the tape, reserved under the bounds.
        let held = |index: u64,
                    reference: &DocumentRef,
                    ctx: &EvalContext<'_>|
         -> Result<filament_exact::StorageBox<Value>, ClauseRefusal> {
            filament_exact::StorageBox::admitted(
                admit(index, reference, ctx)?,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|stop| refusal::stopped(ctx, stop))
        };
        let positions = object["positions"].as_array().ok_or_else(mismatch)?;
        for position in positions {
            let seen = state
                .identity_base
                .checked_add(state.cited())
                .ok_or_else(mismatch)?;
            let mut reference = DocumentRef {
                authority: fallible_clone_text(
                    position["authority"].as_str().ok_or_else(mismatch)?,
                )?,
                identity: fallible_clone_text(position["identity"].as_str().ok_or_else(mismatch)?)?,
            };
            let mut fingerprint = None;
            // FR-993: a sample cited by its index takes back its fingerprint.
            match &position["fingerprint"] {
                Json::Null => {}
                Json::String(saved_fingerprint) => {
                    let index = indexed_sample(&reference)
                        .filter(|(_, held)| held.is_none())
                        .map(|(index, _)| index)
                        .ok_or_else(mismatch)?;
                    reference = fallible_sample_reference(index, saved_fingerprint)?;
                    fingerprint = Some(fallible_clone_text(saved_fingerprint)?);
                }
                _ => return Err(mismatch()),
            }
            let order_key = match &position["order_key"] {
                Json::Null => None,
                key => Some(TimestampedOrderKey {
                    authority: fallible_clone_text(
                        key["authority"].as_str().ok_or_else(mismatch)?,
                    )?,
                    key: key["key"].as_i64().ok_or_else(mismatch)?,
                }),
            };
            let absent_rows = position["absent"].as_array().ok_or_else(mismatch)?;
            let mut absent = Vec::new();
            absent
                .try_reserve_exact(absent_rows.len())
                .map_err(|_| allocation_refusal(absent_rows.len().saturating_mul(8)))?;
            for atom in absent_rows {
                absent.push(atom.as_u64().ok_or_else(mismatch)?);
            }
            if fingerprint.is_none()
                && state.open.kind == ClauseTraceKind::Timestamped
                && state.reading == Reading::Observed
                && reference.authority == fsl_replay_spine::spine::SAMPLE_AUTHORITY
            {
                fingerprint = Some(
                    super::temporal::sample_fingerprint_with_fallible(&reference.identity, &absent)
                        .map_err(fingerprint_refusal)?,
                );
            }
            if state.reading == Reading::Snapshot {
                state.restore_snapshot_position(
                    seen,
                    position["document"]
                        .as_str()
                        .map(fallible_clone_text)
                        .transpose()?,
                    &position["letter"],
                    ctx,
                )?;
            } else if let Some(document) = position.get("document").and_then(Json::as_str) {
                state.snapshots.insert(
                    reference.clone(),
                    fallible_clone_text(document)?.into_bytes(),
                );
            }
            if matches!(state.reading, Reading::Subject | Reading::Observed) || state.lettered() {
                let entry = match &position["letter"] {
                    Json::Null => TapeEntry::Held(held(seen, &reference, ctx)?),
                    letter => {
                        let letter = letter_of(letter).ok_or_else(mismatch)?;
                        // A sample whose text is held is an anchor still read
                        // as a window member.
                        if texts.contains_key(&seen) {
                            TapeEntry::Anchored(held(seen, &reference, ctx)?, letter)
                        } else {
                            TapeEntry::Read(letter)
                        }
                    }
                };
                state.tape.push(entry);
            }
            let stamp = position["stamp"].as_u64().ok_or_else(mismatch)?;
            state.newest_stamp = Some(state.newest_stamp.map_or(stamp, |latest| latest.max(stamp)));
            state.push_streamed_identity(Seen {
                slot: seen,
                fingerprint,
                reference,
                stamp,
                order_key,
                // Written ascending without repeats.
                absent: if absent.windows(2).all(|pair| pair[0] < pair[1]) {
                    absent
                } else {
                    return Err(mismatch());
                },
            });
        }
        let captures = object["captures"]
            .as_array()
            .ok_or_else(mismatch)?
            .iter()
            .map(|capture| capture_of(package, capture, ctx)?.ok_or_else(mismatch))
            .collect::<Result<Vec<_>, _>>()?;
        if state.timed_origin_captures() {
            if !captures.is_empty() && captures.len() != clause.clause().captures().len() {
                return Err(mismatch());
            }
            state.timed.get_mut().restore_origin_captures(captures);
        } else {
            state.captures = captures;
        }
        state
            .resume_timed(open_activations, timed_cursor)
            .ok_or_else(mismatch)?;
        if let Some(saved) = value_activations {
            if state.reading != Reading::Values
                || request.kind != ClauseTraceKind::Finite
                || !state.tracks_value_activations()
            {
                return Err(mismatch());
            }
            let scan: ValueActivations =
                serde_json::from_value(saved.clone()).map_err(|_| mismatch())?;
            if !scan.fits(state.position_count()) {
                return Err(mismatch());
            }
            if state.bounded_future_capture_samples() {
                let end = state.position_count();
                let start = state.first_text_position().unwrap_or(end);
                if start > scan.needed_from()
                    || !state.texts.keys().copied().eq(start..end)
                    || state
                        .seen
                        .iter()
                        .zip(state.identity_base..end)
                        .any(|(position, at)| {
                            indexed_sample(&position.reference) != Some((at, None))
                        })
                {
                    return Err(mismatch());
                }
            }
            state.value_activations = Some(RefCell::new(scan));
        } else if state.bounded_future_capture_samples() {
            return Err(mismatch());
        }
        if let Some(primary) = state.timed_primary {
            if !state.timed_searching || !state.timed.get_mut().reads_breaches() {
                return Err(mismatch());
            }
            if state.reading == Reading::Snapshot {
                if state.validate_retained_snapshot_reads(state.seen.len(), ctx)? {
                    return Err(mismatch());
                }
            }
            let read = state.seen.len();
            let report = {
                let trace = state.trace_of(read, Self::open_assertion(), ctx)?;
                state.run(&trace, read, false, ctx)
            };
            let verdict = match primary {
                TimedPrimary::False { at } if at < state.position_count() => {
                    state.first_timed_violation(at, &report)
                }
                TimedPrimary::False { .. } => return Err(mismatch()),
                TimedPrimary::Undefined {
                    at,
                    activation: Some(activation),
                    atom,
                } if state.timed_local_captures() => {
                    if at >= state.position_count() || activation > at {
                        return Err(mismatch());
                    }
                    let timed = state.timed.borrow();
                    let captures = timed.origin_captures();
                    let undefined = if state.reading == Reading::Snapshot {
                        let Some(Ok(over)) = &state.objects.over else {
                            return Err(mismatch());
                        };
                        state.with_snapshot_read_view(|tape| {
                            fsl_eval::temporal::read_timed_undefined(
                                package,
                                clause,
                                fsl_eval::temporal::ObservedPositions::ObjectTape {
                                    tape,
                                    over,
                                    from: 0,
                                },
                                state.position_count(),
                                (activation, at, atom),
                                captures,
                                ctx,
                            )
                        })
                    } else {
                        fsl_eval::temporal::read_timed_undefined(
                            package,
                            clause,
                            fsl_eval::temporal::ObservedPositions::Tape {
                                tape: &state.tape,
                                captures: &[],
                            },
                            state.position_count(),
                            (activation, at, atom),
                            captures,
                            ctx,
                        )
                    };
                    let undefined = undefined
                        .map_err(refusal::letter)?
                        .filter(|read| read.position.index() == at)
                        .ok_or_else(mismatch)?;
                    state.undefined_breach(undefined, ctx)
                }
                TimedPrimary::Undefined { at, .. } => {
                    let read = match state.tape.entry(at) {
                        Some(TapeEntry::Held(sample) | TapeEntry::Anchored(sample, _)) => {
                            read_sample_stop(package, clause, sample, at, ctx)
                        }
                        Some(TapeEntry::Object(environment)) => {
                            let Some(Ok(over)) = &state.objects.over else {
                                return Err(mismatch());
                            };
                            fsl_eval::temporal::read_object_stop(
                                package,
                                clause,
                                (environment, over),
                                at,
                                ctx,
                            )
                        }
                        Some(TapeEntry::ObjectSlot(slot)) => {
                            let Some(environment) = state.objects.environments.get(slot) else {
                                return Err(mismatch());
                            };
                            let Some(Ok(over)) = &state.objects.over else {
                                return Err(mismatch());
                            };
                            fsl_eval::temporal::read_object_stop(
                                package,
                                clause,
                                (environment, over),
                                at,
                                ctx,
                            )
                        }
                        _ => return Err(mismatch()),
                    };
                    let undefined = read.undefined.ok_or_else(mismatch)?;
                    state.undefined_breach(undefined, ctx)
                }
            };
            state.report = Arc::new(verdict);
            state.evaluated = Some((read, None));
            cancelled(ctx)?;
            return Ok(state);
        }
        if timed && (state.identity_base > 0 || state.timed_searching) {
            if !matches!(state.reading, Reading::Observed | Reading::Snapshot)
                || (!state.node.clause().captures().is_empty() && !state.timed_local_captures())
                || (!state.timed_origin_captures() && !state.captures.is_empty())
                || ["values", "pinned", "atoms"].iter().any(|member| {
                    object[*member]
                        .as_array()
                        .is_none_or(|items| !items.is_empty())
                })
                || !object["exhausted"].is_null()
                || !object["stop"].is_null()
            {
                return Err(mismatch());
            }
            if state.reading == Reading::Snapshot {
                if state.validate_retained_snapshot_reads(state.seen.len(), ctx)? {
                    return Err(mismatch());
                }
            }
            state.evaluated = Some((state.seen.len(), None));
            cancelled(ctx)?;
            return Ok(state);
        }
        let indices = |member: &str| -> Result<Vec<u64>, ClauseRefusal> {
            object[member]
                .as_array()
                .ok_or_else(mismatch)?
                .iter()
                .map(|index| index.as_u64().ok_or_else(mismatch))
                .collect()
        };
        for index in indices("values")? {
            let position = state
                .seen
                .get(
                    usize::try_from(
                        index
                            .checked_sub(state.identity_base)
                            .ok_or_else(mismatch)?,
                    )
                    .map_err(|_| mismatch())?,
                )
                .ok_or_else(mismatch)?;
            let value = admit(index, &position.reference, ctx)?;
            state.values.insert(index, value);
        }
        state.pinned = indices("pinned")?.into_iter().collect();
        state.progress = match &object["progress"] {
            Json::Null => None,
            value => Some(assertion_of(value).ok_or_else(mismatch)?),
        };
        if let Some(summaries) = progress_checkpoint {
            let summaries: [Option<fsl_eval::temporal::WindowProgressState>; 2] =
                serde_json::from_value(summaries.clone()).map_err(|_| mismatch())?;
            let base = usize::try_from(state.identity_base).map_err(|_| mismatch())?;
            let positions = usize::try_from(state.position_count()).map_err(|_| mismatch())?;
            let origin = state.progress_origin.ok_or_else(mismatch)?;
            if summaries.iter().all(Option::is_none)
                || !summaries
                    .iter()
                    .flatten()
                    .all(|summary| summary.fits(base, positions, origin))
            {
                return Err(mismatch());
            }
            if state.progressed_observed_root() {
                let [Some(main), None] = summaries else {
                    return Err(mismatch());
                };
                let stream = ClauseStream::from_state(clause.clause(), stream_text.as_bytes(), ctx)
                    .map_err(refusal::stream)?
                    .ok_or_else(mismatch)?;
                let undefined = if let Some(at) = stream.stopped() {
                    let Some(TapeEntry::Held(sample)) = state.tape.entry(at) else {
                        return Err(mismatch());
                    };
                    let read = read_sample_stop(package, clause, sample, at, ctx);
                    if read.stopped.is_some() {
                        return Err(mismatch());
                    }
                    read.undefined
                } else {
                    None
                };
                cancelled(ctx)?;
                if !state
                    .window
                    .get_mut()
                    .restore_observed_checkpoint(main, stream, positions, undefined)
                {
                    return Err(mismatch());
                }
            } else {
                let [main, open] = summaries.clone();
                state.window.get_mut().restore_progress(main);
                state.open_window.get_mut().restore_progress(open);
                state.progress_checkpoint = Some(summaries);
            }
        } else if state.progress_origin.is_some() && request.kind.carries_progress() {
            let evaluated = object["evaluated"].as_object().ok_or_else(mismatch)?;
            let seen = evaluated
                .get("seen")
                .and_then(Json::as_u64)
                .and_then(|seen| usize::try_from(seen).ok())
                .filter(|seen| *seen <= state.seen.len())
                .ok_or_else(mismatch)?;
            let assertion = match evaluated.get("progress") {
                None | Some(Json::Null) => None,
                Some(value) => Some(assertion_of(value).ok_or_else(mismatch)?),
            };
            state.evaluated = Some((seen, assertion));
            if state.reading == Reading::Snapshot {
                state.restore_snapshot(stream_text, object["stop"].as_u64(), ctx)?;
            }
            let positions = usize::try_from(state.position_count()).map_err(|_| mismatch())?;
            let monitor = monitor_window.cloned().ok_or_else(mismatch)?;
            let monitor = fsl_eval::temporal::WindowMonitor::from_state(monitor, positions)
                .ok_or_else(mismatch)?;
            state.monitor_window.replace(Some(monitor));
            state.evaluated = Some((seen, assertion));
            cancelled(ctx)?;
            return Ok(state);
        }
        // A stop is refused, never carried in a state, so a state that names
        // one is not this format's.
        if !object["exhausted"].is_null() {
            return Err(mismatch());
        }
        if state.reading == Reading::Subject {
            for entry in object["atoms"].as_array().ok_or_else(mismatch)? {
                let atom = entry[0]
                    .as_u64()
                    .and_then(|atom| usize::try_from(atom).ok());
                let position = entry[1].as_u64();
                let value = match &entry[2] {
                    Json::Null => None,
                    value => Some(value.as_bool().ok_or_else(mismatch)?),
                };
                let (Some(atom), Some(position)) = (atom, position) else {
                    return Err(mismatch());
                };
                state.atom_values.insert((atom, position), value);
            }
            state.undefined_atom = match &object["undefined_atom"] {
                Json::Null => None,
                atom => Some(
                    atom.as_u64()
                        .and_then(|atom| usize::try_from(atom).ok())
                        .ok_or_else(mismatch)?,
                ),
            };
            state.stream = match stream_text {
                "null" => None,
                carried => Some(
                    ClauseStream::from_state(clause.clause(), carried.as_bytes(), ctx)
                        .map_err(refusal::stream)?
                        .ok_or_else(mismatch)?,
                ),
            };
            if let Some(stream) = state.stream.as_mut() {
                // The stop's records are read again from the pinned window.
                let read = reread_subject_stop(
                    package,
                    clause,
                    stream,
                    &state.values,
                    &state.captures,
                    request.limits.max_window_values,
                    ctx,
                );
                state.first_undefined = read.first_undefined;
            }
        }
        if state.reading == Reading::Snapshot {
            if let Json::Object(evaluated) = &object["evaluated"] {
                let seen = evaluated
                    .get("seen")
                    .and_then(Json::as_u64)
                    .and_then(|seen| usize::try_from(seen).ok())
                    .filter(|seen| *seen <= state.seen.len())
                    .ok_or_else(mismatch)?;
                let assertion = match evaluated.get("progress") {
                    None | Some(Json::Null) => None,
                    Some(value) => Some(assertion_of(value).ok_or_else(mismatch)?),
                };
                state.evaluated = Some((seen, assertion));
            }
            state.restore_snapshot(stream_text, object["stop"].as_u64(), ctx)?;
            if request.kind == ClauseTraceKind::Finite {
                if state
                    .stream
                    .as_ref()
                    .is_some_and(|stream| stream.len() != state.position_count())
                {
                    return Err(mismatch());
                }
                if !state.seen.is_empty() {
                    let report = state.snapshot_finite_report(ctx);
                    // A read-back the call's bounds stopped is its refusal.
                    if let Some(refusal) = report_stop(&report) {
                        return Err(refusal);
                    }
                    state.report = Arc::new(report);
                    state.evaluated = Some((state.seen.len(), None));
                }
                cancelled(ctx)?;
                return Ok(state);
            }
        }
        if state.reading == Reading::Streamed {
            let mut stream = ClauseStream::from_state(clause.clause(), stream_text.as_bytes(), ctx)
                .map_err(refusal::stream)?
                .ok_or_else(mismatch)?;
            if stream.len() != state.position_count()
                || (!state.lettered() && state.identity_base != state.evidence_base())
            {
                return Err(mismatch());
            }
            if let Some(index) = object["stop"].as_u64() {
                if index >= state.position_count() {
                    return Err(mismatch());
                }
                let position = index
                    .checked_sub(state.identity_base)
                    .and_then(|index| usize::try_from(index).ok())
                    .and_then(|offset| {
                        state
                            .streamed_identities
                            .get(offset)
                            .or_else(|| state.seen.get(offset))
                    });
                let sample = match position {
                    Some(position) => admit(index, &position.reference, ctx),
                    None if state.texts.contains_key(&index) => {
                        admit(index, &sample_index(index, None), ctx)
                    }
                    None => Err(mismatch()),
                }?;
                let read = read_sample_stop(package, clause, &sample, index, ctx);
                let refused = match &read.stopped {
                    Some(fsl_eval::temporal::HoldsStop::Refused { at, .. }) => Some(*at),
                    _ => None,
                };
                stream.restore_stop(
                    read.undefined
                        .map(|first| fsl_eval::temporal::UndefinedEvaluation {
                            at: first.position,
                            cause: first.cause,
                        }),
                    refused,
                );
                state.stop = Some((index, sample));
            }
            cancelled(ctx)?;
            let report = state.streamed_report(Some(&mut stream), state.stop.as_ref(), ctx)?;
            if let Some(refusal) = report_stop(&report) {
                return Err(refusal);
            }
            state.report = Arc::new(report);
            state.stream = Some(stream);
            state.evaluated = Some((state.seen.len(), None));
            return Ok(state);
        }
        if let Json::Object(evaluated) = &object["evaluated"] {
            let seen = evaluated
                .get("seen")
                .and_then(Json::as_u64)
                .and_then(|seen| usize::try_from(seen).ok())
                .filter(|seen| *seen <= state.seen.len())
                .ok_or_else(mismatch)?;
            let assertion = match evaluated.get("progress") {
                None | Some(Json::Null) => None,
                Some(value) => Some(assertion_of(value).ok_or_else(mismatch)?),
            };
            // The root's carry may include accepted observations above the
            // retained assertion. Rebuild its current prefix below.
            if !(state.progressed_observed_root()
                && state.live_sample_prefix(state.progress).is_some())
            {
                let mut report = if state.reading == Reading::Subject {
                    state.subject_stream_report(ctx)
                } else if state.reading == Reading::Refused {
                    state.refused_report(ctx)?
                } else {
                    let trace = state.trace_of(
                        seen,
                        assertion.unwrap_or_else(Self::open_assertion),
                        ctx,
                    )?;
                    state.run(&trace, seen, false, ctx)
                };
                if let Some(at) = state
                    .value_activations
                    .as_ref()
                    .and_then(|scan| scan.borrow().primary_false)
                {
                    report = state.first_timed_violation(at, &report);
                }
                // A read-back the call's bounds stopped is its refusal.
                if let Some(refusal) = report_stop(&report) {
                    return Err(refusal);
                }
                state.report = Arc::new(report);
                if state.progressed_observed_root() {
                    state.window.get_mut().take_observed_breaches();
                }
                cancelled(ctx)?;
            }
            state.evaluated = Some((seen, assertion));
        }
        if (state.open.kind == ClauseTraceKind::Timestamped
            && !state.seen.is_empty()
            && !state.evaluable(state.progress))
            || state.live_sample_prefix(state.progress).is_some()
        {
            let mut transaction = state.mark_in(ctx, false)?;
            state.provisional_advance(state.progress, false, ctx, &mut transaction)?;
        } else if state.open.kind == ClauseTraceKind::Progressed
            && state.node.clause().profile() == TemporalProfile::EventPositionFalseExtension
            && !state.evaluable(state.progress)
        {
            // A deciding event-position observation does not need a progress
            // assertion. Recover the same open reading used for publication.
            let mut mark = state.mark_in(ctx, false)?;
            state.evaluate(state.progress, false, ctx, &mut mark)?;
        }
        if let Some(monitor) = monitor_window {
            let positions = usize::try_from(state.position_count()).map_err(|_| mismatch())?;
            *state.monitor_window.get_mut() = Some(
                fsl_eval::temporal::WindowMonitor::from_state(monitor.clone(), positions)
                    .ok_or_else(mismatch)?,
            );
        }
        Ok(state)
    }

    /// Check a timed state's stamps against the positions read back, and resume
    /// reading for later breaches from the `open` activations it carried; `None`
    /// for a state that is not one this clause writes.
    #[implements("FR-643-AC-19")]
    fn resume_timed(&mut self, open: Option<Vec<usize>>, cursor: Option<usize>) -> Option<()> {
        let seen = self.seen.len();
        if self.open.kind == ClauseTraceKind::Timed && self.timed_stamps.len() != seen {
            return None;
        }
        if let Some(open) = open {
            let end = usize::try_from(self.position_count()).ok()?;
            let base = usize::try_from(self.identity_base).ok()?;
            let cursor = cursor.unwrap_or(end);
            if !open.windows(2).all(|pair| pair[0] < pair[1])
                || !(base..=end).contains(&cursor)
                || open.first().is_some_and(|first| *first < base)
                || open.last().is_some_and(|last| *last >= cursor)
            {
                return None;
            }
            self.timed.get_mut().resume_breaches(cursor, open);
        } else if cursor.is_some() {
            return None;
        }
        Some(())
    }
}

/// FR-820: keep only the first `len` positions of a carried trace listing.
fn truncate_listing(cell: &mut RefCell<Option<TraceInput>>, len: usize) {
    match cell.get_mut() {
        Some(TraceInput::Progressed { trace: list, .. } | TraceInput::Finite(list)) => {
            list.truncate(len);
        }
        Some(TraceInput::Timestamped { observations, .. }) => observations.truncate(len),
        Some(TraceInput::Timed { .. } | TraceInput::Lasso { .. } | TraceInput::Model { .. })
        | None => {}
    }
}

fn letter_json(letter: &TapeLetter) -> Json {
    let atoms: Vec<Json> = letter
        .atoms()
        .iter()
        .map(|(node, reading)| match reading {
            TapeReading::True => json!([node, true]),
            TapeReading::False => json!([node, false]),
            TapeReading::Insufficient(data) => {
                json!([node, {"count": data.count, "min_count": data.min_count}])
            }
        })
        .collect();
    json!({
        "atoms": atoms,
        "activation": letter.activation(),
        "captures": letter.captures(),
    })
}

fn letter_of(value: &Json) -> Option<TapeLetter> {
    let object = value.as_object()?;
    if object.len() != 3 {
        return None;
    }
    let atoms = object
        .get("atoms")?
        .as_array()?
        .iter()
        .map(|pair| {
            let [node, reading] = pair.as_array()?.as_slice() else {
                return None;
            };
            let node = usize::try_from(node.as_u64()?).ok()?;
            let reading = match reading {
                Json::Bool(true) => TapeReading::True,
                Json::Bool(false) => TapeReading::False,
                Json::Object(data) => TapeReading::Insufficient(InsufficientData {
                    count: data.get("count")?.as_u64()?,
                    min_count: data.get("min_count")?.as_u64()?,
                }),
                _ => return None,
            };
            Some((node, reading))
        })
        .collect::<Option<Vec<_>>>()?;
    let activation = match object.get("activation")? {
        Json::Null => None,
        Json::Bool(value) => Some(*value),
        _ => return None,
    };
    let captures = object.get("captures")?.as_bool()?;
    Some(TapeLetter::new(atoms, activation, captures))
}

/// A captured value's state form (FR-860): a capture keeps the value it took
/// at its activation across a restore, so the state writes it. A value is
/// written in FR-269's element encoding, which carries its kind and type; a
/// `Timestamp`, which that encoding has no form for, is written as its
/// canonical nanosecond text.
fn capture_json(value: &Value, ctx: &EvalContext<'_>) -> Result<Option<Json>, ClauseRefusal> {
    match value {
        Value::Timestamp(stamp) => Ok(Some(json!({"timestamp": stamp.nanoseconds().to_string()}))),
        value => fsl_replay_base::result::encode_state_value(
            value,
            &fsl_foundation::identity_text::WireLimits::new(ctx.bounds(), ctx.builder()),
        )
        .map(|text| text.map(Json::String))
        .map_err(|stop| refusal::stopped(ctx, stop)),
    }
}

fn capture_of(
    package: &fsl_package::CheckedPackage,
    value: &Json,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ClauseRefusal> {
    match value {
        Json::String(element) => fsl_replay_base::result::decode_state_value(
            package,
            element,
            fsl_foundation::identity_text::WireLimits::new(ctx.bounds(), ctx.builder()),
        )
        .map_err(|stop| refusal::stopped(ctx, stop)),
        Json::Object(object) if object.len() == 1 => {
            let Some(text) = object.get("timestamp").and_then(Json::as_str) else {
                return Ok(None);
            };
            // A spelling that is not a timestamp's is no state form; any
            // other stop of the read is carried.
            match filament_exact::Timestamp::from_canonical_text(text, ctx.bounds())
            {
                Ok(stamp) => Ok(Some(Value::Timestamp(stamp))),
                Err(filament_exact::Stop::Semantic(_)) => Ok(None),
                Err(stop) => Err(refusal::stopped(ctx, stop)),
            }
        }
        _ => Ok(None),
    }
}

/// A progress assertion as its state form.
pub fn assertion_json(assertion: ProgressAssertion) -> Json {
    json!({
        "watermark": assertion.watermark,
        "complete": match assertion.completeness {
            ProgressCompleteness::Complete { through } => json!(through),
            ProgressCompleteness::Incomplete => Json::Null,
        },
        "scope_closed": assertion.scope == ProgressClosure::Closed,
        "execution_closed": assertion.execution == ProgressClosure::Closed,
    })
}

/// A progress assertion read from its state form.
pub fn assertion_of(value: &Json) -> Option<ProgressAssertion> {
    let closure = |closed: bool| {
        if closed {
            ProgressClosure::Closed
        } else {
            ProgressClosure::Open
        }
    };
    Some(ProgressAssertion {
        watermark: value["watermark"].as_u64()?,
        completeness: match &value["complete"] {
            Json::Null => ProgressCompleteness::Incomplete,
            through => ProgressCompleteness::Complete {
                through: through.as_u64()?,
            },
        },
        scope: closure(value["scope_closed"].as_bool()?),
        execution: closure(value["execution_closed"].as_bool()?),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Decimal, EnumMember, Integer, Timestamp, VariantId};
    use filament_semantic_value::checking::CheckMode;
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-643-AC-29")]
    fn late_insertion_never_moves_the_read_watermark_past_a_cached_stop() {
        assert_eq!(pending_read_dirty_watermark(Some(7), 12), Some(7));
        assert_eq!(pending_read_dirty_watermark(Some(12), 7), Some(7));
        assert_eq!(pending_read_dirty_watermark(None, 7), None);
    }

    fn package() -> fsl_package::CheckedPackage {
        let mut declarations = fsl_semantics::check::PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let bounds = fsl_replay_spine::route::test_bounds();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 24);
        declarations.types = TypeEnvironment::bounded(
            [CompositeDeclaration::new(
                fsl_replay_base::test_support::fixture_node(8),
                "CaptureFixture",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "flag",
                    ValueType::Boolean,
                    filament_exact::Presence::Required,
                )]),
            )],
            [],
            filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
            &bounds,
            &storage,
        )
        .expect("the capture fixture type admits");
        fsl_package::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    filament_semantic_value::checking::CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .expect("the empty fixture package checks"),
        )
    }

    /// FR-501's stable order may move positions, while the checkpoint's
    /// logical text and snapshot rows must restore the same bytes after undo.
    #[test]
    fn stable_side_table_slots_round_trip_through_late_order_rollback() {
        let seen = || {
            (0..3)
                .map(|slot| Seen {
                    slot,
                    fingerprint: None,
                    reference: fsl_semantics::model::observation::DocumentRef {
                        authority: "sample".to_owned(),
                        identity: slot.to_string(),
                    },
                    stamp: slot,
                    order_key: None,
                    absent: Vec::new(),
                })
                .collect::<Vec<_>>()
        };
        let texts = BTreeMap::from([
            (0, "text-0".to_owned()),
            (1, "text-1".to_owned()),
            (2, "text-2".to_owned()),
        ]);
        let snapshots = BTreeMap::from([
            (0, "bytes-0".to_owned()),
            (1, "bytes-1".to_owned()),
            (2, "bytes-2".to_owned()),
        ]);
        let failures = BTreeMap::from([(1, "failure-1".to_owned()), (2, "failure-2".to_owned())]);
        let checkpoint = |positions: &[Seen]| {
            let texts = logical_map_entries(&texts, positions.iter(), 0);
            let snapshots = logical_map_entries(&snapshots, positions.iter(), 0);
            let failures = logical_map_entries(&failures, positions.iter(), 0);
            serde_json::to_vec(&json!({
                "texts": texts,
                "snapshots": snapshots,
                "failures": failures,
            }))
            .expect("the checkpoint has a JSON form")
        };
        let mut positions = seen();
        let original = checkpoint(&positions);
        let mut journal = fsl_replay_base::transactions::VecJournal::new(&positions);
        let prepared = journal
            .prepare_permutation(&positions, 0..positions.len(), &[2, 1, 0])
            .expect("the late order is admitted");
        journal.apply_permutation(&mut positions, prepared);
        assert_ne!(checkpoint(&positions), original);

        journal.rollback(&mut positions);
        assert_eq!(checkpoint(&positions), original);
    }

    #[test]
    fn borrowed_timestamped_view_preserves_absolute_sample_identity() {
        let fingerprint = "sha256:0123456789abcdef";
        let seen = vec![Seen {
            slot: 5,
            fingerprint: Some(fingerprint.to_owned()),
            reference: sample_index(5, Some(fingerprint)),
            stamp: 12,
            order_key: Some(TimestampedOrderKey {
                authority: "fixture-order".to_owned(),
                key: 7,
            }),
            absent: Vec::new(),
        }];
        let projected = vec![(0, format!("0#{fingerprint}"))];
        let source = SeenTimestampedReadSource {
            seen: &seen,
            from: 0,
            pending_order: &[0],
            canonical_identities: &projected,
            projection_cursor: Cell::new(None),
            #[cfg(feature = "test-support")]
            fail_progress_reservation: false,
        };
        let window = TimestampedWindow {
            binding: None,
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: LateInputs::default(),
        };
        let view = TimestampedReadView {
            source: TimestampedObservationSourceRef::Borrowed(&source),
            progress: ProgressAssertion {
                watermark: 12,
                completeness: ProgressCompleteness::Incomplete,
                scope: ProgressClosure::Open,
                execution: ProgressClosure::Open,
            },
            validated_prefix: 0,
            window: &window,
            source_indices: None,
            effective_arrivals: None,
        };
        let row = view.get(0).expect("one canonical row is present");
        let expected = sample_index(0, Some(fingerprint));

        assert_eq!(row.authority, expected.authority);
        assert_eq!(row.identity, expected.identity);
        assert_eq!(row.stamp, 12);
        assert_eq!(
            row.order_key.map(|key| (key.authority.as_str(), key.key)),
            Some(("fixture-order", 7)),
        );
        assert_eq!(source.projection_cursor.get(), Some(0));
        let view_wire = serde_json::to_vec(&serde_json::json!({
            "authority": row.authority,
            "identity": row.identity,
            "stamp": row.stamp,
            "order_key": {"authority": "fixture-order", "key": 7},
        }))
        .expect("the borrowed view serializes");
        let expected_wire = serde_json::to_vec(&serde_json::json!({
            "authority": expected.authority,
            "identity": expected.identity,
            "stamp": 12,
            "order_key": {"authority": "fixture-order", "key": 7},
        }))
        .expect("the canonical sample identity serializes");
        assert_eq!(view_wire, expected_wire);
    }

    #[test]
    fn borrowed_projection_cursor_seeds_by_partition_then_advances() {
        let seen: Vec<_> = (0..100)
            .map(|index| Seen {
                slot: index as u64,
                fingerprint: None,
                reference: sample_index(index as u64, None),
                stamp: index as u64,
                order_key: None,
                absent: Vec::new(),
            })
            .collect();
        let pending_order: Vec<_> = (0..seen.len()).collect();
        let canonical_identities: Vec<_> = (0..seen.len())
            .step_by(10)
            .map(|index| (index, format!("{index}#projection")))
            .collect();
        let source = SeenTimestampedReadSource {
            seen: &seen,
            from: 0,
            pending_order: &pending_order,
            canonical_identities: &canonical_identities,
            projection_cursor: Cell::new(None),
            #[cfg(feature = "test-support")]
            fail_progress_reservation: false,
        };

        let row = source.get(90).expect("the high offset is present");
        assert_eq!(row.identity, "90#projection");
        assert_eq!(source.projection_cursor.get(), Some(9));

        let next = source.get(91).expect("the next offset is present");
        assert_eq!(next.identity, "91");
        assert_eq!(source.projection_cursor.get(), Some(10));
    }

    /// FR-501's provisional canonical view reads late timestamped positions
    /// through stable tape slots; the serialized tape remains in arrival order.
    #[test]
    fn pending_tape_view_maps_adjacent_inversions_without_mutating_arrival_order() {
        let mut tape = LetterTape::new();
        for _ in 0..5 {
            tape.push(TapeEntry::Read(TapeLetter::default()));
        }
        let arrival = (0..5)
            .map(|index| {
                tape.entry(index).expect("the arrival tape holds each slot") as *const TapeEntry
            })
            .collect::<Vec<_>>();
        let pending_order = [0, 2, 1, 4, 3];
        let view = PendingTapeReadView {
            tape: &tape,
            identity_base: 0,
            pending_from: 0,
            pending_order: &pending_order,
            ordered: true,
        };

        for (logical, source) in pending_order.into_iter().enumerate() {
            let entry = fsl_eval::temporal::TapeReadView::entry(
                &view,
                u64::try_from(logical).expect("a small index"),
            )
            .expect("the logical tape holds each slot");
            assert!(std::ptr::eq(entry, arrival[source]));
        }
        for (position, expected) in arrival.into_iter().enumerate() {
            assert!(std::ptr::eq(
                tape.entry(u64::try_from(position).expect("a small index"))
                    .expect("the arrival tape holds each slot"),
                expected
            ));
        }
    }

    /// A late held sample's text follows its source slot when the visible
    /// timestamp order moves that sample ahead of a different observation.
    #[test]
    fn late_held_text_stays_with_its_source_slot() {
        let reference = |identity: &str| fsl_semantics::model::observation::DocumentRef {
            authority: "sample".to_owned(),
            identity: identity.to_owned(),
        };
        let mut positions = vec![
            Seen {
                slot: 0,
                fingerprint: None,
                reference: reference("early"),
                stamp: 1,
                order_key: None,
                absent: Vec::new(),
            },
            Seen {
                slot: 1,
                fingerprint: None,
                reference: reference("late-held"),
                stamp: 2,
                order_key: None,
                absent: Vec::new(),
            },
        ];
        let mut texts = BTreeMap::from([
            (0, "early-text".to_owned()),
            (1, "late-held-text".to_owned()),
        ]);
        // This is the order_covered path: the replacement's stable source
        // slot owns the retained text, even though it lands at index zero.
        texts.insert(positions[1].slot, "late-held-text".to_owned());
        positions.swap(0, 1);
        positions[0].reference = reference("canonical-0");
        let mapped = logical_map_entries(&texts, positions.iter(), 0);
        let mapped = mapped
            .iter()
            .map(|(index, text)| (*index, text.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(mapped, [(0, "late-held-text"), (1, "early-text")]);
    }

    /// TC-902 (FR-356-AC-5): a clause state document whose stream member nests
    /// 100,000 deep is written and split on a 512 KiB stack, without the
    /// stream becoming a recursive value.
    #[ix_trace_rs::trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn a_deep_stream_member_is_embedded_and_split_on_a_small_stack() {
        const DEPTH: usize = 100_000;
        let worker = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let text = format!("{}0{}", "[".repeat(DEPTH), "]".repeat(DEPTH));
                let stream = stream_json(text.as_bytes()).expect("a deep member");
                let bytes = document_bytes(json!({"format": "f", "values": []}), stream)
                    .expect("the document is written");
                let (others, carried) = split_document(&bytes).expect("the document splits");
                assert_eq!(others.len(), 2);
                assert_eq!(carried.get(), text);
                assert!(bytes.starts_with(b"{\"format\":\"f\",\"stream\":[["));
            })
            .expect("spawn a 512 KiB thread");
        worker.join().expect("no overflow");
    }

    /// FR-860: an enum, decimal or timestamp capture has a state form, and
    /// reads back to the value it was written from.
    #[test]
    fn enum_decimal_and_timestamp_captures_round_trip() {
        let package = package();
        let bounds = fsl_replay_spine::route::test_bounds();
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let variant = VariantId::construct(
            fsl_replay_base::test_support::fixture_node(7),
            "busy".to_owned(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("a variant has a name");
        let enum_member = EnumMember::construct(variant, 1);
        let decimal = Decimal::from_coefficient(Integer::from(-1250_i64), 2, ctx.bounds())
            .expect("the decimal is admitted");
        let values = [
            Value::Enum(enum_member),
            Value::Decimal(decimal),
            Value::Timestamp(
                Timestamp::from_canonical_text("1700000000000000123", ctx.bounds())
                    .expect("canonical"),
            ),
            Value::Boolean(true),
        ];
        for value in values {
            let written = capture_json(&value, &ctx)
                .ok()
                .flatten()
                .expect("the capture has a state form");
            let read = capture_of(&package, &written, &ctx)
                .ok()
                .flatten()
                .expect("the state form reads back");
            assert_eq!(
                filament_exact::compare_keys_bounded(&read, &value, ctx.bounds())
                    .ok()
                    .flatten(),
                Some(std::cmp::Ordering::Equal),
                "{written}"
            );
        }
    }
}
