// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 (ADR-018 EN-1, first phase): [`check_model`] decides a safety item
//! over every behaviour of a model subject: a reachable invariant (TP-1), a
//! bounded MLTL clause (TP-2), an infinite-trace safety clause (TP-3), or the
//! deadlock-freedom item.
//!
//! Each item gets the deterministic bad-prefix monitor of its formula
//! (ADR-018 SM-6), built lazily in `fsl-eval`'s automaton kernel over the
//! clause's translation (`always holds(not deadlocked)` for the
//! deadlock-freedom item), and the engine explores the product of the
//! subject's state graph with it breadth-first in FR-101's canonical order:
//! initial states by ascending state-key bytes, successors by
//! transition-identity bytes then post-state key bytes. A product state is
//! (model state, monitor state of each instance), keyed by the model state's
//! FR-101 key and the monitor states' graph-local numbers. The translation
//! materializes its states only as the monitor reaches them, and the run's
//! automaton-state count is those states; both they and the monitor's own
//! states are bounded by `max_automaton_states` (ADR-018 IV-6).
//!
//! A clause's letter is read when its product state is created, for each
//! instance of the clause's `over` binding: every atom of the clause at every
//! position the claim reads (ADR-018 UE-1, FR-125). A TP-2 `on origin` claim
//! reads positions 0 to its horizon `h`, and its later positions evaluate no
//! atom; every other claim reads every position. The first product state in breadth-first
//! order whose letter is undefined, whose monitor state rejects, whose
//! expansion evaluates a contract conjunction undefined, whose bounded
//! closure rejects, or (for the deadlock-freedom item) that is deadlocked
//! ends the run with the canonical path to it (ADR-018 UE-4, DL-4, DL-7).
//! Once a bad state is created no later state is, and the states before it
//! are still expanded in order, so an earlier expansion-time violation wins.
//!
//! At a terminal model state a TP-2 clause closes its monitor by the bounded
//! profile's closed-boundary rule: the following positions read every atom
//! false (FSpec FR-091), until the monitor rejects or repeats. A TP-1 or TP-3
//! clause instead takes one terminal stutter edge, re-reading the terminal
//! letter (FR-125); its counterexample is the model prefix to the terminal
//! state, whose behaviour is that prefix stuttered forever.
//!
//! A run proves an item only when its frontier empties with no state bad:
//! every reachable product state was examined. When checking is requested,
//! `Holds` carries the independently checked closure certificate (FR-338).
//! Otherwise `HoldsUnchecked` carries the engine verdict with no certificate.
//! The certificate holds, for a TP-1 clause under infinite-trace and the
//! deadlock-freedom item, every explored model state with the canonical key,
//! under each instance's context, of the carried root; for a bounded clause
//! `eventually[0,u] holds(A)` or `always[0,u] holds(A)` on origin under a
//! bounded or the infinite-trace profile, or `on each` (guarded or not) over a
//! model subject under a bounded profile (TP-2), every explored model state
//! with the key of the bounded monitor state it was read to, which the run
//! follows beside its own monitor's. A run that reaches its
//! horizon with a state left unexpanded settles V-5; a run that reaches a
//! limit or is cancelled settles V-7; neither is ever `Holds`.
//!
//! A protocol subject's steps that do not count (ADR-027 PB-3) leave interval
//! distance where it was, so a cycle of them can keep an interval eventuality
//! open for ever. The run records those steps between the product states that
//! owe an eventuality; after a frontier that empties, a cycle fair under the
//! scheduler constraints of FR-212 and the clause's own is a behaviour that
//! never meets the interval, and the run settles with its lasso. A cycle the
//! scheduler constraints exclude, because a thread can still move, is no
//! behaviour and the run proves.
//!
//! An infinite-trace TP-3 clause on origin over a model subject (past and
//! interval operators included) is keyed by the viable elementary
//! configurations of its bad-prefix monitor state (FR-338 `["safety",
//! branches]`): every explored model state with the key of the monitor state
//! it was read to. A TP-3 clause over a protocol subject, or any other
//! shape with no canonical translation, carries an empty closure certificate,
//! which the core checker cannot admit, so it never settles `proved`. A
//! liveness clause (TP-4) is decided by `liveness`,
//! which adds the second phase; an `on each` activation with a `when`
//! condition is read through [`ModelLetters::activation`] at each position
//! the clause reads. A clause with no instance is `Undecided(NoInstance)`
//! before any state is explored (FR-125).

use filament_checked::model::temporal::CheckedTemporalClause;
use filament_checked::model::temporal::FormulaNode;
use fsl_eval::simulation::model::{FootprintError, ModelKeyError, ModelKeyExpansionError};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use ix_trace_rs::implements;

#[cfg(test)]
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::num::NonZeroUsize;
#[cfg(test)]
use std::sync::atomic::{AtomicUsize, Ordering};
#[cfg(test)]
use std::sync::Arc;
use std::sync::Mutex;

use super::zero_progress::{FairLoop, ZeroProgress, ZeroProgressError};
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CaptureSite;
use filament_checked::model::temporal::FormulaNodeId as EvaluatorFormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Stop, StorageLease};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::InitialStream;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;

use crate::model_check::exec;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::fairness::{FairnessConstraint, PropertyForm};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_engine_kernel::model_check::protocol_certificate::{check_item, clause_claim};
use fsl_eval::automaton::{
    capture_lanes_supported, closure_shape, invariant_atom, is_safety_translated, translate,
    translate_counted, translate_per_activation, Atom, AutomatonError, AutomatonKind, BoundedState,
    BoundedTranslation, CaptureBound, CaptureVector, CapturedLane, Gba, GbaBuilder, Guard, Letter,
    Monitor, OnEachStep, SafetyAutomaton, SafetyState, SafetyStates, StateId, SubjectKind,
};
use fsl_eval::fairness::{EdgeLabel, Vertex};
use fsl_eval::model_subject::{
    AtomStop, ModelInstance, ModelLetters, ModelSubject, ProtocolSubject,
};
use fsl_eval::simulation::model::{
    check_model_bounds, guard_stop, ClaimBindings, EmptyClaim, ExpansionReader, GuardSite,
    GuardStop, ModelFinding, ModelSimState, ModelSystem, PackedProductDirectory,
    ProtocolDefinition, TerminalClass,
};
#[cfg(feature = "test-support")]
use fsl_eval::simulation::protocol::CycleReads;
use fsl_eval::simulation::protocol::{
    check_package_protocol_bounds, check_protocol_bounds, live_instance_bound,
    visible as protocol_visible, AnchorName, Capacities, ClaimReads, DataRace, MemoryModel,
    PackageProtocolProgram, ProtocolFootprintError, ProtocolPreparation, ProtocolRefusal,
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepReads, SubjectMemory,
    WeakAccessShape, DEFAULT_MEMORY_BOUND,
};
use fsl_eval::simulation::{
    any_affects, independent, ConstraintValue, Cut, Expansion, ExpansionFailure, ExpansionLimit,
    InitialStateRefusal, Location, NativeExpansionError, NativeExpansionOrdinal,
    NativeExpansionProviderStop, NativeKernelProviderFailure, NotSimulated, OfferedReductions,
    Permutation, SubjectSystem, SubjectTransition, SymmetryGroup, TransitionSystem,
};
use fsl_eval::simulation::{StateKey, StateKeyError};
use fsl_eval::smt::SmtEncodingLimits;
use fsl_eval::temporal::{AtomReading, CaptureReading, UndefinedCause};
use fsl_foundation::budget::Budget;
use fsl_foundation::{diagnostic::EncodingRefusal, Setting};
use fsl_package_base::TemporalClockSelection;
use fsl_replay_base::certificate::closure::vocabulary::CertificateRequest;
use fsl_replay_base::certificate::subject::vocabulary::CheckedSubject;
use fsl_replay_base::instance_records::vocabulary::{
    Combined, InstanceRecordStep as FoldStep, InstanceVerdict,
};
use fsl_replay_base::limits::{model_check_limits::ModelCheckLimits, SmtRunLimits};
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, Lasso, LoopProofCounterexample, LoopProofFailure, LoopProofObligation,
    ModelStep, Race, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::model_check::identity::ClauseRootRefusal;
use fsl_replay_base::model_check::item::{
    CheckItem, Instance, ItemRefusal, ModelCheckItem, Translation,
};
use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
use fsl_replay_base::model_check::outcome::{
    MemoryCause, ModelCheckOutcome, ReductionCause, RunStats, UndecidedCause,
};
use fsl_replay_base::proof_result::proof_certificate::{
    ClosureCertificate, ProductStateRef, ProofCertificate,
};
use fsl_replay_base::proof_result::{InstanceBound, MemoryBound, MemoryBoundMember};
use fsl_replay_base::result::terminal_data::{IncompleteCause, ModelCheckLimit};

use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_semantics::model::observation::AdmissionFailure;
use smallvec::SmallVec;

mod lanes;
mod product;
pub(super) mod scalar_seen;
use super::ample::{Atoms, Por};
use super::concretise::{Lift, LiftStop};
use super::fair_walk::FairModel;
use super::false_extension::false_extension_rejects;
use super::graph::{drive_fifo, CandidateAdmission, RetainedTransitionSystem};
use super::initial::{admit_bounded_initial, admit_initial, Refused};
use super::native_prepare::{
    self, NativePreparationError, NativePreparationLimits, NativePreparationRoute, PreparationMeter,
};
use super::reduce::{self, InstanceGroup, TableForm};
use crate::model_check::refusal::{fault, ModelCheckRefusal};
use fsl_engine_kernel::{engine_kernel::subject::published_item_budget, instance_records};
use fsl_replay_base::model_check::fingerprint::{fingerprint, FingerprintOptions};
use fsl_replay_base::model_check::spill::{Frontier, Resident, Scratch, SeenSet, StateKeyStore};
use fsl_route::reductions::Reductions;
use lanes::{keyable, LaneStore};

pub(super) use fsl_eval::simulation::BOUND_POSITIONS;

/// Resident consumer merge workspace for one ordered-commit tile.
/// `descriptor_count` deducts the watermark, winner, challenger, continuation,
/// two independent comparison cursors, bounded findings summary, head task,
/// comparison scratch and external key lease before admitting descriptor
/// storage. Each supplied byte count is the exact retained size, not an
/// estimate. Producer tile allowances and staged-output slots/bytes are
/// separate pools and never increase this consumer descriptor capacity.
/// This layout does not yet wire either side into production builder denials;
/// the packed-consumer adapter must populate both pools from active leases.
#[derive(Clone, Copy, Debug)]
pub(super) struct CommitTileBudget {
    pub(super) rows: usize,
    pub(super) bytes: u64,
    /// Key/projection storage has its own producer lease and is not available
    /// for candidate descriptors.
    pub(super) leased_key_bytes: u64,
    /// Resident exclusive watermark and ordering-key handle.
    pub(super) watermark_bytes: u64,
    /// Retained current winner while a challenger is examined.
    pub(super) retained_winner_bytes: u64,
    /// One challenger descriptor plus comparison handle.
    pub(super) challenger_bytes: u64,
    /// Replay continuation and parent pin retained across tiles.
    pub(super) continuation_bytes: u64,
    /// Streamed key-comparison scratch, excluding externally leased bytes.
    pub(super) comparison_scratch_bytes: u64,
    /// First independent streamed comparison cursor.
    pub(super) first_comparison_cursor_bytes: u64,
    /// Second independent streamed comparison cursor.
    pub(super) second_comparison_cursor_bytes: u64,
    /// Bounded accumulator for user-visible findings.
    pub(super) findings_accumulator_bytes: u64,
    /// Reserved descriptor for the earliest unfinished head task.
    pub(super) head_task_descriptor_bytes: u64,
    /// Producer-owned page allowance, separate from consumer staging.
    pub(super) producer_tile_rows: usize,
    pub(super) producer_tile_bytes: u64,
    /// Consumer staged-successor allowance, separate from producer pages.
    pub(super) staged_output_slots: usize,
    pub(super) staged_output_bytes: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum CommitTileError<E = std::convert::Infallible> {
    NoCapacity,
    Allocation { bytes: u64 },
    Replay(E),
    Cancelled(E),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CommitTileTail {
    /// The stream ended before filling the descriptor allowance.
    Exhausted,
    /// The tile filled its allowance; more rows may remain. The consumer must
    /// continue from the returned watermark.
    ContinueAfterWatermark,
}

#[derive(Debug)]
pub(super) struct CommitTile<T> {
    pub(super) rows: Vec<T>,
    pub(super) tail: CommitTileTail,
}

/// Borrowed canonical successor order. Key descriptors implement stable
/// `Ord` and may compare leased/projected bytes incrementally; consumers do
/// not gather or decode the projected state. Candidate occurrence is the
/// final total-order tie.
#[derive(Debug)]
pub(super) struct PackedEdgeOrder<'a, T: Ord + ?Sized, P: Ord + ?Sized> {
    pub(super) transition: &'a T,
    pub(super) post_key: &'a P,
    pub(super) occurrence: u128,
}

impl<T: Ord + ?Sized, P: Ord + ?Sized> Copy for PackedEdgeOrder<'_, T, P> {}

impl<T: Ord + ?Sized, P: Ord + ?Sized> Clone for PackedEdgeOrder<'_, T, P> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Shared ordering primitive used by both EN-1 consumers. `post_key` is
/// compared through its key abstraction, which may stream canonical bytes
/// from a lease or file without decoding it.
pub(super) fn compare_packed_edge_parts<T: Ord + ?Sized, P: Ord + ?Sized, O: Ord>(
    left_transition: &T,
    left_post_key: &P,
    left_occurrence: &O,
    right_transition: &T,
    right_post_key: &P,
    right_occurrence: &O,
) -> std::cmp::Ordering {
    left_transition
        .cmp(right_transition)
        .then_with(|| left_post_key.cmp(right_post_key))
        .then_with(|| left_occurrence.cmp(right_occurrence))
}

/// Safety-consumer ordering entry point, kept separate so its call site can
/// be checked against the state-graph `EdgePos` comparator in one fixture.
pub(super) fn compare_materialized_successor_order<T: Ord + ?Sized, P: Ord + ?Sized>(
    left_transition: &T,
    left_post_key: &P,
    left_occurrence: u128,
    right_transition: &T,
    right_post_key: &P,
    right_occurrence: u128,
) -> std::cmp::Ordering {
    compare_packed_edge_parts(
        left_transition,
        left_post_key,
        &left_occurrence,
        right_transition,
        right_post_key,
        &right_occurrence,
    )
}

impl<T: Ord + ?Sized, P: Ord + ?Sized> Ord for PackedEdgeOrder<'_, T, P> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        compare_packed_edge_parts(
            self.transition,
            &self.post_key,
            &self.occurrence,
            other.transition,
            &other.post_key,
            &other.occurrence,
        )
    }
}

impl<T: Ord + ?Sized, P: Ord + ?Sized> PartialOrd for PackedEdgeOrder<'_, T, P> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord + ?Sized, P: Ord + ?Sized> PartialEq for PackedEdgeOrder<'_, T, P> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl<T: Ord + ?Sized, P: Ord + ?Sized> Eq for PackedEdgeOrder<'_, T, P> {}

/// A validated packed successor can be adopted into the next parent row only
/// through the producer's custody operation. This adapter intentionally
/// receives the producer-validated successor, parent identities, row arena,
/// and route context; consumers do not rebuild post-state rows or origin data.
/// The associated ID has the producer's binding/parent/local/global ordinal
/// tuple. Its post-key outcome is the producer's `Encoded`, `Projected`,
/// `Refused`, or `DeferredStop` sum; `Projected` supplies borrowed canonical
/// RFC 8785 byte-order descriptor to `PackedEdgeOrder` without unpacking the
/// row or gathering its projection.
/// This is an adapter boundary only: the producer's types are not in the
/// current dependency surface, and today's EN-1 call sites still materialize
/// states before sorting. Do not count this trait or the shared comparator as
/// live packed-consumer adoption until both call sites bind the producer's
/// validated successor and adoption API.
pub(super) trait NativeSuccessorAdopter {
    type NativeCandidateId;
    type NativePostKeyOutcome;
    type Parent;
    /// Producer-validated `NativeSuccessor` retaining post_state,
    /// transition_key, post_key, origin_delta, writes, and invariant results.
    type NativeSuccessor;
    type NextParent;
    type NativeRowArena;
    type EvalContext;
    type NativeStoredParentRow;
    type Error;

    fn adopt_successor(
        &mut self,
        parent: &Self::Parent,
        validated_successor: Self::NativeSuccessor,
        next_parent: &Self::NextParent,
        arena: &mut Self::NativeRowArena,
        ctx: &mut Self::EvalContext,
    ) -> Result<Self::NativeStoredParentRow, Self::Error>;
}

impl CommitTileBudget {
    /// Fixed-size descriptors share the row and byte bounds. Variable key
    /// bytes are held under their own lease at the producer/consumer boundary.
    pub(super) fn descriptor_count<T>(self) -> usize {
        let reserved = [
            self.leased_key_bytes,
            self.watermark_bytes,
            self.retained_winner_bytes,
            self.challenger_bytes,
            self.continuation_bytes,
            self.comparison_scratch_bytes,
            self.first_comparison_cursor_bytes,
            self.second_comparison_cursor_bytes,
            self.findings_accumulator_bytes,
            self.head_task_descriptor_bytes,
        ]
        .into_iter()
        .try_fold(0_u64, u64::checked_add);
        let Some(descriptor_bytes) = reserved.and_then(|reserved| self.bytes.checked_sub(reserved))
        else {
            return 0;
        };
        if self.rows == 0 || descriptor_bytes == 0 {
            return 0;
        }
        let size = std::mem::size_of::<T>().max(1) as u64;
        self.rows
            .min(usize::try_from(descriptor_bytes / size).unwrap_or(usize::MAX))
    }
}

/// Copy a bounded prefix from a producer-proven canonical iterator. This is
/// the split-action fast path: it performs no key comparisons and keeps the
/// producer's occurrence order intact.
pub(super) fn ordered_commit_tile<I, T>(
    rows: &mut I,
    budget: CommitTileBudget,
    demand: bool,
) -> Result<CommitTile<T>, CommitTileError>
where
    I: Iterator<Item = T>,
{
    if !demand {
        return Ok(CommitTile {
            rows: Vec::new(),
            tail: CommitTileTail::Exhausted,
        });
    }
    let limit = budget.descriptor_count::<T>();
    if limit == 0 {
        return Err(CommitTileError::NoCapacity);
    }
    let bytes = limit
        .checked_mul(std::mem::size_of::<T>().max(1))
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(CommitTileError::Allocation { bytes: u64::MAX })?;
    let mut tile = Vec::new();
    tile.try_reserve_exact(limit)
        .map_err(|_| CommitTileError::Allocation { bytes })?;
    if std::mem::size_of::<T>() != 0 && tile.capacity() != limit {
        return Err(CommitTileError::Allocation {
            bytes: u64::try_from(tile.capacity().saturating_mul(std::mem::size_of::<T>().max(1)))
                .unwrap_or(u64::MAX),
        });
    }
    tile.extend(rows.by_ref().take(limit));
    let tail = if tile.len() < limit {
        CommitTileTail::Exhausted
    } else {
        // Do not advance beyond this bounded page. A full tile resumes at its
        // exclusive watermark.
        CommitTileTail::ContinueAfterWatermark
    };
    Ok(CommitTile { rows: tile, tail })
}

/// Provider-facing replay contract for unordered parents. Implementations
/// expose stable immutable descriptors and can report an interrupted replay.
pub(super) trait DescriptorReplay {
    type Descriptor: Copy;
    type Error;
    type Replay<'a>: Iterator<Item = Result<(u128, Self::Descriptor), Self::Error>>
    where
        Self: 'a;

    fn replay(&mut self) -> Result<Self::Replay<'_>, Self::Error>;
}

/// Select at most K ordered descriptors from an unordered replayable parent.
/// The heap is the only retained candidate workspace. Keys must be totally
/// ordered, including stable occurrence ordinal, and `watermark` is lower
/// exclusive. The caller can resume selection from the returned watermark.
#[derive(Debug)]
pub(super) struct SelectedCommit<K, D> {
    pub(super) key: K,
    pub(super) occurrence: u128,
    pub(super) descriptor: D,
}

impl<K: Ord, D> PartialEq for SelectedCommit<K, D> {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.occurrence == other.occurrence
    }
}

impl<K: Ord, D> Eq for SelectedCommit<K, D> {}

impl<K: Ord, D> PartialOrd for SelectedCommit<K, D> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord, D> Ord for SelectedCommit<K, D> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key
            .cmp(&other.key)
            .then_with(|| self.occurrence.cmp(&other.occurrence))
    }
}

/// Max-heap backed by exactly K descriptors. `BinaryHeap::try_reserve` has a
/// minimum allocation granularity; this implementation keeps the admitted
/// Vec capacity equal to the declared K, including K=1.
struct BoundedMaxHeap<T> {
    entries: Vec<T>,
    limit: usize,
}

impl<T: Ord> BoundedMaxHeap<T> {
    fn try_new(limit: usize) -> Result<Self, CommitTileError> {
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(limit)
            .map_err(|_| CommitTileError::Allocation {
                bytes: u64::try_from(limit.saturating_mul(std::mem::size_of::<T>()))
                    .unwrap_or(u64::MAX),
            })?;
        if std::mem::size_of::<T>() != 0 && entries.capacity() != limit {
            return Err(CommitTileError::Allocation {
                bytes: u64::try_from(entries.capacity().saturating_mul(std::mem::size_of::<T>()))
                    .unwrap_or(u64::MAX),
            });
        }
        Ok(Self { entries, limit })
    }

    fn push(&mut self, value: T) {
        if self.entries.len() < self.limit {
            self.entries.push(value);
            self.sift_up(self.entries.len() - 1);
        } else if self.entries.first().is_some_and(|largest| &value < largest) {
            self.entries[0] = value;
            self.sift_down(0);
        }
    }

    fn sift_up(&mut self, mut child: usize) {
        while child > 0 {
            let parent = (child - 1) / 2;
            if self.entries[parent] >= self.entries[child] {
                break;
            }
            self.entries.swap(parent, child);
            child = parent;
        }
    }

    fn sift_down(&mut self, parent: usize) {
        self.sift_down_to(parent, self.entries.len());
    }

    fn sift_down_to(&mut self, mut parent: usize, end: usize) {
        loop {
            let left = parent.saturating_mul(2).saturating_add(1);
            if left >= end {
                break;
            }
            let right = left + 1;
            let largest = if right < end && self.entries[right] > self.entries[left]
            {
                right
            } else {
                left
            };
            if self.entries[parent] >= self.entries[largest] {
                break;
            }
            self.entries.swap(parent, largest);
            parent = largest;
        }
    }

    fn into_sorted_vec(mut self) -> Vec<T> {
        // In-place heapsort reuses the exact-K descriptor allocation. The
        // general slice sort may use additional stack scratch for some sizes.
        for end in (1..self.entries.len()).rev() {
            self.entries.swap(0, end);
            self.sift_down_to(0, end);
        }
        self.entries
    }

    #[cfg(test)]
    fn capacity(&self) -> usize {
        self.entries.capacity()
    }
}

pub(super) fn select_unordered_commit_tile<R, D, K, E>(
    replay: &mut R,
    mut key: impl FnMut(&D) -> K,
    watermark: Option<(K, u128)>,
    budget: CommitTileBudget,
    demand: bool,
    mut poll: impl FnMut() -> Result<(), E>,
) -> Result<CommitTile<SelectedCommit<K, D>>, CommitTileError<E>>
where
    R: DescriptorReplay<Descriptor = D, Error = E>,
    D: Copy,
    K: Copy + Ord,
{
    if !demand {
        return Ok(CommitTile {
            rows: Vec::new(),
            tail: CommitTileTail::Exhausted,
        });
    }
    // Cancellation is the first reached stop after the empty-demand case,
    // before capacity denial or any replay work.
    poll().map_err(CommitTileError::Cancelled)?;
    let limit = budget.descriptor_count::<SelectedCommit<K, D>>();
    if limit == 0 {
        return Err(CommitTileError::NoCapacity);
    }
    let bytes = limit
        .checked_mul(std::mem::size_of::<SelectedCommit<K, D>>().max(1))
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(CommitTileError::Allocation { bytes: u64::MAX })?;
    let mut smallest = BoundedMaxHeap::<SelectedCommit<K, D>>::try_new(limit)
        .map_err(|_| CommitTileError::Allocation { bytes })?;
    let mut replay_rows = replay.replay().map_err(CommitTileError::Replay)?;
    let mut eligible_beyond_limit = false;
    loop {
        // Poll before advancing the replay cursor. This includes the final
        // exhaustion check, so cancellation cannot hide behind a consumed
        // row or an unchecked end-of-stream boundary.
        poll().map_err(CommitTileError::Cancelled)?;
        let Some(row) = replay_rows.next() else {
            break;
        };
        let (occurrence, descriptor) = row.map_err(CommitTileError::Replay)?;
        let order = key(&descriptor);
        if watermark.is_some_and(|(last_key, last_occurrence)| {
            (order, occurrence) <= (last_key, last_occurrence)
        }) {
            continue;
        }
        if smallest.entries.len() == limit {
            eligible_beyond_limit = true;
        }
        let selected = SelectedCommit {
            key: order,
            occurrence,
            descriptor,
        };
        smallest.push(selected);
    }
    // Sorting reuses the same exact-K descriptor allocation.
    let rows = smallest.into_sorted_vec();
    let tail = if !eligible_beyond_limit {
        CommitTileTail::Exhausted
    } else {
        CommitTileTail::ContinueAfterWatermark
    };
    Ok(CommitTile { rows, tail })
}

/// One EN-1 run (FR-126 Inputs).
pub struct ModelCheckRequest<'a> {
    /// The model subject.
    pub subject: ModelSubject<'a>,
    /// Number of concurrent state expansions; results still commit in
    /// breadth-first canonical order.
    pub workers: usize,
    /// Explicit clock configurations selected for this subject's checked
    /// temporal declarations.
    pub temporal_clock_selections: &'a [TemporalClockSelection],
    /// The item.
    pub item: ModelCheckItem<'a>,
    /// The search horizon `k`; `None` sets none.
    pub max_depth: Option<usize>,
    /// The run's caller-raisable budgets.
    pub limits: ModelCheckLimits,
    /// Opt-in inexact identity for exact state-key searches (FR-126-AC-33).
    pub fingerprint: Option<FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling; `None` stays in memory.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The reductions the request selects (FR-159).
    pub reductions: Reductions,
    /// FR-315's limits for encoding this item's SMT queries.
    pub smt_encoding: SmtEncodingLimits,
    /// FR-315's limits for running this item's SMT queries.
    pub smt_run: SmtRunLimits,
}

/// The identity contribution of one EN-1 request's SMT limits.
///
/// Encoding bounds and solver-step bounds change the work a request can
/// complete, so they are identity-bearing. Solver wall-clock time is
/// nondeterministic and is deliberately omitted.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModelCheckRequestIdentity {
    /// The caller's query-encoding bounds.
    pub smt_encoding: SmtEncodingLimits,
    /// The deterministic solver-step bound.
    pub max_solver_steps: u64,
    /// The inexact state identity, when requested.
    pub fingerprint: Option<FingerprintOptions>,
    /// The resident frontier and seen-set ceiling, when requested.
    pub spill_memory_ceiling_bytes: Option<u64>,
}

impl<'a> ModelCheckRequest<'a> {
    /// The identity-bearing SMT limits of this request (FR-315, FR-331).
    #[implements("FR-126-AC-33")]
    pub fn identity(&self) -> ModelCheckRequestIdentity {
        ModelCheckRequestIdentity {
            smt_encoding: self.smt_encoding,
            max_solver_steps: self.smt_run.max_solver_steps,
            fingerprint: self.fingerprint,
            spill_memory_ceiling_bytes: self.spill_memory_ceiling_bytes,
        }
    }

    /// The closure-certificate request for this run, carrying its exact
    /// encoding limits forward to FR-338's checker. The request names the
    /// subject's package and the item by `claim`, its clause's claim
    /// occurrence, never this run's input or letters (FR-1051 "No producer
    /// objects"). `None` when the run's input names no package, or a clause
    /// item comes without its `claim`, or a source emission's dependency
    /// closure cannot be provided.
    #[implements("FR-1051-AC-4")]
    pub fn certificate_request(
        &self,
        claim: Option<&'a OccurrenceKey>,
        subject_builder: for<'s> fn(&ModelSubject<'s>) -> Option<CheckedSubject<'s>>,
    ) -> Option<CertificateRequest<'a>> {
        Self::certificate_request_over(
            subject_builder,
            &self.subject,
            self.temporal_clock_selections,
            &self.item,
            claim,
            self.smt_encoding,
        )
    }

    /// The closure-certificate request for a run of `item` over `subject`, as
    /// [`Self::certificate_request`] makes it.
    #[implements("FR-1051-AC-4")]
    pub fn certificate_request_over<'i>(
        subject_builder: for<'s> fn(&ModelSubject<'s>) -> Option<CheckedSubject<'s>>,
        subject: &ModelSubject<'a>,
        temporal_clock_selections: &'a [TemporalClockSelection],
        item: &ModelCheckItem<'i>,
        claim: Option<&'i OccurrenceKey>,
        smt_encoding: SmtEncodingLimits,
    ) -> Option<CertificateRequest<'i>>
    where
        'a: 'i,
    {
        Some(CertificateRequest {
            subject: subject_builder(subject)?,
            package_provision: Ok(None),
            temporal_clock_selections,
            item: Self::check_item(item, claim)?,
            smt_encoding,
        })
    }

    /// The claim occurrence of the node of `subject`'s source package graph
    /// that holds `clause`: what a certificate request names a clause item
    /// by. `None` on the package route, or when no node holds `clause`.
    pub fn clause_claim(
        subject: &ModelSubject<'_>,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
    ) -> Option<OccurrenceKey> {
        clause_claim(subject, clause)
    }

    /// The certificate request's item for the run's `item`: a clause by its
    /// `claim` occurrence, an invariant by its node and claim. `None` for a
    /// clause item with no `claim`.
    #[implements("FR-1051-AC-4")]
    pub fn check_item<'i>(
        item: &ModelCheckItem<'i>,
        claim: Option<&'i OccurrenceKey>,
    ) -> Option<CheckItem<'i>> {
        check_item(item, claim)
    }
}

/// The model system `request` runs over. The derived deadlock-freedom item
/// classifies the terminal states of the identities its subject reads alone
/// (FR-124-AC-12); every other item reads every selection.
#[implements("FR-281-AC-22")]
fn read_system<'a>(
    request: &ModelCheckRequest<'a>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelSystem<'a>, ModelCheckRefusal> {
    let simulation = request.subject.simulation.clone();
    let deadlock = matches!(request.item, ModelCheckItem::DeadlockFreedom);
    let system = if deadlock {
        ModelSystem::new_over_read_identities(simulation, ctx)
    } else {
        ModelSystem::new(simulation, ctx)
    }
    .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    let system = system
        .with_identity_limits(request.limits.identity)
        .with_proof_bounds(&request.subject.proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(stopped_refusal)?;
    // The deadlock item reads fewer selections, so it expands on its own.
    Ok(if deadlock {
        system
    } else {
        system.sharing_expansions(ExpansionReader::Engine, ctx)
    })
}

#[implements("FSpec-FR-828-AC-6", "FR-503-AC-7")]
fn unavailable_protocol_step_read(
    reads: &StepReads,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    protocol: &str,
) -> Option<String> {
    let unknown = match reads {
        StepReads::Unknown => true,
        StepReads::Source(reads) => {
            let controls = match input.protocol_definition(protocol)? {
                ProtocolDefinition::Source(definition) => definition
                    .controls()
                    .controls()
                    .iter()
                    .map(|control| control.node())
                    .collect::<BTreeSet<_>>(),
                ProtocolDefinition::Package(_) => return Some(format!("{reads:?}")),
            };
            // `reads.protocols` holds declaration indices, which count the
            // refused declarations `protocols()` leaves out.
            let selected_protocol = input
                .source_package()?
                .checker_record()
                .protocol_order()
                .iter()
                .position(|name| name == protocol)?;
            reads
                .protocols
                .iter()
                .any(|read| *read != selected_protocol)
                || reads
                    .message
                    .iter()
                    .chain(&reads.delivery)
                    .chain(&reads.effect)
                    .any(|node| !controls.contains(node))
        }
        StepReads::Package {
            message,
            delivery,
            effect,
            exact,
        } => {
            if !exact {
                return Some(format!("{reads:?}"));
            }
            let controls = match input.protocol_definition(protocol)? {
                ProtocolDefinition::Package(definition) => definition
                    .controls
                    .iter()
                    .map(|control| &control.node.node_id)
                    .collect::<BTreeSet<_>>(),
                ProtocolDefinition::Source(_) => return Some(format!("{reads:?}")),
            };
            message
                .iter()
                .chain(delivery)
                .chain(effect)
                .any(|node| !controls.contains(node))
        }
        StepReads::Unread | StepReads::Explicit(_) => false,
    };
    unknown.then(|| format!("{reads:?}"))
}

/// The item as the run reads it.
enum Item<'a> {
    Clause {
        /// Each instance of the `over` binding, in FR-125's canonical
        /// instance order.
        bindings: Vec<ModelInstance>,
        letters: &'a dyn ModelLetters,
        fairness: Box<[FairnessConstraint]>,
        /// Authored targets over protocol identities.
        protocol_fairness: Box<[filament_checked::model::protocol::CheckedProtocolFairness]>,
        /// The `holds` atom each letter atom reads: atom `i` is `atoms[i]`.
        atoms: Vec<FormulaNodeId>,
        /// Anchor reads derived from each checked atom; `None` when an atom
        /// form has no supported anchor-read derivation.
        anchor_reads: Option<BTreeSet<AnchorName>>,
        /// The atom true where a guarded `on each` clause's `when`
        /// condition holds.
        when: Option<Atom>,
        /// Where the clause fixes its captures (FR-337 "Capture
        /// observation").
        captured: CaptureSite,
        /// The atom true at every represented position of a bounded `on
        /// each` clause.
        live: Option<Atom>,
        /// The atom true where the step into a position does not count for
        /// interval distance (ADR-027 PB-3).
        uncounted: Option<Atom>,
        /// How the subject's steps count.
        counting: Counting,
        /// Whether a terminal state closes the monitor by the bounded
        /// profile's closed-boundary rule (TP-2) rather than stuttering.
        bounded: bool,
        /// The last position the claim reads: the horizon `h` of a TP-2 `on
        /// origin` clause, none when it reads every position (UE-1).
        last_read: Option<u64>,
        /// Each instance's canonical bounded translation, whose states the
        /// run follows beside the monitor's to key a TP-2 proof's closure
        /// certificate (FR-338); empty for every other run.
        canonical: Vec<BoundedTranslation>,
        /// The captures a `holds` condition reads, ascending (FR-337 "Capture
        /// observation"): non-empty for a clause the run keys by capture
        /// vectors (FR-338 "Capture vectors and bound instances"), whose monitor
        /// component is a set of obligation lanes (`lanes.rs`).
        capture_reads: Vec<usize>,
        /// Whether the subject is a protocol that activates `on each`: an
        /// obligation is then bound to one protocol instance (FSpec FR-828
        /// "Instance scope of an obligation").
        each_activated: bool,
        /// How the clause activates (FR-325): a run keyed by lanes forks its
        /// lanes by it.
        activation: Activation,
    },
    Deadlock,
    /// FR-224's derived race-freedom item: `always holds(not raced)`, read
    /// from the step into each position.
    Race,
    /// FR-951's invariant item: `always holds(I)`, `I` the named
    /// `invariant` state clause over every conforming object of a state.
    Invariant {
        /// The invariant's declared name.
        name: &'a str,
    },
    /// FR-730's repeat-invariant obligation.
    LoopInvariant {
        /// The checked repeat node.
        repeat: filament_checked::model::protocol::ProtocolNodeId,
    },
    /// FR-730's repeat-termination obligation.
    LoopTermination {
        /// The checked repeat node.
        repeat: filament_checked::model::protocol::ProtocolNodeId,
    },
}

impl Item<'_> {
    /// Whether the run keys the clause's obligations by lanes (`lanes.rs`):
    /// the clause reads a capture, or reads a step identity over a protocol
    /// that activates `on each` (FSpec FR-828 "Instance scope of an
    /// obligation").
    fn keys_by_lanes(&self) -> bool {
        matches!(
            self,
            Item::Clause { capture_reads, each_activated, .. }
                if !capture_reads.is_empty() || *each_activated
        )
    }

    /// The item's authored fairness set: empty for the derived deadlock-
    /// and race-freedom items.
    fn fairness(&self) -> &[FairnessConstraint] {
        match self {
            Self::Clause { fairness, .. } => fairness,
            Self::Deadlock
            | Self::Race
            | Self::Invariant { .. }
            | Self::LoopInvariant { .. }
            | Self::LoopTermination { .. } => &[],
        }
    }

    /// The item's authored protocol-node targets.
    fn protocol_fairness(&self) -> &[filament_checked::model::protocol::CheckedProtocolFairness] {
        match self {
            Self::Clause {
                protocol_fairness, ..
            } => protocol_fairness,
            Self::Deadlock
            | Self::Race
            | Self::Invariant { .. }
            | Self::LoopInvariant { .. }
            | Self::LoopTermination { .. } => &[],
        }
    }

    /// The number of instances, each with its own monitor state.
    fn instance_count(&self) -> usize {
        match self {
            Self::Clause { bindings, .. } => bindings.len(),
            Self::Deadlock
            | Self::Race
            | Self::Invariant { .. }
            | Self::LoopInvariant { .. }
            | Self::LoopTermination { .. } => 1,
        }
    }
}

/// One product state: its model state, key, depth, the step that first
/// reached it (`None` for the terminal stutter step), and the monitor state
/// of each instance after reading this position. An instance whose atom is
/// undefined there keeps the state it read the position from.
struct Node<State, Transition> {
    /// Present while the node is waiting for expansion; expanded nodes are
    /// reconstructed from their first-parent path when a witness needs them.
    state: Option<Box<State>>,
    /// Exact state key in resident mode, a fixed-width HMAC identity in
    /// fingerprint mode, or a scratch-file range in exact spill mode.
    identity: NodeIdentity,
    depth: usize,
    /// The counted steps from the initial state (ADR-027 PB-3): the depth
    /// when every step counts.
    distance: usize,
    parent: Option<(usize, ParentStep<Transition>)>,
    initial_index: usize,
    monitor: SmallVec<[StateId; 1]>,
    /// The permutation the canonicaliser mapped the reached state to
    /// `state` with (FR-152): for an initial state the state the subject
    /// lists, for any other the successor its parent's step reached. The
    /// identity under the trivial group.
    permutation: Permutation,
    /// Whether the state constraint is false at `state` (FR-158): a
    /// boundary state is stored and read, never expanded.
    boundary: bool,
}

#[derive(Clone)]
enum ParentStep<Transition> {
    /// A regular model transition retained for replay.
    Stored(Transition),
    /// A counted terminal stutter position, which is not a model edge.
    Stutter,
    /// Exact-spill mode retains only whether this edge counts; found paths
    /// reconstruct the transition from the parent's state and child's key.
    Reconstruct { counted: bool },
}

impl<Transition> From<Option<Transition>> for ParentStep<Transition> {
    fn from(transition: Option<Transition>) -> Self {
        transition.map_or(Self::Stutter, Self::Stored)
    }
}

enum NodeIdentity {
    Memory(Vec<u8>),
    Spilled { offset: u64, len: u64 },
}

impl NodeIdentity {
    fn memory(&self) -> Option<&[u8]> {
        match self {
            Self::Memory(bytes) => Some(bytes),
            Self::Spilled { .. } => None,
        }
    }
}

/// A product state's key: the model state's key bytes, the monitor state of
/// each instance and, where it decides which later positions the claim
/// reads, the counted distance (see [`Run::product`]).
type ProductKey<'a> = (&'a [u8], &'a [StateId], usize, &'a [BoundedState]);

/// FR-255 "Retained bytes": the fixed overhead of one stored EN-1 state.
pub(super) const EN1_STATE_OVERHEAD_BYTES: u64 = 256;

/// Why the run ended before its frontier emptied.
enum Finish {
    Violated(Box<Violation>),
    Undecided(UndecidedCause),
    Incomplete(IncompleteCause),
    Stopped(Box<StopRecord>),
    Memory(MemoryCause),
}

fn cancelled_stop(source: filament_exact::CancelCause) -> Box<StopRecord> {
    Box::new(
        StopRecord::from_kernel(Stop::Cancelled { cause: source }, "model.check")
            .expect("a cancellation is a stop"),
    )
}

/// A violation: its kind, the node it is at, and the `over` binding the
/// counterexample names.
struct Violation {
    kind: CounterexampleKind,
    at: usize,
    binding: Option<ModelInstance>,
}

impl Finish {
    /// Whether this end gives way to a refutation the run already found: an
    /// undecided successor, a bound or a limit does; a cancellation does not
    /// (ADR-023 HV-8).
    #[implements("FR-126-AC-27", "FR-126-AC-28")]
    fn yields_to_refutation(&self) -> bool {
        match self {
            Self::Violated(_) => false,
            Self::Stopped(stop) => !fsl_foundation::stop_record::is_interruption(stop),
            Self::Undecided(_) | Self::Incomplete(_) | Self::Memory(_) => true,
        }
    }

    fn violated(kind: CounterexampleKind, at: usize, binding: Option<ModelInstance>) -> Self {
        Self::Violated(Box::new(Violation { kind, at, binding }))
    }
}

type Step<T> = Result<T, Halt>;

/// What reading a position found, and the instance that found it.
type Finding = (CounterexampleKind, usize);

/// Each instance's monitor state and canonical bounded state after reading a
/// position, and what the read found.
type Reading = (Vec<StateId>, Vec<BoundedState>, Option<Finding>);

/// One successor of an expansion: the transition identity's order bytes, the
/// successor's state-key bytes, the transition (none for the
/// terminal stutter), the canonical state and the permutation that
/// canonicalised it.
type Successor<S> = (
    Vec<u8>,
    product::Original,
    Option<<S as TransitionSystem>::TransitionId>,
    <S as TransitionSystem>::State,
    Permutation,
    u128,
);

/// An ended run, or a refusal discovered after exploration started.
enum Halt {
    Finish(Finish),
    Refusal(ModelCheckRefusal),
}

impl From<Finish> for Halt {
    fn from(end: Finish) -> Self {
        Self::Finish(end)
    }
}

impl From<ModelCheckRefusal> for Halt {
    fn from(refusal: ModelCheckRefusal) -> Self {
        Self::Refusal(refusal)
    }
}

impl From<EncodingRefusal> for Halt {
    fn from(refusal: EncodingRefusal) -> Self {
        Self::Refusal(ModelCheckRefusal::Encoding(refusal))
    }
}

impl From<StateKeyError> for Halt {
    /// An encoding refusal stays one; a kernel stop is carried unchanged to
    /// the run's end, which settles it as the run's stop.
    fn from(error: StateKeyError) -> Self {
        Self::Refusal(key_refusal(error))
    }
}

/// A state key failure as a refusal: an encoding refusal stays one, and a
/// kernel stop is carried unchanged for [`settle_stop`].
pub(super) fn key_refusal(error: StateKeyError) -> ModelCheckRefusal {
    match error {
        StateKeyError::Encoding(refusal) => ModelCheckRefusal::Encoding(refusal),
        StateKeyError::Stopped(stop) => {
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop))
        }
        StateKeyError::NotAStop(stop) => {
            ModelCheckRefusal::StateUnobservable(super::liveness::non_stop_expansion(stop))
        }
    }
}

/// What a `holds` atom that gave no reading refuses the check with
/// (QSL-1039); the exhausted bound, which stops the check with a limit
/// instead, is returned as the `Err`.
pub(super) fn atom_refusal(
    stop: AtomStop,
    _ctx: &EvalContext<'_>,
) -> Result<ModelCheckRefusal, Box<StopRecord>> {
    match stop {
        AtomStop::Encoding(error) => Ok(ModelCheckRefusal::Encoding(error)),
        AtomStop::Stopped(stop) => Err(Box::new(stop)),
        AtomStop::FamilyIncomplete(cause) => Ok(ModelCheckRefusal::FamilyIncomplete(cause)),
        AtomStop::Refused(outcome) => Ok(ModelCheckRefusal::AtomRefused(*outcome)),
        AtomStop::Unobservable(stop) => Ok(ModelCheckRefusal::StateUnobservable(stop)),
        AtomStop::Fault(fault) => Ok(ModelCheckRefusal::Fault(fault)),
    }
}

/// The refusal an atom stop settles where no route context is at hand: a
/// kernel stop rides in the refusal unchanged and the entry settles it.
pub(super) fn carried_atom_refusal(stop: AtomStop) -> ModelCheckRefusal {
    match stop {
        AtomStop::Stopped(stop) => {
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop))
        }
        AtomStop::Encoding(error) => ModelCheckRefusal::Encoding(error),
        AtomStop::FamilyIncomplete(cause) => ModelCheckRefusal::FamilyIncomplete(cause),
        AtomStop::Refused(outcome) => ModelCheckRefusal::AtomRefused(*outcome),
        AtomStop::Unobservable(stop) => ModelCheckRefusal::StateUnobservable(stop),
        AtomStop::Fault(fault) => ModelCheckRefusal::Fault(fault),
    }
}

/// Refuse a zero resident-memory ceiling before a route constructs a state or
/// sends a provider request (FR-126-AC-33, FR-126-AC-35).
#[implements("FR-126-AC-33", "FR-126-AC-35")]
pub(super) fn reject_zero_spill_ceiling(
    spill_memory_ceiling_bytes: Option<u64>,
) -> Result<(), ModelCheckRefusal> {
    if spill_memory_ceiling_bytes == Some(0) {
        Err(ModelCheckRefusal::SpillMemoryCeiling)
    } else {
        Ok(())
    }
}

pub(super) fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

/// The item, the automaton its monitor reads, and whether the run's proof
/// has a canonical closure certificate.
type Prepared<'a> = (Item<'a>, Box<dyn SafetyAutomaton>, bool);

/// How a subject's steps count for interval distance.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Counting {
    /// Every step counts: a model subject (ADR-018).
    Every,
    /// A step counts by its kind: a protocol subject (ADR-027 PB-3).
    ByKind,
}

/// FR-337 "Capture observation": refuse a clause whose `holds` condition
/// reads a capture the engine cannot key, before any state is explored or
/// charged. A clause that reads only keyable captures (a step identity, a
/// Boolean, a bounded integer, an enumeration, a reference) is decided by
/// the safety engine through its obligation lanes (FR-338 "Capture vectors
/// and bound instances"). `lanes` is false for a route that keeps no lanes
/// (liveness, reductions), which refuses every capture read.
pub(super) fn refuse_capture_read(
    item: ModelCheckItem<'_>,
    lanes: bool,
) -> Result<(), ModelCheckRefusal> {
    let ModelCheckItem::Clause { clause, letters } = item else {
        return Ok(());
    };
    let declared = clause.captures();
    // The first capture, in source order, that a condition reads and that the
    // route cannot key.
    let refused = letters.captured_reads().into_iter().find(|index| {
        !lanes
            || declared
                .get(*index)
                .is_none_or(|(_, declared)| !keyable(declared))
    });
    let Some(index) = refused else {
        return Ok(());
    };
    let capture = declared
        .get(index)
        .map(|(name, _)| (*name).to_owned())
        .ok_or_else(|| fault("a-read-capture-is-declared"))?;
    Err(ModelCheckRefusal::CaptureRead {
        clause: clause.name().to_owned(),
        capture,
    })
}

/// FR-126: decide `request`'s item over every behaviour of its subject,
/// polling `cancel` before every expansion and every atom evaluation.
///
/// # Errors
///
/// [`ModelCheckRefusal`] when the subject does not admit, a root is
/// unbounded, the item is a guarded `on each` clause or has no
/// property automaton, or an identity cannot be encoded; no outcome is
/// settled then.
#[implements("FR-126-AC-34")]
pub fn check_model(
    request: ModelCheckRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    check_model_with_native_preparation_limits(request, NativePreparationLimits::default(), ctx)
}

/// Check the model with explicit bounds for an injected native compiler.
///
/// # Errors
/// Returns an EN-1 refusal or a typed compiled-provider failure.
pub fn check_model_with_native_preparation_limits(
    request: ModelCheckRequest<'_>,
    native_limits: NativePreparationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let retained = published_budget(ctx);
    check_model_with_probe(
        request,
        false,
        EvidenceMode::Checked,
        &retained,
        None,
        native_limits,
        #[cfg(feature = "engine-probe")]
        None,
        None,
        ctx,
    )
    .map(|run| run.outcome)
}

/// Decide a model item while recording engine work in `probe`.
#[cfg(feature = "engine-probe")]
pub fn check_model_with_probe_counters(
    request: ModelCheckRequest<'_>,
    probe: &super::ModelCheckProbe,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    let retained = published_budget(ctx);
    check_model_with_probe(
        request,
        false,
        EvidenceMode::Checked,
        &retained,
        None,
        NativePreparationLimits::default(),
        Some(probe),
        None,
        ctx,
    )
    .map(|run| run.outcome)
}

/// The allowance of a run whose caller set no engine setting.
fn published_budget(ctx: &EvalContext<'_>) -> Budget {
    published_item_budget(ctx.bounds().cancel())
}

/// A model outcome paired with the actual runtime selected by the instance
/// fold. An earlier retry that does not replace a refutation retains its owner.
#[doc(hidden)]
pub struct ModelCheckRun<'a> {
    /// The result of the explicit-state run.
    #[doc(hidden)]
    pub outcome: ModelCheckOutcome,
    /// The admitted system retained for analyzer-side settlement.
    #[doc(hidden)]
    pub system: Option<ModelSystem<'a>>,
}

impl ModelCheckRun<'_> {
    fn without_system(outcome: ModelCheckOutcome) -> Self {
        Self {
            outcome,
            system: None,
        }
    }
}

/// Retain the original model runtime and actual search accounting through native failures.
#[implements("FR-621-AC-37")]
#[doc(hidden)]
pub fn check_model_retaining_system_with_accounting<'a>(
    mut request: ModelCheckRequest<'a>,
    stutter_closure: bool,
    evidence: EvidenceMode,
    retained: &Budget,
    packing_workspace_bytes: Option<u64>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    request.subject.simulation.input = request
        .subject
        .simulation
        .input
        .with_independent_evidence(evidence.is_checked());
    check_model_with_probe(
        request,
        stutter_closure,
        evidence,
        retained,
        packing_workspace_bytes,
        NativePreparationLimits::default(),
        #[cfg(feature = "engine-probe")]
        None,
        Some(accounting),
        ctx,
    )
}

/// Decide a model item while retaining actual entered-search metadata on its caller's core.
#[implements("FR-621-AC-37")]
#[doc(hidden)]
pub fn check_model_with_stutter_closure_with_accounting(
    request: ModelCheckRequest<'_>,
    stutter_closure: bool,
    evidence: EvidenceMode,
    retained: &Budget,
    packing_workspace_bytes: Option<u64>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    check_model_retaining_system_with_accounting(
        request,
        stutter_closure,
        evidence,
        retained,
        packing_workspace_bytes,
        accounting,
        ctx,
    )
    .map(|run| run.outcome)
}

/// A run whose refusal carries a route stop settles as that stop
/// ([`settle_stop`]); the admitted system is not retained then.
fn settle_run<'a>(
    result: Result<ModelCheckRun<'a>, ModelCheckRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    match result {
        Ok(run) => Ok(run),
        Err(refusal) => settle_stop(Err(refusal), ctx).map(ModelCheckRun::without_system),
    }
}

#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35", "FR-940-AC-61")]
#[implements("FR-621-AC-37", "FSpec-FR-828-AC-6")]
fn check_model_with_probe<'a>(
    request: ModelCheckRequest<'a>,
    stutter_closure: bool,
    evidence: EvidenceMode,
    retained: &Budget,
    packing_workspace_bytes: Option<u64>,
    native_limits: NativePreparationLimits,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    let result = decide_model(
        request,
        stutter_closure,
        evidence,
        retained,
        packing_workspace_bytes,
        native_limits,
        #[cfg(feature = "engine-probe")]
        probe,
        accounting,
        ctx,
    );
    settle_run(result, ctx).map(|run| ModelCheckRun {
        outcome: run.outcome.with_evidence_mode(evidence),
        system: run.system,
    })
}

#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35", "FR-940-AC-61")]
#[implements("FR-621-AC-37", "FSpec-FR-828-AC-6")]
fn decide_model<'a>(
    request: ModelCheckRequest<'a>,
    stutter_closure: bool,
    evidence: EvidenceMode,
    retained: &Budget,
    packing_workspace_bytes: Option<u64>,
    native_limits: NativePreparationLimits,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    if request.workers == 0 {
        return Err(ModelCheckRefusal::Workers);
    }
    let step_reads = super::cycle_reads::of_item(&request.item);
    if step_reads.reads_any() {
        return Err(ModelCheckRefusal::StepReadUnavailable {
            read: format!("{step_reads:?}"),
        });
    }
    if let ModelCheckItem::Clause { clause, .. } = request.item {
        if clause.property_form() == Some(PropertyForm::Liveness) {
            // FR-159 (a) reads the clause alone, so it settles before the
            // liveness engine reads its fairness set.
            if !request.reductions.is_empty() {
                let form =
                    TableForm::of(&request.item).ok_or(ModelCheckRefusal::FormNotDecided {
                        form: clause.property_form(),
                    })?;
                if let Some(reduction) = reduce::not_preserving(&request.reductions, form) {
                    return Ok(ModelCheckRun::without_system(settled(
                        ReductionCause::NotPreserving {
                            reduction,
                            form: PropertyForm::Liveness,
                        },
                    )));
                }
            }
            return super::liveness::check(
                request,
                stutter_closure,
                evidence,
                retained,
                #[cfg(feature = "engine-probe")]
                probe,
                accounting.as_deref_mut(),
                ctx,
            );
        }
    }
    if !request.reductions.is_empty() {
        return first_refuted_instance(request.limits, |cap, limits, listed| {
            check_reduced(
                &request,
                evidence,
                cap,
                limits,
                listed,
                retained,
                accounting.as_deref_mut(),
                ctx,
            )
        });
    }
    let mut native_meter = PreparationMeter::new(native_limits, ctx.bounds());
    first_refuted_instance(request.limits, |cap, limits, listed| {
        check_safety(
            &request,
            evidence,
            cap,
            limits,
            listed,
            retained,
            packing_workspace_bytes,
            &mut native_meter,
            #[cfg(feature = "engine-probe")]
            probe,
            accounting.as_deref_mut(),
            ctx,
        )
    })
}

/// FR-125: the reported instance of a refuted item is the first refuted
/// instance in canonical order. A search reports the earliest refutation it
/// reaches, which may belong to a later instance; then the item is searched
/// again over the instances before it (`search` takes the number of instances
/// to keep, the limits left, and lists the instances it ran over), until none
/// of them is refuted. The re-searches are charged to the same budget as the
/// first search, and their work is counted in the outcome's stats. A
/// re-search that ends undecided (a limit, a horizon, a memory bound) keeps
/// the later refutation already found, and a cancelled one stops the item
/// ([`combine_with_earlier`]).
#[implements("FR-161-AC-5")]
#[implements("FR-126-AC-33")]
#[implements("FR-940-AC-61")]
fn first_refuted_instance<'a>(
    mut limits: ModelCheckLimits,
    mut search: impl FnMut(
        Option<usize>,
        ModelCheckLimits,
        &mut Vec<ModelInstance>,
    ) -> Result<ModelCheckRun<'a>, ModelCheckRefusal>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    let mut cap = None;
    let mut kept: Option<ModelCheckRun<'a>> = None;
    loop {
        let mut listed = Vec::new();
        let outcome = search(cap, limits, &mut listed)?;
        let (found, concretisation_steps) = match &outcome.outcome {
            ModelCheckOutcome::Violated { counterexample, .. }
            | ModelCheckOutcome::ViolatedUnchecked { counterexample, .. } => {
                (counterexample.over_binding.as_ref(), counterexample.len())
            }
            _ => (None, 0),
        };
        if let Some(position) = found
            .and_then(|found| listed.iter().position(|binding| binding == found))
            .filter(|position| *position > 0)
        {
            let stats = outcome.outcome.stats();
            limits.limits.max_states = limits
                .limits
                .max_states
                .saturating_sub(usize::try_from(stats.product_states).unwrap_or(usize::MAX));
            limits.limits.max_transitions = limits
                .limits
                .max_transitions
                .saturating_sub(usize::try_from(stats.product_edges).unwrap_or(usize::MAX))
                .saturating_sub(concretisation_steps);
            cap = Some(position);
            kept = Some(outcome);
            continue;
        }
        let Some(earlier) = kept else {
            return Ok(outcome);
        };
        return combine_runs_with_earlier(outcome, earlier);
    }
}

/// FR-621 over a refutation `kept` and the search of the instances before
/// its own, `earlier`, combined by [`instance_records::InstanceFold`] in canonical
/// order: an earlier refutation replaces the kept one, a cancellation
/// overrides it, and an earlier instance that ends undecided does not
/// discard it. The outcome counts the work of both searches.
#[implements("FR-161-AC-5", "FR-126-AC-27", "FR-126-AC-28", "FR-125-AC-16")]
#[cfg(test)]
fn combine_with_earlier(
    earlier: ModelCheckOutcome,
    kept: ModelCheckOutcome,
) -> Result<ModelCheckOutcome, ModelCheckRefusal> {
    combine_runs_with_earlier(
        ModelCheckRun::without_system(earlier),
        ModelCheckRun::without_system(kept),
    )
    .map(|run| run.outcome)
}

#[implements(
    "FR-161-AC-5",
    "FR-126-AC-27",
    "FR-126-AC-28",
    "FR-125-AC-16",
    "FR-940-AC-61"
)]
fn combine_runs_with_earlier<'a>(
    earlier: ModelCheckRun<'a>,
    kept: ModelCheckRun<'a>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    let (earlier_work, kept_work) = (earlier.outcome.stats(), kept.outcome.stats());
    let verdict = match &earlier.outcome {
        ModelCheckOutcome::Violated { .. } | ModelCheckOutcome::ViolatedUnchecked { .. } => {
            InstanceVerdict::Refuted(earlier)
        }
        ModelCheckOutcome::Holds { .. }
        | ModelCheckOutcome::HoldsUnchecked { .. }
        | ModelCheckOutcome::HoldsReduced { .. } => {
            InstanceVerdict::Proved(earlier)
        }
        ModelCheckOutcome::Stopped { stop, .. }
            if fsl_foundation::stop_record::is_interruption(stop) =>
        {
            InstanceVerdict::RunStop {
                outcome: earlier,
                cancel: true,
            }
        }
        ModelCheckOutcome::StoppedShared { stop, .. }
            if fsl_foundation::stop_record::is_interruption(stop) =>
        {
            InstanceVerdict::RunStop {
                outcome: earlier,
                cancel: true,
            }
        }
        // A limit here is not a run stop: the later refutation is already
        // found.
        ModelCheckOutcome::FingerprintComplete { .. }
        | ModelCheckOutcome::Reduction { .. }
        | ModelCheckOutcome::Memory { .. }
        | ModelCheckOutcome::RecoveryView { .. }
        | ModelCheckOutcome::RefutedIgnoringConstraints { .. }
        | ModelCheckOutcome::BoundReached { .. }
        | ModelCheckOutcome::Undecided { .. }
        | ModelCheckOutcome::Incomplete { .. }
        | ModelCheckOutcome::Stopped { .. }
        | ModelCheckOutcome::StoppedShared { .. } => InstanceVerdict::NotProved(earlier),
    };
    let both = NonZeroUsize::MIN.saturating_add(1);
    let mut fold = instance_records::InstanceFold::new(both);
    if fold.push(verdict) == FoldStep::Next {
        fold.push(InstanceVerdict::Refuted(kept));
    }
    match fold.finish() {
        Ok(Combined::Refuted { index: 0, outcome } | Combined::Stopped { outcome, .. }) => {
            Ok(ModelCheckRun {
                outcome: restat(outcome.outcome, |stats| sum(stats, kept_work)),
                system: outcome.system,
            })
        }
        Ok(Combined::Refuted { outcome, .. }) => Ok(ModelCheckRun {
            outcome: restat(outcome.outcome, |stats| sum(stats, earlier_work)),
            system: outcome.system,
        }),
        Ok(Combined::NotProved { .. } | Combined::Proved { .. }) | Err(_) => {
            Err(fault("a-kept-refutation-settles-the-item"))
        }
    }
}

/// `outcome` with its stats replaced by `change` of them.
#[implements("FR-126-AC-33")]
fn restat(
    outcome: ModelCheckOutcome,
    change: impl FnOnce(RunStats) -> RunStats,
) -> ModelCheckOutcome {
    match outcome {
        ModelCheckOutcome::Holds { certificate, stats } => ModelCheckOutcome::Holds {
            certificate,
            stats: change(stats),
        },
        ModelCheckOutcome::HoldsUnchecked { stats } => ModelCheckOutcome::HoldsUnchecked {
            stats: change(stats),
        },
        ModelCheckOutcome::HoldsReduced { reductions, stats } => ModelCheckOutcome::HoldsReduced {
            reductions,
            stats: change(stats),
        },
        ModelCheckOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
            stats,
        } => ModelCheckOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
            stats: change(stats),
        },
        ModelCheckOutcome::Reduction { cause, stats } => ModelCheckOutcome::Reduction {
            cause,
            stats: change(stats),
        },
        ModelCheckOutcome::Memory { cause, stats } => ModelCheckOutcome::Memory {
            cause,
            stats: change(stats),
        },
        ModelCheckOutcome::RecoveryView { predicate, stats } => ModelCheckOutcome::RecoveryView {
            predicate,
            stats: change(stats),
        },
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } => ModelCheckOutcome::Violated {
            counterexample,
            stats: change(stats),
        },
        ModelCheckOutcome::ViolatedUnchecked { counterexample, stats } => {
            ModelCheckOutcome::ViolatedUnchecked {
                counterexample,
                stats: change(stats),
            }
        }
        ModelCheckOutcome::RefutedIgnoringConstraints { stats } => {
            ModelCheckOutcome::RefutedIgnoringConstraints {
                stats: change(stats),
            }
        }
        ModelCheckOutcome::BoundReached { depth, stats } => ModelCheckOutcome::BoundReached {
            depth,
            stats: change(stats),
        },
        ModelCheckOutcome::Undecided { cause, stats } => ModelCheckOutcome::Undecided {
            cause,
            stats: change(stats),
        },
        ModelCheckOutcome::Stopped { stop, stats } => ModelCheckOutcome::Stopped {
            stop,
            stats: change(stats),
        },
        ModelCheckOutcome::StoppedShared { stop, stats } => ModelCheckOutcome::StoppedShared {
            stop,
            stats: change(stats),
        },
        ModelCheckOutcome::Incomplete { cause, stats } => ModelCheckOutcome::Incomplete {
            cause,
            stats: change(stats),
        },
    }
}

/// One search of a safety item over the first `cap` instances (all when
/// `None`), within `limits`; `listed` receives the instances it ran over.
#[implements("FR-126-AC-9")]
#[implements("FR-126-AC-33")]
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
fn check_safety<'a>(
    request: &ModelCheckRequest<'a>,
    evidence: EvidenceMode,
    cap: Option<usize>,
    limits: ModelCheckLimits,
    listed: &mut Vec<ModelInstance>,
    retained: &Budget,
    packing_workspace_bytes: Option<u64>,
    native_meter: &mut PreparationMeter<'_>,
    #[cfg(feature = "engine-probe")] probe: Option<&super::probe::ModelCheckProbe>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    #[cfg(feature = "test-support")]
    let _observed = fsl_eval::simulation::model::begin_product_observation();
    let max_automaton_states = request.limits.max_automaton_states;
    // The form is refused before admission reads any snapshot.
    let (mut item, automaton, certified) = match prepare(
        request.item,
        max_automaton_states,
        Counting::Every,
        false,
        ctx,
    ) {
        Ok(prepared) => prepared,
        Err(refusal) => return prepare_stop(refusal).map(ModelCheckRun::without_system),
    };
    let max_candidates = request.subject.simulation.limits.expansion.max_candidates;
    let no_initial = request.subject.simulation.initial.is_empty();
    let system = read_system(request, ctx)?;
    let outcome = (|| {
        check_model_bounds(&system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
        // A loop-proof item is decided over a protocol subject only; a stated
        // subject kind below must not instance it over a model.
        if matches!(
            request.item,
            ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. }
        ) {
            return Err(ModelCheckRefusal::Item(ItemRefusal::LoopProofOverModel));
        }
        let (mut instances, root_cancelled) = if certified {
            match request.item.instances_for_with_limits(
                fsl_package::provide_package,
                fsl_replay_base::model_check::item::ModelCheckInstanceContext {
                    subject: &request.subject,
                    system: &system,
                    temporal_clock_selections: request.temporal_clock_selections,
                    bounds: ctx.bounds(),
                    storage: ctx.builder(),
                },
                SubjectKind::Ordinary,
                &request.limits,
            ) {
                Ok(instances) => (instances, None),
                Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Cancelled(cause))) => {
                    (Vec::new(), Some(cause))
                }
                Err(refusal @ ItemRefusal::Automaton(_)) => {
                    return prepare_stop(ModelCheckRefusal::Item(refusal));
                }
                Err(ItemRefusal::Unbounded(refusal)) => return Err(not_simulated(refusal)),
                Err(refusal) => return Err(ModelCheckRefusal::Item(refusal)),
            }
        } else {
            (Vec::new(), None)
        };
        let mut empty = None;
        if let (
            Item::Clause {
                bindings,
                canonical,
                ..
            },
            ModelCheckItem::Clause { clause, .. },
        ) = (&mut item, request.item)
        {
            if certified {
                *canonical = bounded_translations(&instances);
            }
            // FR-125: the instances come from the subject's universes; a
            // certified proof's are those its certificate's translations carry.
            let claim = claim_bindings(&system, &clause.over().1, ctx)?;
            empty = claim.empty();
            *bindings = if certified {
                instances
                    .iter()
                    .filter_map(|instance| instance.binding.clone())
                    .collect()
            } else {
                claim.into_instances()
            };
            listed.clone_from(bindings);
            if let Some(cap) = cap {
                bindings.truncate(cap);
                canonical.truncate(cap);
            }
        }
        refuse_capture_read(request.item, true)?;
        if let Some(cap) = cap {
            instances.truncate(cap);
        }
        let mut run = Run {
            accounting,
            evidence,
            system: &system,
            native_expander: None,
            independent_evidence: system.input().independent_evidence_requested(),
            #[cfg(feature = "test-support")]
            initial_counts: None,
            fairness: item.fairness(),
            reducer: Some(&system),
            item: &item,
            workers: request.workers,
            limits,
            max_depth: request.max_depth,
            fingerprint: request.fingerprint,
            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
            scratch: None,
            state_keys: None,
            packing: packing_workspace_bytes
                .filter(|_| {
                    request.spill_memory_ceiling_bytes.is_none() && request.fingerprint.is_none()
                })
                .and_then(FrontierPacking::new),
            product_identity: product::Identity::default(),
            fingerprint_key_inputs: 0,
            max_candidates,
            #[cfg(feature = "engine-probe")]
            probe,
            resident: Resident::capacity_owner(retained.held_bound(fsl_foundation::held_setting!(
                Setting::AnalysisRetainedBytes
            ))),
            nodes: Vec::new(),
            reconstructions: Vec::new(),
            canonical: Vec::new(),
            known: SeenSet::new(),
            uncounted_edges: Vec::new(),
            enabled: BTreeMap::new(),
            queue: Frontier::new(request.spill_memory_ceiling_bytes),
            edges: 0,
            stutter_edges: 0,
            horizon_cut: false,
            first_bad: None,
            deferred_local: BTreeMap::new(),
            shared_names: BTreeSet::new(),
            monitor: Monitor::bad_prefix(automaton, max_automaton_states)
                .map_err(|_| fault("a-safety-item-has-a-safety-automaton"))?,
            lanes: LaneStore::default(),
            lane_limit: max_automaton_states,
            group: SymmetryGroup::default(),
            constraint: None,
            boundary: 0,
            chooser: None,
            reduction_applied: false,
            memory_bound: None,
            bound_limited: BTreeSet::new(),
            message_bound: None,
            message_bound_limited: BTreeSet::new(),
            instance_bound: None,
            instance_limited: BTreeSet::new(),
        };
        if let Some(source) = root_cancelled {
            return Ok(ModelCheckOutcome::Stopped {
                stop: StopRecord::interruption(source),
                stats: run.stats(),
            });
        }
        // A clause settles the typed empty claim here (FR-125-AC-13); an item
        // with no `over` has no initial state or one implicit instance.
        if let Some(empty) = empty {
            return Ok(ModelCheckOutcome::Undecided {
                cause: empty_cause(empty),
                stats: run.stats(),
            });
        }
        if no_initial {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: run.stats(),
            });
        }
        if item.instance_count() == 0 {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInstance,
                stats: run.stats(),
            });
        }
        match native_prepare::prepare(request, &system, native_meter, retained, ctx)
            .map_err(native_preparation_refusal)?
        {
            NativePreparationRoute::Native => {
                run.native_expander = Some(ModelSystem::materialize_native_expansion);
            }
            NativePreparationRoute::Unsupported { .. } | NativePreparationRoute::Reference => {
                // Direct native preparation exposes the typed refusal. The
                // EN-1 router instead selects the exact reference explorer for
                // any model outside the admitted native profile.
            }
        }
        if request.workers == 1
            && request.max_depth.is_none()
            && request.spill_memory_ceiling_bytes.is_none()
            && request.fingerprint.is_none()
            && limits == ModelCheckLimits::default()
        {
            if let Item::Invariant { name } = &item {
                if let Some(outcome) = native_scalar_invariant(
                    &system,
                    name,
                    limits.limits,
                    request.subject.simulation.limits.expansion.max_candidates,
                    ctx,
                )? {
                    return Ok(outcome);
                }
            }
        }
        run.decide(&instances, ctx)
    })();
    outcome.map(|outcome| ModelCheckRun {
        outcome,
        system: Some(system),
    })
}

/// Consume the producer's one-worker packed scalar plan for the exact
/// untimed, single-invariant profile. `Ok(None)` selects the general explorer
/// before publishing any result; producer stops and allocations stay typed.
fn native_scalar_invariant(
    system: &ModelSystem<'_>,
    invariant: &str,
    limits: fsl_eval::simulation::ExplorationLimits,
    candidate_limit: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ModelCheckOutcome>, ModelCheckRefusal> {
    let mut roots = system.initial_for_search(limits.max_states, None, None, None);
    let first_root = match roots.next_with(ctx) {
        Some(Ok(root)) => root,
        Some(Err(refusal)) => {
            return native_scalar_initial_refusal(
                refusal,
                ctx,
                system.max_candidates(),
                initial_admission_stats(system),
            )
        }
        None => {
            return Ok(Some(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: RunStats::default(),
            }));
        }
    };
    let plan = match system.native_scalar_plan(&first_root, invariant, ctx) {
        Ok(Some(plan)) => plan,
        Ok(None) => return Ok(None),
        Err(error) => return Err(native_scalar_plan_refusal(error)),
    };
    let mut seen = scalar_seen::ScalarSeen::new(plan.key_bits(), limits.max_states, ctx.builder())?;
    let mut rows = Vec::new();
    let mut parents = Vec::new();
    let mut actions = Vec::new();
    let mut depths = Vec::new();
    let mut root_indices = Vec::new();
    let mut witness_path = Vec::new();
    let mut witness_prefix = Vec::new();
    let mut scratch = ScalarScratch::new(ctx)?;
    let mut original_root_index = 0_usize;
    let mut first_bad = None;
    let mut pending_root = Some(first_root);
    loop {
        if let Some(outcome) = scalar_cancelled(
            ctx,
            RunStats {
                product_states: widen(rows.len()),
                ..RunStats::default()
            },
        ) {
            return Ok(Some(outcome));
        }
        let root = match pending_root.take() {
            Some(root) => root,
            None => match roots.next_with(ctx) {
                Some(Ok(root)) => root,
                Some(Err(refusal)) => {
                    return native_scalar_initial_refusal(
                        refusal,
                        ctx,
                        system.max_candidates(),
                        RunStats {
                            product_states: widen(rows.len()),
                            ..RunStats::default()
                        },
                    )
                }
                None => break,
            },
        };
        let root_plan = if rows.is_empty() {
            None
        } else {
            match system.native_scalar_plan(&root, invariant, ctx) {
                Ok(Some(plan)) => Some(plan),
                Ok(None) => return Err(fault("admitted-native-scalar-root-has-no-plan")),
                Err(fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(failure)) => {
                    return native_scalar_expansion_outcome(
                        failure,
                        ctx,
                        system.max_candidates(),
                        RunStats {
                            product_states: widen(rows.len()),
                            ..RunStats::default()
                        },
                    )
                }
                Err(fsl_eval::simulation::model::ModelKeyExpansionError::Key(
                    fsl_eval::simulation::model::ModelKeyError::Stopped(record),
                )) => {
                    return Ok(Some(native_scalar_key_stop(
                        record,
                        RunStats {
                            product_states: widen(rows.len()),
                            ..RunStats::default()
                        },
                    )))
                }
                Err(error) => return Err(native_scalar_plan_refusal(error)),
            }
        };
        let root_word = root_plan.as_ref().map_or_else(|| plan.root(), |p| p.root());
        if root_plan.as_ref().is_some_and(|p| {
            p.key_bits() != plan.key_bits() || p.action_count() != plan.action_count()
        }) {
            return Err(fault("native-scalar-root-profile-mismatch"));
        }
        let key = plan.scalar_key(root_word);
        let fresh = seen.fresh(key)?;
        if let Some(probe) = system.input().native_probe() {
            probe.scalar_probes(1);
        }
        if fresh {
            if rows.len() >= limits.max_states {
                return Ok(Some(scalar_limit_outcome(
                    ModelCheckLimit::MaxStates,
                    widen(limits.max_states),
                    RunStats::default(),
                )));
            }
            scratch.grow_one(&mut rows, limits.max_states)?;
            scratch.grow_one(&mut parents, limits.max_states)?;
            scratch.grow_one(&mut actions, limits.max_states)?;
            scratch.grow_one(&mut depths, limits.max_states)?;
            scratch.grow_one(&mut root_indices, limits.max_states)?;
            seen.mark(key)?;
            let index = rows.len();
            rows.push(root_word);
            parents.push(usize::MAX);
            actions.push(u32::MAX);
            depths.push(0_u64);
            root_indices.push(original_root_index);
            match plan.holds(root_word) {
                Some(true) => {}
                Some(false) => {
                    first_bad = Some(index);
                    break;
                }
                None => return Err(fault("native-scalar-invariant-provider-failed")),
            }
        }
        original_root_index = original_root_index
            .checked_add(1)
            .ok_or_else(|| fault("native-scalar-root-index-overflow"))?;
    }
    if rows.is_empty() {
        return Err(fault("admitted-native-scalar-search-has-a-root"));
    }

    let mut edges = 0_u64;
    let mut deepest = 0_u64;
    let mut at = 0_usize;
    while at < rows.len() {
        if let Some(outcome) = scalar_cancelled(
            ctx,
            RunStats {
                product_states: widen(rows.len()),
                product_edges: edges,
                depth: deepest,
                ..RunStats::default()
            },
        ) {
            return Ok(Some(outcome));
        }
        if first_bad == Some(at) {
            return scalar_invariant_violation(
                system,
                &*plan,
                &rows,
                &parents,
                &depths,
                &actions,
                &root_indices,
                at,
                edges,
                deepest,
                &mut witness_path,
                &mut witness_prefix,
                &mut scratch,
                limits.max_states,
                ctx,
            );
        }
        // Root and prior FIFO findings precede work limits. The producer's
        // action count is the complete operation-position ceiling; check it
        // only when that parent's turn is reached.
        if u64::from(plan.action_count()) > candidate_limit {
            return Ok(Some(scalar_limit_outcome(
                ModelCheckLimit::MaxCandidates,
                candidate_limit,
                RunStats {
                    product_states: widen(rows.len()),
                    product_edges: edges,
                    depth: deepest,
                    ..RunStats::default()
                },
            )));
        }
        // The sole admitted invariant is a total state finding and was
        // evaluated at discovery. Once pending, finish the ordered producer
        // walk without admitting later successors; the FIFO prefix decides.
        let parent = rows[at];
        let mut search_stop = None;
        let mut provider_fault = false;
        let mut scratch_failure = None;
        let mut cancelled = None;
        let positions = plan.expand(parent, &mut |action, successor| {
            if cancelled.is_some()
                || search_stop.is_some()
                || provider_fault
                || scratch_failure.is_some()
            {
                return false;
            }
            if let Some(source) = scalar_cancel_cause(ctx) {
                cancelled = Some(source);
                return false;
            }
            let candidate = match scalar_validate_pending_candidate(
                &*plan,
                &seen,
                action,
                successor,
                first_bad.is_some(),
            ) {
                Ok(candidate) => candidate,
                Err(_) => {
                    provider_fault = true;
                    return false;
                }
            };
            if let Some(probe) = system.input().native_probe() {
                probe.scalar_probes(1);
            }
            let key = candidate.key;
            let fresh = candidate.fresh;
            // Continue checking the complete producer row sequence after a
            // bad state is pending, but do not admit any later discoveries.
            if !fresh {
                if first_bad.is_none() {
                    if edges >= limits.max_transitions as u64 {
                        search_stop = Some((
                            ModelCheckLimit::MaxTransitions,
                            widen(limits.max_transitions),
                        ));
                        return false;
                    }
                    edges += 1;
                }
                return true;
            }
            if !candidate.admit {
                return true;
            }
            if edges >= limits.max_transitions as u64 {
                search_stop = Some((
                    ModelCheckLimit::MaxTransitions,
                    widen(limits.max_transitions),
                ));
                return false;
            }
            edges += 1;
            if rows.len() >= limits.max_states {
                search_stop = Some((ModelCheckLimit::MaxStates, widen(limits.max_states)));
                return false;
            }
            for result in [
                scratch.grow_one(&mut rows, limits.max_states),
                scratch.grow_one(&mut parents, limits.max_states),
                scratch.grow_one(&mut actions, limits.max_states),
                scratch.grow_one(&mut depths, limits.max_states),
                scratch.grow_one(&mut root_indices, limits.max_states),
            ] {
                if let Err(error) = result {
                    scratch_failure = Some(error);
                    return false;
                }
            }
            if let Err(error) = seen.mark(key) {
                scratch_failure = Some(error);
                return false;
            }
            let index = rows.len();
            let depth = depths[at].saturating_add(1);
            rows.push(successor);
            parents.push(at);
            actions.push(action);
            depths.push(depth);
            root_indices.push(root_indices[at]);
            deepest = deepest.max(depth);
            match plan.holds(successor) {
                Some(true) => {}
                Some(false) => first_bad = Some(index),
                None => provider_fault = true,
            }
            !provider_fault
        }).map_err(|_| fault("native-scalar-predicate-evaluation-failed"))?;
        if let Some(source) = cancelled {
            return Ok(Some(scalar_cancelled_outcome(
                source,
                RunStats {
                    product_states: widen(rows.len()),
                    product_edges: edges,
                    depth: deepest,
                    ..RunStats::default()
                },
            )));
        }
        if let Some(source) = scalar_cancel_cause(ctx) {
            return Ok(Some(scalar_cancelled_outcome(
                source,
                RunStats {
                    product_states: widen(rows.len()),
                    product_edges: edges,
                    depth: deepest,
                    ..RunStats::default()
                },
            )));
        }
        if let Some(error) = scratch_failure {
            return Err(error);
        }
        if provider_fault {
            return Err(fault("native-scalar-provider-returned-malformed-row"));
        }
        if let Some((limit, bound)) = search_stop {
            return Ok(Some(scalar_limit_outcome(
                limit,
                bound,
                RunStats {
                    product_states: widen(rows.len()),
                    product_edges: edges,
                    depth: deepest,
                    ..RunStats::default()
                },
            )));
        }
        if first_bad.is_none() && u64::from(positions) > candidate_limit {
            return Ok(Some(scalar_limit_outcome(
                ModelCheckLimit::MaxCandidates,
                candidate_limit,
                RunStats {
                    product_states: widen(rows.len()),
                    product_edges: edges,
                    depth: deepest,
                    ..RunStats::default()
                },
            )));
        }
        at += 1;
    }

    if let Some(outcome) = scalar_cancelled(
        ctx,
        RunStats {
            product_states: widen(rows.len()),
            product_edges: edges,
            depth: deepest,
            ..RunStats::default()
        },
    ) {
        return Ok(Some(outcome));
    }
    Ok(Some(ModelCheckOutcome::HoldsReduced {
        reductions: Vec::new(),
        stats: RunStats {
            product_states: widen(rows.len()),
            product_edges: edges,
            depth: deepest,
            ..RunStats::default()
        },
    }))
}

fn native_scalar_plan_refusal(
    error: fsl_eval::simulation::model::ModelKeyExpansionError,
) -> ModelCheckRefusal {
    match error {
        fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(failure) => {
            ModelCheckRefusal::StateUnobservable(failure)
        }
        fsl_eval::simulation::model::ModelKeyExpansionError::Key(error) => {
            ModelCheckRefusal::KeyConstruction(error)
        }
    }
}

fn native_scalar_initial_refusal(
    refusal: InitialStateRefusal,
    ctx: &EvalContext<'_>,
    max_candidates: u64,
    stats: RunStats,
) -> Result<Option<ModelCheckOutcome>, ModelCheckRefusal> {
    match refusal {
        InitialStateRefusal::OverBudget(limit) => Ok(Some(scalar_limit_outcome(
            ModelCheckLimit::MaxStates,
            widen(limit),
            stats,
        ))),
        InitialStateRefusal::Encoding(refusal) => Err(refusal.into()),
        InitialStateRefusal::Construction(refusal) => Err(ModelCheckRefusal::Protocol(refusal)),
        InitialStateRefusal::Expansion(failure) => {
            native_scalar_expansion_outcome(failure, ctx, max_candidates, stats)
        }
    }
}

fn native_scalar_expansion_outcome(
    failure: ExpansionFailure,
    ctx: &EvalContext<'_>,
    max_candidates: u64,
    stats: RunStats,
) -> Result<Option<ModelCheckOutcome>, ModelCheckRefusal> {
    match expansion_stopped(failure.clone(), ctx, max_candidates)? {
        Some(stop) => Ok(Some(ModelCheckOutcome::Stopped { stop, stats })),
        None => Err(ModelCheckRefusal::StateUnobservable(failure)),
    }
}

fn native_scalar_key_stop(record: StopRecord, stats: RunStats) -> ModelCheckOutcome {
    ModelCheckOutcome::Stopped {
        stop: record,
        stats,
    }
}

struct ScalarScratch {
    lease: StorageLease,
    bytes: u64,
}

impl ScalarScratch {
    fn new(ctx: &EvalContext<'_>) -> Result<Self, ModelCheckRefusal> {
        Ok(Self {
            lease: ctx.builder().reserve(0).map_err(stopped_refusal)?,
            bytes: 0,
        })
    }

    /// Grow one retained vector under a single live-storage lease. The lease
    /// changes before `try_reserve_exact`; allocator failure releases the
    /// just-admitted increment and remains a typed allocation refusal.
    fn grow_one<T>(&mut self, items: &mut Vec<T>, maximum: usize) -> Result<(), ModelCheckRefusal> {
        let needed = items
            .len()
            .checked_add(1)
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        if needed <= items.capacity() {
            return Ok(());
        }
        if needed > maximum {
            return Err(fault("native-scalar-retained-capacity-exceeded"));
        }
        let old_capacity = items.capacity();
        let doubled = old_capacity.checked_mul(2).unwrap_or(maximum);
        let target_capacity = needed
            .max(if old_capacity == 0 { 4 } else { doubled })
            .min(maximum);
        let additional_capacity = target_capacity
            .checked_sub(old_capacity)
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        let requested_bytes = additional_capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        let planned_total = self
            .bytes
            .checked_add(
                u64::try_from(requested_bytes)
                    .map_err(|_| fault("native-scalar-retained-overflow"))?,
            )
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        self.lease.resize(planned_total).map_err(stopped_refusal)?;
        if items
            .try_reserve_exact(target_capacity.saturating_sub(items.len()))
            .is_err()
        {
            self.lease.resize(self.bytes).map_err(stopped_refusal)?;
            return Err(ModelCheckRefusal::StateUnobservable(
                ExpansionFailure::allocation(requested_bytes),
            ));
        }
        let actual_capacity = items.capacity();
        let actual_bytes = actual_capacity
            .checked_sub(old_capacity)
            .and_then(|capacity| capacity.checked_mul(std::mem::size_of::<T>()))
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        let actual_total = self
            .bytes
            .checked_add(
                u64::try_from(actual_bytes)
                    .map_err(|_| fault("native-scalar-retained-overflow"))?,
            )
            .ok_or_else(|| fault("native-scalar-retained-overflow"))?;
        self.lease.resize(actual_total).map_err(stopped_refusal)?;
        self.bytes = actual_total;
        Ok(())
    }
}

fn scalar_validate_candidate(
    plan: &dyn fsl_eval::simulation::NativeScalarPlan,
    seen: &scalar_seen::ScalarSeen,
    action: u32,
    successor: u64,
) -> Result<(u64, bool), ModelCheckRefusal> {
    if plan.action(action).is_none() {
        return Err(fault("native-scalar-action-out-of-range"));
    }
    let key = plan.scalar_key(successor);
    Ok((key, seen.fresh(key)?))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ValidatedScalarCandidate {
    key: u64,
    fresh: bool,
    admit: bool,
}

fn scalar_validate_pending_candidate(
    plan: &dyn fsl_eval::simulation::NativeScalarPlan,
    seen: &scalar_seen::ScalarSeen,
    action: u32,
    successor: u64,
    pending_bad: bool,
) -> Result<ValidatedScalarCandidate, ModelCheckRefusal> {
    let (key, fresh) = scalar_validate_candidate(plan, seen, action, successor)?;
    Ok(ValidatedScalarCandidate {
        key,
        fresh,
        admit: fresh && !pending_bad,
    })
}

fn scalar_limit_outcome(limit: ModelCheckLimit, bound: u64, stats: RunStats) -> ModelCheckOutcome {
    ModelCheckOutcome::Stopped {
        stop: limit.stop_record(bound, None),
        stats,
    }
}

fn scalar_cancel_cause(ctx: &EvalContext<'_>) -> Option<filament_exact::CancelCause> {
    let cancel = ctx.bounds().cancel();
    cancel.poll().then(|| cancel.cause()).flatten()
}

fn scalar_cancelled_outcome(
    source: filament_exact::CancelCause,
    stats: RunStats,
) -> ModelCheckOutcome {
    ModelCheckOutcome::Stopped {
        stop: *cancelled_stop(source),
        stats,
    }
}

fn scalar_cancelled(ctx: &EvalContext<'_>, stats: RunStats) -> Option<ModelCheckOutcome> {
    scalar_cancel_cause(ctx).map(|source| scalar_cancelled_outcome(source, stats))
}

fn scalar_invariant_violation(
    system: &ModelSystem<'_>,
    plan: &dyn fsl_eval::simulation::NativeScalarPlan,
    rows: &[u64],
    parents: &[usize],
    depths: &[u64],
    actions: &[u32],
    root_indices: &[usize],
    at: usize,
    edges: u64,
    deepest: u64,
    path: &mut Vec<usize>,
    prefix: &mut Vec<ModelStep>,
    scratch: &mut ScalarScratch,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ModelCheckOutcome>, ModelCheckRefusal> {
    if let Some(outcome) = scalar_cancelled(
        ctx,
        RunStats {
            product_states: widen(rows.len()),
            product_edges: edges,
            depth: deepest,
            ..RunStats::default()
        },
    ) {
        return Ok(Some(outcome));
    }
    let witness_depth = *depths
        .get(at)
        .ok_or_else(|| fault("native-scalar-witness-depth-missing"))?;
    path.clear();
    let mut index = at;
    loop {
        if let Some(outcome) = scalar_cancelled(
            ctx,
            RunStats {
                product_states: widen(rows.len()),
                product_edges: edges,
                depth: witness_depth,
                ..RunStats::default()
            },
        ) {
            return Ok(Some(outcome));
        }
        let parent = parents
            .get(index)
            .copied()
            .ok_or_else(|| fault("native-scalar-witness-parent-missing"))?;
        if parent == usize::MAX {
            break;
        }
        scratch.grow_one(path, max_states)?;
        path.push(index);
        index = parent;
    }
    let initial_state = *root_indices
        .get(index)
        .ok_or_else(|| fault("native-scalar-witness-root-missing"))?;
    path.reverse();
    prefix.clear();
    if path.len() > max_states {
        return Err(fault("native-scalar-witness-capacity-exceeded"));
    }
    for index in path.iter().copied() {
        if let Some(outcome) = scalar_cancelled(
            ctx,
            RunStats {
                product_states: widen(rows.len()),
                product_edges: edges,
                depth: witness_depth,
                ..RunStats::default()
            },
        ) {
            return Ok(Some(outcome));
        }
        let action_index = *actions
            .get(index)
            .ok_or_else(|| fault("native-scalar-witness-action-missing"))?;
        let action = plan
            .action(action_index)
            .ok_or_else(|| fault("native-scalar-witness-action-invalid"))?;
        let row = *rows
            .get(index)
            .ok_or_else(|| fault("native-scalar-witness-row-missing"))?;
        let post_state = match system.native_scalar_state_key(row, ctx) {
            Ok(Some(key)) => key,
            Ok(None) => return Err(fault("native-scalar-witness-key-missing")),
            Err(fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(failure)) => {
                match native_scalar_expansion_outcome(
                    failure,
                    ctx,
                    system.max_candidates(),
                    RunStats {
                        product_states: widen(rows.len()),
                        product_edges: edges,
                        depth: witness_depth,
                        ..RunStats::default()
                    },
                )? {
                    Some(outcome) => return Ok(Some(outcome)),
                    None => return Err(fault("native-scalar-witness-key-not-a-stop")),
                }
            }
            Err(fsl_eval::simulation::model::ModelKeyExpansionError::Key(
                fsl_eval::simulation::model::ModelKeyError::Stopped(record),
            )) => {
                return Ok(Some(native_scalar_key_stop(
                    record,
                    RunStats {
                        product_states: widen(rows.len()),
                        product_edges: edges,
                        depth: witness_depth,
                        ..RunStats::default()
                    },
                )))
            }
            Err(error) => return Err(native_scalar_plan_refusal(error)),
        };
        scratch.grow_one(prefix, max_states.saturating_sub(1))?;
        prefix.push(ModelStep {
            transition: action.transition.clone(),
            post_state,
            delay: None,
        });
    }
    if let Some(outcome) = scalar_cancelled(
        ctx,
        RunStats {
            product_states: widen(rows.len()),
            product_edges: edges,
            depth: witness_depth,
            ..RunStats::default()
        },
    ) {
        return Ok(Some(outcome));
    }
    Ok(Some(ModelCheckOutcome::Violated {
        counterexample: Box::new(TemporalCounterexample {
            initial_state,
            prefix: std::mem::take(prefix),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        }),
        stats: RunStats {
            product_states: widen(rows.len()),
            product_edges: edges,
            depth: witness_depth,
            ..RunStats::default()
        },
    }))
}

#[cfg(test)]
mod native_scalar_contract_tests {
    use super::*;

    struct Plan {
        key: u32,
        action: Option<fsl_eval::simulation::model::NativeScalarAction>,
    }

    impl fsl_eval::simulation::NativeScalarPlan for Plan {
        fn root(&self) -> u64 {
            0
        }

        fn key_bits(&self) -> u32 {
            3
        }

        fn scalar_key(&self, _row: u64) -> u64 {
            self.key.into()
        }

        fn action_count(&self) -> u32 {
            1
        }

        fn expand(&self, _parent: u64, _emit: &mut dyn FnMut(u32, u64) -> bool) -> Result<u32, NativeKernelProviderFailure> {
            Ok(0)
        }

        fn holds(&self, _state: u64) -> Option<bool> {
            Some(true)
        }

        fn action(&self, index: u32) -> Option<&fsl_eval::simulation::model::NativeScalarAction> {
            (index == 0).then_some(self.action.as_ref()).flatten()
        }
    }

    fn action() -> fsl_eval::simulation::model::NativeScalarAction {
        fsl_eval::simulation::model::NativeScalarAction {
            key: Arc::from([]),
            transition: ModelTransition::new(
                "\"Step\"".to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(1 << 20),
            )
            .expect("canonical test transition"),
        }
    }

    fn seen(bits: u32) -> scalar_seen::ScalarSeen {
        let budget =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1024);
        scalar_seen::ScalarSeen::new(bits, 64, &budget).unwrap()
    }
    #[test]
    fn native_scalar_dense_keys_reject_machine_word_padding() {
        assert!(seen(2).fresh(4).is_err());
        assert!(seen(6).fresh(63).is_ok());
        assert!(seen(6).fresh(64).is_err());
        assert!(seen(7).fresh(63).is_ok());
    }

    #[test]
    fn native_scalar_pending_finding_still_validates_action_and_key() {
        let valid = Plan {
            key: 0,
            action: Some(action()),
        };
        let candidate = scalar_validate_pending_candidate(&valid, &seen(3), 0, 1, true)
            .expect("pending bad still validates a well-formed candidate");
        assert!(candidate.fresh);
        assert!(
            !candidate.admit,
            "a pending FIFO finding suppresses admission"
        );

        let missing_action = Plan {
            key: 0,
            action: None,
        };
        assert!(scalar_validate_pending_candidate(&missing_action, &seen(3), 0, 1, true).is_err());

        let padded_key = Plan {
            key: 7,
            action: Some(action()),
        };
        assert!(scalar_validate_pending_candidate(&padded_key, &seen(2), 0, 1, true).is_err());
    }

    #[test]
    fn native_scalar_scratch_growth_preserves_typed_storage_stop() {
        let cancel = filament_exact::Cancel::new();
        let bounds = filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                integer_bits: u64::MAX,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
            },
            cancel,
        );
        let mut ctx = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits {
                pending_bytes: 0,
                builder_bytes: 0,
            },
        );
        let mut scratch = ScalarScratch::new(&ctx).expect("zero-sized lease is admitted");
        let mut retained = Vec::<u64>::new();
        let refusal = scratch
            .grow_one(&mut retained, 1)
            .expect_err("the first capacity growth exceeds the builder budget");
        assert!(matches!(
            refusal,
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ));
        assert_eq!(
            retained.capacity(),
            0,
            "storage is refused before allocation"
        );
    }

    #[test]
    fn native_scalar_key_stop_keeps_admitted_run_stats() {
        let record = StopRecord::interruption(filament_exact::CancelCause::Requested);
        let outcome = native_scalar_key_stop(
            record.clone(),
            RunStats {
                product_states: 4,
                product_edges: 3,
                depth: 2,
                ..RunStats::default()
            },
        );
        let ModelCheckOutcome::Stopped { stop, stats } = outcome else {
            panic!("a key stop remains a stopped outcome");
        };
        assert_eq!(stop, record);
        assert_eq!(stats.product_states, 4);
        assert_eq!(stats.product_edges, 3);
        assert_eq!(stats.depth, 2);
    }
}

/// FR-215 "Model checking a protocol subject" (ADR-027 TS-6): one EN-1 run
/// over a protocol subject.
pub struct ProtocolCheckRequest<'a> {
    /// The protocol subject.
    pub subject: ProtocolSubject<'a>,
    /// Number of concurrent state expansions, merged in canonical BFS order.
    pub workers: usize,
    /// Explicit clock configurations selected for this subject's checked
    /// temporal declarations.
    pub temporal_clock_selections: &'a [TemporalClockSelection],
    /// The item: a safety clause over the subject's model, or the
    /// deadlock-freedom item, whose deadlocks are FR-211's.
    pub item: ModelCheckItem<'a>,
    /// The current-state protocol constraint, when selected by the request.
    /// A false state is retained as a boundary and never expanded (FR-225-AC-4).
    pub constraint: Option<&'a str>,
    /// The search horizon `k`; `None` sets none.
    pub max_depth: Option<usize>,
    /// Opt-in inexact identity for protocol state searches (FR-126-AC-33).
    pub fingerprint: Option<FingerprintOptions>,
    /// Positive resident frontier and seen-set ceiling.
    pub spill_memory_ceiling_bytes: Option<u64>,
    /// The method bound `max_store_buffer` (FR-225, ADR-025 MB-2): the
    /// entries per thread's buffer under `tso`; `None` runs with 4.
    pub max_store_buffer: Option<u64>,
    /// The method bound `max_messages` (FR-225, ADR-025 MB-2): the live
    /// messages per location under `ra`; `None` runs with 4.
    pub max_messages: Option<u64>,
    /// Whether protocol liveness may diagnose lassos that violate memory
    /// fairness, without treating them as ordinary counterexamples.
    pub ignore_memory_constraints: bool,
    /// The method bound `max_live_instances` (FR-209, ADR-027 AE-4): the live
    /// instances of an `activation on each` protocol; `None` runs with 3. It
    /// is outside the subject and its obligation identity.
    pub max_live_instances: Option<u64>,
    /// The run's caller-raisable budgets.
    pub limits: ModelCheckLimits,
}

/// FR-215 (ADR-027 TS-5, TS-6): decide `request`'s item over every
/// behaviour of its protocol subject with [`check_model`]'s engine, over
/// the subject's protocol system under its resolved memory models
/// (FR-219): `ProtocolSystem<Sc>`, or `ProtocolSystem<Tso>` bounded by
/// `max_store_buffer` when a `parallel` resolves to `tso` (FR-221, FR-225),
/// or `ProtocolSystem<Ra>` bounded by `max_messages` when one resolves to
/// `ra` (FR-222).
/// The requires-bound pre-check reads the model's roots and the protocol's
/// before any state is explored, and EN-1's access-shape pre-check settles
/// `WeakAccessShape` before any state is explored (FR-220). A run that left
/// a store unexpanded under the bound and found no counterexample settles
/// `MemoryBoundReached` (ADR-025 MB-4). A deadlock counterexample names the
/// waiting threads of its last state (ADR-027 PD-4). A liveness clause is
/// decided by the liveness engine's two phases, its fairness filter reading
/// the clause's fairness set over the subject, scheduler constraints
/// included (FR-212).
///
/// # Errors
///
/// [`ModelCheckRefusal`] as [`check_model`] returns it,
/// and [`ModelCheckRefusal::Protocol`] when the protocol system does not
/// build.
#[implements("FR-225-AC-4")]
#[implements("FR-126-AC-34")]
pub fn check_protocol(
    request: ProtocolCheckRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let retained = published_budget(ctx);
    check_protocol_retaining(request, &Reductions::default(), &retained, ctx)
}

/// Run the ordinary protocol check while contributing search attempts to
/// the enclosing item's capture, including attempts before an early stop.
///
/// # Errors
/// Returns the same refusals as [`check_protocol`].
#[doc(hidden)]
#[implements("FR-621-AC-37", "FR-126-AC-33", "FR-126-AC-34")]
pub fn check_protocol_with_accounting(
    request: ProtocolCheckRequest<'_>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let retained = published_budget(ctx);
    let constraint = request.constraint;
    check_protocol_finalizing_with_accounting(
        request,
        constraint,
        &Reductions::default(),
        &retained,
        &mut OutcomeOnly,
        Some(accounting),
        ctx,
    )
}

/// [`check_protocol`] under the state constraint `constraint` (FR-158, FSL
/// FR-225-AC-4): a state where the constraint is false is stored and read but
/// never expanded, and a run that reached one settles `ConstraintReached`
/// before any memory bound it also reached, for a liveness clause as for a
/// safety item.
///
/// # Errors
///
/// As [`check_protocol`], and [`ModelCheckRefusal::UnknownConstraint`] when the
/// package declares no `at current` state clause named `constraint`.
#[implements("FR-225-AC-4")]
pub fn check_protocol_constrained(
    request: ProtocolCheckRequest<'_>,
    constraint: Option<&str>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    check_protocol_finalizing_published(request, constraint, &mut OutcomeOnly, ctx)
}

/// [`check_protocol`] storing its states on the item's allowance
/// `retained`.
pub(crate) fn check_protocol_retaining(
    request: ProtocolCheckRequest<'_>,
    reductions: &Reductions,
    retained: &Budget,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    let constraint = request.constraint;
    check_protocol_finalizing(
        request,
        constraint,
        reductions,
        retained,
        &mut OutcomeOnly,
        ctx,
    )
}

/// [`check_protocol`] with the item's identity reads supplied rather than
/// derived from the item, for a test that holds a read set the item does not
/// yet express. Test-support only: a read set narrower than the item's true
/// reads drops ordinals the item reads from the cycle key and can close a
/// loop that must not close, so production callers never choose the set.
#[cfg(feature = "test-support")]
pub fn check_protocol_with_cycle_reads(
    request: ProtocolCheckRequest<'_>,
    reads: &CycleReads,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    let retained = published_budget(ctx);
    let constraint = request.constraint;
    check_protocol_prepared(
        request,
        EvidenceMode::Checked,
        constraint,
        &Reductions::default(),
        &StepReads::Explicit(reads.clone()),
        &retained,
        &mut OutcomeOnly,
        None,
        ctx,
    )
    .and_then(|output| output)
}

test_support_public!(
    pub,
    /// Settle a protocol outcome while its exact admitted native system is alive.
    /// An implementation performs all work that borrows the system before returning;
    /// the output cannot retain this check's local subject borrow.
    #[doc(hidden)]
    trait ProtocolFinalizer {
        /// The settlement owned after this one original native check.
        type Output;

        /// Whether this request retains its actual constructor products for the
        /// independent diagnostic phase. The ordinary route keeps its model-only
        /// callback and does not request any additional preparation.
        #[implements("FR-226-AC-13", "FR-226-AC-16")]
        fn retains_diagnostic_preparation(&self) -> bool {
            false
        }

        /// Continue inside the original constructor lifetime, with one opaque owner
        /// binding its model and actual optional execution products together. The
        /// caller forwards its original selected live-instance policy explicitly.
        #[implements("FR-226-AC-13", "FR-226-AC-16")]
        fn construction_prepared(
            &mut self,
            result: Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            preparation: ProtocolPreparation<'_>,
            _max_live_instances: u64,
            accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
            ctx: &mut EvalContext<'_>,
        ) -> Self::Output {
            self.model_prepared(result, preparation.into_model(), accounting, ctx)
        }

        /// No protocol system was constructed. The original result remains intact.
        fn unprepared(
            &mut self,
            result: Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
            ctx: &mut EvalContext<'_>,
        ) -> Self::Output;

        /// Construction stopped after model admission. Preserve that same model
        /// for the independent phase instead of normalizing the subject again.
        fn model_prepared(
            &mut self,
            result: Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            model: ModelSystem<'_>,
            accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
            ctx: &mut EvalContext<'_>,
        ) -> Self::Output;

        /// Move the actual system after its semantic run, without rebuilding its
        /// model, program, initial context or package authority.
        fn prepared<M: MemoryModel>(
            &mut self,
            result: Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            system: ProtocolSystem<'_, M>,
            ctx: &mut EvalContext<'_>,
        ) -> Self::Output;

        /// Finalize after native search with the same accounting record that
        /// the search mutated. The borrow is lent only for this callback; an
        /// implementation must not retain it after returning.
        #[implements("FR-226-AC-13", "FR-621-AC-37")]
        fn prepared_with_accounting<M: MemoryModel>(
            &mut self,
            result: Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>,
            system: ProtocolSystem<'_, M>,
            _accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
            ctx: &mut EvalContext<'_>,
        ) -> Self::Output {
            self.prepared(result, system, ctx)
        }
    }
);

test_support_public!(pub(super),
/// Run the original protocol check under its original published verdict
/// allowance, preserving its admitted system through the one-shot finalizer.
/// Ordinary checking immediately shares this same budget and dispatch policy.
/// The test-support export exposes this native lifetime seam, not an evaluator
/// or a diagnostic completion callback.
#[implements("FR-226-AC-13", "FR-225-AC-4")]
fn check_protocol_finalizing_published<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    constraint: Option<&str>,
    finalizer: &mut F,
    ctx: &mut EvalContext<'_>,
) -> F::Output {
    if let Err(original) = reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes) {
        return finalizer.unprepared(Err(original), None, ctx);
    }
    let retained = published_budget(ctx);
    check_protocol_finalizing(
        request,
        constraint,
        &Reductions::default(),
        &retained,
        finalizer,
        ctx,
    )
}
);

struct OutcomeOnly;

impl ProtocolFinalizer for OutcomeOnly {
    type Output = Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>;

    #[implements("FR-226-AC-13")]
    fn unprepared(
        &mut self,
        result: Self::Output,
        _accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        _ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        result
    }

    #[implements("FR-226-AC-13")]
    fn model_prepared(
        &mut self,
        result: Self::Output,
        _model: ModelSystem<'_>,
        _accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        _ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        result
    }

    #[implements("FR-226-AC-13")]
    fn prepared<M: MemoryModel>(
        &mut self,
        result: Self::Output,
        _system: ProtocolSystem<'_, M>,
        _ctx: &mut EvalContext<'_>,
    ) -> Self::Output {
        result
    }
}

test_support_public!(pub(crate),
/// Settle a protocol outcome while its exact admitted native system is alive.
///
/// The finalizer completes any work that borrows the system before returning.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
fn check_protocol_finalizing<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    constraint: Option<&str>,
    reductions: &Reductions,
    retained: &Budget,
    finalizer: &mut F,
    ctx: &mut EvalContext<'_>,
) -> F::Output {
    check_protocol_finalizing_with_accounting(
        request, constraint, reductions, retained, finalizer, None, ctx,
    )
}
);

#[implements("FR-226-AC-13", "FR-621-AC-37")]
#[doc(hidden)]
pub fn check_protocol_finalizing_with_accounting<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    constraint: Option<&str>,
    reductions: &Reductions,
    retained: &Budget,
    finalizer: &mut F,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> F::Output {
    check_protocol_finalizing_with_evidence(
        request,
        EvidenceMode::Checked,
        constraint,
        reductions,
        retained,
        finalizer,
        accounting,
        ctx,
    )
}

/// Run and finalize the original protocol request under its evidence policy.
#[doc(hidden)]
#[implements("FR-226-AC-13", "FR-621-AC-37")]
#[allow(
    clippy::too_many_arguments,
    reason = "the finalizer receives the original run controls"
)]
pub fn check_protocol_finalizing_with_evidence<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    evidence: EvidenceMode,
    constraint: Option<&str>,
    reductions: &Reductions,
    retained: &Budget,
    finalizer: &mut F,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> F::Output {
    let reads = super::cycle_reads::of_item(&request.item);
    match check_protocol_prepared(
        request,
        evidence,
        constraint,
        reductions,
        &reads,
        retained,
        finalizer,
        accounting.as_deref_mut(),
        ctx,
    ) {
        Ok(output) => output,
        Err(refusal) => finalizer.unprepared(settle_stop(Err(refusal), ctx), accounting, ctx),
    }
}

#[implements("FR-226-AC-13", "FR-621-AC-37")]
#[implements("FR-159-AC-2", "FR-159-AC-3")]
#[implements("FR-1048-AC-5")]
#[implements("FR-126-AC-33", "FR-126-AC-34")]
#[implements("FR-226-AC-9", "FSpec-FR-828-AC-6")]
#[allow(
    clippy::too_many_arguments,
    reason = "the prepared check forwards distinct accounting and finalizer inputs"
)]
fn check_protocol_prepared<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    evidence: EvidenceMode,
    _constraint: Option<&str>,
    reductions: &Reductions,
    reads: &StepReads,
    retained: &Budget,
    finalizer: &mut F,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<F::Output, ModelCheckRefusal> {
    reject_zero_spill_ceiling(request.spill_memory_ceiling_bytes)?;
    if request.workers == 0 {
        return Err(ModelCheckRefusal::Workers);
    }
    if let Some(read) = unavailable_protocol_step_read(
        reads,
        &request.subject.model.simulation.input,
        &request.subject.protocol,
    ) {
        return Err(ModelCheckRefusal::StepReadUnavailable { read });
    }
    if matches!(request.item, ModelCheckItem::Invariant { .. }) {
        return Err(ModelCheckRefusal::InvariantOverProtocol);
    }
    if let Some(outcome) = protocol_reduction_precheck(request.item, reductions)? {
        return Ok(finalizer.unprepared(Ok(outcome), accounting.as_deref_mut(), ctx));
    }
    if let ModelCheckItem::Clause { clause, .. } = request.item {
        if clause.property_form() == Some(PropertyForm::Liveness) {
            let constraint = request.constraint;
            return check_protocol_liveness(
                request,
                evidence,
                constraint,
                reductions.partial_order,
                reads,
                retained,
                finalizer,
                accounting.as_deref_mut(),
                ctx,
            );
        }
    }
    let max_automaton_states = request.limits.max_automaton_states;
    let subject = &request.subject;
    let simulation = subject.model.simulation.clone();
    let max_candidates = simulation.limits.expansion.max_candidates;
    let no_initial = simulation.initial.is_empty();
    let model = ModelSystem::new(simulation, ctx)
        .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?
        .with_identity_limits(request.limits.identity);
    let definition = subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
        .ok_or_else(|| {
            ModelCheckRefusal::Protocol(ProtocolRefusal::UnknownProtocol {
                protocol: subject.protocol.clone(),
            })
        })?;
    let on_each = subject
        .model
        .simulation
        .input
        .protocol_activates_on_each(&definition);
    let (mut item, automaton, certified) = match prepare(
        request.item,
        max_automaton_states,
        Counting::ByKind,
        on_each,
        ctx,
    ) {
        Ok(prepared) => prepared,
        Err(refusal) => {
            return Ok(finalizer.model_prepared(
                prepare_stop(refusal),
                model,
                accounting.as_deref_mut(),
                ctx,
            ))
        }
    };
    let certified = certified
        && !(on_each
            && matches!(request.item, ModelCheckItem::Clause { letters, .. }
                if letters.step_reads().reads_any() && letters.captured_reads().is_empty()));
    let source_protocol = match &definition {
        ProtocolDefinition::Source(protocol) => Some(*protocol),
        ProtocolDefinition::Package(_) => None,
    };
    let capacities = Capacities::admit_input(
        &subject.model.simulation.input,
        &subject.protocol,
        &subject.capacities,
    )
    .map_err(ModelCheckRefusal::Protocol)?;
    if let Some(protocol) = source_protocol {
        check_protocol_bounds(
            &model,
            protocol,
            &capacities,
            subject.model.simulation.input.evaluator,
            BOUND_POSITIONS,
            ctx,
        )
        .map_err(not_simulated)?;
    } else if let ProtocolDefinition::Package(form) = definition {
        let program = PackageProtocolProgram::with_memory(
            &subject.model.simulation.input,
            *form,
            subject.memory.clone(),
            ctx,
        )
        .map_err(|refusal| ModelCheckRefusal::Protocol(refusal.into_protocol()))?;
        check_package_protocol_bounds(&model, &program, &capacities, BOUND_POSITIONS, ctx)
            .map_err(not_simulated)?;
    }
    let live_instances = live_instance_bound(request.max_live_instances);
    let instance_bound = on_each.then_some(InstanceBound {
        value: live_instances,
    });
    let (mut instances, root_cancelled) = if certified {
        let instances = request.item.instances_for_with_limits(
            fsl_package::provide_package,
            fsl_replay_base::model_check::item::ModelCheckInstanceContext {
                subject: &subject.model,
                system: &model,
                temporal_clock_selections: request.temporal_clock_selections,
                bounds: ctx.bounds(),
                storage: ctx.builder(),
            },
            SubjectKind::Protocol,
            &request.limits,
        );
        match instances {
            Ok(instances) => (instances, None),
            Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Cancelled(cause))) => {
                (Vec::new(), Some(cause))
            }
            Err(ItemRefusal::Unbounded(refusal)) => return Err(not_simulated(refusal)),
            Err(refusal) => return Err(ModelCheckRefusal::Item(refusal)),
        }
    } else {
        (Vec::new(), None)
    };
    if on_each
        && matches!(request.item, ModelCheckItem::Clause { clause, letters }
        if matches!(clause.activation(), Activation::Origin) && letters.step_reads().reads_any())
    {
        for instance in &mut instances {
            if let Translation::Monitored(translation) = &mut instance.translation {
                *translation = translation.clone().with_each_activate()?;
            }
        }
    }
    let mut empty = None;
    if let (
        Item::Clause {
            bindings,
            canonical,
            ..
        },
        ModelCheckItem::Clause { clause, .. },
    ) = (&mut item, request.item)
    {
        if certified {
            *canonical = bounded_translations(&instances);
        }
        let claim = claim_bindings(&model, &clause.over().1, ctx)?;
        empty = claim.empty();
        *bindings = if certified {
            instances
                .iter()
                .filter_map(|instance| instance.binding.clone())
                .collect()
        } else {
            claim.into_instances()
        };
    }
    refuse_capture_read(request.item, true)?;
    if let Item::Clause { each_activated, .. } = &mut item {
        *each_activated = on_each
            && matches!(request.item, ModelCheckItem::Clause { letters, .. }
                if letters.step_reads().reads_any());
    }
    let mut protocol_run = ProtocolRun {
        evidence,
        item: &item,
        instances: &instances,
        root_cancelled,
        empty,
        no_initial,
        limits: request.limits,
        workers: request.workers,
        max_depth: request.max_depth,
        fingerprint: request.fingerprint,
        spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
        max_candidates,
        retained,
        max_automaton_states,
        instance_bound,
        constraint: request.constraint,
        partial_order: reductions.partial_order,
    };
    let memory = SubjectMemory::of(
        &subject.memory,
        request.max_store_buffer,
        request.max_messages,
    );
    let loop_proof_target = protocol_run.loop_proof_target();
    let built = match memory {
        SubjectMemory::Sc => finish_protocol_system(
            model,
            subject,
            Sc,
            loop_proof_target,
            ProtocolFinalization {
                finalizer,
                policy: (max_candidates, live_instances),
                accounting,
            },
            |system, finalizer, mut accounting, ctx| {
                let bound = system.has_channels().then_some(MemoryBound {
                    member: MemoryBoundMember::MaxMessages,
                    value: request.max_messages.unwrap_or(DEFAULT_MEMORY_BOUND),
                });
                let system = system
                    .with_channel_message_bound(
                        request.max_messages.unwrap_or(DEFAULT_MEMORY_BOUND),
                    )
                    .with_max_live_instances(live_instances)
                    .with_step_reads(reads);
                let outcome =
                    protocol_run.decide(&system, automaton, bound, accounting.as_deref_mut(), ctx);
                finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
            },
            ctx,
        ),
        SubjectMemory::Tso(tso) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxStoreBuffer,
                value: tso.max_store_buffer(),
            };
            finish_protocol_system(
                model,
                subject,
                tso,
                loop_proof_target,
                ProtocolFinalization {
                    finalizer,
                    policy: (max_candidates, live_instances),
                    accounting,
                },
                |system, finalizer, mut accounting, ctx| {
                    let system = system
                        .with_channel_message_bound(
                            request.max_messages.unwrap_or(DEFAULT_MEMORY_BOUND),
                        )
                        .with_max_live_instances(live_instances)
                        .with_step_reads(reads);
                    let outcome = protocol_run.decide(
                        &system,
                        automaton,
                        Some(bound),
                        accounting.as_deref_mut(),
                        ctx,
                    );
                    finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
                },
                ctx,
            )
        }
        SubjectMemory::Ra(ra) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: ra.max_messages(),
            };
            let channel_bound = ra.max_messages();
            finish_protocol_system(
                model,
                subject,
                ra,
                loop_proof_target,
                ProtocolFinalization {
                    finalizer,
                    policy: (max_candidates, live_instances),
                    accounting,
                },
                |system, finalizer, mut accounting, ctx| {
                    let system = system
                        .with_channel_message_bound(channel_bound)
                        .with_max_live_instances(live_instances)
                        .with_step_reads(reads);
                    let outcome = protocol_run.decide(
                        &system,
                        automaton,
                        Some(bound),
                        accounting.as_deref_mut(),
                        ctx,
                    );
                    finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
                },
                ctx,
            )
        }
    };
    Ok(built)
}

struct ProtocolFinalization<'f, 'a, F> {
    finalizer: &'f mut F,
    /// `max_candidates` and the live-instance bound.
    policy: (u64, u64),
    accounting: Option<&'a mut Result<ItemAccounting, AccountingError>>,
}

#[implements("FR-226-AC-13")]
fn finish_protocol_system<'a, M: MemoryModel, F: ProtocolFinalizer>(
    model: ModelSystem<'a>,
    subject: &'a ProtocolSubject<'a>,
    memory: M,
    loop_proof_target: Option<fsl_eval::simulation::protocol::ProtocolLoopProofTarget>,
    finalization: ProtocolFinalization<'_, '_, F>,
    success: impl FnOnce(
        ProtocolSystem<'a, M>,
        &mut F,
        Option<&mut Result<ItemAccounting, AccountingError>>,
        &mut EvalContext<'_>,
    ) -> F::Output,
    ctx: &mut EvalContext<'_>,
) -> F::Output {
    let ProtocolFinalization {
        finalizer,
        policy,
        accounting,
    } = finalization;
    let (max_candidates, live_instances) = policy;
    let Some(definition) = subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
    else {
        return finalizer.model_prepared(
            construction_refusal(
                ProtocolRefusal::UnknownProtocol {
                    protocol: subject.protocol.clone(),
                },
                ctx,
                max_candidates,
            ),
            model,
            accounting,
            ctx,
        );
    };
    // The constructor holds the context while it builds; the run over the
    // built system takes it back once construction returns.
    if finalizer.retains_diagnostic_preparation() {
        let (result, recovered) = match definition {
            ProtocolDefinition::Source(_) => ProtocolSystem::new_with_preparation_recovery(
                model,
                subject,
                memory,
                loop_proof_target,
                ctx,
                |result, recovered| (result, recovered),
            ),
            ProtocolDefinition::Package(_) => {
                ProtocolSystem::new_package_with_preparation_recovery(
                    model,
                    subject,
                    memory,
                    loop_proof_target,
                    ctx,
                    |result, recovered| (result, recovered),
                )
            }
        };
        match result {
            Ok(system) => success(system, finalizer, accounting, ctx),
            Err(refusal) => finalizer.construction_prepared(
                construction_refusal(refusal, ctx, max_candidates),
                recovered.expect("failed construction retains its same original model owner"),
                live_instances,
                accounting,
                ctx,
            ),
        }
    } else {
        let (result, recovered) = match definition {
            ProtocolDefinition::Source(_) => ProtocolSystem::new_with_model_recovery(
                model,
                subject,
                memory,
                loop_proof_target,
                ctx,
                |result, recovered| (result, recovered),
            ),
            ProtocolDefinition::Package(_) => ProtocolSystem::new_package_with_model_recovery(
                model,
                subject,
                memory,
                loop_proof_target,
                ctx,
                |result, recovered| (result, recovered),
            ),
        };
        match result {
            Ok(system) => success(system, finalizer, accounting, ctx),
            Err(refusal) => finalizer.model_prepared(
                construction_refusal(refusal, ctx, max_candidates),
                recovered.expect("failed construction retains its original admitted model"),
                accounting,
                ctx,
            ),
        }
    }
}

/// FR-126 and FR-212 for a liveness clause over a protocol subject
/// ([`super::liveness::check_protocol`]), over `ProtocolSystem<Sc>`,
/// `ProtocolSystem<Tso>` bounded by `max_store_buffer` with flush fairness,
/// or `ProtocolSystem<Ra>` bounded by `max_messages` with visibility fairness
/// in its fairness set (FR-228).
#[implements("FR-212-AC-1")]
#[implements("FR-159-AC-2", "FR-159-AC-3")]
#[implements("FR-1048-AC-5")]
#[implements("FR-126-AC-34")]
#[implements("FR-226-AC-9")]
#[implements("FR-621-AC-37")]
#[allow(
    clippy::too_many_arguments,
    reason = "the liveness phase keeps its independent request, fairness, and accounting inputs"
)]
fn check_protocol_liveness<F: ProtocolFinalizer>(
    request: ProtocolCheckRequest<'_>,
    evidence: EvidenceMode,
    constraint: Option<&str>,
    partial_order: bool,
    reads: &StepReads,
    retained: &Budget,
    finalizer: &mut F,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<F::Output, ModelCheckRefusal> {
    let subject = &request.subject;
    let max_candidates = subject.model.simulation.limits.expansion.max_candidates;
    let model = ModelSystem::new(subject.model.simulation.clone(), ctx)
        .map_err(|failure| ModelCheckRefusal::Admission(Box::new(failure)))?;
    let definition = subject
        .model
        .simulation
        .input
        .protocol_definition(&subject.protocol)
        .ok_or_else(|| {
            ModelCheckRefusal::Protocol(ProtocolRefusal::UnknownProtocol {
                protocol: subject.protocol.clone(),
            })
        })?;
    let on_each = subject
        .model
        .simulation
        .input
        .protocol_activates_on_each(&definition);
    let source_protocol = match &definition {
        ProtocolDefinition::Source(protocol) => Some(*protocol),
        ProtocolDefinition::Package(_) => None,
    };
    let capacities = Capacities::admit_input(
        &subject.model.simulation.input,
        &subject.protocol,
        &subject.capacities,
    )
    .map_err(ModelCheckRefusal::Protocol)?;
    if let Some(protocol) = source_protocol {
        check_protocol_bounds(
            &model,
            protocol,
            &capacities,
            subject.model.simulation.input.evaluator,
            BOUND_POSITIONS,
            ctx,
        )
        .map_err(not_simulated)?;
    } else if let ProtocolDefinition::Package(form) = definition {
        let program = PackageProtocolProgram::with_memory(
            &subject.model.simulation.input,
            *form,
            subject.memory.clone(),
            ctx,
        )
        .map_err(|refusal| ModelCheckRefusal::Protocol(refusal.into_protocol()))?;
        check_package_protocol_bounds(&model, &program, &capacities, BOUND_POSITIONS, ctx)
            .map_err(not_simulated)?;
    }
    let memory = SubjectMemory::of(
        &subject.memory,
        request.max_store_buffer,
        request.max_messages,
    );
    let live_instances = live_instance_bound(request.max_live_instances);
    let instance_bound = on_each.then_some(InstanceBound {
        value: live_instances,
    });
    let channel_bound = request.max_messages.unwrap_or(DEFAULT_MEMORY_BOUND);
    let decided = match memory {
        SubjectMemory::Ra(ra) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: ra.max_messages(),
            };
            finish_protocol_system(
                model,
                subject,
                ra,
                None,
                ProtocolFinalization {
                    finalizer,
                    policy: (max_candidates, live_instances),
                    accounting: accounting.as_deref_mut(),
                },
                |system, finalizer, mut accounting, ctx| {
                    let system = system
                        .with_channel_message_bound(channel_bound)
                        .with_max_live_instances(live_instances)
                        .with_step_reads(reads);
                    let outcome = super::liveness::check_protocol(
                        subject,
                        &system,
                        Some(bound),
                        request.item,
                        request.temporal_clock_selections,
                        request.max_depth,
                        super::liveness::ProtocolLivenessOptions {
                            evidence,
                            workers: request.workers,
                            limits: request.limits,
                            fingerprint: request.fingerprint,
                            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
                            ignore_memory_constraints: request.ignore_memory_constraints,
                            instance_bound,
                            partial_order,
                            constraint,
                            retained,
                        },
                        accounting.as_deref_mut(),
                        ctx,
                    );
                    let outcome = match outcome {
                        Err(ModelCheckRefusal::Protocol(refusal)) => {
                            construction_refusal(refusal, ctx, max_candidates)
                        }
                        outcome => outcome,
                    };
                    let outcome = settle_stop(outcome, ctx)
                        .map(|outcome| outcome.with_evidence_mode(evidence));
                    finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
                },
                ctx,
            )
        }
        SubjectMemory::Tso(tso) => {
            let bound = MemoryBound {
                member: MemoryBoundMember::MaxStoreBuffer,
                value: tso.max_store_buffer(),
            };
            finish_protocol_system(
                model,
                subject,
                tso,
                None,
                ProtocolFinalization {
                    finalizer,
                    policy: (max_candidates, live_instances),
                    accounting: accounting.as_deref_mut(),
                },
                |system, finalizer, mut accounting, ctx| {
                    let system = system
                        .with_channel_message_bound(channel_bound)
                        .with_max_live_instances(live_instances)
                        .with_step_reads(reads);
                    let outcome = super::liveness::check_protocol(
                        subject,
                        &system,
                        Some(bound),
                        request.item,
                        request.temporal_clock_selections,
                        request.max_depth,
                        super::liveness::ProtocolLivenessOptions {
                            evidence,
                            workers: request.workers,
                            limits: request.limits,
                            fingerprint: request.fingerprint,
                            spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
                            ignore_memory_constraints: request.ignore_memory_constraints,
                            instance_bound,
                            partial_order,
                            constraint,
                            retained,
                        },
                        accounting.as_deref_mut(),
                        ctx,
                    );
                    let outcome = match outcome {
                        Err(ModelCheckRefusal::Protocol(refusal)) => {
                            construction_refusal(refusal, ctx, max_candidates)
                        }
                        outcome => outcome,
                    };
                    let outcome = settle_stop(outcome, ctx)
                        .map(|outcome| outcome.with_evidence_mode(evidence));
                    finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
                },
                ctx,
            )
        }
        SubjectMemory::Sc => finish_protocol_system(
            model,
            subject,
            Sc,
            None,
            ProtocolFinalization {
                finalizer,
                policy: (max_candidates, live_instances),
                accounting,
            },
            |system, finalizer, mut accounting, ctx| {
                let system = system
                    .with_channel_message_bound(channel_bound)
                    .with_max_live_instances(live_instances)
                    .with_step_reads(reads);
                let outcome = super::liveness::check_protocol(
                    subject,
                    &system,
                    None,
                    request.item,
                    request.temporal_clock_selections,
                    request.max_depth,
                    super::liveness::ProtocolLivenessOptions {
                        evidence,
                        workers: request.workers,
                        limits: request.limits,
                        fingerprint: request.fingerprint,
                        spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
                        ignore_memory_constraints: request.ignore_memory_constraints,
                        instance_bound,
                        partial_order,
                        constraint,
                        retained,
                    },
                    accounting.as_deref_mut(),
                    ctx,
                );
                let outcome = match outcome {
                    Err(ModelCheckRefusal::Protocol(refusal)) => {
                        construction_refusal(refusal, ctx, max_candidates)
                    }
                    outcome => outcome,
                };
                let outcome = settle_stop(outcome, ctx)
                    .map(|outcome| outcome.with_evidence_mode(evidence));
                finalizer.prepared_with_accounting(outcome, system, accounting, ctx)
            },
            ctx,
        ),
    };
    Ok(decided)
}

/// What a refusal of `ProtocolSystem::new` settles, before any state is
/// explored. FR-220 "Access shape" and ADR-027 ST-12 settle V-8; a stop on
/// a stop from protocol construction settles directly as the common stopped
/// outcome; every other refusal refuses.
fn construction_refusal(
    refusal: ProtocolRefusal,
    _ctx: &EvalContext<'_>,
    _max_candidates: u64,
) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
    match refusal {
        ProtocolRefusal::WeakAccessShape(shape) => Ok(ModelCheckOutcome::Memory {
            cause: MemoryCause::WeakAccessShape(shape),
            stats: RunStats::default(),
        }),
        ProtocolRefusal::Stopped(stop) => Ok(ModelCheckOutcome::Stopped {
            stop,
            stats: RunStats::default(),
        }),
        refusal => Err(ModelCheckRefusal::Protocol(refusal)),
    }
}

/// What [`check_protocol`] runs over its protocol system, whichever memory
/// model the subject's resolved models need.
struct ProtocolRun<'r> {
    evidence: EvidenceMode,
    item: &'r Item<'r>,
    instances: &'r [Instance],
    root_cancelled: Option<filament_exact::CancelCause>,
    /// Why a clause has no instance (FR-125-AC-13); `None` for an item with
    /// none to read, which settles through `no_initial` and its instance count.
    empty: Option<EmptyClaim>,
    no_initial: bool,
    limits: ModelCheckLimits,
    workers: usize,
    max_depth: Option<usize>,
    fingerprint: Option<FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
    max_candidates: u64,
    retained: &'r Budget,
    max_automaton_states: u64,
    /// The instance bound of an `activation on each` protocol.
    instance_bound: Option<InstanceBound>,
    /// The request's state constraint (FR-158).
    constraint: Option<&'r str>,
    /// Apply the partial-order chooser after the preservation pre-check.
    partial_order: bool,
}

impl ProtocolRun<'_> {
    fn loop_proof_target(&self) -> Option<fsl_eval::simulation::protocol::ProtocolLoopProofTarget> {
        use fsl_eval::simulation::protocol::{
            ProtocolLoopProofKind as Kind, ProtocolLoopProofTarget,
        };
        match self.item {
            Item::LoopInvariant { repeat } => Some(ProtocolLoopProofTarget {
                repeat: *repeat,
                kind: Kind::Invariant,
            }),
            Item::LoopTermination { repeat } => Some(ProtocolLoopProofTarget {
                repeat: *repeat,
                kind: Kind::Termination,
            }),
            _ => None,
        }
    }

    /// The run over `system`, under the memory bound `bound` when its memory
    /// model has one (ADR-025 MB-3, MB-4), and the state constraint when the
    /// request names one.
    #[implements("FR-159-AC-2", "FR-159-AC-3", "FR-225-AC-4")]
    #[implements("FR-621-AC-37")]
    fn decide<M>(
        &mut self,
        system: &ProtocolSystem<'_, M>,
        automaton: Box<dyn SafetyAutomaton>,
        bound: Option<MemoryBound>,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal>
    where
        M: MemoryModel + Sync,
        M::Component: Send + Sync,
    {
        if let Some(name) = self.constraint {
            if !system.model().has_constraint(name) {
                return Err(ModelCheckRefusal::UnknownConstraint {
                    name: name.to_owned(),
                });
            }
        }
        // FR-430 adds scheduler constraints to infinite-trace clauses, not
        // to the derived deadlock-freedom item.
        let fairness = match self.item {
            Item::Deadlock
            | Item::Race
            | Item::Invariant { .. }
            | Item::LoopInvariant { .. }
            | Item::LoopTermination { .. } => Vec::new(),
            Item::Clause { .. } => system
                .fairness_set_with_targets(self.item.fairness(), self.item.protocol_fairness())?,
        };
        let ample = self
            .partial_order
            .then(|| protocol_ample_of(system, self.item, self.constraint, ctx))
            .transpose()?;
        let mut run = Run {
            accounting,
            evidence: self.evidence,
            system,
            native_expander: None,
            independent_evidence: true,
            #[cfg(feature = "test-support")]
            initial_counts: None,
            fairness: &fairness,
            reducer: (self.constraint.is_some() || self.partial_order)
                .then_some(system as &dyn Reducer<ProtocolState<M>>),
            item: self.item,
            workers: self.workers,
            limits: self.limits,
            max_depth: self.max_depth,
            fingerprint: self.fingerprint,
            spill_memory_ceiling_bytes: self.spill_memory_ceiling_bytes,
            scratch: None,
            state_keys: None,
            packing: None,
            product_identity: product::Identity::default(),
            fingerprint_key_inputs: 0,
            max_candidates: self.max_candidates,
            #[cfg(feature = "engine-probe")]
            probe: None,
            resident: Resident::capacity_owner(self.retained.held_bound(
                fsl_foundation::held_setting!(Setting::AnalysisRetainedBytes),
            )),
            nodes: Vec::new(),
            reconstructions: Vec::new(),
            canonical: Vec::new(),
            known: SeenSet::new(),
            uncounted_edges: Vec::new(),
            enabled: BTreeMap::new(),
            queue: Frontier::new(self.spill_memory_ceiling_bytes),
            edges: 0,
            stutter_edges: 0,
            horizon_cut: false,
            first_bad: None,
            deferred_local: BTreeMap::new(),
            shared_names: BTreeSet::new(),
            monitor: Monitor::bad_prefix(automaton, self.max_automaton_states)
                .map_err(|_| fault("a-safety-item-has-a-safety-automaton"))?,
            lanes: LaneStore::default(),
            lane_limit: self.max_automaton_states,
            group: SymmetryGroup::default(),
            constraint: self.constraint,
            boundary: 0,
            chooser: ample.as_ref().map(|ample| ample as &dyn Chooser<_, _>),
            reduction_applied: false,
            memory_bound: bound,
            bound_limited: BTreeSet::new(),
            message_bound: system.channel_message_bound().map(|value| MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value,
            }),
            message_bound_limited: BTreeSet::new(),
            instance_bound: self.instance_bound,
            instance_limited: BTreeSet::new(),
        };
        if let Some(source) = self.root_cancelled {
            return Ok(ModelCheckOutcome::Stopped {
                stop: StopRecord::interruption(source),
                stats: run.stats(),
            });
        }
        if let Some(empty) = self.empty {
            return Ok(ModelCheckOutcome::Undecided {
                cause: empty_cause(empty),
                stats: run.stats(),
            });
        }
        if self.no_initial {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: run.stats(),
            });
        }
        if self.item.instance_count() == 0 {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInstance,
                stats: run.stats(),
            });
        }
        let outcome = match run.decide(self.instances, ctx) {
            Err(ModelCheckRefusal::Protocol(refusal)) => {
                construction_refusal(refusal, ctx, self.max_candidates)
            }
            outcome => outcome,
        };
        settle_stop(outcome, ctx).map(|outcome| outcome.with_evidence_mode(self.evidence))
    }
}

/// FR-126: the `Stopped` cause and limit an expansion stop ends a run
/// with, naming the limit it reached and that limit's configured value (the
/// counter's bound in `value_limits`, or `max_candidates`); `None` for a stop that
/// broke an invariant.
pub(super) fn expansion_stopped(
    stop: ExpansionFailure,
    ctx: &EvalContext<'_>,
    max_candidates: u64,
) -> Result<Option<StopRecord>, ModelCheckRefusal> {
    if let Some(requested) = stop.allocation_requested() {
        return Err(EncodingRefusal::Allocation { requested }.into());
    }
    if let Some(record) = stop.stop_record() {
        return Ok(Some(record.clone()));
    }
    let _ = (ctx, max_candidates);
    Ok(None)
}

/// A refusal that carries a kernel stop unchanged, for a helper whose error
/// is a [`ModelCheckRefusal`]; [`settle_stop`] turns it into the run's
/// stopped outcome at the entry.
pub(super) fn stopped_refusal(stop: filament_exact::Stop) -> ModelCheckRefusal {
    ModelCheckRefusal::StateUnobservable(ExpansionFailure::from_stop(stop))
}

fn native_preparation_refusal(error: NativePreparationError) -> ModelCheckRefusal {
    let failure = match error {
        NativePreparationError::Stopped(stop) => {
            return ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop));
        }
        NativePreparationError::Model(failure) => {
            return ModelCheckRefusal::StateUnobservable(failure);
        }
        NativePreparationError::Admission(failure) => {
            return ModelCheckRefusal::Admission(Box::new(failure));
        }
        NativePreparationError::UnrepresentableLayout
        | NativePreparationError::Compiler(
            fsl_eval::simulation::NativeKernelCompileError::MalformedIr,
        ) => NativeKernelProviderFailure::MalformedOutput,
        NativePreparationError::AlreadyPrepared | NativePreparationError::Compiler(_) => {
            NativeKernelProviderFailure::Backend
        }
    };
    ModelCheckRefusal::NativeProvider(NativeExpansionProviderStop {
        ordinal: NativeExpansionOrdinal(0),
        failure,
    })
}

/// The kernel stop a refusal carries, if it carries one.
fn carried_stop(
    refusal: &ModelCheckRefusal,
    ctx: &EvalContext<'_>,
) -> Option<fsl_foundation::stop_record::StopRecord> {
    match refusal {
        ModelCheckRefusal::StateUnobservable(stop) => stop.stop_record().cloned(),
        ModelCheckRefusal::Protocol(ProtocolRefusal::Stopped(stop)) => Some(stop.clone()),
        ModelCheckRefusal::KeyConstruction(ModelKeyError::Stopped(stop))
        | ModelCheckRefusal::Footprint(FootprintError::Stopped(stop))
        | ModelCheckRefusal::Item(ItemRefusal::Stopped(stop)) => Some(stop.clone()),
        ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Stopped(stop))) => {
            exec::record(ctx, stop.clone()).ok().map(|record| *record)
        }
        ModelCheckRefusal::Admission(failure) => failure.stop_record(),
        _ => None,
    }
}

/// A stop is never a refusal: a refusal that carries a bound or an
/// interruption of the route settles as the run's stopped outcome; every
/// other refusal stays one.
///
/// # Errors
///
/// The refusal, when it carries no such stop.
pub(super) fn settle_stop<T: SubjectTransition>(
    result: Result<ModelCheckOutcome<T>, ModelCheckRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<ModelCheckOutcome<T>, ModelCheckRefusal> {
    let Err(refusal) = result else {
        return result;
    };
    let Some(stop) = carried_stop(&refusal, ctx) else {
        return Err(refusal);
    };
    Ok(ModelCheckOutcome::Stopped {
        stop,
        stats: RunStats::default(),
    })
}

/// Apply the shared preservation and capability policy before constructing
/// either source or package protocol systems. Protocol systems currently
/// offer neither symmetry nor partial-order reduction; state constraints
/// retain the existing constrained protocol path.
#[implements("FR-159-AC-2", "FR-159-AC-3", "FR-162-AC-1")]
pub(super) fn protocol_reduction_precheck(
    item: ModelCheckItem<'_>,
    reductions: &Reductions,
) -> Result<Option<ModelCheckOutcome<ProtocolTransition>>, ModelCheckRefusal> {
    if !reductions.symmetry.is_empty() || reductions.partial_order {
        let form = TableForm::of(&item).ok_or_else(|| fault("a-decided-item-has-a-table-row"))?;
        if let Some(reduction) = reduce::not_preserving(reductions, form) {
            return Ok(Some(settled(ReductionCause::NotPreserving {
                reduction,
                form: form.property_form(),
            })));
        }
        let offered = OfferedReductions {
            partial_order: true,
            ..OfferedReductions::NONE
        };
        if let Some(reduction) = reduce::unoffered_for(reductions, offered) {
            return Ok(Some(settled(ReductionCause::Unsupported { reduction })));
        }
        if reductions.symmetry.is_empty() {
            return Ok(None);
        }
    }
    Ok(None)
}

/// An outcome the reduction pre-check settles, with no state explored.
#[implements("FR-159-AC-3")]
fn settled<T: SubjectTransition>(cause: ReductionCause) -> ModelCheckOutcome<T> {
    ModelCheckOutcome::Reduction {
        cause,
        stats: RunStats::default(),
    }
}

/// One product a reduced item runs: the `over` bindings it reads, the group
/// it is reduced by, and the keys its one bound instance stands for.
struct Plan {
    bindings: Vec<ModelInstance>,
    group: SymmetryGroup,
    orbit: Vec<String>,
}

/// The counts of `left` and `right` together.
#[implements("FR-126-AC-26")]
#[allow(
    clippy::needless_update,
    reason = "fsl-replay may be built with its test-support counts while this crate is not"
)]
fn sum(left: RunStats, right: RunStats) -> RunStats {
    RunStats {
        #[cfg(feature = "test-support")]
        generated_model_initial_states: left
            .generated_model_initial_states
            .saturating_add(right.generated_model_initial_states),
        #[cfg(feature = "test-support")]
        constructed_protocol_initial_states: left
            .constructed_protocol_initial_states
            .saturating_add(right.constructed_protocol_initial_states),
        product_states: left.product_states.saturating_add(right.product_states),
        product_edges: left.product_edges.saturating_add(right.product_edges),
        stutter_edges: left.stutter_edges.saturating_add(right.stutter_edges),
        automaton_states: left.automaton_states.saturating_add(right.automaton_states),
        depth: left.depth.max(right.depth),
        bound_limited: left.bound_limited.saturating_add(right.bound_limited),
        message_bound_limited: left
            .message_bound_limited
            .saturating_add(right.message_bound_limited),
        instance_limited: left.instance_limited.saturating_add(right.instance_limited),
        ..RunStats::default()
    }
}

/// FR-159, FR-151, FR-158 and FR-162 over a safety item: the pre-check,
/// then one product per [`Plan`]: per orbit of the `over` binding under
/// symmetry, else one. The first run that does not complete its method
/// settles the item; otherwise boundary states settle `ConstraintReached`
/// (before `BoundReached`), a horizon cut `BoundReached`, and a completed
/// search `HoldsReduced` (ADR-021 RV-1, RV-4, RV-5).
#[implements("FR-126-AC-26")]
#[implements("FR-126-AC-33")]
#[implements("FR-940-AC-61")]
#[implements("FR-621-AC-37")]
fn check_reduced<'a>(
    request: &ModelCheckRequest<'a>,
    evidence: EvidenceMode,
    cap: Option<usize>,
    limits: ModelCheckLimits,
    listed: &mut Vec<ModelInstance>,
    retained: &Budget,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRun<'a>, ModelCheckRefusal> {
    let reductions = &request.reductions;
    let max_automaton_states = request.limits.max_automaton_states;
    let prepare_item = |ctx: &EvalContext<'_>| {
        prepare(
            request.item,
            max_automaton_states,
            Counting::Every,
            false,
            ctx,
        )
    };
    // The form is refused before admission reads any snapshot.
    if let Err(refusal) = prepare_item(ctx) {
        return prepare_stop(refusal).map(ModelCheckRun::without_system);
    }
    let max_candidates = request.subject.simulation.limits.expansion.max_candidates;
    let no_initial = request.subject.simulation.initial.is_empty();
    let system = read_system(request, ctx)?;
    let outcome = (|| {
        check_model_bounds(&system, BOUND_POSITIONS, ctx).map_err(not_simulated)?;
        let group = match precheck(
            reductions,
            &request.item,
            &system,
            request.limits.limits.max_states,
            ctx,
        )? {
            Admitted::Group(group) => group,
            Admitted::Settled(outcome) => return Ok(outcome),
        };
        if no_initial {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: RunStats::default(),
            });
        }
        let symmetric = !reductions.symmetry.is_empty();
        let plans = match request.item {
            ModelCheckItem::Clause { clause, .. } => {
                let claim = claim_bindings(&system, &clause.over().1, ctx)?;
                if let Some(empty) = claim.empty() {
                    return Ok(ModelCheckOutcome::Undecided {
                        cause: empty_cause(empty),
                        stats: RunStats::default(),
                    });
                }
                let mut bindings = claim.into_instances();
                listed.clone_from(&bindings);
                if let Some(cap) = cap {
                    bindings.truncate(cap);
                }
                if bindings.is_empty() {
                    return Ok(ModelCheckOutcome::Undecided {
                        cause: UndecidedCause::NoInstance,
                        stats: RunStats::default(),
                    });
                }
                if symmetric {
                    reduce::instance_groups(Some(&bindings), &group)
                        .into_iter()
                        .map(|instance: InstanceGroup| Plan {
                            bindings: instance.representative.into_iter().collect(),
                            group: instance.group,
                            orbit: instance.orbit,
                        })
                        .collect()
                } else {
                    vec![Plan {
                        bindings,
                        group: SymmetryGroup::default(),
                        orbit: Vec::new(),
                    }]
                }
            }
            ModelCheckItem::DeadlockFreedom | ModelCheckItem::Invariant { .. } => vec![Plan {
                bindings: Vec::new(),
                group: group.clone(),
                orbit: Vec::new(),
            }],
            ModelCheckItem::RaceFreedom => return Err(ModelCheckRefusal::RaceOverModel),
            ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. } => {
                return Err(ModelCheckRefusal::LoopProofOverModel);
            }
        };
        refuse_capture_read(request.item, false)?;
        let mut total = RunStats::default();
        let mut fingerprint_key_inputs = 0_u64;
        let mut boundary: usize = 0;
        let mut horizon = false;
        let mut applied = Vec::new();
        for plan in plans {
            let (mut item, automaton, _) = match prepare_item(ctx) {
                Ok(prepared) => prepared,
                Err(refusal) => return prepare_stop(refusal),
            };
            if let Item::Clause { bindings, .. } = &mut item {
                *bindings = plan.bindings;
            }
            let ample = if reductions.partial_order {
                Some(ample_of(
                    &system,
                    &item,
                    reductions.constraint.as_deref(),
                    ctx,
                )?)
            } else {
                None
            };
            let mut run = Run {
                accounting: accounting.as_deref_mut(),
                evidence,
                system: &system,
                native_expander: None,
                independent_evidence: system.input().independent_evidence_requested(),
                #[cfg(feature = "test-support")]
                initial_counts: None,
                fairness: item.fairness(),
                reducer: Some(&system),
                item: &item,
                workers: request.workers,
                limits,
                max_depth: request.max_depth,
                fingerprint: request.fingerprint,
                spill_memory_ceiling_bytes: request.spill_memory_ceiling_bytes,
                scratch: None,
                state_keys: None,
                packing: None,
                product_identity: product::Identity::default(),
                fingerprint_key_inputs: 0,
                max_candidates,
                #[cfg(feature = "engine-probe")]
                probe: None,
                resident: Resident::capacity_owner(retained.held_bound(
                    fsl_foundation::held_setting!(Setting::AnalysisRetainedBytes),
                )),
                nodes: Vec::new(),
                reconstructions: Vec::new(),
                canonical: Vec::new(),
                known: SeenSet::new(),
                uncounted_edges: Vec::new(),
                enabled: BTreeMap::new(),
                queue: Frontier::new(request.spill_memory_ceiling_bytes),
                edges: 0,
                stutter_edges: 0,
                horizon_cut: false,
                first_bad: None,
                deferred_local: BTreeMap::new(),
                shared_names: BTreeSet::new(),
                monitor: Monitor::bad_prefix(automaton, max_automaton_states)
                    .map_err(|_| fault("a-safety-item-has-a-safety-automaton"))?,
                lanes: LaneStore::default(),
                lane_limit: max_automaton_states,
                group: plan.group.clone(),
                constraint: reductions.constraint.as_deref(),
                boundary: 0,
                chooser: ample.as_ref().map(|ample| ample as &dyn Chooser<_, _>),
                reduction_applied: false,
                memory_bound: None,
                bound_limited: BTreeSet::new(),
                message_bound: None,
                message_bound_limited: BTreeSet::new(),
                instance_bound: None,
                instance_limited: BTreeSet::new(),
            };
            run.capture_search_entry();
            let explored = run.explore(ctx);
            total = sum(total, run.stats());
            let halt = match explored {
                Err(halt) => halt,
                Ok(()) => {
                    run.cleanup_spill_storage()?;
                    fingerprint_key_inputs = fingerprint_key_inputs
                        .checked_add(run.fingerprint_key_inputs)
                        .ok_or_else(|| fault("fingerprint-input-count-fits-u64"))?;
                    boundary = boundary.saturating_add(run.boundary);
                    horizon |= run.horizon_cut;
                    if symmetric {
                        applied.push(AppliedReduction::Symmetry {
                            groups: group.classes.clone(),
                            orbit: plan.orbit,
                            stabiliser: plan.group.classes,
                        });
                    }
                    continue;
                }
            };
            let outcome = (|| match halt {
                Halt::Refusal(refusal) => Err(refusal),
                // A refutation this plan found within its budget wins over an
                // undecided successor, a bound or a limit that ended the search
                // after it; only a cancellation overrides it (ADR-023 HV-8).
                Halt::Finish(ref finish)
                    if finish.yields_to_refutation()
                        && run.first_bad.is_some()
                        && !run.has_unresolved_local_access() =>
                {
                    let Some((_, violation)) = run.first_bad.take() else {
                        return Err(fault("a-found-refutation-is-held"));
                    };
                    let Violation { kind, at, binding } = *violation;
                    match run.model_counterexample(kind, at, binding, ctx) {
                        Ok(counterexample) => Ok(ModelCheckOutcome::Violated {
                            counterexample: Box::new(counterexample),
                            stats: total,
                        }),
                        Err(Halt::Finish(Finish::Stopped(stop))) => {
                            Ok(ModelCheckOutcome::Stopped {
                                stop: *stop,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Undecided(cause))) => {
                            Ok(ModelCheckOutcome::Undecided {
                                cause,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Incomplete(cause))) => {
                            Ok(ModelCheckOutcome::Incomplete {
                                cause,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Memory(cause))) => Ok(ModelCheckOutcome::Memory {
                            cause,
                            stats: total,
                        }),
                        Err(Halt::Finish(Finish::Violated(_))) => {
                            Err(fault("a-concretised-path-ends-once"))
                        }
                        Err(Halt::Refusal(refusal)) => Err(refusal),
                    }
                }
                Halt::Finish(Finish::Undecided(cause)) => Ok(ModelCheckOutcome::Undecided {
                    cause,
                    stats: total,
                }),
                Halt::Finish(Finish::Incomplete(cause)) => Ok(ModelCheckOutcome::Incomplete {
                    cause,
                    stats: total,
                }),
                Halt::Finish(Finish::Stopped(stop)) => Ok(ModelCheckOutcome::Stopped {
                    stop: *stop,
                    stats: total,
                }),
                Halt::Finish(Finish::Memory(cause)) => Ok(ModelCheckOutcome::Memory {
                    cause,
                    stats: total,
                }),
                Halt::Finish(Finish::Violated(violation)) => {
                    let Violation { kind, at, binding } = *violation;
                    // FR-161 "Length and limits": a stop while concretising
                    // settles V-7.
                    match run.model_counterexample(kind, at, binding, ctx) {
                        Ok(counterexample) => Ok(ModelCheckOutcome::Violated {
                            counterexample: Box::new(counterexample),
                            stats: total,
                        }),
                        Err(Halt::Finish(Finish::Stopped(stop))) => {
                            Ok(ModelCheckOutcome::Stopped {
                                stop: *stop,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Undecided(cause))) => {
                            Ok(ModelCheckOutcome::Undecided {
                                cause,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Incomplete(cause))) => {
                            Ok(ModelCheckOutcome::Incomplete {
                                cause,
                                stats: total,
                            })
                        }
                        Err(Halt::Finish(Finish::Memory(cause))) => Ok(ModelCheckOutcome::Memory {
                            cause,
                            stats: total,
                        }),
                        Err(Halt::Finish(Finish::Violated(_))) => {
                            Err(fault("a-concretised-path-ends-once"))
                        }
                        Err(Halt::Refusal(refusal)) => Err(refusal),
                    }
                }
            })();
            return run.finish_search(outcome);
        }
        if reductions.partial_order {
            applied.push(AppliedReduction::PartialOrder {
                proviso: Proviso::BreadthFirstRevisit,
            });
        }
        let max_depth = widen(request.max_depth.unwrap_or(0));
        Ok(if boundary > 0 {
            ModelCheckOutcome::Reduction {
                cause: ReductionCause::ConstraintReached {
                    boundary_states: widen(boundary),
                },
                stats: total,
            }
        } else if horizon && reductions.partial_order {
            // ADR-021 RV-5: a reduced graph does not keep short counterexamples
            // short, so a partial-order run to the horizon proves no bound.
            ModelCheckOutcome::Reduction {
                cause: ReductionCause::Horizon { max_depth },
                stats: total,
            }
        } else if horizon {
            ModelCheckOutcome::BoundReached {
                depth: max_depth,
                stats: total,
            }
        } else if let Some(options) = request.fingerprint {
            ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits: options.bits.get(),
                fingerprint_seed: options.seed.bytes(),
                fingerprint_key_inputs,
                stats: total,
            }
        } else {
            ModelCheckOutcome::HoldsReduced {
                reductions: applied,
                stats: total,
            }
        })
    })();
    outcome.map(|outcome| ModelCheckRun {
        outcome,
        system: Some(system),
    })
}

/// The ample-set choice and the enforcing expansion of a partial-order run
/// (FR-156, FR-155 "Read enforcement"), read by [`Run`] through [`Chooser`].
trait Chooser<State, Transition> {
    /// Expand a BFS batch under the route context, without sharing
    /// coordinator state, returning results in the supplied state order.
    fn expand_batch(
        &self,
        states: &[State],
        ctx: &mut EvalContext<'_>,
    ) -> Vec<Result<Expansion<Transition, State, ModelFinding>, ExpansionFailure>>;

    /// The ample set among `enabled` at `state`, where `fresh` says whether
    /// every successor through a transition is a product state not yet
    /// discovered (C3).
    fn choose(
        &self,
        state: &State,
        enabled: &[Transition],
        fresh: &dyn Fn(&Transition) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Transition>, ExpansionFailure>;
}

type IndexedExpansion<Transition, State> = (
    usize,
    State,
    Result<(Expansion<Transition, State, ModelFinding>, Cut), ModelKeyExpansionError>,
);

/// Map one bounded BFS batch on scoped threads, returning outcomes in input
/// order even when a later state finishes first.
#[cfg(test)]
struct WorkerTestHook {
    delay_first_job: bool,
    active_workers: AtomicUsize,
    peak_workers: AtomicUsize,
    next_batch: AtomicUsize,
    completed: Mutex<BTreeMap<usize, Vec<usize>>>,
}

#[cfg(test)]
thread_local! {
    static WORKER_TEST_HOOK: RefCell<Option<Arc<WorkerTestHook>>> = const { RefCell::new(None) };
}

#[cfg(feature = "test-support")]
type DiscoveryObserver = fn(&[u8], usize, Option<usize>, usize);

#[cfg(feature = "test-support")]
thread_local! {
    static DISCOVERY: std::cell::Cell<Option<DiscoveryObserver>> = const { std::cell::Cell::new(None) };
}

/// Observe the original key, root ordinal, first parent and depth at admission
/// on the calling test thread. No key is retained by the engine for this.
#[cfg(feature = "test-support")]
pub fn observe_discoveries_for_test(observer: Option<DiscoveryObserver>) {
    DISCOVERY.with(|slot| slot.set(observer));
}

pub(super) fn parallel_map<State, Output>(
    states: Vec<State>,
    workers: usize,
    expand: impl Fn(&State) -> Output + Sync,
) -> Vec<Output>
where
    State: Send,
    Output: Send,
{
    if workers <= 1 || states.len() <= 1 {
        return states.iter().map(expand).collect();
    }
    #[cfg(test)]
    let hook = WORKER_TEST_HOOK.with(|slot| slot.borrow().clone());
    #[cfg(test)]
    let batch = hook
        .as_ref()
        .map(|hook| hook.next_batch.fetch_add(1, Ordering::Relaxed));
    let queue = states.into_iter().enumerate().collect::<VecDeque<_>>();
    let count = queue.len();
    let queue = Mutex::new(queue);
    let outputs = Mutex::new((0..count).map(|_| None).collect::<Vec<Option<Output>>>());
    let thread_count = workers.min(count);
    std::thread::scope(|scope| {
        let mut threads = Vec::with_capacity(thread_count);
        for _ in 0..thread_count {
            let queue = &queue;
            let outputs = &outputs;
            let expand = &expand;
            #[cfg(test)]
            let hook = hook.clone();
            threads.push(scope.spawn(move || loop {
                let Some((position, state)) = queue
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .pop_front()
                else {
                    break;
                };
                #[cfg(test)]
                if let (Some(hook), Some(batch)) = (&hook, batch) {
                    let active = hook.active_workers.fetch_add(1, Ordering::Relaxed) + 1;
                    hook.peak_workers.fetch_max(active, Ordering::Relaxed);
                    if hook.delay_first_job && position == 0 {
                        std::thread::sleep(std::time::Duration::from_millis(20));
                    }
                    let output = expand(&state);
                    outputs
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)[position] =
                        Some(output);
                    hook.completed
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner)
                        .entry(batch)
                        .or_default()
                        .push(position);
                    hook.active_workers.fetch_sub(1, Ordering::Relaxed);
                    continue;
                }
                let output = expand(&state);
                outputs
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)[position] = Some(output);
            }));
        }
        for thread in threads {
            if let Err(panic) = thread.join() {
                std::panic::resume_unwind(panic);
            }
        }
    });
    outputs
        .into_inner()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .into_iter()
        .map(|output| output.expect("every worker slot has one result"))
        .collect()
}

/// A model subject's ample sets: [`Por`] over its `ModelSystem`.
struct ModelAmple<'r, 'a> {
    system: &'r ModelSystem<'a>,
    por: Por<'r, 'a>,
}

impl Chooser<ModelSimState, ModelTransition> for ModelAmple<'_, '_> {
    fn expand_batch(
        &self,
        states: &[ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Vec<Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionFailure>>
    {
        states
            .iter()
            .map(|state| self.system.successors_enforced(state, ctx))
            .collect()
    }

    fn choose(
        &self,
        state: &ModelSimState,
        enabled: &[ModelTransition],
        fresh: &dyn Fn(&ModelTransition) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        let mut enabled = enabled.to_vec();
        enabled.sort();
        enabled.dedup();
        self.por.ample(state, &enabled, fresh, ctx)
    }
}

/// Protocol ample sets use identity-only `ProtocolSystem::footprint` hooks.
/// The checked model and temporal letters provide the item's read set; steps
/// whose protocol or memory effects are state-dependent carry a conservative
/// global location from the protocol system's static hook.
struct ProtocolAmple<'r, 'a, M: MemoryModel + Sync> {
    system: &'r ProtocolSystem<'a, M>,
    atom_reads: BTreeSet<fsl_semantics::model::footprint::SymbolicLocation>,
    bindings: Vec<ModelInstance>,
    constraint_reads: BTreeSet<Location>,
    /// `None` means the item's protocol-anchor reads could not be ruled out;
    /// chooser visibility then conservatively includes every transition.
    anchor_reads: Option<BTreeSet<AnchorName>>,
    has_fairness: bool,
}

impl<M> Chooser<ProtocolState<M>, ProtocolTransition> for ProtocolAmple<'_, '_, M>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    fn expand_batch(
        &self,
        states: &[ProtocolState<M>],
        ctx: &mut EvalContext<'_>,
    ) -> Vec<Result<Expansion<ProtocolTransition, ProtocolState<M>, ModelFinding>, ExpansionFailure>>
    {
        states
            .iter()
            .map(|state| self.system.successors(state, ctx))
            .collect()
    }

    #[implements("FR-162-AC-6", "FR-162-AC-7", "FR-162-AC-8")]
    fn choose(
        &self,
        state: &ProtocolState<M>,
        enabled: &[ProtocolTransition],
        fresh: &dyn Fn(&ProtocolTransition) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ProtocolTransition>, ExpansionFailure> {
        let mut enabled = enabled.to_vec();
        enabled.sort();
        enabled.dedup();
        if enabled.len() <= 1 || self.has_fairness {
            return Ok(enabled);
        }
        let all = self.system.transition_identities(state, ctx)?;
        let footprints = all
            .iter()
            .map(|transition| {
                self.system
                    .por_footprint(transition, ctx)
                    .map_err(|original| match original {
                        ProtocolFootprintError::Expansion(stop) => stop,
                        ProtocolFootprintError::Model(_)
                        | ProtocolFootprintError::PackageExpression(_)
                        | ProtocolFootprintError::Refused(_)
                        | ProtocolFootprintError::UnknownStep => ExpansionFailure::fault(
                            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        ),
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut read = self.constraint_reads.clone();
        for binding in &self.bindings {
            read.extend(
                self.system
                    .model()
                    .atom_locations(&self.atom_reads, binding, state.model(), ctx)
                    .map_err(ExpansionFailure::Stopped)?,
            );
        }
        // ModelLetters' checked holds footprints are model locations. Protocol
        // anchor reads are carried separately so a mixed claim cannot hide an
        // anchor-changing transition behind a non-empty model read set.
        let visible: Vec<bool> = match self.anchor_reads.as_ref() {
            Some(anchors) => {
                let claim = ClaimReads {
                    locations: read,
                    anchors: anchors.clone(),
                };
                all.iter()
                    .zip(&footprints)
                    .map(|(transition, footprint)| protocol_visible(transition, footprint, &claim))
                    .collect()
            }
            None => vec![true; all.len()],
        };
        let is_enabled: Vec<bool> = all
            .iter()
            .map(|transition| enabled.binary_search(transition).is_ok())
            .collect();
        let mut best: Option<Vec<usize>> = None;
        for seed in 0..all.len() {
            if !is_enabled[seed] {
                continue;
            }
            let candidate = protocol_candidate(seed, &is_enabled, &footprints);
            let part: Vec<_> = candidate
                .iter()
                .enumerate()
                .filter_map(|(index, member)| (*member && is_enabled[index]).then_some(index))
                .collect();
            if part.len() >= enabled.len()
                || best.as_ref().is_some_and(|held| held.len() <= part.len())
                || part
                    .iter()
                    .any(|index| visible[*index] || !fresh(&all[*index]))
            {
                continue;
            }
            best = Some(part);
        }
        let chosen = best.map_or(enabled, |part| {
            part.into_iter().map(|index| all[index].clone()).collect()
        });
        Ok(chosen)
    }
}

/// Calls the production protocol ample chooser with explicit checked reads
/// and successor freshness. Used by focused integration tests of disabled
/// attempt closure.
#[cfg(feature = "test-support")]
pub fn choose_protocol_ample_for_test<M>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
    enabled: &[ProtocolTransition],
    claim: ClaimReads,
    fresh: &dyn Fn(&ProtocolTransition) -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<ProtocolTransition>, ExpansionFailure>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    let ample = ProtocolAmple {
        system,
        atom_reads: BTreeSet::new(),
        bindings: Vec::new(),
        constraint_reads: claim.locations,
        anchor_reads: Some(claim.anchors),
        has_fairness: false,
    };
    Chooser::choose(&ample, state, enabled, fresh, ctx)
}

#[implements("FR-162-AC-8")]
fn protocol_candidate(
    seed: usize,
    enabled: &[bool],
    footprints: &[fsl_eval::simulation::Footprint],
) -> Vec<bool> {
    let mut members = vec![false; footprints.len()];
    members[seed] = true;
    let mut pending = vec![seed];
    while let Some(member) = pending.pop() {
        for other in 0..footprints.len() {
            if members[other] {
                continue;
            }
            let brought = if enabled[member] {
                !independent(&footprints[member], &footprints[other])
            } else {
                any_affects(&footprints[other].writes, &footprints[member].enabling)
            };
            if brought {
                members[other] = true;
                pending.push(other);
            }
        }
    }
    members
}

#[implements("FR-162-AC-6", "FR-162-AC-7", "FR-162-AC-8")]
fn protocol_ample_of<'r, 'a, M>(
    system: &'r ProtocolSystem<'a, M>,
    item: &Item<'_>,
    constraint: Option<&str>,
    ctx: &EvalContext<'_>,
) -> Result<ProtocolAmple<'r, 'a, M>, ModelCheckRefusal>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    let (atom_reads, bindings, fairness, anchor_reads) = match item {
        Item::Clause {
            bindings,
            letters,
            atoms,
            anchor_reads,
            when,
            captured,
            fairness,
            protocol_fairness,
            ..
        } => {
            let mut reads = BTreeSet::new();
            for node in atoms {
                reads.extend(
                    letters
                        .reads(EvaluatorFormulaNodeId::from_arena_index(node.index()), ctx)
                        .map_err(|refusal| ModelCheckRefusal::Footprint(refusal.into()))?,
                );
            }
            if when.is_some() || *captured != CaptureSite::Never {
                reads.extend(
                    letters
                        .activation_reads(ctx)
                        .map_err(|refusal| ModelCheckRefusal::Footprint(refusal.into()))?,
                );
            }
            (
                reads,
                bindings.clone(),
                !fairness.is_empty() || !protocol_fairness.is_empty(),
                anchor_reads.clone(),
            )
        }
        // Non-clause items do not provide checked holds atoms from which the
        // absence of anchor reads can be established.
        _ => (BTreeSet::new(), Vec::new(), false, None),
    };
    let constraint_reads = constraint
        .map(|name| system.model().constraint_reads(name, ctx))
        .transpose()
        .map_err(ModelCheckRefusal::Footprint)?
        .unwrap_or_default();
    Ok(ProtocolAmple {
        system,
        atom_reads,
        bindings,
        constraint_reads,
        // Protocol fairness (the other source of anchor observations)
        // disables POR through `fairness` above.
        anchor_reads,
        has_fairness: fairness,
    })
}

/// Derive the protocol-anchor reads of the checked atoms used by the model
/// checker. Constants and `holds` expressions are model-state atoms; an
/// aggregate or any other atom form has no anchor derivation here.
#[implements("FR-162-AC-8", "FR-216-AC-5")]
pub(super) fn protocol_anchor_reads(
    clause: &CheckedTemporalClause,
    atoms: &[FormulaNodeId],
    step_reads: &StepReads,
) -> Option<BTreeSet<AnchorName>> {
    // The value read at a position is the incoming step's, so a claim that
    // reads a step identity sees every protocol step (FSL FR-894 "Visibility").
    if step_reads.reads_any() {
        return None;
    }
    atoms
        .iter()
        .all(|atom| {
            matches!(
                clause.formula().nodes().get(atom.index()),
                Some(FormulaNode::Constant(_) | FormulaNode::Holds)
            )
        })
        .then(BTreeSet::new)
}

/// The inputs of ample-set choice for `item` over `system` under the state
/// constraint `constraint` (FR-156 "Atom footprints", "Visibility").
fn ample_of<'r, 'a>(
    system: &'r ModelSystem<'a>,
    item: &'r Item<'r>,
    constraint: Option<&str>,
    ctx: &EvalContext<'_>,
) -> Result<ModelAmple<'r, 'a>, ModelCheckRefusal> {
    let por = match item {
        Item::Clause {
            bindings,
            letters,
            fairness,
            atoms,
            when,
            captured,
            ..
        } => Por::new(
            system,
            Some(Atoms {
                letters: *letters,
                nodes: atoms,
                guarded: when.is_some() || *captured != CaptureSite::Never,
            }),
            bindings,
            fairness,
            constraint,
            ctx,
        ),
        Item::Deadlock | Item::Race | Item::LoopInvariant { .. } | Item::LoopTermination { .. } => {
            Por::new(system, None, &[], &[], constraint, ctx)
        }
        // FR-951: the invariant's letter reads what its body reads, so
        // every step that writes a location it reads is visible.
        Item::Invariant { name } => {
            Por::new(system, None, &[], &[], constraint, ctx).and_then(|por| {
                Ok(por.with_visible_reads(
                    system
                        .constraint_reads(name, ctx)
                        .map_err(ModelCheckRefusal::Footprint)?,
                ))
            })
        }
    }?;
    Ok(ModelAmple { system, por })
}

/// What FR-159's pre-check admits: the run's group, or an outcome it
/// settles before any state is explored.
pub(super) enum Admitted {
    /// Every selected reduction admits; the group is trivial with no
    /// symmetry.
    Group(SymmetryGroup),
    /// The pre-check settled the item.
    Settled(ModelCheckOutcome),
}

/// The stats of a run settled during initial admission: the model initial
/// states generated so far are the ones admitted before the budget refused.
#[implements("FR-126-AC-26")]
fn initial_admission_stats(system: &ModelSystem<'_>) -> RunStats {
    #[cfg(not(feature = "test-support"))]
    let _ = system;
    RunStats {
        #[cfg(feature = "test-support")]
        generated_model_initial_states: system.generated_model_initial_states(),
        ..RunStats::default()
    }
}

/// FR-159's pre-check over `system`, in its order: (a) the preservation
/// table, (b) admission of the symmetry declarations and closure of the
/// initial states under their group, (c) the reductions the system offers,
/// (d) resolution of the state constraint.
///
/// # Errors
///
/// [`ModelCheckRefusal`] for a malformed declaration, an unknown
/// constraint, or an identity with no canonical encoding.
#[implements("FR-159-AC-2", "FR-159-AC-3")]
pub(super) fn precheck(
    reductions: &Reductions,
    item: &ModelCheckItem<'_>,
    system: &ModelSystem<'_>,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Admitted, ModelCheckRefusal> {
    let form = TableForm::of(item).ok_or_else(|| fault("a-decided-item-has-a-table-row"))?;
    if let Some(reduction) = reduce::not_preserving(reductions, form) {
        return Ok(Admitted::Settled(settled(ReductionCause::NotPreserving {
            reduction,
            form: form.property_form(),
        })));
    }
    let group = reduce::admit(system, &reductions.symmetry).map_err(ModelCheckRefusal::Symmetry)?;
    let closed = match reduce::closure_under_limit(system, &group, max_states, ctx) {
        Ok(closed) => closed,
        Err(reduce::ClosureRefusal::OverBudget) => {
            return Ok(Admitted::Settled(ModelCheckOutcome::Stopped {
                stop: ModelCheckLimit::MaxStates.stop_record(widen(max_states), None),
                stats: initial_admission_stats(system),
            }));
        }
        Err(reduce::ClosureRefusal::Stopped(stop)) => {
            let stop = expansion_stopped(stop, ctx, system.max_candidates())?
                .ok_or_else(|| fault("model-expansion-invariant"))?;
            return Ok(Admitted::Settled(ModelCheckOutcome::Stopped {
                stop,
                stats: initial_admission_stats(system),
            }));
        }
        Err(reduce::ClosureRefusal::Encoding(refusal)) => return Err(refusal.into()),
        Err(reduce::ClosureRefusal::Initial(_)) => {
            return Err(fault(
                "model-initial-admission-has-no-protocol-construction-fault",
            ));
        }
        Err(reduce::ClosureRefusal::Unordered) => {
            return Err(fault("a-permuted-collection-is-ordered"));
        }
    };
    if let Some(cause) = closed {
        return Ok(Admitted::Settled(settled(cause)));
    }
    if let Some(reduction) = reduce::unoffered(reductions, system) {
        return Ok(Admitted::Settled(settled(ReductionCause::Unsupported {
            reduction,
        })));
    }
    if let Some(name) = &reductions.constraint {
        if !system.has_constraint(name) {
            return Err(ModelCheckRefusal::UnknownConstraint { name: name.clone() });
        }
    }
    Ok(Admitted::Group(group))
}

/// FR-125: the `over` instances of a clause, from `ModelSystem::claim_bindings`.
/// A subject with no initial state or no instance is the typed
/// [`ClaimBindings::Empty`]; the run settles it as `NoInitialState` or
/// `NoInstance` at its own point in FR-125-AC-13's order, after the
/// refusals and the cancellation that precede it.
pub(super) fn claim_bindings(
    system: &ModelSystem<'_>,
    over: &filament_exact::ValueType,
    ctx: &EvalContext<'_>,
) -> Result<ClaimBindings, ModelCheckRefusal> {
    system
        .claim_bindings(over, ctx.bounds(), ctx.builder())
        .map_err(not_simulated)
}

/// The undecided cause of a claim with no instance (FR-125-AC-13).
pub(super) fn empty_cause(empty: EmptyClaim) -> UndecidedCause {
    match empty {
        EmptyClaim::NoInitialState => UndecidedCause::NoInitialState,
        EmptyClaim::NoInstance => UndecidedCause::NoInstance,
    }
}

/// FR-336 and FR-125: an unbounded root, or an admitting population with no
/// universe, is `RequiresBound`; a stopped classification is `Extent`.
pub(super) fn not_simulated(refusal: NotSimulated) -> ModelCheckRefusal {
    match refusal {
        NotSimulated::ConflictingIdentity(conflict) => {
            ModelCheckRefusal::Admission(Box::new(conflict.admission_failure()))
        }
        NotSimulated::RequiresBound(roots) => ModelCheckRefusal::RequiresBound(roots),
        NotSimulated::UnboundCapacity(names) => ModelCheckRefusal::UnboundCapacity(names),
        NotSimulated::Extent(failure) => ModelCheckRefusal::Extent(Box::new(failure)),
        NotSimulated::KeyEncoding(error) => ModelCheckRefusal::Encoding(error),
        NotSimulated::Stopped(stop) => {
            ModelCheckRefusal::StateUnobservable(ExpansionFailure::Stopped(stop))
        }
        NotSimulated::KernelFailure(stop) => ModelCheckRefusal::StateUnobservable(stop),
        NotSimulated::GeneratorMismatch { .. }
        | NotSimulated::EmptyInitial
        | NotSimulated::Workers
        | NotSimulated::ParallelWorkspace { .. }
        | NotSimulated::ProtocolInitial(_) => {
            fault("bounds-precheck-returns-only-requires-bound-or-extent")
        }
    }
}

/// The outcome of a run whose translation was stopped by the caller's
/// cancellation or by the work limit, which settles as the run's own stop and
/// not as a refusal of the clause; any other refusal stays one.
fn prepare_stop<T: SubjectTransition>(
    refusal: ModelCheckRefusal,
) -> Result<ModelCheckOutcome<T>, ModelCheckRefusal> {
    match refusal {
        ModelCheckRefusal::Translation(AutomatonError::Cancelled(source))
        | ModelCheckRefusal::Item(ItemRefusal::Automaton(AutomatonError::Cancelled(source))) => {
            Ok(ModelCheckOutcome::Stopped {
                stop: StopRecord::interruption(source),
                stats: RunStats::default(),
            })
        }
        other => Err(other),
    }
}

/// Read the item: a TP-1, TP-2 or TP-3 clause's translation, or the
/// deadlock-freedom item's monitor of `always holds(not deadlocked)`.
#[implements("FR-337-AC-12", "FR-338-AC-27")]
fn prepare<'a>(
    item: ModelCheckItem<'a>,
    max_automaton_states: u64,
    counting: Counting,
    on_each: bool,
    ctx: &EvalContext<'_>,
) -> Result<Prepared<'a>, ModelCheckRefusal> {
    let cancel = ctx.bounds().cancel();
    let ModelCheckItem::Clause { clause, letters } = item else {
        // The derived items read one atom, true at every position, so they
        // share an automaton.
        let derived = match (item, counting) {
            (ModelCheckItem::Invariant { clause }, _) => Item::Invariant { name: clause.name },
            (ModelCheckItem::LoopInvariant { repeat }, Counting::ByKind) => {
                Item::LoopInvariant { repeat }
            }
            (ModelCheckItem::LoopTermination { repeat }, Counting::ByKind) => {
                Item::LoopTermination { repeat }
            }
            (ModelCheckItem::RaceFreedom, Counting::Every) => {
                return Err(ModelCheckRefusal::RaceOverModel);
            }
            (ModelCheckItem::RaceFreedom, Counting::ByKind) => Item::Race,
            _ => Item::Deadlock,
        };
        let automaton = if matches!(
            item,
            ModelCheckItem::LoopInvariant { .. } | ModelCheckItem::LoopTermination { .. }
        ) {
            loop_proof_automaton()?
        } else {
            deadlock_automaton()?
        };
        return Ok((derived, Box::new(automaton), true));
    };
    let form = clause.property_form();
    let bounded = match form {
        Some(PropertyForm::ReachableInvariant | PropertyForm::Safety) => false,
        Some(PropertyForm::BoundedMltl) => true,
        Some(PropertyForm::Liveness | PropertyForm::Refinement { .. }) | None => {
            return Err(ModelCheckRefusal::FormNotDecided { form });
        }
    };
    let evaluator_clause = clause;
    // Translate once. Rebuilding after `prepare` would translate the lane
    // automaton a second time.
    let lanes = !letters.captured_reads().is_empty() || on_each && letters.step_reads().reads_any();
    let automaton =
        if lanes && matches!(clause.activation(), Activation::Each { guarded: false }) {
            translate_per_activation(
                evaluator_clause,
                counting == Counting::ByKind,
                max_automaton_states,
                cancel.clone(),
            )
        } else {
            match counting {
                Counting::Every => {
                    translate(evaluator_clause, max_automaton_states, cancel.clone())
                }
                Counting::ByKind => {
                    translate_counted(evaluator_clause, max_automaton_states, cancel.clone())
                }
            }
        }
        .map_err(ModelCheckRefusal::Translation)?;
    if automaton.kind() == AutomatonKind::Liveness {
        return Err(fault("a-safety-form-translates-to-a-safety-automaton"));
    }
    // A closure certificate keys an unguarded TP-1 translation, which reads
    // no `when` condition, so a guarded TP-1 clause's proof carries none. An
    // `on each` bounded operator keys the condition's reading into its
    // canonical state (FR-338 "Guarded `on each` activation"), but only a
    // model subject's steps all count, so a protocol run of one carries no
    // certificate.
    let guarded = matches!(clause.activation(), Activation::Each { guarded: true });
    let each = matches!(clause.activation(), Activation::Each { .. });
    // An infinite-trace TP-3 clause, `on origin` or `on each` guarded or not,
    // over a model or a protocol subject, is keyed by its monitor's viable
    // configurations (FR-338 `["safety", branches]`). A protocol subject's
    // steps that do not count are searched for a fair non-progress cycle
    // before the run settles `Holds` (`zero_progress`), so its certificate is
    // one the checker accepts only when that search finds none.
    let monitored = form == Some(PropertyForm::Safety)
        && invariant_atom(evaluator_clause).is_none()
        && is_safety_translated(evaluator_clause);
    let certified = (!guarded
        && form == Some(PropertyForm::ReachableInvariant)
        && clause.profile() == TemporalProfile::InfiniteTrace)
        || (closure_shape(evaluator_clause).is_some() && (!each || counting == Counting::Every))
        || monitored;
    // Capture lanes with the obligation suffix algebra carry certificates.
    // TP-2 capture certification and capture-bearing past/window forms stay
    // uncertified until their distinct state algebras carry the vector.
    let certified = if letters.captured_reads().is_empty() {
        certified
    } else {
        clause.profile() == TemporalProfile::InfiniteTrace
    };
    let last_read = match clause.activation() {
        Activation::Origin if bounded => clause.horizon(),
        Activation::Origin => closure_shape(evaluator_clause).map(|(_, upper, _)| upper),
        Activation::Each { .. } => None,
    };
    let atoms: Vec<_> = automaton
        .atoms()
        .iter()
        .map(|atom| FormulaNodeId::from_arena_index(atom.index()))
        .collect();
    let anchor_reads = protocol_anchor_reads(clause, &atoms, &letters.step_reads());
    let prepared = Item::Clause {
        bindings: Vec::new(),
        letters,
        fairness: clause.fairness().into(),
        protocol_fairness: evaluator_clause.protocol_fairness().into(),
        atoms,
        anchor_reads,
        when: automaton.when(),
        captured: clause.capture_site(),
        live: automaton.live(),
        uncounted: automaton.uncounted(),
        counting,
        bounded,
        last_read,
        canonical: Vec::new(),
        capture_reads: letters.captured_reads(),
        each_activated: false,
        activation: clause.activation(),
    };
    Ok((prepared, Box::new(automaton), certified))
}

/// The canonical bounded translation of each instance, none for a run whose
/// instances translate otherwise.
fn bounded_translations(instances: &[Instance]) -> Vec<BoundedTranslation> {
    instances
        .iter()
        .filter_map(|instance| match &instance.translation {
            Translation::Bounded(translation) => Some(translation.clone()),
            Translation::Safety(_) | Translation::Monitored(_) | Translation::Liveness(_) => None,
        })
        .collect()
}

/// The automaton of `always a`, with `a` the letter's atom 0 (`not
/// deadlocked`): one state that reads `a` at every position, the initial
/// state included.
fn deadlock_automaton() -> Result<Gba, ModelCheckRefusal> {
    let holding = Guard::always().requiring(Atom::new(0).map_err(|_| fault("atom-0-exists"))?);
    let mut builder = GbaBuilder::new();
    builder
        .add_transition(Gba::INITIAL, holding, Gba::INITIAL)
        .map_err(|_| fault("the-initial-state-exists"))?;
    Ok(builder.build())
}

/// A loop-proof item's monitor imposes no additional state predicate: its
/// obligation is evaluated by the protocol system at repeat decisions.
fn loop_proof_automaton() -> Result<Gba, ModelCheckRefusal> {
    let mut builder = GbaBuilder::new();
    builder
        .add_transition(Gba::INITIAL, Guard::always(), Gba::INITIAL)
        .map_err(|_| fault("the-initial-state-exists"))?;
    Ok(builder.build())
}

/// FR-152 and FR-158 over a subject's states: what a reduced run reads of a
/// model subject. A protocol subject offers no reduction, so its run has no
/// reducer and a trivial group.
trait Reducer<State> {
    fn canonicalise(
        &self,
        state: &State,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(State, Permutation), ModelKeyExpansionError>;

    fn constraint_value(
        &self,
        state: &State,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure>;
}

impl Reducer<ModelSimState> for ModelSystem<'_> {
    fn canonicalise(
        &self,
        state: &ModelSimState,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<(ModelSimState, Permutation), ModelKeyExpansionError> {
        ModelSystem::canonicalise_with_identity(
            self,
            state,
            group,
            identity,
            ctx.bounds(),
            ctx.builder(),
        )
    }

    fn constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        ModelSystem::exploration_constraint_value(self, state, name, ctx)
    }
}

impl<M: MemoryModel> Reducer<ProtocolState<M>> for ProtocolSystem<'_, M> {
    // A protocol subject offers no symmetry reduction: its group is trivial and
    // a run never canonicalises under it.
    fn canonicalise(
        &self,
        state: &ProtocolState<M>,
        _group: &SymmetryGroup,
        _identity: IdentityLimits,
        _ctx: &EvalContext<'_>,
    ) -> Result<(ProtocolState<M>, Permutation), ModelKeyExpansionError> {
        Ok((state.clone(), Permutation::identity()))
    }

    fn constraint_value(
        &self,
        state: &ProtocolState<M>,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        self.model().constraint_value(state.model(), name, ctx)
    }
}

type RetainDirectory<S, T> = fn(&S, &mut T, &T, usize) -> Option<PackedProductDirectory>;
type CloneRestored<S, T> = fn(&S, &mut T, &mut T, &mut PackedProductDirectory) -> T;

struct FrontierPacking<S, T> {
    bytes: usize,
    retain: RetainDirectory<S, T>,
    clone_restored: CloneRestored<S, T>,
    #[cfg(feature = "test-support")]
    observe_native: fn(&T),
    slot: std::cell::RefCell<Option<PackedFrontierPair<T>>>,
}

struct PackedFrontierPair<T> {
    borrower: Option<PackedFrontierNode<T>>,
    donor_at: usize,
    donor: Box<T>,
}

struct PackedFrontierNode<T> {
    at: usize,
    state: Box<T>,
    directory: PackedProductDirectory,
}

impl<'a> FrontierPacking<ModelSystem<'a>, ModelSimState> {
    fn new(bytes: u64) -> Option<Self> {
        let bytes = usize::try_from(bytes)
            .unwrap_or(usize::MAX)
            .checked_sub(std::mem::size_of::<Option<Self>>())?;
        Some(Self {
            bytes,
            retain: |system, borrower, donor, bytes| {
                let prepared = system.prepare_product_directory(borrower, donor, bytes)?;
                Some(prepared.retain(borrower))
            },
            clone_restored: |system, borrower, donor, directory| {
                system.with_restored_product_state(borrower, donor, directory, ModelSimState::clone)
            },
            #[cfg(feature = "test-support")]
            observe_native: fsl_eval::simulation::model::record_native_product_state,
            slot: std::cell::RefCell::new(None),
        })
    }
}

impl<S, T: Clone> FrontierPacking<S, T> {
    fn contains(&self, index: usize) -> bool {
        self.slot.borrow().as_ref().is_some_and(|pair| {
            pair.donor_at == index || pair.borrower.as_ref().is_some_and(|node| node.at == index)
        })
    }

    fn clone_state(&self, system: &S, index: usize) -> Option<T> {
        let mut slot = self.slot.borrow_mut();
        let pair = slot.as_mut()?;
        if pair.donor_at == index {
            return Some(pair.donor.as_ref().clone());
        }
        let borrower = pair.borrower.as_mut().filter(|node| node.at == index)?;
        Some((self.clone_restored)(
            system,
            &mut borrower.state,
            &mut pair.donor,
            &mut borrower.directory,
        ))
    }

    fn release(&mut self, index: usize) {
        let slot = self.slot.get_mut();
        let Some(pair) = slot else { return };
        if index == pair.donor_at {
            debug_assert!(pair.borrower.is_none());
            *slot = None;
        } else if pair.borrower.as_ref().is_some_and(|node| node.at == index) {
            pair.borrower = None;
        }
    }
}

type NativeExpansion<S> =
    Expansion<<S as TransitionSystem>::TransitionId, <S as TransitionSystem>::State, ModelFinding>;

type NativeExpander<S> = fn(
    &S,
    &<S as TransitionSystem>::State,
    &mut EvalContext<'_>,
) -> Result<NativeExpansion<S>, NativeExpansionError>;

struct Run<'r, 'capture, S: SubjectSystem + RetainedTransitionSystem> {
    accounting: Option<&'capture mut Result<ItemAccounting, AccountingError>>,
    evidence: EvidenceMode,
    system: &'r S,
    native_expander: Option<NativeExpander<S>>,
    /// Whether this request needs an independent closure/evidence artifact.
    independent_evidence: bool,
    /// Initial admission only. Physical reconstruction remains visible on the subject.
    #[cfg(feature = "test-support")]
    initial_counts: Option<(u64, u64)>,
    /// The item's fairness set over the subject, which every counterexample
    /// carries: empty for the deadlock-freedom item (FR-123, FR-212).
    fairness: &'r [<S::TransitionId as SubjectTransition>::Fairness],
    /// The system's reductions; `None` for a subject that offers none.
    reducer: Option<&'r dyn Reducer<S::State>>,
    item: &'r Item<'r>,
    /// Parallel expansion count; all results are committed by BFS position.
    workers: usize,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    fingerprint: Option<FingerprintOptions>,
    spill_memory_ceiling_bytes: Option<u64>,
    scratch: Option<Scratch>,
    state_keys: Option<StateKeyStore>,
    product_identity: product::Identity,
    fingerprint_key_inputs: u64,
    max_candidates: u64,
    #[cfg(feature = "engine-probe")]
    probe: Option<&'r super::probe::ModelCheckProbe>,
    resident: Resident,
    nodes: Vec<Node<S::State, S::TransitionId>>,
    packing: Option<FrontierPacking<S, S::State>>,
    /// Compact state snapshots used to restore spill-mode nodes without
    /// replaying and caching their entire ancestor expansions.
    reconstructions: Vec<Option<S::Reconstruction>>,
    /// For each node, each instance's canonical bounded state after reading
    /// its position; empty unless the item has canonical translations.
    canonical: Vec<Vec<BoundedState>>,
    /// Each product state's index by its key: the model state's key bytes
    /// and the monitor state of each instance.
    known: SeenSet,
    /// The product edges taken on a step that does not count for interval
    /// distance (ADR-027 PB-3), by node, kept only for a claim that reads
    /// the distinction.
    uncounted_edges: Vec<(usize, usize, S::TransitionId)>,
    /// The transitions each expanded node enables, kept for a claim that
    /// reads uncounted steps so the zero-progress search reads them from the
    /// charged expansion (FR-212). A reduced run (`chooser`) keeps none: its
    /// expansion is a subset, and the search expands those nodes in full.
    enabled: BTreeMap<usize, Vec<S::TransitionId>>,
    queue: Frontier,
    edges: usize,
    /// The terminal stutter edges among `edges`.
    stutter_edges: usize,
    horizon_cut: bool,
    /// The first bad product state created and its violation; no state is
    /// created after it.
    first_bad: Option<(usize, Box<Violation>)>,
    /// Local ordered accesses that remain candidates until their names are
    /// shared or the reachable graph closes (FR-220).
    deferred_local: BTreeMap<(String, ModelTransition), DeferredLocalAccess>,
    /// Names that EN-1 classified shared in any reachable state (FR-220).
    shared_names: BTreeSet<Location>,
    monitor: Monitor<Box<dyn SafetyAutomaton>>,
    /// The interned sets of obligation lanes a clause keyed by capture
    /// vectors reads (QSL-4251); empty for every other run.
    lanes: LaneStore,
    /// `max_automaton_states`, which the distinct lane sets count against.
    lane_limit: u64,
    /// The group states are canonicalised under (FR-152); trivial with no
    /// symmetry.
    group: SymmetryGroup,
    /// The state constraint's clause name (FR-158).
    constraint: Option<&'r str>,
    /// The boundary states stored.
    boundary: usize,
    /// The ample-set choice when partial-order reduction is selected
    /// (FR-156); `None` for a subject that offers none.
    chooser: Option<&'r dyn Chooser<S::State, S::TransitionId>>,
    /// Whether a chooser actually omitted an enabled transition.
    reduction_applied: bool,
    /// The memory bound the subject's memory model runs under (ADR-025
    /// MB-2); `None` for one with no bound.
    memory_bound: Option<MemoryBound>,
    /// The distinct model states, by state key, whose expansion cut a step at
    /// the memory bound (ADR-025 MB-3); a model state read under several
    /// monitor states counts once.
    bound_limited: BTreeSet<StateKey>,
    /// The protocol-channel bound and states where a send reached it.
    message_bound: Option<MemoryBound>,
    message_bound_limited: BTreeSet<StateKey>,
    /// The instance bound the subject's `activation on each` runs under
    /// (ADR-027 AE-4); `None` for a subject with none.
    instance_bound: Option<InstanceBound>,
    /// The distinct model states, by state key, left with an `activate` step
    /// unexpanded at the instance bound (ADR-027 AE-4); a model state read
    /// under several monitor states counts once.
    instance_limited: BTreeSet<StateKey>,
}

/// Exact spill restores sparse frontier checkpoints and replays fewer than
/// this many parent edges for the intervening nodes.
const EXACT_SPILL_RECONSTRUCTION_DEPTH: usize = 8;

struct DeferredLocalAccess {
    names: BTreeSet<Location>,
    shape: Box<WeakAccessShape>,
}

impl<S> Run<'_, '_, S>
where
    S: SubjectSystem + RetainedTransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
{
    /// Expand a bounded BFS batch under the route context. The coordinator
    /// consumes these indexed outcomes in queue order, so expansion order
    /// cannot change a finding, refusal, or budget boundary.
    fn expand_batch(
        &self,
        positions: &[usize],
        ctx: &mut EvalContext<'_>,
    ) -> Step<Vec<IndexedExpansion<S::TransitionId, S::State>>> {
        let system = self.system;
        let identity = self.limits.identity;
        let chooser = self.chooser;
        let mut states = Vec::with_capacity(positions.len());
        for &position in positions {
            states.push((position, self.state_at(position, ctx)?));
        }
        let outcomes: Vec<_> = match chooser {
            Some(chooser) => {
                let batch = states
                    .iter()
                    .map(|(_, state)| state.clone())
                    .collect::<Vec<_>>();
                chooser
                    .expand_batch(&batch, ctx)
                    .into_iter()
                    .map(|result| {
                        result
                            .map(|expansion| (expansion, Cut::default()))
                            .map_err(Into::into)
                    })
                    .collect()
            }
            None => states
                .iter()
                .map(|(_position, state)| {
                    #[cfg(feature = "test-support")]
                    fsl_eval::simulation::model::record_product_boundary(
                        fsl_eval::simulation::model::ProductRouteBoundary::BeforeExpansion(
                            *_position,
                        ),
                    );
                    system.successors_bounded_with_identity(state, identity, ctx)
                })
                .collect(),
        };
        Ok(states
            .into_iter()
            .zip(outcomes)
            .map(|((position, state), result)| {
                #[cfg(test)]
                let result = match result {
                    Ok(value) => super::scripted::apply_for_test(
                        system.atom_state(&state).as_ref(),
                        Ok(value),
                    )
                    .map_err(Into::into),
                    Err(ModelKeyExpansionError::Expansion(stop)) => {
                        super::scripted::apply_for_test(
                            system.atom_state(&state).as_ref(),
                            Err(stop),
                        )
                        .map_err(Into::into)
                    }
                    Err(error) => Err(error),
                };
                (position, state, result)
            })
            .collect())
    }

    /// Recover an expanded product node's model payload from its canonical
    /// first-parent path. The cached copy is used only while the node is on
    /// the BFS frontier.
    #[implements("FR-126-AC-27", "FR-126-AC-33")]
    #[implements("FR-259-AC-7")]
    fn state_at(&self, index: usize, ctx: &mut EvalContext<'_>) -> Step<S::State> {
        let Some(node) = self.nodes.get(index) else {
            return Err(fault("a-parent-path-names-a-node").into());
        };
        if let Some(Some(reconstruction)) = self.reconstructions.get(index) {
            return self
                .system
                .restore_with_identity(reconstruction, self.limits.identity, ctx)
                .map_err(|error| -> Halt { error.model_refusal(self.limits.identity).into() });
        }
        if let Some(state) = &node.state {
            #[cfg(feature = "test-support")]
            if let Some(packing) = &self.packing {
                (packing.observe_native)(state);
            }
            return Ok(state.as_ref().clone());
        }
        if let Some(state) = self.packed_frontier_state(index) {
            return Ok(state);
        }

        // No path allocation during spill recovery. Sparse checkpoints
        // bound repeated link traversal to one checkpoint interval.
        let mut path = Vec::new();
        let mut root = index;
        while self.reconstructions.get(root).is_none_or(Option::is_none)
            && self.nodes[root].state.is_none()
            && !self
                .packing
                .as_ref()
                .is_some_and(|packing| packing.contains(root))
        {
            let Some((parent, _)) = &self.nodes[root].parent else {
                break;
            };
            if self.spill_memory_ceiling_bytes.is_none() {
                path.push(root);
            }
            root = *parent;
        }
        let mut state = if let Some(Some(reconstruction)) = self.reconstructions.get(root) {
            self.system
                .restore_with_identity(reconstruction, self.limits.identity, ctx)
                .map_err(|error| -> Halt { error.model_refusal(self.limits.identity).into() })?
        } else if let Some(state) = self.nodes[root].state.as_ref() {
            state.as_ref().clone()
        } else if let Some(state) = self.packed_frontier_state(root) {
            state
        } else {
            // The ordinal names a root already admitted, so reconstruction
            // needs no distinct-root check or fresh seen index.
            let observed = std::cell::Cell::new(0);
            let max_states = self.limits.limits.max_states;
            let index = self.nodes[root].initial_index;
            let initial = if self.spill_memory_ceiling_bytes.is_some() {
                let mut next = self.system.bounded_initials(
                    max_states,
                    &self.group,
                    self.limits.identity,
                    &observed,
                    |state: &S::State| state,
                );
                let initial = std::iter::from_fn(|| next(&[], ctx)).nth(index);
                initial
            } else {
                let mut stream = self.system.initial_for_check_with_identity(
                    max_states,
                    &self.group,
                    self.limits.identity,
                );
                let initial = std::iter::from_fn(|| stream.next_with(ctx)).nth(index);
                initial
            };
            let initial = initial
                .ok_or_else(|| fault("a-root-index-names-an-initial-state"))?
                .map_err(|error| -> Halt {
                    match error {
                        InitialStateRefusal::OverBudget(limit) => {
                            Self::stopped(ModelCheckLimit::MaxStates, widen(limit)).into()
                        }
                        InitialStateRefusal::Construction(refusal) => {
                            ModelCheckRefusal::Protocol(refusal).into()
                        }
                        InitialStateRefusal::Encoding(refusal) => {
                            ModelCheckRefusal::Encoding(refusal).into()
                        }
                        InitialStateRefusal::Expansion(stop) => self.expansion_stop(stop, ctx),
                    }
                })?;
            self.canonical(initial, ctx)?.0
        };
        while root != index {
            let child = if let Some(child) = path.pop() {
                child
            } else {
                self.poll(ctx)?;
                let mut child = index;
                while let Some((parent, _)) = &self.nodes[child].parent {
                    if *parent == root {
                        break;
                    }
                    child = *parent;
                }
                child
            };
            let (_, step) = self.nodes[child]
                .parent
                .as_ref()
                .ok_or_else(|| fault("a-recovered-child-has-a-parent"))?;
            root = child;
            let transition = match step {
                ParentStep::Stored(transition) => Some(transition),
                ParentStep::Stutter => continue,
                ParentStep::Reconstruct { .. } => None,
            };
            state = self.restore_edge(&state, child, transition, ctx)?.1;
        }
        Ok(state)
    }

    fn record_weak_access_classification(&mut self, findings: &[ModelFinding]) -> Step<()> {
        for finding in findings {
            match finding {
                ModelFinding::WeakAccessDeferred { names, shape } => {
                    let Some(transition) = shape.transition.clone() else {
                        return Err(fault("a-deferred-local-access-has-a-transition").into());
                    };
                    let candidate = self
                        .deferred_local
                        .entry((shape.site.clone(), transition))
                        .or_insert_with(|| DeferredLocalAccess {
                            names: BTreeSet::new(),
                            shape: shape.clone(),
                        });
                    candidate.names.extend(names.iter().cloned());
                }
                ModelFinding::WeakAccessShared { location } => {
                    self.shared_names.insert(location.clone());
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn has_unresolved_local_access(&self) -> bool {
        self.deferred_local.values().any(|candidate| {
            candidate.names.is_empty()
                || candidate
                    .names
                    .iter()
                    .any(|name| !self.shared_names.contains(name))
        })
    }

    fn deferred_local_shape(&self) -> Result<Option<WeakAccessShape>, ModelCheckRefusal> {
        let failures = self
            .deferred_local
            .values()
            .filter(|candidate| {
                candidate.names.is_empty()
                    || candidate
                        .names
                        .iter()
                        .any(|name| !self.shared_names.contains(name))
            })
            .flat_map(|candidate| candidate.shape.failures.iter().cloned())
            .collect();
        WeakAccessShape::from_failures(failures)
            .map_err(|_| fault("a-deferred-weak-access-shape-encodes"))
    }

    fn reachability_is_exhaustive(&self) -> bool {
        !self.horizon_cut
            && self.boundary == 0
            && self.bound_limited.is_empty()
            && self.message_bound_limited.is_empty()
            && self.instance_limited.is_empty()
    }

    #[cfg(feature = "test-support")]
    fn initial_counts(&self) -> (u64, u64) {
        (
            self.system.generated_model_initial_states(),
            self.system.constructed_protocol_initial_states(),
        )
    }

    #[implements("FR-126-AC-26")]
    #[allow(
        clippy::needless_update,
        reason = "fsl-replay may be built with its test-support counts while this crate is not"
    )]
    fn stats(&self) -> RunStats {
        #[cfg(feature = "test-support")]
        let (generated_model_initial_states, constructed_protocol_initial_states) =
            self.initial_counts.unwrap_or_else(|| self.initial_counts());
        RunStats {
            #[cfg(feature = "test-support")]
            generated_model_initial_states,
            #[cfg(feature = "test-support")]
            constructed_protocol_initial_states,
            product_states: widen(self.nodes.len()),
            product_edges: widen(self.edges),
            stutter_edges: widen(self.stutter_edges),
            automaton_states: widen(self.monitor.automaton().state_count()),
            depth: widen(self.nodes.iter().map(|node| node.depth).max().unwrap_or(0)),
            bound_limited: widen(self.bound_limited.len()),
            message_bound_limited: widen(self.message_bound_limited.len()),
            instance_limited: widen(self.instance_limited.len()),
            ..RunStats::default()
        }
    }

    /// The configurations and independently encoded capture values of each
    /// activation represented by one lane-set handle.
    #[implements("FR-338-AC-27")]
    fn captured_configurations(
        &self,
        handle: StateId,
        translation: &SafetyStates,
    ) -> Result<Vec<CapturedLane>, ModelCheckRefusal> {
        let Item::Clause { letters, .. } = self.item else {
            return Err(fault("only-a-clause-has-captured-configurations"));
        };
        let lanes = self
            .lanes
            .lanes(handle)
            .ok_or_else(|| fault("a-lane-handle-names-a-lane-set"))?;
        lanes
            .iter()
            .map(|lane| {
                let values = letters
                    .capture_vector_values(
                        &lane.values,
                        lane.bound.is_some_and(|bound| bound.removed),
                    )
                    .map_err(carried_atom_refusal)?;
                if values.len() != translation.capture_nodes().len() {
                    return Err(fault("read-capture-values-match-their-parameter-nodes"));
                }
                Ok(CapturedLane {
                    branches: self
                        .monitor
                        .configurations(lane.state, translation.max_key_bytes())
                        .map_err(ModelCheckRefusal::Translation)?,
                    captures: CaptureVector {
                        values: translation
                            .capture_nodes()
                            .iter()
                            .cloned()
                            .zip(values)
                            .collect(),
                        bound: lane.bound.map(|bound| CaptureBound {
                            instance: bound.instance,
                            removed: bound.removed,
                        }),
                    },
                })
            })
            .collect()
    }

    /// Whether every reached captured configuration has the currently
    /// supported obligation suffix encoding. Other forms stay uncertified.
    fn capture_certificate_supported(
        &self,
        instances: &[Instance],
    ) -> Result<bool, ModelCheckRefusal> {
        if instances.is_empty() {
            return Ok(false);
        }
        for node in &self.nodes {
            for (index, instance) in instances.iter().enumerate() {
                let Translation::Monitored(translation) = &instance.translation else {
                    return Ok(false);
                };
                let handle = *node
                    .monitor
                    .get(index)
                    .ok_or_else(|| fault("a-monitored-node-has-a-monitor-state"))?;
                if !capture_lanes_supported(&self.captured_configurations(handle, translation)?) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The closure certificate of a run that proved its item: for a TP-1
    /// clause or the deadlock-freedom item, every explored model state under
    /// each instance's carried root; for a bounded clause, every explored
    /// model state under the canonical bounded state it was read to; for a
    /// TP-3 clause, under the key of its monitor's viable configurations.
    /// Sorted by model state then key. With no instance translation (a clause
    /// of another shape) it is empty.
    #[implements("FR-338-AC-27")]
    fn certificate(
        &mut self,
        instances: &[Instance],
    ) -> Result<ClosureCertificate, ModelCheckRefusal> {
        if self.spill_memory_ceiling_bytes.is_some()
            && instances.len() == 1
            && !self.item.keys_by_lanes()
        {
            return self.certificate_spilled_single(instances);
        }
        if instances.is_empty() {
            return Ok(ClosureCertificate { states: Vec::new() });
        }
        let nodes = std::mem::take(&mut self.nodes);
        let mut canonical = std::mem::take(&mut self.canonical).into_iter();
        self.reconstructions.clear();
        self.reconstructions.shrink_to_fit();
        let mut states = Vec::with_capacity(nodes.len().saturating_mul(instances.len()));
        // A proved safety clause carries one automaton key for every model
        // state. Construct it on first use, then share its backing octets
        // across the closure rows for this translation.
        let mut carried_keys =
            vec![None::<fsl_eval::automaton::AutomatonStateKey>; instances.len()];
        for node in nodes {
            let canonical_states = canonical.next();
            // Exact spill reads a canonical model key from disk. Share that
            // Arc across all of this node's instance product states instead
            // of allocating the same key once per instance.
            let model_state = match &node.identity {
                NodeIdentity::Memory(bytes) => StateKey::from_canonical_bytes(bytes.clone()),
                NodeIdentity::Spilled { offset, len } => self
                    .state_keys
                    .as_ref()
                    .ok_or_else(|| fault("a-spilled-certificate-has-a-key-store"))?
                    .reference(*offset, *len)
                    .map_err(ModelCheckRefusal::SpillStorage)?,
            };
            for (instance_index, instance) in instances.iter().enumerate() {
                let automaton_state = match &instance.translation {
                    Translation::Safety(translation) => {
                        if let Some(key) = &carried_keys[instance_index] {
                            key.clone()
                        } else {
                            let key = translation.key(SafetyState::Carried)?;
                            carried_keys[instance_index] = Some(key.clone());
                            key
                        }
                    }
                    Translation::Monitored(translation) => {
                        let state = node
                            .monitor
                            .get(instance_index)
                            .ok_or_else(|| fault("a-monitored-node-has-a-monitor-state"))?;
                        if self.item.keys_by_lanes() {
                            let lanes = self.captured_configurations(*state, translation)?;
                            states.push(ProductStateRef {
                                model_state: model_state.clone(),
                                automaton_state: translation.key_lanes(&lanes)?,
                            });
                            continue;
                        }
                        let configurations = self
                            .monitor
                            .configurations(*state, translation.max_key_bytes())
                            .map_err(ModelCheckRefusal::Translation)?;
                        if configurations.is_empty() {
                            return Err(fault("a-proved-run-reaches-no-rejecting-state"));
                        }
                        translation.key(&configurations)?
                    }
                    // The producer refuses liveness clauses before instancing;
                    // only the closure checker builds this variant.
                    Translation::Liveness(_) => {
                        return Err(fault("a-producer-run-has-no-liveness-translation"));
                    }
                    Translation::Bounded(translation) => {
                        let canonical_states = canonical_states
                            .as_ref()
                            .ok_or_else(|| fault("a-bounded-node-has-a-canonical-state"))?;
                        let state = canonical_states
                            .get(instance_index)
                            .ok_or_else(|| fault("a-bounded-node-has-a-canonical-state"))?;
                        if state.is_rejecting() {
                            return Err(fault("a-proved-run-reaches-no-rejecting-state"));
                        }
                        translation.key(*state)?
                    }
                };
                states.push(ProductStateRef {
                    model_state: model_state.clone(),
                    automaton_state,
                });
            }
        }
        states.sort();
        states.dedup();
        Ok(ClosureCertificate { states })
    }

    /// Exact spill keeps canonical keys in its scratch key store. Once a clean
    /// run is complete, read them into the closure certificate in bounded
    /// batches while releasing node storage.
    #[implements("FR-126-AC-34")]
    fn certificate_spilled_single(
        &mut self,
        instances: &[Instance],
    ) -> Result<ClosureCertificate, ModelCheckRefusal> {
        let instance = instances
            .first()
            .ok_or_else(|| fault("a-spilled-certificate-has-an-instance"))?;
        if instances.len() != 1 {
            return Err(fault("a-spilled-single-certificate-has-one-instance"));
        }
        const BATCH: usize = 512;
        let mut states = Vec::with_capacity(self.nodes.len());
        match &instance.translation {
            Translation::Safety(translation) => {
                let key = translation.key(SafetyState::Carried)?;
                self.reconstructions.clear();
                self.reconstructions.shrink_to_fit();
                let ranges = std::mem::take(&mut self.nodes)
                    .into_iter()
                    .map(|node| match node.identity {
                        NodeIdentity::Spilled { offset, len } => Ok((offset, len)),
                        NodeIdentity::Memory(_) => {
                            Err(fault("an-exact-spill-node-has-a-stored-key-range"))
                        }
                    })
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
                for batch in ranges.chunks(BATCH) {
                    for &(offset, len) in batch {
                        let model_state = self
                            .state_keys
                            .as_ref()
                            .ok_or_else(|| fault("a-spilled-certificate-has-a-key-store"))?
                            .reference(offset, len)
                            .map_err(ModelCheckRefusal::SpillStorage)?;
                        states.push(ProductStateRef {
                            model_state,
                            automaton_state: key.clone(),
                        });
                    }
                }
            }
            Translation::Monitored(translation) => {
                while !self.nodes.is_empty() {
                    let batch_start = self.nodes.len().saturating_sub(BATCH);
                    while self.nodes.len() > batch_start {
                        let node = self.nodes.pop().expect("node remains in batch");
                        let state = node
                            .monitor
                            .first()
                            .copied()
                            .ok_or_else(|| fault("a-monitored-node-has-a-monitor-state"))?;
                        let configurations = self
                            .monitor
                            .configurations(state, translation.max_key_bytes())
                            .map_err(ModelCheckRefusal::Translation)?;
                        if configurations.is_empty() {
                            return Err(fault("a-proved-run-reaches-no-rejecting-state"));
                        }
                        states.push(ProductStateRef {
                            model_state: self.identity_key(&node.identity)?,
                            automaton_state: translation.key(&configurations)?,
                        });
                    }
                }
            }
            Translation::Liveness(_) => {
                return Err(fault("a-producer-run-has-no-liveness-translation"));
            }
            Translation::Bounded(translation) => {
                while !self.nodes.is_empty() {
                    let batch_start = self.nodes.len().saturating_sub(BATCH);
                    while self.nodes.len() > batch_start {
                        let node = self.nodes.pop().expect("node remains in batch");
                        let canonical = self
                            .canonical
                            .pop()
                            .ok_or_else(|| fault("a-bounded-node-has-a-canonical-state"))?;
                        let state = canonical
                            .first()
                            .ok_or_else(|| fault("a-bounded-node-has-a-canonical-state"))?;
                        if state.is_rejecting() {
                            return Err(fault("a-proved-run-reaches-no-rejecting-state"));
                        }
                        states.push(ProductStateRef {
                            model_state: self.identity_key(&node.identity)?,
                            automaton_state: translation.key(*state)?,
                        });
                    }
                }
            }
        }
        self.nodes.shrink_to_fit();
        self.canonical.shrink_to_fit();
        states.sort();
        states.dedup();
        Ok(ClosureCertificate { states })
    }

    fn poll(&self, ctx: &EvalContext<'_>) -> Result<(), Finish> {
        let cancel = ctx.bounds().cancel();
        if cancel.poll() {
            if let Some(source) = cancel.cause() {
                return Err(Finish::Stopped(cancelled_stop(source)));
            }
        }
        Ok(())
    }

    fn retained_capacity_stop(&self) -> Halt {
        Self::stopped(
            ModelCheckLimit::AnalysisRetainedBytes,
            self.resident.ceiling().unwrap_or(u64::MAX),
        )
        .into()
    }

    fn allocation_refusal(requested: u64) -> Halt {
        EncodingRefusal::Allocation {
            requested: usize::try_from(requested).unwrap_or(usize::MAX),
        }
        .into()
    }

    fn reserve_frontier_push(&mut self) -> Step<()> {
        match self.queue.reserve_memory_push(&self.resident) {
            Ok(true) => Ok(()),
            Ok(false) => Err(self.retained_capacity_stop()),
            Err(requested) => Err(Self::allocation_refusal(requested)),
        }
    }

    fn reserve_seen_insert(&mut self, key_len: usize) -> Step<()> {
        match self.known.reserve_memory_insert(key_len, &self.resident) {
            Ok(true) => Ok(()),
            Ok(false) => Err(self.retained_capacity_stop()),
            Err(requested) => Err(Self::allocation_refusal(requested)),
        }
    }

    fn stopped(limit: ModelCheckLimit, value: u64) -> Finish {
        Finish::Stopped(Box::new(limit.stop_record(value, None)))
    }

    /// The finish a stop record settles: an interruption, a named bound, or
    /// the route's own record of any other bound.
    fn stopped_by(record: Box<StopRecord>) -> Finish {
        Finish::Stopped(record)
    }

    /// The halt a kernel stop settles: the route's stop record for a bound or
    /// an interruption, else the refusal that carries the stop as it is.
    fn kernel_stop(stop: Stop, ctx: &EvalContext<'_>) -> Halt {
        match exec::record(ctx, stop) {
            Ok(record) => Self::stopped_by(record).into(),
            Err(stop) => stopped_refusal(stop).into(),
        }
    }

    fn automaton(error: AutomatonError) -> Halt {
        match error {
            AutomatonError::StateLimit { limit } => {
                Self::stopped(ModelCheckLimit::MaxAutomatonStates, limit).into()
            }
            AutomatonError::Cancelled(source) => Finish::Stopped(cancelled_stop(source)).into(),
            AutomatonError::AtomOutOfRange { .. }
            | AutomatonError::UnknownState { .. }
            | AutomatonError::NotSafetyAutomaton { .. }
            | AutomatonError::KeyEncodingLimit { .. }
            | AutomatonError::InvertedInterval { .. }
            | AutomatonError::PastOverFuture
            | AutomatonError::RepeatedPunctualInterval
            | AutomatonError::ClockLimit { .. }
            | AutomatonError::ProfileNotTranslated { .. }
            | AutomatonError::Invariant { .. } => fault("monitor-steps").into(),
        }
    }

    fn rejects(&self, state: StateId) -> Step<bool> {
        self.monitor.is_rejecting(state).map_err(Self::automaton)
    }

    #[implements("FR-621-AC-37")]
    fn capture_search_entry(&mut self) {
        if let Some(accounting) = self.accounting.as_deref_mut() {
            fsl_engine_kernel::analyze::accounting::update(accounting, |record| {
                record.set_limit("max_candidates", self.max_candidates)?;
                if let Some(bytes) = self.spill_memory_ceiling_bytes {
                    record.set_spill_memory_ceiling(bytes)?;
                }
                if let Some(options) = self.fingerprint {
                    record.add_fingerprint_key_inputs(
                        options.bits.get(),
                        &options.seed.bytes(),
                        0,
                    )?;
                }
                Ok(())
            });
        }
    }

    /// An unreduced run's outcome: explore, then settle what it found. Under
    /// the trivial group the path to a violation is already concrete, so no
    /// expansion runs that could stop.
    #[implements("FR-126-AC-33", "FR-126-AC-34", "FR-225-AC-4")]
    fn decide(
        &mut self,
        instances: &[Instance],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<S::TransitionId>, ModelCheckRefusal> {
        self.capture_search_entry();
        let outcome = self.decide_inner(instances, ctx);
        self.finish_search(outcome)
    }

    #[implements("FR-126-AC-35")]
    fn finish_search<T>(
        &mut self,
        outcome: Result<T, ModelCheckRefusal>,
    ) -> Result<T, ModelCheckRefusal> {
        let closed = self.cleanup_spill_storage();
        if !matches!(&outcome, Err(ModelCheckRefusal::SpillStorage(_))) {
            closed?;
        }
        outcome
    }

    #[implements("FR-126-AC-35")]
    fn cleanup_spill_storage(&mut self) -> Result<(), ModelCheckRefusal> {
        let mut first = self
            .queue
            .close()
            .and(self.known.close())
            .and(self.product_identity.close());
        if let Some(keys) = &self.state_keys {
            first = first.and(StateKeyStore::close(keys));
        }
        if let Some(scratch) = &mut self.scratch {
            first = first.and(scratch.remove());
        }
        first.map_err(ModelCheckRefusal::SpillStorage)
    }

    #[implements("FR-162-AC-6", "FR-162-AC-7")]
    fn decide_inner(
        &mut self,
        instances: &[Instance],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<S::TransitionId>, ModelCheckRefusal> {
        let explored = self.explore(ctx);
        if explored.is_ok() {
            if self.reachability_is_exhaustive() {
                if let Some(shape) = self.deferred_local_shape()? {
                    return Ok(ModelCheckOutcome::Memory {
                        cause: MemoryCause::WeakAccessShape(Box::new(shape)),
                        stats: self.stats(),
                    });
                }
            }
            if !self.has_unresolved_local_access() {
                if let Some((_, violation)) = self.first_bad.take() {
                    return self.refutation(*violation, ctx);
                }
            }
        }
        match explored {
            // FR-158: a boundary state of the state constraint settles before
            // any bound (ADR-021 RV-4), then ADR-025 MB-4: a bound-limited
            // state settles first.
            Ok(()) => Ok(if self.constraint.is_some() && self.boundary > 0 {
                ModelCheckOutcome::Reduction {
                    cause: ReductionCause::ConstraintReached {
                        boundary_states: widen(self.boundary),
                    },
                    stats: self.stats(),
                }
            } else if let (Some(bound), true) = (
                self.message_bound,
                self.memory_bound
                    .is_none_or(|memory| memory.member != MemoryBoundMember::MaxMessages)
                    && !self.message_bound_limited.is_empty(),
            ) {
                ModelCheckOutcome::Memory {
                    cause: MemoryCause::ChannelBoundReached {
                        bound,
                        states: widen(self.message_bound_limited.len()),
                    },
                    stats: self.stats(),
                }
            } else if let (Some(bound), true) = (self.memory_bound, !self.bound_limited.is_empty())
            {
                ModelCheckOutcome::Memory {
                    cause: MemoryCause::BoundReached {
                        bound,
                        states: widen(self.bound_limited.len()),
                    },
                    stats: self.stats(),
                }
            } else if let (Some(bound), true) =
                (self.message_bound, !self.message_bound_limited.is_empty())
            {
                ModelCheckOutcome::Memory {
                    cause: MemoryCause::ChannelBoundReached {
                        bound,
                        states: widen(self.message_bound_limited.len()),
                    },
                    stats: self.stats(),
                }
            } else if let (Some(bound), true) =
                (self.instance_bound, !self.instance_limited.is_empty())
            {
                // ADR-027 AE-4: an instance-limited state settles before
                // the horizon, after a bound-limited one.
                ModelCheckOutcome::Undecided {
                    cause: UndecidedCause::InstanceBoundReached {
                        bound,
                        states: widen(self.instance_limited.len()),
                    },
                    stats: self.stats(),
                }
            } else if self.horizon_cut {
                ModelCheckOutcome::BoundReached {
                    depth: widen(self.max_depth.unwrap_or(0)),
                    stats: self.stats(),
                }
            } else if let Some(outcome) = self.zero_progress_outcome(ctx)? {
                outcome
            } else if let Some(options) = self.fingerprint {
                ModelCheckOutcome::FingerprintComplete {
                    fingerprint_bits: options.bits.get(),
                    fingerprint_seed: options.seed.bytes(),
                    fingerprint_key_inputs: self.fingerprint_key_inputs,
                    stats: self.stats(),
                }
            } else if self.reduction_applied {
                ModelCheckOutcome::HoldsReduced {
                    reductions: vec![AppliedReduction::PartialOrder {
                        proviso: Proviso::BreadthFirstRevisit,
                    }],
                    stats: self.stats(),
                }
            } else if !self.evidence.is_checked() {
                ModelCheckOutcome::HoldsUnchecked {
                    stats: self.stats(),
                }
            } else if !self.independent_evidence {
                ModelCheckOutcome::HoldsReduced {
                    reductions: Vec::new(),
                    stats: self.stats(),
                }
            } else if self.item.keys_by_lanes() && !self.capture_certificate_supported(instances)? {
                // An activation whose past/window or bounded form is outside
                // the suffix algebra retains its exhaustive verdict without
                // claiming a closure certificate.
                ModelCheckOutcome::HoldsReduced {
                    reductions: Vec::new(),
                    stats: self.stats(),
                }
            } else {
                let stats = self.stats();
                #[cfg(feature = "engine-probe")]
                let probe = self.probe;
                let certificate = {
                    #[cfg(feature = "engine-probe")]
                    if let Some(probe) = probe {
                        #[cfg(feature = "handoff-allocation")]
                        let (certificate, peak) = {
                            let (certificate, peak) =
                                super::probe::measure_handoff(|| self.certificate(instances));
                            (certificate, Some(peak))
                        };
                        #[cfg(not(feature = "handoff-allocation"))]
                        let (certificate, peak) = (self.certificate(instances), None);
                        let certificate = certificate?;
                        probe.safety_certificate_handoff(peak, certificate.states.capacity());
                        certificate
                    } else {
                        self.certificate(instances)?
                    }
                    #[cfg(not(feature = "engine-probe"))]
                    self.certificate(instances)?
                };
                ModelCheckOutcome::Holds {
                    certificate: ProofCertificate::Closure(certificate),
                    stats,
                }
            }),
            Err(Halt::Refusal(refusal)) => Err(refusal),
            // A refutation the search found within its budget wins over an
            // undecided successor, a bound or a limit that ended the search
            // after it; only a cancellation overrides it (ADR-023 HV-8).
            Err(Halt::Finish(ref finish))
                if finish.yields_to_refutation()
                    && self.first_bad.is_some()
                    && !self.has_unresolved_local_access() =>
            {
                let Some((_, violation)) = self.first_bad.take() else {
                    return Err(fault("a-found-refutation-is-held"));
                };
                self.refutation(*violation, ctx)
            }
            Err(Halt::Finish(Finish::Undecided(cause))) => Ok(ModelCheckOutcome::Undecided {
                cause,
                stats: self.stats(),
            }),
            Err(Halt::Finish(Finish::Incomplete(cause))) => Ok(ModelCheckOutcome::Incomplete {
                cause,
                stats: self.stats(),
            }),
            Err(Halt::Finish(Finish::Stopped(stop))) => Ok(ModelCheckOutcome::Stopped {
                stop: *stop,
                stats: self.stats(),
            }),
            Err(Halt::Finish(Finish::Memory(cause))) => Ok(ModelCheckOutcome::Memory {
                cause,
                stats: self.stats(),
            }),
            Err(Halt::Finish(Finish::Violated(violation))) => self.refutation(*violation, ctx),
        }
    }

    /// The outcome of a refutation the run found: its counterexample, or the
    /// stop its concretisation ends in.
    #[implements("FR-126-AC-27", "FR-126-AC-28")]
    fn refutation(
        &self,
        violation: Violation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelCheckOutcome<S::TransitionId>, ModelCheckRefusal> {
        let Violation { kind, at, binding } = violation;
        let counterexample = match self.counterexample(kind, at, binding, ctx) {
            Ok(counterexample) => counterexample,
            Err(Halt::Refusal(refusal)) => return Err(refusal),
            Err(Halt::Finish(Finish::Stopped(stop))) => {
                return Ok(ModelCheckOutcome::Stopped {
                    stop: *stop,
                    stats: self.stats(),
                });
            }
            Err(Halt::Finish(_)) => return Err(fault("a-concretisation-stops-or-refuses")),
        };
        Ok(ModelCheckOutcome::Violated {
            counterexample: Box::new(counterexample),
            stats: self.stats(),
        })
    }

    /// Count initial attempts before canonical coalescing, then seed the FIFO.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
    fn seed_frontier(&mut self, ctx: &mut EvalContext<'_>) -> Step<()> {
        if let Some(ceiling) = self.spill_memory_ceiling_bytes {
            if Resident::minimum()
                .checked_add(product::WORKSPACE)
                .is_none_or(|needed| needed > ceiling)
            {
                return Err(Self::stopped(ModelCheckLimit::SpillMemoryBytes, ceiling).into());
            }
        }
        self.poll(ctx)?;
        let start = self.exploration_start_state()?;
        // Equal keys coalesce into the first initial state that has the key;
        // the budget refuses before the remaining states are constructed.
        let mut capture = self.accounting.take();
        let mut attempts = self.fingerprint_key_inputs;
        let distinct = std::cell::Cell::new(0);
        let max_states = self.limits.limits.max_states;
        let key = |_: usize, state: S::State, ctx: &mut EvalContext<'_>| {
            let (state, permutation) = self.canonical(state, ctx)?;
            let key = self
                .system
                .visited_state_key(&state, self.limits.identity, ctx)?;
            if let Some(options) = self.fingerprint {
                Self::count_attempt(options, &mut attempts, capture.as_deref_mut())?;
                #[cfg(feature = "engine-probe")]
                if let Some(probe) = self.probe {
                    probe.fingerprint_key_input();
                }
            }
            Ok::<_, Halt>((key, (state, permutation)))
        };
        let initial = if let Some(ceiling) = self.spill_memory_ceiling_bytes {
            let next = self.system.bounded_initials(
                max_states,
                &self.group,
                self.limits.identity,
                &distinct,
                |(state, _): &(S::State, Permutation)| state,
            );
            admit_bounded_initial(
                max_states,
                ceiling,
                next,
                key,
                |index, first| {
                    if index == first {
                        distinct.set(distinct.get() + 1);
                    }
                },
                ctx,
            )
        } else {
            let mut stream = self.system.initial_for_check_with_identity(
                max_states,
                &self.group,
                self.limits.identity,
            );
            admit_initial(
                |ctx: &mut EvalContext<'_>| stream.next_with(ctx),
                max_states,
                None,
                key,
                |_, _| {},
                ctx,
            )
        };
        // Include even the root that crossed the limit, before any recovery
        // calls the initial iterator again to rebuild an expanded node.
        #[cfg(feature = "test-support")]
        {
            self.initial_counts = Some(self.initial_counts());
        }
        self.accounting = capture;
        self.fingerprint_key_inputs = attempts;
        let initial = initial.map_err(|refused| match refused {
            Refused::OverBudget | Refused::Construction(InitialStateRefusal::OverBudget(_)) => {
                Self::stopped(
                    ModelCheckLimit::MaxStates,
                    widen(self.limits.limits.max_states),
                )
                .into()
            }
            Refused::Construction(InitialStateRefusal::Construction(refusal)) => {
                ModelCheckRefusal::Protocol(refusal).into()
            }
            Refused::Construction(InitialStateRefusal::Encoding(refusal)) => refusal.into(),
            Refused::Construction(InitialStateRefusal::Expansion(stop)) => {
                self.expansion_stop(stop, ctx)
            }
            Refused::Keying(halt) => halt,
            Refused::SpillLimit(bytes) => {
                Self::stopped(ModelCheckLimit::SpillMemoryBytes, bytes).into()
            }
            Refused::Storage(error) => ModelCheckRefusal::SpillStorage(error).into(),
        })?;
        let before = vec![start; self.item.instance_count()];
        for (index, (state, permutation)) in initial {
            if self.first_bad.is_some() && !self.has_unresolved_local_access() {
                break;
            }
            let key = product::Original(self.system.visited_state_key(
                &state,
                self.limits.identity,
                ctx,
            )?);
            let node = Node {
                state: Some(Box::new(state)),
                identity: NodeIdentity::Memory(Vec::new()),
                depth: 0,
                distance: 0,
                parent: None,
                initial_index: index,
                monitor: SmallVec::new(),
                permutation,
                boundary: false,
            };
            self.create(key, node, &before, None, ctx)?;
        }
        Ok(())
    }

    /// The breadth-first first phase.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
    fn explore(&mut self, ctx: &mut EvalContext<'_>) -> Step<()> {
        self.seed_frontier(ctx)?;
        self.pack_frontier_pair();
        drive_fifo(|| {
            if self.queue.is_empty() {
                return Ok(false);
            }
            let (one, many);
            let batch_positions: &[usize] =
                if self.native_expander.is_some() || self.spill_memory_ceiling_bytes.is_some() {
                    one = [Frontier::peek_at(&self.queue, 0)
                        .map_err(ModelCheckRefusal::SpillStorage)?
                        .ok_or_else(|| fault("a-nonempty-frontier-has-a-head"))?];
                    &one
                } else {
                    many = self
                        .queue
                        .peek_front(self.workers.max(1))
                        .map_err(ModelCheckRefusal::SpillStorage)?;
                    &many
                };
            let mut expanded_batch = if self.native_expander.is_some() {
                None
            } else {
                Some(self.expand_batch(batch_positions, ctx)?.into_iter())
            };
            for &expected in batch_positions {
                let (at, state, expanded) = match &mut expanded_batch {
                    Some(batch) => {
                        let (position, state, expansion) = batch
                            .next()
                            .ok_or_else(|| fault("every-queued-expansion-has-a-result"))?;
                        (position, state, Some(expansion))
                    }
                    None => (expected, self.state_at(expected, ctx)?, None),
                };
                let queued = self
                    .queue
                    .pop_front()
                    .map_err(ModelCheckRefusal::SpillStorage)?;
                if at != expected || queued != Some(at) {
                    return Err(fault("worker-results-preserve-breadth-first-order").into());
                }
                if self.spill_memory_ceiling_bytes.is_none() || self.nodes[at].parent.is_some() {
                    self.nodes[at].state = None;
                    if let Some(packing) = &mut self.packing {
                        packing.release(at);
                    }
                }
                if self.spill_memory_ceiling_bytes.is_some()
                    && !self.nodes[at]
                        .depth
                        .is_multiple_of(EXACT_SPILL_RECONSTRUCTION_DEPTH)
                {
                    // Keep sparse exact-spill checkpoints after expansion so
                    // descendants can restore from the nearest ancestor;
                    // other nodes retain only their on-disk identity and
                    // parent link.
                    self.reconstructions[at] = None;
                }
                self.poll(ctx)?;
                if self.first_bad.as_ref().is_some_and(|(bad, _)| *bad == at)
                    && !self.has_unresolved_local_access()
                {
                    if let Some((_, violation)) = self.first_bad.take() {
                        return Err(Finish::Violated(violation).into());
                    }
                }
                if let Some(violation) = self.system.loop_proof_violation(&state) {
                    let target = match self.item {
                        Item::LoopInvariant { repeat } => (repeat, LoopProofObligation::Invariant),
                        Item::LoopTermination { repeat } => {
                            (repeat, LoopProofObligation::Termination)
                        }
                        _ => return Err(fault("loop-proof-failure-has-loop-proof-item").into()),
                    };
                    if *target.0 != violation.repeat {
                        return Err(fault("loop-proof-failure-names-requested-repeat").into());
                    }
                    use fsl_eval::simulation::protocol::ProtocolLoopProofFailure as Failure;
                    let failure = match &violation.failure {
                        Failure::InvariantFalse => LoopProofFailure::InvariantFalse,
                        Failure::Undefined => LoopProofFailure::Undefined,
                        Failure::VariantDidNotDecrease => LoopProofFailure::VariantDidNotDecrease,
                        Failure::VariantBelowFloor => LoopProofFailure::VariantBelowFloor,
                        Failure::FamilyIncomplete(cause) => {
                            return Err(Finish::Incomplete(
                                IncompleteCause::SharedFamilySemanticIncomplete(
                                    std::sync::Arc::clone(cause),
                                ),
                            )
                            .into());
                        }
                        Failure::EvaluationRefused => {
                            return Err(fault("a-checked-loop-proof-body-does-not-refuse").into());
                        }
                    };
                    return Err(Finish::violated(
                        CounterexampleKind::LoopProof(LoopProofCounterexample {
                            repeat: violation.repeat.index(),
                            obligation: target.1,
                            failure,
                        }),
                        at,
                        None,
                    )
                    .into());
                }
                // FR-158: a boundary state is never expanded, stutter-extended
                // or classified as a deadlock.
                if self.nodes[at].boundary {
                    continue;
                }
                let (expansion, cut) = if let Some(expand) = self.native_expander {
                    let expansion =
                        expand(self.system, &state, ctx).map_err(|error| match error {
                            NativeExpansionError::Semantic(stop) => {
                                self.expansion_stop(stop.failure, ctx)
                            }
                            NativeExpansionError::Provider(stop) => {
                                ModelCheckRefusal::NativeProvider(stop).into()
                            }
                        })?;
                    (expansion, Cut::default())
                } else {
                    match expanded.ok_or_else(|| fault("every-queued-expansion-has-a-result"))? {
                        Ok(expanded) => expanded,
                        Err(stop) => return Err(self.key_expansion_stop(stop, ctx)),
                    }
                };
                self.record_weak_access_classification(&expansion.findings)?;
                self.contracts(at, &expansion.findings, ctx)?;
                if cut.memory {
                    self.bound_limited.insert(self.node_identity(at)?);
                    // ADR-025 MB-3: a state whose only enabled steps are cut
                    // stores is a boundary state: never stutter-extended and
                    // never a deadlock.
                    if expansion.successors.is_empty() {
                        continue;
                    }
                }
                if cut.messages {
                    self.message_bound_limited.insert(self.node_identity(at)?);
                    if expansion.successors.is_empty() {
                        continue;
                    }
                }
                // ADR-027 AE-4: an instance-limited state is never terminal. With
                // no expanded successor it is a boundary state, as MB-3's is:
                // never closed, stutter-extended or a deadlock.
                if cut.instances {
                    self.instance_limited.insert(self.node_identity(at)?);
                    if expansion.successors.is_empty() {
                        continue;
                    }
                }
                if matches!(self.item, Item::Deadlock) {
                    let after = self.deadlock_letter(at, &state, &expansion, cut, ctx)?;
                    self.nodes[at].monitor = std::iter::once(after).collect();
                }
                if self.chooser.is_none()
                    && matches!(
                        self.item,
                        Item::Clause {
                            uncounted: Some(_),
                            ..
                        }
                    )
                {
                    let enabled = expansion
                        .successors
                        .iter()
                        .map(|(transition, _)| transition.clone())
                        .collect();
                    self.enabled.insert(at, enabled);
                }
                let terminal = expansion.successors.is_empty();
                if terminal {
                    self.close(at)?;
                }
                if self.first_bad.is_some() && !self.has_unresolved_local_access() {
                    continue;
                }
                let mut steps = Vec::with_capacity(expansion.successors.len());
                // This occurrence is only the existing materialized success
                // order. The packed consumer will instead use the producer's
                // NativeCandidateId ordinal, which also accounts for rejects.
                for (occurrence, (transition, state)) in
                    expansion.successors.into_iter().enumerate()
                {
                    let order = self
                        .system
                        .encoded_transition_key(&transition, self.limits.identity)?;
                    let (state, permutation) = self.canonical(state, ctx)?;
                    let key = product::Original(self.system.visited_state_key(
                        &state,
                        self.limits.identity,
                        ctx,
                    )?);
                    steps.push((
                        order,
                        key,
                        Some(transition),
                        state,
                        permutation,
                        u128::try_from(occurrence)
                            .expect("candidate occurrence fits the specified u128 ordinal"),
                    ));
                }
                steps.sort_by(|left, right| {
                    compare_materialized_successor_order(
                        &left.0, &left.1, left.5, &right.0, &right.1, right.5,
                    )
                });
                if terminal && self.stutters() {
                    let key = product::Original(self.system.visited_state_key(
                        &state,
                        self.limits.identity,
                        ctx,
                    )?);
                    steps.push((
                        Vec::new(),
                        key,
                        None,
                        state.clone(),
                        Permutation::identity(),
                        u128::MAX,
                    ));
                }
                let depth = self.nodes[at].depth;
                let before = self.nodes[at].monitor.clone();
                if self.max_depth.is_some_and(|horizon| depth >= horizon) {
                    // A terminal stutter that coalesces with an explored product
                    // state leaves nothing unexplored.
                    let unexplored = match steps.pop() {
                        Some((_, key, None, state, permutation, _)) => {
                            let node = Node {
                                state: Some(Box::new(state)),
                                identity: NodeIdentity::Memory(Vec::new()),
                                depth: depth.saturating_add(1),
                                distance: self.distance_after(at, None),
                                parent: Some((at, ParentStep::Stutter)),
                                initial_index: self.nodes[at].initial_index,
                                monitor: SmallVec::new(),
                                permutation,
                                boundary: false,
                            };
                            let (after, canonical, bad) = self.advance(&node, &before, ctx)?;
                            self.count_candidate()?;
                            let product = self.product(&key, &after, node.distance, &canonical);
                            let known = self.lookup_product(product)?;
                            bad.is_some() || known.is_none()
                        }
                        Some(_) => true,
                        None => false,
                    };
                    self.horizon_cut |= unexplored;
                    continue;
                }
                let mut reads = self
                    .ample(at, &state, &before, &mut steps, ctx)?
                    .into_iter();
                for (order, key, transition, state, permutation, _occurrence) in steps {
                    #[cfg(feature = "test-support")]
                    fsl_eval::simulation::model::record_product_charge(
                        fsl_eval::simulation::model::ProductRouteCharge::Transition(self.edges),
                    );
                    if self.edges >= self.limits.limits.max_transitions {
                        return Err(Self::stopped(
                            ModelCheckLimit::MaxTransitions,
                            widen(self.limits.limits.max_transitions),
                        )
                        .into());
                    }
                    self.edges += 1;
                    if transition.is_none() {
                        self.stutter_edges += 1;
                    }
                    let node = Node {
                        state: Some(Box::new(state)),
                        identity: NodeIdentity::Memory(Vec::new()),
                        depth: depth.saturating_add(1),
                        distance: self.distance_after(at, transition.as_ref()),
                        parent: Some((at, transition.into())),
                        initial_index: self.nodes[at].initial_index,
                        monitor: SmallVec::new(),
                        permutation,
                        boundary: false,
                    };
                    self.create(key, node, &before, reads.next().flatten(), ctx)?;
                    if self.first_bad.is_some() && !self.has_unresolved_local_access() {
                        break;
                    }
                }
            }
            self.pack_frontier_pair();
            Ok(true)
        })?;
        Ok(())
    }

    fn packed_frontier_state(&self, index: usize) -> Option<S::State> {
        self.packing.as_ref()?.clone_state(self.system, index)
    }

    /// The second FIFO node remains live when the first is borrowed. Only
    /// ordinary resident checked-model runs install this operation table.
    #[implements("FR-101-AC-22")]
    fn pack_frontier_pair(&mut self) {
        let Some(packing) = &mut self.packing else {
            return;
        };
        if packing.slot.get_mut().is_some() {
            return;
        }
        let Some(at) = Frontier::peek_at(&self.queue, 0).ok().flatten() else {
            return;
        };
        let Some(donor_at) = Frontier::peek_at(&self.queue, 1).ok().flatten() else {
            return;
        };
        let Ok([borrower, donor]) = self.nodes.get_disjoint_mut([at, donor_at]) else {
            return;
        };
        let (Some(state), Some(donor_state)) = (&mut borrower.state, &donor.state) else {
            return;
        };
        let Some(directory) = (packing.retain)(self.system, state, donor_state, packing.bytes)
        else {
            return;
        };
        // Both boxes are the original allocations and there is no fallible
        // work after releasing the borrower's native directory.
        *packing.slot.get_mut() = Some(PackedFrontierPair {
            borrower: Some(PackedFrontierNode {
                at,
                state: borrower
                    .state
                    .take()
                    .expect("the packed frontier state is present"),
                directory,
            }),
            donor_at,
            donor: donor
                .state
                .take()
                .expect("the donor frontier state is present"),
        });
    }

    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
    fn exploration_start_state(&mut self) -> Step<StateId> {
        if self.item.keys_by_lanes() {
            self.no_lanes()
        } else {
            self.monitor.initial().map_err(Self::automaton)
        }
    }

    /// FR-156: keep of `steps`, the canonical successors of node `at`, those
    /// through its ample set. A step through the terminal stutter edge or a
    /// state with a single enabled transition is kept; so is every step when
    /// no candidate satisfies C2 and C3.
    ///
    /// Judging C3 reads each successor's letter, so the readings come back,
    /// one per kept step, for `create` to use instead of reading the letter
    /// again; they are all `None` when nothing was judged.
    #[implements("FR-162-AC-6", "FR-162-AC-7", "FR-162-AC-8", "FR-162-AC-9")]
    fn ample(
        &mut self,
        at: usize,
        state: &S::State,
        before: &[StateId],
        steps: &mut Vec<Successor<S>>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<Vec<Option<Reading>>> {
        // A reading holds a counterexample kind, which is not `Clone`.
        let unread = |count: usize| -> Vec<Option<Reading>> {
            std::iter::repeat_with(|| None).take(count).collect()
        };
        let Some(chooser) = self.chooser else {
            return Ok(unread(steps.len()));
        };
        let mut enabled: Vec<S::TransitionId> = Vec::new();
        for transition in steps.iter().filter_map(|step| step.2.as_ref()) {
            if !enabled.contains(transition) {
                enabled.push(transition.clone());
            }
        }
        if enabled.len() <= 1 {
            return Ok(unread(steps.len()));
        }
        // C3 on product states (POR-8): a step is fresh when its product
        // state is bad, which is always created, or not yet discovered.
        let depth = self.nodes[at].depth;
        let mut fresh: Vec<bool> = Vec::with_capacity(steps.len());
        let mut readings: Vec<Reading> = Vec::with_capacity(steps.len());
        for (_, key, transition, state, permutation, _) in steps.iter() {
            self.count_candidate()?;
            let node = Node {
                state: Some(Box::new(state.clone())),
                // C3 reads each candidate's letter before selection. Give
                // that temporary node its actual state identity so atom
                // readings from one candidate cannot be reused for another.
                identity: NodeIdentity::Memory(if self.spill_memory_ceiling_bytes.is_some() {
                    Vec::new() // bounded atom readings bypass the state-key cache
                } else {
                    self.state_identity(key)
                }),
                depth: depth.saturating_add(1),
                distance: self.distance_after(at, transition.as_ref()),
                parent: Some((at, transition.clone().into())),
                initial_index: self.nodes[at].initial_index,
                monitor: SmallVec::new(),
                permutation: permutation.clone(),
                boundary: false,
            };
            let (after, canonical, bad) = self.advance(&node, before, ctx)?;
            let product = self.product(key, &after, node.distance, &canonical);
            let known = self.lookup_product(product)?;
            fresh.push(bad.is_some() || known.is_none());
            readings.push((after, canonical, bad));
        }
        let reaches_known = |transition: &S::TransitionId| {
            steps
                .iter()
                .zip(&fresh)
                .any(|(step, fresh)| step.2.as_ref() == Some(transition) && !fresh)
        };
        let chosen = chooser
            .choose(
                state,
                &enabled,
                &|transition| !reaches_known(transition),
                ctx,
            )
            .map_err(|stop| self.expansion_stop(stop, ctx))?;
        self.reduction_applied |= chosen.len() < enabled.len();
        let kept: Vec<bool> = steps
            .iter()
            .map(|step| {
                step.2
                    .as_ref()
                    .is_none_or(|transition| chosen.contains(transition))
            })
            .collect();
        let mut kept_flags = kept.iter();
        steps.retain(|_| *kept_flags.next().unwrap_or(&true));
        Ok(readings
            .into_iter()
            .zip(kept)
            .filter_map(|(reading, kept)| kept.then_some(Some(reading)))
            .collect())
    }

    /// `state`'s canonical form under the run's group and the permutation
    /// that maps `state` to it (FR-152); `state` itself and the identity
    /// under the trivial group.
    fn canonical(&self, state: S::State, ctx: &EvalContext<'_>) -> Step<(S::State, Permutation)> {
        if self.group.is_trivial() {
            return Ok((state, Permutation::identity()));
        }
        self.reducer
            .ok_or_else(|| fault("a-reduced-run-has-a-reducer"))?
            .canonicalise(&state, &self.group, self.limits.identity, ctx)
            .map_err(|error| self.key_expansion_stop(error, ctx))
    }

    /// Whether a terminal state takes the terminal stutter edge: a TP-1 or
    /// TP-3 clause under infinite-trace semantics (FR-125). The
    /// deadlock-freedom item's letter at a terminal state is decided by its
    /// classification alone, so a stutter adds nothing to it.
    fn stutters(&self) -> bool {
        matches!(self.item, Item::Clause { bounded: false, .. })
    }

    /// The counted distance of the node reached from node `at` by
    /// `transition`, `None` for the terminal stutter step, which counts
    /// (ADR-027 PB-3).
    fn distance_after(&self, at: usize, transition: Option<&S::TransitionId>) -> usize {
        let counted = transition.is_none_or(|transition| self.system.counts_step(transition));
        self.nodes[at].distance.saturating_add(usize::from(counted))
    }

    /// Record the edge into `node`, which is product node `target`, when its
    /// step does not count and the claim reads that distinction.
    fn uncounted_edge(
        &self,
        node: &Node<S::State, S::TransitionId>,
    ) -> Option<(usize, S::TransitionId)> {
        if !matches!(
            self.item,
            Item::Clause {
                uncounted: Some(_),
                ..
            }
        ) {
            return None;
        }
        match &node.parent {
            Some((parent, ParentStep::Stored(transition)))
                if !self.system.counts_step(transition) =>
            {
                Some((*parent, transition.clone()))
            }
            _ => None,
        }
    }

    /// The outcome that replaces `Holds` when a fair cycle of steps that do
    /// not count keeps an interval eventuality open (ADR-027 PB-3, FR-338
    /// "Protocol non-progress acceptance"), or when the search is cancelled.
    fn zero_progress_outcome(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<ModelCheckOutcome<S::TransitionId>>, ModelCheckRefusal> {
        Ok(match self.zero_progress(ctx) {
            Ok(outcome) => outcome,
            Err(Halt::Refusal(refusal)) => return Err(refusal),
            Err(Halt::Finish(Finish::Stopped(stop))) => Some(ModelCheckOutcome::Stopped {
                stop: *stop,
                stats: self.stats(),
            }),
            Err(Halt::Finish(_)) => return Err(fault("a-zero-progress-search-stops-or-finds")),
        })
    }

    /// The lasso of the first fair cycle of steps that do not count among
    /// the product states that owe an interval eventuality, for the first
    /// instance that has one. An uncounted step neither ages the debt nor,
    /// being on a cycle, discharges it for good, so the behaviour that takes
    /// the cycle forever never meets the interval; it is a counterexample when
    /// the scheduler constraints and the claim's own admit it, each read over
    /// the complete subject at every state of the cycle (FR-212).
    fn zero_progress(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Step<Option<ModelCheckOutcome<S::TransitionId>>> {
        let Item::Clause {
            uncounted: Some(_),
            bindings,
            ..
        } = self.item
        else {
            return Ok(None);
        };
        if self.uncounted_edges.is_empty() {
            return Ok(None);
        }
        for instance in 0..bindings.len() {
            let owing = self.owing(instance)?;
            let owes = |node: &usize| owing.get(*node).copied().unwrap_or(false);
            let edges: Vec<&(usize, usize, S::TransitionId)> = self
                .uncounted_edges
                .iter()
                .filter(|(from, to, _)| owes(from) && owes(to))
                .collect();
            let mut touched: Vec<usize> = edges
                .iter()
                .flat_map(|(from, to, _)| [*from, *to])
                .collect();
            touched.sort_unstable();
            touched.dedup();
            let mut graph = ZeroProgress::<S>::new();
            let mut vertex_of = BTreeMap::new();
            for node in &touched {
                self.poll(ctx)?;
                let state = self.state_at(*node, ctx)?;
                let reexpanded;
                let enabled: Vec<&S::TransitionId> = match self.enabled.get(node) {
                    Some(enabled) => enabled.iter().collect(),
                    None => {
                        reexpanded = self
                            .system
                            .successors_bounded_with_identity(&state, self.limits.identity, ctx)
                            .map_err(|error| self.key_expansion_stop(error, ctx))?
                            .0;
                        reexpanded
                            .successors
                            .iter()
                            .map(|(transition, _)| transition)
                            .collect()
                    }
                };
                vertex_of.insert(*node, graph.vertex(self.system, enabled)?);
            }
            for (from, to, transition) in &edges {
                let (Some(from), Some(to)) = (vertex_of.get(from), vertex_of.get(to)) else {
                    return Err(fault("an-edge-joins-two-vertices").into());
                };
                graph.edge(self.system, *from, *to, transition)?;
            }
            let found = graph
                .fair_loop(
                    self.system,
                    self.item.fairness(),
                    self.item.protocol_fairness(),
                    ctx,
                )
                .map_err(|error| Self::progress_stop(error, ctx))?;
            let Some(found) = found else {
                continue;
            };
            let counterexample = self.zero_progress_lasso(instance, &touched, found, ctx)?;
            return Ok(Some(ModelCheckOutcome::Violated {
                counterexample: Box::new(counterexample),
                stats: self.stats(),
            }));
        }
        Ok(None)
    }

    /// Whether each node's instance `instance` monitor state owes an
    /// interval eventuality.
    fn owing(&self, instance: usize) -> Step<Vec<bool>> {
        let mut owing = vec![false; self.nodes.len()];
        for (index, node) in self.nodes.iter().enumerate() {
            let Some(state) = node.monitor.get(instance) else {
                continue;
            };
            if self.item.keys_by_lanes() {
                if let Some(slot) = owing.get_mut(index) {
                    *slot = self.lanes_owe(*state)?;
                }
                continue;
            }
            let members = self
                .monitor
                .members(*state)
                .ok_or_else(|| fault("a-node-has-a-monitor-state"))?;
            if let Some(slot) = owing.get_mut(index) {
                *slot = members
                    .iter()
                    .any(|member| self.monitor.automaton().owes_eventuality(*member));
            }
        }
        Ok(owing)
    }

    /// The halt of a failed search for a fair cycle.
    fn progress_stop(error: ZeroProgressError, ctx: &EvalContext<'_>) -> Halt {
        match error {
            ZeroProgressError::Encoding(refusal) => refusal.into(),
            ZeroProgressError::Fairness(error) => ModelCheckRefusal::from(error).into(),
            ZeroProgressError::Cancelled => match ctx.bounds().cancel().cause() {
                Some(source) => Finish::Stopped(cancelled_stop(source)).into(),
                None => fault("a-cancelled-run-has-a-cause").into(),
            },
            ZeroProgressError::Graph => fault("the-zero-progress-graph-is-built-from-nodes").into(),
        }
    }

    /// The counterexample whose stem is the breadth-first tree path to the
    /// first node of the fair component `found` and whose loop is CX-5's
    /// greedy walk inside it. `touched` numbers the component's nodes by
    /// vertex.
    fn zero_progress_lasso(
        &self,
        instance: usize,
        touched: &[usize],
        found: FairLoop<S::TransitionId>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<TemporalCounterexample<S::TransitionId>> {
        let FairLoop {
            graph,
            constraints,
            component,
            removed,
            entry,
            transitions,
        } = found;
        let model = FairModel { graph, constraints };
        let walk = model.greedy_loop(&component, &removed, entry)?;
        let node_of = |vertex: Vertex| {
            touched
                .get(vertex.index())
                .copied()
                .ok_or_else(|| fault("a-vertex-is-a-node"))
        };
        let (initial_state, mut lift) = self.lift_path(node_of(entry)?, ctx)?;
        let entry_position = lift.len();
        let entry_key = lift
            .loop_key(ctx)
            .map_err(|stop| self.lift_stop(stop, ctx))?;
        for (_, edge) in &walk {
            let EdgeLabel::Transition(identity) = edge.label else {
                return Err(fault("a-zero-progress-edge-is-a-transition").into());
            };
            let transition = usize::try_from(identity.value())
                .ok()
                .and_then(|number| transitions.get(number))
                .ok_or_else(|| fault("an-edge-names-a-transition"))?;
            let target_state = self.state_at(node_of(edge.target)?, ctx)?;
            lift.edge(transition, &target_state, &Permutation::identity(), ctx)
                .map_err(|stop| self.lift_stop(stop, ctx))?;
        }
        if lift
            .loop_key(ctx)
            .map_err(|stop| self.lift_stop(stop, ctx))?
            != entry_key
        {
            return Err(fault("a-lifted-zero-progress-loop-closes-by-cycle-key").into());
        }
        let mut counterexample = self.finished(
            CounterexampleKind::Formula,
            node_of(entry)?,
            self.binding_of(instance),
            initial_state,
            lift.into_steps(),
            ctx,
        )?;
        counterexample.lasso = Some(Lasso {
            entry: entry_position,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        });
        Ok(counterexample)
    }

    /// The product key of a model state's `key` read to the monitor states
    /// `monitor` at counted distance `distance`. When the subject's steps
    /// count by kind and the claim reads positions up to a horizon, the
    /// distance decides which later positions it reads, so a state reached
    /// at two distances up to the horizon is two product states; otherwise
    /// the distance is not part of the key.
    #[implements("FR-126-AC-33")]
    fn state_identity(&self, key: &[u8]) -> Vec<u8> {
        self.fingerprint
            .map_or_else(|| key.to_vec(), |options| fingerprint(options, key))
    }

    #[implements("FR-126-AC-34")]
    fn matches_identity(&self, index: usize, key: &[u8]) -> Result<bool, ModelCheckRefusal> {
        match &self
            .nodes
            .get(index)
            .ok_or_else(|| fault("a-parent-path-names-a-node"))?
            .identity
        {
            NodeIdentity::Memory(bytes) => Ok(self.fingerprint.map_or_else(
                || key == bytes.as_slice(),
                |fp| fingerprint(fp, key).as_slice() == bytes.as_slice(),
            )),
            NodeIdentity::Spilled { offset, len } => {
                let keys = self
                    .state_keys
                    .as_ref()
                    .ok_or_else(|| fault("a-spilled-node-has-a-key-store"))?;
                StateKeyStore::matches(keys, *offset, *len, key)
                    .map_err(ModelCheckRefusal::SpillStorage)
            }
        }
    }

    fn identity_key(&self, identity: &NodeIdentity) -> Result<StateKey, ModelCheckRefusal> {
        match identity {
            NodeIdentity::Memory(bytes) => Ok(StateKey::from_canonical_bytes(bytes.clone())),
            NodeIdentity::Spilled { offset, len } => self
                .state_keys
                .as_ref()
                .ok_or_else(|| fault("a-spilled-node-has-a-key-store"))?
                .reference(*offset, *len)
                .map_err(ModelCheckRefusal::SpillStorage),
        }
    }

    fn node_identity(&self, index: usize) -> Result<StateKey, ModelCheckRefusal> {
        let node = self
            .nodes
            .get(index)
            .ok_or_else(|| fault("a-parent-path-names-a-node"))?;
        self.identity_key(&node.identity)
    }

    #[implements("FR-126-AC-34")]
    fn lookup_product(
        &mut self,
        product: ProductKey<'_>,
    ) -> Result<Option<usize>, ModelCheckRefusal> {
        self.product_identity
            .lookup(
                product,
                self.fingerprint,
                self.spill_memory_ceiling_bytes,
                &mut self.scratch,
                &mut self.known,
            )
            .map_err(ModelCheckRefusal::SpillStorage)
    }

    fn product<'a>(
        &self,
        key: &'a [u8],
        monitor: &'a [StateId],
        distance: usize,
        canonical: &'a [BoundedState],
    ) -> ProductKey<'a> {
        let reach = match self.item {
            Item::Clause {
                counting: Counting::ByKind,
                last_read: Some(last),
                ..
            }
            // An infinite-trace bounded clause stutters its terminal state
            // past the horizon, so the stutters before and after it are two
            // product states under their own canonical bounded state.
            | Item::Clause {
                bounded: false,
                last_read: Some(last),
                ..
            } => usize::try_from(*last).map_or(usize::MAX, |last| last.saturating_add(1)),
            Item::Clause { .. }
            | Item::Deadlock
            | Item::Race
            | Item::Invariant { .. }
            | Item::LoopInvariant { .. }
            | Item::LoopTermination { .. } => 0,
        };
        // The canonical bounded state is part of the key: the general monitor
        // state alone merges `Open { remaining: 0 }` with `Idle`, which the
        // closure checker keeps apart (FR-338).
        (key, monitor, distance.min(reach), canonical)
    }

    #[implements("FR-126-AC-33", "FR-621-AC-37")]
    fn count_attempt(
        options: FingerprintOptions,
        attempts: &mut u64,
        accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ) -> Step<()> {
        if let Some(accounting) = accounting {
            fsl_engine_kernel::analyze::accounting::update(accounting, |record| {
                record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
            });
        }
        *attempts = attempts
            .checked_add(1)
            .ok_or_else(|| fault("fingerprint-input-count-fits-u64"))?;
        Ok(())
    }

    /// Charge each candidate at its first probe, including C3 probes of
    /// transitions later discarded by partial-order reduction.
    #[implements("FR-126-AC-33", "FR-621-AC-37")]
    fn count_candidate(&mut self) -> Step<()> {
        if let Some(options) = self.fingerprint {
            Self::count_attempt(
                options,
                &mut self.fingerprint_key_inputs,
                self.accounting.as_deref_mut(),
            )?;
            #[cfg(feature = "engine-probe")]
            if let Some(probe) = self.probe {
                probe.fingerprint_key_input();
            }
        }
        Ok(())
    }

    /// Create the product state of `node`'s model state reached with the
    /// monitor states `before`: read its letter for each instance and step
    /// the monitor, then coalesce it with an existing state of the same key
    /// or add it to the frontier. A state whose letter is undefined or whose
    /// monitor rejects is added as the run's first bad state.
    #[implements("FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
    #[implements("FR-621-AC-37")]
    fn create(
        &mut self,
        key: product::Original,
        mut node: Node<S::State, S::TransitionId>,
        before: &[StateId],
        read: Option<Reading>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<()> {
        let spill_exact_key = self.spill_memory_ceiling_bytes.is_some();
        node.identity = NodeIdentity::Memory(if spill_exact_key {
            Vec::new()
        } else {
            self.state_identity(&key)
        });
        // Roots were counted before canonical coalescing; an existing
        // reading is a candidate already charged by the ample-set probe.
        if node.parent.is_some() && read.is_none() {
            self.count_candidate()?;
        }
        let (after, canonical, mut bad) = match read {
            Some(read) => read,
            None => self.advance(&node, before, ctx)?,
        };
        node.monitor = after.into_iter().collect();
        let product = self.product(&key, &node.monitor, node.distance, &canonical);
        let existing = self.lookup_product(product)?;
        // Race evidence names the earlier access along the original path.
        // Equal post-states do not identify the access that led there.
        if spill_exact_key
            && self.fingerprint.is_none()
            && !matches!(
                self.item,
                Item::Race
                    | Item::Clause {
                        uncounted: Some(_),
                        ..
                    }
            )
        {
            if let Some((parent, ParentStep::Stored(transition))) = &node.parent {
                let counted = self.system.counts_step(transition);
                node.parent = Some((*parent, ParentStep::Reconstruct { counted }));
            }
        }
        let uncounted_edge = self.uncounted_edge(&node);
        let admission = fsl_engine_kernel::model_check::graph::admit_candidate_from_lookup(
            existing,
            self.nodes.len(),
            self.limits.limits.max_states,
            bad.is_some(),
            || node,
        );
        let target = match &admission {
            CandidateAdmission::Existing(target)
            | CandidateAdmission::ExistingAndNew(target, _) => Some(*target),
            CandidateAdmission::New(_) | CandidateAdmission::OverLimit => None,
        };
        if let Some((parent, transition)) = &uncounted_edge {
            self.uncounted_edges.push((
                *parent,
                target.unwrap_or(self.nodes.len()),
                transition.clone(),
            ));
        }
        let (mut node, add_known) = match admission {
            CandidateAdmission::Existing(_target) if bad.is_none() => {
                return Ok(());
            }
            CandidateAdmission::ExistingAndNew(_, node) => (node, false),
            CandidateAdmission::New(node) => (node, true),
            CandidateAdmission::Existing(_) => {
                return Err(fault("bad-existing-candidate-is-retained").into());
            }
            CandidateAdmission::OverLimit => {
                return Err(Self::stopped(
                    ModelCheckLimit::MaxStates,
                    widen(self.limits.limits.max_states),
                )
                .into());
            }
        };
        if bad.is_none() {
            if let Some(name) = self.constraint {
                let reducer = self
                    .reducer
                    .ok_or_else(|| fault("a-constrained-run-has-a-reducer"))?;
                match reducer.constraint_value(
                    node.state
                        .as_ref()
                        .expect("new nodes retain their state while read"),
                    name,
                    ctx,
                ) {
                    Ok(ConstraintValue::Holds) => {}
                    Ok(ConstraintValue::Boundary) => {
                        node.boundary = true;
                        self.boundary = self.boundary.saturating_add(1);
                    }
                    // ADR-021 SC-2: an undefined constraint refutes the item
                    // at this state, which is not a boundary state.
                    Ok(ConstraintValue::Undefined { cause, .. }) => {
                        let site = self.site(
                            &node,
                            None,
                            UndefinedLocus::Constraint(name.to_owned()),
                            None,
                            ctx,
                        )?;
                        bad = Some((
                            CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                                site,
                                cause,
                            }),
                            0,
                        ));
                    }
                    Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                        return Err(
                            Finish::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause))
                                .into(),
                        );
                    }
                    Err(stop) => return Err(self.expansion_stop(stop, ctx)),
                }
            }
        }
        if spill_exact_key {
            let scratch = match &mut self.scratch {
                Some(scratch) => scratch,
                empty => empty
                    .insert(Scratch::create("seen-set").map_err(ModelCheckRefusal::SpillStorage)?),
            };
            if self.state_keys.is_none() {
                self.state_keys = Some(
                    scratch
                        .create_state_key_store()
                        .map_err(ModelCheckRefusal::SpillStorage)?,
                );
            }
            let (offset, len) = self
                .state_keys
                .as_mut()
                .expect("state-key store is created above")
                .append(&key)
                .map_err(ModelCheckRefusal::SpillStorage)?;
            node.identity = NodeIdentity::Spilled { offset, len };
        }
        // Exact spill reconstructs frontier states from their parent path.
        // Retaining a reconstruction for every queued node duplicates a
        // substantial portion of the frontier in RAM and defeats the spill
        // ceiling on wide BFS layers.
        let reconstruction = if self.spill_memory_ceiling_bytes.is_some()
            && node.parent.is_some()
            && node.depth % EXACT_SPILL_RECONSTRUCTION_DEPTH == 0
        {
            let state = node
                .state
                .as_deref()
                .ok_or_else(|| fault("a-spilled-node-has-a-live-state-to-snapshot"))?;
            Some(
                self.system
                    .reconstruction_with_identity(state, self.limits.identity, ctx)
                    .map_err(|error| -> Halt {
                        match error {
                            super::graph::ReconstructionError::Encoding(error) => {
                                super::graph::StateRebuildError::Encoding(error)
                                    .model_refusal(self.limits.identity)
                                    .into()
                            }
                            super::graph::ReconstructionError::Stopped(stop) => {
                                self.expansion_stop(stop, ctx)
                            }
                        }
                    })?,
            )
        } else {
            None
        };
        if self.spill_memory_ceiling_bytes.is_some() && node.parent.is_some() {
            node.state = None;
        }
        if self.spill_memory_ceiling_bytes.is_none() && add_known && bad.is_none() {
            let key_len = usize::try_from(self.product_identity.len()).unwrap_or(usize::MAX);
            self.reserve_seen_insert(key_len)?;
        }
        self.reserve_frontier_push()?;
        #[cfg(feature = "test-support")]
        if let Some(observe) = DISCOVERY.with(std::cell::Cell::get) {
            observe(
                &key,
                node.initial_index,
                node.parent.as_ref().map(|(at, _)| *at),
                node.depth,
            );
        }
        #[cfg(feature = "engine-probe")]
        if let Some(probe) = self.probe {
            probe.product_state();
            if let Some(identity) = node.identity.memory() {
                probe.model_key(identity);
            } else {
                probe.model_key(&key);
            }
        }
        let at = self.nodes.len();
        self.nodes.push(node);
        self.reconstructions.push(reconstruction);
        if matches!(self.item, Item::Clause { canonical, .. } if !canonical.is_empty()) {
            self.canonical.push(canonical);
        }
        self.queue
            .push_back(at, &mut self.scratch)
            .map_err(ModelCheckRefusal::SpillStorage)?;
        match bad {
            Some((kind, instance)) => {
                let binding = self.binding_of(instance);
                if self.first_bad.is_none() {
                    self.first_bad = Some((at, Box::new(Violation { kind, at, binding })));
                }
            }
            None if add_known => {
                self.product_identity
                    .insert(at, &mut self.known, &mut self.scratch)
                    .map_err(ModelCheckRefusal::SpillStorage)?;
            }
            None => {}
        }
        Ok(())
    }

    /// Each instance's monitor state after reading `node`'s position from
    /// `before`, and the first finding with its instance: an undefined atom,
    /// which ends the read with the remaining instances left at `before`, or
    /// else the first rejecting monitor state.
    fn advance(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        before: &[StateId],
        ctx: &mut EvalContext<'_>,
    ) -> Step<Reading> {
        if matches!(
            self.item,
            Item::Deadlock | Item::LoopInvariant { .. } | Item::LoopTermination { .. }
        ) {
            return Ok((before.to_vec(), Vec::new(), None));
        }
        if let Item::Invariant { name } = self.item {
            return self.invariant_letter(node, before, name, ctx);
        }
        if matches!(self.item, Item::Race) {
            let bad = match &node.parent {
                Some((parent, ParentStep::Stored(transition))) => match transition.race() {
                    Some(race) => Some((self.race_found(race, *parent, node.depth)?, 0)),
                    None => None,
                },
                Some((_, ParentStep::Stutter)) | None => None,
                Some((_, ParentStep::Reconstruct { .. })) => {
                    return Err(fault("race-search-retains-parent-transitions").into());
                }
            };
            return Ok((before.to_vec(), Vec::new(), bad));
        }
        let counted = match &node.parent {
            Some((_, ParentStep::Stored(transition))) => self.system.counts_step(transition),
            Some((_, ParentStep::Reconstruct { counted })) => *counted,
            // An initial state has no step into it, and the terminal stutter
            // step counts (ADR-027 PB-3).
            Some((_, ParentStep::Stutter)) | None => true,
        };
        let earlier: Vec<BoundedState> = node
            .parent
            .as_ref()
            .and_then(|(parent, _)| self.canonical.get(*parent))
            .cloned()
            .unwrap_or_default();
        let mut after = Vec::with_capacity(before.len());
        let mut canonical = Vec::new();
        let mut bad = None;
        for (instance, from) in before.iter().enumerate() {
            let (state, finding, holds, activates) =
                self.read(node, instance, *from, counted, ctx)?;
            after.push(state);
            if let Item::Clause {
                canonical: translations,
                ..
            } = self.item
            {
                if let Some(translation) = translations.get(instance) {
                    // A position the claim does not read carries no letter;
                    // a step out of the window closes it before one.
                    let holds = holds.unwrap_or(false);
                    canonical.push(match (earlier.get(instance), translation.each()) {
                        (Some(previous), false) => translation.step(*previous, counted, holds),
                        (Some(previous), true) => translation.step_each(
                            *previous,
                            OnEachStep {
                                counted,
                                holds,
                                activates,
                            },
                        ),
                        (None, false) => translation.start(holds),
                        (None, true) => translation.start_each(holds, activates),
                    });
                }
            }
            match finding {
                Some(undefined @ CounterexampleKind::UndefinedEvaluation(_)) => {
                    bad = Some((undefined, instance));
                    break;
                }
                Some(kind) => {
                    bad.get_or_insert((kind, instance));
                }
                None => {}
            }
        }
        after.extend_from_slice(before.get(after.len()..).unwrap_or_default());
        Ok((after, canonical, bad))
    }

    /// Instance `instance`'s monitor state after reading `node`'s letter
    /// from `from`, evaluating every atom of the clause when the claim reads
    /// `node`'s position and none otherwise, and what the read found: an
    /// undefined atom, or a rejecting monitor state.
    #[implements("FR-126-AC-7")]
    fn read(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        instance: usize,
        from: StateId,
        counted: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(StateId, Option<CounterexampleKind>, Option<bool>, bool)> {
        if self.item.keys_by_lanes() {
            return self.read_lanes(node, instance, from, counted, ctx);
        }
        let Item::Clause {
            bindings,
            letters,
            atoms,
            when,
            captured,
            live,
            uncounted,
            last_read,
            ..
        } = self.item
        else {
            return Err(fault("only-a-clause-reads-letters").into());
        };
        let binding = bindings
            .get(instance)
            .ok_or_else(|| fault("instance-has-a-binding"))?;
        let mut letter = live.map_or_else(Letter::default, |live| Letter::default().with(live));
        if let Some(uncounted) = uncounted.filter(|_| !counted) {
            letter = letter.with(uncounted);
        }
        let reads_position = last_read.is_none_or(|last| widen(node.distance) <= last);
        let read: &[FormulaNodeId] = if reads_position { atoms } else { &[] };
        // FSpec FR-828: a clause that reads step identities reads them at the
        // step into this node. An exact-spill node creates its edge before its
        // parent becomes `Reconstruct`, so that edge's read is evaluated with
        // its step; a node reached only by reconstruction has no position and
        // its read stays refused rather than guessed.
        let reads_steps = letters.step_reads().reads_any();
        if reads_steps {
            letters.at_step(match &node.parent {
                Some((_, ParentStep::Stored(transition))) => {
                    self.system.step_position(Some(transition))
                }
                Some((_, ParentStep::Stutter)) | None => self.system.step_position(None),
                Some((_, ParentStep::Reconstruct { .. })) => None,
            });
        }
        if reads_position {
            self.poll(ctx)?;
            let state = node
                .state
                .as_ref()
                .expect("new nodes retain their state while read");
            letters
                .begin_position(&self.system.atom_state(state), ctx)
                .map_err(|stop| match atom_refusal(stop, ctx) {
                    Ok(refusal) => Halt::Refusal(refusal),
                    Err(record) => Self::stopped_by(record).into(),
                })?;
        }
        // UE-1: a guarded activation's condition is read before the atoms.
        if let Some(when) = (*when).filter(|_| reads_position) {
            self.poll(ctx)?;
            let reading = letters
                .activation(
                    binding,
                    &self.system.atom_state(
                        node.state
                            .as_ref()
                            .expect("new nodes retain their state while read"),
                    ),
                    ctx,
                )
                .map_err(|stop| match atom_refusal(stop, ctx) {
                    Ok(refusal) => Halt::Refusal(refusal),
                    Err(record) => Self::stopped_by(record).into(),
                })?;
            match reading {
                AtomReading::True => letter = letter.with(when),
                AtomReading::False => {}
                AtomReading::Undefined(cause) => {
                    let site = self.site(node, None, UndefinedLocus::Activation, None, ctx)?;
                    let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause,
                    });
                    return Ok((from, Some(kind), None, false));
                }
            }
        }
        // FR-337: the captures are fixed once, at an activation: position 0 of
        // an `on origin` clause, each position an `on each` guard admits.
        let activates = (*when).is_none_or(|when| letter.holds(when));
        let capturing = match captured {
            CaptureSite::Never => false,
            CaptureSite::Origin => node.depth == 0,
            CaptureSite::Activations => activates,
        };
        if capturing && reads_position {
            self.poll(ctx)?;
            let reading = letters
                .captures(
                    binding,
                    &self.system.atom_state(
                        node.state
                            .as_ref()
                            .expect("new nodes retain their state while read"),
                    ),
                    ctx,
                )
                .map_err(|stop| match atom_refusal(stop, ctx) {
                    Ok(refusal) => Halt::Refusal(refusal),
                    Err(record) => Self::stopped_by(record).into(),
                })?;
            if let CaptureReading::Undefined { capture, cause } = reading {
                let site = self.site(node, None, UndefinedLocus::Capture(capture), None, ctx)?;
                let kind =
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause });
                return Ok((from, Some(kind), None, false));
            }
        }
        // The first atom's reading, the one atom a canonical bounded clause
        // has.
        let mut holds = None;
        for (index, formula_atom) in read.iter().enumerate() {
            let atom = Atom::new(index).map_err(|_| fault("clause-atom-in-range"))?;
            self.poll(ctx)?;
            #[cfg(feature = "engine-probe")]
            if let Some(probe) = self.probe {
                probe.safety_atom();
            }
            let reading = letters
                .atom(
                    EvaluatorFormulaNodeId::from_arena_index(formula_atom.index()),
                    binding,
                    &self.system.atom_state(
                        node.state
                            .as_ref()
                            .expect("new nodes retain their state while read"),
                    ),
                    ctx,
                )
                .map_err(|stop| match atom_refusal(stop, ctx) {
                    Ok(refusal) => Halt::Refusal(refusal),
                    Err(record) => Self::stopped_by(record).into(),
                })?;
            match reading {
                AtomReading::True => {
                    letter = letter.with(atom);
                    holds = holds.or(Some(true));
                }
                AtomReading::False => holds = holds.or(Some(false)),
                AtomReading::Undefined(cause) => {
                    let site =
                        self.site(node, None, UndefinedLocus::Atom(*formula_atom), None, ctx)?;
                    let kind = CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause,
                    });
                    return Ok((from, Some(kind), None, false));
                }
            }
        }
        let after = self.monitor.step(from, letter).map_err(Self::automaton)?;
        let finding = self.rejects(after)?.then_some(CounterexampleKind::Formula);
        Ok((after, finding, holds, activates))
    }

    /// FSpec FR-091's closed-boundary rule at the terminal node `at` of a
    /// TP-2 clause: each instance's monitor reads every following position
    /// with every atom false until it rejects, which violates the item at
    /// `at`, or repeats a state. No product state is created.
    fn close(&mut self, at: usize) -> Step<()> {
        if !matches!(self.item, Item::Clause { bounded: true, .. }) {
            return Ok(());
        }
        let reached = self.nodes[at].monitor.clone();
        for (instance, state) in reached.into_iter().enumerate() {
            let rejects = if self.item.keys_by_lanes() {
                self.lanes_reject_at_close(state)?
            } else {
                false_extension_rejects(&mut self.monitor, state).map_err(Self::automaton)?
            };
            if rejects {
                let binding = self.binding_of(instance);
                return Err(Finish::violated(CounterexampleKind::Formula, at, binding).into());
            }
        }
        Ok(())
    }

    #[implements("FR-126-AC-33")]
    fn site(
        &self,
        node: &Node<S::State, S::TransitionId>,
        index: Option<usize>,
        locus: UndefinedLocus,
        transition: Option<ModelTransition>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<UndefinedSite> {
        let state = match node.state.as_ref() {
            Some(state) => state.as_ref().clone(),
            None => self.state_at(
                index.ok_or_else(|| fault("an-expanded-site-has-a-node-index"))?,
                ctx,
            )?,
        };
        let state_key = self
            .system
            .encoded_state_key(&state, self.limits.identity, ctx)?;
        Ok(UndefinedSite {
            position: widen(node.depth),
            state_key,
            locus,
            transition,
            time: None,
        })
    }

    /// ADR-018 UE-6 and V-6 (ADR-027 TS-4): the first contract conjunction
    /// or protocol constraint the expansion evaluated undefined ends the run
    /// with a violation; otherwise a refused one leaves it undecided.
    fn contracts(
        &self,
        at: usize,
        findings: &[ModelFinding],
        ctx: &mut EvalContext<'_>,
    ) -> Step<()> {
        if let Some(shape) = findings.iter().find_map(|finding| match finding {
            ModelFinding::WeakAccessShape(shape) => Some(shape),
            _ => None,
        }) {
            return Err(Finish::Memory(MemoryCause::WeakAccessShape(shape.clone())).into());
        }
        match guard_stop(findings) {
            Some(GuardStop::Undefined(GuardSite::Contract(contract))) => {
                let site = self.site(
                    &self.nodes[at],
                    Some(at),
                    UndefinedLocus::Contract(contract.clause),
                    contract.guard_of,
                    ctx,
                )?;
                return Err(Finish::violated(
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                        site,
                        cause: contract.cause,
                    }),
                    at,
                    self.binding_of(0),
                )
                .into());
            }
            Some(GuardStop::Undefined(GuardSite::Protocol { node, cause })) => {
                let site = self.site(
                    &self.nodes[at],
                    Some(at),
                    UndefinedLocus::Protocol(node),
                    None,
                    ctx,
                )?;
                return Err(Finish::violated(
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause }),
                    at,
                    self.binding_of(0),
                )
                .into());
            }
            Some(GuardStop::Refused) => {
                return Err(Finish::Undecided(UndecidedCause::UndecidedSuccessor).into());
            }
            None => {}
        }
        Ok(())
    }

    /// ADR-025 DR-5: the counterexample kind of the race `race` that the step
    /// from node `parent` into depth `later` completes: `earlier` is the
    /// position the canonical path to `parent` reached by the last access
    /// the race's summary names.
    fn race_found(&self, race: &DataRace, parent: usize, later: usize) -> Step<CounterexampleKind> {
        let mut cursor = parent;
        let earlier = loop {
            let node = &self.nodes[cursor];
            let Some((up, step)) = &node.parent else {
                return Err(fault("a-race-names-an-earlier-access").into());
            };
            if matches!(step, ParentStep::Stored(transition) if transition
                .access()
                .is_some_and(|access| access.is_named_by(race))
            ) {
                break node.depth;
            }
            cursor = *up;
        };
        Ok(CounterexampleKind::Race(Race {
            location: race.location.clone(),
            earlier: widen(earlier),
            later: widen(later),
        }))
    }

    /// The `over` binding of a clause's instance `instance`, none for the
    /// derived items. A violation that is not a clause's own names
    /// the first instance.
    fn binding_of(&self, instance: usize) -> Option<ModelInstance> {
        match self.item {
            Item::Clause { bindings, .. } => bindings.get(instance).cloned(),
            Item::Deadlock
            | Item::Race
            | Item::Invariant { .. }
            | Item::LoopInvariant { .. }
            | Item::LoopTermination { .. } => None,
        }
    }

    /// FR-951 and FR-338: the invariant item's letter `I` at `node`, the
    /// invariant `name`'s body over every object of the state whose type
    /// conforms to its context type, read as FR-158 reads a state
    /// constraint. A false `I` violates the item at `node` with a `formula`
    /// counterexample, and an undefined one with the undefined-evaluation
    /// envelope at the invariant; the monitor of `always holds(I)` steps on
    /// the letter either way.
    fn invariant_letter(
        &mut self,
        node: &Node<S::State, S::TransitionId>,
        before: &[StateId],
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Step<Reading> {
        self.poll(ctx)?;
        let reducer = self
            .reducer
            .ok_or_else(|| fault("an-invariant-run-reads-a-model-state"))?;
        let bad = match reducer.constraint_value(
            node.state
                .as_ref()
                .expect("new nodes retain their state while read"),
            name,
            ctx,
        ) {
            Ok(ConstraintValue::Holds) => None,
            Ok(ConstraintValue::Boundary) => Some((CounterexampleKind::Formula, 0)),
            Ok(ConstraintValue::Undefined { cause, .. }) => {
                let site = self.site(
                    node,
                    None,
                    UndefinedLocus::Invariant(name.to_owned()),
                    None,
                    ctx,
                )?;
                Some((
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause }),
                    0,
                ))
            }
            Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                return Err(
                    Finish::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause)).into(),
                );
            }
            Err(stop) => return Err(self.expansion_stop(stop, ctx)),
        };
        let letter = if bad.is_none() {
            Letter::from_bits(1)
        } else {
            Letter::default()
        };
        let mut after = Vec::with_capacity(before.len());
        for from in before {
            after.push(self.monitor.step(*from, letter).map_err(Self::automaton)?);
        }
        Ok((after, Vec::new(), bad))
    }

    /// FR-124 and ADR-018 DL-7: the deadlock-freedom item's letter at node
    /// `at`, `not deadlocked`, read from its expansion: the monitor rejects
    /// a terminal state no declaration intends, which ends the run with a
    /// deadlock. An undefined `terminal when` ends it with an undefined
    /// evaluation, before the monitor steps; a refused one leaves it
    /// undecided.
    ///
    /// `state` is node `at`'s state, which the caller still holds: rebuilding
    /// a just-expanded node would expand its path a second time.
    #[implements("FR-126-AC-32")]
    fn deadlock_letter(
        &mut self,
        at: usize,
        state: &S::State,
        expansion: &Expansion<S::TransitionId, S::State, ModelFinding>,
        cut: Cut,
        ctx: &mut EvalContext<'_>,
    ) -> Step<StateId> {
        let class = match self.system.terminal_class(state, expansion, cut, ctx) {
            Ok(class) => class,
            Err(stop) => return Err(self.expansion_stop(stop, ctx)),
        };
        let deadlocked = match class {
            TerminalClass::NotTerminal | TerminalClass::Intended => false,
            TerminalClass::Deadlocked => true,
            TerminalClass::Undefined { model, cause } => {
                let site = self.site(
                    &self.nodes[at],
                    Some(at),
                    UndefinedLocus::Terminal(model),
                    None,
                    ctx,
                )?;
                return Err(Finish::violated(
                    CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation { site, cause }),
                    at,
                    None,
                )
                .into());
            }
            TerminalClass::Undecided { .. } => {
                return Err(Finish::Undecided(UndecidedCause::UndecidedSuccessor).into());
            }
        };
        let letter = if deadlocked {
            Letter::default()
        } else {
            Letter::from_bits(1)
        };
        let before = *self.nodes[at]
            .monitor
            .first()
            .ok_or_else(|| fault("the-deadlock-item-has-one-instance"))?;
        let after = self.monitor.step(before, letter).map_err(Self::automaton)?;
        if self.rejects(after)? {
            return Err(Finish::violated(CounterexampleKind::Deadlock, at, None).into());
        }
        Ok(after)
    }

    /// An expansion stop: a named budget settles V-7 naming it, a broken
    /// invariant refuses, any other stop settles V-7 with no limit.
    fn key_expansion_stop(&self, error: ModelKeyExpansionError, ctx: &EvalContext<'_>) -> Halt {
        match error {
            ModelKeyExpansionError::Expansion(stop) => self.expansion_stop(stop, ctx),
            ModelKeyExpansionError::Key(ModelKeyError::Encoding(error)) => error.into(),
            ModelKeyExpansionError::Key(other) => ModelCheckRefusal::KeyConstruction(other).into(),
        }
    }

    fn expansion_stop(&self, stop: ExpansionFailure, ctx: &EvalContext<'_>) -> Halt {
        match expansion_stopped(stop, ctx, self.max_candidates) {
            Ok(Some(stop)) => Finish::Stopped(Box::new(stop)).into(),
            Ok(None) => fault("model-expansion-invariant").into(),
            Err(refusal) => refusal.into(),
        }
    }

    /// The canonical path to node `at`: its breadth-first tree path,
    /// concretised under symmetry (FR-161). A terminal stutter step is no
    /// model step: the behaviour is the model prefix to the terminal state,
    /// stuttered forever.
    fn path(&self, at: usize) -> Vec<usize> {
        let mut path = vec![at];
        let mut cursor = at;
        while let Some((parent, _)) = &self.nodes[cursor].parent {
            cursor = *parent;
            path.push(cursor);
        }
        path.reverse();
        path
    }

    fn replay_transition(
        &self,
        parent: usize,
        child: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Step<S::TransitionId> {
        let state = self.state_at(parent, ctx)?;
        Ok(self.restore_edge(&state, child, None, ctx)?.0)
    }

    /// Retain just the first canonical match instead of sorting and storing
    /// another copy of an entire expansion. Recovery is not a new discovery.
    #[implements("FR-126-AC-34", "FR-126-AC-33")]
    fn restore_edge(
        &self,
        state: &S::State,
        child: usize,
        required: Option<&S::TransitionId>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(S::TransitionId, S::State)> {
        let expansion = self
            .system
            .successors_bounded_with_identity(state, self.limits.identity, ctx)
            .map_err(|error| self.key_expansion_stop(error, ctx))?
            .0;
        let mut best: Option<(Vec<u8>, StateKey, _, _)> = None;
        for (transition, successor) in expansion.successors {
            if required.is_some_and(|expected| expected != &transition) {
                continue;
            }
            let order = self
                .system
                .encoded_transition_key(&transition, self.limits.identity)?;
            let (canonical, _) = self.canonical(successor, ctx)?;
            let key = self
                .system
                .visited_state_key(&canonical, self.limits.identity, ctx)?;
            if self.matches_identity(child, key.as_bytes())?
                && best.as_ref().is_none_or(|(first, original, _, _)| {
                    (&order, key.as_bytes()) < (first, original.as_bytes())
                })
            {
                best = Some((order, key, transition, canonical));
            }
        }
        best.map(|(_, _, transition, state)| (transition, state))
            .ok_or_else(|| fault("a-parent-transition-replays-to-its-identity").into())
    }

    /// The canonical path to node `at` of an unreduced run, its steps the
    /// tree path's. A terminal stutter step is no step: the behaviour is the
    /// prefix to the terminal state, stuttered forever. A deadlock names the
    /// waiting threads of its last state (ADR-027 PD-4).
    fn counterexample(
        &self,
        mut kind: CounterexampleKind,
        at: usize,
        over_binding: Option<ModelInstance>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<TemporalCounterexample<S::TransitionId>> {
        if !self.group.is_trivial() {
            return Err(fault("an-unreduced-path-is-concrete").into());
        }
        let (initial_state, lift) = self.lift_path(at, ctx)?;
        lift.site(&mut kind, ctx)
            .map_err(|stop| self.lift_stop(stop, ctx))?;
        self.finished(
            kind,
            at,
            over_binding,
            initial_state,
            lift.into_steps(),
            ctx,
        )
    }

    fn lift_path(&self, at: usize, ctx: &mut EvalContext<'_>) -> Step<(usize, Lift<'_, S>)> {
        let path = self.path(at);
        let root = path.first().ok_or_else(|| fault("a-path-has-a-root"))?;
        let root_state = self.state_at(*root, ctx)?;
        let (initial_state, mut lift) = Lift::start(
            self.system,
            None,
            &self.group,
            &root_state,
            self.limits
                .limits
                .max_transitions
                .saturating_sub(self.edges),
            self.limits.identity,
            ctx,
        )
        .map_err(|stop| self.lift_stop(stop, ctx))?;
        for index in path.iter().skip(1) {
            let node = &self.nodes[*index];
            let Some((parent, step)) = node.parent.as_ref() else {
                continue;
            };
            let transition = match step {
                ParentStep::Stored(transition) => transition.clone(),
                ParentStep::Stutter => continue,
                ParentStep::Reconstruct { .. } => self.replay_transition(*parent, *index, ctx)?,
            };
            let target = self.state_at(*index, ctx)?;
            lift.edge(&transition, &target, &Permutation::identity(), ctx)
                .map_err(|stop| self.lift_stop(stop, ctx))?;
        }
        Ok((initial_state, lift))
    }

    fn lift_stop(&self, stop: LiftStop, ctx: &EvalContext<'_>) -> Halt {
        match stop {
            LiftStop::Expansion(stop) => self.expansion_stop(stop, ctx),
            LiftStop::Transitions => Self::stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            )
            .into(),
            LiftStop::Refusal(refusal) => refusal.into(),
        }
    }

    fn finished(
        &self,
        kind: CounterexampleKind,
        at: usize,
        over_binding: Option<ModelInstance>,
        initial_state: usize,
        prefix: Vec<ModelStep<S::TransitionId>>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<TemporalCounterexample<S::TransitionId>> {
        let fairness = self.fairness.to_vec();
        let blocked = if matches!(kind, CounterexampleKind::Deadlock) {
            let steps: Vec<&S::TransitionId> = prefix.iter().map(|step| &step.transition).collect();
            let state = self.state_at(at, ctx)?;
            self.system
                .blocked_with_identity(&state, &steps, self.limits.identity, ctx)
                .map_err(|error| self.key_expansion_stop(error, ctx))?
        } else {
            Vec::new()
        };
        // A claim read on the terminal stutter step is violated by the
        // behaviour that stutters at the prefix's last state forever, whose
        // stutter step the prefix does not list: the marker says so.
        let stutter = matches!(kind, CounterexampleKind::Formula)
            && matches!(self.nodes[at].parent, Some((_, ParentStep::Stutter)));
        let lasso = stutter.then_some(Lasso {
            entry: prefix.len(),
            terminal_stutter: true,
            terminal_stutter_delay: None,
        });
        Ok(TemporalCounterexample {
            initial_state,
            prefix,
            over_binding,
            fairness,
            kind,
            lasso,
            blocked,
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })
    }
}

impl Run<'_, '_, ModelSystem<'_>> {
    /// The canonical path to node `at`: its breadth-first tree path,
    /// concretised under symmetry (FR-161).
    fn model_counterexample(
        &self,
        mut kind: CounterexampleKind,
        at: usize,
        over_binding: Option<ModelInstance>,
        ctx: &mut EvalContext<'_>,
    ) -> Step<TemporalCounterexample> {
        if self.group.is_trivial() {
            return self.counterexample(kind, at, over_binding, ctx);
        }
        let path = self.path(at);
        let (initial_state, prefix) = self.concretise(&path, &mut kind, ctx)?;
        self.finished(kind, at, over_binding, initial_state, prefix, ctx)
    }

    /// ADR-021 EI-6 (FR-161 "Start", "Steps"): the subject's initial state
    /// and the concrete steps of the canonical tree path `path`, each edge
    /// lifted by [`Lift`] and counted against what is left of
    /// `max_transitions`. An undefined evaluation's site is concretised at
    /// the path's end.
    fn concretise(
        &self,
        path: &[usize],
        kind: &mut CounterexampleKind,
        ctx: &mut EvalContext<'_>,
    ) -> Step<(usize, Vec<ModelStep>)> {
        let root = *path.first().ok_or_else(|| fault("a-path-has-a-root"))?;
        let root_state = self.state_at(root, ctx)?;
        let mut replayed_edges = Vec::new();
        for index in path.iter().skip(1) {
            let node = &self.nodes[*index];
            if let Some((_, ParentStep::Stored(transition))) = &node.parent {
                replayed_edges.push((
                    transition.clone(),
                    self.state_at(*index, ctx)?,
                    node.permutation.clone(),
                ));
            } else if let Some((parent, ParentStep::Reconstruct { .. })) = &node.parent {
                replayed_edges.push((
                    self.replay_transition(*parent, *index, ctx)?,
                    self.state_at(*index, ctx)?,
                    node.permutation.clone(),
                ));
            }
        }
        let budget = self
            .limits
            .limits
            .max_transitions
            .saturating_sub(self.edges);
        let lifted = (|| {
            let (initial, mut lift) = Lift::start(
                self.system,
                Some(self.system),
                &self.group,
                &root_state,
                budget,
                self.limits.identity,
                ctx,
            )?;
            for (transition, target, permutation) in &replayed_edges {
                lift.edge(transition, target, permutation, ctx)?;
            }
            lift.site(kind, ctx)?;
            Ok((initial, lift.into_steps()))
        })();
        lifted.map_err(|stop| match stop {
            LiftStop::Expansion(stop) => self.expansion_stop(stop, ctx),
            LiftStop::Transitions => Self::stopped(
                ModelCheckLimit::MaxTransitions,
                widen(self.limits.limits.max_transitions),
            )
            .into(),
            LiftStop::Refusal(refusal) => refusal.into(),
        })
    }
}

/// Whether EN-1's partial-order reduction treats every protocol step as
/// visible to `item`'s claim (FSL FR-894 "Visibility"): the claim names no
/// bounded set of anchors it reads. Used by focused integration tests.
///
/// # Errors
/// The refusal `prepare` gives the item under the caller's route context.
#[cfg(feature = "test-support")]
pub fn every_protocol_step_is_visible_for_test(
    item: ModelCheckItem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<bool, ModelCheckRefusal> {
    let (prepared, _, _) = prepare(item, u64::MAX, Counting::ByKind, false, ctx)?;
    Ok(matches!(
        prepared,
        Item::Clause {
            anchor_reads: None,
            ..
        }
    ))
}

#[cfg(test)]
mod commit_tile_tests {
    use super::{
        ordered_commit_tile, select_unordered_commit_tile, BoundedMaxHeap, CommitTileBudget,
        CommitTileError, CommitTileTail, DescriptorReplay, SelectedCommit,
    };

    struct Rows<'a> {
        source: &'a [u8],
        fail_at: Option<usize>,
    }

    struct ReplayRows<'a> {
        source: &'a [u8],
        fail_at: Option<usize>,
        next: usize,
    }

    impl Iterator for ReplayRows<'_> {
        type Item = Result<(u128, u8), &'static str>;

        fn next(&mut self) -> Option<Self::Item> {
            if self.fail_at == Some(self.next) {
                self.next += 1;
                return Some(Err("replay stopped"));
            }
            let row = *self.source.get(self.next)?;
            let ordinal = self.next as u128;
            self.next += 1;
            Some(Ok((ordinal, row)))
        }
    }

    impl Rows<'_> {
        fn new(source: &[u8]) -> Rows<'_> {
            Rows {
                source,
                fail_at: None,
            }
        }
    }

    impl DescriptorReplay for Rows<'_> {
        type Descriptor = u8;
        type Error = &'static str;
        type Replay<'a>
            = ReplayRows<'a>
        where
            Self: 'a;

        fn replay(&mut self) -> Result<Self::Replay<'_>, Self::Error> {
            Ok(ReplayRows {
                source: self.source,
                fail_at: self.fail_at,
                next: 0,
            })
        }
    }

    fn budget(rows: usize, bytes: u64, leased_key_bytes: u64) -> CommitTileBudget {
        CommitTileBudget {
            rows,
            bytes,
            leased_key_bytes,
            watermark_bytes: 0,
            retained_winner_bytes: 0,
            challenger_bytes: 0,
            continuation_bytes: 0,
            comparison_scratch_bytes: 0,
            first_comparison_cursor_bytes: 0,
            second_comparison_cursor_bytes: 0,
            findings_accumulator_bytes: 0,
            head_task_descriptor_bytes: 0,
            producer_tile_rows: 0,
            producer_tile_bytes: 0,
            staged_output_slots: 0,
            staged_output_bytes: 0,
        }
    }

    #[test]
    fn ordered_tile_keeps_fast_path_order_and_reports_full_tile_continuation() {
        let mut source = [10_u8, 20, 30].into_iter();
        let tile = ordered_commit_tile(&mut source, budget(2, 2, 0), true).unwrap();
        assert_eq!(tile.rows, [10, 20]);
        assert_eq!(tile.rows.capacity(), 2);
        assert_eq!(tile.tail, CommitTileTail::ContinueAfterWatermark);
        assert_eq!(source.next(), Some(30));
    }

    #[test]
    fn ordered_k_one_tile_reserves_exactly_one_descriptor() {
        let mut source = [9_u8, 4].into_iter();
        let tile = ordered_commit_tile(&mut source, budget(1, 1, 0), true).unwrap();
        assert_eq!(tile.rows, [9]);
        assert_eq!(tile.rows.capacity(), 1);
        assert_eq!(tile.tail, CommitTileTail::ContinueAfterWatermark);
        assert_eq!(source.collect::<Vec<_>>(), [4]);
    }

    #[test]
    fn ordered_zero_sized_descriptors_still_obey_the_row_limit() {
        let mut source = [(), (), ()].into_iter();
        let tile = ordered_commit_tile(&mut source, budget(2, 2, 0), true).unwrap();
        assert_eq!(tile.rows.len(), 2);
        assert_eq!(tile.tail, CommitTileTail::ContinueAfterWatermark);
        assert_eq!(source.count(), 1);
    }

    #[test]
    fn no_demand_is_success_even_when_capacity_is_zero_and_does_not_poll_rows() {
        let mut polled = false;
        let mut source = std::iter::from_fn(|| {
            polled = true;
            Some(1_u8)
        });
        let tile = ordered_commit_tile(&mut source, budget(0, 0, 0), false).unwrap();
        assert!(tile.rows.is_empty());
        assert_eq!(tile.tail, CommitTileTail::Exhausted);
        assert!(!polled);
        assert_eq!(
            ordered_commit_tile(&mut [1_u8].into_iter(), budget(1, 1, 1), true).unwrap_err(),
            CommitTileError::NoCapacity
        );
    }

    #[test]
    fn tile_capacity_reserves_merge_cursor_findings_and_head_workspace_separately_from_io() {
        let base = CommitTileBudget {
            rows: 8,
            bytes: 168,
            leased_key_bytes: 8,
            watermark_bytes: 8,
            retained_winner_bytes: 16,
            challenger_bytes: 16,
            continuation_bytes: 16,
            comparison_scratch_bytes: 16,
            first_comparison_cursor_bytes: 8,
            second_comparison_cursor_bytes: 8,
            findings_accumulator_bytes: 16,
            head_task_descriptor_bytes: 8,
            producer_tile_rows: 1024,
            producer_tile_bytes: 4096,
            staged_output_slots: 2,
            staged_output_bytes: 88,
        };
        assert_eq!(base.descriptor_count::<u64>(), 6);
        assert_eq!(
            CommitTileBudget { bytes: 119, ..base }.descriptor_count::<u64>(),
            0
        );
    }

    #[test]
    fn unordered_selection_uses_occurrence_ties_and_exclusive_watermark() {
        let source = [9_u8, 4, 2, 7, 3, 8];
        let mut replay = Rows::new(&source);
        let first = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        let first_rows: Vec<_> = first.rows.iter().map(|row| row.descriptor).collect();
        assert_eq!(first_rows, [2, 3]);
        assert_eq!(first.tail, CommitTileTail::ContinueAfterWatermark);

        let second = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            Some((3, 4)),
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        let second_rows: Vec<_> = second.rows.iter().map(|row| row.descriptor).collect();
        assert_eq!(second_rows, [4, 7]);
        assert_eq!(second.tail, CommitTileTail::ContinueAfterWatermark);

        let last = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            Some((7, 3)),
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(
            last.rows
                .iter()
                .map(|row| row.descriptor)
                .collect::<Vec<_>>(),
            [8, 9]
        );
        assert_eq!(last.tail, CommitTileTail::Exhausted);
    }

    #[test]
    fn k_one_selection_reserves_exactly_one_descriptor() {
        let source = [3_u8, 1, 2];
        let mut replay = Rows::new(&source);
        let tile = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(1, std::mem::size_of::<SelectedCommit<u8, u8>>() as u64, 0),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(tile.rows.len(), 1);
        assert_eq!(tile.rows.capacity(), 1);
        assert_eq!(tile.rows[0].descriptor, 1);
        assert_eq!(BoundedMaxHeap::<u8>::try_new(1).unwrap().capacity(), 1);
    }

    #[test]
    fn unordered_selection_sorts_a_larger_tile_in_the_admitted_allocation() {
        let source: Vec<u8> = (0..64).rev().collect();
        let mut replay = Rows::new(&source);
        let tile = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(
                32,
                32 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(
            tile.rows
                .iter()
                .map(|row| row.descriptor)
                .collect::<Vec<_>>(),
            (0..32).collect::<Vec<_>>()
        );
        assert_eq!(tile.rows.capacity(), 32);
        assert_eq!(tile.tail, CommitTileTail::ContinueAfterWatermark);
    }

    #[test]
    fn unordered_replay_and_cancellation_fail_without_returning_a_partial_tile() {
        let source = [8_u8, 1, 4, 2];
        let mut replay = Rows::new(&source);
        let mut polls = 0_usize;
        let cancelled = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || {
                polls += 1;
                if polls == 3 {
                    Err("cancelled")
                } else {
                    Ok(())
                }
            },
        );
        assert!(matches!(
            cancelled,
            Err(CommitTileError::Cancelled("cancelled"))
        ));

        let mut replay = Rows {
            source: &source,
            fail_at: Some(2),
        };
        let failed = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        );
        assert!(matches!(
            failed,
            Err(CommitTileError::Replay("replay stopped"))
        ));
    }

    #[test]
    fn cancellation_precedes_zero_capacity_when_demand_exists() {
        let source = [1_u8];
        let mut replay = Rows::new(&source);
        let cancelled = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(0, 0, 0),
            true,
            || Err::<(), _>("cancelled"),
        );
        assert!(matches!(
            cancelled,
            Err(CommitTileError::Cancelled("cancelled"))
        ));

        let mut replay = Rows::new(&source);
        let no_demand = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(0, 0, 0),
            false,
            || Err::<(), _>("must not poll without demand"),
        )
        .unwrap();
        assert!(no_demand.rows.is_empty());
        assert_eq!(no_demand.tail, CommitTileTail::Exhausted);
    }

    #[test]
    fn unordered_empty_suffix_reports_exhaustion() {
        let source = [1_u8, 2];
        let mut replay = Rows::new(&source);
        let tile = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            Some((2, 1)),
            budget(
                3,
                3 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert!(tile.rows.is_empty());
        assert_eq!(tile.tail, CommitTileTail::Exhausted);
    }

    #[test]
    fn exact_k_eligible_rows_at_end_of_stream_are_exhausted() {
        let source = [2_u8, 4];
        let mut replay = Rows::new(&source);
        let tile = select_unordered_commit_tile(
            &mut replay,
            |row| *row,
            None,
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(
            tile.rows
                .iter()
                .map(|row| row.descriptor)
                .collect::<Vec<_>>(),
            [2, 4]
        );
        assert_eq!(tile.tail, CommitTileTail::Exhausted);
    }

    #[test]
    fn equal_post_keys_keep_each_occurrence_across_watermark_tiles() {
        let source = [40_u8, 41, 42];
        let mut replay = Rows::new(&source);
        let first = select_unordered_commit_tile(
            &mut replay,
            |_| 1_u8,
            None,
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(
            first
                .rows
                .iter()
                .map(|row| row.descriptor)
                .collect::<Vec<_>>(),
            [40, 41]
        );
        assert_eq!(
            first
                .rows
                .iter()
                .map(|row| row.occurrence)
                .collect::<Vec<_>>(),
            [0, 1]
        );

        let next = select_unordered_commit_tile(
            &mut replay,
            |_| 1_u8,
            Some((1, 1)),
            budget(
                2,
                2 * std::mem::size_of::<SelectedCommit<u8, u8>>() as u64,
                0,
            ),
            true,
            || Ok::<(), &'static str>(()),
        )
        .unwrap();
        assert_eq!(
            next.rows
                .iter()
                .map(|row| row.descriptor)
                .collect::<Vec<_>>(),
            [42]
        );
        assert_eq!(next.rows[0].occurrence, 2);
        assert_eq!(next.tail, CommitTileTail::Exhausted);
    }

    #[test]
    fn packed_edge_order_is_unsigned_transition_then_post_key_then_occurrence() {
        use super::PackedEdgeOrder;
        let ten = PackedEdgeOrder {
            transition: &b"10"[..],
            post_key: &b"{\"x\":1}"[..],
            occurrence: 9,
        };
        let two = PackedEdgeOrder {
            transition: &b"2"[..],
            post_key: &b"{\"x\":0}"[..],
            occurrence: 0,
        };
        let same_transition = PackedEdgeOrder {
            transition: &b"10"[..],
            post_key: &b"{\"x\":1}"[..],
            occurrence: 10,
        };
        assert!(ten < two);
        assert!(ten < same_transition);

        // A leased/projected descriptor may itself implement streamed Ord;
        // the order wrapper borrows it directly and gathers no bytes.
        let projected = fsl_eval::simulation::StateKey::from_canonical_bytes(b"projected".to_vec());
        let borrowed_projection = PackedEdgeOrder {
            transition: &b"10"[..],
            post_key: &projected,
            occurrence: 11,
        };
        let projected_after =
            fsl_eval::simulation::StateKey::from_canonical_bytes(b"projected-after".to_vec());
        let borrowed_projection_after = PackedEdgeOrder {
            transition: &b"10"[..],
            post_key: &projected_after,
            occurrence: 12,
        };
        assert!(borrowed_projection < borrowed_projection_after);
    }

}

#[cfg(test)]
include!("check_tests.rs");
