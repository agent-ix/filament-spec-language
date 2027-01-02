// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed action and predicate contracts over canonical rows (FR-1097-AC-9, -10).

use super::expansion::ExpansionFailure;
use super::model::native_ir::{NativeIrUnsupported, NativeRank, NativeSourceLocus};
use super::model::{AdmittedRoot, FixedStageWorkspace, FrameArmWorkspace, ModelKeyExpansionError};
use super::model::{ModelFinding, PredicateReading};
use super::model::{NativeExpansionProviderStop, NativeKernelProviderFailure};
use super::{NativeParentOrdinal, NativeRowOrdinal};
use crate::context::EvalContext;
use crate::temporal::UndefinedCause;
use filament_checked::key::DeclarationKey;
use filament_exact::Bounds;
use filament_exact::{FieldValue, ObjectReference, StorageLease, Value};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval_kernel::model_rows::{
    ModelRowAdmission, ModelRowError, ModelRowId, ModelRowSourceWitness, SchemaRows,
};
use fsl_eval_kernel::row_view::{
    FieldId, RetainedRow, RowBuffer, RowBufferError, RowField, RowObject, RowObjectId, RowSchema,
    RowVariant,
};
pub use fsl_eval_kernel::row_view::{RowRef, ValueRef};
use fsl_eval_kernel::row_view::{ValueChild, ValueSelector};
use fsl_semantics::model::object_environment::ReferenceOriginIndices;
use ix_trace_rs::implements;
use std::sync::Arc;
use thiserror::Error;

/// Stable code for a semantic row-layout failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RowLayoutErrorCode {
    /// The requested model value family is not supported by this layout.
    UnsupportedDomain,
    /// The caller-owned row buffer could not grow.
    Allocation,
    /// The layout schema is malformed.
    InvalidSchema,
    /// Row bytes do not match the layout's exact length.
    InvalidLength,
    /// Canonical padding bits are non-zero.
    NonCanonicalPadding,
    /// A row or field belongs to another schema.
    WrongSchema,
    /// The requested field does not exist in this layout.
    UnknownField,
    /// An invalid selector, absent payload or position outside a collection.
    InvalidPath,
    /// Two updates select the same object presence or field slot.
    DuplicateTarget,
    /// An update names an object or field outside this checked layout.
    UnknownTarget,
    /// Evaluation or storage stopped while applying an update.
    Stopped,
}

/// Typed row-layout failure envelope.
#[derive(Clone, Debug, Error, Eq, PartialEq)]
#[error("row layout failure: {code:?}")]
pub struct RowLayoutError {
    /// Stable failure classification.
    pub code: RowLayoutErrorCode,
    /// Original kernel stop when a bounded row operation failed.
    pub stop: Option<filament_exact::Stop>,
}

impl RowLayoutError {
    /// Construct a typed layout failure.
    #[must_use]
    pub const fn new(code: RowLayoutErrorCode) -> Self {
        Self { code, stop: None }
    }

    pub(super) fn stopped(stop: filament_exact::Stop) -> Self {
        Self {
            code: RowLayoutErrorCode::Stopped,
            stop: Some(stop),
        }
    }
}

impl From<RowBufferError> for RowLayoutError {
    fn from(_: RowBufferError) -> Self {
        Self::new(RowLayoutErrorCode::Allocation)
    }
}

impl From<fsl_eval_kernel::row_view::RowReadError> for RowLayoutError {
    fn from(error: fsl_eval_kernel::row_view::RowReadError) -> Self {
        use fsl_eval_kernel::row_view::RowReadError;
        let code = match error {
            RowReadError::InvalidSchema => RowLayoutErrorCode::InvalidSchema,
            RowReadError::InvalidLength | RowReadError::OutOfBounds => {
                RowLayoutErrorCode::InvalidLength
            }
            RowReadError::NonCanonicalPadding => RowLayoutErrorCode::NonCanonicalPadding,
            RowReadError::WrongSchema => RowLayoutErrorCode::WrongSchema,
        };
        Self::new(code)
    }
}

/// Semantic encoder and checked field reader for one immutable row schema.
pub trait RowLayout: Send + Sync {
    /// Input from which this immutable layout is prepared.
    type Input<'a>
    where
        Self: 'a;
    /// Checked semantic state accepted by this layout.
    type State<'a>
    where
        Self: 'a;

    /// Prepare and validate a layout before row execution begins.
    #[implements("FR-1097-AC-7")]
    fn try_new(input: &Self::Input<'_>, bounds: &Bounds) -> Result<Self, RowLayoutError>
    where
        Self: Sized;

    /// Return the exact immutable schema identity and byte shape.
    fn schema(&self) -> RowSchema;

    /// Encode the complete semantic state into the caller-owned output buffer.
    #[implements("FR-1097-AC-7")]
    fn encode_fields(
        &self,
        state: &Self::State<'_>,
        out: &mut RowBuffer,
        bounds: &Bounds,
    ) -> Result<(), RowLayoutError>;

    /// Replace the output buffer with a complete deterministic encoding.
    #[implements("FR-1097-AC-7")]
    fn encode(
        &self,
        state: &Self::State<'_>,
        out: &mut RowBuffer,
        bounds: &Bounds,
    ) -> Result<(), RowLayoutError> {
        out.clear();
        match self
            .encode_fields(state, out, bounds)
            .and_then(|()| out.try_row(self.schema()).map(|_| ()).map_err(Into::into))
        {
            Ok(()) => Ok(()),
            Err(error) => {
                out.clear();
                Err(error)
            }
        }
    }

    /// Resolve one checked field identity to its schema-bound byte range.
    fn field(&self, field: FieldId) -> Result<RowField, RowLayoutError>;

    /// Prepare a schema-bound object-presence handle.
    fn object(&self, object: RowObjectId) -> Result<RowObject, RowLayoutError>;

    /// Read whether the prepared object is present in this canonical row.
    fn contains(&self, row: RowRef<'_>, object: &RowObject) -> Result<bool, RowLayoutError>;

    /// Read the owner-issued active variant of a present object.
    fn variant<'a>(
        &'a self,
        row: RowRef<'_>,
        object: &RowObject,
    ) -> Result<Option<RowVariant<'a>>, RowLayoutError>;

    /// Validate schema, exact row length, and canonical padding.
    fn validate<'a>(&self, bytes: &'a [u8]) -> Result<RowRef<'a>, RowLayoutError> {
        RowRef::try_from_bytes(bytes, self.schema()).map_err(Into::into)
    }

    /// Read one typed scalar or nested value from a row validated against this layout.
    #[implements("FR-1097-AC-7")]
    fn read<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &RowField,
    ) -> Result<ValueRef<'a>, RowLayoutError>;

    /// Visit immediate children of a checked field or nested path in declared
    /// or canonical order. Empty values emit nothing. Invalid paths fail
    /// before the first child. Propagate the first visitor failure.
    #[implements("FR-1097-AC-7")]
    fn visit_children<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &RowField,
        path: &[ValueSelector],
        visit: impl FnMut(ValueChild<'a>) -> Result<(), RowLayoutError>,
    ) -> Result<(), RowLayoutError>;
}

/// One simultaneous update to a checked row.
#[derive(Clone, Copy, Debug)]
pub enum RowUpdate<'a> {
    /// Replace one checked field value.
    Field {
        /// Population declaration owning the field.
        population: &'a DeclarationKey,
        /// Object identity in its exact model universe.
        object: &'a ObjectReference,
        /// Checked field declaration.
        field: &'a DeclarationKey,
        /// Explicit field state; absence, null and a present value are distinct.
        value: &'a FieldValue,
    },
    /// Create one object with the concrete variant named by its reference type.
    Create {
        /// Population declaration owning the object.
        population: &'a DeclarationKey,
        /// Object identity in its exact model universe.
        object: &'a ObjectReference,
    },
    /// Remove one existing object from its population.
    Remove {
        /// Population declaration owning the object.
        population: &'a DeclarationKey,
        /// Object identity in its exact model universe.
        object: &'a ObjectReference,
    },
}

/// The semantic point at which a row is observed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationPhase {
    /// At an admitted initial position before discovery assigns an ordinal.
    Initial,
    /// Before an operation is selected.
    Parent,
    /// At a candidate post-state.
    Successor,
    /// At a property-specific history position.
    Historical,
}

/// One borrowed observation used to bind a predicate.
#[derive(Clone, Copy, Debug)]
pub struct Observation<'a> {
    pub(super) owner: &'a std::sync::Arc<()>,
    pub(super) relation: Option<BorrowedRelationKey>,
    pub(super) step: Option<StepRef<'a>>,
    pub(super) parent_origins: Option<&'a ReferenceOriginIndices>,
    /// The row being observed.
    pub(super) row: RowRef<'a>,
    /// Stable occurrence within the checked source.
    pub(super) occurrence: &'a OccurrenceKey,
    /// Receiver identity, when bound to an object.
    pub(super) receiver: Option<&'a ObjectReference>,
    /// Ordered typed argument values.
    pub(super) arguments: &'a [ValueRef<'a>],
    /// A selected return value, distinct from a resultless operation.
    pub(super) result: Option<ValueRef<'a>>,
    /// Selected candidate when observing a particular choice.
    pub(super) choice: Option<NativeRank>,
    /// Observation phase.
    pub(super) phase: ObservationPhase,
}

/// Complete borrowed context that can affect action or predicate semantics.
#[derive(Clone, Copy, Debug)]
pub struct ObservationContext<'a> {
    pub(super) owner: &'a std::sync::Arc<()>,
    pub(super) initial: Option<(
        BorrowedRelationKey,
        RowRef<'a>,
        &'a super::model::ModelSimState,
    )>,
    pub(super) relation: Option<(u64, super::NativeParentOrdinal, u64, RowRef<'a>)>,
    pub(super) step: Option<StepRef<'a>>,
    pub(super) predicate: Option<Observation<'a>>,
    pub(super) parent_origins: Option<&'a ReferenceOriginIndices>,
    pub(super) origin_custody: OriginCustody<'a>,
    /// Complete ordered set of participating rows.
    pub(super) observations: &'a [Observation<'a>],
    /// Required ordered model and product history.
    pub(super) history: &'a [Observation<'a>],
    /// Current clock observations required by timed consumers.
    pub(super) clocks: &'a [ClockObservation<'a>],
    /// The actual per-parent candidate limit. Zero admits no candidate.
    pub(super) candidate_limit: u64,
}

/// Authority for the reference origins carried by this observation.
#[derive(Clone, Copy, Debug)]
pub(super) enum OriginCustody<'a> {
    Unbound,
    Original,
    Committed(&'a RetainedRowOrigins),
}

impl OriginCustody<'_> {
    pub(super) fn is_authenticated(self) -> bool {
        !matches!(self, Self::Unbound)
    }
}

/// One typed clock read carried with a complete observation context.
#[derive(Clone, Copy, Debug)]
pub struct ClockObservation<'a> {
    /// Checked clock identity.
    pub(super) clock: &'a DeclarationKey,
    /// Exact current clock value.
    pub(super) value: ValueRef<'a>,
}

impl<'a> Observation<'a> {
    /// Current owner-validated row.
    pub fn row(self) -> RowRef<'a> {
        self.row
    }
    /// Original claim and syntax occurrence.
    pub fn occurrence(self) -> &'a OccurrenceKey {
        self.occurrence
    }
    /// Applicable checked receiver.
    pub fn receiver(self) -> Option<&'a ObjectReference> {
        self.receiver
    }
    /// Arguments in source order.
    pub fn arguments(self) -> &'a [ValueRef<'a>] {
        self.arguments
    }
    /// Result in the observed operation scope.
    pub fn result(self) -> Option<ValueRef<'a>> {
        self.result
    }
    /// Selected alternative in that scope.
    pub fn choice(self) -> Option<NativeRank> {
        self.choice
    }
    /// Point in the transition where this observation is applicable.
    pub fn phase(self) -> ObservationPhase {
        self.phase
    }

    /// Lend this checked observation as one historical item in a later context.
    pub fn as_historical(self) -> Self {
        Self {
            phase: ObservationPhase::Historical,
            ..self
        }
    }
}

impl<'a> ObservationContext<'a> {
    pub(super) fn for_successor(
        owner: &'a std::sync::Arc<()>,
        relation: BorrowedRelationKey,
        parent: super::NativeParentOrdinal,
        step: StepRef<'a>,
        candidate_limit: u64,
    ) -> Option<Self> {
        let OccurrenceSource::General {
            relation: issued_relation,
            parent: issued_parent,
            visit,
            enabled: true,
            ..
        } = step.occurrence.0
        else {
            return None;
        };
        if issued_relation != relation.0 || issued_parent != parent {
            return None;
        }
        Some(Self {
            owner,
            initial: None,
            relation: Some((issued_relation, parent, visit, step.parent)),
            step: Some(step),
            predicate: None,
            parent_origins: step.parent_origins,
            origin_custody: if step.authenticated_origins {
                OriginCustody::Original
            } else {
                OriginCustody::Unbound
            },
            observations: &[],
            history: step.history,
            clocks: step.clocks,
            candidate_limit,
        })
    }

    /// Add checked earlier readings to a parent context. Every reading must
    /// belong to this relation and be explicitly marked historical.
    #[implements("FR-1097-AC-10")]
    pub fn with_history(mut self, history: &'a [Observation<'a>]) -> Option<Self> {
        if history
            .iter()
            .any(|observation| !self.owns_history(observation))
        {
            return None;
        }
        self.history = history;
        Some(self)
    }

    /// Participating observations in their original order.
    pub fn observations(&self) -> &[Observation<'a>] {
        self.observations
    }
    /// Search limit for the current parent.
    pub fn candidate_limit(&self) -> u64 {
        self.candidate_limit
    }

    /// The checked predecessor, if this context belongs to a relation visit.
    pub fn pre_state(&self) -> Option<RowRef<'a>> {
        self.relation.map(|(_, _, _, row)| row)
    }

    /// Current row of an admitted initial position, retained parent, or successor.
    pub fn current_state(&self) -> Option<RowRef<'a>> {
        self.step
            .map(StepRef::post_state)
            .or_else(|| self.initial.map(|(_, row, _)| row))
            .or_else(|| self.pre_state())
    }

    /// Semantic phase of this producer-issued position.
    pub fn phase(&self) -> ObservationPhase {
        if self.step.is_some() {
            ObservationPhase::Successor
        } else if self.initial.is_some() {
            ObservationPhase::Initial
        } else {
            ObservationPhase::Parent
        }
    }

    pub(super) fn relation_key(&self) -> Option<BorrowedRelationKey> {
        self.initial.map(|(relation, ..)| relation).or_else(|| {
            self.relation
                .map(|(relation, ..)| BorrowedRelationKey(relation))
        })
    }

    /// The exact bound operation, receiver, arguments, result and choice of
    /// the issued successor, when this is a successor observation.
    pub fn binding(&self) -> Option<StepRef<'a>> {
        self.step
    }

    /// Whether this reading belongs to the complete issued observation.
    #[implements("FR-1097-AC-10")]
    pub(super) fn observes(&self, observation: Observation<'_>) -> bool {
        if !std::sync::Arc::ptr_eq(self.owner, observation.owner) {
            return false;
        }
        let observations = match observation.phase {
            ObservationPhase::Historical => self.history,
            ObservationPhase::Initial | ObservationPhase::Parent | ObservationPhase::Successor => {
                self.observations
            }
        };
        observations
            .iter()
            .chain(self.predicate.iter())
            .any(|issued| {
                std::sync::Arc::ptr_eq(self.owner, issued.owner)
                    && issued.relation == observation.relation
                    && issued.occurrence == observation.occurrence
                    && issued.phase == observation.phase
                    && issued.row == observation.row
                    && std::ptr::eq(issued.row.bytes(), observation.row.bytes())
                    && issued.receiver == observation.receiver
                    && issued.arguments == observation.arguments
                    && issued.result == observation.result
                    && issued.choice == observation.choice
            })
    }
    fn owns_history(&self, observation: &Observation<'_>) -> bool {
        observation.phase == ObservationPhase::Historical
            && std::sync::Arc::ptr_eq(observation.owner, self.owner)
            && observation.relation == self.relation_key()
    }

    /// Select one clause's earlier occurrence, counting from the latest.
    #[implements("FR-1097-AC-10")]
    pub fn historical(&self, key: &OccurrenceKey, offset: usize) -> Option<Observation<'a>> {
        self.history
            .iter()
            .rev()
            .filter(|observation| self.owns_history(observation) && observation.occurrence == key)
            .nth(offset)
            .copied()
    }
    /// Select a checked clock in this environment.
    pub fn clock(&self, key: &DeclarationKey) -> Option<ValueRef<'a>> {
        self.clocks.iter().find(|c| c.clock == key).map(|c| c.value)
    }
}

/// A row buffer with custody of its graph payload's Builder charge.
#[derive(Debug)]
pub(super) struct CheckedRowBuffer {
    row: RowBuffer,
    graph_lease: Option<StorageLease>,
}

impl CheckedRowBuffer {
    pub(super) fn new() -> Self {
        Self {
            row: RowBuffer::new(),
            graph_lease: None,
        }
    }

    pub(super) fn try_row(
        &self,
        schema: RowSchema,
    ) -> Result<RowRef<'_>, fsl_eval_kernel::row_view::RowReadError> {
        self.row.try_row(schema)
    }

    pub(super) fn as_slice(&self) -> &[u8] {
        self.row.as_slice()
    }

    /// Discard graph bytes before returning their reservation to the request.
    pub(super) fn clear_graph_component(&mut self) {
        if self.graph_lease.is_some() {
            self.row.clear();
            self.graph_lease = None;
        }
    }

    /// Drop the payload directory together with its contents before releasing
    /// the producer's candidate budget.
    pub(super) fn discard_candidate_payloads(&mut self) {
        self.row = RowBuffer::new();
        self.graph_lease = None;
    }

    /// Replace the row under the existing owner. The writer clears ordinary
    /// partial output and this buffer clears any charged output on failure.
    pub(super) fn write<E>(
        &mut self,
        write: impl FnOnce(&mut RowBuffer, &mut Option<StorageLease>) -> Result<(), E>,
    ) -> Result<(), E> {
        self.clear_graph_component();
        let result = write(&mut self.row, &mut self.graph_lease);
        if result.is_err() {
            self.clear_graph_component();
        }
        result
    }
}

/// Reusable worker-owned scratch for one action expansion.
#[derive(Debug)]
pub struct ExpansionScratch<'a> {
    bytes: &'a mut [u8],
    pub(super) successor: CheckedRowBuffer,
    pub(super) frame_arms: FrameArmWorkspace,
    pub(super) fixed_stage: FixedStageWorkspace,
}

impl<'a> ExpansionScratch<'a> {
    /// Borrow worker scratch and reuse one successor buffer across visits.
    #[must_use]
    pub fn new(bytes: &'a mut [u8]) -> Self {
        Self {
            bytes,
            successor: CheckedRowBuffer::new(),
            frame_arms: FrameArmWorkspace::default(),
            fixed_stage: FixedStageWorkspace::default(),
        }
    }

    /// The fixed slice cannot grow beyond the caller's allocation.
    #[must_use]
    pub fn bytes(&mut self) -> &mut [u8] {
        self.bytes
    }
}

/// Identity of one position issued by the owner of the prepared relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ActionOccurrence(OccurrenceSource);

/// Opaque identity of the prepared relation that issues checked steps.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BorrowedRelationKey(pub(super) u64);

/// Lossless compact storage for a general checked occurrence. The issuing
/// relation, parent, visit and position are retained without a public
/// constructor; only successful producer events can use this representation.
#[derive(Clone, Copy, Debug)]
pub struct RetainedGeneralOccurrence {
    relation: u64,
    parent: u64,
    visit: u64,
    ordinal: u32,
}

impl RetainedGeneralOccurrence {
    /// Restore the exact occurrence originally issued by the relation.
    pub fn occurrence(self) -> ActionOccurrence {
        ActionOccurrence::general(
            self.relation,
            super::NativeParentOrdinal(u128::from(self.parent)),
            self.visit,
            NativeRowOrdinal(u128::from(self.ordinal)),
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum OccurrenceSource {
    Stored(super::NativeCandidateId),
    General {
        relation: u64,
        parent: super::NativeParentOrdinal,
        visit: u64,
        enabled: bool,
        ordinal: NativeRowOrdinal,
        result_rank: u128,
    },
}

// A domain count fits in u128, so the maximum value cannot be a result index.
const NO_RESULT_RANK: u128 = u128::MAX;

impl ActionOccurrence {
    /// Compact the successful general occurrence when both original indices
    /// fit. Other occurrences still use the complete representation.
    pub fn retain_general(self) -> Option<RetainedGeneralOccurrence> {
        let OccurrenceSource::General {
            relation,
            parent,
            visit,
            enabled: true,
            ordinal,
            result_rank: NO_RESULT_RANK,
        } = self.0
        else {
            return None;
        };
        Some(RetainedGeneralOccurrence {
            relation,
            parent: u64::try_from(parent.0).ok()?,
            visit,
            ordinal: u32::try_from(ordinal.0).ok()?,
        })
    }

    /// Synthetic store-test position. Relation IDs start at one, so no
    /// prepared producer will accept this as a selectable witness.
    #[cfg(feature = "test-support")]
    pub fn store_fixture(ordinal: NativeRowOrdinal) -> Self {
        Self::general(0, super::NativeParentOrdinal(0), 0, ordinal).disabled()
    }

    /// Bind a native occurrence only through its producer-validated post-key.
    pub fn from_projection(key: &super::NativeKeyProjection) -> Self {
        Self(OccurrenceSource::Stored(key.candidate()))
    }

    pub(super) fn disabled(mut self) -> Self {
        if let OccurrenceSource::General { enabled, .. } = &mut self.0 {
            *enabled = false;
        }
        self
    }

    pub(super) fn general(
        relation: u64,
        parent: super::NativeParentOrdinal,
        visit: u64,
        ordinal: NativeRowOrdinal,
    ) -> Self {
        Self(OccurrenceSource::General {
            relation,
            parent,
            visit,
            enabled: true,
            ordinal,
            result_rank: NO_RESULT_RANK,
        })
    }

    pub(super) fn with_result_rank(mut self, rank: u128) -> Self {
        if let OccurrenceSource::General { result_rank, .. } = &mut self.0 {
            *result_rank = rank;
        }
        self
    }

    /// Original result position in an all-results expansion.
    /// Ordinary expansion and resultless actions have no result rank.
    pub fn result_rank(self) -> NativeRank {
        match self.0 {
            OccurrenceSource::General { result_rank, .. } if result_rank != NO_RESULT_RANK => {
                NativeRank::Present(result_rank)
            }
            _ => NativeRank::Absent,
        }
    }

    pub(super) fn issued_for(self, session: u64) -> bool {
        matches!(self.0, OccurrenceSource::General { visit, .. } if visit == session)
    }

    pub(super) fn position_in(
        self,
        binding: u64,
        parent_id: super::NativeParentOrdinal,
    ) -> Option<u128> {
        match self.0 {
            OccurrenceSource::General {
                relation,
                parent,
                ordinal,
                enabled: true,
                ..
            } if relation == binding && parent == parent_id => Some(ordinal.0),
            _ => None,
        }
    }

    /// Original position for ordered publication. This alone is not an identity.
    pub fn ordinal(self) -> NativeRowOrdinal {
        match self.0 {
            OccurrenceSource::Stored(id) => id.global_ordinal,
            OccurrenceSource::General { ordinal, .. } => ordinal,
        }
    }
}

/// Lazy label encoder borrowed from the exact producer of a successful step.
pub(super) trait TransitionLabel {
    fn encode(&self, ctx: &EvalContext<'_>)
        -> Result<std::sync::Arc<[u8]>, ModelKeyExpansionError>;
}

pub(super) trait DeferredStepEffects {
    fn visit<'a>(
        &'a self,
        visit: &mut dyn FnMut(RowUpdate<'a>) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure>;
}

#[derive(Clone, Copy)]
pub(super) enum StepEffects<'a> {
    Bound(&'a [RowUpdate<'a>]),
    Deferred(&'a dyn DeferredStepEffects),
}

/// A selected deterministic choice, issued only for a legal successor.
#[derive(Clone)]
pub struct BoundChoice<'a> {
    pub(super) parent: RowRef<'a>,
    pub(super) occurrence: ActionOccurrence,
    pub(super) prepared: Option<triomphe::Arc<super::model::StagedStep>>,
}

impl std::fmt::Debug for BoundChoice<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BoundChoice")
            .field("occurrence", &self.occurrence)
            .finish_non_exhaustive()
    }
}

impl BoundChoice<'_> {
    /// Position of this legal alternative in the original parent expansion.
    pub fn occurrence(&self) -> ActionOccurrence {
        self.occurrence
    }
}

/// A checked invocation and its ordered legal alternatives. A completed
/// invocation with no legal alternative still produces a group.
pub struct BoundChoiceGroup<'group, 'parent> {
    pub(super) operation: &'group DeclarationKey,
    pub(super) receiver: &'group ObjectReference,
    pub(super) arguments: &'group [(String, Value)],
    pub(super) choices: &'group [BoundChoice<'parent>],
}

impl<'group, 'parent> BoundChoiceGroup<'group, 'parent> {
    /// Checked operation declaration of the completed group.
    pub fn operation(&self) -> &DeclarationKey {
        self.operation
    }
    /// Checked receiver of the completed group.
    pub fn receiver(&self) -> &ObjectReference {
        self.receiver
    }
    /// Exact argument values of the completed group in declaration order.
    pub fn arguments(&self) -> &[(String, Value)] {
        self.arguments
    }
    /// Legal alternatives in original occurrence order, before any draw.
    pub fn alternatives(&self) -> &'group [BoundChoice<'parent>] {
        self.choices
    }

    /// Use the existing sampler with one exact workload weight per alternative.
    /// Empty and singleton groups consume no draw.
    #[implements("FR-1097-AC-9")]
    pub fn choose(
        &self,
        weights: &[filament_exact::Rational],
        source: &mut super::ChoiceSource<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Option<BoundChoice<'parent>>, ChoiceGroupError> {
        if weights.len() != self.choices.len() {
            return Err(ChoiceGroupError::WeightCount);
        }
        if weights.is_empty() {
            return Ok(None);
        }
        let selected = source
            .choose(weights, eval)
            .map_err(ChoiceGroupError::Draw)?;
        self.choices
            .get(selected)
            .cloned()
            .map(Some)
            .ok_or(ChoiceGroupError::InvalidChoice)
    }
}

/// The original draw error, or an inconsistent selection request.
#[derive(Debug, Error)]
pub enum ChoiceGroupError {
    /// The weights do not describe the complete ordered group.
    #[error("choice weights do not match the legal alternatives")]
    WeightCount,
    /// The draw source refused or departed from its original record.
    #[error("choice draw failed: {0:?}")]
    Draw(super::DrawError),
    /// The source returned a position outside the group it was given.
    #[error("choice draw returned an invalid position")]
    InvalidChoice,
}

/// Events at the ordered choice preparation boundary.
pub enum ChoiceGroupEvent<'group, 'parent> {
    /// A parent finding, delivered before any completed invocation group.
    Finding {
        /// Original candidate occurrence for this finding.
        occurrence: ActionOccurrence,
        /// Individual contract finding and its clause identity.
        finding: &'group ModelFinding,
    },
    /// The parent finding preflight has completed.
    PreflightComplete,
    /// One complete checked invocation, including an empty alternative set.
    Complete(BoundChoiceGroup<'group, 'parent>),
}

/// A retained row and its original typed occurrence and origin custody.
#[derive(Clone, Debug)]
pub struct RetainedStep {
    row: ModelRowId,
    occurrence: ActionOccurrence,
    origins: Option<ReferenceOriginIndices>,
}

impl RetainedStep {
    /// Original candidate origin indices with the actual explicit writes applied.
    pub fn reference_origins(&self) -> Option<&ReferenceOriginIndices> {
        self.origins.as_ref()
    }
}

/// The complete original row and its origin custody, retained together.
pub struct RetainedObservation {
    pub(super) relation: BorrowedRelationKey,
    pub(super) row: RetainedRow,
    pub(super) origins: Option<ReferenceOriginIndices>,
}

/// Producer-issued reference-origin custody without a copied model row.
///
/// Only the graph store's publisher can stamp this token with its committed
/// C1 row and C2 ordinal.
#[derive(Clone, Debug)]
pub struct RetainedRowOrigins {
    pub(super) relation: BorrowedRelationKey,
    pub(super) origins: Option<Arc<ReferenceOriginIndices>>,
    pub(super) authenticated: bool,
    pub(super) committed: Option<RetainedOriginBinding>,
}

#[derive(Clone, Debug)]
pub(super) struct RetainedOriginBinding {
    publisher: Arc<()>,
    admission: ModelRowAdmission,
    ordinal: NativeParentOrdinal,
}

/// Origin custody for the novel positions of one C2 graph store.
///
/// The store keeps this capability private and stages custody with the
/// original token and exact row ID as part of its miss transaction.
pub struct RetainedOriginPublisher {
    relation: BorrowedRelationKey,
    identity: Arc<()>,
    next_ordinal: u128,
}

/// Origin custody staged for one new C2 position.
///
/// Dropping this loan releases the reservation without advancing the publisher.
pub struct PreparedOriginReservation<'publisher> {
    next_ordinal: &'publisher mut u128,
    following_ordinal: u128,
    origins: RetainedRowOrigins,
}

impl PreparedOriginReservation<'_> {
    /// Attach this custody after successful C1 and C2 publication.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn commit(self) -> RetainedRowOrigins {
        *self.next_ordinal = self.following_ordinal;
        self.origins
    }
}

impl RetainedOriginPublisher {
    pub(super) fn new(relation: BorrowedRelationKey) -> Self {
        Self {
            relation,
            identity: Arc::new(()),
            next_ordinal: 0,
        }
    }

    /// Reserve custody from the admitted root whose row C1 actually queried.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn prepare_root(
        &mut self,
        root: &AdmittedRoot<'_>,
        source: ModelRowSourceWitness<'_>,
    ) -> Result<PreparedOriginReservation<'_>, ExpansionFailure> {
        if !source.matches(root.row()) {
            return Err(ExpansionFailure::fault(super::model::BROKEN));
        }
        self.prepare_new(source.admission(), root.retain_origins())
    }

    /// Reserve custody from the enabled occurrence that lent C1 its post row.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
    pub fn prepare_step(
        &mut self,
        step: StepRef<'_>,
        source: ModelRowSourceWitness<'_>,
    ) -> Result<PreparedOriginReservation<'_>, ExpansionFailure> {
        if !source.matches(step.post_state()) {
            return Err(ExpansionFailure::fault(super::model::BROKEN));
        }
        let origins = step
            .retain_origins()
            .map_err(|_| ExpansionFailure::fault(super::model::BROKEN))?;
        self.prepare_new(source.admission(), origins)
    }

    /// Reuse a prior position's committed custody for the same physical row.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub fn prepare_alias(
        &mut self,
        parent: &ObservationContext<'_>,
    ) -> Result<PreparedOriginReservation<'_>, ExpansionFailure> {
        let broken = || ExpansionFailure::fault(super::model::BROKEN);
        let OriginCustody::Committed(bound) = parent.origin_custody else {
            return Err(broken());
        };
        let binding = bound.committed.as_ref().ok_or_else(broken)?;
        let Some((relation, ordinal, ..)) = parent.relation else {
            return Err(broken());
        };
        if parent.phase() != ObservationPhase::Parent
            || self
                .owned_admission(
                    BorrowedRelationKey(relation),
                    binding.admission.id(),
                    ordinal,
                    bound,
                )
                .is_none()
        {
            return Err(broken());
        }
        self.prepare_new(binding.admission, bound.clone())
    }

    /// Prepare origin custody for this store's next committed position.
    ///
    /// A previously bound token is accepted only as an alias of the same
    /// committed row from an earlier position in this publisher.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    fn prepare_new(
        &mut self,
        admission: ModelRowAdmission,
        mut origins: RetainedRowOrigins,
    ) -> Result<PreparedOriginReservation<'_>, ExpansionFailure> {
        let broken = || ExpansionFailure::fault(super::model::BROKEN);
        if origins.relation != self.relation || !origins.authenticated {
            return Err(broken());
        }
        if let Some(source) = &origins.committed {
            if !Arc::ptr_eq(&source.publisher, &self.identity)
                || source.admission != admission
                || source.ordinal.0 >= self.next_ordinal
            {
                return Err(broken());
            }
        }
        let following_ordinal = self.next_ordinal.checked_add(1).ok_or_else(broken)?;
        origins.committed = Some(RetainedOriginBinding {
            publisher: Arc::clone(&self.identity),
            admission,
            ordinal: NativeParentOrdinal(self.next_ordinal),
        });
        Ok(PreparedOriginReservation {
            next_ordinal: &mut self.next_ordinal,
            following_ordinal,
            origins,
        })
    }

    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub(super) fn owned_admission(
        &self,
        relation: BorrowedRelationKey,
        row: ModelRowId,
        ordinal: NativeParentOrdinal,
        origins: &RetainedRowOrigins,
    ) -> Option<ModelRowAdmission> {
        let binding = origins.committed.as_ref()?;
        (self.relation == relation
            && origins.relation == relation
            && Arc::ptr_eq(&binding.publisher, &self.identity)
            && binding.admission.id() == row
            && binding.ordinal == ordinal)
            .then_some(binding.admission)
    }
}

impl RetainedObservation {
    /// Copy the retained row while sharing the original origin indices.
    pub fn try_clone(&self) -> Result<Self, RowLayoutError> {
        Ok(Self {
            relation: self.relation,
            row: self.row.try_clone().map_err(RowLayoutError::from)?,
            origins: self.origins.clone(),
        })
    }

    /// Borrow the producer's exact retained C1 row.
    pub fn row(&self) -> Result<RowRef<'_>, RowLayoutError> {
        self.row.row().map_err(RowLayoutError::from)
    }
}

impl RetainedStep {
    /// Exact row in the original C1 owner.
    pub fn row(&self) -> &ModelRowId {
        &self.row
    }

    /// Resolve the selected transition through the issuing relation.
    pub fn occurrence(&self) -> ActionOccurrence {
        self.occurrence
    }
}

/// One indivisible successful occurrence. All views borrow the same emission.
#[derive(Clone, Copy)]
pub struct StepRef<'a> {
    pub(super) parent: RowRef<'a>,
    pub(super) post_state: RowRef<'a>,
    pub(super) operation: &'a DeclarationKey,
    pub(super) receiver: Option<&'a ObjectReference>,
    pub(super) arguments: &'a [ValueRef<'a>],
    pub(super) exact_arguments: &'a [(String, Value)],
    pub(super) argument_ranks: &'a [NativeRank],
    pub(super) occurrence: ActionOccurrence,
    pub(super) choice: NativeRank,
    pub(super) result: Option<ValueRef<'a>>,
    pub(super) exact_result: Option<&'a Value>,
    pub(super) effects: StepEffects<'a>,
    pub(super) prepared: Option<&'a triomphe::Arc<super::model::StagedStep>>,
    pub(super) parent_origins: Option<&'a ReferenceOriginIndices>,
    pub(super) origins: Option<&'a ReferenceOriginIndices>,
    pub(super) authenticated_origins: bool,
    pub(super) history: &'a [Observation<'a>],
    pub(super) clocks: &'a [ClockObservation<'a>],
    pub(super) label: &'a dyn TransitionLabel,
}

impl std::fmt::Debug for StepRef<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("StepRef")
            .field("occurrence", &self.occurrence)
            .field("operation", self.operation)
            .finish_non_exhaustive()
    }
}

impl<'a> StepRef<'a> {
    /// Original rank of this checked result in an all-results expansion.
    pub fn result_rank(self) -> NativeRank {
        self.occurrence.result_rank()
    }

    /// Check the enabled emission's relation, borrowed parent row and ordinal.
    /// Use `is_successor_of_context` to also authenticate its sealed parent visit.
    pub fn is_successor_of(
        self,
        owner: BorrowedRelationKey,
        row: RowRef<'_>,
        ordinal: super::NativeParentOrdinal,
    ) -> bool {
        self.parent.schema() == row.schema()
            && std::ptr::eq(self.parent.bytes(), row.bytes())
            && matches!(
                self.occurrence.0,
                OccurrenceSource::General { relation, parent, enabled: true, .. }
                    if relation == owner.0 && parent == ordinal
            )
    }

    /// Authenticate this emission against the producer's exact parent visit.
    #[implements("FR-1097-AC-9")]
    pub fn is_successor_of_context(self, context: &ObservationContext<'_>) -> bool {
        let Some((relation, parent, visit, row)) = context.relation else {
            return false;
        };
        context.phase() == ObservationPhase::Parent
            && self.occurrence.issued_for(visit)
            && self.is_successor_of(BorrowedRelationKey(relation), row, parent)
            && self.parent == row
    }

    /// Select this legal occurrence without exposing a constructor for arbitrary choices.
    pub fn bound_choice(self) -> BoundChoice<'a> {
        BoundChoice {
            parent: self.parent,
            occurrence: self.occurrence,
            prepared: self.prepared.cloned(),
        }
    }

    /// Intern the candidate row while keeping its original occurrence and
    /// origin custody distinct even when the arena shares an equal row ID.
    #[implements("FR-1097-AC-9")]
    pub fn retain(self, owner: &mut impl SchemaRows) -> Result<RetainedStep, ModelRowError> {
        if owner.schema() != self.post_state.schema() {
            return Err(ModelRowError::WrongSchema);
        }
        Ok(RetainedStep {
            row: owner.intern_row(self.post_state)?,
            occurrence: self.occurrence,
            origins: self.origins.cloned(),
        })
    }

    /// Retain only this successful step's producer-issued reference origins.
    pub fn retain_origins(self) -> Result<RetainedRowOrigins, RowLayoutError> {
        let OccurrenceSource::General {
            relation,
            enabled: true,
            ..
        } = self.occurrence.0
        else {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        };
        Ok(RetainedRowOrigins {
            relation: BorrowedRelationKey(relation),
            origins: self.origins.cloned().map(Arc::new),
            authenticated: self.authenticated_origins,
            committed: None,
        })
    }

    /// Retain this exact candidate for a later parent visit.
    #[implements("FR-1097-AC-9")]
    pub fn retain_observation(self) -> Result<RetainedObservation, RowLayoutError> {
        let OccurrenceSource::General {
            relation,
            enabled: true,
            ..
        } = self.occurrence.0
        else {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        };
        Ok(RetainedObservation {
            relation: BorrowedRelationKey(relation),
            row: self.post_state.retain().map_err(RowLayoutError::from)?,
            origins: self.origins.cloned(),
        })
    }

    /// Canonical successor row, valid for the duration of this visit.
    pub fn post_state(self) -> RowRef<'a> {
        self.post_state
    }
    /// Checked declaration selected by this occurrence.
    pub fn operation(self) -> &'a DeclarationKey {
        self.operation
    }
    /// Effective receiver from the admitted population.
    pub fn receiver(self) -> Option<&'a ObjectReference> {
        self.receiver
    }
    /// Typed values in checked argument order.
    pub fn arguments(self) -> &'a [ValueRef<'a>] {
        self.arguments
    }
    /// Ranks relative to this operation's typed parameter domains.
    pub fn argument_ranks(self) -> &'a [NativeRank] {
        self.argument_ranks
    }
    /// Producer-issued candidate identity, preserved across duplicates.
    pub fn occurrence(self) -> ActionOccurrence {
        self.occurrence
    }
    /// Choice within this occurrence.
    pub fn choice(self) -> NativeRank {
        self.choice
    }
    /// Typed return value, if any.
    pub fn result(self) -> Option<ValueRef<'a>> {
        self.result
    }
    /// Visit actual writes, including writes that leave a field unchanged.
    pub fn visit_effects(
        self,
        mut visit: impl FnMut(RowUpdate<'a>) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        match self.effects {
            StepEffects::Bound(effects) => effects.iter().copied().try_for_each(visit),
            StepEffects::Deferred(effects) => effects.visit(&mut visit),
        }
    }
    /// Only a selected witness, retained edge or requested evidence needs a label.
    #[implements("FR-1097-AC-9")]
    pub fn encode_transition(
        self,
        ctx: &EvalContext<'_>,
    ) -> Result<std::sync::Arc<[u8]>, ModelKeyExpansionError> {
        self.label.encode(ctx)
    }
}

/// One ordered semantic event observed during candidate enumeration.
#[derive(Clone, Debug)]
pub enum ExpansionEvent<'a> {
    /// A checked candidate did not satisfy enabledness.
    Disabled {
        /// Canonical candidate occurrence.
        occurrence: ActionOccurrence,
    },
    /// An enabled candidate with a distinct successor.
    Enabled(StepRef<'a>),
    /// An enabled candidate whose successor equals its parent row.
    EnabledSelfLoop(StepRef<'a>),
    /// A finding established at the parent or candidate.
    Finding {
        /// Canonical source occurrence.
        occurrence: ActionOccurrence,
        /// Existing typed model finding.
        finding: &'a ModelFinding,
    },
    /// A candidate is semantically undefined.
    Undefined {
        /// Canonical candidate occurrence.
        occurrence: ActionOccurrence,
        /// Typed undefined cause.
        cause: &'a UndefinedCause,
    },
    /// A candidate was refused without a provider or execution fault.
    Refused {
        /// Canonical candidate occurrence.
        occurrence: ActionOccurrence,
        /// Existing typed predicate refusal.
        reason: &'a super::model::ClauseOutcome,
    },
}

/// Semantic result summary for one parent expansion.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExpansionSummary {
    /// Live receiver, operation and argument bindings visited by the cursor.
    /// A binding has one position even when its checked frame spans many rows.
    #[cfg(feature = "engine-probe")]
    pub binding_positions: u64,
    /// Number of admitted candidate occurrences.
    pub candidates: u64,
    /// Whether any operation was enabled, including an enabled self-loop.
    pub enabled: bool,
    /// Whether the parent produced a finding before successor admission.
    pub finding: bool,
}

/// Receives parent findings and ordered candidate emissions.
pub trait SuccessorSink {
    /// Error returned by an observer, including any typed row writer failure.
    type Error: From<ExpansionFailure>;

    /// Replace the resident reservation for this producer's scratch. The
    /// coordinator keeps a single lease across parents for the same workspace.
    /// A refusal leaves the old capacity and its custody intact.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn resize_producer(
        &mut self,
        _usage: fsl_foundation::native_execution_limits::ResidentUsage,
    ) -> Result<(), ExpansionFailure> {
        Ok(())
    }

    /// Free capacity on the coordinator's ledger for sizing a bounded page.
    /// Growth still requires admission through `resize_producer`.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    fn producer_room(&self) -> Option<fsl_foundation::native_execution_limits::ResidentUsage> {
        None
    }

    /// Lend the observer and a separate reservation on its producer's ledger.
    /// A demanded transition label keeps its reservation until observation
    /// returns. The reservation begins empty.
    fn with_label_reservation<R>(
        &mut self,
        visit: impl FnOnce(
            &mut Self,
            Option<fsl_foundation::native_execution_limits::ResidentLease<'_>>,
        ) -> R,
    ) -> R
    where
        Self: Sized,
    {
        visit(self, None)
    }

    /// Whether the consumer uses individual ordinary disabled positions.
    /// A false answer permits a proved range of disabled positions to be
    /// charged together. Typed findings and failures are still delivered.
    fn observes_disabled(&self) -> bool {
        true
    }

    /// The producer finished the parent findings and can now lend candidates.
    fn preflight_complete(&mut self, _eval: &mut EvalContext<'_>) -> Result<(), Self::Error> {
        Ok(())
    }

    /// Project an operational native action failure through the sink's error channel.
    fn native_provider_failure(&mut self, stop: NativeExpansionProviderStop) -> Self::Error {
        let cause = match stop.failure {
            NativeKernelProviderFailure::Allocation => "native-action-provider-allocation",
            NativeKernelProviderFailure::ScratchBoundUnknown => {
                "native-action-provider-scratch-bound"
            }
            NativeKernelProviderFailure::Backend => "native-action-provider-backend",
            NativeKernelProviderFailure::MalformedOutput => {
                "native-action-provider-malformed-output"
            }
        };
        ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            cause,
        ))
        .into()
    }

    /// Observe one event from the current parent. Successful emissions are
    /// ordered by unsigned canonical transition bytes, canonical post-state
    /// bytes, then original occurrence. Each event carries its original
    /// candidate position regardless of when it is emitted.
    #[implements("FR-1097-AC-9")]
    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error>;
}

/// Executes a prepared action from a borrowed row and complete context.
pub trait ActionKernel: Send + Sync {
    /// Enumerate parent findings first, then lend the ordered candidate events.
    #[implements("FR-1097-AC-9")]
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error>;
}

/// Statically selected interpreted or compiled action implementation.
pub enum PreparedAction<I, C> {
    /// General evaluator implementation.
    Interpreted {
        /// Ordinary checked evaluator.
        kernel: I,
        /// Typed reason and checked site if native preparation declined.
        decline: Option<(NativeIrUnsupported, NativeSourceLocus)>,
    },
    /// Optional compiled implementation.
    Compiled(C),
}

impl<I: ActionKernel, C: ActionKernel> ActionKernel for PreparedAction<I, C> {
    fn expand<S: SuccessorSink>(
        &self,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
        sink: &mut S,
    ) -> Result<ExpansionSummary, S::Error> {
        match self {
            Self::Interpreted { kernel, .. } => kernel.expand(parent, context, eval, scratch, sink),
            Self::Compiled(kernel) => kernel.expand(parent, context, eval, scratch, sink),
        }
    }
}

/// Evaluates one borrowed row observation.
pub trait RowPredicate: Send + Sync {
    /// Evaluate with occurrence, binding, phase and history already selected.
    #[implements("FR-1097-AC-10")]
    fn evaluate(
        &self,
        observation: Observation<'_>,
        eval: &mut EvalContext<'_>,
        context: &ObservationContext<'_>,
    ) -> Result<PredicateReading, ExpansionFailure>;
}

/// Statically selected direct, compiled, or general predicate implementation.
pub enum PreparedPredicate<D, C, E> {
    /// Direct read from the checked row view.
    Direct(D),
    /// Compiled predicate expression.
    Compiled(C),
    /// General checked evaluator implementation.
    Evaluated(E),
}

impl<D: RowPredicate, C: RowPredicate, E: RowPredicate> RowPredicate
    for PreparedPredicate<D, C, E>
{
    fn evaluate(
        &self,
        observation: Observation<'_>,
        eval: &mut EvalContext<'_>,
        context: &ObservationContext<'_>,
    ) -> Result<PredicateReading, ExpansionFailure> {
        match self {
            Self::Direct(predicate) => predicate.evaluate(observation, eval, context),
            Self::Compiled(predicate) => predicate.evaluate(observation, eval, context),
            Self::Evaluated(predicate) => predicate.evaluate(observation, eval, context),
        }
    }
}

#[cfg(test)]
mod compile_controls {
    use fsl_eval_kernel::row_view::PayloadIssuer;

    use super::*;
    use fsl_semantics::model::state::ModelState;

    struct LayoutFailureSink;

    impl SuccessorSink for LayoutFailureSink {
        type Error = super::super::model::RowKeyExpansionError;

        fn observe(
            &mut self,
            _event: ExpansionEvent<'_>,
            _eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath).into())
        }
    }

    fn action_kernel_accepts_typed_layout_failure<K: ActionKernel>(
        kernel: &K,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        scratch: &mut ExpansionScratch<'_>,
    ) -> Result<ExpansionSummary, super::super::model::RowKeyExpansionError> {
        kernel.expand(parent, context, eval, scratch, &mut LayoutFailureSink)
    }

    struct Sink;
    impl SuccessorSink for Sink {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            _event: ExpansionEvent<'_>,
            _eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            Ok(())
        }
    }

    struct Interpreted;
    impl ActionKernel for Interpreted {
        fn expand<S: SuccessorSink>(
            &self,
            _parent: RowRef<'_>,
            _context: &ObservationContext<'_>,
            _eval: &mut EvalContext<'_>,
            _scratch: &mut ExpansionScratch<'_>,
            _sink: &mut S,
        ) -> Result<ExpansionSummary, S::Error> {
            Ok(ExpansionSummary::default())
        }
    }

    struct Compiled;
    impl ActionKernel for Compiled {
        fn expand<S: SuccessorSink>(
            &self,
            _parent: RowRef<'_>,
            _context: &ObservationContext<'_>,
            _eval: &mut EvalContext<'_>,
            _scratch: &mut ExpansionScratch<'_>,
            _sink: &mut S,
        ) -> Result<ExpansionSummary, S::Error> {
            Ok(ExpansionSummary::default())
        }
    }

    struct DirectRead;
    impl RowPredicate for DirectRead {
        fn evaluate(
            &self,
            _observation: Observation<'_>,
            _eval: &mut EvalContext<'_>,
            _context: &ObservationContext<'_>,
        ) -> Result<PredicateReading, ExpansionFailure> {
            Ok(PredicateReading::True)
        }
    }

    struct PackedLayoutBinding {
        schema: RowSchema,
        issuer: PayloadIssuer,
    }

    impl RowLayout for PackedLayoutBinding {
        type Input<'a>
            = super::super::model::PackedLayout
        where
            Self: 'a;
        type State<'a>
            = ModelState
        where
            Self: 'a;

        fn try_new(
            input: &Self::Input<'_>,
            _bounds: &filament_exact::Bounds,
        ) -> Result<Self, RowLayoutError> {
            let _ = input;
            let (schema, issuer) = PayloadIssuer::try_new(8, 8)
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
            Ok(Self { schema, issuer })
        }

        fn schema(&self) -> RowSchema {
            self.schema
        }

        fn encode_fields(
            &self,
            _state: &Self::State<'_>,
            _out: &mut RowBuffer,
            _bounds: &filament_exact::Bounds,
        ) -> Result<(), RowLayoutError> {
            Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
        }

        fn field(&self, field: FieldId) -> Result<RowField, RowLayoutError> {
            self.issuer.field(field, 0, 0).map_err(Into::into)
        }

        fn object(&self, object: RowObjectId) -> Result<RowObject, RowLayoutError> {
            self.issuer.object(object).map_err(Into::into)
        }

        fn contains(&self, _row: RowRef<'_>, _object: &RowObject) -> Result<bool, RowLayoutError> {
            Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
        }

        fn variant<'a>(
            &'a self,
            _row: RowRef<'_>,
            _object: &RowObject,
        ) -> Result<Option<RowVariant<'a>>, RowLayoutError> {
            Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
        }

        fn visit_children<'a>(
            &'a self,
            _row: RowRef<'a>,
            _field: &RowField,
            _path: &[ValueSelector],
            _visit: impl FnMut(ValueChild<'a>) -> Result<(), RowLayoutError>,
        ) -> Result<(), RowLayoutError> {
            Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
        }

        fn read<'a>(
            &'a self,
            _row: RowRef<'a>,
            _field: &RowField,
        ) -> Result<ValueRef<'a>, RowLayoutError> {
            Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
        }
    }

    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
    fn closed_contracts_compile() {
        fn action<A: ActionKernel>() {}
        fn predicate<P: RowPredicate>() {}
        fn scratch<S: Send>() {}
        action::<PreparedAction<Interpreted, Compiled>>();
        let _typed_layout_sink = action_kernel_accepts_typed_layout_failure::<Interpreted>;
        predicate::<PreparedPredicate<DirectRead, DirectRead, DirectRead>>();
        scratch::<ExpansionScratch<'_>>();
        let mut allocation = [0; 4];
        let mut worker = ExpansionScratch::new(&mut allocation);
        assert!(worker.bytes().get_mut(..5).is_none());
        let _action: PreparedAction<Interpreted, Compiled> = PreparedAction::Interpreted {
            kernel: Interpreted,
            decline: None,
        };
        let _predicate: PreparedPredicate<DirectRead, DirectRead, DirectRead> =
            PreparedPredicate::Direct(DirectRead);
        let _sink = Sink;
    }

    #[allow(dead_code)]
    fn packed_layout_binding_compiles(
        layout: &super::super::model::PackedLayout,
        bounds: &filament_exact::Bounds,
    ) {
        let _prepared = <PackedLayoutBinding as RowLayout>::try_new(layout, bounds);
    }
}
