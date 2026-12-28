// SPDX-License-Identifier: AGPL-3.0-or-later
//! The safe, versioned FR-1070 boundary for packed model expansion.

use super::{NativePreparationBudget, NativePreparationFailure, NativePreparationLimits};
use crate::context::EvalContext;
use crate::simulation::model::ModelSystem;
use crate::simulation::{
    ExpansionFailure, NativeCandidateWrite, NativeIrExportError, NativeIrUnsupported,
    NativeKernelCompileError, NativeSourceLocus, NativeSuccessorKernel,
};
use filament_exact::{Cancel, Needed, NodeKey};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;
use std::any::Any;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Version of the permanent finite execution wire contract.
pub const FINITE_EXECUTION_V1: u16 = 1;

/// The content and capabilities agreed by the admission and execution owners.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FinitePlanV1 {
    /// Digest of the original admitted package bytes, from the package owner.
    pub package_digest: [u8; 32],
    /// Admitted subject identity, including the selected model and roots.
    pub subject: String,
    /// Exact selected clause occurrences, in checked order.
    pub clauses: Vec<NodeKey>,
    /// Version of the admitted language semantics.
    pub semantics_version: u16,
    /// Version of the packed state layout.
    pub layout_version: u16,
    /// Identity of the checked source map.
    pub source_map: String,
    /// Requested capabilities, in canonical order without duplicates.
    pub capabilities: Vec<String>,
}

/// Why finite preparation failed before any candidate entered search.
#[derive(Debug, thiserror::Error)]
pub enum FinitePrepareError {
    /// The submitted binding differs from the compiler's admitted binding.
    #[error("finite plan binding mismatch")]
    Binding,
    /// Preparation reached a named limit or was cancelled.
    #[error("finite preparation stopped: {0:?}")]
    Stopped(NativePreparationFailure),
    /// The admitted model has no compiled finite provider.
    #[error("finite provider unavailable")]
    Unavailable,
    /// The model is outside the compiled profile at the given source locus.
    #[error("unsupported finite construct: {kind:?}")]
    Unsupported {
        /// Stable checked-export refusal family.
        kind: NativeIrUnsupported,
        /// Original checked declaration or expression occurrence.
        locus: NativeSourceLocus,
    },
    /// No finite object-identity universe could be derived.
    #[error("finite identity universe unavailable")]
    MissingUniverse,
    /// The original failure during checked model export.
    #[error("finite model export failed: {0}")]
    Model(ExpansionFailure),
    /// An admitted export or backend failed operationally.
    #[error("finite backend preparation failed")]
    Backend,
}

/// The backend-neutral entry to preparation, bound to an admitted model owner.
pub trait FiniteCompiler {
    /// The immutable compiled value returned on success.
    type Prepared: PreparedFinite;

    /// Authenticate and lower one plan under the caller's current bounds.
    fn prepare(
        &self,
        plan: &FinitePlanV1,
        limits: NativePreparationLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared, FinitePrepareError>;
}

/// Admitted model adapter for the injected native compiler.
pub struct ModelFiniteCompiler<'a, 'p, 'c, 'b> {
    system: &'a ModelSystem<'p>,
    ctx: &'c EvalContext<'b>,
    admitted: FinitePlanV1,
}

impl<'a, 'p, 'c, 'b> ModelFiniteCompiler<'a, 'p, 'c, 'b> {
    /// Bind `system` to metadata from its admitted package and subject owner.
    /// The submitted plan is compared to this binding during preparation.
    pub fn from_admitted(
        system: &'a ModelSystem<'p>,
        ctx: &'c EvalContext<'b>,
        admitted: FinitePlanV1,
    ) -> Self {
        Self {
            system,
            ctx,
            admitted,
        }
    }
}

impl<'a, 'p> FiniteCompiler for ModelFiniteCompiler<'a, 'p, '_, '_> {
    type Prepared = PreparedModelFinite<'a, 'p>;

    #[implements("FR-1070-AC-6", "FR-1070-AC-7", "FR-1070-AC-8", "FR-1070-AC-9")]
    fn prepare(
        &self,
        plan: &FinitePlanV1,
        limits: NativePreparationLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared, FinitePrepareError> {
        if plan != &self.admitted || plan.capabilities.windows(2).any(|pair| pair[0] >= pair[1]) {
            return Err(FinitePrepareError::Binding);
        }
        let mut budget = NativePreparationBudget::with_caller(limits, self.ctx.bounds(), cancel);
        budget.check_cancel().map_err(FinitePrepareError::Stopped)?;
        let ir = match self
            .system
            .native_model_ir(self.ctx, &mut || budget.visit())
        {
            Ok(Some(ir)) => ir,
            Ok(None) => return Err(FinitePrepareError::MissingUniverse),
            Err(NativeIrExportError::Unsupported { kind, locus }) => {
                return Err(FinitePrepareError::Unsupported { kind, locus });
            }
            Err(NativeIrExportError::Meter(failure)) => {
                return Err(FinitePrepareError::Stopped(failure));
            }
            Err(NativeIrExportError::Model(failure)) => {
                return Err(FinitePrepareError::Model(failure))
            }
            Err(_) => return Err(FinitePrepareError::Backend),
        };
        let compiler = self
            .system
            .input()
            .native_kernel_compiler()
            .ok_or(FinitePrepareError::Unavailable)?;
        let kernel = compiler
            .compile(ir, &mut budget)
            .map_err(|error| match error {
                NativeKernelCompileError::PreparationStopped => budget
                    .last_failure()
                    .map_or(FinitePrepareError::Backend, FinitePrepareError::Stopped),
                _ => FinitePrepareError::Backend,
            })?;
        budget.check_cancel().map_err(FinitePrepareError::Stopped)?;
        Ok(PreparedModelFinite {
            kernel,
            system: self.system,
            identity: Arc::new(()),
        })
    }
}

/// Immutable CPU model preparation with no in-progress search state.
pub struct PreparedModelFinite<'a, 'p> {
    kernel: Arc<dyn NativeSuccessorKernel>,
    system: &'a ModelSystem<'p>,
    identity: Arc<()>,
}

/// One ordered packed parent with provenance indices owned by the caller.
#[derive(Clone, Copy)]
pub struct PackedParent<'a> {
    /// Canonical position in the caller's parent span.
    pub ordinal: u64,
    /// The exact logical bytes in this plan's layout.
    pub state: &'a [u8],
    /// Origin references in provenance order.
    pub origins: &'a [u64],
}

/// An ordered half-open parent span of the admitted request.
#[derive(Clone, Copy)]
pub struct ParentRange<'a>(&'a [PackedParent<'a>]);

impl<'a> ParentRange<'a> {
    /// Reject malformed or non-contiguous parent spans before evaluation.
    pub fn new(rows: &'a [PackedParent<'a>]) -> Result<Self, FiniteExecutionError> {
        if rows.last().is_some_and(|row| row.ordinal == u64::MAX)
            || rows
                .windows(2)
                .any(|pair| pair[0].ordinal.checked_add(1) != Some(pair[1].ordinal))
        {
            return Err(FiniteExecutionError::Range);
        }
        Ok(Self(rows))
    }
}

/// A half-open span of unevaluated candidate positions in each parent.
#[derive(Clone, Copy)]
pub struct CandidateRange {
    start: u64,
    end: u64,
}

impl CandidateRange {
    /// Construct a bounded range over parent-local candidate positions.
    pub fn new(start: u64, end: u64) -> Result<Self, FiniteExecutionError> {
        if start > end {
            return Err(FiniteExecutionError::Range);
        }
        Ok(Self { start, end })
    }
}

/// The phase-independent candidate coordinate of a version 1 event.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidatePosV1 {
    /// Canonical parent position.
    pub parent: u64,
    /// Candidate position within the parent.
    pub candidate: u64,
    /// Ordered checked operation position.
    pub operation: Option<u64>,
    /// Ordered receiver position.
    pub receiver: Option<u64>,
    /// Ordered argument vector position.
    pub argument: Option<u64>,
    /// Ordered membership vector position.
    pub membership: Option<u64>,
    /// Ordered field vector position.
    pub field: Option<u64>,
    /// Operation result position, where this operation has a result.
    pub result: Option<u64>,
}

/// An exact FR-1070 event. Packed state payloads remain packed until an owner
/// outside expansion asks to decode them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepEventV1 {
    /// Ordered candidate coordinate.
    pub position: CandidatePosV1,
    /// Index of the checked source occurrence in the prepared source map.
    pub source_occurrence: u64,
    /// Logical counter deltas, sorted by name with no duplicates.
    pub charges: BTreeMap<&'static str, u64>,
    /// Candidate disposition before EN-1 commitment.
    pub outcome: StepOutcomeV1,
}

/// The four outcome tags of the frozen version 1 record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepOutcomeV1 {
    /// A disabled or rejected candidate with no packed output row.
    Rejected(FiniteRejection),
    /// The original typed stop from the evaluation or charging boundary.
    Stopped(StopRecord),
    /// A finding tied to an already emitted slot in this parent.
    Finding(PackedFinding),
    /// A complete packed successor row and its checked transition identity.
    PostState(PackedPostState),
}

/// Stable rejection vocabulary for a total compiled relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FiniteRejection {
    /// The first false checked precondition disabled the invocation.
    PreconditionFalse,
    /// Frame enumeration produced no admissible successor candidate.
    FrameRejected,
    /// The first false checked postcondition rejected the frame candidate.
    PostconditionFalse,
}

impl FiniteRejection {
    fn code(self) -> &'static str {
        match self {
            Self::PreconditionFalse => "precondition-false",
            Self::FrameRejected => "frame-rejected",
            Self::PostconditionFalse => "postcondition-false",
        }
    }
}

/// One checked invariant finding tied to a staged packed successor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedFinding {
    /// Slot of the successor triggering this finding.
    pub slot: u64,
    /// Checked object slot for a scoped invariant, if present.
    pub object: Option<u32>,
}

/// Packed successor data and the metadata needed by the owner of settlement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedPostState {
    /// Stable output slot within the parent expansion.
    pub slot: u64,
    /// Exact logical state bytes in the admitted packed layout.
    pub state: Vec<u8>,
    /// Canonical UTF-8 FR-101 transition descriptor.
    pub transition: String,
    /// Explicit writes in semantic frame order.
    pub writes: Vec<NativeCandidateWrite>,
    /// Created fixed object slots, in semantic order.
    pub created: Vec<u32>,
    /// Deleted fixed object slots, in semantic order.
    pub deleted: Vec<u32>,
    /// Parent origin references in provenance order.
    pub origins: Vec<u64>,
}

/// Synchronous consumer. Returning an error stops evaluation immediately.
pub trait EventSink {
    /// Receive a staged event. The sink owns all settlement decisions.
    fn event(&mut self, event: StepEventV1) -> Result<(), FiniteExecutionError>;
}

impl<F> EventSink for F
where
    F: FnMut(StepEventV1) -> Result<(), FiniteExecutionError>,
{
    fn event(&mut self, event: StepEventV1) -> Result<(), FiniteExecutionError> {
        self(event)
    }
}

/// Why an admitted expansion could not be called or continued.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FiniteExecutionError {
    /// Parent or candidate span has an invalid shape.
    #[error("invalid finite execution range")]
    Range,
    /// The prepared plan, parent bytes or next candidate differ from scratch.
    #[error("finite expansion continuation mismatch")]
    Continuation,
    /// A previous event stopped this request.
    #[error("finite expansion is terminal")]
    Terminal,
    /// The injected execution backend does not provide finite expansion.
    #[error("finite expansion backend unavailable")]
    Unavailable,
    /// A coordinate or wire length cannot be represented in version 1.
    #[error("finite execution value cannot be represented")]
    Unrepresentable,
    /// An admitted backend failed operationally.
    #[error("finite expansion failed: {0}")]
    Backend(ExpansionFailure),
    /// A transition could not be given its exact FR-101 identity bytes.
    #[error("finite transition identity failed: {0}")]
    Identity(fsl_foundation::diagnostic::EncodingRefusal),
}

/// One continued or complete parent's evaluated span.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParentExpansion {
    /// Parent whose events were staged.
    pub parent: u64,
    /// First candidate evaluated by this call.
    pub start: u64,
    /// First candidate not evaluated by this call.
    pub end: u64,
    /// Whether expansion reached the end of this parent.
    pub complete: bool,
}

/// What this host expansion call delivered to the sink, before settlement.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ExpansionReceipt {
    /// Staged spans in caller parent order.
    pub parents: Vec<ParentExpansion>,
    /// The original stop that ended this request, if any.
    pub stop: Option<StopRecord>,
}

/// One opaque request-local backend continuation, never retained in prepared code.
#[doc(hidden)]
#[derive(Default)]
pub struct BackendScratch(Option<Box<dyn Any>>);

impl BackendScratch {
    /// Move this parent's saved checked cursor back into the selected backend.
    pub fn take<T: 'static>(&mut self) -> Result<Option<T>, FiniteExecutionError> {
        self.0
            .take()
            .map(|value| {
                value
                    .downcast::<T>()
                    .map(|value| *value)
                    .map_err(|_| FiniteExecutionError::Continuation)
            })
            .transpose()
    }

    /// Save the next exact candidate position before returning to the caller.
    pub fn store<T: 'static>(&mut self, value: T) {
        self.0 = Some(Box::new(value));
    }
}

struct ParentScratch {
    state: Box<[u8]>,
    origins: Box<[u64]>,
    next: u64,
    backend: BackendScratch,
}

/// Request-local execution context and cursors. It never retains a frontier,
/// visited index, verdict or accepted prefix of the search.
pub struct Scratch<'a, 'b> {
    ctx: &'a mut EvalContext<'b>,
    identity: Option<Arc<()>>,
    parents: BTreeMap<u64, ParentScratch>,
    terminal: bool,
    completed_through: Option<u64>,
}

impl<'a, 'b> Scratch<'a, 'b> {
    /// Lend the caller's existing execution context to one finite request.
    pub fn new(ctx: &'a mut EvalContext<'b>) -> Self {
        Self {
            ctx,
            identity: None,
            parents: BTreeMap::new(),
            terminal: false,
            completed_through: None,
        }
    }
}

/// An admitted prepared relation, independent of expansion progress.
pub trait PreparedFinite {
    /// Expand a caller-owned range, continuing exactly at the scratch cursor.
    fn expand(
        &self,
        parents: ParentRange<'_>,
        candidates: CandidateRange,
        scratch: &mut Scratch<'_, '_>,
        events: &mut dyn EventSink,
    ) -> Result<ExpansionReceipt, FiniteExecutionError>;

    /// Resolve one wire occurrence to its immutable checked source locus.
    fn source_occurrence(&self, index: u64) -> Option<&NativeSourceLocus>;
}

impl PreparedFinite for PreparedModelFinite<'_, '_> {
    #[implements("FR-1070-AC-10")]
    fn expand(
        &self,
        parents: ParentRange<'_>,
        candidates: CandidateRange,
        scratch: &mut Scratch<'_, '_>,
        events: &mut dyn EventSink,
    ) -> Result<ExpansionReceipt, FiniteExecutionError> {
        if scratch.terminal {
            return Err(FiniteExecutionError::Terminal);
        }
        if candidates.start == candidates.end || parents.0.is_empty() {
            return Ok(ExpansionReceipt::default());
        }
        let identity = scratch
            .identity
            .get_or_insert_with(|| self.identity.clone());
        if !Arc::ptr_eq(identity, &self.identity) {
            return Err(FiniteExecutionError::Continuation);
        }
        let mut receipt = ExpansionReceipt::default();
        for parent in parents.0 {
            if scratch
                .completed_through
                .is_some_and(|ordinal| parent.ordinal <= ordinal)
                || scratch
                    .parents
                    .first_key_value()
                    .is_some_and(|(&ordinal, _)| ordinal != parent.ordinal)
            {
                return Err(FiniteExecutionError::Continuation);
            }
            let cursor = scratch
                .parents
                .entry(parent.ordinal)
                .or_insert_with(|| ParentScratch {
                    state: parent.state.into(),
                    origins: parent.origins.into(),
                    next: 0,
                    backend: BackendScratch::default(),
                });
            if cursor.next != candidates.start
                || cursor.state.as_ref() != parent.state
                || cursor.origins.as_ref() != parent.origins
            {
                return Err(FiniteExecutionError::Continuation);
            }
            let mut complete = false;
            while cursor.next < candidates.end {
                let event = self.kernel.next_finite_event(
                    self.system,
                    *parent,
                    cursor.next,
                    &mut cursor.backend,
                    scratch.ctx,
                );
                let event = match event {
                    Ok(Some(event)) => event,
                    Ok(None) => {
                        complete = true;
                        break;
                    }
                    Err(error) => {
                        scratch.terminal = true;
                        return Err(error);
                    }
                };
                if event.position.parent != parent.ordinal
                    || event.position.candidate != cursor.next
                {
                    scratch.terminal = true;
                    return Err(FiniteExecutionError::Continuation);
                }
                if let StepOutcomeV1::Stopped(stop) = &event.outcome {
                    receipt.stop = Some(stop.clone());
                    scratch.terminal = true;
                }
                if let Err(error) = events.event(event) {
                    scratch.terminal = true;
                    return Err(error);
                }
                cursor.next += 1;
                if scratch.terminal {
                    break;
                }
            }
            receipt.parents.push(ParentExpansion {
                parent: parent.ordinal,
                start: candidates.start,
                end: cursor.next,
                complete,
            });
            if !complete {
                break;
            }
            scratch.parents.remove(&parent.ordinal);
            scratch.completed_through = Some(parent.ordinal);
        }
        Ok(receipt)
    }

    fn source_occurrence(&self, index: u64) -> Option<&NativeSourceLocus> {
        self.kernel.finite_source_occurrence(index)
    }
}

impl StepEventV1 {
    /// Encode the frozen little-endian record without native struct padding.
    /// Packed rows are transferred separately through their output slots.
    pub fn wire_bytes(&self) -> Result<Vec<u8>, FiniteExecutionError> {
        let mut bytes = FINITE_EXECUTION_V1.to_le_bytes().to_vec();
        bytes.push(match &self.outcome {
            StepOutcomeV1::Rejected(_) => 0,
            StepOutcomeV1::Stopped(_) => 1,
            StepOutcomeV1::Finding(_) => 2,
            StepOutcomeV1::PostState(_) => 3,
        });
        for position in [
            Some(self.position.parent),
            Some(self.position.candidate),
            self.position.operation,
            self.position.receiver,
            self.position.argument,
            self.position.membership,
            self.position.field,
            self.position.result,
        ] {
            bytes.extend(position.unwrap_or(u64::MAX).to_le_bytes());
        }
        bytes.extend(self.source_occurrence.to_le_bytes());
        put_count(&mut bytes, self.charges.len())?;
        for (name, delta) in &self.charges {
            put_text(&mut bytes, name)?;
            bytes.extend(delta.to_le_bytes());
        }
        match &self.outcome {
            StepOutcomeV1::Rejected(rejection) => {
                put_text(&mut bytes, rejection.code())?;
                put_text(&mut bytes, "false")?;
                bytes.extend(self.source_occurrence.to_le_bytes());
                put_count(&mut bytes, 0)?;
            }
            StepOutcomeV1::Stopped(stop) => {
                put_text(&mut bytes, stop.setting.unwrap_or_default())?;
                put_text(&mut bytes, stop.cause.as_str())?;
                bytes.extend(stop.bound.unwrap_or_default().to_le_bytes());
                match stop.needed.map(|needed| needed.amount) {
                    Some(Needed::Exact(amount)) => {
                        bytes.push(0);
                        bytes.extend(amount.to_le_bytes());
                    }
                    Some(Needed::AtLeast(amount)) => {
                        bytes.push(1);
                        bytes.extend(amount.to_le_bytes());
                    }
                    Some(Needed::Unrepresentable) => bytes.push(2),
                    None => bytes.push(3),
                }
                put_count(&mut bytes, 0)?;
            }
            StepOutcomeV1::Finding(finding) => {
                put_text(&mut bytes, "invariant")?;
                bytes.extend(finding.slot.to_le_bytes());
                bytes.extend(self.source_occurrence.to_le_bytes());
            }
            StepOutcomeV1::PostState(post) => {
                bytes.extend(post.slot.to_le_bytes());
                put_text(&mut bytes, &post.transition)?;
                let effects = post
                    .writes
                    .len()
                    .checked_add(post.created.len())
                    .and_then(|n| n.checked_add(post.deleted.len()))
                    .ok_or(FiniteExecutionError::Unrepresentable)?;
                bytes.extend(
                    u32::try_from(effects)
                        .map_err(|_| FiniteExecutionError::Unrepresentable)?
                        .to_le_bytes(),
                );
                for slot in &post.deleted {
                    put_text(&mut bytes, &format!("delete:{slot}"))?;
                }
                for slot in &post.created {
                    put_text(&mut bytes, &format!("create:{slot}"))?;
                }
                for write in &post.writes {
                    put_text(
                        &mut bytes,
                        &format!("write:{}:{}", write.object, write.field),
                    )?;
                }
                bytes.extend(
                    u32::try_from(post.origins.len())
                        .map_err(|_| FiniteExecutionError::Unrepresentable)?
                        .to_le_bytes(),
                );
                for origin in &post.origins {
                    bytes.extend(origin.to_le_bytes());
                }
            }
        }
        Ok(bytes)
    }
}

fn put_count(bytes: &mut Vec<u8>, count: usize) -> Result<(), FiniteExecutionError> {
    bytes.extend(
        u16::try_from(count)
            .map_err(|_| FiniteExecutionError::Unrepresentable)?
            .to_le_bytes(),
    );
    Ok(())
}

fn put_text(bytes: &mut Vec<u8>, text: &str) -> Result<(), FiniteExecutionError> {
    bytes.extend(
        u32::try_from(text.len())
            .map_err(|_| FiniteExecutionError::Unrepresentable)?
            .to_le_bytes(),
    );
    bytes.extend(text.as_bytes());
    Ok(())
}
