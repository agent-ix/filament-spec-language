// SPDX-License-Identifier: AGPL-3.0-or-later
//! Context-bound analyze persistence through the existing native result readers.

mod attachment;
mod induction;
#[cfg(test)]
mod recording_failure_tests;

use ix_trace_rs::implements;
use std::rc::Rc;

use filament_canonical::{Encode, Limits, Writer};
use filament_exact::{Cancel, CancelCause, Stop, StorageLease};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::document::{AnalyzeSelection, SettledRun};
use fsl_eval::context::EvalContext;
use fsl_replay::planner::{read_analyze_record, read_analyze_stopped_at_producer};
use fsl_replay::{
    Certification, CrossCheck, Operation, OutcomeDocumentRead, TerminalRecord, TerminalValue,
};
use fsl_replay_base::proof_result::TerminalRecord as ObservedTerminalRecord;
use fsl_route::{BackendDescriptor, ProviderOrigin, ProviderParty};
use serde::{Deserialize, Serialize};
use serde_json::{value::RawValue, Value};

use super::execution::{AnalyzeInputs, AnalyzeMeaningError, Package};
use super::{NativeResult, RunCause, RunError, RunResult};

/// Explicit resource ceilings for one persisted result read or write.
#[derive(Clone, Copy, Debug)]
pub struct AnalyzeReadLimits {
    /// Maximum encoded carrier and canonical operation-meaning bytes.
    pub bytes: u64,
    /// Maximum result items accepted by the reader.
    pub items: usize,
    /// Cumulative native value-replay case work across the read.
    pub replay_cases: u64,
}

/// A persisted analyze value was not admitted; no partial typed value is returned.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeReadError {
    /// Original recording-only settlement error, retaining its source and rows.
    #[error("{0}")]
    RecordingPreparation(#[from] fsl_analyze::analyze::document::RecordingPreparationFailure),
    /// The original caller cancellation or deadline was observed.
    #[error("analyze result reading stopped: {0:?}")]
    Cancelled(CancelCause),
    /// The original bounded result read stopped before admitting a value.
    #[error("bounded analyze result reading stopped: {0:?}")]
    Stopped(Stop),
    /// The original bounded replay stopped instead of reaching a verdict.
    #[error("analyze result replay stopped: {0:?}")]
    ReplayStopped(fsl_replay_base::outcome::Stop),
    /// An encoded-byte or item bound was exceeded.
    #[error("analyze result exceeds {resource} limit {limit}")]
    Limit {
        /// The explicit ceiling that stopped admission.
        resource: &'static str,
        /// The caller-supplied ceiling value.
        limit: u64,
    },
    /// Original recording read work/storage denial, preserving its native owner.
    #[error("{0}")]
    NativeJoin(#[source] std::pin::Pin<Box<fsl_package_base::NativeJoinFailure>>),
    /// The original resource-only native read owner, including precise first denial.
    #[error("{0}")]
    NativePrefix(#[from] fsl_replay::NativeProtocolPrefixRefusal),
    /// Native value replay exhausted the read's cumulative work allowance.
    #[error("analyze result replay exceeded its case allowance")]
    ReplayLimit,
    /// The stored operation or item did not match this admitted invocation.
    #[error("analyze result context differs at {0}")]
    Context(&'static str),
    /// A native persisted form has no authority-preserving reader in this slice.
    #[error("unsupported persisted analyze form at {0}")]
    Unsupported(&'static str),
    /// Closed-carrier or item member/type admission failed.
    #[error(transparent)]
    Json(#[from] serde_json::Error),
    /// The authoritative outcome reader retained its original source.
    #[error("{0}")]
    Outcome(#[from] fsl_replay::OutcomeReadError),
    /// The authoritative record reader retained its original source.
    #[error(transparent)]
    Record(Box<ResultEntryRefusal>),
    /// The native outcome assembly retained its original typed refusal.
    #[error(transparent)]
    Item(Box<fsl_replay::OutcomeItemError>),
    /// The authoritative assignments reader retained its original source.
    #[error(transparent)]
    Assignments(#[from] fsl_replay::PluginResultRefusal),
    /// The native request-item reader refused the expected request.
    #[error(transparent)]
    Request(#[from] fsl_replay::planner::Fault),
    /// The original canonical encoder refusal.
    #[error(transparent)]
    Canonical(#[from] filament_canonical::Error),
    /// The canonical reader refused the native outcome bytes.
    #[error(transparent)]
    CanonicalRead(#[from] filament_canonical::ReadError),
    /// The original meaning projection refusal.
    #[error(transparent)]
    Meaning(#[from] AnalyzeMeaningError),
    /// The original owner output encoding refusal.
    #[error(transparent)]
    Output(#[from] fsl_foundation::canonical_json::CanonicalJsonError),
    /// The native graph could not resolve a document-held identity.
    #[error("native analyze identity was refused: {0}")]
    Identity(String),
    /// The source target's original selection refusal.
    #[error("native source target selection was refused: {0:?}")]
    SourceTarget(Box<fsl_replay::value_check::ValueCheckSelection>),
    /// The package target's original selection refusal.
    #[error("native package target selection was refused: {0:?}")]
    PackageTarget(Box<fsl_replay::value_check::PackageSelection>),
    /// The contextual checker refused the carried authored induction evidence.
    #[error(transparent)]
    InductionCertificate(Box<fsl_analyze::provider::InductionEvidenceRefusal>),
    /// The original native evaluation invariant failure.
    #[error("native value replay failed: {0:?}")]
    Evaluation(filament_semantic_value::catalog::InternalFault),
}

impl From<ResultEntryRefusal> for AnalyzeReadError {
    fn from(refusal: ResultEntryRefusal) -> Self {
        Self::Record(Box::new(refusal))
    }
}

impl From<Stop> for AnalyzeReadError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<fsl_package_base::NativeJoinFailure> for AnalyzeReadError {
    fn from(failure: fsl_package_base::NativeJoinFailure) -> Self {
        Self::NativeJoin(Box::pin(failure))
    }
}

impl From<fsl_replay::OutcomeItemError> for AnalyzeReadError {
    fn from(error: fsl_replay::OutcomeItemError) -> Self {
        use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure;
        use fsl_replay::outcome::CounterexampleWireError;
        use fsl_replay::{CauseCodecError, OutcomeItemError};
        match error {
            OutcomeItemError::PathComparison(RuntimeValuePathCompareFailure::Stopped(stop))
            | OutcomeItemError::CauseProjection(CauseCodecError::Stopped(stop)) => {
                Self::Stopped(stop)
            }
            OutcomeItemError::Unspelled(CounterexampleWireError::Stopped(stop)) => {
                Self::ReplayStopped(fsl_replay_base::outcome::Stop::Stopped(Box::new(stop)))
            }
            refusal => Self::Item(Box::new(refusal)),
        }
    }
}

impl From<fsl_package_base::wire_id::BoundedWireGraphError> for AnalyzeReadError {
    fn from(error: fsl_package_base::wire_id::BoundedWireGraphError) -> Self {
        use fsl_package_base::wire_id::BoundedWireGraphError;
        match error {
            BoundedWireGraphError::Stop(stop) => Self::Stopped(stop),
            BoundedWireGraphError::Graph(error) => Self::Identity(error.to_string()),
        }
    }
}

/// Typed observations retained for downstream policy; this type makes no storage decision.
#[derive(Debug)]
pub struct AnalyzeFacts<R = TerminalRecord> {
    /// Terminal observations in request order, retaining their original owner type.
    pub records: Vec<R>,
    /// Each record's admitted producer origin; absent for a record without one.
    pub origins: Vec<Option<ProviderOrigin>>,
    /// The owner category, including internal failure separately from item labels.
    pub category: Category,
    /// Whether the outcome carries elapsed wall-clock measurements.
    /// Native analyze writers emit no such measurements; time-limit causes remain in `records`.
    pub contains_wall_time: bool,
}

/// Protected completion moved only inside the original one-shot wrapper.
#[derive(Debug)]
struct OriginalAnalyzeCompletion {
    document: Option<Rc<crate::command::output::OriginalAnalyzeDocument>>,
    /// The recording owner's storage reserved for the prepared failure and
    /// observation storage; released when the completion drops. Held for
    /// ownership only, so it is never read.
    _held: [Option<StorageLease>; 2],
    failure_storage: std::cell::RefCell<Option<fsl_replay::outcome::RecordingFailureStorage>>,
    observation_storage: Vec<(
        fsl_foundation::RequestIndex,
        fsl_replay::outcome::RecordingObservationStorage,
    )>,
    observation_records: Vec<fsl_replay_base::proof_result::TerminalRecord>,
    recording_settlements: Vec<fsl_analyze::analyze::RecordingSettlement>,
    records: Vec<TerminalRecord>,
    origins: Vec<Option<ProviderOrigin>>,
    category: Category,
    contains_wall_time: bool,
}
impl OriginalAnalyzeCompletion {
    fn into_observations(self) -> AnalyzeFacts {
        AnalyzeFacts {
            records: self.records,
            origins: self.origins,
            category: self.category,
            contains_wall_time: self.contains_wall_time,
        }
    }
}

/// One immutable completion cell on the existing original operation session.
/// No public facts value can initialize or replace this owner.
#[derive(Debug)]
pub(in crate::command) struct AnalyzeSession {
    identity: Rc<()>,
    completion: std::cell::OnceCell<OriginalAnalyzeCompletion>,
}
impl AnalyzeSession {
    pub(super) fn new() -> Self {
        Self {
            identity: Rc::new(()),
            completion: std::cell::OnceCell::new(),
        }
    }
}

/// Funded storage per recording request, and room for the observed records.
type PreparedObservations = (
    Vec<(
        fsl_foundation::RequestIndex,
        fsl_replay::outcome::RecordingObservationStorage,
    )>,
    Vec<fsl_replay_base::proof_result::TerminalRecord>,
    StorageLease,
);

/// The original computation and funded item storage, private to command.
#[derive(Debug)]
pub(in crate::command) struct RetainedRecordingResult {
    // Accounting-publication errors retain their actual owner in RunCause;
    // successful-completion acquisition failures retain this original session.
    // Held for ownership only, so it is never read.
    _session: Option<Rc<AnalyzeSession>>,
    items: std::sync::Arc<Vec<fsl_replay::OutcomeItem>>,
}
impl RetainedRecordingResult {
    #[implements("FR-621-AC-42")]
    pub(in crate::command) fn items(&self) -> &std::sync::Arc<Vec<fsl_replay::OutcomeItem>> {
        &self.items
    }
}

/// An owner-admitted result bound to one complete operation meaning.
pub struct AnalyzeValue {
    document: OutcomeDocumentRead,
    meaning: Vec<u8>,
    facts: AnalyzeFacts<fsl_replay_base::proof_result::TerminalRecord>,
}

impl AnalyzeValue {
    /// The exact validated native document, without persistence metadata.
    #[implements("FR-621-AC-33")]
    pub fn document(&self) -> &OutcomeDocumentRead {
        &self.document
    }
    /// The native result facts, without reclassifying any terminal cause.
    #[implements("FR-621-AC-36")]
    pub fn facts(&self) -> &AnalyzeFacts<fsl_replay_base::proof_result::TerminalRecord> {
        &self.facts
    }
}

/// The original admitted context, retained while a one-shot execution is consumed.
pub struct AnalyzeReadContext<'a> {
    selection: Rc<AnalyzeSelection<'a>>,
    sources: crate::Sources,
    cancel: &'a Cancel,
    inputs: AnalyzeInputs<'a>,
    session: Rc<AnalyzeSession>,
}

/// The original settlement continuation and source owner; it can be consumed once.
pub struct AnalyzeCompute<'a> {
    execute: fsl_analyze::analyze::document::ObserveAnalyze<'a, RunCause>,
    sources: crate::Sources,
    cancel: &'a Cancel,
    value: filament_exact::ValueLimits,
    session: Rc<AnalyzeSession>,
    registry: &'a fsl_route::Registry,
    selection: Rc<AnalyzeSelection<'a>>,
}

/// The route root's bounds: the run's value limits and its cancel handle.
fn read_bounds(value: filament_exact::ValueLimits, cancel: &Cancel) -> filament_exact::Bounds {
    fsl_replay_spine::route::route_bounds(value, cancel)
}

/// An execution context at the read's route root.
fn read_ctx(bounds: &filament_exact::Bounds) -> EvalContext<'_> {
    fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default())
}

impl<'a> AnalyzeCompute<'a> {
    #[implements("FR-621-AC-34")]
    #[implements("FR-621-AC-36")]
    pub(super) fn new(
        execute: fsl_analyze::analyze::document::ObserveAnalyze<'a, RunCause>,
        sources: crate::Sources,
        cancel: &'a Cancel,
        value: filament_exact::ValueLimits,
        session: Rc<AnalyzeSession>,
        registry: &'a fsl_route::Registry,
        selection: Rc<AnalyzeSelection<'a>>,
    ) -> Self {
        Self {
            execute,
            sources,
            cancel,
            value,
            session,
            registry,
            selection,
        }
    }

    /// Execute the original operation once, without refilling admission budgets.
    ///
    /// # Errors
    /// Preserves the original cause and source provisions.
    #[implements("FR-620-AC-18")]
    #[implements("FR-287-AC-15")]
    pub fn execute(self) -> Result<RunResult, Box<RunError>> {
        self.execute_with_observer(None, None)
    }

    pub(super) fn execute_with_observer(
        self,
        observer: Option<fsl_analyze::analyze::AnalyzeRouteObserver<'_>>,
        phases: Option<fsl_analyze::analyze::AnalyzePhaseObserver<'_>>,
    ) -> Result<RunResult, Box<RunError>> {
        let session = self.session.clone();
        let (result, owner) = self.execute_owned(false, observer, phases)?;
        session.completion.set(owner).map_err(|_| {
            Box::new(RunError::new(
                fsl_replay::Operation::Analyze,
                RunCause::RecordingResultRead(AnalyzeReadError::Context("/recording-owner-reuse")),
                result.sources().clone(),
            ))
        })?;
        Ok(result)
    }

    /// Execute once and move the original native facts alongside the unchanged result.
    /// Facts remain available when this result has no supported persisted representation.
    ///
    /// # Errors
    /// Preserves the original cause and source provisions.
    #[implements("FR-620-AC-18", "FR-621-AC-36")]
    #[implements("FR-289-AC-3")]
    pub fn execute_with_facts(self) -> Result<(RunResult, AnalyzeFacts), Box<RunError>> {
        let session = self.session.clone();
        let selection = self.selection.clone();
        let sources = self.sources.clone();
        let (result, mut owner) = self.execute_owned(true, None, None)?;
        if owner.document.is_none() {
            return Ok((result, owner.into_observations()));
        }
        // Duplicate only native recording terminals under their original
        // pre-execution-funded text/capacity. Ordinary records and origins move unchanged.
        for slot in &owner.recording_settlements {
            let record = owner
                .records
                .iter_mut()
                .find(|record| record.request_index() == slot.request_index())
                .expect("the original settlement belongs to its recorded terminal");
            let at = owner
                .observation_storage
                .iter()
                .position(|(index, _)| *index == slot.request_index())
                .expect("the original selected recording observation was prepared");
            let (_, prepared) = owner.observation_storage.swap_remove(at);
            match selection.clone_recording_terminal_observation(record, prepared) {
                Ok(observation) => owner.observation_records.push(observation),
                Err(error) => {
                    session
                        .completion
                        .set(owner)
                        .expect("the original completion is bound once before observations escape");
                    return Err(retain_bound_recording_read_error(
                        &session,
                        &sources,
                        AnalyzeReadError::NativePrefix(error),
                    ));
                }
            }
        }
        let records = std::mem::take(&mut owner.records);
        let origins = std::mem::take(&mut owner.origins);
        let category = owner.category;
        let contains_wall_time = owner.contains_wall_time;
        session
            .completion
            .set(owner)
            .expect("the original completion is bound once before observations escape");
        Ok((
            result,
            AnalyzeFacts {
                records,
                origins,
                category,
                contains_wall_time,
            },
        ))
    }

    #[implements("FR-621-AC-42")]
    #[implements("FR-287-AC-15")]
    fn execute_owned(
        self,
        observe: bool,
        observer: Option<fsl_analyze::analyze::AnalyzeRouteObserver<'_>>,
        phases: Option<fsl_analyze::analyze::AnalyzePhaseObserver<'_>>,
    ) -> Result<(RunResult, OriginalAnalyzeCompletion), Box<RunError>> {
        let has_recording = self
            .selection
            .requests()
            .iter()
            .any(|request| request.get("recording").is_some());
        let bounds = read_bounds(self.value, self.cancel);
        let ctx = read_ctx(&bounds);
        let prepared_document = if has_recording {
            Some(
                crate::command::output::PreparedAnalyzeDocument::prepare(
                    &self.selection,
                    &ctx,
                    filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "recording_result_owner",
                    },
                )
                .map_err(|failure| {
                    Box::new(RunError::new(
                        fsl_replay::Operation::Analyze,
                        RunCause::RecordingResultRead(AnalyzeReadError::NativePrefix(failure)),
                        self.sources.clone(),
                    ))
                })?,
            )
        } else {
            None
        };
        let (failure_storage, failure_held) = if has_recording {
            let (storage, held) = self
                .prepare_recording_storage(
                    &ctx,
                    filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "recording_result_owner",
                    },
                )
                .map_err(|error| {
                    Box::new(RunError::new(
                        fsl_replay::Operation::Analyze,
                        RunCause::RecordingResultRead(error),
                        self.sources.clone(),
                    ))
                })?;
            (Some(storage), Some(held))
        } else {
            (None, None)
        };
        let (observation_storage, observation_records, observation_held) =
            if has_recording && observe {
                let (storage, records, held) = self
                    .prepare_recording_observations(
                        &ctx,
                        filament_contract_model::NativeJoinLocus {
                            source: filament_contract_model::NativeJoinLocusSource::Package,
                            form: "recording_result_observation",
                        },
                    )
                    .map_err(|error| {
                        Box::new(RunError::new(
                            fsl_replay::Operation::Analyze,
                            RunCause::RecordingResultRead(error),
                            self.sources.clone(),
                        ))
                    })?;
                (storage, records, Some(held))
            } else {
                (Vec::new(), Vec::new(), None)
            };
        let settled = match (self.execute)(observer, phases) {
            Ok(settled) => settled,
            Err(cause) => {
                let mut failure =
                    RunError::new(fsl_replay::Operation::Analyze, cause, self.sources.clone());
                if let (
                    RunCause::RecordingResultRead(
                        error @ AnalyzeReadError::RecordingPreparation(_),
                    ),
                    Some(storage),
                ) = (&failure.cause, failure_storage)
                {
                    let AnalyzeReadError::RecordingPreparation(original) = error else {
                        unreachable!()
                    };
                    if let Ok(items) = retain_recording_failure_items(
                        original.records(),
                        original.recording_settlements(),
                        error,
                        storage,
                    ) {
                        failure.recording_retained = Some(RetainedRecordingResult {
                            _session: None,
                            items,
                        });
                    }
                }
                return Err(Box::new(failure));
            }
        };
        let origins = settled
            .records
            .iter()
            .map(|record| {
                if record.settled_by_disposition() {
                    return None;
                }
                record
                    .backend()
                    .and_then(|backend| self.registry.descriptor(backend))
                    .map(fsl_route::BackendDescriptor::origin)
            })
            .collect();
        let (native_result, document) = if let Some(prepared) = prepared_document {
            let document = prepared.finish(settled.document);
            (
                NativeResult::analyze_document_bound(
                    document.clone(),
                    self.session.identity.clone(),
                ),
                Some(document),
            )
        } else {
            (NativeResult::analyze_document(settled.document), None)
        };
        let facts = OriginalAnalyzeCompletion {
            document,
            _held: [failure_held, observation_held],
            failure_storage: std::cell::RefCell::new(failure_storage),
            observation_storage,
            observation_records,
            recording_settlements: settled.recording_settlements,
            records: settled.records,
            origins,
            category: settled.category,
            contains_wall_time: false,
        };
        let result = RunResult {
            exit_code: settled.exit_code,
            value: native_result,
            outcome: None,
            requirements: None,
            sources: self.sources,
        };
        Ok((result, facts))
    }

    #[implements("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
    fn prepare_recording_observations(
        &self,
        ctx: &EvalContext<'_>,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<PreparedObservations, AnalyzeReadError> {
        self.selection.admit_recording_read_work(ctx, locus)?;
        let count = self
            .selection
            .requests()
            .iter()
            .filter(|request| request.get("recording").is_some())
            .count();
        let preparation_bytes = count
            .checked_mul(std::mem::size_of::<(
                fsl_foundation::RequestIndex,
                fsl_replay::outcome::RecordingObservationStorage,
            )>())
            .ok_or_else(|| {
                AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))
            })?;
        let record_bytes = count
            .checked_mul(std::mem::size_of::<
                fsl_replay_base::proof_result::TerminalRecord,
            >())
            .ok_or_else(|| {
                AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))
            })?;
        let total = preparation_bytes.checked_add(record_bytes).ok_or_else(|| {
            AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))
        })?;
        // Both reservations stay live with the completion that owns them.
        let held = self.selection.reserve_recording_read(ctx, total, locus)?;
        let mut preparations = Vec::new();
        preparations.try_reserve_exact(count).map_err(|_| {
            AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: preparation_bytes,
                    },
                ),
            ))
        })?;
        let mut records = Vec::new();
        records.try_reserve_exact(count).map_err(|_| {
            AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: record_bytes,
                    },
                ),
            ))
        })?;
        for request in self
            .selection
            .requests()
            .iter()
            .filter(|request| request.get("recording").is_some())
        {
            let index = request
                .get("request_index")
                .and_then(Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .map(fsl_foundation::RequestIndex::new)
                .ok_or(AnalyzeReadError::Context("/request/items/request_index"))?;
            let prepared = self
                .selection
                .prepare_recording_terminal_observation(ctx, index, locus)?;
            preparations.push((index, prepared));
        }
        Ok((preparations, records, held))
    }

    /// Fund the existing safe item/header storage before any engine or read denial.
    #[implements("FR-621-AC-42")]
    fn prepare_recording_storage(
        &self,
        ctx: &EvalContext<'_>,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(fsl_replay::outcome::RecordingFailureStorage, StorageLease), AnalyzeReadError>
    {
        let requests = self.selection.requests();
        self.selection.admit_recording_read_work(ctx, locus)?;
        let count = requests
            .iter()
            .filter(|request| request.get("recording").is_some())
            .count();
        let bytes = count
            .checked_mul(std::mem::size_of::<fsl_foundation::RequestIndex>())
            .ok_or_else(|| {
                AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                    fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
                ))
            })?;
        // The reservation stays live with the completion that owns the storage.
        let held = self.selection.reserve_recording_read(ctx, bytes, locus)?;
        let mut indices = Vec::new();
        indices.try_reserve_exact(count).map_err(|_| {
            AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
                ),
            ))
        })?;
        for request in requests
            .iter()
            .filter(|request| request.get("recording").is_some())
        {
            let index = request
                .get("request_index")
                .and_then(Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .ok_or(AnalyzeReadError::Context("/request/items/request_index"))?;
            indices.push(fsl_foundation::RequestIndex::new(index));
        }
        let storage = self
            .selection
            .prepare_recording_failure_storage(ctx, &indices, 0, locus)?;
        Ok((storage, held))
    }

    /// Finish an admitted hit through the original source owner.
    /// If a stop was observed after lookup, the original continuation settles it.
    ///
    /// # Errors
    /// A stop retains the original operation error; the value must belong to `reader`.
    #[implements("FR-620-AC-21")]
    #[implements("FR-620-AC-20", "FR-621-AC-33")]
    pub fn finish(
        self,
        reader: &AnalyzeReadContext<'_>,
        value: AnalyzeValue,
    ) -> Result<RunResult, AnalyzeFinishError> {
        if !Rc::ptr_eq(&self.session, &reader.session) {
            return Err(AnalyzeFinishError::Read(AnalyzeReadError::Context(
                "/owner",
            )));
        }
        if self.cancel.poll() {
            return self.execute().map_err(AnalyzeFinishError::Operation);
        }
        reader
            .check_meaning(
                &value.meaning,
                u64::try_from(value.meaning.len()).unwrap_or(u64::MAX),
            )
            .map_err(AnalyzeFinishError::Read)?;
        if self.cancel.poll() {
            return self.execute().map_err(AnalyzeFinishError::Operation);
        }
        Ok(RunResult {
            exit_code: value.facts.category.exit_code(),
            value: NativeResult::analyze_document(value.document.as_json()),
            outcome: None,
            requirements: None,
            sources: self.sources,
        })
    }
}

/// Finishing preserved either its reader refusal or its original operation error.
#[derive(Debug, thiserror::Error)]
pub enum AnalyzeFinishError {
    /// The typed value did not belong to this admitted context.
    #[error(transparent)]
    Read(#[from] AnalyzeReadError),
    /// The original operation settled an observed stop with its native failure.
    #[error(transparent)]
    Operation(Box<RunError>),
}

#[ix_trace_rs::string_edge]
#[implements("FR-621-AC-34", "FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn validate_search_accounting(
    options: fsl_analyze::analyze::ModelCheckSearchOptions,
    search: bool,
    terminal: &TerminalValue,
    wire: &Value,
    accounting: Option<&fsl_replay::outcome::accounting::ItemAccounting>,
) -> Result<(), AnalyzeReadError> {
    let spill = accounting.and_then(|record| record.spill_memory_ceiling_bytes());
    let fingerprint = accounting.and_then(|record| record.fingerprint());
    let stopped = matches!(terminal, TerminalValue::SpillStorageFailed(_))
        || matches!(
            terminal,
            TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                if stop.setting
                    == Some(fsl_replay::ModelCheckLimit::SpillMemoryBytes.setting())
        );
    let collision = match terminal {
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        }) => Some((
            *fingerprint_bits,
            *fingerprint_seed,
            *fingerprint_key_inputs,
        )),
        _ => None,
    };
    if !search {
        return if stopped || collision.is_some() || spill.is_some() || fingerprint.is_some() {
            Err(AnalyzeReadError::Context("/items/request"))
        } else {
            Ok(())
        };
    }
    if (spill.is_some() || stopped || collision.is_some())
        && (spill != options.spill_memory_ceiling_bytes || (stopped && spill.is_none()))
    {
        return Err(AnalyzeReadError::Context(
            "/items/accounting/spill_memory_ceiling_bytes",
        ));
    }
    let mismatch = AnalyzeReadError::Context("/items/accounting/fingerprint");
    if options.fingerprint.is_some() && matches!(terminal, TerminalValue::Proved { .. }) {
        return Err(mismatch);
    }
    match (options.fingerprint, fingerprint) {
        (Some(requested), Some(actual)) => {
            if wire["fingerprint"]["bits"] != requested.bits.get()
                || wire["fingerprint"]["seed"] != requested.seed.to_hex()
                || collision.is_some_and(|reported| {
                    reported
                        != (
                            requested.bits.get(),
                            requested.seed.bytes(),
                            actual.key_inputs(),
                        )
                })
            {
                return Err(mismatch);
            }
        }
        (None, None) if collision.is_none() => {}
        (Some(_), None) if collision.is_none() && !stopped => {}
        _ => return Err(mismatch),
    }
    Ok(())
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct StoredAnalyze {
    meaning: Vec<u8>,
    outcome: Box<RawValue>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ReadItem {
    request_index: u64,
    // The enclosing strict reader retains the canonical typed accounting owner.
    #[serde(rename = "accounting")]
    _accounting: serde::de::IgnoredAny,
    claim_name: Option<String>,
    request: Value,
    category: String,
    record: Value,
    #[serde(default)]
    counterexample: Option<Value>,
    #[serde(default)]
    replay: Option<Value>,
    #[serde(default)]
    certificate: Option<Value>,
    #[serde(default)]
    exploration: Option<Value>,
    #[serde(default)]
    axes: Option<Value>,
    #[serde(default)]
    diagnostics: Option<Value>,
    #[serde(default)]
    notes: Option<Value>,
}

/// Admit the result-less analyzer disposition emitted when source-use
/// accounting stopped the package graph's first unpaid producer operation.
#[implements("FR-621-AC-52")]
fn read_producer_disposition(
    item: &Value,
    request_index: u64,
    record: &Value,
    kind: &str,
    backend: &str,
    origin: ProviderParty,
    exec: &EvalContext<'_>,
    expected_source_stop: Option<(
        fsl_foundation::stop_record::StopRecord,
        fsl_semantics::check::SourceUseLocus,
    )>,
) -> Result<ObservedTerminalRecord, AnalyzeReadError> {
    let context = || AnalyzeReadError::Context("/items/record");
    let object = record.as_object().ok_or_else(context)?;
    if object.len() != 4
        || object.get("settled_by").and_then(Value::as_str) != Some("disposition")
        || object.get("result").and_then(Value::as_str) != Some("incomplete")
    {
        return Err(context());
    }
    let (stop, producer_locus) =
        read_analyze_stopped_at_producer(record, request_index, kind, backend, origin, exec)
            .map_err(|_| AnalyzeReadError::Context("/items/record/cause"))?;
    if !expected_source_stop
        .as_ref()
        .is_some_and(|(expected_stop, expected_locus)| {
            expected_stop == &stop && *expected_locus == producer_locus
        })
    {
        return Err(AnalyzeReadError::Context(
            "/items/record/cause/producer_locus",
        ));
    }
    let accounting = item
        .get("accounting")
        .and_then(|value| value.as_object())
        .ok_or(AnalyzeReadError::Context("/items/accounting"))?;
    if accounting.get("request_index").and_then(Value::as_u64) != Some(request_index)
        || accounting.get("settled_by").and_then(Value::as_str) != Some("disposition")
    {
        return Err(AnalyzeReadError::Context("/items/accounting/settled_by"));
    }
    let diagnostic = object
        .get("diagnostic")
        .and_then(Value::as_object)
        .ok_or(AnalyzeReadError::Context("/items/record/diagnostic"))?;
    if diagnostic.len() != 3 {
        return Err(AnalyzeReadError::Context("/items/record/diagnostic"));
    }
    let code_text = diagnostic
        .get("code")
        .and_then(Value::as_str)
        .ok_or(AnalyzeReadError::Context("/items/record/diagnostic/code"))?;
    let code = fsl_foundation::diagnostic::Code::from_code(code_text)
        .filter(|code| *code == fsl_foundation::diagnostic::Code::StageLimitExceeded)
        .ok_or(AnalyzeReadError::Context("/items/record/diagnostic/code"))?;
    let cause_text = diagnostic
        .get("cause")
        .and_then(Value::as_str)
        .filter(|cause| !cause.is_empty())
        .ok_or(AnalyzeReadError::Context("/items/record/diagnostic/cause"))?;
    let expected_catalog = fsl_foundation::stop_record::stage_limit_code(&stop);
    if expected_catalog.code().as_str() != code_text || expected_catalog.cause() != cause_text {
        return Err(AnalyzeReadError::Context("/items/record/diagnostic"));
    }
    let detail = diagnostic
        .get("detail")
        .and_then(Value::as_object)
        .ok_or(AnalyzeReadError::Context("/items/record/diagnostic/detail"))?;
    let setting = stop
        .setting
        .and_then(fsl_foundation::Setting::from_name)
        .ok_or(AnalyzeReadError::Context(
            "/items/record/cause/stop/setting",
        ))?;
    let bound = stop
        .bound
        .ok_or(AnalyzeReadError::Context("/items/record/cause/stop/bound"))?;
    let actual = stop
        .needed
        .map(|needed| match needed.amount {
            filament_exact::Needed::Exact(value) | filament_exact::Needed::AtLeast(value) => {
                u128::from(value)
            }
            filament_exact::Needed::Unrepresentable => 1_u128 << 64,
        })
        .ok_or(AnalyzeReadError::Context("/items/record/cause/stop/needed"))?;
    let limit = fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, actual);
    let expected_detail = std::collections::BTreeMap::from([
        ("reason".to_owned(), format!("{limit} was reached")),
        ("kind".to_owned(), setting.kind().catalog_cause().to_owned()),
        ("bound".to_owned(), bound.to_string()),
        ("actual".to_owned(), actual.to_string()),
        ("setting".to_owned(), setting.name().to_owned()),
    ]);
    let supplied_detail = detail
        .iter()
        .map(|(key, value)| {
            value
                .as_str()
                .map(|value| (key.clone(), value.to_owned()))
                .ok_or(AnalyzeReadError::Context("/items/record/diagnostic/detail"))
        })
        .collect::<Result<std::collections::BTreeMap<_, _>, _>>()?;
    if supplied_detail != expected_detail {
        return Err(AnalyzeReadError::Context("/items/record/diagnostic/detail"));
    }
    let index = usize::try_from(request_index)
        .map_err(|_| AnalyzeReadError::Context("/items/request_index"))?;
    Ok(
        ObservedTerminalRecord::disposition_unavailable_graph_stopped_at_producer(
            fsl_foundation::RequestIndex::new(index),
            code,
            expected_catalog,
            detail.clone(),
            stop,
            producer_locus,
        ),
    )
}

/// Retain the comparison only after the persisted primary result has passed
/// its own request binding and any required certificate check.
#[implements("FR-621-AC-49", "FR-290-AC-16")]
fn retain_cross_check(
    record: ObservedTerminalRecord,
    provider: &BackendDescriptor,
    wire: &Value,
) -> Result<ObservedTerminalRecord, AnalyzeReadError> {
    const POINTER: &str = "/items/record/cross_check";
    if !is_linked_smt_provider(provider) {
        return Err(AnalyzeReadError::Unsupported(POINTER));
    }
    if !wire.is_object() {
        return Err(AnalyzeReadError::Context(POINTER));
    }
    let check = CrossCheck::deserialize(wire)?;
    record
        .with_observed_smt_cross_check(check)
        .ok_or(AnalyzeReadError::Context(POINTER))
}

fn is_linked_smt_provider(provider: &BackendDescriptor) -> bool {
    provider.origin() == ProviderOrigin::Linked
        && provider.party() == ProviderParty::FirstParty
        && !provider.obligation_forms().is_empty()
}

/// Finalize from actual retained engine owners before exposing a command failure.
/// The caller prepared `storage` before executing the original computation.
#[implements("FR-621-AC-42")]
fn retain_recording_failure_items<A>(
    records: &[fsl_replay_base::proof_result::TerminalStorage<A>],
    settlements: &[fsl_analyze::analyze::RecordingSettlement],
    error: &AnalyzeReadError,
    mut storage: fsl_replay::outcome::RecordingFailureStorage,
) -> Result<std::sync::Arc<Vec<fsl_replay::OutcomeItem>>, AnalyzeReadError> {
    storage.retain_admitted(|index| {
        settlements
            .iter()
            .any(|slot| slot.request_index() == index && slot.safe_output().is_some())
    });
    for slot in settlements {
        let Some(raw) = slot.safe_output() else {
            continue;
        };
        if !storage.attach_original_rows(slot.request_index(), raw.clone()) {
            return Err(AnalyzeReadError::Context("/recording-retention"));
        }
        // Complete is an original native coverage fact, never a terminal label.
        let complete = slot
            .assessment()
            .native_facts()
            .is_some_and(|facts| facts.instance_recovery().is_some());
        if !complete {
            let record = records
                .iter()
                .find(|record| record.request_index() == slot.request_index())
                .ok_or(AnalyzeReadError::Context("/recording-retention"))?;
            if !storage.retain_original_partial_record(record, slot.accounting_owner()) {
                return Err(AnalyzeReadError::Context("/recording-retention"));
            }
        }
    }
    super::super::finish_recording_acquisition_headers(error, None, storage)
        .ok_or(AnalyzeReadError::Context("/recording-retention"))
}

/// The original completion and safe rows are bound before facts/results escape.
/// Only this private one-shot wrapper consumes the prepared failure display.
#[implements("FR-621-AC-42")]
#[implements("FR-287-AC-15")]
fn retain_bound_recording_read_error(
    session: &Rc<AnalyzeSession>,
    sources: &crate::Sources,
    error: AnalyzeReadError,
) -> Box<RunError> {
    let owner = session
        .completion
        .get()
        .expect("original completion is bound before result acquisition");
    let storage = owner
        .failure_storage
        .borrow_mut()
        .take()
        .expect("one original acquisition owns its prepared failure storage");
    let items = if owner.records.is_empty() {
        retain_recording_failure_items(
            &owner.observation_records,
            &owner.recording_settlements,
            &error,
            storage,
        )
    } else {
        retain_recording_failure_items(
            &owner.records,
            &owner.recording_settlements,
            &error,
            storage,
        )
    }
    .ok();
    Box::new(RunError {
        operation: fsl_replay::Operation::Analyze,
        cause: RunCause::RecordingResultRead(error),
        sources: sources.clone(),
        recording_retained: items.map(|items| RetainedRecordingResult {
            _session: Some(session.clone()),
            items,
        }),
    })
}

fn recording_materialization_error(
    error: fsl_replay::NativeProtocolPrefixRefusal,
) -> AnalyzeReadError {
    AnalyzeReadError::NativePrefix(error)
}

/// One candidate's RFC6901-escaped value and its outer item attribution.
fn recording_read_detail_capacity(bytes: usize) -> Option<usize> {
    bytes
        .checked_mul(2)
        .and_then(|n| n.checked_add(8 + 2 * usize::BITS as usize))
}

impl<'a> AnalyzeReadContext<'a> {
    // Prove has its own outer outcome reader. Check the certificate members
    // with the original checked owners while they are still in scope.
    #[implements("FR-621-AC-48")]
    pub(super) fn verify_prove_induction(
        &self,
        settled: &fsl_analyze::analyze::document::SettledRun,
    ) -> Result<(), AnalyzeReadError> {
        let bounds = self.bounds();
        let mut ctx = read_ctx(&bounds);
        for (item, record) in settled.items.iter().zip(&settled.records) {
            if item["request"]["kind"] != "value-validity"
                || !matches!(
                    record.value(),
                    TerminalValue::Proved {
                        certification: Certification::Certified,
                        basis: fsl_replay::ProofBasis::Inductive { depth: 0 },
                    }
                )
            {
                continue;
            }
            let index = record.request_index();
            let (expected, claim_name) = self
                .selection
                .requests()
                .iter()
                .zip(self.selection.claim_names())
                .find(|(expected, _)| {
                    expected["request_index"].as_u64() == u64::try_from(index.get()).ok()
                })
                .ok_or(AnalyzeReadError::Context("/items/certificate/request"))?;
            let provider = self
                .selection
                .indexed_providers()
                .find_map(|(found, provider)| (found == index).then_some(provider));
            if !provider.is_some_and(|provider| {
                provider.supports_induction()
                    && provider.origin() == fsl_route::ProviderOrigin::Linked
                    && provider.party() == fsl_route::ProviderParty::FirstParty
            }) {
                return Err(AnalyzeReadError::Context("/items/certificate/provider"));
            }
            let graph = self.inputs.wire_graph(&self.selection, &ctx)?;
            let name = item["claim_name"].as_str();
            if item["request_index"].as_u64() != expected["request_index"].as_u64()
                || name != Some(claim_name.as_str())
                || graph.structural_value_bounded(&item["request"], ctx.bounds(), ctx.builder())?
                    != *expected
            {
                return Err(AnalyzeReadError::Context("/items/certificate/request"));
            }
            let target = self.value_target(name, expected, &ctx)?;
            let certificate = item
                .get("certificate")
                .ok_or(AnalyzeReadError::Context("/items/certificate"))?;
            induction::verify_certificate(
                &self.inputs,
                self.selection(),
                &target,
                index,
                certificate,
                &graph,
                &mut ctx,
            )?;
        }
        Ok(())
    }

    /// The read's route bounds: the run's value limits and its cancel handle.
    fn bounds(&self) -> filament_exact::Bounds {
        read_bounds(self.inputs.limits.value, self.cancel)
    }

    /// Admit recording references against this original one-shot completion.
    /// The shared reader supplies structural admission; only this private
    /// session binding supplies the original assessment and native ownership.
    #[implements("FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-17", "FR-990-AC-18")]
    pub fn read_recording_result(
        &self,
        bytes: &[u8],
        limits: AnalyzeReadLimits,
    ) -> Result<OutcomeDocumentRead, AnalyzeReadError> {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "recording_result_read",
        };
        let bounds = self.bounds();
        let ctx = read_ctx(&bounds);
        let document = self.read_bound_recording_shape(bytes, limits, locus, &ctx)?;
        self.validate_bound_recording_document(&document, limits, || {
            self.selection
                .admit_recording_read_work(&ctx, locus)
                .map_err(recording_materialization_error)
        })?;
        Ok(document)
    }

    /// This pass compares admitted fields to the protected original owners. It
    /// does not parse JSON, replay the engine, or take facts from public state.
    #[implements("FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-17", "FR-990-AC-18")]
    fn validate_bound_recording_document(
        &self,
        document: &OutcomeDocumentRead,
        limits: AnalyzeReadLimits,
        poll: impl Fn() -> Result<(), AnalyzeReadError>,
    ) -> Result<(), AnalyzeReadError> {
        let owner = self
            .session
            .completion
            .get()
            .ok_or(AnalyzeReadError::Context("/owner"))?;
        let original = owner
            .document
            .as_ref()
            .ok_or(AnalyzeReadError::Context("/owner"))?
            .value();
        poll()?;
        if document.operation() != Operation::Analyze {
            return Err(AnalyzeReadError::Context("/operation"));
        }
        if document.items().len() > limits.items {
            return Err(AnalyzeReadError::Limit {
                resource: "items",
                limit: u64::try_from(limits.items).unwrap_or(u64::MAX),
            });
        }
        let original_items = original
            .get("items")
            .and_then(Value::as_array)
            .ok_or(AnalyzeReadError::Context("/items"))?;
        if document.items().len() != original_items.len()
            || original_items.len() != self.selection.requests().len()
        {
            return Err(AnalyzeReadError::Context("/items"));
        }
        for (position, (candidate, original)) in
            document.items().iter().zip(original_items).enumerate()
        {
            let index = candidate
                .get("request_index")
                .and_then(Value::as_u64)
                .and_then(|index| usize::try_from(index).ok())
                .map(fsl_foundation::RequestIndex::new)
                .ok_or(AnalyzeReadError::Context("/items/request_index"))?;
            if candidate.get("request_index") != original.get("request_index") {
                return Err(AnalyzeReadError::Context("/items/request_index"));
            }
            let request = self
                .selection
                .requests()
                .get(index.get())
                .ok_or(AnalyzeReadError::Context("/request/items/request_index"))?;
            if request.get("recording").is_none() {
                continue;
            }
            poll()?;
            if candidate.get("request_index") != original.get("request_index")
                || candidate.get("request") != original.get("request")
            {
                return Err(AnalyzeReadError::Context("/items/request"));
            }
            let settlement = owner
                .recording_settlements
                .iter()
                .find(|slot| slot.request_index() == index);
            match settlement {
                Some(settlement) => {
                    if settlement.assessment().native_facts().is_none() {
                        // Raw arithmetic is not native lifecycle authority.
                        return Err(AnalyzeReadError::Context("/items/native-owner"));
                    }
                    settlement
                        .validate_result_entry(candidate)
                        .map_err(|error| match error {
                            fsl_replay::OutcomeReadError::Recording { cause, pointer, .. } => {
                                AnalyzeReadError::Outcome(fsl_replay::OutcomeReadError::Recording {
                                    cause,
                                    pointer,
                                    locus: format!("/items/{position}"),
                                })
                            }
                            error => AnalyzeReadError::Outcome(error),
                        })?;
                    // Terminal, diagnostic attribution, counterexample, accounting,
                    // and publication policy belong to the original computation.
                    // Comparing their immutable private output does not authorize
                    // rows: those were checked against the typed assessment above.
                    let payload = [
                        "recording",
                        "obligations",
                        "closure",
                        "global",
                        "instance_recovery",
                    ];
                    let original_members = original
                        .as_object()
                        .ok_or(AnalyzeReadError::Context("/items"))?;
                    let candidate_members = candidate
                        .as_object()
                        .ok_or(AnalyzeReadError::Context("/items"))?;
                    for (field, value) in original_members {
                        if !payload.contains(&field.as_str()) && candidate.get(field) != Some(value)
                        {
                            return Err(AnalyzeReadError::Context("/items/original-settlement"));
                        }
                    }
                    for field in candidate_members.keys() {
                        if !payload.contains(&field.as_str())
                            && !original_members.contains_key(field)
                        {
                            return Err(AnalyzeReadError::Context("/items/original-settlement"));
                        }
                    }
                }
                None => {
                    // Ordinary pre-admission refusal has no retained raw-row
                    // exception. It may only preserve that original refusal.
                    if original.get("obligations").is_some() || candidate != original {
                        return Err(AnalyzeReadError::Context("/items/native-owner"));
                    }
                }
            }
        }
        // Ordinary entries and the batch envelope remain governed by the same
        // shared wire reader. Original native authority binds only the selected
        // recording entries and their original request/assessment owners above.
        Ok(())
    }

    /// Fund the one possible attributed pointer/value set before candidate read.
    /// Oversize candidates reach the original canonical byte refusal directly.
    #[implements("FR-621-AC-42")]
    fn prepare_recording_read_detail(
        &self,
        ctx: &EvalContext<'_>,
        bytes: usize,
        limits: AnalyzeReadLimits,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<(), AnalyzeReadError> {
        let owner = self
            .session
            .completion
            .get()
            .ok_or(AnalyzeReadError::Context("/owner"))?;
        let ceiling = limits.bytes.min(
            self.selection
                .recording_read_byte_ceiling()
                .ok_or(AnalyzeReadError::Context("/owner"))?,
        );
        if (bytes as u128) > u128::from(ceiling) {
            return Ok(());
        }
        // Every RFC6901 escaped source byte takes at most two bytes. The
        // original outer entry attribution has at most usize decimal digits
        // plus its fixed /items/ prefix; 2*usize::BITS bounds those digits.
        let capacity = recording_read_detail_capacity(bytes).ok_or_else(|| {
            AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::SizeOverflow,
            ))
        })?;
        let mut storage = owner
            .failure_storage
            .try_borrow_mut()
            .map_err(|_| AnalyzeReadError::Context("/recording-owner-reuse"))?;
        let storage = storage
            .as_mut()
            .ok_or(AnalyzeReadError::Context("/recording-owner-reuse"))?;
        self.selection
            .prepare_recording_failure_detail(ctx, storage, capacity, locus)
            .map_err(AnalyzeReadError::NativePrefix)
    }

    /// Validate the original command wrapper's immutable recording result once.
    /// The read uses the same original controls and never replays an evaluator.
    #[implements("FR-621-AC-34", "FR-621-AC-35", "FR-621-AC-42", "FR-990-AC-17")]
    pub(super) fn validate_original_recording_result(
        &self,
        result: &RunResult,
    ) -> Result<(), AnalyzeReadError> {
        if !self
            .selection
            .requests()
            .iter()
            .any(|request| request.get("recording").is_some())
        {
            return Ok(());
        }
        let bytes =
            self.selection
                .recording_read_byte_ceiling()
                .ok_or(AnalyzeReadError::NativePrefix(
                    fsl_replay::NativeProtocolPrefixRefusal::MissingBudget,
                ))?;
        let limits = AnalyzeReadLimits {
            bytes,
            items: self.selection.requests().len(),
            // This owner performs reference validation, with no evaluator replay.
            replay_cases: 0,
        };
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "recording_result_read",
        };
        let bounds = self.bounds();
        let ctx = read_ctx(&bounds);
        let document = self.read_bound_fresh_recording_shape(result, limits, locus, &ctx)?;
        self.validate_bound_recording_document(&document, limits, || {
            self.selection
                .admit_recording_read_work(&ctx, locus)
                .map_err(recording_materialization_error)
        })
    }

    /// Read shape from the actual immutable result. Native contextual admission
    /// remains a separate check against this privately bound completion's facts.
    #[implements("FR-621-AC-42", "FR-621-AC-35")]
    fn read_bound_fresh_recording_shape(
        &self,
        result: &RunResult,
        limits: AnalyzeReadLimits,
        locus: filament_contract_model::NativeJoinLocus,
        ctx: &EvalContext<'_>,
    ) -> Result<OutcomeDocumentRead, AnalyzeReadError> {
        if !result
            .value
            .is_original_analyze_result(&self.session.identity)
        {
            return Err(AnalyzeReadError::Context("/owner"));
        }
        let _owner = self
            .session
            .completion
            .get()
            .ok_or(AnalyzeReadError::Context("/owner"))?;
        // Stop on the existing original resource owner before encoding allocates.
        self.selection.admit_recording_read_work(ctx, locus)?;
        let bytes = result.value.to_bytes()?;
        if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
            return Err(AnalyzeReadError::Limit {
                resource: "bytes",
                limit: limits.bytes,
            });
        }
        let original = _owner
            .document
            .as_ref()
            .ok_or(AnalyzeReadError::Context("/owner"))?;
        if !std::ptr::eq(result.value.as_value(), original.value()) {
            return Err(AnalyzeReadError::Context("/owner"));
        }
        self.prepare_recording_read_detail(ctx, bytes.len(), limits, locus)?;
        let owned = self
            .selection
            .materialize_recording_read_json(ctx, &bytes, limits.bytes, original.value(), locus)
            .map_err(recording_materialization_error)?;
        Ok(fsl_replay::outcome::read_outcome_document_owned(owned)?)
    }

    /// Validate candidate bytes against this operation's privately retained native
    /// completion. Numeric hints authorize representation only, never row truth.
    #[implements("FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-20")]
    fn read_bound_recording_shape(
        &self,
        bytes: &[u8],
        limits: AnalyzeReadLimits,
        locus: filament_contract_model::NativeJoinLocus,
        ctx: &EvalContext<'_>,
    ) -> Result<OutcomeDocumentRead, AnalyzeReadError> {
        let original = self
            .session
            .completion
            .get()
            .and_then(|owner| owner.document.as_ref())
            .ok_or(AnalyzeReadError::Context("/owner"))?;
        self.prepare_recording_read_detail(ctx, bytes.len(), limits, locus)?;
        let owned = self
            .selection
            .materialize_recording_read_json(ctx, bytes, limits.bytes, original.value(), locus)
            .map_err(recording_materialization_error)?;
        Ok(fsl_replay::outcome::read_outcome_document_owned(owned)?)
    }

    #[implements("FR-621-AC-35", "FR-621-AC-36")]
    #[implements("FR-287-AC-15")]
    pub(super) fn recording_result_error(&self, error: AnalyzeReadError) -> Box<RunError> {
        if self
            .session
            .completion
            .get()
            .is_some_and(|owner| !owner.recording_settlements.is_empty())
        {
            return retain_bound_recording_read_error(&self.session, &self.sources, error);
        }
        Box::new(RunError::new(
            fsl_replay::Operation::Analyze,
            RunCause::RecordingResultRead(error),
            self.sources.clone(),
        ))
    }

    #[implements("FR-621-AC-34")]
    #[implements("FR-621-AC-36")]
    pub(super) fn new(
        selection: Rc<AnalyzeSelection<'a>>,
        sources: crate::Sources,
        cancel: &'a Cancel,
        inputs: AnalyzeInputs<'a>,
        session: Rc<AnalyzeSession>,
    ) -> Self {
        Self {
            selection,
            sources,
            cancel,
            inputs,
            session,
        }
    }

    /// The same admitted registry and effective selected requests used by execution.
    #[implements("FR-620-AC-19")]
    pub fn selection(&self) -> &AnalyzeSelection<'a> {
        &self.selection
    }

    #[implements("FR-621-AC-35")]
    fn check_cancel(&self) -> Result<(), AnalyzeReadError> {
        if self.cancel.poll() {
            return Err(AnalyzeReadError::Cancelled(
                self.cancel.cause().unwrap_or(CancelCause::Requested),
            ));
        }
        Ok(())
    }

    #[implements("FR-621-AC-34")]
    fn check_meaning(&self, meaning: &[u8], max_bytes: u64) -> Result<(), AnalyzeReadError> {
        if self
            .inputs
            .canonical_request(&self.selection, &self.sources, max_bytes)?
            != meaning
        {
            return Err(AnalyzeReadError::Context("/meaning"));
        }
        Ok(())
    }

    /// Read a bounded, context-bound persisted result through native readers.
    ///
    /// # Errors
    /// Preserves malformed, quota, context, unsupported-form and native evidence refusals.
    #[implements("FR-621-AC-34")]
    #[implements("FR-621-AC-33", "FR-621-AC-35")]
    pub fn read(
        &self,
        bytes: &[u8],
        limits: AnalyzeReadLimits,
    ) -> Result<AnalyzeValue, AnalyzeReadError> {
        self.check_cancel()?;
        let result: Result<_, AnalyzeReadError> = (|| {
            if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
                return Err(AnalyzeReadError::Limit {
                    resource: "bytes",
                    limit: limits.bytes,
                });
            }
            let stored: StoredAnalyze = serde_json::from_slice(bytes)?;
            self.check_meaning(&stored.meaning, limits.bytes)?;
            let value = self.validate(stored.outcome.get().as_bytes(), stored.meaning, limits)?;
            Ok(value)
        })();
        self.check_cancel()?;
        result
    }

    /// Admit a fresh result and expose its typed facts before downstream policy runs.
    /// This applies exactly the persisted reader's native/context validation.
    ///
    /// # Errors
    /// Unsupported evidence and original native refusals leave `result` unchanged.
    #[implements("FR-621-AC-33")]
    #[implements("FR-621-AC-35", "FR-621-AC-36")]
    pub fn validate_fresh(
        &self,
        result: &RunResult,
        limits: AnalyzeReadLimits,
    ) -> Result<AnalyzeValue, AnalyzeReadError> {
        self.check_cancel()?;
        let result: Result<_, AnalyzeReadError> = (|| {
            let meaning =
                self.inputs
                    .canonical_request(&self.selection, &self.sources, limits.bytes)?;
            let bytes = result.value.to_bytes()?;
            let value = self.validate(&bytes, meaning, limits)?;
            Ok(value)
        })();
        self.check_cancel()?;
        result
    }

    /// Encode a fresh result using the same native validation as persisted reads.
    /// Unsupported forms leave the caller's original fresh result unchanged.
    ///
    /// # Errors
    /// Preserves the reader/encoder's original typed refusal.
    #[implements("FR-621-AC-33")]
    #[implements("FR-621-AC-35")]
    pub fn encode(
        &self,
        result: &RunResult,
        limits: AnalyzeReadLimits,
    ) -> Result<Vec<u8>, AnalyzeReadError> {
        self.check_cancel()?;
        let result: Result<_, AnalyzeReadError> = (|| {
            let meaning =
                self.inputs
                    .canonical_request(&self.selection, &self.sources, limits.bytes)?;
            let bytes = result.value.to_bytes()?;
            let admitted = self.validate(&bytes, meaning, limits)?;
            let outcome = RawValue::from_string(
                String::from_utf8(bytes).map_err(|_| AnalyzeReadError::Context("/outcome"))?,
            )?;
            let stored = StoredAnalyze {
                meaning: admitted.meaning,
                outcome,
            };
            let mut bytes = Vec::new();
            let native = filament_canonical::read(stored.outcome.get().as_bytes(), limits.bytes)?;
            let mut writer = Writer::new(&mut bytes, Limits::new(limits.bytes));
            writer.begin_object()?;
            writer.name("meaning")?;
            writer.serialize(&stored.meaning)?;
            writer.name("outcome")?;
            native.encode_into(&mut writer)?;
            writer.end_object()?;
            writer.finish()?;
            Ok(bytes)
        })();
        self.check_cancel()?;
        result
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-621-AC-34")]
    #[implements("FR-621-AC-33", "FR-621-AC-36")]
    #[implements("FR-621-AC-38")]
    #[implements("FR-621-AC-50")]
    #[implements("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
    fn validate(
        &self,
        bytes: &[u8],
        meaning: Vec<u8>,
        limits: AnalyzeReadLimits,
    ) -> Result<AnalyzeValue, AnalyzeReadError> {
        if u64::try_from(bytes.len()).unwrap_or(u64::MAX) > limits.bytes {
            return Err(AnalyzeReadError::Limit {
                resource: "bytes",
                limit: limits.bytes,
            });
        }
        let document = fsl_replay::read_outcome_document(bytes)?;
        if document.operation() != Operation::Analyze {
            return Err(AnalyzeReadError::Context("/operation"));
        }
        if document.items().len() > limits.items {
            return Err(AnalyzeReadError::Limit {
                resource: "items",
                limit: u64::try_from(limits.items).unwrap_or(u64::MAX),
            });
        }
        if document.items().len() != self.selection.requests().len() {
            return Err(AnalyzeReadError::Context("/items"));
        }
        if !document.diagnostics().is_empty()
            || !document.artifacts().is_empty()
            || document.result().is_some()
        {
            return Err(AnalyzeReadError::Unsupported(
                "/diagnostics-artifacts-result",
            ));
        }
        let registry = document
            .registry()
            .ok_or(AnalyzeReadError::Context("/registry"))?;
        let expected_registry: Vec<_> = self
            .selection
            .registry()
            .descriptors()
            .map(|descriptor| descriptor.id().as_str())
            .collect();
        let actual_registry: Vec<_> = registry
            .iter()
            .map(fsl_analyze::analyze::document::RegistryEntry::read)
            .collect::<Result<Vec<_>, _>>()?;
        if actual_registry
            .iter()
            .map(|entry| entry.backend.as_str())
            .collect::<Vec<_>>()
            != expected_registry
        {
            return Err(AnalyzeReadError::Context("/registry"));
        }
        let bounds = self.bounds();
        let mut ctx = read_ctx(&bounds);
        let mut graph = None;
        let mut accounting_references_checked = false;
        let providers: Vec<_> = self.selection.indexed_providers().collect();
        let mut records = Vec::new();
        let mut origins = Vec::new();
        let mut counterexamples = Vec::new();
        let mut remaining = limits.replay_cases;
        let mut gaps = Vec::new();
        for (position, (item, expected)) in document
            .items()
            .iter()
            .zip(self.selection.requests())
            .enumerate()
        {
            self.check_cancel()?;
            let mut read: ReadItem = serde_json::from_value(item.clone())?;
            if expected["request_index"].as_u64() != Some(read.request_index)
                || read.claim_name.as_ref() != self.selection.claim_names().get(position)
            {
                return Err(AnalyzeReadError::Context("/items/request"));
            }
            let provider = providers
                .iter()
                .find_map(|(index, provider)| {
                    (Some(index.get()) == usize::try_from(read.request_index).ok())
                        .then_some(*provider)
                })
                .ok_or(AnalyzeReadError::Unsupported("/items/provider"))?;
            let origin = provider.origin();
            let party = provider.party();
            if read.axes.is_some() || read.notes.is_some() {
                return Err(AnalyzeReadError::Unsupported("/items/evidence"));
            }
            let kind = expected["kind"]
                .as_str()
                .ok_or(AnalyzeReadError::Context("/items/request/kind"))?;
            let accounting = document.accounting(position);
            if accounting.is_some_and(|accounting| accounting.cross_check_tool().is_some())
                && !(is_linked_smt_provider(provider)
                    && matches!(
                        kind,
                        "value-validity" | "temporal-satisfaction" | "refinement"
                    ))
            {
                return Err(AnalyzeReadError::Unsupported(
                    "/items/accounting/cross_check_tool",
                ));
            }
            if read.record.get("settled_by").and_then(Value::as_str) == Some("disposition") {
                if read.counterexample.is_some()
                    || read.replay.is_some()
                    || read.exploration.is_some()
                    || read.diagnostics.is_some()
                    || !read.request.is_null()
                {
                    return Err(AnalyzeReadError::Unsupported("/items/evidence"));
                }
                let record = read_producer_disposition(
                    item,
                    read.request_index,
                    &read.record,
                    kind,
                    provider.id().as_str(),
                    origin,
                    ctx.route(),
                    self.selection.source_use_stop(),
                )?;
                if record.value().category().as_str() != read.category {
                    return Err(AnalyzeReadError::Context("/items/category"));
                }
                if self.inputs.required(&self.selection, read.request_index) {
                    gaps.push(ExpectedGap {
                        request_index: read.request_index,
                        reason: "not-proved",
                        result: "incomplete".to_owned(),
                    });
                }
                records.push(record);
                origins.push(Some(origin));
                continue;
            }
            let graph = match graph.as_ref() {
                Some(graph) => graph,
                None => {
                    graph = Some(self.inputs.wire_graph(&self.selection, &ctx)?);
                    let graph = graph.as_ref().expect("just inserted graph");
                    if !accounting_references_checked {
                        document.validate_accounting_references(
                            graph,
                            &Default::default(),
                            ctx.bounds(),
                            ctx.builder(),
                        )??;
                        accounting_references_checked = true;
                    }
                    graph
                }
            };
            if graph.structural_value_bounded(&read.request, ctx.bounds(), ctx.builder())?
                != *expected
            {
                return Err(AnalyzeReadError::Context("/items/request"));
            }
            if read.record["backend"].as_str() != Some(provider.id().as_str()) {
                return Err(AnalyzeReadError::Context("/items/record/backend"));
            }
            let cross_check = read
                .record
                .as_object_mut()
                .and_then(|members| members.remove("cross_check"));
            let entry = read_analyze_record(
                &read.record,
                read.request_index,
                kind,
                party,
                read.counterexample.is_some(),
                ctx.route(),
            )??;
            let search =
                AnalyzeSelection::is_state_search(self.selection(), entry.record.request_index());
            // A deadline or cancellation names no configured limit.
            if let Some(reached) = entry.stop.as_ref().filter(|stop| stop.setting.is_some()) {
                self.inputs
                    .validate_reached_limit(expected, reached, provider, search)?;
            }
            let record = entry.record;
            validate_search_accounting(
                self.inputs.limits.effective_model_check_search(),
                search,
                record.value(),
                &item["accounting"],
                accounting,
            )?;
            if record.value().category().as_str() != read.category {
                return Err(AnalyzeReadError::Context("/items/category"));
            }
            let certified = matches!(
                record.value(),
                TerminalValue::Proved {
                    certification: Certification::Certified,
                    ..
                }
            );
            if let Some(certificate) = read.certificate.as_ref() {
                if !provider.supports_induction()
                    || origin != fsl_route::ProviderOrigin::Linked
                    || party != fsl_route::ProviderParty::FirstParty
                    || kind != "value-validity"
                    || !matches!(
                        record.value(),
                        TerminalValue::Proved {
                            certification: Certification::Certified,
                            basis: fsl_replay::ProofBasis::Inductive { depth: 0 },
                        }
                    )
                {
                    return Err(AnalyzeReadError::Unsupported("/items/evidence"));
                }
                let target = self.value_target(read.claim_name.as_deref(), expected, &ctx)?;
                induction::verify_certificate(
                    &self.inputs,
                    self.selection(),
                    &target,
                    record.request_index(),
                    certificate,
                    &graph,
                    &mut ctx,
                )?;
            } else if certified {
                return Err(AnalyzeReadError::Unsupported("/items/certified-proof"));
            } else if provider.supports_induction()
                && kind == "value-validity"
                && matches!(record.value(), TerminalValue::Proved { .. })
            {
                let target = self.value_target(read.claim_name.as_deref(), expected, &ctx)?;
                if target.induction().is_some() && !target.check_induction_proof() {
                    return Err(AnalyzeReadError::Context("/items/record/result"));
                }
            }
            let record = match cross_check {
                Some(wire) => retain_cross_check(record, provider, &wire)?,
                None => record,
            };
            if let TerminalValue::Refuted = record.value() {
                if kind != "value-validity"
                    || read
                        .record
                        .get("cause")
                        .is_some_and(|cause| !cause.is_null())
                {
                    return Err(AnalyzeReadError::Unsupported("/items/counterexample"));
                }
                let found =
                    self.replay_assignment(&read, expected, &graph, &mut ctx, &mut remaining)?;
                counterexamples.push(fsl_analyze::analyze::ItemCounterexample {
                    request_index: record.request_index(),
                    backend: provider.id().clone(),
                    counterexample: fsl_analyze::analyze::Counterexample::Assignments(Box::new(
                        found,
                    )),
                    wire: Ok(read
                        .counterexample
                        .clone()
                        .ok_or(AnalyzeReadError::Context("/items/counterexample"))?),
                });
            } else if read.counterexample.is_some() || read.replay.is_some() {
                return Err(AnalyzeReadError::Context("/items/counterexample"));
            }
            // These details are outside this slice's native persisted evidence contract.
            if read.exploration.is_some() || read.diagnostics.is_some() {
                return Err(AnalyzeReadError::Unsupported("/items/details"));
            }
            if self.inputs.required(&self.selection, read.request_index)
                && !matches!(
                    record.value(),
                    TerminalValue::Proved { .. } | TerminalValue::Measured(_)
                )
            {
                gaps.push(ExpectedGap {
                    request_index: read.request_index,
                    reason: "not-proved",
                    result: read.record["result"]
                        .as_str()
                        .ok_or(AnalyzeReadError::Context("/items/record/result"))?
                        .to_owned(),
                });
            }
            records.push(record);
            origins.push(Some(origin));
        }
        let expected_aggregate = ExpectedAggregate {
            status: if gaps.is_empty() {
                "complete"
            } else {
                "incomplete"
            },
            gaps,
        };
        if document.aggregate() != Some(&serde_json::to_value(expected_aggregate)?) {
            return Err(AnalyzeReadError::Context("/aggregate"));
        }
        let routes = records
            .iter()
            .filter_map(|record| {
                self.selection
                    .route(record.request_index())
                    .map(|route| (record.request_index(), route))
            })
            .collect();
        let mut output_admission = crate::command::package_run::output_owner();
        let native = fsl_analyze::analyze::analyze_document_routed(
            &mut records,
            &counterexamples,
            &routes,
            &ctx,
            &mut output_admission,
        )?;
        let native_json = crate::outcome_format::outcome_document_value(&native)?;
        if document.as_json()["last_stage"] != native_json["last_stage"] {
            return Err(AnalyzeReadError::Context("/last_stage"));
        }
        let category = native.category();
        if document.category() != category.as_str() {
            return Err(AnalyzeReadError::Context("/category"));
        }
        Ok(AnalyzeValue {
            document,
            meaning,
            facts: AnalyzeFacts {
                records,
                origins,
                category,
                contains_wall_time: false,
            },
        })
    }

    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-833-AC-11")]
    fn value_target(
        &self,
        claim_name: Option<&str>,
        expected: &Value,
        ctx: &EvalContext<'_>,
    ) -> Result<fsl_replay::value_check::ValueTarget<'_>, AnalyzeReadError> {
        let request = fsl_replay::planner::read_premise_item(expected)?;
        let name = claim_name.ok_or(AnalyzeReadError::Context("/items/claim_name"))?;
        Ok(match &self.inputs.package {
            Package::Source(package) => fsl_replay::value_check::ValueTarget::select(
                package,
                name,
                &request.key.claim,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|error| match error {
                fsl_replay::value_check::ValueCheckSelection::Stopped(stop) => {
                    AnalyzeReadError::ReplayStopped(fsl_replay_base::outcome::Stop::Stopped(
                        Box::new(stop),
                    ))
                }
                refusal => AnalyzeReadError::SourceTarget(Box::new(refusal)),
            })?,
            Package::Admitted(_, _, _, native) => {
                let function = fsl_package::AnalysisView::value_function(*native, name)
                    .ok_or(AnalyzeReadError::Context("/items/replay/target"))?;
                fsl_replay::value_check::ValueTarget::select_package(
                    native,
                    &function,
                    &request.key.claim,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|error| match error {
                    fsl_replay::value_check::PackageSelection::Selection(
                        fsl_replay::value_check::ValueCheckSelection::Stopped(stop),
                    ) => AnalyzeReadError::ReplayStopped(fsl_replay_base::outcome::Stop::Stopped(
                        Box::new(stop),
                    )),
                    refusal => AnalyzeReadError::PackageTarget(Box::new(refusal)),
                })?
            }
        })
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-621-AC-34", "FSpec-FR-833-AC-11")]
    fn replay_assignment(
        &self,
        item: &ReadItem,
        expected: &Value,
        graph: &fsl_package_base::wire_id::WireGraph,
        ctx: &mut EvalContext<'_>,
        remaining: &mut u64,
    ) -> Result<fsl_analyze::value_check::ValueCounterexample, AnalyzeReadError> {
        let replay = item
            .replay
            .as_ref()
            .and_then(Value::as_object)
            .ok_or(AnalyzeReadError::Context("/items/replay"))?;
        let target = replay
            .get("target")
            .and_then(Value::as_object)
            .ok_or(AnalyzeReadError::Context("/items/replay/target"))?;
        if replay.len() != 2
            || target.len() != 1
            || target.get("function").and_then(Value::as_str) != item.claim_name.as_deref()
            || replay.get("reproduced").and_then(Value::as_bool) != Some(true)
        {
            return Err(AnalyzeReadError::Context("/items/replay/target"));
        }
        let target = self.value_target(item.claim_name.as_deref(), expected, ctx)?;
        let found = item
            .counterexample
            .as_ref()
            .ok_or(AnalyzeReadError::Context("/items/counterexample"))?;
        let mut structural = graph.structural_value_bounded(found, ctx.bounds(), ctx.builder())?;
        if let Some(obligation) = target.induction() {
            return induction::replay(&target, obligation, &mut structural, ctx, remaining);
        }
        let assignments =
            fsl_replay::read_assignment_counterexample(&structural, ctx.bounds(), ctx.builder())??;
        if assignments.len() != target.parameters().len() {
            return Err(AnalyzeReadError::Context("/items/counterexample/values"));
        }
        let mut values = Vec::new();
        for (assignment, parameter) in assignments.into_iter().zip(target.parameters()) {
            if assignment.parameter != parameter.node() {
                return Err(AnalyzeReadError::Context("/items/counterexample/parameter"));
            }
            values.push(assignment_value(&assignment.value, parameter, ctx)?);
        }
        let (verdict, cases) = target
            .evaluate_with_case_budget(&values, ctx, *remaining)
            .map_err(AnalyzeReadError::Evaluation)?;
        *remaining = remaining
            .checked_sub(cases)
            .ok_or(AnalyzeReadError::ReplayLimit)?;
        let violation = match verdict {
            fsl_replay::value_check::ValueCheckVerdict::Violated(violation) => violation,
            fsl_replay::value_check::ValueCheckVerdict::CaseLimit => {
                return Err(AnalyzeReadError::ReplayLimit)
            }
            fsl_replay::value_check::ValueCheckVerdict::Stopped(stop) => {
                return Err(replay_stop(stop))
            }
            _ => return Err(AnalyzeReadError::Context("/items/counterexample/replay")),
        };
        let (reproduced, cases, exhausted) = target
            .replay_with_case_budget(&values, &violation, ctx, *remaining)
            .map_err(AnalyzeReadError::Evaluation)?;
        *remaining = remaining
            .checked_sub(cases)
            .ok_or(AnalyzeReadError::ReplayLimit)?;
        let reproduced = reproduced.map_err(replay_stop)?;
        if exhausted {
            return Err(AnalyzeReadError::ReplayLimit);
        }
        let reproduced = reproduced.ok_or(AnalyzeReadError::Context("/items/replay"))?;
        Ok(fsl_analyze::value_check::ValueCounterexample {
            claim: target.claim().clone(),
            parameters: target
                .parameters()
                .iter()
                .map(|parameter| parameter.node().clone())
                .collect(),
            reproduced,
        })
    }
}

/// A stop of the read's own replay: the caller's cancellation or deadline
/// stays a cancellation; other stops carry the original limit or record.
#[implements("FR-621-AC-35")]
pub(super) fn replay_stop(stop: fsl_replay_base::outcome::Stop) -> AnalyzeReadError {
    use fsl_replay_base::outcome::Stop;
    match stop {
        Stop::Cancelled(cause) => AnalyzeReadError::Cancelled(cause),
        stop => AnalyzeReadError::ReplayStopped(stop),
    }
}

#[implements("FR-1065-AC-11")]
fn assignment_value(
    value: &fsl_replay::WitnessValue,
    parameter: &fsl_replay::value_check::TargetParameter,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Value, AnalyzeReadError> {
    use filament_exact::{Integer, Outcome, Value};
    use fsl_replay::WitnessValue;

    let invalid = || AnalyzeReadError::Context("/items/counterexample/value");
    let integer = |value: &WitnessValue| -> Result<Integer, AnalyzeReadError> {
        match value {
            WitnessValue::Integer(value) => Ok(Integer::parse_canonical(
                &value.to_string(),
                ctx.bounds(),
                ctx.builder(),
            )?),
            WitnessValue::ExactInteger(value) => {
                Ok(value.checked_copy(ctx.bounds(), ctx.builder())?)
            }
            _ => Err(invalid()),
        }
    };
    if let Some(declared) = parameter.integer_set() {
        let WitnessValue::Set(values) = value else {
            return Err(invalid());
        };
        let [element] = values.as_slice() else {
            return Err(invalid());
        };
        let element = Value::Integer(integer(element)?);
        if declared
            .bound()
            .is_some_and(|bound| bound.violation(1).is_some())
            || !declared
                .element()
                .admits(&element, ctx.bounds(), ctx.builder())?
        {
            return Err(invalid());
        }
        let _elements = ctx
            .builder()
            .reserve(filament_exact::length_amount(std::mem::size_of::<Value>()))?;
        return match filament_exact::form_collection(
            declared,
            vec![element],
            ctx.bounds(),
            ctx.builder(),
        ) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(stop.into()),
        };
    }
    match value {
        WitnessValue::Boolean(value) => Ok(Value::Boolean(*value)),
        WitnessValue::Integer(_) | WitnessValue::ExactInteger(_) => {
            integer(value).map(Value::Integer)
        }
        _ => Err(AnalyzeReadError::Unsupported("/items/counterexample/value")),
    }
}

#[derive(Serialize)]
struct ExpectedGap {
    request_index: u64,
    reason: &'static str,
    result: String,
}
#[derive(Serialize)]
struct ExpectedAggregate {
    status: &'static str,
    gaps: Vec<ExpectedGap>,
}

#[cfg(test)]
mod cross_check_tests {
    use super::*;
    use filament_checked::model::capability::Capability;
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay::{CrossCheckVerdict, ProofBasis};
    use fsl_route::{Candidate, Mode, ObligationForm};

    #[test]
    #[ix_trace_rs::trace("FR-621-AC-49")]
    fn persisted_uncertified_comparison_preserves_the_agreeing_primary() {
        let backend = BackendId::new("linked-smt");
        let provider = BackendDescriptor::new(
            Candidate::new(backend.clone()),
            ProviderOrigin::Linked,
            ProviderParty::FirstParty,
            [(Capability::ValueValidity, Mode::Unbounded)],
            None,
            None,
        )
        .unwrap()
        .with_obligation_forms([ObligationForm::Quantification]);
        let index = RequestIndex::new(4);
        let proved = || {
            ObservedTerminalRecord::proved_by_provider(
                index,
                backend.clone(),
                Certification::Uncertified,
            )
        };
        let agreeing = serde_json::json!({"tool": "z3", "verdict": "proved"});
        let checked = retain_cross_check(proved(), &provider, &agreeing).unwrap();
        assert_eq!(checked.request_index(), index);
        assert_eq!(checked.backend(), Some(&backend));
        assert_eq!(
            checked.value().proof_view(),
            Some((
                &ProofBasis::Inductive { depth: 0 },
                Certification::Uncertified,
            )),
        );
        assert_eq!(
            checked.cross_check(),
            Some(&CrossCheck {
                tool: "z3".to_owned(),
                verdict: CrossCheckVerdict::Proved,
            }),
        );

        for wire in [
            serde_json::json!({"tool": "z3", "verdict": "refuted"}),
            serde_json::json!({"tool": "z3", "verdict": "inconclusive"}),
            serde_json::json!({"tool": "z3", "verdict": "unsupported"}),
            serde_json::json!({"tool": "cvc5", "verdict": "proved"}),
            serde_json::json!({"tool": "z3"}),
            serde_json::json!({"tool": "z3", "verdict": "proved", "version": "4.16.0"}),
            serde_json::json!(["z3", "proved"]),
            Value::Null,
        ] {
            assert!(
                retain_cross_check(proved(), &provider, &wire).is_err(),
                "{wire}",
            );
        }
        let failed = ObservedTerminalRecord::failed(index, backend.clone());
        assert!(retain_cross_check(failed, &provider, &agreeing).is_err());
        assert!(
            retain_cross_check(proved(), &provider.with_obligation_forms([]), &agreeing).is_err(),
        );
    }
}

#[cfg(test)]
mod search_accounting_tests {
    use super::*;
    use fsl_analyze::analyze::ModelCheckSearchOptions;
    use fsl_analyze::model_check::{FingerprintBits, FingerprintOptions, FingerprintSeed};
    use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-621-AC-34", "FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
    fn search_accounting_checks_original_route_parameters_and_counts() {
        let fingerprint = FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"ab".repeat(32)).unwrap(),
        };
        let search = ModelCheckSearchOptions {
            fingerprint: Some(fingerprint),
            spill_memory_ceiling_bytes: Some(37),
        };
        let mut accounting = ItemAccounting::new(
            fsl_foundation::RequestIndex::new(0),
            AccountingSettlement::Result,
        )
        .unwrap();
        accounting.set_spill_memory_ceiling(37).unwrap();
        accounting
            .set_fingerprint(64, &fingerprint.seed.bytes(), 5)
            .unwrap();
        let wire = serde_json::to_value(&accounting).unwrap();
        let collision = |count| {
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: 64,
                fingerprint_seed: fingerprint.seed.bytes(),
                fingerprint_key_inputs: count,
            })
        };
        let storage = TerminalValue::SpillStorageFailed(fsl_replay::SpillStorageFailure {
            store: "seen-set",
            operation: "write",
            category: "no-space",
            segment: Some(1),
        });
        let check = |options, admitted, value: &TerminalValue| {
            validate_search_accounting(options, admitted, value, &wire, Some(&accounting))
        };
        for cause in [collision(5), storage] {
            check(search, true, &cause).unwrap();
            assert!(check(search, false, &cause).is_err());
            assert!(check(ModelCheckSearchOptions::default(), true, &cause).is_err());
            let mut stale = search;
            stale.spill_memory_ceiling_bytes = Some(36);
            assert!(check(stale, true, &cause).is_err());
            stale = search;
            stale.fingerprint.as_mut().unwrap().bits = FingerprintBits::Bits128;
            assert!(check(stale, true, &cause).is_err());
            stale = search;
            stale.fingerprint.as_mut().unwrap().seed =
                FingerprintSeed::from_hex(&"cd".repeat(32)).unwrap();
            assert!(check(stale, true, &cause).is_err());
        }
        assert!(check(search, true, &collision(6)).is_err());
    }
}
