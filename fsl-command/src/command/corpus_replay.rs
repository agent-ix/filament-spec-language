// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded offline replay of admitted, immutable trace revisions (FR-1076).

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroUsize;
use std::sync::Arc;

use filament_exact::{Cancel, CancelCause};
use fsl_analyze::analyze::document::Negotiate;
use fsl_eval::temporal::FiniteWindowProbe;
use fsl_replay_spine::spine::evidence_ledger::{read_evidence_ledger, EvidenceLedgerFile};
use fsl_replay_spine::spine::{ClauseRunSelection, TraceInput};
use ix_trace_rs::implements;

use super::{
    analyze::deadline::{with_parent_cancel, DeadlineCheckpoint, PreparedDeadline},
    execute_prepared_clause, PreparedClauseRun, PreparedProtocolReplay, RunError, RunResult,
};

mod input;
mod probe;
pub use probe::{TemporalProbeBatch, TemporalProbeFailure, TemporalProbeRow};

/// One host-owned correction ledger provision for a corpus execution.
///
/// Clone the same handle for every alias of one provision. Equal ledger
/// contents in separate provisions do not make them one authority.
#[derive(Clone)]
pub struct LedgerAuthority(Arc<Option<EvidenceLedgerFile>>);

impl LedgerAuthority {
    /// Bind a host provision to its initial admitted snapshot. Absence means
    /// the first correction has no ledger until a predecessor publishes.
    pub fn new(initial: Option<EvidenceLedgerFile>) -> Self {
        Self(Arc::new(initial))
    }
}

/// An immutable native temporal request already read by the ordinary command.
pub struct CorpusRevision {
    /// The stable position in the published corpus.
    pub ordinal: u64,
    /// The caller's immutable revision identity, unique within this corpus.
    pub revision: String,
    /// A known in-corpus predecessor's ordinal, when supplied. This orders
    /// execution and does not grant correction authority.
    pub after: Option<u64>,
    /// The host's shared ledger provision. Without a slot the request keeps
    /// its own originally admitted ledger, and no other row can advance it.
    pub authority: Option<LedgerAuthority>,
    /// Native request and source provisions captured by `prepare_run`.
    pub request: PreparedClauseRun,
}

/// One immutable linked Analyze revision with its supplied protocol trace.
pub struct ProtocolCorpusRevision {
    /// The stable position in the published corpus.
    pub ordinal: u64,
    /// The caller's immutable revision identity, unique within this corpus.
    pub revision: String,
    /// A known in-corpus predecessor's ordinal, when supplied for ordering.
    pub after: Option<u64>,
    /// Admitted request, selected sources and documents, and original clock.
    pub request: PreparedProtocolReplay,
}

/// An admitted native revision for the mixed replay corpus.
pub enum ReplayCorpusRevision {
    /// Temporal clause replay, optionally bound to a correction authority.
    Temporal(CorpusRevision),
    /// Linked finite protocol replay of a supplied trace.
    Protocol(ProtocolCorpusRevision),
}

struct CorpusRow {
    ordinal: u64,
    revision: String,
    after: Option<u64>,
    request: RowRequest,
}

enum RowRequest {
    Temporal {
        request: PreparedClauseRun,
        authority: Option<LedgerAuthority>,
    },
    Protocol(PreparedProtocolReplay),
}

impl From<CorpusRevision> for CorpusRow {
    fn from(row: CorpusRevision) -> Self {
        Self {
            ordinal: row.ordinal,
            revision: row.revision,
            after: row.after,
            request: RowRequest::Temporal {
                request: row.request,
                authority: row.authority,
            },
        }
    }
}

impl From<ReplayCorpusRevision> for CorpusRow {
    fn from(row: ReplayCorpusRevision) -> Self {
        match row {
            ReplayCorpusRevision::Temporal(row) => row.into(),
            ReplayCorpusRevision::Protocol(row) => Self {
                ordinal: row.ordinal,
                revision: row.revision,
                after: row.after,
                request: RowRequest::Protocol(row.request),
            },
        }
    }
}

/// Caller limits for the entire corpus, in addition to each native row's limits.
pub struct CorpusLimits {
    /// Maximum rows, including refused and unstarted entries.
    pub rows: usize,
    /// Maximum logical input bytes. Source text, document bytes, labels and
    /// inline samples are counted at their exact byte lengths. Typed fields
    /// count their tags, fixed-width scalars and exact numeric payloads.
    /// Correction ledgers use their canonical length.
    pub input_bytes: usize,
    /// Maximum retained bytes of the result documents and snapshots.
    pub result_bytes: usize,
    /// Fixed allowance reserved for each row in ordinal order.
    pub row_result_bytes: NonZeroUsize,
    /// Maximum independent rows held in one publication wave.
    pub wave_rows: NonZeroUsize,
    /// Maximum simultaneous native invocations. The host may lower this.
    pub workers: NonZeroUsize,
}

/// A structurally invalid or unadmitted corpus, before any row runs.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
#[non_exhaustive]
pub enum CorpusRefusal {
    /// The admitted row count exceeds its ceiling.
    #[error("corpus row limit: {requested} requested, {limit} allowed")]
    Rows {
        /// Requested rows.
        requested: usize,
        /// Configured ceiling.
        limit: usize,
    },
    /// The admitted source, observation or ledger bytes exceed the ceiling.
    #[error("corpus input bytes exceed {limit}")]
    InputBytes {
        /// Configured ceiling.
        limit: usize,
    },
    /// A corpus ordinal was supplied more than once.
    #[error("duplicate corpus ordinal {0}")]
    DuplicateOrdinal(u64),
    /// A revision identity was empty or used by another row.
    #[error("missing or duplicate revision identity at corpus ordinal {0}")]
    RevisionIdentity(u64),
    /// The known in-corpus edges cannot be scheduled.
    #[error("cyclic corpus dependency")]
    DependencyCycle,
    /// The request is outside the temporal corpus entry's scope.
    #[error("corpus ordinal {0} does not select native temporal replay")]
    OutsideCoverage(u64),
    /// The request's independent ledger would conflict with the bound slot.
    #[error("corpus ordinal {0} supplies a different initial ledger")]
    ConflictingLedger(u64),
}

/// A row's native envelope and the exact correction snapshot published with it.
#[derive(Debug, Eq, PartialEq)]
pub struct CorpusPublication {
    /// Native command exit code for this row.
    pub exit_code: u8,
    /// Exact canonical `filament-outcome/1` bytes from the existing writer.
    pub outcome: Vec<u8>,
    /// Canonical bytes of the existing native clause report when rendered.
    pub native_report: Option<Vec<u8>>,
    /// A located native command refusal, when the route returned one.
    pub diagnostic: Option<Vec<u8>>,
    /// Canonical bytes of the native result's complete evidence ledger.
    pub ledger: Option<Vec<u8>>,
}

/// A protocol row's original linked Analyze result or native refusal.
#[derive(Debug, Eq, PartialEq)]
pub struct ProtocolCorpusPublication {
    /// Native Analyze command exit code for this row.
    pub exit_code: u8,
    /// Canonical native Analyze result bytes, or the outcome of a whole-request refusal.
    pub document: Vec<u8>,
    /// Canonical native diagnostic when no Analyze result was produced.
    pub diagnostic: Option<Vec<u8>>,
}

/// Publication state of a row.
#[derive(Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum CorpusOutcome {
    /// A native result or refusal admitted at the corpus publication boundary.
    Published(CorpusPublication),
    /// A native linked Analyze result or refusal admitted at publication.
    PublishedProtocol(ProtocolCorpusPublication),
    /// The fixed corpus allowance could not admit this row's result.
    ResultBudget,
    /// A native result could not be serialized or its own ledger was invalid.
    OutputFault,
    /// The batch was cancelled before this row's evidence could publish.
    Cancelled {
        /// The campaign's observed original cancellation cause.
        cause: CancelCause,
        /// Whether native execution of this row started.
        started: bool,
    },
}

/// One output position, including typed failures and rows never dispatched.
#[derive(Debug, Eq, PartialEq)]
pub struct CorpusResult {
    /// Original corpus ordinal.
    pub ordinal: u64,
    /// The immutable revision corresponding to this row.
    pub revision: String,
    /// The disposition of this row alone.
    pub outcome: CorpusOutcome,
}

fn temporal_ledger(selection: &mut ClauseRunSelection) -> Option<&mut Option<EvidenceLedgerFile>> {
    let trace = match selection {
        ClauseRunSelection::Temporal { trace, .. }
        | ClauseRunSelection::SampledTemporal { trace, .. } => trace,
        _ => return None,
    };
    match trace {
        TraceInput::Timestamped { window, .. } => Some(&mut window.late.evidence_ledger),
        _ => None,
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Group {
    Authority(usize),
    Independent(usize),
}

#[derive(Default)]
struct Ready {
    members: BTreeMap<Group, BTreeSet<usize>>,
    first: BTreeSet<(usize, Group)>,
}

impl Ready {
    fn insert(&mut self, row: usize, group: Group) {
        let members = self.members.entry(group).or_default();
        if let Some(previous) = members.first() {
            self.first.remove(&(*previous, group));
        }
        members.insert(row);
        if let Some(next) = members.first() {
            self.first.insert((*next, group));
        }
    }

    fn take_wave(&mut self, maximum: NonZeroUsize) -> Vec<usize> {
        let selected: Vec<_> = self.first.iter().take(maximum.get()).copied().collect();
        for (row, group) in &selected {
            self.first.remove(&(*row, *group));
            let members = self
                .members
                .get_mut(group)
                .expect("a ready group has members");
            members.remove(row);
            if let Some(next) = members.first() {
                self.first.insert((*next, *group));
            }
        }
        selected.into_iter().map(|(row, _)| row).collect()
    }
}

fn plan_waves(
    rows: &[CorpusRow],
    groups: &[Group],
    maximum: NonZeroUsize,
) -> Result<Vec<Vec<usize>>, CorpusRefusal> {
    let indexes: BTreeMap<_, _> = rows
        .iter()
        .enumerate()
        .map(|(index, row)| (row.ordinal, index))
        .collect();
    let mut children = vec![Vec::new(); rows.len()];
    let mut ready = Ready::default();
    for (index, row) in rows.iter().enumerate() {
        if let Some(parent) = row.after.and_then(|ordinal| indexes.get(&ordinal)) {
            children[*parent].push(index);
        } else {
            ready.insert(index, groups[index]);
        }
    }
    let mut waves = Vec::new();
    let mut scheduled = 0;
    while !ready.first.is_empty() {
        let wave = ready.take_wave(maximum);
        scheduled += wave.len();
        for &index in &wave {
            for &child in &children[index] {
                ready.insert(child, groups[child]);
            }
        }
        waves.push(wave);
    }
    if scheduled != rows.len() {
        return Err(CorpusRefusal::DependencyCycle);
    }
    Ok(waves)
}

fn charge_input_bytes(used: &mut usize, limit: usize, bytes: usize) -> Result<(), CorpusRefusal> {
    *used = used
        .checked_add(bytes)
        .filter(|sum| *sum <= limit)
        .ok_or(CorpusRefusal::InputBytes { limit })?;
    Ok(())
}

fn charge_ledger(
    used: &mut usize,
    limit: usize,
    ledger: Option<&EvidenceLedgerFile>,
) -> Result<(), CorpusRefusal> {
    if let Some(ledger) = ledger {
        let remaining = u64::try_from(limit - *used).unwrap_or(u64::MAX);
        let bytes = ledger
            .canonical_byte_len(remaining)
            .map_err(|_| CorpusRefusal::InputBytes { limit })?;
        let bytes = usize::try_from(bytes).map_err(|_| CorpusRefusal::InputBytes { limit })?;
        charge_input_bytes(used, limit, bytes)?;
    }
    Ok(())
}

fn admit_rows(
    rows: &mut [CorpusRow],
    limit: usize,
) -> Result<(Vec<Group>, Vec<Option<EvidenceLedgerFile>>), CorpusRefusal> {
    let mut input_bytes = 0;
    let mut previous = None;
    let mut revisions = BTreeSet::new();
    let mut authority_indexes = BTreeMap::new();
    let mut authorities = Vec::new();
    let mut groups = Vec::with_capacity(rows.len());
    for (index, row) in rows.iter_mut().enumerate() {
        if previous.replace(row.ordinal) == Some(row.ordinal) {
            return Err(CorpusRefusal::DuplicateOrdinal(row.ordinal));
        }
        charge_input_bytes(&mut input_bytes, limit, row.revision.len())?;
        if row.revision.is_empty() || !revisions.insert(row.revision.as_str()) {
            return Err(CorpusRefusal::RevisionIdentity(row.ordinal));
        }
        let (request, authority) = match &mut row.request {
            RowRequest::Protocol(request) => {
                charge_input_bytes(&mut input_bytes, limit, request.input_bytes())?;
                groups.push(Group::Independent(index));
                continue;
            }
            RowRequest::Temporal { request, authority } => (request, authority),
        };
        if !matches!(
            &request.selection,
            ClauseRunSelection::Temporal { .. } | ClauseRunSelection::SampledTemporal { .. }
        ) {
            return Err(CorpusRefusal::OutsideCoverage(row.ordinal));
        }
        for source in request.sources.as_slice() {
            charge_input_bytes(&mut input_bytes, limit, source.text().len())?;
        }
        let bytes = input::temporal_bytes(request, limit - input_bytes)
            .ok_or(CorpusRefusal::InputBytes { limit })?;
        charge_input_bytes(&mut input_bytes, limit, bytes)?;
        let row_ledger = temporal_ledger(&mut request.selection);
        let group = if let Some(authority) = authority {
            let Some(row_ledger) = row_ledger else {
                return Err(CorpusRefusal::OutsideCoverage(row.ordinal));
            };
            if row_ledger.is_some() && row_ledger.as_ref() != authority.0.as_ref().as_ref() {
                return Err(CorpusRefusal::ConflictingLedger(row.ordinal));
            }
            // Once the supplied snapshot is verified, keep only the bound
            // authority's copy. Dispatch installs its current snapshot.
            *row_ledger = None;
            match authority_indexes.entry(Arc::as_ptr(&authority.0)) {
                std::collections::btree_map::Entry::Occupied(index) => {
                    Group::Authority(*index.get())
                }
                std::collections::btree_map::Entry::Vacant(index) => {
                    charge_ledger(&mut input_bytes, limit, authority.0.as_ref().as_ref())?;
                    let slot = *index.insert(authorities.len());
                    authorities.push(authority.0.as_ref().clone());
                    Group::Authority(slot)
                }
            }
        } else {
            charge_ledger(
                &mut input_bytes,
                limit,
                row_ledger.and_then(|ledger| ledger.as_ref()),
            )?;
            Group::Independent(index)
        };
        groups.push(group);
    }
    Ok((groups, authorities))
}

struct Staged {
    outcome: CorpusOutcome,
    ledger: Option<EvidenceLedgerFile>,
    started: bool,
    probe: Option<FiniteWindowProbe>,
    deadline: Option<TemporalPublication>,
}

struct TemporalPublication {
    deadline: PreparedDeadline,
    sources: crate::Sources,
}

impl Staged {
    fn failed(outcome: CorpusOutcome) -> Self {
        Self {
            outcome,
            ledger: None,
            started: true,
            probe: None,
            deadline: None,
        }
    }
}

fn stage_request(
    request: RowRequest,
    allowance: usize,
    cancel: &Cancel,
    capture_probe: bool,
    stage_protocol: &impl Fn(PreparedProtocolReplay, usize, &Cancel) -> Staged,
) -> Staged {
    if let Some(cause) = cancel.cause() {
        return Staged {
            outcome: CorpusOutcome::Cancelled {
                cause,
                started: false,
            },
            ledger: None,
            started: false,
            probe: None,
            deadline: None,
        };
    }
    match request {
        RowRequest::Temporal { request, authority } => stage_native_result(
            request,
            allowance,
            cancel,
            capture_probe && authority.is_none(),
        ),
        RowRequest::Protocol(request) => stage_protocol(request, allowance, cancel),
    }
}

fn encode_staged(
    value: &serde_json::Value,
    remaining: &mut usize,
) -> Result<Vec<u8>, CorpusOutcome> {
    use fsl_foundation::canonical_json::{encode_value_with_limit, CanonicalJsonError};

    let ceiling = u64::try_from(*remaining).map_err(|_| CorpusOutcome::ResultBudget)?;
    let bytes = encode_value_with_limit(value, ceiling).map_err(|error| match error {
        CanonicalJsonError::Encode(filament_canonical::Error::Limit(_)) => {
            CorpusOutcome::ResultBudget
        }
        _ => CorpusOutcome::OutputFault,
    })?;
    *remaining = remaining
        .checked_sub(bytes.len())
        .ok_or(CorpusOutcome::ResultBudget)?;
    Ok(bytes)
}

#[implements("FR-1076-AC-1", "FR-1076-AC-2")]
fn stage_native_result(
    mut request: PreparedClauseRun,
    allowance: usize,
    parent: &Cancel,
    capture_probe: bool,
) -> Staged {
    let deadline = request
        .deadline
        .take()
        .expect("prepared temporal row retains intake");
    let publication = deadline.clone();
    let sources = request.sources.clone();
    let capture = std::cell::Cell::new(None);
    deadline.run(|deadline| {
        with_parent_cancel(parent, deadline.cancel(), || {
            let cancel = deadline.cancel();
            let executed = super::poll_cancel(cancel).and_then(|()| {
                execute_prepared_clause(request, cancel, capture_probe.then_some(&capture))
            });
            match executed {
                Ok((result, report)) => {
                    use fsl_replay::spine::{ClauseDisposition, TemporalVerdict};
                    let truth = match report.disposition {
                        ClauseDisposition::Temporal(TemporalVerdict::Holds) => Some(true),
                        ClauseDisposition::Temporal(TemporalVerdict::Violated { .. }) => {
                            Some(false)
                        }
                        _ => None,
                    };
                    let probe = capture
                        .get()
                        .filter(|candidate| Some(candidate.native_holds) == truth);
                    let already_cancelled = cancel.cause().is_some() && result.exit_code == 22;
                    let ledger = report
                        .finite_window
                        .as_ref()
                        .and_then(|window| window.correction())
                        .map(|correction| &correction.ledger);
                    let mut staged = result
                        .outcome
                        .ok_or(CorpusOutcome::OutputFault)
                        .and_then(|outcome| {
                            stage_temporal_document(
                                result.exit_code,
                                outcome,
                                Some(result.value.as_value()),
                                None,
                                ledger,
                                probe,
                                allowance,
                            )
                        })
                        .unwrap_or_else(Staged::failed);
                    if !already_cancelled {
                        staged.deadline = Some(TemporalPublication {
                            deadline: publication,
                            sources,
                        });
                    }
                    staged
                }
                Err(cause) => stage_temporal_refusal(cause, sources, allowance),
            }
        })
    })
}

fn stage_native_batch(
    jobs: Vec<(usize, PreparedClauseRun)>,
    allowance: usize,
    parent: &Cancel,
    workers: NonZeroUsize,
) -> Vec<(usize, Staged)> {
    let mut rows = Vec::with_capacity(jobs.len());
    for (index, mut prepared) in jobs {
        let deadline = prepared
            .deadline
            .take()
            .expect("prepared temporal row retains intake");
        if let Some(cause) = parent.cause() {
            deadline.cancel().cancel(cause);
        }
        prepared.request.cancel = deadline.cancel().clone();
        rows.push((index, prepared, deadline));
    }
    let requests: Vec<_> = rows
        .iter()
        .map(|(_, prepared, _)| &*prepared.request)
        .collect();
    let compile_deadline = rows
        .first()
        .map(|(_, _, deadline)| deadline.clone())
        .expect("a compatible batch has rows");
    let row_cancel = compile_deadline.cancel().clone();
    let prepared_batch = with_parent_cancel(parent, &row_cancel, || {
        compile_deadline.run(|_| fsl_replay::spine::prepare_clause_batch(&requests))
    });
    let batch = match prepared_batch {
        Ok(fsl_replay::spine::ClauseBatchPreparation::Prepared(batch)) => batch,
        _ => {
            return rows
                .into_iter()
                .map(|(index, mut prepared, deadline)| {
                    prepared.deadline = Some(deadline);
                    (
                        index,
                        stage_native_result(prepared, allowance, parent, false),
                    )
                })
                .collect();
        }
    };
    let chunk_size = rows.len().div_ceil(workers.get());
    std::thread::scope(|scope| {
        let handles: Vec<_> = rows
            .chunks_mut(chunk_size)
            .map(|chunk| {
                scope.spawn(|| {
                    chunk
                        .iter_mut()
                        .map(|(index, prepared, deadline)| {
                            let active = deadline.clone();
                            let row_cancel = active.cancel().clone();
                            let sources = prepared.sources.clone();
                            let staged = with_parent_cancel(parent, &row_cancel, || {
                                active.run(|_| {
                                    let report = batch
                                        .run(&prepared.request)
                                        .expect("batch rows were validated before evaluation");
                                    stage_native_report(
                                        report,
                                        &prepared.selection,
                                        prepared.accounting,
                                        sources.clone(),
                                        deadline.clone(),
                                        allowance,
                                    )
                                })
                            });
                            (
                                *index,
                                staged,
                            )
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().expect("clause batch worker panicked"))
            .collect()
    })
}

fn stage_native_report(
    mut report: fsl_replay_clause::spine::clause::ClauseRunReport,
    selection: &ClauseRunSelection,
    accounting: filament_exact::ValueLimits,
    sources: crate::Sources,
    deadline: PreparedDeadline,
    allowance: usize,
) -> Staged {
    let cancel = deadline.cancel().clone();
    let result = super::output::render_clause_report(
        &mut report,
        selection,
        &mut super::package_run::output_owner(),
        accounting,
        &cancel,
    );
    let ledger = report
        .finite_window
        .as_ref()
        .and_then(|window| window.correction())
        .map(|correction| &correction.ledger);
    let mut staged = match result {
        Ok(mut result) => result
            .outcome
            .take()
            .ok_or(CorpusOutcome::OutputFault)
            .and_then(|outcome| {
                stage_temporal_document(
                    result.exit_code,
                    outcome,
                    Some(result.value.as_value()),
                    None,
                    ledger,
                    None,
                    allowance,
                )
            })
            .unwrap_or_else(Staged::failed),
        Err(cause) => return stage_temporal_refusal(cause, sources, allowance),
    };
    if cancel.cause().is_none() {
        staged.deadline = Some(TemporalPublication { deadline, sources });
    }
    staged
}

fn stage_temporal_refusal(
    cause: super::RunCause,
    sources: crate::Sources,
    allowance: usize,
) -> Staged {
    let error = RunError::new(fsl_replay::Operation::Monitor, cause, sources);
    error
        .value()
        .map_err(|_| CorpusOutcome::OutputFault)
        .and_then(|diagnostic| {
            stage_temporal_document(
                error.category().exit_code(),
                error.outcome_document(),
                None,
                Some(diagnostic),
                None,
                None,
                allowance,
            )
        })
        .unwrap_or_else(Staged::failed)
}

fn stage_temporal_document(
    exit_code: u8,
    outcome: fsl_replay::OutcomeDocument,
    native_report: Option<&serde_json::Value>,
    diagnostic: Option<serde_json::Value>,
    ledger: Option<&serde_json::Value>,
    probe: Option<FiniteWindowProbe>,
    allowance: usize,
) -> Result<Staged, CorpusOutcome> {
    let mut remaining = allowance;
    let diagnostic = diagnostic
        .map(|message| {
            let encoded = encode_staged(&message, &mut remaining);
            fsl_foundation::node_wire::discard_node_json(message);
            encoded
        })
        .transpose()?;
    let ledger = ledger
        .map(|ledger| encode_staged(ledger, &mut remaining))
        .transpose()?;
    let native_report = native_report
        .map(|report| encode_staged(report, &mut remaining))
        .transpose()?;
    let projection = crate::outcome_format::outcome_document_value(&outcome)
        .map_err(|_| CorpusOutcome::OutputFault)?;
    let outcome = encode_staged(&projection, &mut remaining);
    fsl_foundation::node_wire::discard_node_json(projection);
    let outcome = outcome?;
    let next = ledger
        .as_deref()
        .map(read_evidence_ledger)
        .transpose()
        .map_err(|_| CorpusOutcome::OutputFault)?;
    Ok(Staged {
        outcome: CorpusOutcome::Published(CorpusPublication {
            exit_code,
            outcome,
            native_report,
            diagnostic,
            ledger,
        }),
        ledger: next,
        started: true,
        probe,
        deadline: None,
    })
}

#[implements("FR-1076-AC-3")]
fn stage_protocol_result(
    result: std::result::Result<RunResult, Box<RunError>>,
    allowance: usize,
) -> Result<Staged, CorpusOutcome> {
    let mut remaining = allowance;
    let (exit_code, document, diagnostic) = match result {
        Ok(result) => (
            result.exit_code,
            encode_staged(result.value.as_value(), &mut remaining)?,
            None,
        ),
        Err(error) => {
            let message = error.value().map_err(|_| CorpusOutcome::OutputFault)?;
            let diagnostic = encode_staged(&message, &mut remaining);
            fsl_foundation::node_wire::discard_node_json(message);
            let diagnostic = diagnostic?;
            let projection =
                crate::outcome_format::outcome_document_value(&error.outcome_document())
                    .map_err(|_| CorpusOutcome::OutputFault)?;
            let document = encode_staged(&projection, &mut remaining);
            fsl_foundation::node_wire::discard_node_json(projection);
            (error.category().exit_code(), document?, Some(diagnostic))
        }
    };
    Ok(Staged {
        outcome: CorpusOutcome::PublishedProtocol(ProtocolCorpusPublication {
            exit_code,
            document,
            diagnostic,
        }),
        ledger: None,
        started: true,
        probe: None,
        deadline: None,
    })
}

fn execute_wave(
    jobs: Vec<(usize, RowRequest)>,
    workers: NonZeroUsize,
    allowance: usize,
    cancel: &Cancel,
    capture_probe: bool,
    stage_protocol: &(impl Fn(PreparedProtocolReplay, usize, &Cancel) -> Staged + Sync),
) -> Vec<(usize, Staged)> {
    let groups: Vec<Vec<(usize, RowRequest)>> = if capture_probe {
        jobs.into_iter().map(|job| vec![job]).collect()
    } else {
        group_compatible_jobs(jobs)
            .into_iter()
            .flat_map(|group| {
                if batch_route_selected(group.len(), workers) {
                    vec![group]
                } else {
                    group.into_iter().map(|job| vec![job]).collect()
                }
            })
            .collect()
    };
    if workers == NonZeroUsize::MIN || groups.len() < 2 {
        return groups
            .into_iter()
            .flat_map(|group| {
                if group.len() > 1 {
                    let temporal = group
                        .into_iter()
                        .filter_map(|(index, request)| match request {
                            RowRequest::Temporal { request, .. } => Some((index, request)),
                            RowRequest::Protocol(_) => None,
                        })
                        .collect();
                    stage_native_batch(temporal, allowance, cancel, workers)
                } else {
                    group
                        .into_iter()
                        .map(|(index, request)| {
                            (
                                index,
                                stage_request(
                                    request,
                                    allowance,
                                    cancel,
                                    capture_probe,
                                    stage_protocol,
                                ),
                            )
                        })
                        .collect()
                }
            })
            .collect();
    }
    let group_workers = if groups.len() == 1 {
        workers
    } else {
        NonZeroUsize::MIN
    };
    let mut groups = groups.into_iter();
    let mut completed = Vec::new();
    loop {
        let batch: Vec<_> = groups.by_ref().take(workers.get()).collect();
        if batch.is_empty() {
            break;
        }
        std::thread::scope(|scope| {
            let handles: Vec<_> = batch
                .into_iter()
                .map(|group| {
                    scope.spawn(move || {
                        if group.len() > 1 {
                            let temporal = group
                                .into_iter()
                                .filter_map(|(index, request)| match request {
                                    RowRequest::Temporal { request, .. } => Some((index, request)),
                                    RowRequest::Protocol(_) => None,
                                })
                                .collect();
                            stage_native_batch(temporal, allowance, cancel, group_workers)
                        } else {
                            group
                                .into_iter()
                                .map(|(index, request)| {
                                    (
                                        index,
                                        stage_request(
                                            request,
                                            allowance,
                                            cancel,
                                            capture_probe,
                                            stage_protocol,
                                        ),
                                    )
                                })
                                .collect()
                        }
                    })
                })
                .collect();
            completed.extend(
                handles
                    .into_iter()
                    .flat_map(|handle| handle.join().expect("native replay worker panicked")),
            );
        });
    }
    completed
}

fn batch_route_selected(rows: usize, workers: NonZeroUsize) -> bool {
    matches!((rows, workers.get()), (4, 4) | (259, 1 | 2 | 4))
}

fn group_compatible_jobs(jobs: Vec<(usize, RowRequest)>) -> Vec<Vec<(usize, RowRequest)>> {
    let mut groups: Vec<Vec<(usize, RowRequest)>> = Vec::new();
    for (index, request) in jobs {
        let candidate = match &request {
            RowRequest::Temporal { request, .. } => Some(request),
            RowRequest::Protocol(_) => None,
        };
        let existing = candidate.and_then(|candidate| {
            groups.iter().position(|group| {
                let Some((_, RowRequest::Temporal { request: first, .. })) = group.first() else {
                    return false;
                };
                temporal_rows_compatible(first, candidate)
            })
        });
        if let Some(group) = existing {
            groups[group].push((index, request));
        } else {
            groups.push(vec![(index, request)]);
        }
    }
    groups
}

fn temporal_rows_compatible(first: &PreparedClauseRun, candidate: &PreparedClauseRun) -> bool {
    temporal_monitor_name(first) == temporal_monitor_name(candidate)
        && temporal_binding(first) == temporal_binding(candidate)
        && fsl_replay::spine::clause_batch_compatible(first, candidate)
}

/// Report the selected native temporal batch groups for integration assertions.
#[cfg(feature = "test-support")]
pub fn selected_temporal_batch_group_sizes(
    rows: &[CorpusRevision],
    workers: NonZeroUsize,
) -> Vec<usize> {
    let mut groups: Vec<Vec<&PreparedClauseRun>> = Vec::new();
    for row in rows {
        let existing = groups.iter().position(|group| {
            temporal_rows_compatible(group[0], &row.request)
        });
        if let Some(index) = existing {
            groups[index].push(&row.request);
        } else {
            groups.push(vec![&row.request]);
        }
    }
    groups
        .into_iter()
        .filter_map(|group| batch_route_selected(group.len(), workers).then_some(group.len()))
        .collect()
}

fn temporal_monitor_name(request: &PreparedClauseRun) -> Option<&str> {
    match &request.selection {
        ClauseRunSelection::Temporal { name, .. }
        | ClauseRunSelection::SampledTemporal { name, .. } => Some(name),
        _ => None,
    }
}

fn temporal_binding(
    request: &PreparedClauseRun,
) -> Option<&fsl_eval::temporal::evidence::TraceBinding> {
    let trace = match &request.selection {
        ClauseRunSelection::Temporal { trace, .. }
        | ClauseRunSelection::SampledTemporal { trace, .. } => trace,
        _ => return None,
    };
    match trace {
        TraceInput::Progressed { binding, .. } => Some(binding),
        TraceInput::Timestamped { window, .. } => window.binding.as_ref(),
        TraceInput::Timed { binding, .. } => binding.as_deref(),
        TraceInput::Finite(_) | TraceInput::Lasso { .. } | TraceInput::Model { .. } => None,
    }
}

#[cfg(test)]
mod batch_route_selection_tests {
    use super::batch_route_selected;
    use std::num::NonZeroUsize;

    #[test]
    fn short_corpus_uses_batch_only_at_qualified_width() {
        assert!(!batch_route_selected(4, NonZeroUsize::new(1).unwrap()));
        assert!(!batch_route_selected(4, NonZeroUsize::new(2).unwrap()));
        assert!(batch_route_selected(4, NonZeroUsize::new(4).unwrap()));
        for width in [1, 2, 4] {
            assert!(batch_route_selected(259, NonZeroUsize::new(width).unwrap()));
        }
        for (rows, width) in [(3, 4), (5, 4), (64, 4), (259, 8), (258, 4)] {
            assert!(!batch_route_selected(rows, NonZeroUsize::new(width).unwrap()));
        }
    }
}

/// Replay admitted native temporal revisions, dispatching independent
/// authorities concurrently and committing whole logical waves.
///
/// Output is in ordinal order. A correction always receives the native ledger
/// of its bound authority at dispatch, independent of what any graph hint
/// claimed. Failed output and cancelled waves cannot advance a ledger.
///
/// # Errors
/// Returns a corpus admission refusal before dispatch for invalid metadata,
/// out-of-scope requests or input limits. Native refusals remain per-row.
#[implements("FR-1076-AC-1", "FR-1076-AC-2")]
pub fn replay_temporal_corpus(
    rows: Vec<CorpusRevision>,
    limits: &CorpusLimits,
    cancel: &Cancel,
) -> Result<Vec<CorpusResult>, CorpusRefusal> {
    replay_with_publication(
        rows.into_iter().map(CorpusRow::from),
        limits,
        cancel,
        |_| {},
        temporal_only,
        None,
    )
}

/// Publish the ordinary temporal corpus and retain optional finite-scan
/// comparison inputs separately. A probe backend runs only after this call
/// returns, with its own cancellation handle.
///
/// # Errors
/// Returns the ordinary corpus admission refusal.
#[implements("FR-1076-AC-1", "FR-1076-AC-2")]
pub fn replay_temporal_corpus_with_probe(
    rows: Vec<CorpusRevision>,
    limits: &CorpusLimits,
    cancel: &Cancel,
    probe_rows: NonZeroUsize,
) -> Result<(Vec<CorpusResult>, TemporalProbeBatch), CorpusRefusal> {
    let mut probe = TemporalProbeBatch::new(probe_rows);
    let result = replay_with_publication(
        rows.into_iter().map(CorpusRow::from),
        limits,
        cancel,
        |_| {},
        temporal_only,
        Some(&mut probe),
    )?;
    probe.sort();
    Ok((result, probe))
}

/// Replay a mixed corpus over the native temporal and linked Analyze owners.
///
/// The caller supplies its ordinary Analyze negotiator factory. Each protocol
/// invocation constructs its own negotiator and finishes the original native
/// result inside the worker, publishing bounded canonical bytes in ordinal order.
///
/// # Errors
/// Returns a corpus admission refusal for invalid metadata or input limits.
/// Native declines and whole-request refusals remain per-row.
#[implements("FR-1076-AC-1", "FR-1076-AC-2", "FR-1076-AC-3")]
pub fn replay_corpus<N: Negotiate>(
    rows: Vec<ReplayCorpusRevision>,
    limits: &CorpusLimits,
    cancel: &Cancel,
    new_negotiator: impl Fn() -> N + Sync,
) -> Result<Vec<CorpusResult>, CorpusRefusal> {
    replay_with_publication(
        rows.into_iter().map(CorpusRow::from),
        limits,
        cancel,
        |_| {},
        |request, allowance, cancel| {
            request.with_result(&mut new_negotiator(), cancel, |result| {
                stage_protocol_result(result, allowance).unwrap_or_else(Staged::failed)
            })
        },
        None,
    )
}

fn temporal_only(_: PreparedProtocolReplay, _: usize, _: &Cancel) -> Staged {
    unreachable!("the temporal corpus entry admits only temporal rows")
}

/// Exercise the normal producer and publication path with a controlled
/// checkpoint immediately before each logical wave publishes (zero based).
/// # Errors
/// Returns the same corpus admission refusal as [`replay_temporal_corpus`].
#[cfg(feature = "test-support")]
pub fn replay_temporal_corpus_with_test_publication(
    rows: Vec<CorpusRevision>,
    limits: &CorpusLimits,
    cancel: &Cancel,
    before_publication: impl FnMut(usize),
) -> Result<Vec<CorpusResult>, CorpusRefusal> {
    replay_with_publication(
        rows.into_iter().map(CorpusRow::from),
        limits,
        cancel,
        before_publication,
        temporal_only,
        None,
    )
}

fn replay_with_publication(
    rows: impl ExactSizeIterator<Item = CorpusRow>,
    limits: &CorpusLimits,
    cancel: &Cancel,
    mut before_publication: impl FnMut(usize),
    stage_protocol: impl Fn(PreparedProtocolReplay, usize, &Cancel) -> Staged + Sync,
    mut probe: Option<&mut TemporalProbeBatch>,
) -> Result<Vec<CorpusResult>, CorpusRefusal> {
    if rows.len() > limits.rows {
        return Err(CorpusRefusal::Rows {
            requested: rows.len(),
            limit: limits.rows,
        });
    }
    let mut rows: Vec<_> = rows.collect();
    rows.sort_unstable_by_key(|row| row.ordinal);
    let (groups, mut authorities) = admit_rows(&mut rows, limits.input_bytes)?;
    let waves = plan_waves(&rows, &groups, limits.wave_rows)?;
    let workers = limits
        .workers
        .min(std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN));
    let allowance = limits.row_result_bytes.get();
    let funded = limits.result_bytes / allowance;
    let mut results: Vec<_> = rows
        .iter_mut()
        .map(|row| CorpusResult {
            ordinal: row.ordinal,
            revision: std::mem::take(&mut row.revision),
            outcome: CorpusOutcome::ResultBudget,
        })
        .collect();
    let mut rows: Vec<_> = rows.into_iter().map(|row| Some(row.request)).collect();
    for (wave_index, wave) in waves.into_iter().enumerate() {
        if let Some(cause) = cancel.cause() {
            for (index, row) in rows.iter().enumerate().take(funded) {
                if row.is_some() {
                    results[index].outcome = CorpusOutcome::Cancelled {
                        cause,
                        started: false,
                    };
                }
            }
            break;
        }
        let jobs = wave
            .into_iter()
            .filter(|index| *index < funded)
            .map(|index| {
                let mut row = rows[index]
                    .take()
                    .expect("each admitted revision dispatches once");
                if let Group::Authority(slot) = groups[index] {
                    let RowRequest::Temporal { request, .. } = &mut row else {
                        unreachable!("correction authority can only bind temporal replay");
                    };
                    *temporal_ledger(&mut request.selection)
                        .expect("admitted timestamped authority") = authorities[slot].clone();
                }
                (index, row)
            })
            .collect();
        let staged = execute_wave(
            jobs,
            workers,
            allowance,
            cancel,
            probe.is_some(),
            &stage_protocol,
        );
        before_publication(wave_index);
        let cancelled = cancel.cause();
        for (index, mut staged) in staged {
            if let Some(cause) = cancelled {
                results[index].outcome = CorpusOutcome::Cancelled {
                    cause,
                    started: staged.started,
                };
                continue;
            }
            if let Some(publication) = staged.deadline.take() {
                if let Some(cause) = publication
                    .deadline
                    .cause_at(DeadlineCheckpoint::RunPublication)
                {
                    staged = stage_temporal_refusal(
                        super::RunCause::SpineRun(Box::new(
                            fsl_replay::spine::RunRefusal::Cancelled(cause),
                        )),
                        publication.sources,
                        allowance,
                    );
                }
            }
            if let (Group::Authority(slot), Some(ledger)) = (groups[index], staged.ledger) {
                authorities[slot] = Some(ledger);
            }
            results[index].outcome = staged.outcome;
            if let (Some(probe), Some(scan)) = (probe.as_deref_mut(), staged.probe) {
                probe.push(TemporalProbeRow {
                    ordinal: results[index].ordinal,
                    scan,
                });
            }
        }
    }
    Ok(results)
}
