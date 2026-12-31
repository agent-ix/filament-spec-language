// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330: the `Temporal` selection of [`super::run_clause`]. It resolves one
//! temporal clause by name, admits each observation of the supplied trace
//! (FR-106), binds the clause's `over` parameter at position 0 and evaluates
//! the clause once through the TemporalTrace evaluator (FR-327, FR-328,
//! FR-329).

use fsl_eval::temporal::evidence::TraceBinding;
use fsl_eval::temporal::{LedgerEntry, ProgressLedger};
use fsl_replay_base::result::TemporalDecisiveExt as _;
use fsl_replay_spine::replay_model_input::PackageEvaluatorExt as _;
use fsl_replay_spine::spine::native_failure::NativeConstructionFailureExt as _;
use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;
use fsl_replay_spine::spine::trace_input::TraceInputExt as _;
use std::collections::BTreeMap;
use std::fmt::Write as _;

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Stop, Value, ValueType};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    evaluate_observed_decisive, DecisiveAtom, DecisiveSearch, DecisiveStop, FirstUndefined,
    HoldsStop, ObservedPositions, ProgressedRefusal, TemporalOutcome, TemporalOutcomeView,
    TemporalRefusal, TemporalTrace, TimestampedTrace, UndefinedCause, UndefinedEvaluation,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::source::Source;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, population_universe_for, AdmissionFailure, AdmissionRecord,
    AdmissionUsage, DocumentProvision, DocumentRef, Provisions,
};
use ix_trace_rs::implements;

use super::trace_refusal::{ClauseSite, TraceSite};
use super::{
    convert_call_failure, convert_outcome, ClauseDisposition, ClauseRunReport, ClauseRunUsage,
    CompiledRun, ConsequentEventRefusal, ConsequentSourceEvents, NativeConstructionFailure,
    RunRefusal, TemporalIndeterminateReason, TemporalTraceRefusal, TemporalUndefinedCause,
    TemporalVerdict,
};
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_spine::spine::progress::{
    LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure, ProgressCompleteness,
    ProgressLowerBoundary, Refusal,
};
use fsl_replay_spine::spine::temporal_verdict::{
    trace_refusal, verdict, FiniteWindowAssessment, SharedWindowEvaluation,
};
use fsl_replay_spine::spine::trace_input::{
    observation_identity, observation_identity_labels, ordered_timestamped_positions,
    ordered_timestamped_read_positions, sample_index, OverObject, Timestamped, TimestampedCover,
    TimestampedMissingValuation, TimestampedObservation, TimestampedObservationRef,
    TimestampedObservationSourceRef, TimestampedReadView, TraceInput,
};
use fsl_replay_spine::spine::SAMPLE_AUTHORITY;

mod package_selection;
mod package_window;
use fsl_replay_engine::package_finite_subject::PackageSubjectContext;
use fsl_replay_engine::source_atom as source_render;
pub use package_selection::{
    run_package_snapshots, PackageSelectionNotRead, PackageSnapshotRequest,
};

struct TemporalInput<'a> {
    trace: &'a TraceInput,
    timestamped: Option<&'a TimestampedReadView<'a>>,
}

impl TemporalInput<'_> {
    fn listed(&self) -> usize {
        self.timestamped
            .map_or_else(|| self.trace.listed(), TimestampedReadView::len)
    }

    fn carries_progress(&self) -> bool {
        self.timestamped.is_some() || self.trace.carries_progress()
    }

    fn shape(&self) -> Option<TemporalTrace> {
        self.timestamped
            .map_or_else(|| self.trace.shape(), TimestampedReadView::shape)
    }

    fn progress(&self) -> Result<Option<(ProgressAssertion, Vec<ObservedPosition>)>, usize> {
        match self.timestamped {
            Some(view) => view.progress_from(0),
            None => Ok(self.trace.progress()),
        }
    }
}

/// FR-993: the content fingerprint of the record sample whose canonical JSON
/// text is `text`: `sha256:` and the 64 lowercase hexadecimal digits of the
/// SHA-256 digest of its canonical value bytes, encoded by ADR-013's one
/// RFC 8785 encoder (`filament-canonical`). It is integrity data beside the
/// sample's index identity, never an identity (ADR-013 §2). Missing atom
/// indices are included as absence content when supplied.
///
/// # Errors
///
/// The internal fault `content-fingerprint-failed` when the canonical bytes
/// or their digest cannot be produced; no empty fingerprint is returned.
///
/// The absence set is FR-194/FR-641 `missing` content: a changed absence at a
/// covered index changes the fingerprint (FR-993). An empty set fingerprints
/// only the sample's canonical bytes.
pub fn sample_fingerprint_with(
    text: &str,
    absent: &[u64],
) -> Result<String, filament_semantic_value::catalog::InternalFault> {
    let wrapped;
    let text = if absent.is_empty() {
        text
    } else {
        let mut atoms = absent.to_vec();
        atoms.sort_unstable();
        atoms.dedup();
        wrapped = format!("{{\"absent\":{atoms:?},\"sample\":{text}}}");
        wrapped.as_str()
    };
    let failed = || {
        filament_semantic_value::catalog::InternalFault::new(
            "temporal",
            "content-fingerprint-failed",
        )
    };
    let document = filament_canonical::read(text.as_bytes(), u64::MAX).map_err(|_| failed())?;
    let digest = filament_canonical::sha256(&document, filament_canonical::Limits::new(u64::MAX))
        .map_err(|_| failed())?;
    let mut fingerprint = String::with_capacity(71);
    fingerprint.push_str("sha256:");
    for byte in digest.as_bytes() {
        fingerprint.push_str(&format!("{byte:02x}"));
    }
    Ok(fingerprint)
}

/// A fingerprint failure with native allocation distinguished from invalid
/// canonical input.
pub(super) enum SampleFingerprintFailure {
    /// The allocator refused a requested buffer size.
    Allocation(usize),
    /// The sample could not be read or canonically encoded.
    Fault(filament_semantic_value::catalog::InternalFault),
}

/// Build a sample fingerprint with fallible scratch and output reservations.
pub(super) fn sample_fingerprint_with_fallible(
    text: &str,
    absent: &[u64],
) -> Result<String, SampleFingerprintFailure> {
    let failed = || {
        SampleFingerprintFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
            "temporal",
            "content-fingerprint-failed",
        ))
    };
    let mut wrapped = String::new();
    let input = if absent.is_empty() {
        text
    } else {
        let requested_atoms = absent.len().saturating_mul(std::mem::size_of::<u64>());
        let mut atoms = Vec::new();
        atoms
            .try_reserve_exact(absent.len())
            .map_err(|_| SampleFingerprintFailure::Allocation(requested_atoms))?;
        atoms.extend_from_slice(absent);
        atoms.sort_unstable();
        atoms.dedup();
        let atom_bytes = atoms.iter().fold(0_usize, |total, atom| {
            total
                .saturating_add(decimal_digits(*atom))
                .saturating_add(2)
        });
        let requested = "{\"absent\":["
            .len()
            .saturating_add(atom_bytes.saturating_sub(2))
            .saturating_add("],\"sample\":".len())
            .saturating_add(text.len())
            .saturating_add(1);
        wrapped
            .try_reserve_exact(requested)
            .map_err(|_| SampleFingerprintFailure::Allocation(requested))?;
        wrapped.push_str("{\"absent\":[");
        for (index, atom) in atoms.iter().enumerate() {
            if index != 0 {
                wrapped.push_str(", ");
            }
            write!(&mut wrapped, "{atom}").map_err(|_| failed())?;
        }
        wrapped.push_str("],\"sample\":");
        wrapped.push_str(text);
        wrapped.push('}');
        wrapped.as_str()
    };
    let document =
        filament_canonical::read(input.as_bytes(), u64::MAX).map_err(|error| match error {
            filament_canonical::ReadError::Allocation { requested } => {
                SampleFingerprintFailure::Allocation(requested)
            }
            _ => failed(),
        })?;
    let digest = filament_canonical::sha256(&document, filament_canonical::Limits::new(u64::MAX))
        .map_err(|error| match error {
        filament_canonical::Error::Allocation { requested } => {
            SampleFingerprintFailure::Allocation(requested)
        }
        _ => failed(),
    })?;
    let mut fingerprint = String::new();
    fingerprint
        .try_reserve_exact(71)
        .map_err(|_| SampleFingerprintFailure::Allocation(71))?;
    fingerprint.push_str("sha256:");
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for byte in digest.as_bytes() {
        fingerprint.push(char::from(HEX[usize::from(byte >> 4)]));
        fingerprint.push(char::from(HEX[usize::from(byte & 0x0f)]));
    }
    Ok(fingerprint)
}

fn decimal_digits(mut value: u64) -> usize {
    let mut digits = 1;
    while value >= 10 {
        value /= 10;
        digits += 1;
    }
    digits
}

/// FR-330-AC-18, FR-643 Decision: a progress-carrying trace of record samples
/// as the run reads it past admission, each sample named by its index in the
/// trace with its content fingerprint (FR-993), so the ledger and the
/// finite-window trace hold no sample's value. A `Timestamped` sample's index
/// is its place in FR-501's canonical order, which its value decides among
/// positions of one stamp and order key, so the listing order still decides
/// nothing. `Ok(None)` for a trace that needs no renaming.
#[ix_trace_rs::string_edge]
fn indexed_samples(
    trace: &TraceInput,
) -> Result<Option<TraceInput>, filament_semantic_value::catalog::InternalFault> {
    let sample = |document: &DocumentRef| document.authority == SAMPLE_AUTHORITY;
    let cite = |index: usize, document: &DocumentRef, absent: &[u64]| {
        sample_fingerprint_with(&document.identity, absent).map(|fingerprint| {
            sample_index(u64::try_from(index).unwrap_or(u64::MAX), Some(&fingerprint))
        })
    };
    match trace {
        TraceInput::Progressed {
            trace: documents,
            progress,
            lower_boundary,
            binding,
        } if documents.iter().any(sample) => Ok(Some(TraceInput::Progressed {
            trace: documents
                .iter()
                .enumerate()
                .map(|(index, document)| {
                    if sample(document) {
                        cite(index, document, &[])
                    } else {
                        Ok(document.clone())
                    }
                })
                .collect::<Result<_, _>>()?,
            progress: *progress,
            lower_boundary: *lower_boundary,
            binding: binding.clone(),
        })),
        TraceInput::Timestamped {
            observations,
            progress,
            window,
        } if observations.iter().any(|o| sample(&o.document)) => {
            let view = Timestamped {
                observations,
                progress: *progress,
                window,
            };
            // The canonical place of each listed observation, by its index
            // in the listing.
            let mut canonical = vec![None; observations.len()];
            for (place, (listed, _)) in ordered_timestamped_positions(&view).iter().enumerate() {
                if let Some(slot) = canonical.get_mut(*listed) {
                    *slot = Some(place);
                }
            }
            let renamed = observations
                .iter()
                .enumerate()
                .zip(canonical)
                .map(|((listed, observation), canonical)| match canonical {
                    Some(index) if sample(&observation.document) => {
                        let absent: Vec<u64> = window
                            .missing_valuations
                            .iter()
                            .filter(|missing| usize::try_from(missing.position) == Ok(listed))
                            .map(|missing| missing.atom)
                            .collect();
                        cite(index, &observation.document, &absent).map(|document| {
                            TimestampedObservation {
                                document,
                                ..observation.clone()
                            }
                        })
                    }
                    _ => Ok(observation.clone()),
                })
                .collect::<Result<_, _>>()?;
            Ok(Some(TraceInput::Timestamped {
                observations: renamed,
                progress: *progress,
                window: window.clone(),
            }))
        }
        TraceInput::Finite(_)
        | TraceInput::Timed { .. }
        | TraceInput::Progressed { .. }
        | TraceInput::Timestamped { .. }
        | TraceInput::Lasso { .. }
        | TraceInput::Model { .. } => Ok(None),
    }
}

/// One observation the late-data cutoff excluded, as the result's `late`
/// list writes it (FR-501 "Request-file spelling").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LateEntry {
    /// The observation's index in input order.
    pub position: u64,
    /// The observation's identity (FR-106), by which a repair admits it.
    pub observation: String,
    /// The classified event instant: the upper end of its uncertainty.
    pub stamp: u64,
    /// Its arrival watermark.
    pub arrival: u64,
    /// The canonical positions of the activations whose windows it falls in.
    pub anchors: Vec<u64>,
}

/// One late observation a superseding repair admitted (FR-526).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedLate {
    /// The observation's index in input order.
    pub position: u64,
    /// The observation's identity.
    pub observation: String,
}

/// FR-502: admit one request's progress into its ledger. FR-501 and FR-504
/// call this once per accepted request, with the binding the request runs
/// under, the progress its trace asserts, the identities and stamps of its
/// positions and the request's `progress.covered_positions` setting.
///
/// # Errors
///
/// The disposition the request reports: `invalid_runtime_input`/
/// `invalid-value` carrying the contradiction, or an `Incomplete` verdict when
/// the covered positions outgrew the setting. The ledger is unchanged either
/// way.
pub fn admit_progress(
    ledger: &ProgressLedger,
    binding: &LedgerBinding,
    assertion: ProgressAssertion,
    positions: &[ObservedPosition],
    covered_positions: u64,
) -> Result<ProgressLedger, Box<ClauseDisposition>> {
    ledger
        .admit(binding, assertion, positions, covered_positions)
        .map_err(progress_refusal)
}

pub(crate) fn progress_refusal(
    refusal: fsl_eval::temporal::LedgerRefusal,
) -> Box<ClauseDisposition> {
    match Refusal::from(refusal) {
        Refusal::Contradiction(contradiction) => Box::new(
            ClauseDisposition::ProgressContradiction(Box::new((*contradiction).into())),
        ),
        Refusal::LimitReached(reached) => Box::new(ClauseDisposition::Temporal(
            TemporalVerdict::ProgressLimitReached(reached),
        )),
        Refusal::Allocation(requested) => Box::new(ClauseDisposition::TemporalRefusal(
            TemporalTraceRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
                requested,
                location: None,
            }),
        )),
    }
}

/// FR-330 Inputs: one `Temporal` selection.
pub(super) struct TemporalRun<'a> {
    /// The caller's bound on values retained by one aggregate window.
    pub(super) max_window_values: u64,
    /// The clause's declared name.
    pub(super) name: &'a str,
    /// The supplied trace.
    pub(super) trace: &'a TraceInput,
    /// The clause's `over` binding.
    pub(super) over: Option<&'a OverObject>,
    /// The caller's ledger, when it carries one.
    pub(super) ledger: Option<&'a ProgressLedger>,
    /// What FR-522 authenticates a clock-bearing trace against; `None` for a
    /// run that holds no emission, which accepts only a `Finite` or `Lasso`
    /// trace.
    pub(super) authentication: Option<TemporalAuthentication<'a>>,
    /// Whether the run reports its valuation (FR-757) in place of a verdict.
    pub(super) valuation: bool,
    /// FR-820: the letter tape a carried clause state reads in place of the
    /// record samples the trace names; `None` for a batch run.
    pub(super) tape: Option<TapeInput<'a>>,
    /// Carried readers over observations still admitted by value.
    pub(super) values: Option<ValueReaders<'a>>,
    /// Borrowed timestamped rows for a provisional carried run.
    pub(super) timestamped_view: Option<&'a TimestampedReadView<'a>>,
    pub(super) model_activation: Option<&'a super::ModelActivationProbe>,
}

/// The monitor carries these readers even when no shared letter tape can
/// represent an activation's captured values.
#[derive(Clone, Copy)]
pub(super) struct ValueReaders<'a> {
    pub(super) window: &'a std::cell::RefCell<fsl_eval::temporal::CarriedWindow>,
    pub(super) admission: &'a std::cell::RefCell<CarriedAdmission>,
    pub(super) timed: &'a std::cell::RefCell<fsl_eval::temporal::TimedCarry>,
    pub(super) identities: Option<u64>,
    pub(super) finite: Option<&'a std::cell::RefCell<ValueActivations>>,
    pub(super) base: u64,
    pub(super) closing: bool,
    pub(super) settled: bool,
}

/// The activation positions still read by the finite by-value monitor.
#[derive(Clone, Debug, Default, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ValueActivations {
    next: u64,
    open: Vec<u64>,
    undefined: std::collections::BTreeSet<u64>,
    active: bool,
    pub(super) primary_false: Option<u64>,
    #[serde(skip)]
    found: Vec<fsl_eval::temporal::ObservedWindowBreach>,
}

impl ValueActivations {
    pub(super) fn fits(&self, positions: u64) -> bool {
        self.next <= positions
            && self.open.windows(2).all(|pair| pair[0] < pair[1])
            && self.open.last().is_none_or(|at| *at < self.next)
            && self.undefined.last().is_none_or(|at| *at < positions)
            && self.primary_false.is_none_or(|at| at < self.next)
    }

    pub(super) fn needed_from(&self) -> u64 {
        self.open.first().copied().unwrap_or(self.next)
    }

    pub(super) fn active(&self) -> bool {
        self.active
    }

    pub(super) fn forget_undefined_before(&mut self, at: u64) {
        self.undefined = self.undefined.split_off(&at);
    }

    pub(super) fn take_breaches(&mut self) -> Vec<fsl_eval::temporal::ObservedWindowBreach> {
        std::mem::take(&mut self.found)
    }

    fn evaluate(
        &mut self,
        run: &CompiledRun<'_>,
        node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
        positions: ObservedPositions<'_>,
        (shape, base, closing): (TemporalTrace, u64, bool),
        ctx: &mut EvalContext<'_>,
    ) -> Option<fsl_eval::temporal::ObservedRun> {
        use fsl_eval::temporal::ObservedWindowBreach;
        let TemporalTrace::Finite { len } = shape else {
            return None;
        };
        let end = base.saturating_add(len);
        if self.next == end && !closing {
            return None;
        }
        let mut open = Vec::new();
        for index in self.open.iter().copied().chain(self.next..end) {
            let at = fsl_eval::temporal::TemporalPosition::new(index - base);
            let outcome = fsl_eval::temporal::evaluate_monitor_activation(
                run.package,
                node,
                positions,
                shape,
                (at, !closing),
                ctx,
            );
            self.active |= !outcome.inactive;
            match &outcome.result {
                Ok(TemporalOutcome::Pending) => open.push(index),
                Ok(TemporalOutcome::Holds | TemporalOutcome::MissingFairnessPremise { .. }) => {}
                Ok(TemporalOutcome::Violated { .. }) => {
                    self.found.push(ObservedWindowBreach::Violated(index));
                }
                Ok(TemporalOutcome::Undefined(_)) => {
                    if let Some(mut undefined) = outcome.undefined {
                        undefined.position = fsl_eval::temporal::TemporalPosition::new(
                            base.saturating_add(undefined.position.index()),
                        );
                        if self.undefined.insert(undefined.position.index()) {
                            self.found.push(ObservedWindowBreach::Undefined(undefined));
                        }
                    }
                }
                _ => return Some(outcome),
            }
        }
        self.next = end;
        self.open = open;
        self.found.sort_by_key(|breach| match breach {
            ObservedWindowBreach::Violated(at) => (false, *at),
            ObservedWindowBreach::Undefined(read) => (true, read.position.index()),
        });
        None
    }
}

/// FR-820: what a carried clause state hands the run in place of its samples.
#[derive(Clone, Copy)]
pub(crate) struct TapeInput<'a> {
    /// The letters read at admission, one per position.
    pub(crate) tape: &'a fsl_eval::temporal::LetterTape,
    /// A provisional logical order over `tape`, when the carried timestamped
    /// state keeps its wire tape in arrival order.
    pub(crate) view: Option<&'a dyn fsl_eval::temporal::TapeReadView>,
    /// The samples the state holds by value, by position.
    pub(crate) values: &'a BTreeMap<u64, Value>,
    /// The captures fixed at the origin activation.
    pub(crate) captures: &'a [Value],
    /// Whether window aggregates are read from the tape on every route: FR-504.s
    /// open-scope reading of a closed-trace clause reads the aggregate letters
    /// the closed route read, so it needs no window of values.
    pub(crate) open_aggregates: bool,
    /// FR-820: the carried finite-window evaluation the run continues, in
    /// place of evaluating every position of a `Progressed` or `Timestamped`
    /// trace again.
    pub(crate) window: Option<&'a std::cell::RefCell<fsl_eval::temporal::CarriedWindow>>,
    /// FR-820: a snapshot trace's tape (`over` names a model object). Its
    /// letters stand in for the object environments, each snapshot having
    /// been admitted once when it arrived.
    pub(crate) snapshot: Option<SnapshotTape<'a>>,
    /// FR-820: what the state's earlier runs admitted of the trace and the
    /// ledger, which this run continues.
    pub(crate) admission: Option<&'a std::cell::RefCell<CarriedAdmission>>,
    /// FR-820: what the state's earlier runs valued of a timed clause's trace,
    /// which this run continues.
    pub(crate) timed: Option<&'a std::cell::RefCell<fsl_eval::temporal::TimedCarry>>,
    /// The absolute index of the first carried position that is still listed.
    pub(crate) listing_base: u64,
    /// The original stamp of an incremental finite-window trace.
    pub(crate) origin_stamp: u64,
    /// The first position a monitor can cite in evidence.
    pub(crate) evidence_base: u64,
    pub(crate) monitor_progress: Option<u64>,
}

/// The decisive descent of a snapshot tape: the violated activation, the
/// trace's length and its first silent sample.
pub(crate) type SnapshotDescend<'a> = &'a dyn Fn(
    u64,
    u64,
    Option<u64>,
    &mut EvalContext<'_>,
) -> Option<fsl_eval::temporal::ObservedRun>;

/// The decisive record of an atom of a snapshot tape.
pub(crate) type SnapshotRecord<'a> =
    &'a dyn Fn(
        &CompiledRun<'_>,
        DecisiveAtom,
        &mut EvalContext<'_>,
    )
        -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>>;

/// FR-820: what a carried snapshot state read of its trace once, in place of
/// admitting every snapshot again.
#[derive(Clone, Copy)]
pub(crate) struct SnapshotTape<'a> {
    /// Stable-slot read view used for this provisional or committed run.
    pub(crate) tape: &'a dyn fsl_eval::temporal::TapeReadView,
    /// The first snapshot whose admission failed, in trace order.
    pub(crate) failure: Option<&'a AdmissionFailure>,
    /// The position of the first failed snapshot admission.
    pub(crate) failure_at: Option<u64>,
    /// The object `over` names, resolved in the observation at position 0.
    pub(crate) over: Result<&'a filament_exact::ObjectReference, &'a OverMiss>,
    /// The descent to a violation's decisive atom.
    pub(crate) descend: SnapshotDescend<'a>,
    /// The decisive record of the atom the descent found.
    pub(crate) record: SnapshotRecord<'a>,
}

/// FR-820: what a carried clause state's runs admitted of its trace and its
/// ledger, so each run admits only the positions added since. One is kept
/// for the report's run and one for FR-504's open-scope reading.
#[derive(Clone, Debug, Default)]
pub(crate) struct CarriedAdmission {
    /// The finite-window trace of a `Progressed` or `Timestamped` trace, as
    /// the last run admitted it.
    trace: Option<TimestampedTrace>,
    /// The ledger the last admission returned.
    ledger: Option<LedgerCarry>,
    /// Preconstructed journal storage for canonical ledger checkpoints.
    checkpoints: std::rc::Rc<std::cell::RefCell<Vec<Option<LedgerCheckpoint>>>>,
    /// Branches abandoned before a later admission could attach its pruning
    /// range to a reusable prefix.
    pending_prune: Option<(usize, Option<usize>)>,
    /// The immutable clock selection for this clause state's package and
    /// occurrence, shared by readings of the same trace kind and binding.
    clock: Option<(
        &'static str,
        TraceBinding,
        super::AuthenticatedTemporalSelection,
    )>,
}

/// The ledger a carried admission returned, and what it was admitted from.
#[derive(Clone, Debug)]
struct LedgerCarry {
    /// The binding's entry in the ledger the run started from.
    start: Option<LedgerEntry>,
    /// The binding's entry in the ledger the run returned: `start`'s covered
    /// positions with the trace's first `admitted` positions added.
    output: LedgerEntry,
    /// Deduplication state before identity-window trimming. Reusing this is
    /// safe only while its completeness boundary still matches `start`.
    working: LedgerEntry,
    /// How many of the trace's positions `output` covers.
    admitted: usize,
    /// The last of them.
    last: Option<ObservedPosition>,
    /// The latest checkpoint in the canonical branch for this carry.
    checkpoint_tail: Option<usize>,
    /// A discarded branch to reclaim after the enclosing monitor commit.
    pending_prune: Option<(usize, Option<usize>)>,
}

/// One exact canonical prefix of a carried monitor admission.
#[derive(Clone, Debug)]
struct LedgerCheckpoint {
    /// Number of canonical positions included in `entry`.
    ordinal: usize,
    /// Number of live checkpoints in this branch through this row.
    depth: usize,
    /// The ledger entry after admitting the prefix through `ordinal`.
    entry: LedgerEntry,
    /// The prefix's externally published view after its retention window.
    output: LedgerEntry,
    /// The last observed position in that prefix.
    last: Option<ObservedPosition>,
    /// Prior canonical checkpoint, allowing a late insertion to branch from
    /// the unaffected prefix without copying checkpoint history.
    previous: Option<usize>,
}

impl LedgerCarry {
    /// Keep the exact checkpoint at `len`, or report that no validated prefix
    /// exists there and the caller must perform full admission.
    #[implements("FR-643-AC-29")]
    fn truncate_to(
        &mut self,
        len: usize,
        checkpoints: &std::rc::Rc<std::cell::RefCell<Vec<Option<LedgerCheckpoint>>>>,
    ) -> bool {
        if self.admitted <= len {
            return true;
        }
        let Some((index, ordinal, entry, output, last)) = (|| {
            let rows = checkpoints.borrow();
            let mut index = self.checkpoint_tail;
            loop {
                let at = index?;
                let row = rows.get(at)?.as_ref()?;
                if row.ordinal == len {
                    return Some((
                        at,
                        row.ordinal,
                        row.entry.clone(),
                        row.output.clone(),
                        row.last.clone(),
                    ));
                }
                if row.ordinal < len {
                    return None;
                }
                index = row.previous;
            }
        })() else {
            return false;
        };
        let old_tail = self.checkpoint_tail;
        if self.pending_prune.is_none() && old_tail != Some(index) {
            self.pending_prune = old_tail.map(|tail| (tail, Some(index)));
        }
        self.output = output;
        self.working = entry;
        self.admitted = ordinal;
        self.last = last;
        self.checkpoint_tail = Some(index);
        true
    }
}

/// FR-820 "No partial state": a [`CarriedAdmission`] before one call, kept
/// as its count of admitted positions.
#[derive(Clone, Debug)]
pub(crate) struct AdmissionMark {
    positions: Option<usize>,
    ledger: Option<LedgerCarry>,
    checkpoints: std::rc::Rc<std::cell::RefCell<Vec<Option<LedgerCheckpoint>>>>,
    checkpoint_len: usize,
    pending_prune: Option<(usize, Option<usize>)>,
}

/// Whether `left` and `right` are one version of one entry.
#[implements("FSpec-FR-094-AC-14", "FR-643-AC-29")]
fn same_entry(left: Option<&LedgerEntry>, right: Option<&LedgerEntry>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            left.assertion() == right.assertion()
                && left.monitor_boundary() == right.monitor_boundary()
                && left.covered_list().shares(right.covered_list())
        }
        (None, None) => true,
        (Some(_), None) | (None, Some(_)) => false,
    }
}

impl CarriedAdmission {
    pub(crate) fn reset_listing(&mut self) {
        self.trace = None;
    }
    /// Forget stamps and identity copies already summarized by the evaluator.
    pub(crate) fn forget_before(&mut self, first: usize) {
        if let Some(trace) = self.trace.as_mut() {
            trace.forget_before(first.min(trace.observed().saturating_sub(1)));
        }
        self.prune_committed_checkpoints();
    }

    /// Release checkpoint rows made unreachable by a committed late-order
    /// branch. The outer clause mark keeps rollback rows alive until commit.
    #[implements("FR-643-AC-29")]
    pub(crate) fn prune_committed_checkpoints(&mut self) {
        if std::rc::Rc::strong_count(&self.checkpoints) != 1 {
            return;
        }
        let inherited_prune = self.pending_prune.take();
        let Some(held) = self.ledger.as_mut() else {
            self.checkpoints.borrow_mut().clear();
            return;
        };
        let held_prune = held.pending_prune.take();
        let mut arena = self.checkpoints.borrow_mut();
        for (mut cursor, prefix) in [held_prune, inherited_prune].into_iter().flatten() {
            while Some(cursor) != prefix {
                let Some(Some(row)) = arena.get_mut(cursor).map(Option::take) else {
                    break;
                };
                let Some(previous) = row.previous else {
                    break;
                };
                cursor = previous;
            }
        }
        let live = held
            .checkpoint_tail
            .and_then(|tail| arena.get(tail).and_then(Option::as_ref))
            .map_or(0, |row| row.depth);
        if arena.len() > live.saturating_mul(2).max(16) {
            let mut indices = Vec::new();
            if indices.try_reserve_exact(live).is_ok() {
                let mut index = held.checkpoint_tail;
                while let Some(at) = index {
                    let Some(row) = arena.get(at).and_then(Option::as_ref) else {
                        break;
                    };
                    indices.push(at);
                    index = row.previous;
                }
                let mut compacted = Vec::new();
                if compacted.try_reserve_exact(indices.len()).is_ok() {
                    let mut previous = None;
                    for at in indices.into_iter().rev() {
                        let Some(Some(mut row)) = arena.get_mut(at).map(Option::take) else {
                            continue;
                        };
                        row.previous = previous;
                        compacted.push(Some(row));
                        previous = Some(compacted.len().saturating_sub(1));
                    }
                    held.checkpoint_tail = previous;
                    *arena = compacted;
                }
            }
        }
    }
    /// The finite-window trace the last run admitted.
    pub(super) fn trace_ref(&self) -> Option<&TimestampedTrace> {
        self.trace.as_ref()
    }

    /// The admission as it is now, for [`Self::restore`].
    pub(crate) fn mark(&self) -> AdmissionMark {
        AdmissionMark {
            positions: self.trace.as_ref().map(TimestampedTrace::observed),
            ledger: self.ledger.clone(),
            checkpoints: self.checkpoints.clone(),
            checkpoint_len: self.checkpoints.borrow().len(),
            pending_prune: self.pending_prune,
        }
    }

    /// Put back the admission `mark` was taken of.
    pub(crate) fn restore(&mut self, mark: AdmissionMark) {
        match (mark.positions, self.trace.as_mut()) {
            (Some(positions), Some(trace)) => trace.truncate(positions),
            (None, _) => self.trace = None,
            (Some(_), None) => {}
        }
        mark.checkpoints.borrow_mut().truncate(mark.checkpoint_len);
        self.checkpoints = mark.checkpoints;
        self.ledger = mark.ledger;
        self.pending_prune = mark.pending_prune;
    }

    /// Keep a validated trace prefix while restoring the ledger from the
    /// surrounding provisional transaction. This separates reusable source
    /// custody from ledger results that must follow the caller's next input.
    #[implements("FR-501-AC-20", "FR-643-AC-29")]
    pub(crate) fn restore_trace_prefix(
        &mut self,
        mark: AdmissionMark,
        keep: usize,
        keep_prior_ledger: bool,
    ) {
        if let Some(trace) = self.trace.as_mut() {
            trace.truncate(keep);
        }
        let current = self.ledger.take().and_then(|mut ledger| {
            ledger
                .truncate_to(keep, &self.checkpoints)
                .then_some(ledger)
        });
        let prior = keep_prior_ledger
            .then_some(mark.ledger)
            .flatten()
            .filter(|ledger| ledger.admitted <= keep);
        self.ledger = current.or(prior);
    }

    /// Keep only the first `len` positions: the positions after them take
    /// another order (FR-501 "Canonical order").
    #[implements("FR-643-AC-29")]
    pub(crate) fn truncate(&mut self, len: usize) {
        if let Some(trace) = self.trace.as_mut() {
            trace.truncate(len);
        }
        if let Some(held) = self.ledger.as_mut() {
            if held.admitted > len {
                if !held.truncate_to(len, &self.checkpoints) {
                    if let Some(tail) = held.checkpoint_tail {
                        self.pending_prune = Some((tail, None));
                    }
                    self.ledger = None;
                }
            }
        }
    }

    /// The carried trace with every position of `listed` admitted, the first
    /// `held` of which it holds already: the ones after them, or all when the
    /// carried trace is not a prefix of the listing. `open` makes the trace the
    /// first time. Returns how many positions are to be admitted.
    fn continue_trace(
        &mut self,
        base: usize,
        listed: usize,
        held: impl Fn(&TimestampedTrace, usize) -> bool,
        open: impl FnOnce() -> TimestampedTrace,
    ) -> (&mut TimestampedTrace, usize) {
        let end = base.saturating_add(listed);
        let from = match self.trace.as_ref() {
            Some(trace)
                if (base..=end).contains(&trace.observed()) && held(trace, trace.observed()) =>
            {
                trace.observed()
            }
            _ => base,
        };
        if from == base
            && self
                .trace
                .as_ref()
                .is_some_and(|trace| trace.position_base() > base)
        {
            self.trace = None;
        }
        let trace = self.trace.get_or_insert_with(open);
        trace.truncate(from);
        (trace, end.saturating_sub(from))
    }
}

/// FR-502, FR-820: [`admit_progress`] for a carried state. When the ledger
/// the run starts from is the one the carried admission returned, or the
/// one it started from, only the positions after the ones it admitted are
/// checked and added; the result equals the whole trace's admission.
/// Returns the ledger and the number of positions admitted.
#[implements("FSpec-FR-094-AC-14", "FR-643-AC-29")]
fn admit_carried_progress(
    ledger: &ProgressLedger,
    binding: &LedgerBinding,
    trace: &TraceInput,
    carry: &mut CarriedAdmission,
    covered_positions: u64,
    monitor: Option<u64>,
    base: usize,
    timestamped_view: Option<&TimestampedReadView<'_>>,
) -> Result<(ProgressLedger, usize), ClauseDisposition> {
    let retained = ledger.entry(binding);
    let listed =
        base.saturating_add(timestamped_view.map_or_else(|| trace.listed(), |view| view.len()));
    let position_at = |absolute: usize| {
        let mut position = absolute.checked_sub(base).and_then(|offset| {
            timestamped_view.map_or_else(
                || trace.position_at(offset),
                |view| view.position_at(offset),
            )
        })?;
        if matches!(trace, TraceInput::Progressed { .. }) {
            position.stamp = u64::try_from(absolute).ok()?;
        }
        Some(position)
    };
    let current_assertion = if let Some(view) = timestamped_view {
        view.progress
    } else {
        match trace {
            TraceInput::Progressed { progress, .. } | TraceInput::Timestamped { progress, .. } => {
                *progress
            }
            _ => return Err(refused("invalid-value", BTreeMap::new())),
        }
    };
    let prior_carry = carry.ledger.take();
    let (mut from, covered, validated_prefix, reused_prefix, mut working) =
        match prior_carry.as_ref() {
            Some(held)
                if ((same_entry(retained, held.start.as_ref())
                    && held.working.monitor_boundary()
                        == held.start.as_ref().and_then(LedgerEntry::monitor_boundary))
                    || same_entry(retained, Some(&held.output)))
                    && (base..=listed).contains(&held.admitted)
                    && held
                        .admitted
                        .checked_sub(1)
                        .map_or(held.last.is_none(), |at| {
                            position_at(at).as_ref() == held.last.as_ref()
                        }) =>
            {
                (
                    held.admitted,
                    held.working.covered_list().clone(),
                    monitor.map(|_| held.working.clone()),
                    true,
                    held.working.clone(),
                )
            }
            _ => (
                base,
                retained
                    .map(|entry| entry.covered_list().clone())
                    .unwrap_or_default(),
                None,
                false,
                retained
                    .cloned()
                    .unwrap_or_else(|| LedgerEntry::new(current_assertion, Default::default())),
            ),
        };
    let checkpoints = carry.checkpoints.clone();
    let mut checkpoint_tail = prior_carry
        .as_ref()
        .filter(|_| reused_prefix)
        .and_then(|held| held.checkpoint_tail);
    if monitor.is_some() && !reused_prefix {
        if let Some(entry) = retained {
            let first = entry
                .monitor_boundary()
                .map_or(0, |boundary| boundary.first_position);
            let retained_end = entry
                .monitor_positions()
                .map(|(_, ordinal)| ordinal.saturating_add(1))
                .max()
                .unwrap_or(first);
            let retained_end = usize::try_from(retained_end).unwrap_or(usize::MAX);
            if listed >= retained_end {
                let candidate = base.max(retained_end).min(listed);
                from = candidate;
                for ((position, ordinal), order) in
                    entry.monitor_positions().zip(entry.monitor_order())
                {
                    let Ok(absolute) = usize::try_from(ordinal) else {
                        continue;
                    };
                    if !(base..candidate).contains(&absolute) {
                        continue;
                    }
                    let same_position = position_at(absolute).as_ref() == Some(position);
                    let listed_order = timestamped_view
                        .and_then(|view| view.get(absolute.saturating_sub(base)))
                        .and_then(|observation| observation.order_key)
                        .map(|key| (key.authority.as_str(), key.key))
                        .or_else(|| match trace {
                            TraceInput::Timestamped { observations, .. } => observations
                                .get(absolute.saturating_sub(base))
                                .and_then(|observation| observation.order_key.as_ref())
                                .map(|key| (key.authority.as_str(), key.key)),
                            _ => None,
                        });
                    let same_order = listed_order
                        == order
                            .order_key
                            .as_ref()
                            .map(|key| (key.authority.as_str(), key.key));
                    if !same_position || !same_order {
                        from = from.min(absolute);
                    }
                }
            }
        }
    }
    let progress = match timestamped_view {
        Some(view) => view
            .progress_from(from.saturating_sub(base))
            .map_err(native_allocation_disposition),
        None => Ok(trace.progress_from(from.saturating_sub(base))),
    };
    let progress = progress?;
    let Some((assertion, mut positions)) = progress else {
        return Err(refused("invalid-value", BTreeMap::new()));
    };
    if base != 0 && matches!(trace, TraceInput::Progressed { .. }) {
        for position in &mut positions {
            position.stamp = position
                .stamp
                .saturating_add(u64::try_from(base).unwrap_or(u64::MAX));
        }
    }
    let mut suffix_checkpoints = Vec::new();
    let mut published_suffix_checkpoints = Vec::new();
    if monitor.is_some() {
        suffix_checkpoints
            .try_reserve_exact(positions.len())
            .map_err(|_| {
                let requested_bytes = positions
                    .len()
                    .saturating_mul(std::mem::size_of::<LedgerEntry>());
                ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(
                    NativeConstructionFailure::Allocation {
                        requested: requested_bytes,
                        location: None,
                    },
                ))
            })?;
        checkpoints
            .borrow_mut()
            .try_reserve(positions.len())
            .map_err(|_| {
                let requested = positions
                    .len()
                    .saturating_mul(std::mem::size_of::<LedgerCheckpoint>());
                ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(
                    NativeConstructionFailure::Allocation {
                        requested,
                        location: None,
                    },
                ))
            })?;
        published_suffix_checkpoints
            .try_reserve_exact(positions.len())
            .map_err(|_| {
                let requested_bytes = positions
                    .len()
                    .saturating_mul(std::mem::size_of::<LedgerEntry>());
                ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(
                    NativeConstructionFailure::Allocation {
                        requested: requested_bytes,
                        location: None,
                    },
                ))
            })?;
    }
    let updated = match monitor {
        Some(limit) => ledger.admit_monitor_window_with_fallible_order_key(
            binding,
            assertion,
            u64::try_from(from).unwrap_or(u64::MAX),
            &positions,
            |offset| {
                let at = from.saturating_sub(base).saturating_add(offset);
                let key = timestamped_view
                    .and_then(|view| view.get(at))
                    .and_then(|observation| observation.order_key)
                    .or_else(|| match trace {
                        TraceInput::Timestamped { observations, .. } => observations
                            .get(at)
                            .and_then(|observation| observation.order_key.as_ref()),
                        _ => None,
                    });
                let Some(key) = key else {
                    return Ok(None);
                };
                let mut authority = String::new();
                authority
                    .try_reserve_exact(key.authority.len())
                    .map_err(|_| key.authority.len())?;
                authority.push_str(&key.authority);
                Ok(Some(fsl_eval::temporal::OrderKey {
                    authority,
                    key: key.key,
                }))
            },
            (limit, covered_positions),
            validated_prefix,
            prior_carry
                .as_ref()
                .filter(|_| reused_prefix)
                .map(|held| held.output.clone()),
            Some(&mut suffix_checkpoints),
            Some(&mut published_suffix_checkpoints),
        ),
        None => ledger.admit_continued(binding, assertion, covered, &positions, covered_positions),
    }
    .map_err(Refusal::from)
    .map_err(|refusal| match refusal {
        Refusal::Contradiction(contradiction) => {
            ClauseDisposition::ProgressContradiction(Box::new((*contradiction).into()))
        }
        Refusal::LimitReached(reached) => {
            ClauseDisposition::Temporal(TemporalVerdict::ProgressLimitReached(reached))
        }
        Refusal::Allocation(requested) => ClauseDisposition::TemporalRefusal(
            TemporalTraceRefusal::NativeConstruction(NativeConstructionFailure::Allocation {
                requested,
                location: None,
            }),
        ),
    })?;
    if monitor.is_some() {
        let mut arena = checkpoints.borrow_mut();
        for (offset, (entry, output)) in suffix_checkpoints
            .into_iter()
            .zip(published_suffix_checkpoints)
            .enumerate()
        {
            let ordinal = from.saturating_add(offset).saturating_add(1);
            working = entry.clone();
            let depth = checkpoint_tail
                .and_then(|previous| arena.get(previous).and_then(Option::as_ref))
                .map_or(0, |previous| previous.depth)
                .saturating_add(1);
            let index = arena.len();
            arena.push(Some(LedgerCheckpoint {
                ordinal,
                depth,
                entry,
                output,
                last: ordinal.checked_sub(1).and_then(position_at),
                previous: checkpoint_tail,
            }));
            checkpoint_tail = Some(index);
        }
    } else if let Some(updated_entry) = updated.entry(binding) {
        working = updated_entry.clone();
    }
    carry.ledger = updated.entry(binding).map(|output| LedgerCarry {
        start: retained.cloned(),
        output: output.clone(),
        working,
        admitted: listed,
        last: listed.checked_sub(1).and_then(position_at),
        checkpoint_tail,
        pending_prune: prior_carry
            .as_ref()
            .and_then(|held| {
                if reused_prefix {
                    held.pending_prune
                } else {
                    held.checkpoint_tail.map(|tail| (tail, None))
                }
            })
            .or_else(|| carry.pending_prune.take()),
    });
    Ok((updated, positions.len()))
}

pub(super) fn native_allocation_disposition(requested: usize) -> ClauseDisposition {
    ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(
        NativeConstructionFailure::Allocation {
            requested,
            location: None,
        },
    ))
}

/// Why `over` did not resolve in the observation at position 0.
#[derive(Clone, Debug)]
pub(crate) enum OverMiss {
    /// The population universe of the `over` type did not resolve.
    Universe(AdmissionFailure),
    /// The observation holds no object of that key.
    Missing,
    /// The clause's `over` parameter is not of a reference type.
    NotReference,
}

impl OverMiss {
    /// The disposition FR-330 reports for the miss of `over`.
    pub(crate) fn disposition(&self, over: &OverObject) -> ClauseDisposition {
        match self {
            Self::Universe(failure) => ClauseDisposition::Admit(failure.clone()),
            Self::NotReference => ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "over-is-a-reference",
                ),
            ),
            Self::Missing => refused(
                "wrong-role-mapping",
                BTreeMap::from([
                    ("population", over.population.to_string()),
                    ("object", over.key.clone()),
                ]),
            ),
        }
    }
}

/// FR-330 Inputs: `over`, the object of the reference type `over_type`,
/// resolved in `environment`, the observation at position 0.
pub(crate) fn resolve_over(
    run: &CompiledRun<'_>,
    over_type: &ValueType,
    over: &OverObject,
    environment: Option<&ObjectEnvironment>,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::ObjectReference, OverMiss> {
    let ValueType::Reference(type_identity) = over_type else {
        return Err(OverMiss::NotReference);
    };
    resolve_over_in(
        run.package.checker_record().model_inputs(),
        run.packages,
        run.model_limits,
        type_identity,
        over,
        environment,
        ctx,
    )
}

/// [`resolve_over`] for the reference type `type_identity`, over the model
/// selections a package route reads as well as a source route does.
pub(crate) fn resolve_over_in(
    selections: fsl_semantics::model::observation::ModelSelections<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    type_identity: &filament_exact::EffectiveId,
    over: &OverObject,
    environment: Option<&ObjectEnvironment>,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::ObjectReference, OverMiss> {
    let universe = population_universe_for(
        selections,
        packages,
        model_limits,
        type_identity.clone(),
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(OverMiss::Universe)?;
    environment
        .and_then(|environment| environment.objects().find(universe, &over.key))
        .cloned()
        .ok_or(OverMiss::Missing)
}

/// FR-350: report a later position's bound-object miss only when that
/// position declares the named population complete.
#[implements("FR-350-AC-35")]
pub(crate) fn complete_population_over_failure(
    run: &CompiledRun<'_>,
    over_type: &ValueType,
    over: &OverObject,
    environment: &ObjectEnvironment,
    ctx: &EvalContext<'_>,
) -> Option<AdmissionFailure> {
    complete_population_over_failure_from_resolution(
        resolve_over(run, over_type, over, Some(environment), ctx),
        over,
        environment,
    )
}

/// The complete-population rule over the source or package route's typed resolution.
#[implements("FR-350-AC-35")]
pub(crate) fn complete_population_over_failure_from_resolution(
    resolved: Result<filament_exact::ObjectReference, OverMiss>,
    over: &OverObject,
    environment: &ObjectEnvironment,
) -> Option<AdmissionFailure> {
    match resolved {
        Ok(_) | Err(OverMiss::NotReference) => None,
        Err(OverMiss::Universe(failure)) => Some(failure),
        Err(OverMiss::Missing) if environment.population_complete(&over.population) => {
            let mut disposition = OverMiss::Missing.disposition(over);
            disposition.take_admission()
        }
        Err(OverMiss::Missing) => None,
    }
}

/// The emitted package a clock-bearing trace is authenticated against.
#[derive(Clone, Copy)]
pub struct TemporalAuthentication<'a> {
    /// The compiled package's `temporal_bindings` rows, keyed by clause
    /// identity (FR-522 "Authentication").
    pub clock_rows: &'a fsl_package_base::TemporalBindingRows,
    /// The emitted bytes after strict checked-package admission.
    pub admitted_package: &'a filament_contract_model::CheckedPackageV2,
}

/// FR-522 "Authentication": compare a `TraceBinding` against the profile and
/// clock rows recovered from the strictly admitted package. A mismatch is
/// refused at stage `admit`, `invalid_runtime_input`/`invalid-value`, with the
/// first differing dimension and asserted/expected values. The clock row is
/// the one keyed by the declaration's `occurrence`. The checked
/// declaration identity comes from emission's exact `(NodeKey, occurrence)`
/// mapping; the profile and clock are read from that declaration's admitted
/// temporal subject.
/// The model-time configuration read from the admitted timed model and its unit.
fn admitted_model_time_binding(
    package: &filament_contract_model::CheckedPackageV2,
    subject: &fsl_package::checked_views::TemporalSubjectView<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<TraceBinding>, Box<ClauseDisposition>> {
    if subject.profile().definition.identity.as_ref() != TemporalProfile::Timed.identity() {
        return Ok(None);
    }
    let invalid = || Box::new(refused("invalid-value", BTreeMap::new()));
    let Some(binding) = package
        .model_time_for_clause_bounded(subject.declaration(), ctx.bounds(), ctx.builder())
        .map_err(|error| match error {
            filament_contract_model::CheckedModelTimeBoundedError::Refused(_) => invalid(),
            filament_contract_model::CheckedModelTimeBoundedError::Stopped(stop) => {
                Box::new(carried_stop(ctx, stop))
            }
        })?
    else {
        return Ok(None);
    };
    let declaration = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == binding.unit())
        .and_then(|node| node.declaration.as_ref())
        .ok_or_else(invalid)?;
    let unit = declaration
        .qualified_name
        .iter()
        .map(|part| part.as_ref())
        .collect::<Vec<_>>()
        .join("::");
    Ok(Some(TraceBinding {
        profile: subject.profile().definition.identity.to_string().into(),
        clock_name: "model-time".into(),
        parameters: fsl_package::ClockConfiguration::Timed { unit: unit.into() },
    }))
}

fn authenticate_binding(
    binding: Option<&TraceBinding>,
    subject: &fsl_package::checked_views::TemporalSubjectView<'_>,
    occurrence: u64,
    package: &filament_contract_model::CheckedPackageV2,
    ctx: &EvalContext<'_>,
) -> Result<crate::spine::clause::AuthenticatedTemporalSelection, Box<ClauseDisposition>> {
    let model_time = admitted_model_time_binding(package, subject, ctx)?;
    let Some(binding) = binding.or(model_time.as_ref()) else {
        return Err(Box::new(refused("invalid-value", BTreeMap::new())));
    };
    let binding = binding.clone();
    let selection = fsl_eval::temporal::evidence::ClauseSelection {
        declaration: subject.declaration(),
        profile: subject.profile(),
        clock: subject
            .occurrences()
            .iter()
            .find(|found| found.ordinal == occurrence)
            .and_then(|found| subject.clock_of(found)),
    };
    let authenticated = match model_time.as_ref().map(|binding| &binding.parameters) {
        Some(fsl_package::ClockConfiguration::Timed { unit }) => {
            binding.authenticate_model_time(&selection, unit)
        }
        _ => binding.authenticate(&selection),
    }
    .map_err(|mismatch| {
        let mut fields = BTreeMap::from([
            ("mismatched_dimension", mismatch.dimension.name().to_owned()),
            ("asserted", mismatch.asserted),
        ]);
        if let Some(expected) = mismatch.expected {
            fields.insert("expected", expected);
        }
        Box::new(refused("invalid-value", fields))
    })?;
    Ok(crate::spine::clause::AuthenticatedTemporalSelection {
        declaration: authenticated.declaration,
        source_regions: subject.source_span().regions.clone(),
        profile: authenticated.profile,
        clock_name: authenticated.clock_name,
        clock: authenticated.clock,
    })
}

/// The disposition of the route's `stop` in a temporal run, carried and
/// never a truth value: a cancellation is the run's `Cancelled` outcome, a
/// bound or deadline its `Incomplete` stop record (ADR-014 TR-5), a physical
/// allocation failure a native-construction refusal, and a semantic stop a
/// broken invariant.
pub(crate) fn carried_stop(ctx: &EvalContext<'_>, stop: Stop) -> ClauseDisposition {
    match stop {
        Stop::Cancelled { cause } => ClauseDisposition::Temporal(TemporalVerdict::Cancelled(cause)),
        stop => match ctx.portable_stop(stop, None) {
            Ok(record) => ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record)),
            Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(physical))) => {
                ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(
                    NativeConstructionFailure::Allocation {
                        requested: fsl_eval::simulation::ExpansionFailure::from_stop(
                            Stop::Physical(physical),
                        )
                        .allocation_requested()
                        .unwrap_or(usize::MAX),
                        location: None,
                    },
                ))
            }
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                super::stopped_disposition(ctx, stop)
            }
        },
    }
}

/// Reserve room for `additional` more items of `list` before it grows, so a
/// host that cannot provide it stops the route instead of aborting it.
///
/// # Errors
///
/// The physical capacity stop naming the bytes the reservation needed.
pub(crate) fn reserve_items<T>(list: &mut Vec<T>, additional: usize) -> Result<(), Stop> {
    list.try_reserve_exact(additional).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::from_size(
                (additional as u128).saturating_mul(std::mem::size_of::<T>() as u128),
            ),
        })
    })
}

/// The route's `stop` as the refusal a spine report carries: a cancellation
/// with its cause, any other stop with its portable record, and a stop with
/// no portable record in its original kernel form.
pub(crate) fn stop_refusal(ctx: &EvalContext<'_>, stop: Stop) -> Box<RunRefusal> {
    Box::new(match stop {
        Stop::Cancelled { cause } => RunRefusal::Cancelled(cause),
        stop => match ctx.portable_stop(stop, None) {
            Ok(record) => RunRefusal::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => RunRefusal::KernelStop(stop),
        },
    })
}

/// An owned copy of `text`, its bytes reserved before they are written.
///
/// # Errors
///
/// The physical capacity stop naming the bytes the copy needed.
pub(crate) fn owned_text(text: &str) -> Result<String, Stop> {
    let mut owned = String::new();
    owned.try_reserve_exact(text.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::from_size(text.len() as u128),
        })
    })?;
    owned.push_str(text);
    Ok(owned)
}

pub(super) fn refused(
    cause: &'static str,
    fields: BTreeMap<&'static str, String>,
) -> ClauseDisposition {
    ClauseDisposition::Admit(AdmissionFailure::Refused(Box::new(AdmissionRecord {
        catalog: CatalogCode::new(Code::InvalidRuntimeInput.as_str(), cause),
        fields: fields.into(),
        path: Vec::new(),
        kernel: None,
    })))
}

/// Authenticate a trace against its selected strict package occurrence.
fn authenticate_bare_trace(
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
    trace: &TraceInput,
    observed_root: bool,
    ctx: &EvalContext<'_>,
) -> Result<Option<crate::spine::clause::AuthenticatedTemporalSelection>, Box<ClauseDisposition>> {
    let (binding, derive) = match trace {
        TraceInput::Timed { binding, .. } => (binding.as_deref(), binding.is_none()),
        TraceInput::Progressed { binding, .. } => (Some(binding), false),
        TraceInput::Timestamped { window, .. } => (window.binding.as_ref(), false),
        TraceInput::Finite(_) if observed_root => (None, true),
        _ => return Ok(None),
    };
    let row = package
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.name.as_ref() == name)
        .ok_or_else(|| {
            Box::new(ClauseDisposition::MissingName {
                name: name.to_owned(),
            })
        })?;
    let subject = fsl_package::checked_views::temporal_subject(
        package,
        &row.declaration,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|stop| Box::new(carried_stop(ctx, stop)))?
    .map_err(|_| Box::new(refused("invalid-value", BTreeMap::new())))?;
    let derived = subject
        .occurrences()
        .iter()
        .find(|found| found.ordinal == row.occurrence)
        .and_then(|found| subject.clock_of(found))
        .map(|clock| TraceBinding {
            profile: subject.profile().definition.identity.to_string().into(),
            clock_name: clock.clock_name.to_string().into(),
            parameters: clock.clock.clone(),
        });
    if observed_root
        && !derived.as_ref().is_some_and(|binding| {
            matches!(
                binding.parameters,
                fsl_package::ClockConfiguration::EventPosition { .. }
            )
        })
    {
        return Err(Box::new(refused(
            "invalid-value",
            BTreeMap::from([("member", "binding".to_owned())]),
        )));
    }
    authenticate_binding(
        binding.or_else(|| derive.then_some(derived.as_ref()).flatten()),
        &subject,
        row.occurrence,
        package,
        ctx,
    )
    .map(Some)
}

/// FR-330 Inputs and FR-522: the profile `node`'s clause reads `trace`
/// under, and the authentication of a clock-bearing trace's binding against
/// the emitted rows. The authentication precedes every position of the trace
/// (FR-330-AC-11). The selection is `None` for a `Finite` or `Lasso` trace.
/// The route's stop while the emitted subject is read is carried.
fn authenticate_trace(
    site: ClauseSite<'_>,
    trace: &TraceInput,
    authentication: Option<TemporalAuthentication<'_>>,
    ctx: &EvalContext<'_>,
) -> Result<Option<crate::spine::clause::AuthenticatedTemporalSelection>, Box<ClauseDisposition>> {
    let node = site.node;
    let clause = node.clause();
    let observed_root = fsl_eval::temporal::observed_root_atom(clause).is_some();
    // FR-645: a trace kind the clause's profile does not read refuses at stage
    // `admit` before any position is admitted.
    if !super::trace_refusal::profile_reads(clause.profile()).contains(&trace.kind()) {
        return Err(Box::new(ClauseDisposition::TraceRefused(Box::new(
            site.kind_mismatch(trace.kind()),
        ))));
    }
    let missing_binding = || {
        Box::new(refused(
            "invalid-value",
            BTreeMap::from([("member", "binding".to_owned())]),
        ))
    };
    if observed_root && authentication.is_none() {
        return Err(missing_binding());
    }
    let derived_binding = match (trace, authentication) {
        (TraceInput::Timed { binding: None, .. }, Some(authentication)) => {
            clause_trace_binding(site.package, clause.name(), authentication, ctx)
                .map_err(|stop| Box::new(carried_stop(ctx, stop)))?
        }
        (TraceInput::Finite(_), Some(authentication)) if observed_root => Some(
            clause_trace_binding(site.package, clause.name(), authentication, ctx)
                .map_err(|stop| Box::new(carried_stop(ctx, stop)))?
                .ok_or_else(missing_binding)?,
        ),
        _ => None,
    };
    let binding = match trace {
        TraceInput::Progressed { binding, .. } => Some(binding),
        TraceInput::Timestamped { window, .. } => window.binding.as_ref(),
        TraceInput::Timed { binding, .. } => binding.as_deref().or(derived_binding.as_ref()),
        TraceInput::Finite(_) if derived_binding.is_some() => derived_binding.as_ref(),
        TraceInput::Finite(_) | TraceInput::Lasso { .. } | TraceInput::Model { .. } => {
            return Ok(None);
        }
    };
    // A caller that holds no emission asserts none (FR-820: the decided reading
    // of a `Finite` trace needs no binding), so a clock-bearing trace is read
    // unauthenticated. With rows, the temporal subject is read to authenticate
    // the trace's binding.
    let Some(TemporalAuthentication {
        clock_rows,
        admitted_package,
    }) = authentication
    else {
        return Ok(None);
    };
    let fault = |what: &'static str| {
        Box::new(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new("FR-050", what),
        ))
    };
    let Some(declaration) = clock_rows.declaration(node.identity(), node.claim().ordinal()) else {
        return Err(fault("emitted-temporal-declaration-retains-checked-id"));
    };
    let subject = fsl_package::checked_views::temporal_subject(
        admitted_package,
        declaration,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|stop| Box::new(carried_stop(ctx, stop)))?
    .map_err(|_| fault("admitted-temporal-subject-resolves"))?;
    authenticate_binding(
        binding,
        &subject,
        node.claim().ordinal(),
        admitted_package,
        ctx,
    )
    .map(Some)
}

#[implements("FR-522-AC-9")]
fn authenticate_carried_trace(
    site: ClauseSite<'_>,
    trace: &TraceInput,
    authentication: Option<TemporalAuthentication<'_>>,
    admission: Option<&std::cell::RefCell<CarriedAdmission>>,
    ctx: &EvalContext<'_>,
) -> Result<Option<super::AuthenticatedTemporalSelection>, Box<ClauseDisposition>> {
    let binding = match trace {
        TraceInput::Progressed { binding, .. } => Some(binding),
        TraceInput::Timestamped { window, .. } => window.binding.as_ref(),
        _ => None,
    };
    let (Some(admission), Some(binding), Some(authentication)) =
        (admission, binding, authentication)
    else {
        return authenticate_trace(site, trace, authentication, ctx);
    };
    let kind = trace.kind();
    if let Some((held_kind, held_binding, selection)) = &admission.borrow().clock {
        if *held_kind == kind && held_binding == binding {
            ctx.bounds()
                .poll()
                .map_err(|stop| Box::new(carried_stop(ctx, stop)))?;
            return Ok(Some(selection.clone()));
        }
    }
    let selection = authenticate_trace(site, trace, Some(authentication), ctx)?;
    if let Some(selection) = &selection {
        admission.borrow_mut().clock = Some((kind, binding.clone(), selection.clone()));
    }
    Ok(selection)
}

/// FR-283: the profile fit and FR-522 authentication of `trace` for the
/// temporal clause `name` of `package`, before any of its positions is
/// admitted. A clause `package` does not declare, and a `Finite` or `Lasso`
/// trace, authenticate nothing.
/// `authentication` is `None` for a caller that holds no emission
///
/// # Errors
///
/// The `admit`-stage disposition [`run_package_temporal`] would report for
/// the same request, or the route's carried stop.
pub fn authenticate_package_trace(
    package: &fsl_package::CheckedPackage,
    name: &str,
    trace: &TraceInput,
    authentication: Option<TemporalAuthentication<'_>>,
    ctx: &EvalContext<'_>,
) -> Result<(), Box<ClauseDisposition>> {
    let Some(node) = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
    else {
        return Ok(());
    };
    let site = ClauseSite { package, node };
    authenticate_trace(site, trace, authentication, ctx).map(drop)
}

/// The `TraceBinding` a trace of the clause `name` asserts to agree with the
/// emitted package: its profile, clock name and clock configuration, read from
/// the admitted `temporal_bindings` row. `None` for a clause the package does
/// not declare or that has no clock row.
///
/// # Errors
///
/// The route's stop while the emitted temporal subject is read.
pub fn clause_trace_binding(
    package: &fsl_package::CheckedPackage,
    name: &str,
    authentication: TemporalAuthentication<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<TraceBinding>, Stop> {
    let Some(node) = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
    else {
        return Ok(None);
    };
    let Some(declaration) = authentication
        .clock_rows
        .declaration(node.identity(), node.claim().ordinal())
    else {
        return Ok(None);
    };
    let Ok(subject) = fsl_package::checked_views::temporal_subject(
        authentication.admitted_package,
        declaration,
        ctx.bounds(),
        ctx.builder(),
    )?
    else {
        return Ok(None);
    };
    let occurrence = node.claim().ordinal();
    let row = subject
        .occurrences()
        .iter()
        .find(|found| found.ordinal == occurrence)
        .and_then(|found| subject.clock_of(found));
    Ok(row.map(|row| TraceBinding {
        profile: subject.profile().definition.identity.to_string().into(),
        clock_name: row.clock_name.to_string().into(),
        parameters: row.clock.clone(),
    }))
}

/// The ledger and window bounds of a package temporal run.
#[derive(Clone, Copy, Debug)]
pub struct TemporalBounds {
    /// The system setting `progress.covered_positions` (FR-255): the most
    /// positions, each record sample's content fingerprint with it (FR-993),
    /// the ledger covers.
    pub covered_positions: u64,
    /// The caller's `monitor.max_window_values` bound (FR-194).
    pub max_window_values: u64,
}

impl Default for TemporalBounds {
    fn default() -> Self {
        Self {
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
        }
    }
}

/// FR-283: one temporal clause run over a checked package, with no source to
/// compile: the caller supplies the sources the checked package was built
/// from and, for a clock-bearing trace, the emission it authenticates
/// against.
pub struct PackageTemporalRequest<'a> {
    /// The checked package the clause is declared in.
    pub package: &'a fsl_package::CheckedPackage,
    /// FR-056's package input, read by admission.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The limits admission re-normalizes the domain packages under.
    pub model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// The snapshot documents the trace's positions name.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// FR-106's observation limits.
    pub observation_limits: fsl_semantics::model::observation::ObservationLimits,
    /// The temporal clause's declared name.
    pub name: &'a str,
    /// The supplied trace.
    pub trace: &'a TraceInput,
    /// The object the clause's `over` parameter names; `None` for a clause
    /// over a declared record trace subject, whose positions are record
    /// samples (FR-641).
    pub over: Option<&'a OverObject>,
    /// The progress ledger carried into the run (FR-502); `None` starts a
    /// fresh one for a trace that asserts progress.
    pub ledger: Option<&'a ProgressLedger>,
    /// The unit's and each library's source the package was checked from;
    /// a locus and an atom name are rendered from them.
    pub sources: &'a [Source],
    /// What FR-522 authenticates a `Progressed` or `Timestamped` trace
    /// against; `None` for a request that holds no emission, which reads a
    /// `Progressed` or `Timestamped` trace unauthenticated (FR-820), with no
    /// `authenticated_temporal_selection` in its report.
    pub authentication: Option<TemporalAuthentication<'a>>,
    /// The ledger and window bounds.
    pub bounds: TemporalBounds,
}

/// FR-283: run one temporal clause over a supplied finite or lasso trace
/// through the evaluator [`super::run_clause`]'s `Temporal` selection uses.
/// A progressed or timestamped trace without `authentication` is read
/// unauthenticated: its binding is not checked and its report carries no
/// authenticated selection.
#[implements("FR-194-AC-3")]
pub fn run_package_temporal(
    request: &PackageTemporalRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    run_package_temporal_over(request, None, ctx)
}

/// [`run_package_temporal`] reading `tape` in place of the record samples the
/// trace names (FR-820).
#[implements("FR-194-AC-3", "FR-643-AC-12")]
pub(crate) fn run_package_temporal_over(
    request: &PackageTemporalRequest<'_>,
    tape: Option<TapeInput<'_>>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    run_package_temporal_with_readers(request, tape, None, ctx)
}

pub(super) fn run_package_temporal_with_readers(
    request: &PackageTemporalRequest<'_>,
    tape: Option<TapeInput<'_>>,
    values: Option<ValueReaders<'_>>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    run_package_temporal_with_view(request, tape, values, None, ctx)
}

pub(super) fn run_package_temporal_with_timestamped_view(
    request: &PackageTemporalRequest<'_>,
    tape: Option<TapeInput<'_>>,
    values: Option<ValueReaders<'_>>,
    timestamped_view: &TimestampedReadView<'_>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    run_package_temporal_with_view(request, tape, values, Some(timestamped_view), ctx)
}

fn run_package_temporal_with_view(
    request: &PackageTemporalRequest<'_>,
    tape: Option<TapeInput<'_>>,
    values: Option<ValueReaders<'_>>,
    timestamped_view: Option<&TimestampedReadView<'_>>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    let provisions = Provisions {
        snapshots: request.snapshots,
        invocations: &DocumentProvision::default(),
    };
    let run = CompiledRun {
        ordinary_temporal: false,
        bounds: ctx.bounds(),
        consequent_limits: None,
        packages: request.packages,
        model_limits: request.model_limits,
        provisions,
        observation_limits: request.observation_limits,
        package: request.package,
        package_name: fsl_package::emitted_package_name(request.package).unwrap_or_default(),
        sources: request.sources,
        // FR-516: the capacity is the system setting
        // `progress.covered_positions` (FR-255), not a request member.
        progress_capacity: request.bounds.covered_positions,
        emit: fsl_replay_spine::spine::PackageEmissionLimits::default().emit(),
    };
    run_temporal(
        &run,
        &TemporalRun {
            max_window_values: request.bounds.max_window_values,
            name: request.name,
            trace: request.trace,
            over: request.over,
            ledger: request.ledger,
            authentication: request.authentication,
            valuation: false,
            tape,
            values,
            timestamped_view,
            model_activation: None,
        },
        ctx,
    )
}

pub use fsl_replay_engine::package_finite_subject::PackageSampledRequest;

/// The report of a package-route run that stopped with `disposition` and used
/// `usage`: no witness, ledger, window or counterexample.
pub fn disposition_report(
    disposition: ClauseDisposition,
    usage: ClauseRunUsage,
) -> Box<ClauseRunReport> {
    Box::new(ClauseRunReport {
        binding: None,
        basis: match &disposition {
            ClauseDisposition::Temporal(verdict) => verdict.basis(),
            _ => SettlementBasis::Unavailable,
        },
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        consequent_source_events: if disposition.truth().is_some() {
            ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
        } else {
            ConsequentSourceEvents::Unavailable
        },
        disposition,
        usage,
        ledger: None,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    })
}

/// The clause, its node's key, the represented samples and the trace's shape
/// of `request`, or the report of the first thing that stops the run: a clause
/// the package does not declare, a trace the package form does not read, a
/// sample the clause's record type refuses.
fn package_samples<'a>(
    request: &PackageSampledRequest<'a>,
    ctx: &EvalContext<'_>,
) -> Result<
    (
        &'a filament_checked::model::temporal::CheckedTemporalClause,
        &'a filament_exact::NodeKey,
        Vec<Value>,
        TemporalTrace,
    ),
    Box<ClauseRunReport>,
> {
    package_samples_from(request, request.trace, ctx)
}

fn package_samples_from<'a>(
    request: &PackageSampledRequest<'a>,
    sampled_from: &TraceInput,
    ctx: &EvalContext<'_>,
) -> Result<
    (
        &'a filament_checked::model::temporal::CheckedTemporalClause,
        &'a filament_exact::NodeKey,
        Vec<Value>,
        TemporalTrace,
    ),
    Box<ClauseRunReport>,
> {
    let early = |disposition| disposition_report(disposition, ClauseRunUsage::default());
    let Some((clause, key)) = request.clause else {
        return Err(early(ClauseDisposition::MissingName {
            name: request.name.to_owned(),
        }));
    };
    let (ValueType::Composite(record), Some(shape)) = (&clause.over().1, request.trace.shape())
    else {
        return Err(early(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new(
                "temporal",
                "package-sampled-run-reads-a-record-trace",
            ),
        )));
    };
    let samples = fsl_replay_engine::package_finite_subject::admit_package_samples(
        request.types,
        record,
        sampled_from,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|failure| match failure {
        fsl_semantics::model::observation::RecordFailure::Record(record) => early(
            ClauseDisposition::Admit(AdmissionFailure::Refused(Box::new(record))),
        ),
        fsl_semantics::model::observation::RecordFailure::Stopped(stop) => {
            early(carried_stop(ctx, stop))
        }
    })?;
    Ok((clause, key, samples, shape))
}

/// FR-757 "Cross-evaluation" over a checked package: the valuation of every
/// atom and activation of the clause over the record samples of a finite
/// trace or lasso, as the source route's valuation run reads it.
///
/// # Errors
///
/// The report the source route gives for the same stop: a missing clause, a
/// refused sample, or the fault of a valuation that reads every atom and
/// activation.
pub fn run_package_valuation(
    request: &PackageSampledRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<fsl_replay_spine::spine::ObservedValuation, Box<ClauseRunReport>> {
    let (clause, key, samples, shape) = package_samples(request, ctx)?;
    let evaluator_clause = clause;
    fsl_eval::temporal::package_observed_valuation(
        request.evaluator.as_inner(),
        evaluator_clause,
        key,
        &samples,
        shape,
        ctx,
    )
    .map(Into::into)
    .map_err(|failure| {
        let disposition = match failure {
            fsl_eval::temporal::ValuationStop::Refused(
                refusal @ TemporalRefusal::PopulationRefused { .. },
            ) => ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
            fsl_eval::temporal::ValuationStop::Use(failure) => ClauseDisposition::UseSource {
                failure,
                slot: None,
            },
            fsl_eval::temporal::ValuationStop::UseAt { failure, slot } => {
                ClauseDisposition::UseSource {
                    failure,
                    slot: Some(slot),
                }
            }
            fsl_eval::temporal::ValuationStop::Letter(
                fsl_eval::temporal::LetterStop::FamilyIncomplete(cause),
            ) => ClauseDisposition::Temporal(TemporalVerdict::FamilyIncomplete(Box::new(*cause))),
            fsl_eval::temporal::ValuationStop::Letter(
                fsl_eval::temporal::LetterStop::Incomplete(record),
            ) => ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record)),
            fsl_eval::temporal::ValuationStop::Letter(_)
            | fsl_eval::temporal::ValuationStop::Refused(_) => ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "valuation-reads-every-atom-and-activation",
                ),
            ),
        };
        disposition_report(disposition, ClauseRunUsage::default())
    })
}

fn package_call_disposition(
    failure: filament_eval::CallFailure,
    ctx: &EvalContext<'_>,
) -> ClauseDisposition {
    match failure {
        filament_eval::CallFailure::Admission(failure) => {
            ClauseDisposition::PackageAdmission(failure)
        }
        failure => refusal_disposition(*convert_call_failure(failure, ctx.route())),
    }
}

fn package_refused_disposition(
    evaluation: filament_eval::Evaluation,
    ctx: &EvalContext<'_>,
) -> ClauseDisposition {
    match fsl_replay_spine::spine::call::convert_outcome_resolving(
        evaluation,
        |_| None,
        &[],
        ctx.route(),
    ) {
        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
        Err(refusal) => refusal_disposition(*refusal),
    }
}

fn package_disposition(
    stopped: Option<HoldsStop>,
    result: Result<TemporalOutcome, TemporalRefusal>,
    inactive: bool,
    ctx: &EvalContext<'_>,
) -> (ClauseDisposition, Option<u64>) {
    match (stopped, result) {
        (_, Err(refusal @ TemporalRefusal::PopulationRefused { at, .. })) => (
            ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
            Some(at.index()),
        ),
        // A refused condition is the caller's: the source route's code and
        // cause, located at the package node, which has no source span.
        (Some(HoldsStop::Refused { at, evaluation }), _) => (
            package_refused_disposition(evaluation, ctx),
            Some(at.index()),
        ),
        (Some(HoldsStop::Failed(failure)), _) => (package_call_disposition(failure, ctx), None),
        (
            Some(HoldsStop::RefusedUse {
                at,
                evaluation,
                slot,
            }),
            _,
        ) => {
            let original = package_refused_disposition(evaluation, ctx);
            (
                ClauseDisposition::ConsumingSlot {
                    original: Box::new(original),
                    slot,
                },
                Some(at.index()),
            )
        }
        (Some(HoldsStop::FailedUse { failure, slot }), _) => (
            ClauseDisposition::ConsumingSlot {
                original: Box::new(package_call_disposition(failure, ctx)),
                slot,
            },
            None,
        ),
        (Some(HoldsStop::Use(failure)), _) => (
            ClauseDisposition::UseSource {
                failure,
                slot: None,
            },
            None,
        ),
        (Some(HoldsStop::UseAt { failure, slot }), _) => (
            ClauseDisposition::UseSource {
                failure,
                slot: Some(slot),
            },
            None,
        ),
        (None, Ok(_)) if inactive => (ClauseDisposition::Temporal(TemporalVerdict::Inactive), None),
        (None, Ok(outcome)) => (ClauseDisposition::Temporal(verdict(outcome)), None),
        (None, Err(TemporalRefusal::Fault(fault))) => {
            (ClauseDisposition::EvaluateFault(fault), None)
        }
        (None, Err(refusal)) => (
            ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
            None,
        ),
    }
}

/// FR-330: run the admitted package's temporal clause over record samples.
/// Progress and clock-bearing traces authenticate against the package's own
/// selected declaration. Names and loci read only caller-supplied sources.
pub fn run_package_sampled(
    request: &PackageSampledRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let authenticated = request
        .authenticated
        .unwrap_or_else(|| request.package.package());
    run_sampled(request, Some(authenticated), ctx)
}

/// FR-267 "Run identity wire": bind `report` to the admitted `package` the
/// clause `name` ran over. The claim is written only when it names `driven`,
/// the clause node the run evaluated.
#[implements("FR-267-AC-42")]
fn bind_admitted(
    report: &mut ClauseRunReport,
    package: &filament_contract_model::CheckedPackageV2,
    name: &str,
    driven: Option<&filament_exact::NodeKey>,
    ctx: &EvalContext<'_>,
) -> Result<(), PackageSelectionNotRead> {
    report.binding = Some(fsl_replay_engine::package_finite_subject::admitted_binding(
        package,
        name,
        driven,
        ctx.bounds(),
        ctx.builder(),
    )?);
    Ok(())
}

#[implements("FR-267-AC-42")]
fn run_sampled(
    request: &PackageSampledRequest<'_>,
    package: Option<&filament_contract_model::CheckedPackageV2>,
    ctx: &mut EvalContext<'_>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let mut report = evaluate_sampled(request, package, ctx)?;
    bind_admitted(
        &mut report,
        request.package.package(),
        request.name,
        request.clause.map(|(_, key)| key),
        ctx,
    )?;
    Ok(report)
}

#[implements("FR-531-AC-76")]
fn evaluate_sampled(
    request: &PackageSampledRequest<'_>,
    package: Option<&filament_contract_model::CheckedPackageV2>,
    ctx: &mut EvalContext<'_>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let native_join_budget = request.native_join_budget.clone();
    let early = |disposition| Ok(disposition_report(disposition, ClauseRunUsage::default()));
    let Some((clause, key)) = request.clause else {
        return early(ClauseDisposition::MissingName {
            name: request.name.to_owned(),
        });
    };
    let observed_root = fsl_eval::temporal::observed_root_atom(clause).is_some();
    if matches!(request.trace, TraceInput::Finite(_)) && !observed_root {
        return evaluate_finite_sampled(request, ctx, None);
    }
    let site = super::trace_refusal::PackageClauseSite { clause };
    if !super::trace_refusal::profile_reads(clause.profile()).contains(&request.trace.kind()) {
        return early(ClauseDisposition::TraceRefused(Box::new(
            site.kind_mismatch(request.trace.kind()),
        )));
    }
    let package = if observed_root {
        Some(request.package.package())
    } else {
        package
    };
    let authenticated = match package
        .map(|package| {
            authenticate_bare_trace(package, request.name, request.trace, observed_root, ctx)
        })
        .transpose()
    {
        Ok(value) => value.flatten(),
        Err(disposition) => return early(*disposition),
    };
    if matches!(request.trace, TraceInput::Finite(_)) {
        return evaluate_finite_sampled(request, ctx, authenticated);
    }
    let renamed = match indexed_samples(request.trace) {
        Ok(trace) => trace,
        Err(fault) => return early(ClauseDisposition::EvaluateFault(fault)),
    };
    let listed = renamed.as_ref().unwrap_or(request.trace);
    let screened = match package_window::screen(clause, listed) {
        Ok(screened) => screened,
        Err(disposition) => return early(*disposition),
    };
    let trace = screened
        .as_ref()
        .and_then(|screened| screened.trace.as_ref())
        .unwrap_or(listed);
    if request.ledger.is_some() && !trace.carries_progress() {
        return early(ClauseDisposition::TraceRefused(Box::new(
            site.ledger_without_progress(),
        )));
    }
    let empty_open_root = observed_root
        && matches!(trace, TraceInput::Progressed { trace, progress, .. }
            if trace.is_empty() && progress.scope == ProgressClosure::Open);
    if let Some(refusal) = empty_trace_refusal(&site, trace).filter(|_| !empty_open_root) {
        return early(ClauseDisposition::TraceRefused(Box::new(refusal)));
    }
    let progressed = match package_window::progressed(clause, trace, ctx) {
        Ok(trace) => trace,
        Err(disposition) => return early(*disposition),
    };
    let kept;
    let sampled_from = match (request.trace, screened.as_ref()) {
        (TraceInput::Timestamped { observations, .. }, Some(screened)) => {
            let Some(TraceInput::Timestamped {
                progress, window, ..
            }) = screened.trace.as_ref()
            else {
                return Err(PackageSelectionNotRead::selection(
                    "clause.selection.trace",
                    "screening retains the timestamped trace kind",
                ));
            };
            kept = TraceInput::Timestamped {
                observations: screened
                    .kept
                    .iter()
                    .filter_map(|position| observations.get(*position).cloned())
                    .collect(),
                progress: *progress,
                window: window.clone(),
            };
            &kept
        }
        _ => request.trace,
    };
    let (_, _, samples, _) = match package_samples_from(request, sampled_from, ctx) {
        Ok(read) => read,
        Err(report) => return Ok(report),
    };
    let Some(shape) = trace.shape() else {
        return early(refused("invalid-value", BTreeMap::new()));
    };
    let positions = fsl_eval::temporal::PackagePositions::Samples(&samples);
    let context = PackageSubjectContext::new(
        fsl_replay_engine::package_finite_subject::PackageSubjectSelection {
            package: request.package,
            evaluator: request.evaluator.as_inner(),
            clause,
            key,
            name: request.name,
            sources: request.sources,
            native_join_budget,
        },
        ctx,
    )?;
    if trace.carries_progress() {
        let mut finished = package_window::run(
            &context,
            positions,
            trace,
            screened.as_ref(),
            progressed.as_ref(),
            request.ledger,
            request.progress_capacity,
            AdmissionUsage::default(),
            ctx,
        )?;
        finished.authenticated_temporal_selection = authenticated;
        return Ok(Box::new(finished));
    }
    let evaluator_clause = clause;
    let observed = if context.native_join_budget.is_some() {
        if let TraceInput::Timed {
            prefix,
            repeat,
            period,
            through,
            ..
        } = trace
        {
            fsl_eval::temporal::evaluate_package_timed_for_use(
                request.evaluator.as_inner(),
                evaluator_clause,
                key,
                positions,
                match timed_timing(prefix, repeat, period.as_ref(), through.as_ref(), 0, ctx) {
                    Ok(timing) => timing,
                    Err(stop) => return early(carried_stop(ctx, stop)),
                },
                ctx,
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    package: context.package.package(),
                },
            )
        } else {
            fsl_eval::temporal::evaluate_package_positions_for_use(
                fsl_eval::temporal::PackagePositionsInput {
                    evaluator: request.evaluator.as_inner(),
                    clause: evaluator_clause,
                    key,
                    positions: fsl_eval::temporal::PackagePositions::Samples(&samples),
                    trace: shape,
                    ctx: &mut *ctx,
                },
                fsl_eval::temporal::PackageUseContext {
                    claim: &context.claim,
                    package: context.package.package(),
                },
            )
        }
    } else {
        if let TraceInput::Timed {
            prefix,
            repeat,
            period,
            through,
            ..
        } = trace
        {
            fsl_eval::temporal::evaluate_package_timed(
                request.evaluator.as_inner(),
                evaluator_clause,
                key,
                positions,
                match timed_timing(prefix, repeat, period.as_ref(), through.as_ref(), 0, ctx) {
                    Ok(timing) => timing,
                    Err(stop) => return early(carried_stop(ctx, stop)),
                },
                ctx,
            )
        } else {
            fsl_eval::temporal::evaluate_package_positions(
                request.evaluator.as_inner(),
                evaluator_clause,
                key,
                &samples,
                shape,
                ctx,
            )
        }
    };
    finish_sampled(&context, trace, observed, ctx, authenticated)
}

/// Present the one native finite package evaluation through the existing report map.
#[implements("FR-895-AC-67", "FR-895-AC-72", "FR-895-AC-73")]
fn evaluate_finite_sampled(
    request: &PackageSampledRequest<'_>,
    ctx: &mut EvalContext<'_>,
    authenticated: Option<super::AuthenticatedTemporalSelection>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    use fsl_replay_engine::package_finite_subject::{
        run_ordinary_package_finite_subject, PackageFiniteSubjectRefusal as Refusal,
        PackageFiniteSubjectRun,
    };
    let native = match run_ordinary_package_finite_subject(request, ctx) {
        Ok(native) => native,
        Err(error) => {
            let disposition = match error {
                Refusal::MissingName => ClauseDisposition::MissingName {
                    name: request.name.to_owned(),
                },
                Refusal::Trace(refusal) => ClauseDisposition::TraceRefused(refusal),
                Refusal::Admission(record) => {
                    ClauseDisposition::Admit(AdmissionFailure::Refused(Box::new(record)))
                }
                Refusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                Refusal::Selection(error) => return Err(error),
                Refusal::Stopped(stop) => {
                    ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(stop)))
                }
            };
            return Ok(disposition_report(disposition, ClauseRunUsage::default()));
        }
    };
    let PackageFiniteSubjectRun {
        context,
        observed,
        samples: _samples,
    } = native;
    finish_sampled(&context, request.trace, observed, ctx, authenticated)
}

/// Keep the original condition/refusal, counterexample and post-diagnostic usage order.
#[implements("FR-531-AC-76")]
fn finish_sampled(
    context: &PackageSubjectContext<'_, '_>,
    trace: &TraceInput,
    observed: fsl_eval::temporal::ObservedRun,
    ctx: &EvalContext<'_>,
    authenticated: Option<super::AuthenticatedTemporalSelection>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let clause = context.clause;
    let inactive = observed.inactive;
    let (disposition, refused_at) = match observed.stopped {
        Some(HoldsStop::Refused { at, evaluation }) => (
            context
                .refused(evaluation, ctx)
                .map(ClauseDisposition::Evaluate)?,
            Some(at.index()),
        ),
        Some(HoldsStop::RefusedUse {
            at,
            evaluation,
            slot,
        }) => (
            context
                .refused_at_slot(evaluation, &slot, ctx)
                .map(ClauseDisposition::Evaluate)?,
            Some(at.index()),
        ),
        Some(HoldsStop::UseAt { failure, slot }) => {
            return Err(context.use_failure_at_slot(failure, &slot))
        }
        Some(HoldsStop::Use(failure)) => return Err(context.use_failure(failure)),
        stopped => package_disposition(stopped, observed.result, inactive, ctx),
    };
    let (disposition, counterexample) =
        with_counterexample(clause, trace, disposition, observed.undefined);
    let usage = ClauseRunUsage::default();
    let mut finished = disposition_report(disposition, usage);
    finished.counterexample = counterexample.map(Into::into);
    finished.refused_at = refused_at;
    finished.authenticated_temporal_selection = authenticated;
    if let (Some(_), Some(Ok(Some(decisive)))) = (
        fsl_eval::temporal::observed_root_atom(clause),
        observed.decisive,
    ) {
        super::trace_subject::observed_root_decisive_at(
            context.key,
            decisive.atom,
            &mut finished,
            decisive.position.index(),
            ctx,
        );
    }
    Ok(finished)
}

/// A timed trace's stamps, its repeat (count and period) and its horizon.
type TimedTiming = (
    Vec<filament_exact::Rational>,
    Option<(u64, filament_exact::Rational)>,
    Option<filament_exact::Rational>,
);

/// The timing a timed package evaluation reads: each position's stamp, the
/// loop's entry and period, and the completeness boundary, copied under the
/// route's bounds with the stamp list reserved before it grows.
///
/// # Errors
///
/// The route's stop while a stamp is copied or the list is reserved.
fn timed_timing(
    prefix: &[fsl_replay_spine::spine::trace_input::TimedObservation],
    repeat: &[fsl_replay_spine::spine::trace_input::TimedObservation],
    period: Option<&filament_exact::Rational>,
    through: Option<&filament_exact::Rational>,
    from: usize,
    ctx: &EvalContext<'_>,
) -> Result<TimedTiming, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let fresh = prefix.get(from..).unwrap_or_default();
    let count = fresh.len().saturating_add(repeat.len());
    let mut stamps = Vec::new();
    reserve_items(&mut stamps, count)?;
    for position in fresh.iter().chain(repeat) {
        stamps.push(position.stamp.checked_copy(bounds, storage)?);
    }
    let period = match period {
        Some(period) => Some((
            u64::try_from(prefix.len()).unwrap_or(u64::MAX),
            period.checked_copy(bounds, storage)?,
        )),
        None => None,
    };
    let through = match through {
        Some(through) => Some(through.checked_copy(bounds, storage)?),
        None => None,
    };
    Ok((stamps, period, through))
}

/// FR-820: FR-330's report of the sampled clause `node` over a `Finite` trace
/// of `len` positions, from `observed`, the run a carried stream reached in
/// place of the batch evaluation, and `usage`, the work it charged. `trace`
/// builds the trace's positions, read only for a counterexample.
pub(crate) fn streamed_sample_report(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    observed: fsl_eval::temporal::ObservedRun<TemporalOutcomeView>,
    usage: ClauseRunUsage,
    ctx: &EvalContext<'_>,
    monitor: fsl_replay_engine::observed_counterexample::MonitorPrefix,
    trace: impl FnOnce() -> TraceInput,
) -> ClauseRunReport {
    let stopped = match (observed.stopped, &observed.result) {
        (Some(HoldsStop::Refused { .. } | HoldsStop::RefusedUse { .. }), Ok(_)) => None,
        (stopped, _) => stopped,
    };
    let inactive = observed.inactive;
    let (disposition, refused_at) = observed_view_disposition(
        stopped,
        observed.result,
        package.checker_record(),
        sources,
        ctx,
    );
    let disposition = if inactive {
        ClauseDisposition::Temporal(TemporalVerdict::Inactive)
    } else {
        disposition
    };
    let needs_positions = matches!(
        &disposition,
        ClauseDisposition::Temporal(
            TemporalVerdict::Violated { .. } | TemporalVerdict::Undefined { .. }
        )
    );
    let positions = if needs_positions {
        trace()
    } else {
        TraceInput::Finite(Vec::new())
    };
    let verdict = match &disposition {
        ClauseDisposition::Temporal(verdict) => Some(verdict),
        _ => None,
    };
    let (disposition, counterexample) =
        match fsl_replay_engine::observed_counterexample::with_monitor_counterexample(
            node.clause(),
            &positions,
            verdict,
            observed.undefined,
            monitor,
        ) {
            Ok(counterexample) => (disposition, counterexample),
            Err(fault) => (ClauseDisposition::EvaluateFault(fault), None),
        };
    ClauseRunReport {
        binding: None,
        basis: match &disposition {
            ClauseDisposition::Temporal(verdict) => verdict.basis(),
            _ => SettlementBasis::Unavailable,
        },
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        consequent_source_events: if disposition.truth().is_some() {
            ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
        } else {
            ConsequentSourceEvents::Unavailable
        },
        disposition,
        usage,
        ledger: None,
        finite_window: None,
        counterexample: counterexample.map(Into::into),
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at,
    }
}

/// FR-330 Outputs: a trace-subject violation, and an `Undefined` that is a
/// violation, carries its counterexample: the samples of `trace` are its
/// steps, as for the other sample routes.
pub(crate) fn with_subject_counterexample(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    trace: &TraceInput,
    report: &mut ClauseRunReport,
    first_undefined: Option<FirstUndefined>,
) {
    with_subject_counterexample_from(node, trace, report, first_undefined, Default::default());
}

pub(crate) fn with_subject_counterexample_from(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    trace: &TraceInput,
    report: &mut ClauseRunReport,
    first_undefined: Option<FirstUndefined>,
    monitor: fsl_replay_engine::observed_counterexample::MonitorPrefix,
) {
    let needs = match &report.disposition {
        ClauseDisposition::Temporal(TemporalVerdict::Violated { .. }) => true,
        ClauseDisposition::Temporal(TemporalVerdict::Undefined { cause, .. }) => {
            !matches!(cause, TemporalUndefinedCause::InsufficientData { .. })
        }
        ClauseDisposition::Temporal(TemporalVerdict::SharedWindowUndefined(_)) => true,
        _ => false,
    };
    if needs {
        let verdict = match &report.disposition {
            ClauseDisposition::Temporal(verdict) => Some(verdict),
            _ => None,
        };
        match fsl_replay_engine::observed_counterexample::with_monitor_counterexample(
            node.clause(),
            trace,
            verdict,
            first_undefined,
            monitor,
        ) {
            Ok(Some(built)) => report.counterexample = Some(built.into()),
            Ok(None) => {
                report.disposition = ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "temporal",
                        "violation-has-its-counterexample",
                    ),
                );
            }
            Err(fault) => report.disposition = ClauseDisposition::EvaluateFault(fault),
        }
    }
}

fn empty_trace_refusal(
    site: &impl TraceSite,
    trace: &TraceInput,
) -> Option<super::trace_refusal::TraceRefusal> {
    match trace {
        TraceInput::Lasso { repeat, .. } if repeat.is_empty() => Some(site.empty_loop()),
        TraceInput::Finite(positions)
        | TraceInput::Progressed {
            trace: positions, ..
        } if positions.is_empty() => Some(site.empty_trace(trace.kind())),
        TraceInput::Timed {
            period: Some(_),
            repeat,
            ..
        } if repeat.is_empty() => Some(site.empty_loop()),
        TraceInput::Timed {
            period: None,
            prefix,
            ..
        } if prefix.is_empty() => Some(site.empty_trace(trace.kind())),
        TraceInput::Timed { .. } => None,
        TraceInput::Finite(_)
        | TraceInput::Progressed { .. }
        | TraceInput::Timestamped { .. }
        | TraceInput::Lasso { .. }
        | TraceInput::Model { .. } => None,
    }
}

/// FR-330: run the temporal clause `name` over `trace`.
#[implements("FR-330-AC-18", "FR-194-AC-2", "FR-194-AC-3")]
/// The temporal clause of `package` declared as `name`.
fn temporal_clause_named<'p>(
    package: &'p fsl_package::CheckedPackage,
    name: &str,
) -> Option<&'p filament_checked::model::temporal::CheckedTemporalClauseNode> {
    package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
}

/// FR-330: run the temporal clause `name` over `trace` under the caller's
/// route context, shared with carried-state work.
#[implements(
    "FR-330-AC-18",
    "FR-194-AC-2",
    "FR-194-AC-3",
    "FR-820-AC-3",
    "FR-643-AC-12",
    "FR-350-AC-35"
)]
pub(super) fn run_temporal(
    run: &CompiledRun<'_>,
    request: &TemporalRun<'_>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    let mut report = admit_and_evaluate(run, request, ctx);
    // A trace admission that stopped is the clause's incomplete outcome
    // (FR-267-AC-43), as every other stop of the run is.
    let carried = match &report.disposition {
        ClauseDisposition::Admit(AdmissionFailure::Stopped(stop)) => {
            Some(carried_stop(ctx, stop.clone()))
        }
        ClauseDisposition::Admit(AdmissionFailure::Recorded(record)) => Some(
            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(Box::new(record.clone()))),
        ),
        _ => None,
    };
    if let Some(disposition) = carried {
        report.disposition = disposition;
    }
    report
}

fn admit_and_evaluate(
    run: &CompiledRun<'_>,
    request: &TemporalRun<'_>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    let TemporalRun {
        max_window_values,
        name,
        trace,
        over,
        ledger,
        authentication,
        valuation,
        tape,
        values,
        timestamped_view: supplied_view,
        model_activation,
    } = *request;
    let carried_admission = tape
        .and_then(|tape| tape.admission)
        .or_else(|| values.map(|readers| readers.admission));
    // A trace is evidence for that trace only: it settles no item and
    // derives no witness (FR-332).
    let report = |disposition: ClauseDisposition,
                  usage: ClauseRunUsage,
                  authenticated_temporal_selection| ClauseRunReport {
        binding: None,
        // FR-266's Temporal row.
        basis: match &disposition {
            ClauseDisposition::Temporal(verdict) => verdict.basis(),
            _ => SettlementBasis::Unavailable,
        },
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
        // A completed temporal verdict names no consequent events: it
        // refuses typed rather than reporting an empty list.
        consequent_source_events: if disposition.truth().is_some() {
            ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
        } else {
            ConsequentSourceEvents::Unavailable
        },
        disposition,
        usage,
        // A refused request returns the caller's ledger as it was; a refused
        // request that supplied none writes none (FSpec FR-352).
        ledger: ledger.cloned(),
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection,
        refused_at: None,
    };
    let early = |disposition| report(disposition, ClauseRunUsage::default(), None);

    let graph = run.package.checker_record();
    let Some(node) = temporal_clause_named(run.package, name) else {
        return early(ClauseDisposition::MissingName {
            name: name.to_owned(),
        });
    };
    let clause = node.clause();
    // FR-931: a valuation run with an empty finite trace asks for the
    // checked clause alone, and so does a lasso beside a profile that does
    // not read one: the lowering classifies the clause and refuses the trace
    // form after it (FR-931 "Cross-evaluation").
    if valuation
        && (matches!(trace, TraceInput::Finite(positions) if positions.is_empty())
            || (matches!(trace, TraceInput::Lasso { .. })
                && !super::trace_refusal::profile_reads(clause.profile()).contains(&trace.kind())))
    {
        return early(
            match super::TemporalValuation::from_node(node, graph, None, None, ctx) {
                Ok(valuation) => ClauseDisposition::TemporalValuation(Box::new(valuation)),
                Err(stop) => carried_stop(ctx, stop),
            },
        );
    }
    let site = ClauseSite {
        package: run.package,
        node,
    };
    let monitor_admission = tape
        .filter(|tape| tape.monitor_progress.is_some())
        .and_then(|tape| tape.admission)
        .or_else(|| {
            values
                .filter(|readers| readers.identities.is_some())
                .map(|readers| readers.admission)
        });
    let authenticated_temporal_selection =
        match authenticate_carried_trace(site, trace, authentication, monitor_admission, ctx) {
            Ok(selection) => selection,
            Err(disposition) => return early(*disposition),
        };
    // Validate intervals against the original listing before screening can
    // remove rows, and report the original listing position.
    if let Some(view) = supplied_view {
        let base = tape.map_or(0, |tape| tape.listing_base);
        for index in view.validated_prefix..view.len() {
            let Some(source_index) = view.source_index(index) else {
                return early(refused("invalid-value", BTreeMap::new()));
            };
            let Some(interval) =
                fsl_replay_spine::spine::trace_input::interval_at(&view.window.late, source_index)
            else {
                continue;
            };
            let Some(observation) = view.get(index) else {
                return early(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "temporal",
                        "timestamped-view-index-is-present",
                    ),
                ));
            };
            if !interval.admits(observation.stamp) {
                let position = base.saturating_add(u64::try_from(source_index).unwrap_or(u64::MAX));
                return early(refused(
                    "invalid-value",
                    BTreeMap::from([
                        ("member", "interval".to_owned()),
                        ("position", position.to_string()),
                    ]),
                ));
            }
        }
    }
    let carried_screened = if let Some(view) = supplied_view
        .filter(|view| view.window.late.cutoff.is_some() || !view.window.late.admit_late.is_empty())
    {
        match super::late_data::screen_view(view) {
            Ok(screened) => screened,
            Err(disposition) => return early(*disposition),
        }
    } else {
        None
    };
    let screened_view = supplied_view
        .zip(carried_screened.as_ref())
        .map(|(view, screened)| TimestampedReadView {
            source: view.source,
            progress: view.progress,
            validated_prefix: 0,
            window: view.window,
            source_indices: Some(&screened.kept),
            effective_arrivals: Some(&screened.arrivals),
        });
    let timestamped_view = screened_view.as_ref().or(supplied_view);
    let source_trace = trace;

    // FR-330-AC-18: past admission a record sample is its index. A carried
    // state names its samples by index already.
    let listed = source_trace;
    let renamed = (supplied_view.is_none()
        && tape.is_none()
        && over.is_none()
        && matches!(clause.over().1, ValueType::Composite(_)))
    .then(|| indexed_samples(trace))
    .transpose();
    let renamed = match renamed {
        Ok(renamed) => renamed.flatten(),
        Err(fault) => return early(ClauseDisposition::EvaluateFault(fault)),
    };
    let trace = renamed.as_ref().unwrap_or(listed);

    if let Some(view) = timestamped_view.map(|view| *view).or_else(|| match trace {
        TraceInput::Timestamped {
            observations,
            progress,
            window,
        } => Some(TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(observations.as_slice()),
            progress: *progress,
            validated_prefix: 0,
            window,
            source_indices: None,
            effective_arrivals: None,
        }),
        _ => None,
    }) {
        // FR-645 keeps the empty timestamped trace refusal at admission.
        if view.is_empty() {
            return early(refused("invalid-value", BTreeMap::new()));
        }
        let base = tape.map_or(0, |tape| tape.listing_base);
        if view.window.missing_valuations.iter().any(|missing| {
            missing
                .position
                .checked_sub(base)
                .and_then(|offset| usize::try_from(offset).ok())
                .is_none_or(|position| position >= view.source.len())
                || usize::try_from(missing.atom).ok().is_none_or(|atom| {
                    !matches!(
                        clause.formula().nodes().get(atom),
                        Some(FormulaNode::Holds | FormulaNode::Aggregate)
                    )
                })
        }) {
            return early(refused("invalid-value", BTreeMap::new()));
        }
    }
    // FR-501 "Late-data cutoff": the evaluator reads the on-time
    // observations only.
    let owned_screened = if supplied_view.is_some() {
        None
    } else {
        match trace {
            TraceInput::Timestamped {
                observations,
                progress,
                window,
            } => match super::late_data::screen(observations, *progress, window) {
                Ok(screened) => screened,
                Err(refusal) => return early(*refusal),
            },
            _ => None,
        }
    };
    let screened = carried_screened.as_ref().or(owned_screened.as_ref());
    let trace = screened
        .and_then(|screened| screened.trace.as_ref())
        .unwrap_or(trace);
    let input = TemporalInput {
        trace,
        timestamped: timestamped_view,
    };

    // A ledger retains progress; a trace that asserts none has nothing to
    // retain (FR-502 Behavior).
    if ledger.is_some() && !input.carries_progress() {
        return early(ClauseDisposition::TraceRefused(Box::new(
            site.ledger_without_progress(),
        )));
    }
    // FR-330: a model-arm behaviour is re-executed, not read as snapshots.
    if matches!(trace, TraceInput::Model { .. }) {
        let model = super::model_trace::run_model(run, node, trace, over, ctx, model_activation);
        let mut finished = report(
            model.disposition,
            model.usage,
            authenticated_temporal_selection,
        );
        finished.decisive = model.decisive;
        finished.counterexample = model
            .counterexample
            .map(Box::new)
            .map(fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Model);
        return finished;
    }
    let Some(shape) = input.shape() else {
        return early(refused("invalid-value", BTreeMap::new()));
    };

    // FR-645: a trace with no position, or a lasso with no loop position, has
    // no observation to evaluate over.
    let empty = if timestamped_view.is_some() && input.listed() != 0 {
        None
    } else {
        empty_trace_refusal(&site, trace)
    };
    let empty_observed_prefix = empty.is_some()
        && fsl_eval::temporal::observed_root_atom(clause).is_some()
        && matches!(trace, TraceInput::Progressed { progress, .. } if progress.scope == ProgressClosure::Open);
    if let Some(refusal) = empty.filter(|_| !empty_observed_prefix) {
        return early(ClauseDisposition::TraceRefused(Box::new(refusal)));
    }

    // FR-504 "Consistency": an assertion the trace contradicts is refused at
    // admit before any snapshot is read, and is never shortened.
    // FR-820: the positions this run admitted into its trace and its ledger.
    let mut trace_positions = 0usize;
    let mut ledger_positions = 0usize;
    // `Some(None)`: a carried state's trace, held in its admission.
    let progressed = match trace {
        TraceInput::Progressed {
            trace: documents,
            progress,
            lower_boundary,
            ..
        } => {
            let assertion = fsl_eval::temporal::SampleProgress {
                watermark: progress.watermark,
                completeness: progress.completeness,
                scope: progress.scope,
                execution: progress.execution,
                lower_boundary: match lower_boundary {
                    ProgressLowerBoundary::AuthoritativeOrigin => {
                        fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin
                    }
                    ProgressLowerBoundary::HistoryCutoff => {
                        fsl_eval::temporal::LowerBoundary::HistoryCutoff
                    }
                },
            };
            let evaluator_clause = clause;
            let facts = if tape.is_some_and(|tape| tape.open_aggregates) {
                fsl_eval::temporal::evidence::ClauseFacts::of_checked_letters(
                    evaluator_clause,
                    ctx.bounds(),
                    ctx.builder(),
                )
            } else {
                fsl_eval::temporal::evidence::ClauseFacts::of_checked(
                    evaluator_clause,
                    ctx.bounds(),
                    ctx.builder(),
                )
            };
            let facts = match facts {
                Ok(facts) => facts,
                Err(stop) => return early(carried_stop(ctx, stop)),
            };
            // FR-820: a carried state's trace admits only the positions added
            // since its last run.
            let admission = carried_admission;
            let base = tape.map_or(0, |tape| {
                usize::try_from(tape.listing_base).unwrap_or(usize::MAX)
            });
            let origin = tape.map_or(0, |tape| tape.origin_stamp);
            let mut carried = admission.map(std::cell::RefCell::borrow_mut);
            let admitted_trace = match carried.as_deref_mut() {
                _ if empty_observed_prefix => Ok(Ok(Some(
                    TimestampedTrace::empty_observed_prefix(&facts, assertion),
                ))),
                Some(carried) => {
                    let (held, count) = carried.continue_trace(
                        base,
                        documents.len(),
                        |held, observed| {
                            observed.checked_sub(1).is_none_or(|last| {
                                held.position_at(last).map(|p| p.observation.as_str())
                                    == last
                                        .checked_sub(base)
                                        .and_then(|index| documents.get(index))
                                        .map(observation_identity)
                                        .as_deref()
                            })
                        },
                        || TimestampedTrace::open_progressed(&facts).resume_suffix(base, origin),
                    );
                    trace_positions = count;
                    let from = documents.len().saturating_sub(count);
                    let identities = documents
                        .get(from..)
                        .unwrap_or(&[])
                        .iter()
                        .map(observation_identity)
                        .collect();
                    held.extend_progressed(&facts, identities, assertion, ctx)
                        .map(|extended| extended.map(|()| None))
                }
                None => {
                    trace_positions = documents.len();
                    let identities = documents.iter().map(observation_identity).collect();
                    TimestampedTrace::admit_progressed(&facts, identities, assertion, ctx)
                        .map(|admitted| admitted.map(Some))
                }
            };
            drop(carried);
            match admitted_trace {
                Ok(Ok(admitted)) => Some(admitted),
                Ok(Err(inconsistent)) => {
                    let member = match inconsistent {
                        ProgressedRefusal::WatermarkBelowLastPosition => "watermark",
                        ProgressedRefusal::CompletenessBelowLastPosition => "completeness",
                        ProgressedRefusal::NotSampleProfile { .. } => "profile",
                        ProgressedRefusal::Incomplete(incomplete) => {
                            return early(ClauseDisposition::Temporal(
                                TemporalVerdict::Incomplete(incomplete),
                            ));
                        }
                    };
                    return early(refused(
                        "invalid-value",
                        BTreeMap::from([("member", member.to_owned())]),
                    ));
                }
                Err(refusal) => {
                    return early(ClauseDisposition::TemporalRefusal(trace_refusal(refusal)));
                }
            }
        }
        TraceInput::Finite(_)
        | TraceInput::Timed { .. }
        | TraceInput::Timestamped { .. }
        | TraceInput::Lasso { .. }
        | TraceInput::Model { .. } => None,
    };

    let mut admitted = AdmissionUsage::default();
    let mut environments: Vec<ObjectEnvironment> = Vec::new();
    let mut samples: Vec<Value> = Vec::new();
    let named = fsl_semantics::source::named_populations(node);

    // FR-641: a clause over a declared record trace subject reads record
    // samples, a clause over a model object reads snapshots.
    let (_, over_type) = clause.over();
    let sampled = over.is_none();
    let fits = if sampled {
        matches!(over_type, ValueType::Composite(_))
    } else {
        matches!(over_type, ValueType::Reference(_))
    };
    if !fits {
        return early(refused(
            "invalid-value",
            BTreeMap::from([(
                "member",
                (if sampled { "trace" } else { "over" }).to_owned(),
            )]),
        ));
    }
    // FR-501 "Late-data cutoff": the samples are the evaluated positions',
    // in their canonical order, so an excluded late observation is not one.
    let sampled_trace = screened
        .and_then(|screened| screened.trace.as_ref())
        .unwrap_or(listed);
    let sampled_count = timestamped_view.map_or_else(
        || sampled_trace.documents().count(),
        TimestampedReadView::len,
    );
    if let (true, ValueType::Composite(record), None) = (sampled, over_type, tape) {
        if let Err(stop) = reserve_items(&mut samples, sampled_count) {
            return early(carried_stop(ctx, stop));
        }
        let mut listed_documents = sampled_trace.documents();
        for index in 0..sampled_count {
            let identity = match timestamped_view {
                Some(view) => view.get(index).map(|observation| observation.identity),
                None => match screened {
                    Some(screened) => match listed {
                        TraceInput::Timestamped { observations, .. } => screened
                            .kept
                            .get(index)
                            .and_then(|position| observations.get(*position))
                            .map(|observation| observation.document.identity.as_str()),
                        _ => None,
                    },
                    None => listed_documents
                        .next()
                        .map(|document| document.identity.as_str()),
                },
            };
            let Some(identity) = identity else {
                return early(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "temporal",
                        "timestamped-view-index-is-present",
                    ),
                ));
            };
            match fsl_semantics::model::observation::admit_record_sample(
                graph.scope().types(),
                record,
                identity.as_bytes(),
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(sample) => samples.push(sample),
                Err(fsl_semantics::model::observation::RecordFailure::Stopped(stop)) => {
                    return early(carried_stop(ctx, stop));
                }
                Err(fsl_semantics::model::observation::RecordFailure::Record(record)) => {
                    let mut record = record;
                    record.fields.insert("position", index.to_string());
                    return report(
                        ClauseDisposition::Admit(AdmissionFailure::Refused(Box::new(record))),
                        ClauseRunUsage::default(),
                        authenticated_temporal_selection.clone(),
                    );
                }
            }
        }
    }
    // FR-820: a carried snapshot state admitted each snapshot once; the
    // first that failed is the report, as the batch admission's.
    if let Some(snapshot) = tape.and_then(|tape| tape.snapshot) {
        if let Some(failure) = snapshot.failure {
            let mut report = report(
                ClauseDisposition::Admit(failure.clone()),
                ClauseRunUsage::default(),
                authenticated_temporal_selection.clone(),
            );
            report.refused_at = snapshot.failure_at;
            return report;
        }
    }
    let carried_snapshots = tape.is_some_and(|tape| tape.snapshot.is_some());
    let mut admitted_over = None;
    let admitting = !sampled && !carried_snapshots;
    for (position, document) in trace
        .documents()
        .take(if admitting { usize::MAX } else { 0 })
        .enumerate()
    {
        match admit_trace_snapshot(
            graph.model_inputs(),
            graph.scope().types(),
            run.packages,
            run.model_limits,
            run.provisions.snapshots,
            document,
            run.observation_limits,
            &named,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((environment, usage)) => {
                admitted.document_bytes =
                    admitted.document_bytes.saturating_add(usage.document_bytes);
                admitted.objects = admitted.objects.saturating_add(usage.objects);
                admitted.values = admitted.values.saturating_add(usage.values);
                if let Some(over) = over {
                    if position == 0 {
                        admitted_over =
                            Some(resolve_over(run, over_type, over, Some(&environment), ctx));
                    } else if matches!(admitted_over.as_ref(), Some(Ok(_))) {
                        if let Some(failure) = complete_population_over_failure(
                            run,
                            over_type,
                            over,
                            &environment,
                            ctx,
                        ) {
                            let mut report = report(
                                ClauseDisposition::Admit(failure),
                                ClauseRunUsage {
                                    admission_consumed: admitted,
                                    ..ClauseRunUsage::default()
                                },
                                authenticated_temporal_selection.clone(),
                            );
                            report.refused_at = Some(u64::try_from(position).unwrap_or(u64::MAX));
                            return report;
                        }
                    }
                }
                environments.push(environment);
            }
            Err(failure) => {
                let mut report = report(
                    ClauseDisposition::Admit(failure),
                    ClauseRunUsage {
                        admission_consumed: admitted,
                        ..ClauseRunUsage::default()
                    },
                    authenticated_temporal_selection.clone(),
                );
                report.refused_at = Some(u64::try_from(position).unwrap_or(u64::MAX));
                return report;
            }
        }
    }

    // From here on admission has run: every report keeps what it consumed.
    let late = |disposition| {
        report(
            disposition,
            ClauseRunUsage {
                admission_consumed: admitted,
                ..ClauseRunUsage::default()
            },
            authenticated_temporal_selection.clone(),
        )
    };

    if let (Some(over), Some(Err(miss))) = (over, admitted_over.as_ref()) {
        return late(miss.disposition(over));
    }

    // `over` resolves in the observation at position 0 (FR-330 Inputs).
    let resolved_over;
    let observing = match (over, tape) {
        (None, Some(tape)) => ObservedPositions::Tape {
            tape: tape.view.unwrap_or(tape.tape),
            captures: tape.captures,
        },
        (None, None) => ObservedPositions::Samples(&samples),
        (
            Some(over),
            Some(TapeInput {
                snapshot: Some(snapshot),
                ..
            }),
        ) => match snapshot.over {
            Ok(reference) => ObservedPositions::ObjectTape {
                tape: snapshot.tape,
                over: reference,
                from: 0,
            },
            Err(miss) => return late(miss.disposition(over)),
        },
        (Some(over), _) => {
            resolved_over = match resolve_over(run, over_type, over, environments.first(), ctx) {
                Ok(reference) => reference,
                Err(miss) => return late(miss.disposition(over)),
            };
            ObservedPositions::Objects {
                environments: &environments,
                over: &resolved_over,
            }
        }
    };
    // The snapshot positions a counterexample and a decisive record read; a
    // record sample has neither.
    let objects = match observing {
        ObservedPositions::Objects { environments, over } => Some((environments, over)),
        ObservedPositions::Samples(_)
        | ObservedPositions::Tape { .. }
        | ObservedPositions::ObjectTape { .. } => None,
    };
    let snapshot = tape.and_then(|tape| tape.snapshot);

    if let Some(readers) = values {
        if let Some(finite) = readers.finite {
            if let Some(stopped) = finite.borrow_mut().evaluate(
                run,
                node,
                observing,
                (shape, readers.base, readers.closing),
                ctx,
            ) {
                return late(
                    observed_disposition(stopped.stopped, stopped.result, graph, run.sources, ctx)
                        .0,
                );
            }
            if readers.settled || readers.closing {
                return late(ClauseDisposition::Temporal(TemporalVerdict::Pending));
            }
        }
    }

    if let TraceInput::Timed {
        prefix,
        repeat,
        period,
        through,
        ..
    } = trace
    {
        // A finite trace is valued from the stamps the state carries: only the
        // stamps after them are copied.
        let mut carried = tape
            .and_then(|tape| tape.timed)
            .or_else(|| values.map(|readers| readers.timed))
            .filter(|_| repeat.is_empty() && period.is_none())
            .map(std::cell::RefCell::borrow_mut);
        let base = tape.map_or(0, |tape| tape.listing_base);
        let listed_base = usize::try_from(base).unwrap_or(usize::MAX);
        if let Some(carry) = carried.as_deref_mut() {
            if carry.stamp_count() > listed_base.saturating_add(prefix.len()) {
                carry.reset();
            }
        }
        let held = carried
            .as_deref()
            .map_or(0, fsl_eval::temporal::TimedCarry::stamp_count);
        let from = match held.checked_sub(listed_base) {
            Some(from) => from,
            None => {
                return late(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "temporal.timed",
                        "timed-carry-follows-the-retained-prefix",
                    ),
                ))
            }
        };
        let (stamps, loop_start, through) =
            match timed_timing(prefix, repeat, period.as_ref(), through.as_ref(), from, ctx) {
                Ok(timing) => timing,
                Err(stop) => return late(carried_stop(ctx, stop)),
            };
        let timed = fsl_eval::temporal::evaluate_observed_timed(
            run.package,
            node,
            observing,
            stamps,
            loop_start,
            through,
            ctx,
            carried.as_deref_mut(),
        );
        drop(carried);
        let (disposition, refused_at) =
            observed_disposition(timed.stopped, timed.result, graph, run.sources, ctx);
        let disposition = if timed.inactive {
            ClauseDisposition::Temporal(TemporalVerdict::Inactive)
        } else {
            disposition
        };
        let (disposition, counterexample) = with_evidence_window(
            node.clause(),
            trace,
            tape,
            disposition,
            timed.undefined,
            timestamped_view,
        );
        let usage = ClauseRunUsage::from_admission(admitted);
        let mut finished = report(disposition, usage, authenticated_temporal_selection.clone());
        finished.counterexample = counterexample.map(Into::into);
        finished.refused_at = refused_at;
        return finished;
    }

    // FR-757 "Cross-evaluation": a valuation run reads every atom and
    // activation of the admitted closed finite trace or lasso through the one
    // clause evaluator, in place of the verdict. A lasso under a fairness set
    // has no verdict to compare with (FR-329 settles `MissingFairnessPremise`
    // on a supplied trace), so it takes the verdict route below.
    let fair_lasso = matches!(shape, TemporalTrace::Lasso { .. })
        && clause.profile() == TemporalProfile::InfiniteTrace
        && !clause.fairness().is_empty();
    if valuation && !fair_lasso {
        return match fsl_eval::temporal::observed_valuation(
            run.package,
            node,
            observing,
            shape,
            ctx,
        ) {
            Ok(positions) => late(
                match super::TemporalValuation::from_node(
                    node,
                    graph,
                    Some(positions.into()),
                    None,
                    ctx,
                ) {
                    Ok(valuation) => ClauseDisposition::TemporalValuation(Box::new(valuation)),
                    Err(stop) => carried_stop(ctx, stop),
                },
            ),
            Err(fsl_eval::temporal::ValuationStop::Use(failure)) => {
                late(ClauseDisposition::UseSource {
                    failure,
                    slot: None,
                })
            }
            Err(fsl_eval::temporal::ValuationStop::UseAt { failure, slot }) => {
                late(ClauseDisposition::UseSource {
                    failure,
                    slot: Some(slot),
                })
            }
            Err(fsl_eval::temporal::ValuationStop::Letter(
                fsl_eval::temporal::LetterStop::FamilyIncomplete(cause),
            )) => late(ClauseDisposition::Temporal(
                TemporalVerdict::FamilyIncomplete(Box::new(*cause)),
            )),
            Err(fsl_eval::temporal::ValuationStop::Letter(
                fsl_eval::temporal::LetterStop::Incomplete(record),
            )) => late(ClauseDisposition::Temporal(TemporalVerdict::Incomplete(
                record,
            ))),
            Err(fsl_eval::temporal::ValuationStop::Refused(
                refusal @ TemporalRefusal::PopulationRefused { at, .. },
            )) => {
                let mut report = report(
                    ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
                    ClauseRunUsage::from_admission(admitted),
                    authenticated_temporal_selection.clone(),
                );
                report.refused_at = Some(at.index());
                report
            }
            Err(
                fsl_eval::temporal::ValuationStop::Letter(_)
                | fsl_eval::temporal::ValuationStop::Refused(_),
            ) => late(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "valuation-reads-every-atom-and-activation",
                ),
            )),
        };
    }

    // FR-330-AC-17: a closed finite trace of samples under the event-position
    // profile is the trace-subject route's, which also reads window
    // aggregates.
    if sampled
        && matches!(trace, TraceInput::Finite(_))
        && clause.profile() == TemporalProfile::EventPositionFalseExtension
    {
        let mut first_undefined = None;
        let mut delegated = super::trace_subject::run_subject_observing(
            run,
            name,
            over_type,
            super::trace_subject::SubjectInput::Finite(match tape {
                Some(tape) => super::trace_subject::SubjectSamples::Tape {
                    tape: tape.tape,
                    values: tape.values,
                    captures: tape.captures,
                    len: u64::try_from(tape.tape.len()).unwrap_or(u64::MAX),
                },
                None => super::trace_subject::SubjectSamples::Values(&samples),
            }),
            max_window_values,
            &mut first_undefined,
            ctx,
        );
        // A violation, and an `Undefined` that is a violation, carries its
        // counterexample (FR-330 Outputs): the samples are its steps, as for
        // the other sample routes.
        with_subject_counterexample(node, trace, &mut delegated, first_undefined);
        return delegated;
    }

    // FR-352: a run over a trace that asserts progress returns its ledger,
    // the one it was given or a fresh one.
    let fresh = ProgressLedger::new();
    let mut accepted_ledger = None;
    // A fresh ledger needs the package's source identity to bind to; a run
    // with no sources has none, and its atom naming then refuses with
    // `SourceNotSupplied`, so the fresh admission is skipped.
    let fresh_ledger = input.carries_progress() && !run.sources.is_empty();
    if let Some(ledger) = ledger.or_else(|| fresh_ledger.then_some(&fresh)) {
        // A trace whose positions have no stamp in `u64` lists no progress.
        if !input.carries_progress() || u64::try_from(input.listed()).is_err() {
            return early(refused("invalid-value", BTreeMap::new()));
        }
        let Some(package_identity) = run.sources.first().map(|source| source.identity().clone())
        else {
            return late(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal-progress",
                    "missing-package-source-identity",
                ),
            ));
        };
        let binding = LedgerBinding {
            package: package_identity.identity.clone(),
            clause: node.identity().clone(),
            occurrence: node.claim().ordinal(),
            clock: clause.clock().to_owned(),
            profile: clause.profile().identity().to_owned(),
        };
        accepted_ledger = match carried_admission {
            Some(admission) => match admit_carried_progress(
                ledger,
                &binding,
                trace,
                &mut admission.borrow_mut(),
                run.progress_capacity,
                tape.and_then(|tape| tape.monitor_progress)
                    .or_else(|| values.and_then(|readers| readers.identities)),
                tape.map_or(0, |tape| {
                    usize::try_from(tape.listing_base).unwrap_or(usize::MAX)
                }),
                timestamped_view,
            ) {
                Ok((updated, count)) => {
                    ledger_positions = count;
                    Some(updated)
                }
                Err(disposition) => return late(disposition),
            },
            None => {
                let (assertion, positions) = match input.progress() {
                    Ok(Some(progress)) => progress,
                    Ok(None) => return early(refused("invalid-value", BTreeMap::new())),
                    Err(requested) => return late(native_allocation_disposition(requested)),
                };
                ledger_positions = positions.len();
                match admit_progress(
                    ledger,
                    &binding,
                    assertion,
                    &positions,
                    run.progress_capacity,
                ) {
                    Ok(updated) => Some(updated),
                    Err(disposition) => return late(*disposition),
                }
            }
        };
    }

    if let Some(owned) = progressed {
        let held = carried_admission.map(std::cell::RefCell::borrow);
        let Some(window_trace) = owned
            .as_ref()
            .or_else(|| held.as_ref().and_then(|held| held.trace.as_ref()))
        else {
            return late(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "carried-progressed-trace-is-held",
                ),
            ));
        };
        let silent_from = u64::try_from(window_trace.observed()).ok();
        let window = run_window(
            run,
            node,
            window_trace,
            (&[], silent_from, max_window_values),
            observing,
            tape.and_then(|tape| tape.window)
                .or_else(|| values.map(|readers| readers.window)),
            ctx,
        );
        drop(held);
        // A violation carries its counterexample (FR-330 Outputs) over record
        // samples as over snapshots: the samples are its steps.
        let (disposition, counterexample) = with_evidence_window(
            node.clause(),
            trace,
            tape,
            window.disposition,
            window.undefined,
            timestamped_view,
        );
        // FR-504: a progressed trace's violation reads its decisive atom
        // through the finite-trace evaluator, over the supplied trace. A
        // record sample has none.
        let violated = matches!(
            disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Violated { .. })
        );
        let (disposition, counterexample, decisive) = match objects {
            Some((environments, reference)) => {
                let mut captures = Vec::new();
                let seeking = violated.then(|| {
                    let mut observed = evaluate_observed_decisive(
                        run.package,
                        node,
                        environments,
                        shape,
                        reference,
                        silent_from,
                        ctx,
                    );
                    captures = std::mem::take(&mut observed.captures);
                    progressed_search(observed)
                });
                with_decisive(
                    &DecisiveRun {
                        run,
                        node,
                        trace,
                        environments,
                        over: reference,
                        silent_from,
                        captures: &captures,
                    },
                    seeking,
                    disposition,
                    counterexample,
                    ctx,
                )
            }
            None => match (snapshot, &disposition) {
                (Some(snapshot), ClauseDisposition::Temporal(TemporalVerdict::Violated { at })) => {
                    let len = match shape {
                        TemporalTrace::Finite { len } => len,
                        TemporalTrace::Lasso { prefix, loop_len } => {
                            prefix.saturating_add(loop_len)
                        }
                    };
                    let seeking =
                        (snapshot.descend)(*at, len, silent_from, ctx).map(progressed_search);
                    with_decisive_by(
                        seeking,
                        disposition,
                        counterexample,
                        |atom, ctx| (snapshot.record)(run, atom, ctx),
                        ctx,
                    )
                }
                _ => (disposition, counterexample, None),
            },
        };
        let accepted = !matches!(
            disposition.category(),
            filament_semantic_value::catalog::Category::Refusal
                | filament_semantic_value::catalog::Category::InternalFailure
        );
        let mut usage = ClauseRunUsage::from_admission(admitted);
        usage.temporal_visits = window.visits;
        usage.trace_positions = u64::try_from(trace_positions).unwrap_or(u64::MAX);
        usage.ledger_positions = u64::try_from(ledger_positions).unwrap_or(u64::MAX);
        let mut finished = report(disposition, usage, authenticated_temporal_selection.clone());
        finished.finite_window = window.report;
        finished.refused_at = window.refused_at;
        finished.counterexample = counterexample.map(Into::into);
        finished.decisive = decisive;
        if violated && fsl_eval::temporal::observed_root_atom(clause).is_some() {
            if let Some(FiniteWindowReportView::Owned(window)) = &finished.finite_window {
                if let Some(at) = window.support.first().map(|entry| entry.position) {
                    super::trace_subject::observed_root_decisive(node, &mut finished, at, ctx);
                }
            }
        }
        if accepted {
            finished.ledger = accepted_ledger.or_else(|| ledger.cloned());
        }
        return finished;
    }
    let timestamped_read = timestamped_view.map(|view| *view).or_else(|| match trace {
        TraceInput::Timestamped {
            observations,
            progress,
            window,
        } => Some(TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(observations.as_slice()),
            progress: *progress,
            validated_prefix: 0,
            window,
            source_indices: None,
            effective_arrivals: None,
        }),
        _ => None,
    });
    if let Some(view) = timestamped_read {
        let window = run_finite_window(
            run,
            node,
            (&view, screened),
            observing,
            (
                tape.and_then(|tape| tape.window)
                    .or_else(|| values.map(|readers| readers.window)),
                carried_admission,
                max_window_values,
            ),
            tape.map_or((0, 0), |tape| {
                (
                    usize::try_from(tape.listing_base).unwrap_or(usize::MAX),
                    tape.origin_stamp,
                )
            }),
            &mut trace_positions,
            ctx,
        );
        // A violation carries its counterexample (FR-330 Outputs) over record
        // samples as over snapshots: the samples are its steps.
        let (disposition, counterexample) = with_evidence_window(
            node.clause(),
            trace,
            tape,
            window.disposition,
            window.undefined,
            timestamped_view,
        );
        let accepted = !matches!(
            disposition.category(),
            filament_semantic_value::catalog::Category::Refusal
                | filament_semantic_value::catalog::Category::InternalFailure
        );
        let mut usage = ClauseRunUsage::from_admission(admitted);
        usage.temporal_visits = window.visits;
        usage.trace_positions = u64::try_from(trace_positions).unwrap_or(u64::MAX);
        usage.ledger_positions = u64::try_from(ledger_positions).unwrap_or(u64::MAX);
        // FR-330: a `Timestamped` run carries no `decisive`; FR-501's
        // decision support is its record.
        let mut finished = report(disposition, usage, authenticated_temporal_selection.clone());
        finished.finite_window = window.report;
        finished.refused_at = window.refused_at;
        finished.counterexample = counterexample.map(Into::into);
        if accepted {
            finished.ledger = accepted_ledger.or_else(|| ledger.cloned());
        }
        return finished;
    }
    let observed = match observing {
        ObservedPositions::Objects { environments, over } => {
            evaluate_observed_decisive(run.package, node, environments, shape, over, None, ctx)
        }
        positions @ (ObservedPositions::Samples(_)
        | ObservedPositions::Tape { .. }
        | ObservedPositions::ObjectTape { .. }) => {
            fsl_eval::temporal::evaluate_positions(run.package, node, positions, shape, None, ctx)
        }
    };
    let inactive = observed.inactive;
    let (disposition, refused_at) = observed_disposition(
        observed.stopped,
        observed.result,
        run.package.checker_record(),
        run.sources,
        ctx,
    );
    let disposition = if inactive {
        ClauseDisposition::Temporal(TemporalVerdict::Inactive)
    } else {
        disposition
    };
    let (disposition, counterexample, decisive) = match objects {
        Some((environments, reference)) => {
            let (disposition, counterexample) =
                with_counterexample(node.clause(), trace, disposition, observed.undefined);
            with_decisive(
                &DecisiveRun {
                    run,
                    node,
                    trace,
                    environments,
                    over: reference,
                    silent_from: None,
                    captures: &observed.captures,
                },
                observed.decisive,
                disposition,
                counterexample,
                ctx,
            )
        }
        None => {
            let (disposition, counterexample) =
                with_counterexample(node.clause(), trace, disposition, observed.undefined);
            (disposition, counterexample, None)
        }
    };
    let accepted = !matches!(
        disposition.category(),
        filament_semantic_value::catalog::Category::Refusal
            | filament_semantic_value::catalog::Category::InternalFailure
    );
    let mut usage = ClauseRunUsage::from_admission(admitted);
    usage.ledger_positions = u64::try_from(ledger_positions).unwrap_or(u64::MAX);
    let mut report = report(disposition, usage, authenticated_temporal_selection);
    report.counterexample = counterexample.map(Into::into);
    report.decisive = decisive;
    report.refused_at = refused_at;
    if accepted {
        report.ledger = accepted_ledger.or_else(|| ledger.cloned());
    }
    report
}

/// The disposition of an observed run that `stopped` at a condition or
/// returned `result`, and the position of the refused condition it stopped
/// at. A condition's refusal is reported as FR-109 reports a state clause's
/// (`convert_outcome`); a failed call as `check_clause` does.
pub(super) fn observed_disposition(
    stopped: Option<HoldsStop>,
    result: Result<fsl_eval::temporal::TemporalOutcome, TemporalRefusal>,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    ctx: &EvalContext<'_>,
) -> (ClauseDisposition, Option<u64>) {
    observed_result_disposition(stopped, result, graph, sources, ctx, verdict)
}

#[implements("FR-100-AC-8")]
fn observed_view_disposition(
    stopped: Option<HoldsStop>,
    result: Result<TemporalOutcomeView, TemporalRefusal>,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    ctx: &EvalContext<'_>,
) -> (ClauseDisposition, Option<u64>) {
    observed_result_disposition(stopped, result, graph, sources, ctx, verdict_view)
}

#[implements("FR-100-AC-8")]
fn observed_result_disposition<O>(
    stopped: Option<HoldsStop>,
    result: Result<O, TemporalRefusal>,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    ctx: &EvalContext<'_>,
    outcome: impl FnOnce(O) -> TemporalVerdict,
) -> (ClauseDisposition, Option<u64>) {
    match (stopped, result) {
        (_, Err(refusal @ TemporalRefusal::PopulationRefused { at, .. })) => (
            ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
            Some(at.index()),
        ),
        (Some(HoldsStop::Refused { at, evaluation }), _) => (
            refused_disposition(evaluation, graph, sources, ctx),
            Some(at.index()),
        ),
        (Some(HoldsStop::Failed(failure)), _) => (
            refusal_disposition(*convert_call_failure(failure, ctx.route())),
            None,
        ),
        (
            Some(HoldsStop::RefusedUse {
                at,
                evaluation,
                slot,
            }),
            _,
        ) => (
            ClauseDisposition::ConsumingSlot {
                original: Box::new(refused_disposition(evaluation, graph, sources, ctx)),
                slot,
            },
            Some(at.index()),
        ),
        (Some(HoldsStop::FailedUse { failure, slot }), _) => (
            ClauseDisposition::ConsumingSlot {
                original: Box::new(refusal_disposition(*convert_call_failure(
                    failure,
                    ctx.route(),
                ))),
                slot,
            },
            None,
        ),
        (Some(HoldsStop::Use(failure)), _) => (
            ClauseDisposition::UseSource {
                failure,
                slot: None,
            },
            None,
        ),
        (Some(HoldsStop::UseAt { failure, slot }), _) => (
            ClauseDisposition::UseSource {
                failure,
                slot: Some(slot),
            },
            None,
        ),
        (None, Ok(result)) => (ClauseDisposition::Temporal(outcome(result)), None),
        (None, Err(TemporalRefusal::Fault(fault))) => {
            (ClauseDisposition::EvaluateFault(fault), None)
        }
        (None, Err(refusal)) => (
            ClauseDisposition::TemporalRefusal(trace_refusal(refusal)),
            None,
        ),
    }
}

/// The disposition of a refused `holds` condition's S6a `evaluation`, as
/// FR-109 reports the same result of a state clause (`convert_outcome`):
/// FR-100's `refused` outcome with the record, or, for the kernel
/// `CheckedInvariant`, the internal failure FR-100 maps it to.
pub(super) fn refused_disposition(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    sources: &[Source],
    ctx: &EvalContext<'_>,
) -> ClauseDisposition {
    match convert_outcome(evaluation, graph, sources, ctx.route()) {
        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
        Err(refusal) => refusal_disposition(*refusal),
    }
}

/// FR-501: evaluate the finite-window clause `node` over the admitted
/// `environments`, one per observation in canonical order, and report its
/// verdict with its basis, decision support, premises and result identity.
#[implements("FR-194-AC-3")]
fn run_finite_window(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    (input, screened): (
        &TimestampedReadView<'_>,
        Option<&super::late_data::Screened>,
    ),
    observing: ObservedPositions<'_>,
    (carried, admission, max_window_values): (
        Option<&std::cell::RefCell<fsl_eval::temporal::CarriedWindow>>,
        Option<&std::cell::RefCell<CarriedAdmission>>,
        u64,
    ),
    listing: (usize, u64),
    trace_positions: &mut usize,
    ctx: &mut EvalContext<'_>,
) -> WindowRun {
    let classes = atom_classes(node);
    let result: Result<WindowRun, std::convert::Infallible> = run_finite_window_core(
        (node.clause(), node.identity()),
        (input, screened),
        &classes,
        admission,
        listing,
        trace_positions,
        ctx,
        |trace, absent, ctx| {
            Ok(run_window(
                run,
                node,
                trace,
                (absent, None, max_window_values),
                observing,
                carried,
                ctx,
            ))
        },
    );
    match result {
        Ok(window) => window,
        Err(never) => match never {},
    }
}

/// Shared canonical trace admission and late-data reporting for both routes.
fn run_finite_window_core<E>(
    (clause, key): (
        &filament_checked::model::temporal::CheckedTemporalClause,
        &filament_exact::NodeKey,
    ),
    (input, screened): (
        &TimestampedReadView<'_>,
        Option<&super::late_data::Screened>,
    ),
    classes: &[usize],
    admission: Option<&std::cell::RefCell<CarriedAdmission>>,
    (base, origin): (usize, u64),
    trace_positions: &mut usize,
    ctx: &mut EvalContext<'_>,
    evaluate: impl FnOnce(
        &TimestampedTrace,
        &[(u64, u64)],
        &mut EvalContext<'_>,
    ) -> Result<WindowRun, E>,
) -> Result<WindowRun, E> {
    use fsl_eval::temporal::{
        LowerBoundary, TimestampedObservation as WindowObservation, Watermark, WindowClock,
        WindowProgress,
    };
    let fault = |invariant: &'static str| {
        Ok(WindowRun::stopped(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
        )))
    };
    let clock = WindowClock {
        name: clause.clock().to_owned(),
        profile: clause.profile().identity().to_string(),
        unit: clause.clock().to_owned(),
        cover: match input.window.cover.unwrap_or(TimestampedCover::Exact) {
            TimestampedCover::Exact => fsl_eval::temporal::ClockCover::Exact,
            TimestampedCover::Counter { uncertainty } => {
                fsl_eval::temporal::ClockCover::Counter { uncertainty }
            }
            TimestampedCover::Bounded { uncertainty } => {
                fsl_eval::temporal::ClockCover::Bounded { uncertainty }
            }
        },
    };
    let window_observation = |position: TimestampedObservationRef<'_>| WindowObservation {
        stamp: position.stamp,
        order_key: position
            .order_key
            .map(|order| fsl_eval::temporal::OrderKey {
                authority: order.authority.clone(),
                key: order.key,
            }),
        observation: observation_identity_labels(position.authority, position.identity),
    };
    let progress = WindowProgress {
        watermark: Watermark::Inclusive(input.progress.watermark),
        completeness: input.progress.completeness,
        scope: input.progress.scope,
        execution: input.progress.execution,
        lower_boundary: if input.window.authoritative_origin {
            LowerBoundary::AuthoritativeOrigin
        } else {
            LowerBoundary::HistoryCutoff
        },
    };
    // FR-522 "Result identity": the checked clause identity, the package
    // identity and the declaration, both of which its node key spells.
    let clause_identity =
        match fsl_foundation::node_wire::node_key_to_text(key, ctx.bounds(), ctx.builder())
            .and_then(|text| owned_text(text.as_str()))
        {
            Ok(text) => text,
            Err(stop) => return Ok(WindowRun::stopped(carried_stop(ctx, stop))),
        };
    // FR-820: a carried state lists its positions in canonical order, each
    // stamped after the ones before (FR-643 "Order"), and supplies the absent
    // valuations of its positions; its trace admits only the positions added since its last
    // run.
    // Interval stamps and a late-data cutoff take the whole-trace
    // evaluation: a carried state supplies neither.
    // Nodes whose `holds` conditions read the same in the unit are one atom
    // and share one valuation at a position.
    let same_atom = |valuations: Vec<(u64, u64)>| -> Vec<(u64, u64)> {
        valuations
            .iter()
            .flat_map(|(position, atom)| {
                let class = usize::try_from(*atom)
                    .ok()
                    .and_then(|atom| classes.get(atom).copied());
                classes
                    .iter()
                    .enumerate()
                    .filter(move |(_, candidate)| Some(**candidate) == class)
                    .filter_map(|(index, _)| Some((*position, u64::try_from(index).ok()?)))
                    .collect::<Vec<_>>()
            })
            .collect()
    };
    let plain = screened.is_none()
        && input.window.late.intervals.iter().all(Option::is_none)
        && input.window.late.arrivals.iter().all(Option::is_none);
    if let (Some(admission), true) = (admission, plain) {
        let mut held = admission.borrow_mut();
        let (trace, count) = held.continue_trace(
            base,
            input.len(),
            |held, observed| {
                observed.checked_sub(1).is_none_or(|last| {
                    match (
                        held.position_at(last),
                        last.checked_sub(base).and_then(|index| input.get(index)),
                    ) {
                        (Some(held), Some(listed)) => *held == window_observation(listed),
                        _ => false,
                    }
                })
            },
            || {
                TimestampedTrace::open(clause_identity.clone(), clock.clone(), progress)
                    .resume_suffix(base, origin)
            },
        );
        *trace_positions = count;
        let from = input.len().saturating_sub(count);
        trace.extend(
            (from..input.len())
                .filter_map(|index| input.get(index))
                .map(window_observation)
                .collect(),
            progress,
        );
        drop(held);
        let held = admission.borrow();
        let Some(trace) = held.trace.as_ref() else {
            return fault("carried-timestamped-trace-is-held");
        };
        // A carried state's positions are canonical, so its `missing` entries
        // name them directly (FR-194).
        let absent = same_atom(
            input
                .window
                .missing_valuations
                .iter()
                .map(|missing| (missing.position, missing.atom))
                .collect(),
        );
        return evaluate(trace, &absent, ctx);
    }
    *trace_positions = input.len();
    let ordered = ordered_timestamped_read_positions(input);
    let late = &input.window.late;
    let trace = match TimestampedTrace::admit_uncertain(
        clause_identity,
        clock,
        ordered
            .iter()
            .map(|(index, position)| {
                (
                    window_observation(position),
                    fsl_replay_spine::spine::trace_input::interval_at(late, index),
                )
            })
            .collect(),
        progress,
    ) {
        Ok(trace) => trace,
        Err(_) => return fault("finite-window-trace-admits"),
    };
    // FR-966 "Identity": each read observation's arrival watermark, in
    // canonical order, and the late-data cutoff and classification.
    let mut lateness = screened.map_or_else(Default::default, |screened| screened.lateness.clone());
    lateness.arrivals = ordered
        .iter()
        .map(|(index, _)| input.arrival_for_source_index(index))
        .collect();
    let trace = trace.with_lateness(lateness);
    // The valuation lists name positions by listing index; the evaluator reads
    // canonical positions.
    let canonical = |valuations: &[TimestampedMissingValuation]| -> Vec<(u64, u64)> {
        valuations
            .iter()
            .filter_map(|valuation| {
                let listed = usize::try_from(valuation.position).ok()?;
                let position = ordered.iter().position(|(index, _)| index == listed)?;
                Some((u64::try_from(position).ok()?, valuation.atom))
            })
            .collect()
    };
    let absent = same_atom(canonical(&input.window.missing_valuations));
    let mut window = evaluate(&trace, &absent, ctx)?;
    if let (Some(screened), Some(report)) = (screened, window.report.as_mut()) {
        let facts = match fsl_eval::temporal::evidence::ClauseFacts::of_checked(
            clause,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok(facts) => facts,
            Err(stop) => return Ok(WindowRun::stopped(carried_stop(ctx, stop))),
        };
        let reach = match fsl_eval::temporal::window_reach(&facts) {
            Ok(reach) => reach,
            Err(_) => return fault("finite-window-reach-fits"),
        };
        let stamps: Vec<u64> = trace
            .positions()
            .iter()
            .map(|position| position.stamp)
            .collect();
        *report.late_mut() = screened.late.as_ref().map(|entries| {
            entries
                .iter()
                .map(|entry| LateEntry {
                    anchors: super::late_data::anchors(
                        &clause.activation(),
                        &stamps,
                        reach,
                        entry.stamp,
                    ),
                    ..entry.clone()
                })
                .collect()
        });
        report.admitted_late_mut().clone_from(&screened.admitted);
        report
            .unmatched_admissions_mut()
            .clone_from(&screened.unmatched);
    }
    Ok(window)
}

/// FR-501, FR-504: evaluate `clause` over the admitted `trace` and report its
/// verdict with its basis, decision support, premises and result identity.
/// `valuations` are the `(position, atom)` valuations absent from the
/// observations and the first silent sample.
#[implements("FR-194-AC-3")]
fn run_window(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    trace: &fsl_eval::temporal::TimestampedTrace,
    (absent, silent_from, max_window_values): (&[(u64, u64)], Option<u64>, u64),
    observing: ObservedPositions<'_>,
    carried: Option<&std::cell::RefCell<fsl_eval::temporal::CarriedWindow>>,
    ctx: &mut EvalContext<'_>,
) -> WindowRun {
    let classes = atom_classes(node);
    let valuations = fsl_eval::temporal::WindowValuations {
        max_window_values,
        absent,
        classes: &classes,
        silent_from,
    };
    let observed = match carried {
        Some(carried) => {
            carried
                .borrow_mut()
                .evaluate(run.package, node, observing, trace, valuations, ctx)
        }
        None => fsl_eval::temporal::evaluate_positions_finite_window(
            run.package,
            node,
            observing,
            trace,
            valuations,
            ctx,
        ),
    };
    let undefined = observed.undefined;
    match (observed.stopped, observed.result) {
        (_, Err(refusal @ TemporalRefusal::PopulationRefused { at, .. })) => WindowRun {
            refused_at: Some(at.index()),
            ..WindowRun::stopped(ClauseDisposition::TemporalRefusal(trace_refusal(refusal)))
        },
        (Some(HoldsStop::Refused { at, evaluation }), _) => WindowRun {
            refused_at: Some(at.index()),
            ..WindowRun::stopped(refused_disposition(
                evaluation,
                run.package.checker_record(),
                run.sources,
                ctx,
            ))
        },
        (Some(HoldsStop::Failed(failure)), _) => WindowRun::stopped(refusal_disposition(
            *convert_call_failure(failure, ctx.route()),
        )),
        (
            Some(HoldsStop::RefusedUse {
                at,
                evaluation,
                slot,
            }),
            _,
        ) => WindowRun {
            refused_at: Some(at.index()),
            ..WindowRun::stopped(ClauseDisposition::ConsumingSlot {
                original: Box::new(refused_disposition(
                    evaluation,
                    run.package.checker_record(),
                    run.sources,
                    ctx,
                )),
                slot,
            })
        },
        (Some(HoldsStop::FailedUse { failure, slot }), _) => {
            WindowRun::stopped(ClauseDisposition::ConsumingSlot {
                original: Box::new(refusal_disposition(*convert_call_failure(
                    failure,
                    ctx.route(),
                ))),
                slot,
            })
        }
        (Some(HoldsStop::Use(failure)), _) => WindowRun::stopped(ClauseDisposition::UseSource {
            failure,
            slot: None,
        }),
        (Some(HoldsStop::UseAt { failure, slot }), _) => {
            WindowRun::stopped(ClauseDisposition::UseSource {
                failure,
                slot: Some(slot),
            })
        }
        (None, Ok(evaluation)) => {
            let evaluation = match evaluation {
                fsl_eval::temporal::WindowEvaluationView::Owned(evaluation) => *evaluation,
                fsl_eval::temporal::WindowEvaluationView::Shared(evaluation) => {
                    return shared_window_run(run, node, evaluation, undefined, ctx);
                }
            };
            let regions = std::cell::RefCell::new(BTreeMap::new());
            let named_region = std::cell::RefCell::new(None);
            let names = |atom: filament_checked::model::temporal::FormulaNodeId| {
                let rendered = source_render::atom_name(run.package, run.sources, node, atom)?;
                regions.borrow_mut().insert(atom, rendered.region.clone());
                *named_region.borrow_mut() = Some(rendered.region);
                Ok::<_, Box<RunRefusal>>(rendered.name)
            };
            let fsl_eval::temporal::WindowEvaluation {
                verdict,
                basis,
                support,
                premises,
                identity,
                visits,
                undefined_atom,
            } = evaluation;
            let verdict =
                match window_verdict(verdict, &names, guard_location(node), undefined_atom) {
                    Ok(Some(verdict)) => verdict,
                    Ok(None) => {
                        return WindowRun::stopped(ClauseDisposition::EvaluateFault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "temporal",
                                "named-window-evaluation-retains-its-attribution",
                            ),
                        ));
                    }
                    Err(refusal) => return WindowRun::stopped(refusal_disposition(*refusal)),
                };
            let mut report =
                match finite_window_report(run, node, (basis, support, premises, identity), ctx) {
                    Ok(report) => report,
                    Err(refusal) => return WindowRun::stopped(refusal_disposition(*refusal)),
                };
            report.atom_regions.extend(regions.into_inner());
            report.named_atom_region = named_region.into_inner();
            WindowRun {
                disposition: ClauseDisposition::Temporal(verdict),
                visits,
                report: Some(FiniteWindowReportView::Owned(report)),
                undefined,
                refused_at: None,
            }
        }
        (None, Err(TemporalRefusal::Fault(internal))) => {
            WindowRun::stopped(ClauseDisposition::EvaluateFault(internal))
        }
        (None, Err(refusal)) => {
            WindowRun::stopped(ClauseDisposition::TemporalRefusal(trace_refusal(refusal)))
        }
    }
}

#[implements("FR-100-AC-8")]
fn shared_window_run(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    evaluation: std::sync::Arc<fsl_eval::temporal::WindowEvaluation>,
    undefined: Option<FirstUndefined>,
    ctx: &EvalContext<'_>,
) -> WindowRun {
    let regions = std::cell::RefCell::new(BTreeMap::new());
    let named_region = std::cell::RefCell::new(None);
    let names = |atom: filament_checked::model::temporal::FormulaNodeId| {
        let rendered = source_render::atom_name(run.package, run.sources, node, atom)?;
        regions.borrow_mut().insert(atom, rendered.region.clone());
        *named_region.borrow_mut() = Some(rendered.region);
        Ok::<_, Box<RunRefusal>>(rendered.name)
    };
    let verdict = match shared_window_verdict(&evaluation, &names, guard_location(node)) {
        Ok(Some(verdict)) => verdict,
        Ok(None) => {
            return WindowRun::stopped(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "named-window-evaluation-retains-its-attribution",
                ),
            ));
        }
        Err(refusal) => return WindowRun::stopped(refusal_disposition(*refusal)),
    };
    let key = match evidence_key(run, node, ctx) {
        Ok(key) => key,
        Err(refusal) => return WindowRun::stopped(refusal_disposition(*refusal)),
    };
    let named_atom_region = named_region.into_inner();
    let mut atom_names = BTreeMap::new();
    let mut atom_regions = regions.into_inner();
    for (_, atom_index) in
        SharedWindowEvaluation::from_arc(std::sync::Arc::clone(&evaluation)).support_positions()
    {
        let atom = filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom_index);
        if atom_names.contains_key(&atom) {
            continue;
        }
        let rendered = match source_render::atom_name(run.package, run.sources, node, atom) {
            Ok(rendered) => rendered,
            Err(refusal) => return WindowRun::stopped(refusal_disposition(*refusal)),
        };
        atom_names.insert(atom, rendered.name);
        atom_regions.insert(atom, rendered.region);
    }
    WindowRun {
        disposition: ClauseDisposition::Temporal(verdict),
        visits: evaluation.visits,
        report: Some(FiniteWindowReportView::Shared(SharedFiniteWindowReport {
            evaluation: SharedWindowEvaluation::from_arc(evaluation),
            atom_names,
            atom_regions,
            named_atom_region,
            late: None,
            admitted_late: Vec::new(),
            unmatched_admissions: Vec::new(),
            correction: None,
            key,
        })),
        undefined,
        refused_at: None,
    }
}

/// The disposition a spine refusal stands for: an internal failure for a
/// fault, an `admit`-stage argument refusal for any other.
fn refusal_disposition(refusal: RunRefusal) -> ClauseDisposition {
    match refusal {
        RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
        other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
    }
}

/// What a finite-window or progressed run returns.
struct WindowRun {
    /// The run's disposition.
    disposition: ClauseDisposition,
    /// The `temporal.visit` charges made.
    visits: u64,
    /// FR-501's result report, for a verdict.
    report: Option<FiniteWindowReportView>,
    /// The first undefined reading.
    undefined: Option<FirstUndefined>,
    /// The position of the refused condition the run stopped at.
    refused_at: Option<u64>,
}

impl WindowRun {
    /// A run that stopped with `disposition` before any verdict.
    fn stopped(disposition: ClauseDisposition) -> Self {
        Self {
            disposition,
            visits: 0,
            report: None,
            undefined: None,
            refused_at: None,
        }
    }
}

/// The decisive search of a progressed violation's finite-trace run. A run
/// that stopped before it reached its own violation is that stop, never a
/// violation without a record.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn progressed_search(observed: fsl_eval::temporal::ObservedRun) -> DecisiveSearch {
    if let Some(search) = observed.decisive {
        return search;
    }
    Err(match observed.result {
        Ok(TemporalOutcome::Incomplete(incomplete)) => DecisiveStop::Incomplete(incomplete),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => DecisiveStop::FamilyIncomplete(cause),
        Err(TemporalRefusal::NativeConstruction(outcome)) => {
            DecisiveStop::NativeConstruction(outcome)
        }
        Err(TemporalRefusal::Encoding(error)) => DecisiveStop::Encoding(error),
        Err(TemporalRefusal::Fault(fault)) => DecisiveStop::Fault(fault),
        _ => DecisiveStop::Fault(filament_semantic_value::catalog::InternalFault::new(
            "temporal-progress",
            "decisive-run-reaches-the-violation",
        )),
    })
}

/// What the decisive record of a violation is read from.
struct DecisiveRun<'a> {
    run: &'a CompiledRun<'a>,
    node: &'a filament_checked::model::temporal::CheckedTemporalClauseNode,
    trace: &'a TraceInput,
    environments: &'a [ObjectEnvironment],
    over: &'a filament_exact::ObjectReference,
    /// The first silent sample of a progressed trace: it has no observation.
    silent_from: Option<u64>,
    /// The captures the violating activation fixed (FR-860).
    captures: &'a [filament_exact::Value],
}

/// FR-330 Outputs, FR-283 `decisive`: the report of a temporal violation with
/// its decisive information. `search` is the evaluator's descent to the
/// decisive atom (FR-330 "The decisive atom"), found on the run's own
/// evaluator and meter; `None` for a run that did not seek one.
///
/// FR-107's evaluator, its witness channel kept, evaluates the atom over the
/// observation at `decisive.position` on the run's meter and gives the
/// quantifier that decided it, its element, index and value path, or, when no
/// quantifier decides it, the atom's value `false` at the empty path at the
/// observation's root. No decisive record when the clause has no decisive
/// atom. A descent or an atom evaluation that stops is not passed over: the
/// run reports the stop as its own disposition.
fn with_decisive(
    source: &DecisiveRun<'_>,
    search: Option<DecisiveSearch>,
    disposition: ClauseDisposition,
    counterexample: Option<
        fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
    >,
    ctx: &mut EvalContext<'_>,
) -> (
    ClauseDisposition,
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
    Option<fsl_replay_base::result::TemporalDecisive>,
) {
    with_decisive_by(
        search,
        disposition,
        counterexample,
        |atom, ctx| decisive_record(source, atom, ctx),
        ctx,
    )
}

/// [`with_decisive`] reading the decisive record of the atom the search
/// found through `record` (FR-820: a carried snapshot state reads it from the
/// snapshot it holds).
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(crate) fn with_decisive_by<C>(
    search: Option<DecisiveSearch>,
    disposition: ClauseDisposition,
    counterexample: Option<C>,
    record: impl FnOnce(
        DecisiveAtom,
        &mut EvalContext<'_>,
    ) -> Result<
        Option<fsl_replay_base::result::TemporalDecisive>,
        Box<ClauseDisposition>,
    >,
    ctx: &mut EvalContext<'_>,
) -> (
    ClauseDisposition,
    Option<C>,
    Option<fsl_replay_base::result::TemporalDecisive>,
) {
    let stopped = |disposition| (disposition, None, None);
    let atom = match search {
        None | Some(Ok(None)) => return (disposition, counterexample, None),
        Some(Ok(Some(atom))) => atom,
        Some(Err(DecisiveStop::NativeConstruction(outcome))) => {
            return stopped(ClauseDisposition::TemporalRefusal(
                TemporalTraceRefusal::NativeConstruction(NativeConstructionFailure::from_outcome(
                    *outcome,
                )),
            ))
        }
        Some(Err(DecisiveStop::Incomplete(incomplete))) => {
            return stopped(ClauseDisposition::Temporal(TemporalVerdict::Incomplete(
                incomplete,
            )));
        }
        Some(Err(DecisiveStop::FamilyIncomplete(cause))) => {
            return stopped(ClauseDisposition::Temporal(
                TemporalVerdict::FamilyIncomplete(Box::new(*cause)),
            ));
        }
        Some(Err(DecisiveStop::Encoding(error))) => {
            return stopped(ClauseDisposition::TemporalRefusal(trace_refusal(
                TemporalRefusal::Encoding(error),
            )));
        }
        Some(Err(DecisiveStop::Fault(fault))) => {
            return stopped(ClauseDisposition::EvaluateFault(fault));
        }
    };
    match record(atom, ctx) {
        Ok(decisive) => (disposition, counterexample, decisive),
        Err(failure) => stopped(*failure),
    }
}

/// The decisive record of `atom`, read over the observation at its position.
fn decisive_record(
    source: &DecisiveRun<'_>,
    atom: DecisiveAtom,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>> {
    let DecisiveRun {
        run,
        node,
        trace,
        environments,
        over,
        silent_from,
        captures,
    } = *source;
    let fault = |invariant: &'static str| {
        Box::new(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
        ))
    };
    let position = atom.position.index();
    // A silent sample and an aggregate atom have no `holds` observation.
    if silent_from.is_some_and(|first| position >= first)
        || !matches!(
            node.clause().formula().nodes().get(atom.atom.index()),
            Some(FormulaNode::Holds)
        )
    {
        return Ok(None);
    }
    let slot = usize::try_from(position)
        .ok()
        .and_then(|at| observation_slot(trace, at))
        .ok_or_else(|| fault("decisive-position-has-an-observation"))?;
    let document = trace
        .documents()
        .nth(slot)
        .ok_or_else(|| fault("decisive-position-has-a-document"))?;
    let objects = environments
        .get(slot)
        .ok_or_else(|| fault("decisive-position-has-an-environment"))?;
    decisive_over(
        run,
        node,
        atom,
        over,
        captures,
        objects,
        filament_semantic_value::value_path::ObservationIdentity {
            authority: document.authority.clone(),
            identity: document.identity.clone(),
        },
        ctx,
    )
}

/// The decisive record of `atom`, evaluated over `objects`, the observation
/// `observation` names, with the clause's `over` parameter bound to `over`.
#[deny(clippy::wildcard_enum_match_arm)]
#[allow(clippy::too_many_arguments)]
pub(super) fn decisive_over(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    atom: DecisiveAtom,
    over: &filament_exact::ObjectReference,
    captures: &[filament_exact::Value],
    objects: &ObjectEnvironment,
    observation: filament_semantic_value::value_path::ObservationIdentity,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>> {
    use filament_eval::FamilyOutcome;
    use filament_exact::{Outcome, Value};
    let fault = |invariant: &'static str| {
        Box::new(ClauseDisposition::EvaluateFault(
            filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
        ))
    };
    let position = atom.position.index();
    let source_atom = atom.atom;
    let named = fsl_eval::value::HoldsAtom::of_source(node, atom.atom)
        .ok_or_else(|| fault("decisive-atom-is-a-formula-use"))?;
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        node.identity().clone(),
        node.claim().clone(),
    );
    let mut evaluation = fsl_eval::value::evaluate_holds_traced_at_claim(
        run.package,
        &named,
        fsl_eval::value::HoldsBinders { over, captures },
        objects,
        observation,
        ctx,
        &claim,
    )
    .map_err(|failure| {
        let refusal = *convert_call_failure(failure, ctx.route());
        Box::new(if let RunRefusal::Fault(internal) = refusal {
            ClauseDisposition::EvaluateFault(internal)
        } else {
            ClauseDisposition::ArgumentRefusal(Box::new(refusal))
        })
    })?;
    match &evaluation.evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {}
        // The evaluator's stop is carried with its own record of where it
        // stopped; a cancellation stays the run's cancellation.
        FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
            return Err(Box::new(match stop {
                Stop::Cancelled { cause } => {
                    ClauseDisposition::Temporal(TemporalVerdict::Cancelled(*cause))
                }
                stop @ (Stop::ValueLimit { .. } | Stop::Semantic(_) | Stop::Physical(_)) => {
                    match ctx.portable_stop_of(&evaluation.evaluation) {
                        Some(record) => {
                            ClauseDisposition::Temporal(TemporalVerdict::Incomplete(record))
                        }
                        None => carried_stop(ctx, stop.clone()),
                    }
                }
            }));
        }
        FamilyOutcome::Evaluated(_) | FamilyOutcome::FamilyEvaluated(_) => {
            return Err(fault("decisive-atom-reads-false-again"));
        }
    }
    let (condition, _) = node
        .conditions()
        .get(&source_atom.index())
        .map(|(body, slots)| (body.root(), *slots))
        .ok_or_else(|| fault("decisive-atom-has-a-condition"))?;
    // The run owns the evaluation, so the deciding report and the root path
    // move out of it rather than being copied.
    let at = fsl_replay_engine::model_check::derivation::decisive_stop_at(condition, &evaluation)
        .map_err(|internal| Box::new(ClauseDisposition::EvaluateFault(internal)))?;
    let decisive = match at.and_then(|at| evaluation.take_stop(at)) {
        Some(report) => fsl_replay_base::result::TemporalDecisive::from_stop(report),
        None => fsl_replay_base::result::TemporalDecisive::undecided(
            evaluation
                .take_receiver_path()
                .ok_or_else(|| fault("decisive-atom-has-a-root-path"))?,
        ),
    };
    Ok(Some(decisive.at_position(position)))
}

/// The trace slot holding the observation at position `at`: a lasso's
/// position past its prefix wraps into its loop.
pub(super) fn observation_slot(trace: &TraceInput, at: usize) -> Option<usize> {
    match trace {
        TraceInput::Lasso { prefix, repeat } if at >= prefix.len() => {
            let offset = (at - prefix.len()).checked_rem(repeat.len())?;
            Some(prefix.len() + offset)
        }
        TraceInput::Timed { prefix, repeat, .. } if at >= prefix.len() && !repeat.is_empty() => {
            let offset = (at - prefix.len()).checked_rem(repeat.len())?;
            Some(prefix.len() + offset)
        }
        TraceInput::Timed { .. } => Some(at),
        TraceInput::Lasso { .. }
        | TraceInput::Finite(_)
        | TraceInput::Progressed { .. }
        | TraceInput::Timestamped { .. }
        | TraceInput::Model { .. } => Some(at),
    }
}

/// Retain the original native temporal counterexample gate in the report.
fn with_counterexample(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    disposition: ClauseDisposition,
    undefined: Option<FirstUndefined>,
) -> (
    ClauseDisposition,
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
) {
    with_counterexample_from(clause, trace, disposition, undefined, Default::default())
}

fn with_counterexample_from(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    disposition: ClauseDisposition,
    undefined: Option<FirstUndefined>,
    monitor: fsl_replay_engine::observed_counterexample::MonitorPrefix,
) -> (
    ClauseDisposition,
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
) {
    let verdict = match &disposition {
        ClauseDisposition::Temporal(verdict) => Some(verdict),
        _ => None,
    };
    match fsl_replay_engine::observed_counterexample::with_monitor_counterexample(
        clause, trace, verdict, undefined, monitor,
    ) {
        Ok(counterexample) => (disposition, counterexample),
        Err(fault) => (ClauseDisposition::EvaluateFault(fault), None),
    }
}

#[implements("FSpec-FR-364-AC-30")]
fn with_evidence_window(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    trace: &TraceInput,
    tape: Option<TapeInput<'_>>,
    disposition: ClauseDisposition,
    undefined: Option<FirstUndefined>,
    timestamped_view: Option<&TimestampedReadView<'_>>,
) -> (
    ClauseDisposition,
    Option<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>,
) {
    let needs_counterexample = matches!(
        disposition,
        ClauseDisposition::Temporal(
            TemporalVerdict::Violated { .. }
                | TemporalVerdict::Undefined { .. }
                | TemporalVerdict::SharedWindowUndefined(_)
        )
    );
    if !needs_counterexample {
        return (disposition, None);
    }
    let tape = tape.filter(|tape| tape.evidence_base > 0);
    if let Some(view) = timestamped_view {
        let monitor = tape.map_or_else(Default::default, |tape| {
            let first = tape.evidence_base;
            let skip =
                usize::try_from(first.saturating_sub(tape.listing_base)).unwrap_or(usize::MAX);
            let undefined_document = undefined
                .as_ref()
                .filter(|reading| reading.position.index() < first)
                .and_then(|reading| {
                    let offset =
                        usize::try_from(reading.position.index().checked_sub(tape.listing_base)?)
                            .ok()?;
                    let row = view.get(offset)?;
                    Some(DocumentRef {
                        authority: row.authority.to_owned(),
                        identity: row.identity.to_owned(),
                    })
                });
            fsl_replay_engine::observed_counterexample::MonitorPrefix {
                first,
                skip: Some(skip),
                undefined_document,
            }
        });
        return match fsl_replay_engine::observed_counterexample::
            with_timestamped_monitor_counterexample(
                clause,
                view,
                match &disposition {
                    ClauseDisposition::Temporal(verdict) => Some(verdict),
                    _ => None,
                },
                undefined,
                monitor,
            ) {
            Ok(counterexample) => (disposition, counterexample),
            Err(fault) => (ClauseDisposition::EvaluateFault(fault), None),
        };
    }
    let Some(tape) = tape else {
        return with_counterexample(clause, trace, disposition, undefined);
    };
    let first = tape.evidence_base;
    let skip = usize::try_from(first.saturating_sub(tape.listing_base)).unwrap_or(usize::MAX);
    let undefined_document = undefined
        .as_ref()
        .filter(|reading| reading.position.index() < first)
        .and_then(|reading| {
            let offset =
                usize::try_from(reading.position.index().checked_sub(tape.listing_base)?).ok()?;
            trace.documents().nth(offset).cloned()
        });
    let monitor = fsl_replay_engine::observed_counterexample::MonitorPrefix {
        first,
        skip: Some(skip),
        undefined_document,
    };
    with_counterexample_from(clause, trace, disposition, undefined, monitor)
}

/// Each formula node's atom class: the index of the first `holds` node whose
/// condition reads the same in the unit, or the node's own index.
fn atom_classes(node: &filament_checked::model::temporal::CheckedTemporalClauseNode) -> Vec<usize> {
    let nodes = node.clause().formula().nodes();
    (0..nodes.len())
        .map(|index| {
            if !matches!(nodes.get(index), Some(FormulaNode::Holds)) {
                return index;
            }
            let key = node.formula_nodes().get(index);
            key.and_then(|key| {
                (0..index).find(|earlier| node.formula_nodes().get(*earlier) == Some(key))
            })
            .unwrap_or(index)
        })
        .collect()
}

/// The source the clause `node` is declared in, as its declaration's region
/// names it.
pub(super) fn clause_source_ref(
    package: &fsl_package::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> Option<fsl_foundation::source::provenance::RawSourceRef> {
    let graph = package.checker_record();
    let location = graph
        .checked()
        .occurrences()
        .resolve(&node.identity().clone(), node.claim())?;
    Some(graph.region(location)?.source().clone())
}

/// The checked location of the clause's activation guard.
fn guard_location(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> Option<filament_semantic_value::location::ExpressionLocation> {
    node.guard()
        .map(|(guard, _)| guard.root().location().clone())
}

/// The spine's own form of the evaluator's result report (FR-100-AC-8).
fn finite_window_report(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    parts: (
        fsl_eval::temporal::Basis,
        Vec<fsl_eval::temporal::SupportPair>,
        fsl_eval::temporal::Premises,
        fsl_eval::temporal::ResultIdentity,
    ),
    ctx: &EvalContext<'_>,
) -> Result<FiniteWindowReport, Box<RunRefusal>> {
    let regions = std::cell::RefCell::new(BTreeMap::new());
    let mut report = finite_window_report_named(parts, evidence_key(run, node, ctx)?, &|atom| {
        let rendered = source_render::atom_name(run.package, run.sources, node, atom)?;
        regions.borrow_mut().insert(atom, rendered.region);
        Ok::<_, Box<RunRefusal>>(rendered.name)
    })?;
    report.atom_regions = regions.into_inner();
    Ok(report)
}

fn finite_window_report_named<E>(
    (basis, support, premises, identity): (
        fsl_eval::temporal::Basis,
        Vec<fsl_eval::temporal::SupportPair>,
        fsl_eval::temporal::Premises,
        fsl_eval::temporal::ResultIdentity,
    ),
    key: fsl_replay_spine::spine::evidence_ledger::EvidenceKey,
    names: &dyn Fn(filament_checked::model::temporal::FormulaNodeId) -> Result<String, E>,
) -> Result<FiniteWindowReport, E> {
    use fsl_eval::temporal::{Assessment, Basis, ClockCover, LowerBoundary};
    Ok(FiniteWindowReport {
        atom_regions: BTreeMap::new(),
        named_atom_region: None,
        basis: match basis {
            Basis::ClosedScope => SettlementBasis::ClosedScope,
            Basis::DecisiveWitness => SettlementBasis::DecisiveWitness,
            Basis::DecisiveCounterexample => SettlementBasis::DecisiveCounterexample,
            Basis::Unsettled => SettlementBasis::Unsettled,
            Basis::Unavailable => SettlementBasis::Unavailable,
        },
        support: support
            .iter()
            .map(|pair| {
                Ok(FiniteWindowSupport {
                    position: pair.position.index(),
                    atom: names(pair.atom)?,
                })
            })
            .collect::<Result<_, E>>()?,
        premises: FiniteWindowPremises {
            scope: premises.scope,
            execution: premises.execution,
            assessment: match premises.assessment {
                Assessment::Completed => FiniteWindowAssessment::Completed,
                Assessment::Failed => FiniteWindowAssessment::Failed,
            },
            completeness: premises.completeness,
            watermark: premises.watermark,
            authoritative_origin: premises.lower_boundary == LowerBoundary::AuthoritativeOrigin,
            cover: match premises.cover {
                ClockCover::Exact => TimestampedCover::Exact,
                ClockCover::Counter { uncertainty } => TimestampedCover::Counter { uncertainty },
                ClockCover::Bounded { uncertainty } => TimestampedCover::Bounded { uncertainty },
            },
            unit: premises.unit,
        },
        identity: identity.0,
        late: None,
        admitted_late: Vec::new(),
        unmatched_admissions: Vec::new(),
        correction: None,
        key,
    })
}

/// FR-975: the obligation instance of the clause `node` in a run: the
/// package, the declaration node key's canonical text and the selected
/// occurrence, with no trigger (a run request carries no trigger delivery).
fn evidence_key(
    run: &CompiledRun<'_>,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    ctx: &EvalContext<'_>,
) -> Result<fsl_replay_spine::spine::evidence_ledger::EvidenceKey, Box<RunRefusal>> {
    let clause =
        fsl_foundation::node_wire::node_key_to_text(node.identity(), ctx.bounds(), ctx.builder())
            .and_then(|text| owned_text(text.as_str()))
            .map_err(|stop| stop_refusal(ctx, stop))?;
    Ok(fsl_replay_spine::spine::evidence_ledger::EvidenceKey::new(
        run.package_name.to_owned(),
        clause,
        node.claim().role().as_str().to_owned(),
        node.claim().ordinal(),
    ))
}

/// The name of the `holds` or window-aggregate atom `atom` of the clause
/// `node`: the source text of its condition, as the unit wrote it, read from
/// the supplied source its region names.
///
/// # Errors
///
/// [`RunRefusal::SourceNotSupplied`] when no element of `sources` has the
/// region's reference, or the matching source does not hold the span on
/// UTF-8 boundaries.
pub(super) fn atom_name(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    atom: filament_checked::model::temporal::FormulaNodeId,
) -> Result<String, Box<RunRefusal>> {
    source_render::atom_name(package, sources, node, atom).map(|rendered| rendered.name)
}

pub use fsl_replay_engine::source_atom::{render_clause_atom, RenderedClauseAtom};

/// FR-283 "Behavior": the name of the atom with formula occurrence `atom` of
/// the temporal clause `name` of `package`, read from `sources`.
///
/// # Errors
///
/// [`RunRefusal::SourceNotSupplied`] as `atom_name` refuses, and a
/// [`RunRefusal::Fault`] for a clause or atom `package` does not hold.
pub fn name_clause_atom(
    package: &fsl_package::CheckedPackage,
    sources: &[Source],
    name: &str,
    atom: usize,
) -> Result<String, Box<RunRefusal>> {
    let fault = |invariant: &'static str| {
        Box::new(RunRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new("monitor", invariant),
        ))
    };
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .ok_or_else(|| fault("named-atom-clause-is-declared"))?;
    let atom = node
        .clause()
        .formula()
        .node_id(atom)
        .ok_or_else(|| fault("named-atom-is-a-formula-node"))?;
    atom_name(package, sources, node, atom)
}

/// The spine's own form of the finite-window evaluator's verdict
/// (FR-100-AC-8).
fn window_verdict<E>(
    verdict: fsl_eval::temporal::WindowVerdict,
    names: &dyn Fn(filament_checked::model::temporal::FormulaNodeId) -> Result<String, E>,
    guard: Option<filament_semantic_value::location::ExpressionLocation>,
    undefined_atom: Option<filament_checked::model::temporal::FormulaNodeId>,
) -> Result<Option<TemporalVerdict>, E> {
    use fsl_eval::temporal::{IndeterminateReason, WindowVerdict};
    Ok(Some(match verdict {
        WindowVerdict::Holds => TemporalVerdict::Holds,
        WindowVerdict::Inactive => TemporalVerdict::Inactive,
        // An open or incomplete scope with no activation yet: a later
        // observation may activate it, as the batch run reads an open prefix.
        WindowVerdict::ActivationUnknown => TemporalVerdict::Pending,
        WindowVerdict::Violated { at } => TemporalVerdict::Violated { at: at.index() },
        WindowVerdict::Pending { at, deadline } => TemporalVerdict::PendingWindow {
            at: at.index(),
            deadline,
        },
        WindowVerdict::PendingNextEvent { at } => {
            TemporalVerdict::PendingNextEvent { at: at.index() }
        }
        WindowVerdict::Indeterminate { at, reason } => TemporalVerdict::Indeterminate {
            at: at.index(),
            reason: match reason {
                IndeterminateReason::MissingValuation { position, atom } => {
                    TemporalIndeterminateReason::MissingValuation {
                        position: position.index(),
                        atom: names(atom)?,
                        instance: None,
                        also_held_by: Vec::new(),
                    }
                }
                IndeterminateReason::ConflictingValuation { position, atom } => {
                    TemporalIndeterminateReason::ConflictingValuation {
                        position: position.index(),
                        atom: names(atom)?,
                    }
                }
                IndeterminateReason::IncompleteInput => {
                    TemporalIndeterminateReason::IncompleteInput
                }
                IndeterminateReason::MissingHistory => TemporalIndeterminateReason::MissingHistory,
                IndeterminateReason::StraddlesBound => TemporalIndeterminateReason::StraddlesBound,
            },
        },
        WindowVerdict::Undefined(UndefinedEvaluation {
            at,
            cause: UndefinedCause::InsufficientData(data),
        }) => {
            let Some(atom) = undefined_atom else {
                return Ok(None);
            };
            names(atom)?;
            TemporalVerdict::Undefined {
                at: at.index(),
                cause: TemporalUndefinedCause::InsufficientData {
                    atom: atom.index(),
                    count: data.count,
                    min_count: data.min_count,
                },
            }
        }
        WindowVerdict::Undefined(undefined) => verdict_of_undefined(undefined),
        WindowVerdict::Incomplete(incomplete) => TemporalVerdict::Incomplete(incomplete),
        WindowVerdict::FamilyIncomplete(cause) => {
            TemporalVerdict::FamilyIncomplete(Box::new(*cause))
        }
        WindowVerdict::WindowLimitReached(reached) => TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: reached.limit,
            setting: reached.setting,
        },
        // An unresolved guard comes from the clause's own guard: a clause
        // without one broke an evaluator invariant.
        WindowVerdict::ActivationIncomplete { at } => {
            let Some(guard) = guard else {
                return Ok(None);
            };
            TemporalVerdict::ActivationIncomplete {
                at: at.index(),
                guard,
            }
        }
    }))
}

fn verdict_of_undefined(undefined: UndefinedEvaluation) -> TemporalVerdict {
    verdict(TemporalOutcome::Undefined(undefined))
}

#[implements("FR-100-AC-8")]
fn shared_window_verdict<E>(
    evaluation: &std::sync::Arc<fsl_eval::temporal::WindowEvaluation>,
    names: &dyn Fn(filament_checked::model::temporal::FormulaNodeId) -> Result<String, E>,
    guard: Option<filament_semantic_value::location::ExpressionLocation>,
) -> Result<Option<TemporalVerdict>, E> {
    use fsl_eval::temporal::{IndeterminateReason, WindowVerdict};
    Ok(Some(match &evaluation.verdict {
        WindowVerdict::Holds => TemporalVerdict::Holds,
        WindowVerdict::Inactive => TemporalVerdict::Inactive,
        WindowVerdict::ActivationUnknown => TemporalVerdict::Pending,
        WindowVerdict::Violated { at } => TemporalVerdict::Violated { at: at.index() },
        WindowVerdict::Pending { at, deadline } => TemporalVerdict::PendingWindow {
            at: at.index(),
            deadline: *deadline,
        },
        WindowVerdict::PendingNextEvent { at } => {
            TemporalVerdict::PendingNextEvent { at: at.index() }
        }
        WindowVerdict::Indeterminate { at, reason } => TemporalVerdict::Indeterminate {
            at: at.index(),
            reason: match reason {
                IndeterminateReason::MissingValuation { position, atom } => {
                    TemporalIndeterminateReason::MissingValuation {
                        position: position.index(),
                        atom: names(*atom)?,
                        instance: None,
                        also_held_by: Vec::new(),
                    }
                }
                IndeterminateReason::ConflictingValuation { position, atom } => {
                    TemporalIndeterminateReason::ConflictingValuation {
                        position: position.index(),
                        atom: names(*atom)?,
                    }
                }
                IndeterminateReason::IncompleteInput => {
                    TemporalIndeterminateReason::IncompleteInput
                }
                IndeterminateReason::MissingHistory => TemporalIndeterminateReason::MissingHistory,
                IndeterminateReason::StraddlesBound => TemporalIndeterminateReason::StraddlesBound,
            },
        },
        WindowVerdict::Undefined(UndefinedEvaluation {
            at,
            cause: UndefinedCause::InsufficientData(data),
        }) => {
            let Some(atom) = evaluation.undefined_atom else {
                return Ok(None);
            };
            names(atom)?;
            TemporalVerdict::Undefined {
                at: at.index(),
                cause: TemporalUndefinedCause::InsufficientData {
                    atom: atom.index(),
                    count: data.count,
                    min_count: data.min_count,
                },
            }
        }
        WindowVerdict::Undefined(_) => TemporalVerdict::SharedWindowUndefined(std::sync::Arc::new(
            SharedWindowEvaluation::from_arc(std::sync::Arc::clone(evaluation)),
        )),
        WindowVerdict::Incomplete(incomplete) => TemporalVerdict::Incomplete(incomplete.clone()),
        WindowVerdict::FamilyIncomplete(_) => {
            TemporalVerdict::SharedWindowFamilyIncomplete(std::sync::Arc::new(
                SharedWindowEvaluation::from_arc(std::sync::Arc::clone(evaluation)),
            ))
        }
        WindowVerdict::WindowLimitReached(reached) => TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: reached.limit,
            setting: reached.setting,
        },
        WindowVerdict::ActivationIncomplete { at } => {
            let Some(guard) = guard else {
                return Ok(None);
            };
            TemporalVerdict::ActivationIncomplete {
                at: at.index(),
                guard,
            }
        }
    }))
}

/// One `(position, atom)` pair of a decision support.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FiniteWindowSupport {
    /// The position, in canonical order.
    pub position: u64,
    /// The atom: the source text of its `holds` condition.
    pub atom: String,
}

/// The four independent dimensions and the inputs that qualify a finite-window
/// verdict (FR-501 "Result report").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteWindowPremises {
    /// The decision scope's closure.
    pub scope: ProgressClosure,
    /// The surrounding execution's closure.
    pub execution: ProgressClosure,
    /// The assessment-execution disposition.
    pub assessment: FiniteWindowAssessment,
    /// The input completeness.
    pub completeness: ProgressCompleteness,
    /// The watermark as an inclusive tick, `-1` when progress covers none.
    pub watermark: i128,
    /// Whether the first position is an authoritative origin (the
    /// lower-boundary kind).
    pub authoritative_origin: bool,
    /// The clock cover.
    pub cover: TimestampedCover,
    /// The clock unit.
    pub unit: String,
}

/// FR-330, FR-501 "Result report": the basis, decision support, premises and
/// result identity of a finite-window run, as separate fields.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FiniteWindowReport {
    /// What the verdict rests on.
    pub basis: SettlementBasis,
    /// The decision support, as `(position, atom)` pairs.
    pub support: Vec<FiniteWindowSupport>,
    /// Actual source regions of the named checked atoms, keyed by producer formula id.
    pub atom_regions: BTreeMap<
        filament_checked::model::temporal::FormulaNodeId,
        fsl_foundation::source::provenance::SourceRegion,
    >,
    /// Region of the atom named by an indeterminate verdict, when one is named.
    pub named_atom_region: Option<fsl_foundation::source::provenance::SourceRegion>,
    /// The premises.
    pub premises: FiniteWindowPremises,
    /// The result identity: a content identity over the inputs.
    pub identity: String,
    /// FR-501 "Late-data cutoff": the observations the cutoff excluded, in
    /// input order; `None` when no cutoff is selected.
    pub late: Option<Vec<LateEntry>>,
    /// FR-526: the late observations a superseding repair admitted.
    pub admitted_late: Vec<AdmittedLate>,
    /// The `admit_late` names that match no late observation, which the
    /// run's correction refuses `admitted-not-late` (FR-526).
    pub unmatched_admissions: Vec<String>,
    /// FR-526: the run's place in a correction chain, once the run settles
    /// its relation, shared by native and lifecycle output projections.
    pub correction: Option<std::sync::Arc<super::correction::CorrectionRecord>>,
    /// FR-975: the obligation instance the result is of, the key of its
    /// evidence ledger entry.
    pub key: fsl_replay_spine::spine::evidence_ledger::EvidenceKey,
}

/// A finite-window report that retains a carried terminal instead of copying it.
#[derive(Clone, Debug)]
pub enum FiniteWindowReportView {
    /// The report produced by an ordinary evaluation.
    Owned(FiniteWindowReport),
    /// The original carried evaluation and its resolved attribution.
    Shared(SharedFiniteWindowReport),
}

/// Attribution beside the original retained finite-window evaluation.
#[derive(Clone, Debug)]
pub struct SharedFiniteWindowReport {
    /// The original support, premises, identity and terminal cause.
    pub evaluation: SharedWindowEvaluation,
    /// Names already resolved for this report, indexed by producer formula id.
    pub atom_names: BTreeMap<filament_checked::model::temporal::FormulaNodeId, String>,
    /// Source regions already resolved for the named atoms.
    pub atom_regions: BTreeMap<
        filament_checked::model::temporal::FormulaNodeId,
        fsl_foundation::source::provenance::SourceRegion,
    >,
    /// Region of the atom named by an indeterminate verdict.
    pub named_atom_region: Option<fsl_foundation::source::provenance::SourceRegion>,
    /// Observations excluded by the selected late-data cutoff.
    pub late: Option<Vec<LateEntry>>,
    /// Late observations admitted by a superseding repair.
    pub admitted_late: Vec<AdmittedLate>,
    /// Admission names that match no late observation.
    pub unmatched_admissions: Vec<String>,
    /// This report's settled correction-chain owner, shared by output projections.
    pub correction: Option<std::sync::Arc<super::correction::CorrectionRecord>>,
    /// The obligation instance whose evidence this report retains.
    pub key: fsl_replay_spine::spine::evidence_ledger::EvidenceKey,
}

impl FiniteWindowReportView {
    /// The retained cutoff entries without copying their identities.
    pub fn late(&self) -> Option<&[LateEntry]> {
        match self {
            Self::Owned(report) => report.late.as_deref(),
            Self::Shared(report) => report.late.as_deref(),
        }
    }

    /// The retained repair admissions without copying their identities.
    pub fn admitted_late(&self) -> &[AdmittedLate] {
        match self {
            Self::Owned(report) => &report.admitted_late,
            Self::Shared(report) => &report.admitted_late,
        }
    }

    /// What the original verdict rests on.
    pub fn basis(&self) -> SettlementBasis {
        match self {
            Self::Owned(report) => report.basis,
            Self::Shared(report) => report.evaluation.basis(),
        }
    }

    /// The original content identity, borrowed without materialization.
    pub fn identity(&self) -> &str {
        match self {
            Self::Owned(report) => &report.identity,
            Self::Shared(report) => report.evaluation.identity(),
        }
    }

    /// Source regions of the checked atoms named by this report.
    pub fn atom_regions(
        &self,
    ) -> &BTreeMap<
        filament_checked::model::temporal::FormulaNodeId,
        fsl_foundation::source::provenance::SourceRegion,
    > {
        match self {
            Self::Owned(report) => &report.atom_regions,
            Self::Shared(report) => &report.atom_regions,
        }
    }

    /// The obligation instance of this report.
    pub fn key(&self) -> &fsl_replay_spine::spine::evidence_ledger::EvidenceKey {
        match self {
            Self::Owned(report) => &report.key,
            Self::Shared(report) => &report.key,
        }
    }

    /// The names that do not identify a late observation.
    pub fn unmatched_admissions(&self) -> &[String] {
        match self {
            Self::Owned(report) => &report.unmatched_admissions,
            Self::Shared(report) => &report.unmatched_admissions,
        }
    }

    /// The retained correction-chain record.
    pub fn correction(&self) -> Option<&super::correction::CorrectionRecord> {
        match self {
            Self::Owned(report) => report.correction.as_deref(),
            Self::Shared(report) => report.correction.as_deref(),
        }
    }

    /// The correction-chain slot owned by this report's attribution.
    pub fn correction_mut(
        &mut self,
    ) -> &mut Option<std::sync::Arc<super::correction::CorrectionRecord>> {
        match self {
            Self::Owned(report) => &mut report.correction,
            Self::Shared(report) => &mut report.correction,
        }
    }

    /// The original assessment-execution disposition.
    pub fn assessment(&self) -> FiniteWindowAssessment {
        match self {
            Self::Owned(report) => report.premises.assessment,
            Self::Shared(report) => report.evaluation.assessment(),
        }
    }

    /// The late-data cutoff rows owned by this report's attribution.
    pub fn late_mut(&mut self) -> &mut Option<Vec<LateEntry>> {
        match self {
            Self::Owned(report) => &mut report.late,
            Self::Shared(report) => &mut report.late,
        }
    }

    /// The admitted late-data rows owned by this report's attribution.
    pub fn admitted_late_mut(&mut self) -> &mut Vec<AdmittedLate> {
        match self {
            Self::Owned(report) => &mut report.admitted_late,
            Self::Shared(report) => &mut report.admitted_late,
        }
    }

    /// The unmatched admission names owned by this report's attribution.
    pub fn unmatched_admissions_mut(&mut self) -> &mut Vec<String> {
        match self {
            Self::Owned(report) => &mut report.unmatched_admissions,
            Self::Shared(report) => &mut report.unmatched_admissions,
        }
    }
}

#[implements("FR-100-AC-8")]
fn verdict_view(outcome: TemporalOutcomeView) -> TemporalVerdict {
    match outcome {
        TemporalOutcomeView::Owned(outcome) => verdict(outcome),
        TemporalOutcomeView::FamilyIncomplete(cause) => {
            TemporalVerdict::SharedFamilyIncomplete(cause)
        }
    }
}

#[cfg(test)]
mod package_admission_tests {
    use super::*;
    use filament_eval::{
        CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure,
    };
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    struct IdentityLetters {
        values: Vec<bool>,
    }

    impl fsl_eval::temporal::TemporalLetters for IdentityLetters {
        fn reads_captures(&self, _atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
            false
        }

        fn atom(
            &mut self,
            _atom: filament_checked::model::temporal::FormulaNodeId,
            position: fsl_eval::temporal::TemporalPosition,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::temporal::LetterStop> {
            Ok(
                if self
                    .values
                    .get(usize::try_from(position.index()).unwrap_or(usize::MAX))
                    .copied()
                    .unwrap_or(false)
                {
                    fsl_eval::temporal::AtomReading::True
                } else {
                    fsl_eval::temporal::AtomReading::False
                },
            )
        }

        fn activation(
            &mut self,
            _position: fsl_eval::temporal::TemporalPosition,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::temporal::LetterStop> {
            Ok(fsl_eval::temporal::AtomReading::True)
        }
    }

    #[trace("FR-643-AC-29", "FR-966-AC-4", "FR-966-AC-5")]
    #[test]
    fn owned_and_borrowed_cutoff_runs_keep_identity_and_retained_witness() {
        use fsl_eval::temporal::{ResultIdentity, WindowVerdict};
        use fsl_replay_spine::spine::trace_input::{LateInputs, TimestampedObservationSourceRef};
        use fsl_replay_spine::spine::{LateCutoff, TimestampedWindow};

        let fixture = FixtureContext::new();
        let identity = crate::temporal_fixture::source();
        let path = "qsl-5079-cutoff-parity.native";
        let packages = crate::temporal_fixture::fixed_packages().expect("counter package");
        let base = crate::temporal_fixture::fixed_unit();
        let unit = base
            .replacen(
                "profile v = \"filament.value.complete/v1\";",
                "profile v = \"filament.value.complete/v1\";\n\
                 profile w = \"filament.temporal.timestamped-event.finite-window/v1\";",
                1,
            )
            + "\ntemporal Cutoff using w over (c: Counters::Counter) clock \"model-steps\" on origin { eventually[0,5] holds(c.value > 0) }\n";
        let selections =
            crate::temporal_fixture::temporal_clock_selections(&identity, path, unit.as_bytes());
        let package_name = fsl_semantics::library::LibraryName::new("fixture")
            .expect("the fixture package name is valid");
        let dependencies = fsl_replay_spine::spine::DependencyInput::default();
        let execution_points = fsl_replay_spine::spine::StateClauseExecutionPoints::new();
        let exec = fixture.exec();
        let compiled = fsl_replay_certificate_check::execute::recompile::
            run_spine_with_temporal_selections_and_execution_points::<
                fsl_package::UseEmissionBudget,
            >(
                fsl_replay_certificate_check::execute::recompile::SpineUnit {
                    identity: &identity,
                    package: &package_name,
                    path,
                    bytes: unit.as_bytes(),
                },
                &packages,
                &dependencies,
                &execution_points,
                &selections,
                None,
                None,
                fsl_replay_spine::spine::SpineLimits::default(),
                &exec,
            )
            .expect("the timestamped fixture compiles");
        let package = compiled.checked.package();
        let clause_node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == "Cutoff")
            .expect("the cutoff clause is checked");
        let clause = clause_node.clause();
        let key = clause_node.identity();
        let facts = fsl_eval::temporal::evidence::ClauseFacts::of_checked(
            clause,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the clause facts are admitted");
        let progress = ProgressAssertion {
            watermark: 10,
            completeness: ProgressCompleteness::Complete { through: 10 },
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
        };
        let excluded = fsl_replay_spine::spine::trace_input::TimestampedObservation {
            document: fsl_semantics::model::observation::DocumentRef {
                authority: "fixture".to_owned(),
                identity: "excluded".to_owned(),
            },
            stamp: 1,
            order_key: None,
        };
        let retained = fsl_replay_spine::spine::trace_input::TimestampedObservation {
            document: fsl_semantics::model::observation::DocumentRef {
                authority: "fixture".to_owned(),
                identity: "retained".to_owned(),
            },
            stamp: 5,
            order_key: None,
        };
        let observations = [excluded, retained.clone()];
        let window = TimestampedWindow {
            binding: None,
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: LateInputs {
                arrivals: vec![Some(4)],
                cutoff: Some(LateCutoff::FixedInstant { cutoff: 2 }),
                ..LateInputs::default()
            },
        };
        let source_view = TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(&observations),
            progress,
            validated_prefix: 0,
            window: &window,
            source_indices: None,
            effective_arrivals: None,
        };
        let owned_screened = super::super::late_data::screen(&observations, progress, &window)
            .expect("owned screening succeeds")
            .expect("the owned route screens the cutoff");
        let borrowed_screened = super::super::late_data::screen_view(&source_view)
            .expect("borrowed screening succeeds")
            .expect("the borrowed route screens the cutoff");
        assert_eq!(borrowed_screened.kept, [1]);
        assert_eq!(borrowed_screened.arrivals, [Some(4)]);

        let TraceInput::Timestamped {
            observations: owned_observations,
            progress: owned_progress,
            window: owned_window,
        } = owned_screened
            .trace
            .as_ref()
            .expect("owned trace is retained")
        else {
            panic!("screening retains timestamped observations");
        };
        let owned_view = TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(owned_observations),
            progress: *owned_progress,
            validated_prefix: 0,
            window: owned_window,
            source_indices: None,
            effective_arrivals: None,
        };
        let borrowed_view = TimestampedReadView {
            source: source_view.source,
            progress,
            validated_prefix: 0,
            window: &window,
            source_indices: Some(&borrowed_screened.kept),
            effective_arrivals: Some(&borrowed_screened.arrivals),
        };

        fn evaluate_core(
            clause: &filament_checked::model::temporal::CheckedTemporalClause,
            key: &filament_exact::NodeKey,
            facts: &fsl_eval::temporal::evidence::ClauseFacts,
            view: &TimestampedReadView<'_>,
            screened: &super::super::late_data::Screened,
            fixture: &FixtureContext,
        ) -> (
            ResultIdentity,
            fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample,
        ) {
            let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
            let mut letters = IdentityLetters { values: Vec::new() };
            let mut identity = None;
            let mut counterexample = None;
            let mut trace_positions = 0;
            let result = run_finite_window_core(
                (clause, key),
                (view, Some(screened)),
                &[0],
                None,
                (0, 0),
                &mut trace_positions,
                &mut ctx,
                |trace, _absent, ctx| {
                    letters.values = trace
                        .positions()
                        .iter()
                        .map(|position| position.observation.ends_with("excluded"))
                        .collect();
                    let evaluation = fsl_eval::temporal::evaluate_finite_window(
                        facts,
                        trace,
                        &mut letters,
                        ctx,
                    )
                    .expect("the retained false observation evaluates");
                    identity = Some(evaluation.identity.clone());
                    let WindowVerdict::Violated { at } = evaluation.verdict else {
                        panic!(
                            "the retained observation violates the eventuality: {:?}",
                            evaluation.verdict
                        );
                    };
                    let verdict = fsl_replay_spine::spine::TemporalVerdict::Violated {
                        at: at.index(),
                    };
                    counterexample =
                        fsl_replay_engine::observed_counterexample::with_timestamped_monitor_counterexample(
                            clause,
                            view,
                            Some(&verdict),
                            None,
                            Default::default(),
                        )
                        .expect("the violation builds a borrowed observed witness");
                    Ok::<_, std::convert::Infallible>(WindowRun::stopped(
                        ClauseDisposition::Temporal(verdict),
                    ))
                },
            )
            .expect("the finite-window core completes");
            assert!(matches!(
                result.disposition,
                ClauseDisposition::Temporal(fsl_replay_spine::spine::TemporalVerdict::Violated {
                    at: 0
                })
            ));
            (
                identity.expect("the evaluator computes a result identity"),
                counterexample.expect("the evaluator builds a retained witness"),
            )
        }

        let (owned_identity, owned_witness) =
            evaluate_core(clause, key, &facts, &owned_view, &owned_screened, &fixture);
        let (borrowed_identity, borrowed_witness) = evaluate_core(
            clause,
            key,
            &facts,
            &borrowed_view,
            &borrowed_screened,
            &fixture,
        );
        assert_eq!(owned_identity, borrowed_identity);
        assert_eq!(owned_witness, borrowed_witness);
        assert_eq!(
            owned_witness.prefix,
            [
                fsl_replay_base::model_check::counterexample::ObservedTemporalStep {
                    document: retained.document,
                }
            ]
        );
        assert_eq!(owned_witness.trace_position.index(), 0);
        assert_eq!(
            owned_witness.kind,
            fsl_replay_base::model_check::counterexample::ObservedTemporalKind::Formula
        );
    }

    /// The report retains checked-package attribution without claiming a
    /// source location in the native result before one is available.
    #[ix_trace_rs::trace("TC-3019", "FR-1039")]
    #[test]
    fn package_call_admission_retains_typed_locus_without_wire_locus() {
        let node = fsl_replay_base::test_support::fixture_node(1);
        for locus in [
            CallAdmissionLocus::Package,
            CallAdmissionLocus::Node(node),
            CallAdmissionLocus::Member {
                name: "holds".to_owned(),
                index: Some(0),
            },
        ] {
            for incomplete in [false, true] {
                let catalog = if incomplete {
                    CatalogCode::new("unavailable_observation", "missing-required-artifact")
                } else {
                    CatalogCode::new("invalid_runtime_input", "invalid-value")
                };
                let record = AdmissionRecord {
                    catalog,
                    fields: BTreeMap::from([("member", "holds[0]".to_owned())]).into(),
                    path: Vec::new(),
                    kernel: None,
                };
                let admission = CallAdmissionRecord {
                    record: record.clone(),
                    locus: locus.clone(),
                };
                let failure = if incomplete {
                    CallAdmissionFailure::Incomplete(admission)
                } else {
                    CallAdmissionFailure::Refused(admission)
                };
                let fixture = FixtureContext::new();
                let ctx = fsl_replay_spine::route::route_ctx(
                    fixture.bounds(),
                    filament_eval::StorageLimits::default(),
                );
                let report = disposition_report(
                    package_call_disposition(
                        CallFailure::Admission(Box::new(failure.clone())),
                        &ctx,
                    ),
                    ClauseRunUsage::default(),
                );
                let ClauseDisposition::PackageAdmission(retained) = &report.disposition else {
                    panic!("the report retains the original package admission failure");
                };
                assert_eq!(retained.as_ref(), &failure);
                assert_eq!(
                    report.disposition.stage(),
                    super::super::ClauseRunStage::Admit
                );
                let bytes = fsl_replay_spine::spine::write_clause_run_result(report.as_ref())
                    .expect("the admission report writes");
                let wire: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
                assert_eq!(
                    wire["disposition"]["refusal"]["code"],
                    record.catalog.code()
                );
                assert_eq!(
                    wire["disposition"]["refusal"]["cause"],
                    record.catalog.cause()
                );
                assert_eq!(
                    wire["disposition"]["refusal"]["fields"],
                    serde_json::Value::Object(serde_json::Map::from_iter(
                        record
                            .fields
                            .iter()
                            .map(|(name, value)| (name.to_owned(), serde_json::json!(value))),
                    ))
                );
                assert!(wire["disposition"]["refusal"].get("locus").is_none());
                fsl_replay_spine::spine::read_native_run_result(&bytes).expect("the result reads");
            }
        }
    }

    /// A fresh caller ledger on each progressed append still receives the
    /// carried prefix when no monitor window is selected.
    #[ix_trace_rs::trace("FR-643-AC-29")]
    #[test]
    fn direct_carried_progress_reuses_the_updated_non_monitor_entry() {
        let binding = LedgerBinding {
            package: "fixture".to_owned(),
            clause: fsl_replay_base::test_support::fixture_node(1),
            occurrence: 0,
            clock: "events".to_owned(),
            profile: "open".to_owned(),
        };
        let trace_binding = TraceBinding {
            profile: "open".into(),
            clock_name: "events".into(),
            parameters: fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "fixture".into(),
            },
        };
        let progress = |through| ProgressAssertion {
            watermark: through,
            completeness: ProgressCompleteness::Complete { through },
            scope: ProgressClosure::Open,
            execution: ProgressClosure::Open,
        };
        let trace = |samples: &[&str], through| TraceInput::Progressed {
            trace: samples
                .iter()
                .map(|sample| fsl_replay_spine::spine::sample_position(sample))
                .collect(),
            progress: progress(through),
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: trace_binding.clone(),
        };

        let mut carry = CarriedAdmission::default();
        let (first, _) = admit_carried_progress(
            &ProgressLedger::new(),
            &binding,
            &trace(&[r#"{"level":1}"#], 0),
            &mut carry,
            16,
            None,
            0,
            None,
        )
        .expect("the first no-monitor append is admitted");
        let (second, _) = admit_carried_progress(
            &first,
            &binding,
            &trace(&[r#"{"level":1}"#, r#"{"level":2}"#], 1),
            &mut carry,
            16,
            None,
            0,
            None,
        )
        .expect("the second no-monitor append is admitted");

        assert_eq!(
            second
                .entry(&binding)
                .expect("the carried binding remains present")
                .covered()
                .map(|position| position.identity.as_str())
                .collect::<Vec<_>>(),
            [r#"{"level":1}"#, r#"{"level":2}"#].map(|sample| {
                let authority = fsl_replay_spine::spine::SAMPLE_AUTHORITY;
                format!(
                    "{}:{}{}:{}",
                    authority.len(),
                    authority,
                    sample.len(),
                    sample
                )
            })
        );
    }
}
