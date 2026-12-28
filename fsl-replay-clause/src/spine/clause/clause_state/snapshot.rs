// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820: a carried clause state over snapshot positions (`over` names a
//! model object).
//!
//! Each snapshot is admitted once, when it arrives, and read into its letter
//! over the object `over` resolves to in the observation at position 0. A
//! position whose reading does not reduce keeps its object environment on the
//! tape. A `Finite` trace's report is the stream's outcome; a `Progressed` or
//! `Timestamped` trace's is FR-501's carried window over the tape. A
//! violation's decisive atom is found by the descent over the slice of the
//! tape it can read ([`ClauseStream::descent_floor`]), and its record reads
//! the snapshot at the atom's position, so the state keeps a snapshot's bytes
//! only where a decisive record can still read it: positions the stream may
//! still descend to with a `holds` atom that reads false, and positions held
//! as environments. Position 0's bytes are kept to resolve `over` again from
//! the state's bytes.

use filament_checked::model::temporal::{Activation, FormulaNode, FormulaNodeId, UnaryTemporal};
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    descend_positions, push_object, read_object_letter, read_object_stop, ClauseStream,
    DecisiveAtom, DescentSlice, ObservedRun, TapeEntry, TapeJournal, TapeReading,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, AdmissionFailure, DocumentProvision, DocumentRef, Provisions,
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use super::super::temporal::{
    complete_population_over_failure, decisive_over, resolve_over, streamed_sample_report,
    with_decisive_by, OverMiss, SnapshotTape,
};
use super::super::{
    ClauseDisposition, ClauseRunReport, ClauseRunUsage, CompiledRun, ConsequentEventRefusal,
    ConsequentSourceEvents, TemporalVerdict,
};
use super::{refusal, ClauseRefusal, ClauseState, ClauseTraceKind};
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_spine::spine::trace_input::TraceInput;

/// What a snapshot state read of its positions besides the tape.
#[derive(Clone, Debug, Default)]
pub(super) struct SnapshotRead {
    /// The object `over` resolves to at position 0, once position 0 is read.
    pub(super) over: Option<Result<filament_exact::ObjectReference, OverMiss>>,
    /// The positions whose admission failed, by position: the first is the
    /// report. A trace that is not `Timestamped` admits nothing after it.
    pub(super) failed: BTreeMap<u64, AdmissionFailure>,
    /// The snapshot bytes the state keeps, by position.
    pub(super) bytes: BTreeMap<u64, Vec<u8>>,
    /// The position at which the stream's reading stopped.
    pub(super) stop: Option<u64>,
}

impl SnapshotRead {
    /// The number of positions whose snapshot the state holds.
    pub(super) fn retained(&self) -> u64 {
        u64::try_from(self.bytes.len()).unwrap_or(u64::MAX)
    }
}

/// An `over` resolution whose universe admission stopped is the call's
/// refusal, never a missed `over`.
fn carried_over(
    ctx: &EvalContext<'_>,
    resolved: Result<filament_exact::ObjectReference, OverMiss>,
) -> Result<Result<filament_exact::ObjectReference, OverMiss>, ClauseRefusal> {
    match resolved {
        Err(OverMiss::Universe(AdmissionFailure::Stopped(stop))) => {
            Err(super::refusal::stopped(ctx, stop))
        }
        Err(OverMiss::Universe(AdmissionFailure::Recorded(record))) => {
            Err(ClauseRefusal::Stopped(Box::new(record)))
        }
        other => Ok(other),
    }
}

/// A population failure of `over` whose admission stopped is the call's
/// refusal, never a failed position.
fn carried_failure(
    ctx: &EvalContext<'_>,
    failure: Option<AdmissionFailure>,
) -> Result<Option<AdmissionFailure>, ClauseRefusal> {
    match failure {
        Some(AdmissionFailure::Stopped(stop)) => Err(super::refusal::stopped(ctx, stop)),
        Some(AdmissionFailure::Recorded(record)) => Err(ClauseRefusal::Stopped(Box::new(record))),
        other => Ok(other),
    }
}

/// Whether `entry` is a letter with a `holds` atom that reads false there: a
/// decisive atom reads false at its position.
fn reads_false(entry: Option<&TapeEntry>) -> bool {
    match entry {
        Some(TapeEntry::Read(letter)) => letter
            .atoms()
            .iter()
            .any(|(_, reading)| *reading == TapeReading::False),
        Some(TapeEntry::Held(_) | TapeEntry::Anchored(..) | TapeEntry::Object(_)) | None => false,
    }
}

impl<'a> ClauseState<'a> {
    /// An unbounded origin always over one present-position atom needs only
    /// the snapshot at its first false operand for a decisive record.
    pub(super) fn snapshot_origin_atom(&self) -> Option<FormulaNodeId> {
        let clause = self.node.clause();
        if !matches!(clause.activation(), Activation::Origin) {
            return None;
        }
        let formula = clause.formula();
        let FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            operand,
            interval: None,
        } = formula.nodes().get(formula.root().index())?
        else {
            return None;
        };
        matches!(formula.nodes().get(operand.index()), Some(FormulaNode::Holds))
            .then_some(*operand)
    }

    /// The compiled run the state's own reads go through.
    pub(super) fn compiled<'b>(
        &'b self,
        provision: &'b DocumentProvision,
        bounds: &'b filament_exact::Bounds,
    ) -> CompiledRun<'b> {
        CompiledRun {
            bounds,
            consequent_limits: None,
            packages: self.open.packages,
            model_limits: self.open.limits.model,
            provisions: Provisions {
                snapshots: provision,
                invocations: provision,
            },
            observation_limits: self.open.limits.observation,
            package: self.package,
            package_name: fsl_package::emitted_package_name(self.package).unwrap_or_default(),
            sources: self.open.sources,
            progress_capacity: self.open.limits.covered_positions,
            emit: fsl_replay_spine::spine::PackageEmissionLimits::default().emit(),
        }
    }

    /// FR-106: admit the snapshot `bytes` of the document `reference`. A
    /// stop of the call is its refusal, never a failed admission.
    pub(super) fn admit_snapshot(
        &self,
        reference: &DocumentRef,
        bytes: &[u8],
        ctx: &EvalContext<'_>,
    ) -> Result<Result<ObjectEnvironment, AdmissionFailure>, ClauseRefusal> {
        let graph = self.package.checker_record();
        let provision = DocumentProvision::from([(reference.clone(), bytes.to_vec())]);
        match admit_trace_snapshot(
            graph.model_inputs(),
            graph.scope().types(),
            self.open.packages,
            self.open.limits.model,
            &provision,
            reference,
            self.open.limits.observation,
            &fsl_semantics::source::named_populations(self.node),
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((environment, _)) => Ok(Ok(environment)),
            Err(AdmissionFailure::Stopped(stop)) => Err(super::refusal::stopped(ctx, stop)),
            Err(AdmissionFailure::Recorded(record)) => {
                Err(ClauseRefusal::Stopped(Box::new(record)))
            }
            Err(failure) => Ok(Err(failure)),
        }
    }

    /// FR-820: admit the snapshot at `index` once and put it on the tape as
    /// its environment; [`Self::read_pending`] reads it into its letter.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn push_snapshot(
        &mut self,
        index: u64,
        reference: &DocumentRef,
        bytes: &[u8],
        ctx: &EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let timestamped = self.open.kind == ClauseTraceKind::Timestamped;
        if !timestamped && !self.objects.failed.is_empty() {
            return Ok(());
        }
        match self.admit_snapshot(reference, bytes, ctx)? {
            Ok(environment) => {
                let slot = self.position_slot(index);
                self.objects.bytes.insert(slot, bytes.to_vec());
                self.tape.push(TapeEntry::Object(Box::new(environment)));
            }
            Err(failure) => {
                let slot = self.position_slot(index);
                self.objects.bytes.insert(slot, bytes.to_vec());
                self.objects.failed.insert(slot, failure);
                // The position keeps its place on the tape; nothing reads it.
                self.tape
                    .push(TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()));
            }
        }
        Ok(())
    }

    /// FR-820: read the snapshot positions from `from` on, which the tape
    /// holds as environments in trace order, into their letters and the
    /// stream, resolving `over` at position 0, and drop the bytes no decisive
    /// record can read any more.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn read_pending(
        &mut self,
        from: u64,
        ctx: &mut EvalContext<'_>,
        tape_journal: &mut TapeJournal,
    ) -> Result<(), ClauseRefusal> {
        let admission_failure_at = self.first_failed_position();
        let len = u64::try_from(self.tape.len()).unwrap_or(u64::MAX);
        let end = admission_failure_at.map_or(len, |position| position.min(len));
        for index in from..end {
            let Some(position) = usize::try_from(index).ok() else {
                return Ok(());
            };
            if index == 0 {
                let environment = match self.tape.entry(0) {
                    Some(TapeEntry::Object(environment)) => Some(&**environment),
                    _ => None,
                };
                let provision = DocumentProvision::new();
                let resolved = match self.open.over.as_ref() {
                    Some(over) => carried_over(
                        ctx,
                        resolve_over(
                            &self.compiled(&provision, ctx.bounds()),
                            &self.node.clause().over().1,
                            over,
                            environment,
                            ctx,
                        ),
                    )?,
                    None => Err(OverMiss::Missing),
                };
                self.objects.over = Some(resolved);
            }
            let Some(Ok(over)) = self.objects.over.clone() else {
                // `over` did not resolve: nothing is read. Keep position 0
                // and any later FR-106 failure so its refusal remains first.
                let origin_slot = self.position_slot(0);
                let failure_slot = admission_failure_at.map(|at| self.position_slot(at));
                self.objects
                    .bytes
                    .retain(|slot, _| *slot == origin_slot || Some(*slot) == failure_slot);
                for at in position..usize::try_from(len).unwrap_or(usize::MAX) {
                    tape_journal
                        .replace(
                            &mut self.tape,
                            at,
                            TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                        )
                        .map_err(super::tape_journal_refusal)?;
                }
                if let Some(first) = admission_failure_at {
                    self.retain_failed_position(first, tape_journal)?;
                }
                return Ok(());
            };
            let Some(TapeEntry::Object(environment)) = self.tape.entry(index).cloned()
            else {
                continue;
            };
            if index > 0 && matches!(self.objects.over.as_ref(), Some(Ok(_))) {
                if let Some(over) = self.open.over.as_ref() {
                    let provision = DocumentProvision::new();
                    let failure = carried_failure(
                        ctx,
                        complete_population_over_failure(
                            &self.compiled(&provision, ctx.bounds()),
                            &self.node.clause().over().1,
                            over,
                            &environment,
                            ctx,
                        ),
                    )?;
                    if let Some(failure) = failure {
                        let slot = self.position_slot(index);
                        self.objects.failed.insert(slot, failure);
                        tape_journal
                            .replace(
                                &mut self.tape,
                                position,
                                TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                            )
                            .map_err(super::tape_journal_refusal)?;
                        self.retain_failed_position(index, tape_journal)?;
                        return Ok(());
                    }
                }
            }
            if let Some(stream) = self.stream.as_mut() {
                // A stop of the call is its refusal: the state is unchanged.
                let read = push_object(self.package, self.node, stream, (&environment, &over), ctx)
                    .map_err(refusal::stream)?;
                if stream.tracks_breaches() {
                    self.fresh_undefined.clone_from(&read.undefined);
                }
                if !read.is_empty() && self.objects.stop.is_none() {
                    self.objects.stop = Some(index);
                }
            }
            if index == 0 && self.timed_origin_captures() {
                continue;
            }
            let entry = read_object_letter(self.package, self.node, *environment, &over, ctx);
            tape_journal
                .replace(&mut self.tape, position, entry)
                .map_err(super::tape_journal_refusal)?;
        }
        if let Some(first) = admission_failure_at {
            self.retain_failed_position(first, tape_journal)?;
            return Ok(());
        }
        self.drop_unread_bytes();
        Ok(())
    }

    /// FR-820: retain only the first refusal's bytes and replace later
    /// unread environments with empty letters so the checkpoint can restore.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    fn retain_failed_position(
        &mut self,
        first: u64,
        tape_journal: &mut TapeJournal,
    ) -> Result<(), ClauseRefusal> {
        let first_slot = self.position_slot(first);
        let origin_slot = self.position_slot(0);
        self.objects.failed.retain(|slot, _| *slot == first_slot);
        self.objects
            .bytes
            .retain(|slot, _| *slot == first_slot || *slot == origin_slot);
        let Some(start) = usize::try_from(first.saturating_add(1)).ok() else {
            return Ok(());
        };
        for position in start..self.tape.len() {
            if matches!(
                self.tape.entry(u64::try_from(position).unwrap_or(u64::MAX)),
                Some(TapeEntry::Object(_))
            ) {
                tape_journal
                    .replace(
                        &mut self.tape,
                        position,
                        TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                    )
                    .map_err(super::tape_journal_refusal)?;
            }
        }
        Ok(())
    }

    /// The first position a decisive descent can still read: the stream's
    /// floor, position 0 without a stream, and none for a `Timestamped`
    /// trace, which carries no decisive record (FR-330).
    fn descent_floor(&self) -> Option<u64> {
        if self.open.kind == ClauseTraceKind::Timestamped {
            return None;
        }
        Some(self.stream.as_ref().map_or(0, ClauseStream::descent_floor))
    }

    /// Keep the bytes of position 0, of positions held as environments, and
    /// of positions from the descent floor on whose letter reads a `holds`
    /// atom false.
    /// Once the decisive atom of the activation violated for good is found and
    /// no earlier activation is open, only its position is read again.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn drop_unread_bytes(&mut self) {
        let floor = self.descent_floor();
        let found = match (self.stream.as_ref(), *self.snapshot_cache.borrow()) {
            (Some(stream), Some((at, atom)))
                if stream.violated() == Some(at) && !stream.has_open() =>
            {
                Some(atom.map(|atom| atom.position.index()))
            }
            _ => None,
        };
        for (offset, seen) in self
            .streamed_identities
            .iter()
            .chain(self.seen.iter())
            .enumerate()
        {
            let position = self
                .identity_base
                .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
            let entry = self.tape.entry(position);
            let readable = match found {
                Some(decisive) => decisive == Some(position),
                None => floor.is_some_and(|floor| position >= floor && reads_false(entry)),
            };
            if position != 0 && !matches!(entry, Some(TapeEntry::Object(_))) && !readable {
                self.objects.bytes.remove(&seen.slot);
            }
        }
    }

    /// FR-330's decisive descent from the violated activation `at` over a
    /// trace of `len` positions, the first silent at `silent_from`. The atom
    /// of an activation violated for good is kept, so it is found once.
    fn descend(
        &self,
        at: u64,
        len: u64,
        silent_from: Option<u64>,
        ctx: &mut EvalContext<'_>,
    ) -> Option<ObservedRun> {
        let Some(Ok(over)) = self.objects.over.as_ref() else {
            return None;
        };
        let for_good = self.stream.as_ref().and_then(ClauseStream::violated) == Some(at);
        if let Some((found_at, atom)) = self.snapshot_cache.borrow().as_ref() {
            if *found_at == at && for_good {
                return Some(ObservedRun {
                    inactive: false,
                    result: Ok(fsl_eval::temporal::TemporalOutcome::Violated {
                        at: fsl_eval::temporal::TemporalPosition::new(at),
                    }),
                    stopped: None,
                    undefined: None,
                    decisive: Some(Ok(*atom)),
                    captures: Vec::new(),
                });
            }
        }
        let from = self.descent_floor().unwrap_or(0).min(at).max(self.identity_base);
        if at < from {
            return None;
        }
        let run = descend_positions(
            self.package,
            self.node,
            DescentSlice {
                tape: &self.tape,
                over,
                from,
            },
            (len, at, silent_from),
            ctx,
        )?;
        if let (true, Some(Ok(atom))) = (for_good, run.decisive.as_ref()) {
            self.snapshot_cache.replace(Some((at, *atom)));
        }
        Some(run)
    }

    /// The decisive record of `atom`, read over the snapshot at its position.
    fn record(
        &self,
        run: &CompiledRun<'_>,
        atom: DecisiveAtom,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>> {
        let failure = |invariant: &'static str| {
            Box::new(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
            ))
        };
        let position = atom.position.index();
        let seen = self.position_count();
        // A silent sample and an aggregate atom have no `holds` observation.
        if position >= seen
            || !matches!(
                self.node.clause().formula().nodes().get(atom.atom.index()),
                Some(FormulaNode::Holds)
            )
        {
            return Ok(None);
        }
        let Some(Ok(over)) = self.objects.over.as_ref() else {
            return Err(failure("decisive-snapshot-resolves-over"));
        };
        let document = position
            .checked_sub(self.identity_base)
            .and_then(|index| usize::try_from(index).ok())
            .and_then(|at| self.seen.get(at))
            .map(|seen| seen.reference.clone())
            .ok_or_else(|| failure("decisive-position-has-a-document"))?;
        let admitted;
        let objects = match self.tape.entry(position) {
            Some(TapeEntry::Object(environment)) => &**environment,
            _ => {
                let bytes = self
                    .objects
                    .bytes
                    .get(&position)
                    .ok_or_else(|| failure("decisive-position-has-an-environment"))?;
                // A stop while admitting it again is the run's outcome.
                admitted = match self.admit_snapshot(&document, bytes, ctx) {
                    Ok(Ok(admitted)) => admitted,
                    Ok(Err(_)) => return Err(failure("decisive-snapshot-admits-again")),
                    Err(ClauseRefusal::Stopped(record)) => {
                        return Err(Box::new(ClauseDisposition::Temporal(
                            TemporalVerdict::Incomplete(record),
                        )))
                    }
                    Err(_) => {
                        return Err(failure("decisive-snapshot-admission-stops-with-a-record"))
                    }
                };
                &admitted
            }
        };
        decisive_over(
            run,
            self.node,
            atom,
            over,
            &[],
            objects,
            filament_semantic_value::value_path::ObservationIdentity {
                authority: document.authority,
                identity: document.identity,
            },
            ctx,
        )
    }

    /// The tape input of a snapshot state's run, handed to `body`.
    #[implements("FR-350-AC-35")]
    pub(super) fn with_snapshot_tape<T>(&self, body: impl FnOnce(SnapshotTape<'_>) -> T) -> T {
        let missing = OverMiss::Missing;
        let descend = |at: u64, len: u64, silent: Option<u64>, ctx: &mut EvalContext<'_>| {
            self.descend(at, len, silent, ctx)
        };
        let record = |run: &CompiledRun<'_>, atom: DecisiveAtom, ctx: &mut EvalContext<'_>| {
            self.record(run, atom, ctx)
        };
        body(SnapshotTape {
            failure: self
                .first_failed_position()
                .and_then(|at| self.objects.failed.get(&self.position_slot(at))),
            failure_at: self.first_failed_position(),
            over: match self.objects.over.as_ref() {
                Some(Ok(over)) => Ok(over),
                Some(Err(miss)) => Err(miss),
                None => Err(&missing),
            },
            descend: &descend,
            record: &record,
        })
    }

    /// FR-330's report of a `Finite` snapshot trace from the stream's
    /// outcome: the first failed admission, then a `over` that did not
    /// resolve, then the stream's verdict with its counterexample and, for a
    /// violation, its decisive record.
    #[implements("FR-350-AC-35")]
    pub(super) fn snapshot_finite_report(&mut self, ctx: &mut EvalContext<'_>) -> ClauseRunReport {
        let finish = |disposition: ClauseDisposition| ClauseRunReport {
            binding: None,
            basis: match &disposition {
                ClauseDisposition::Temporal(verdict) => verdict.basis(),
                _ => SettlementBasis::Unavailable,
            },
            consequent_source_events: if disposition.truth().is_some() {
                ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
            } else {
                ConsequentSourceEvents::Unavailable
            },
            disposition,
            usage: ClauseRunUsage::default(),
            ..super::pending_report()
        };
        if let Some(at) = self.first_failed_position() {
            let Some(failure) = self.objects.failed.get(&self.position_slot(at)) else {
                return finish(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "clause-state",
                        "snapshot-failure-has-a-stable-slot",
                    ),
                ));
            };
            let mut report = finish(ClauseDisposition::Admit(failure.clone()));
            report.refused_at = Some(at);
            return report;
        }
        let over = match (self.objects.over.as_ref(), self.open.over.as_ref()) {
            (Some(Ok(over)), _) => over,
            (Some(Err(miss)), Some(object)) => return finish(miss.disposition(object)),
            (None, _) | (Some(Err(_)), None) => {
                return finish(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "clause-state",
                        "snapshot-state-resolves-over",
                    ),
                ));
            }
        };
        // The slot owns the deciding report; reading the next snapshot can
        // still refuse admission or emit new breach statuses.
        if self.stream_following {
            return finish(ClauseDisposition::Temporal(TemporalVerdict::Pending));
        }
        let result = match &mut self.stream {
            Some(stream) => stream.outcome(ctx),
            None => Err(fsl_eval::temporal::TemporalRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "clause-state",
                    "snapshot-state-has-its-stream",
                ),
            )),
        };
        let read = match self.objects.stop.map(|at| (at, self.tape.entry(at))) {
            Some((at, Some(TapeEntry::Object(environment)))) => {
                read_object_stop(self.package, self.node, (environment, over), at, ctx)
            }
            _ => fsl_eval::temporal::SampleStop::default(),
        };
        let inactive = self.stream.as_ref().is_some_and(ClauseStream::inactive)
            && matches!(
                result,
                Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(
                    fsl_eval::temporal::TemporalOutcome::Holds
                ))
            );
        let monitor = self.monitor_prefix(read.undefined.as_ref().map(|value| value.position.index()));
        let observed = ObservedRun {
            inactive,
            result,
            stopped: read.stopped,
            undefined: read.undefined,
            decisive: None,
            captures: Vec::new(),
        };
        let mut report = streamed_sample_report(
            self.package,
            self.open.sources,
            self.node,
            observed,
            ClauseRunUsage::default(),
            ctx,
            monitor,
            || TraceInput::Finite(self.retained_evidence(0).map(|p| p.reference.clone()).collect()),
        );
        if let ClauseDisposition::Temporal(TemporalVerdict::Violated { at }) = report.disposition {
            let search = if let Some(atom) = self
                .snapshot_origin_atom()
                .filter(|_| self.identity_base > 0)
            {
                (self.identity_base..self.position_count())
                    .find(|position| match self.tape.entry(*position) {
                        Some(TapeEntry::Read(letter)) => letter.atom(atom.index()) == Some(TapeReading::False),
                        _ => false,
                    })
                    .map(|position| Ok(Some(DecisiveAtom {
                        atom,
                        position: fsl_eval::temporal::TemporalPosition::new(position),
                    })))
            } else {
                self.descend(at, self.position_count(), None, ctx)
                    .and_then(|run| run.decisive)
            };
            let provision = DocumentProvision::new();
            let run = self.compiled(&provision, ctx.bounds());
            let (disposition, counterexample, decisive) = with_decisive_by(
                search,
                report.disposition,
                report.counterexample.take(),
                |atom, ctx| self.record(&run, atom, ctx),
                ctx,
            );
            let mut decided = finish(disposition);
            decided.counterexample = counterexample;
            decided.decisive = decisive;
            decided.refused_at = report.refused_at;
            report = decided;
        }
        report
    }
}

impl ClauseState<'_> {
    /// Read back position `index` of a snapshot state's bytes: its letter, or
    /// its environment admitted again from the snapshot the bytes hold.
    #[implements("FR-350-AC-35")]
    pub(super) fn restore_snapshot_position(
        &mut self,
        index: u64,
        reference: &DocumentRef,
        document: Option<String>,
        letter: &serde_json::Value,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        let mut admitted = match document {
            Some(text) => {
                let bytes = text.into_bytes();
                let admitted = self.admit_snapshot(reference, &bytes, ctx)?;
                let slot = self.position_slot(index);
                self.objects.bytes.insert(slot, bytes);
                Some(admitted)
            }
            None => None,
        };
        let failure =
            if let Some(environment) = admitted.as_ref().and_then(|result| result.as_ref().ok()) {
                if index == 0 {
                    if let Some(over) = self.open.over.as_ref() {
                        let provision = DocumentProvision::new();
                        self.objects.over = Some(carried_over(
                            ctx,
                            resolve_over(
                                &self.compiled(&provision, ctx.bounds()),
                                &self.node.clause().over().1,
                                over,
                                Some(environment),
                                ctx,
                            ),
                        )?);
                    }
                    None
                } else if !letter.is_null() && matches!(self.objects.over.as_ref(), Some(Ok(_))) {
                    if let Some(over) = self.open.over.as_ref() {
                        let provision = DocumentProvision::new();
                        carried_failure(
                            ctx,
                            complete_population_over_failure(
                                &self.compiled(&provision, ctx.bounds()),
                                &self.node.clause().over().1,
                                over,
                                environment,
                                ctx,
                            ),
                        )?
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            };
        if let Some(failure) = failure {
            admitted = Some(Err(failure));
        }
        let entry = match (letter, admitted) {
            (serde_json::Value::Null, Some(Ok(environment))) => {
                TapeEntry::Object(Box::new(environment))
            }
            (serde_json::Value::Null, _) => return Err(mismatch()),
            (letter, admitted) => {
                if let Some(Err(failure)) = admitted {
                    let slot = self.position_slot(index);
                    self.objects.failed.insert(slot, failure);
                }
                TapeEntry::Read(super::letter_of(letter).ok_or_else(mismatch)?)
            }
        };
        self.tape.push(entry);
        Ok(())
    }

    /// Read back what a snapshot state's bytes carry besides its positions:
    /// `over`, resolved again at position 0, the stream and the position at
    /// which its reading stopped, read again; and a `Finite` trace's report.
    pub(super) fn restore_snapshot(
        &mut self,
        carried: &str,
        stop: Option<u64>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        if self.objects.failed.is_empty() {
            let readmitted;
            let environment = match self.tape.entry(0) {
                Some(TapeEntry::Object(environment)) => Some(&**environment),
                _ => match (
                    self.seen.first(),
                    self.objects.bytes.get(&self.position_slot(0)),
                ) {
                    (Some(first), Some(bytes)) => {
                        readmitted = self
                            .admit_snapshot(&first.reference, bytes, ctx)?
                            .map_err(|_| mismatch())?;
                        Some(&readmitted)
                    }
                    _ => None,
                },
            };
            if let (Some(environment), Some(over)) = (environment, self.open.over.as_ref()) {
                let provision = DocumentProvision::new();
                let resolved = resolve_over(
                    &self.compiled(&provision, ctx.bounds()),
                    &self.node.clause().over().1,
                    over,
                    Some(environment),
                    ctx,
                );
                self.objects.over = Some(carried_over(ctx, resolved)?);
            }
        }
        if self.stream.is_some() {
            let mut stream = ClauseStream::from_state(self.node.clause(), carried.as_bytes(), ctx)
                .map_err(refusal::stream)?
                .ok_or_else(mismatch)?;
            if let (Some(at), Some(Ok(over))) = (stop, self.objects.over.as_ref()) {
                if let Some(TapeEntry::Object(environment)) = self.tape.entry(at) {
                    let read =
                        read_object_stop(self.package, self.node, (environment, over), at, ctx);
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
                }
            }
            self.stream = Some(stream);
        }
        self.objects.stop = stop;
        Ok(())
    }
}
