// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-122 (ADR-013 O-25 to O-27): [`replay_state_clause`], the replay
//! facade's entry for a state-clause counterexample.
//!
//! It checks the request's `state_clause` replay target against the
//! envelope's, recompiles the request's package by FR-098's rules
//! ([`recompile`]), resolves the target by name in the recompiled package,
//! refuses
//! an envelope whose clause node or `claim` occurrence is not the
//! recompiled clause's, or whose observation form is not the clause kind's,
//! before any admission, then admits the observation by FR-106 from the
//! byte provision and evaluates the clause once by FR-107 -- the very
//! evaluation `run_clause`'s `Clause` selection runs (FR-109) -- and
//! settles an FR-072 result on the envelope's arm.

use super::CarriedStop;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_replay_base::request::ByteProvisionExt as _;
use fsl_replay_certificate_check::execute::refusal::causes::ClauseIdentityMismatch;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationForm, OutOfRange,
    PostStateRange, Provisions,
};
use ix_trace_rs::implements;

use super::ClauseDisposition;
use super::{check_clause_admitted, ClauseCheck, CompiledRun};
use filament_exact::{Bounds, Cancel};
use filament_semantic_value::catalog::Category;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::source::Source;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::identity::DefinitionSourceRef;
use fsl_replay_base::result::StateClauseCounterexample;
use fsl_replay_base::result::{
    EvaluatedValue, InputArmResult, ReplayResult, ReplayResultVerdict, SeparatingWitnessRecord,
    WitnessArmResult, WitnessCheck, WitnessFailure,
};
use fsl_replay_base::target::{ReplayEntry, TargetMember};
use fsl_replay_base::witness::EnvelopeSource;
use fsl_replay_base::witness::WitnessEnvelope;
use fsl_replay_certificate_check::execute::recompile::{request_limits, Recompiled};
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_replay_certificate_check::execute::recompile::recompile_under_published_limits;
use fsl_replay_engine::execute::{
    check_envelope_target, clone_witness_with_funding, separate,
    separating_records_equal_with_funding, settle_separation, wrong_target,
};
use fsl_replay_spine::spine::{CallOutcome, CallValue};

/// FR-122 Outputs: an FR-072 result on the envelope's arm, with the
/// identities the replay kept: the source unit's reference, the
/// package name, the request's `state_clause` and the payload's observation
/// (for a pre-call observation, its self object and parameter values), the envelope's
/// clause node and occurrence key (each equal to the recompiled one, or the
/// replay refused), and every document admission read.
#[derive(Debug)]
pub struct StateClauseReplayResult {
    result: ReplayResult,
    source: DefinitionSourceRef,
    package_name: LibraryName,
    clause: fsl_foundation::QualifiedName,
    clause_node: NodeKey,
    occurrence_key: OccurrenceKey,
    observation: ClauseSelectionInput,
    documents: Vec<DocumentRef>,
    range_violations: Vec<OutOfRange>,
}

/// The shared FR-122 state-clause request path through one admitted clause
/// evaluation. FR-269's public derivation entry consumes the same checked
/// evaluation and derived record as replay.
pub(crate) struct PreparedStateClause {
    pub(crate) target: fsl_foundation::QualifiedName,
    pub(crate) source: DefinitionSourceRef,
    pub(crate) compiled: Recompiled,
    pub(crate) sources: Vec<Source>,
    pub(crate) selection: ClauseSelection,
    pub(crate) check: ClauseCheck,
    pub(crate) output_admission: OutputAdmission,
}

impl StateClauseReplayResult {
    /// The FR-072 result, on the envelope's arm.
    pub fn result(&self) -> &ReplayResult {
        &self.result
    }
    /// Consumes the envelope and returns its FR-072 result.
    #[implements("FR-122-AC-1")]
    pub fn into_result(self) -> ReplayResult {
        self.result
    }
    /// The recompiled source unit's caller-named reference.
    pub fn source(&self) -> &DefinitionSourceRef {
        &self.source
    }
    /// The recompiled package's name.
    pub fn package_name(&self) -> &LibraryName {
        &self.package_name
    }
    /// The request's `state_clause`.
    pub fn clause(&self) -> &fsl_foundation::QualifiedName {
        &self.clause
    }
    /// The envelope's clause node.
    pub fn clause_node(&self) -> &NodeKey {
        &self.clause_node
    }
    /// The envelope's occurrence key: the clause's `claim` occurrence.
    pub fn occurrence_key(&self) -> &OccurrenceKey {
        &self.occurrence_key
    }
    /// The payload's observation. A pre-call observation holds the self
    /// object and the parameter values the replay evaluated the clause
    /// over.
    pub fn observation(&self) -> &ClauseSelectionInput {
        &self.observation
    }
    /// The identity and digest of every document admission read, in read
    /// order: the current or pre-call snapshot, or the invocation and then
    /// its pre snapshot and, for a postcondition, its post snapshot.
    pub fn documents(&self) -> &[DocumentRef] {
        &self.documents
    }
    /// FR-122's range violations: every integer the post snapshot holds
    /// outside its field's declared range, each naming the object and
    /// field, the declared range and the exact observed value, in walk
    /// order. Empty when the post snapshot is in range or the observation
    /// has no post snapshot.
    pub fn range_violations(&self) -> &[OutOfRange] {
        &self.range_violations
    }
}

/// FR-122: replay `envelope`'s state-clause counterexample. `wire` is
/// FR-098's request, supplying the package reference, byte provision and
/// limits and the `state_clause` replay target that selects the clause; its
/// replay source is FR-098's function-replay member, which a state-clause
/// replay does not read: its result arm is the envelope's.
///
/// Refuses, with no partial result, when the request does not decode, then
/// (before recompiling, in this order) when the request's target is not
/// `state_clause` and when the envelope's target differs from the request's,
/// then by FR-098's rules (in FR-098's order), when the recompiled
/// when the request's `state_clause`
/// names no state clause, when the envelope's clause node or occurrence key is stale, when the
/// observation's form is not the clause kind's (each before any
/// admission), and when FR-106 admission fails. The counterexample refuted
/// the clause, so the proved verdict is `violation`: `false` reproduces;
/// `true` is `inconclusive`, `Verdicts`; an evaluation that completed no
/// value is `inconclusive`, `NoValue`. A postcondition's post snapshot is
/// the subject's output: an integer in it outside its declared range is
/// admitted exactly and is itself the witness of a violation, so the
/// replay reproduces a violation whatever the clause does over the exact
/// value (its boolean, a refusal, an exhausted budget or a fault), and
/// [`StateClauseReplayResult::range_violations`] names each one.
///
/// Admission and the domain package re-normalization run under the request's
/// `stage_limits` entries for their settings, or their published defaults.
/// The request's value limits and `cancel` bound the run. A stop the evaluator
/// reaches settles with its record. A value or storage stop outside it is
/// carried as [`ReplayRefusal::Stopped`] unless a range violation was already
/// found. A deadline or a cancellation outside it is always
/// [`ReplayRefusal::Stopped`], never a verdict.
#[implements("FR-122-AC-1", "FR-122-AC-2", "FR-122-AC-7")]
pub(crate) fn replay_state_clause(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let bounds = ctx.bounds();
    let PreparedStateClause {
        target,
        source,
        compiled,
        sources,
        selection,
        mut check,
        mut output_admission,
    } = prepare_state_clause(
        request,
        packages,
        envelope,
        replay_limits,
        bounds,
        ctx,
    )?;
    let package_name = compiled.package.clone();
    let payload = envelope.family_payload();

    let fault = |invariant| {
        Err(ReplayRefusal::Fault(InternalFault::new(
            "replay", invariant,
        )))
    };
    // FR-106 check 6.5: a post-state integer outside its declared range is
    // the witness of a violation of the operation's contract, whatever the
    // clause does over the exact value.
    let range_violations: Vec<OutOfRange> = check
        .observations
        .as_ref()
        .and_then(|observed| observed.post.as_ref())
        .map(|post| post.out_of_range.clone())
        .unwrap_or_default();
    // A stop the check carried is the replay's refusal, never a verdict,
    // except a bound reached after admission found a range violation: that
    // violation is still reported, with the stop's record (FR-122).
    let carried = match check.report.disposition.take_stop(&ctx) {
        None => None,
        Some(Ok(record))
            if !range_violations.is_empty()
                && !fsl_foundation::stop_record::is_interruption(&record) =>
        {
            Some(*record)
        }
        Some(Ok(record)) => return Err(ReplayRefusal::Stopped(record)),
        Some(Err(refusal)) => {
            return Err(match *refusal {
                fsl_replay_spine::spine::RunRefusal::Fault(fault) => ReplayRefusal::Fault(fault),
                refusal => ReplayRefusal::PackageEvidence(Box::new(refusal)),
            });
        }
    };
    // FR-122-AC-2: a stop the evaluator settled keeps its record.
    let stop = carried.clone().or_else(|| match &check.report.disposition {
        ClauseDisposition::Evaluate(CallOutcome::Incomplete(incomplete)) => {
            Some(incomplete.stop.clone())
        }
        _ => None,
    });
    let (replayed, value) = match &mut check.report.disposition {
        // The stop was taken out of the disposition above.
        _ if carried.is_some() => (Category::Incomplete, None),
        // The violation stands even when the clause's own evaluation broke
        // on the exact value: only the clause's outcome is lost.
        ClauseDisposition::EvaluateFault(_) if !range_violations.is_empty() => {
            (Category::Inconclusive, None)
        }
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(holds))) => (
            if *holds {
                Category::Success
            } else {
                Category::Violation
            },
            Some(EvaluatedValue::Boolean(*holds)),
        ),
        // FR-104: a state clause's body is Boolean.
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Integer(_))) => {
            return fault("state-clause-completes-a-boolean");
        }
        ClauseDisposition::Evaluate(CallOutcome::Completed(
            CallValue::Reference(_) | CallValue::Written(_),
        )) => return fault("state-clause-completes-a-boolean"),
        ClauseDisposition::Evaluate(CallOutcome::Refused(_)) => (Category::Refusal, None),
        ClauseDisposition::Evaluate(
            CallOutcome::Incomplete(_)
            | CallOutcome::FamilyIncomplete(_)
            | CallOutcome::RelationshipIncomplete(_)
            | CallOutcome::RelationshipLimit(_),
        ) => (Category::Incomplete, None),
        // O-16's `undefined` row is not a proof category (as in FR-098).
        ClauseDisposition::Evaluate(CallOutcome::Undefined { .. }) => {
            (Category::Inconclusive, None)
        }
        ClauseDisposition::Admit(_) | ClauseDisposition::SnapshotAdmission { .. } => {
            return Err(ReplayRefusal::Admission(
                check
                    .report
                    .disposition
                    .take_admission()
                    .expect("matched admission disposition"),
            ));
        }
        ClauseDisposition::EvaluateFault(_) => {
            return Err(ReplayRefusal::Fault(
                check
                    .report
                    .disposition
                    .take_fault()
                    .expect("matched fault disposition"),
            ))
        }
        // FR-107's `UnknownClause`: the clause was resolved by name above,
        // so a clause the evaluation cannot name is a broken invariant.
        ClauseDisposition::MissingName { .. } => return fault("state-clause-resolved-by-name"),
        // `check_clause` reports only admission or evaluation: the compile
        // and selection stages are behind it, and a clause run takes no
        // argument and checks no frame.
        ClauseDisposition::UseSource { .. }
        | ClauseDisposition::ConsumingSlot { .. }
        | ClauseDisposition::Compile(_)
        | ClauseDisposition::UnknownLanguage { .. }
        | ClauseDisposition::ExtractionClauseCount { .. }
        | ClauseDisposition::NotAPredicate { .. }
        | ClauseDisposition::ArgumentRefusal(_)
        | ClauseDisposition::Temporal(_)
        | ClauseDisposition::PackageAdmission(_)
        | ClauseDisposition::TemporalRefusal(_)
        | ClauseDisposition::TraceRefused(_)
        | ClauseDisposition::ProgressContradiction(_)
        | ClauseDisposition::FrameViolation(_)
        | ClauseDisposition::OperationContractViolation(_)
        | ClauseDisposition::TemporalValuation(_) => {
            return fault("clause-check-reports-admission-or-evaluation");
        }
    };
    if !range_violations.is_empty() {
        let result = match envelope.source() {
            EnvelopeSource::Witness(_) => {
                ReplayResult::Witness(WitnessArmResult::settle_range_violation(value, Vec::new()))
            }
            EnvelopeSource::Input(_) => {
                ReplayResult::Input(InputArmResult::settle_range_violation(value, Vec::new()))
            }
            EnvelopeSource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
        };
        return Ok(StateClauseReplayResult {
            result: with_stop(result, stop),
            source: source.clone(),
            package_name: package_name.clone(),
            clause: target.clone(),
            clause_node: envelope.clause_node().clone(),
            occurrence_key: envelope.occurrence_key().clone(),
            observation: payload.observation.clone(),
            documents: check.documents,
            range_violations,
        });
    }
    let proved = ReplayResultVerdict::from_category(Category::Violation);
    // FR-268: an agreeing verdict compares the payload's record with the
    // re-derived one, then checks the record separates the clause.
    let witness = if value == Some(EvaluatedValue::Boolean(false)) {
        compare_witness(
            compiled.checked.package(),
            &selection.name,
            &mut check,
            payload.witness.as_ref(),
            &sources,
            ctx,
            &mut output_admission,
        )?
    } else {
        WitnessCheck::Agrees(None)
    };
    let result = match envelope.source() {
        EnvelopeSource::Witness(_) => ReplayResult::Witness(WitnessArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            witness,
            Vec::new(),
        )),
        EnvelopeSource::Input(_) => ReplayResult::Input(InputArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            witness,
            Vec::new(),
        )),
        EnvelopeSource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
    };
    Ok(StateClauseReplayResult {
        result: with_stop(result, stop),
        source,
        package_name,
        clause: target.clone(),
        clause_node: envelope.clause_node().clone(),
        occurrence_key: envelope.occurrence_key().clone(),
        observation: payload.observation.clone(),
        documents: check.documents,
        range_violations: Vec::new(),
    })
}

/// `result` carrying the record of the stop its evaluation reached.
fn with_stop(
    result: ReplayResult,
    stop: Option<fsl_foundation::stop_record::StopRecord>,
) -> ReplayResult {
    let Some(stop) = stop else { return result };
    match result {
        ReplayResult::Witness(arm) => ReplayResult::Witness(arm.with_stop(stop)),
        ReplayResult::Input(arm) => ReplayResult::Input(arm.with_stop(stop)),
        other => other,
    }
}

/// FR-122's shared request path through admission and the one state-clause
/// evaluation used by both replay and FR-269's public witness derivation.
pub(crate) fn prepare_state_clause(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &Bounds,
    ctx: &mut EvalContext<'_>,
) -> Result<PreparedStateClause, ReplayRefusal> {
    let Some(replay_target) = request.replay_target() else {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    };
    let Some(target) = replay_target.as_state_clause() else {
        return Err(wrong_target(
            replay_target,
            ReplayEntry::ReplayStateClause,
            TargetMember::StateClause,
        ));
    };
    check_envelope_target(&request, envelope.replay_target())?;
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        replay_limits,
    )?;
    let output_admission = super::output_owner(&limits.spine.package.emit());
    let compiled = recompile_under_published_limits::<fsl_package::UseEmissionBudget>(
        &request,
        packages,
        &limits,
        ctx.route(),
    )?;
    let package_name = compiled.package.clone();
    let payload = envelope.family_payload();
    let graph = compiled.checked.package().checker_record();
    // Complete-V1 declares no qualified names, so only a one-segment name
    // can resolve (as for a function).
    let clause = match target.segments() {
        [name] => graph.checked().state_clause(name.as_str()),
        _ => None,
    }
    .ok_or_else(|| ReplayRefusal::UnknownClause {
        clause: target.clone(),
        package: package_name.clone(),
    })?;
    check_identities(envelope, clause).map_err(ReplayRefusal::ClauseIdentity)?;
    let form = payload.observation.form();
    if form != expected_form(clause.kind()) {
        return Err(ReplayRefusal::WrongObservation {
            kind: clause.kind(),
            form,
        });
    }

    // Resolve the selected clause's source through the recompiled package's
    // own claim occurrence, which remains bound to its declaring unit.
    let graph = compiled.checked.package().checker_record();
    let source_region = graph
        .occurrences(ctx.bounds(), ctx.builder())
        .map_err(|stop| fsl_replay_certificate_check::model_check::replay::stop_refusal(ctx, stop))?
        .find_map(|(node, origin, location)| {
            (node == clause.identity().clone() && origin == *clause.claim())
                .then(|| graph.region(location))
                .flatten()
        })
        .ok_or_else(|| {
            ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "checked-clause-claim-has-source-region",
            ))
        })?;
    let source_reference = source_region.source();
    let source = request
        .sources()
        .iter()
        .find(|source| {
            source.authority() == source_reference.authority()
                && source.identity() == source_reference.identity()
        })
        .cloned()
        .ok_or_else(|| {
            ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "checked-clause-source-is-in-package-reference",
            ))
        })?;
    // FR-106 reads every document only from the byte provision, by its
    // identity labels.
    let documents = request.byte_provision().snapshots();
    let mut sources = Vec::with_capacity(1 + compiled.checked.libraries().len());
    sources.push(compiled.checked.source().clone());
    sources.extend(compiled.checked.libraries().iter().cloned());
    let selection = ClauseSelection {
        name: clause.name().to_owned(),
        input: payload.observation.clone(),
    };
    let run = CompiledRun {
        bounds,
        consequent_limits: None,
        packages,
        model_limits: limits.spine.model,
        provisions: Provisions {
            snapshots: &documents,
            invocations: &documents,
        },
        observation_limits: fsl_semantics::model::observation::ObservationLimits {
            post_state: PostStateRange::Witness,
            ..limits.observation
        },
        package: compiled.checked.package(),
        package_name: compiled.package.as_str(),
        sources: &sources,
        progress_capacity: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        emit: limits.spine.package.emit(),
    };
    let check = check_clause_admitted(&run, clause, &selection, ctx);
    Ok(PreparedStateClause {
        target: target.clone(),
        source,
        compiled,
        sources,
        selection,
        check,
        output_admission,
    })
}

/// FR-122: the observation form a counterexample to a clause of `kind`
/// carries. A violated precondition means the operation never ran, so its
/// observation is the pre-call state alone.
fn expected_form(kind: StateClauseKind) -> ObservationForm {
    match kind {
        StateClauseKind::Invariant | StateClauseKind::Constraint => ObservationForm::Current,
        StateClauseKind::Precondition => ObservationForm::PreCall,
        StateClauseKind::Postcondition => ObservationForm::Invocation,
    }
}

/// FR-122: the envelope's clause node, then its occurrence key, each
/// against the recompiled clause. The node goes first because the
/// occurrence key holds it. No identity is recovered from a display name.
fn check_identities(
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    clause: &CheckedStateClause,
) -> Result<(), Box<ClauseIdentityMismatch>> {
    let node = clause.identity().clone();
    if envelope.clause_node() != &node {
        return Err(Box::new(ClauseIdentityMismatch::Node {
            envelope: envelope.clause_node().clone(),
            recompiled: node,
        }));
    }
    let occurrence = OccurrenceKey::new(node, clause.claim().clone());
    if *envelope.occurrence_key() != occurrence {
        return Err(Box::new(ClauseIdentityMismatch::Occurrence {
            envelope: envelope.occurrence_key().clone(),
            recompiled: occurrence,
        }));
    }
    Ok(())
}

/// FR-268: compare the payload's record `given` with the re-derived record
/// `derived` (FSpec FR-351 identity, the deciding element under ADR-013
/// O-13), and, when both are present and equal, run the separation check
/// over `observations`, under `ctx`. A stop during the separation check is
/// carried as [`ReplayRefusal::Stopped`].
fn compare_witness(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    check: &mut ClauseCheck,
    given: Option<&SeparatingWitnessRecord>,
    sources: &[Source],
    ctx: &mut EvalContext<'_>,
    output_admission: &mut OutputAdmission,
) -> Result<WitnessCheck, ReplayRefusal> {
    let ClauseCheck {
        report,
        observations,
        ..
    } = check;
    let observations = observations.as_ref().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "evaluated-clause-was-admitted",
        ))
    })?;
    let derived = report.witness.as_ref();
    match (given, derived) {
        (None, None) => Ok(WitnessCheck::Agrees(None)),
        (None, Some(derived_record)) if derived_record.deciding_comparison.is_some() => {
            let outcome = separate(
                package,
                clause,
                observations,
                derived_record,
                sources,
                ctx,
                output_admission,
            )?;
            settle_separation(outcome, given, derived_record, ctx, output_admission)
        }
        (Some(given_record), Some(derived_record))
            if separating_records_equal_with_funding(
                given_record,
                derived_record,
                ctx,
                output_admission,
            )? =>
        {
            let outcome = separate(
                package,
                clause,
                observations,
                derived_record,
                sources,
                ctx,
                output_admission,
            )?;
            settle_separation(outcome, given, derived_record, ctx, output_admission)
        }
        _ => Ok(WitnessCheck::Disagrees {
            given: given
                .map(|record| clone_witness_with_funding(record, ctx, output_admission))
                .transpose()?
                .map(Box::new),
            derived: derived
                .map(|record| clone_witness_with_funding(record, ctx, output_admission))
                .transpose()?
                .map(Box::new),
            failure: WitnessFailure::Mismatch,
        }),
    }
}
