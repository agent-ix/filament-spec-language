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

use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationForm, OutOfRange,
    PostStateRange, Provisions,
};
use ix_trace_rs::implements;

use super::{check_envelope_target, consumed, recompile, wrong_target, ReplayRefusal};
use crate::bounds::ReplayLimits;
use crate::identity::DefinitionSourceRef;
use crate::request::{ReplayRequest, ReplayRequestWire};
use crate::result::{
    DecidingElement, EvaluatedValue, InputArmResult, ReplayResult, ReplayResultVerdict,
    SeparatingWitnessRecord, SeparationReason, SeparationRefusal, WitnessArmResult, WitnessCheck,
    WitnessFailure,
};
use crate::spine::{
    check_clause_admitted, convert_outcome, CallOutcome, CallRefusal, CallValue, ClauseCheck,
    ClauseDisposition, CompiledRun,
};
use crate::target::{ReplayEntry, TargetMember};
use crate::witness::{EnvelopeSource, StateClauseCounterexample};
use crate::WitnessEnvelope;
use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{Meter, Outcome};
use filament_semantic_value::catalog::Category;
use fsl_eval::value::{CheckedPackageEvaluation, Separation, SeparationStep, WitnessClaim};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::source::Source;
use fsl_foundation::QualifiedName;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::observation::AdmittedObservations;

/// FR-122's `stale_dependency`/`content-mismatch`: an envelope clause
/// identity that is not the recompiled clause's, naming both.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseIdentityMismatch {
    /// The clause's `state`/`state_clause` node.
    #[error(
        "the envelope names clause node {envelope} but the package recompiles it as {recompiled}"
    )]
    Node {
        /// The envelope's clause node.
        envelope: NodeKey,
        /// The recompiled clause node.
        recompiled: NodeKey,
    },
    /// The clause declaration's `claim` occurrence.
    #[error(
        "the envelope names occurrence {envelope:?} but the package recompiles it as {recompiled:?}"
    )]
    Occurrence {
        /// The envelope's occurrence key.
        envelope: OccurrenceKey,
        /// The recompiled `claim` occurrence key.
        recompiled: OccurrenceKey,
    },
}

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
    pub(crate) compiled: super::Recompiled,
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
/// The request's accounting limits build the evaluation meter.
#[implements("FR-122-AC-1")]
pub fn replay_state_clause(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let PreparedStateClause {
        target,
        source,
        compiled,
        sources,
        selection,
        check,
        mut output_admission,
    } = prepare_state_clause(wire, packages, envelope, replay_limits)?;
    let package_name = compiled.package.clone();
    let payload = envelope.family_payload();
    let ClauseCheck {
        report,
        documents: read_documents,
        observations,
        mut meter,
        stopped_call: _,
    } = check;

    let fault = |invariant| {
        Err(ReplayRefusal::Fault(InternalFault::new(
            "replay", invariant,
        )))
    };
    // FR-106 check 6.5: a post-state integer outside its declared range is
    // the witness of a violation of the operation's contract, whatever the
    // clause does over the exact value.
    let range_violations: Vec<OutOfRange> = observations
        .as_ref()
        .and_then(|observed| observed.post.as_ref())
        .map(|post| post.out_of_range.clone())
        .unwrap_or_default();
    let mut report = report;
    let (replayed, mut value) = match &mut report.disposition {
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
                report
                    .disposition
                    .take_admission()
                    .expect("matched admission disposition"),
            ));
        }
        ClauseDisposition::EvaluateFault(_) => {
            return Err(ReplayRefusal::Fault(
                report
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
        let charges = consumed(&meter);
        let result = match envelope.source() {
            EnvelopeSource::Witness(_) => ReplayResult::Witness(
                WitnessArmResult::settle_range_violation(value, Vec::new(), charges),
            ),
            EnvelopeSource::Input(_) => ReplayResult::Input(
                InputArmResult::settle_range_violation(value, Vec::new(), charges),
            ),
            EnvelopeSource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
        };
        return Ok(StateClauseReplayResult {
            result,
            source: source.clone(),
            package_name: package_name.clone(),
            clause: target.clone(),
            clause_node: envelope.clause_node().clone(),
            occurrence_key: envelope.occurrence_key().clone(),
            observation: payload.observation.clone(),
            documents: read_documents,
            range_violations,
        });
    }
    let proved = ReplayResultVerdict::from_category(Category::Violation);
    // FR-268: an agreeing verdict compares the payload's record with the
    // re-derived one, then checks the record separates the clause.
    let witness = if value == Some(EvaluatedValue::Boolean(false)) {
        let observations = observations.as_ref().ok_or_else(|| {
            ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "evaluated-clause-was-admitted",
            ))
        })?;
        match compare_witness(
            compiled.checked.package(),
            &selection.name,
            observations,
            payload.witness.as_ref(),
            report.witness.as_ref(),
            &sources,
            &mut meter,
            &mut output_admission,
        )? {
            Some(check) => check,
            // An exhausted meter during the separation check settles
            // `NoValue`, as an exhausted evaluation does (FR-268).
            None => {
                value = None;
                WitnessCheck::Agrees(None)
            }
        }
    } else {
        WitnessCheck::Agrees(None)
    };
    let charges = consumed(&meter);
    let result = match envelope.source() {
        EnvelopeSource::Witness(_) => ReplayResult::Witness(WitnessArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            witness,
            Vec::new(),
            charges,
        )),
        EnvelopeSource::Input(_) => ReplayResult::Input(InputArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            witness,
            Vec::new(),
            charges,
        )),
        EnvelopeSource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
    };
    Ok(StateClauseReplayResult {
        result,
        source,
        package_name,
        clause: target.clone(),
        clause_node: envelope.clause_node().clone(),
        occurrence_key: envelope.occurrence_key().clone(),
        observation: payload.observation.clone(),
        documents: read_documents,
        range_violations: Vec::new(),
    })
}

/// FR-122's shared request path through admission and the one state-clause
/// evaluation used by both replay and FR-269's public witness derivation.
pub(crate) fn prepare_state_clause(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
) -> Result<PreparedStateClause, ReplayRefusal> {
    let request = ReplayRequest::decode(wire, replay_limits)?;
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
    let limits = super::request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    let output_admission = OutputAdmission::new(OutputAdmissionLimits {
        work_units: request.accounting_limits().work_units,
        output_bytes: limits.spine.package.emit().output_bytes,
    });
    let compiled = recompile(&request, packages, &limits)?;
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
        .occurrences()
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
        accounting: request.accounting_limits(),
        package: compiled.checked.package(),
        package_name: compiled.package.as_str(),
        sources: &sources,
        progress_capacity: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        emit: limits.spine.package.emit(),
    };
    let check = check_clause_admitted(&run, clause, &selection);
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
/// over `observations`, charged to `meter`. `Ok(None)` when the meter is
/// exhausted during the separation check.
fn compare_witness(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    given: Option<&SeparatingWitnessRecord>,
    derived: Option<&SeparatingWitnessRecord>,
    sources: &[Source],
    meter: &mut Meter,
    output_admission: &mut OutputAdmission,
) -> Result<Option<WitnessCheck>, ReplayRefusal> {
    match (given, derived) {
        (None, None) => Ok(Some(WitnessCheck::Agrees(None))),
        (None, Some(derived_record)) if derived_record.deciding_comparison.is_some() => {
            let outcome = separate(
                package,
                clause,
                observations,
                derived_record,
                sources,
                meter,
                output_admission,
            )?;
            settle_separation(outcome, given, derived_record, output_admission)
        }
        (Some(given_record), Some(derived_record))
            if separating_records_equal_with_funding(
                given_record,
                derived_record,
                output_admission,
            )? =>
        {
            let outcome = separate(
                package,
                clause,
                observations,
                derived_record,
                sources,
                meter,
                output_admission,
            )?;
            settle_separation(outcome, given, derived_record, output_admission)
        }
        _ => Ok(Some(WitnessCheck::Disagrees {
            given: given
                .map(|record| clone_witness_with_funding(record, output_admission))
                .transpose()?
                .map(Box::new),
            derived: derived
                .map(|record| clone_witness_with_funding(record, output_admission))
                .transpose()?
                .map(Box::new),
            failure: WitnessFailure::Mismatch,
        })),
    }
}

pub(crate) fn separating_records_equal_with_funding(
    left: &SeparatingWitnessRecord,
    right: &SeparatingWitnessRecord,
    owner: &mut OutputAdmission,
) -> Result<bool, ReplayRefusal> {
    let operands_equal = match (&left.operands, &right.operands) {
        (Some(left), Some(right)) => {
            crate::result::same_element(&left[0], &right[0])
                && crate::result::same_element(&left[1], &right[1])
        }
        (None, None) => true,
        _ => false,
    };
    if left.quantifier != right.quantifier
        || left.deciding_comparison != right.deciding_comparison
        || !operands_equal
        || left.decision_path != right.decision_path
        || left.deciding_element != right.deciding_element
        || left.index != right.index
        || left.trace_position != right.trace_position
    {
        return Ok(false);
    }
    fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
        &left.value_path,
        &right.value_path,
        owner,
    )
    .map_err(ReplayRefusal::RuntimeValuePathComparison)
}

/// FR-269: the witness check of a matching `record` whose separation check
/// ended `outcome`: it agrees when the check holds, disagrees naming the
/// failing step and reason when it fails, and `None` when the meter was
/// exhausted.
pub(crate) fn settle_separation(
    outcome: SeparationOutcome,
    given: Option<&SeparatingWitnessRecord>,
    record: &SeparatingWitnessRecord,
    output_admission: &mut OutputAdmission,
) -> Result<Option<WitnessCheck>, ReplayRefusal> {
    match outcome {
        SeparationOutcome::Holds => Ok(Some(WitnessCheck::Agrees(Some(Box::new(
            clone_witness_with_funding(record, output_admission)?,
        ))))),
        SeparationOutcome::Failed(step, reason) => Ok(Some(WitnessCheck::Disagrees {
            given: given
                .map(|record| clone_witness_with_funding(record, output_admission))
                .transpose()?
                .map(Box::new),
            derived: Some(Box::new(clone_witness_with_funding(
                record,
                output_admission,
            )?)),
            failure: WitnessFailure::Separation { step, reason },
        })),
        SeparationOutcome::Exhausted => Ok(None),
    }
}

pub(crate) fn clone_witness_with_funding(
    record: &SeparatingWitnessRecord,
    output_admission: &mut OutputAdmission,
) -> Result<SeparatingWitnessRecord, ReplayRefusal> {
    let path_step_bytes = record
        .value_path
        .steps
        .len()
        .saturating_mul(std::mem::size_of::<
            filament_semantic_value::value_path::ValuePathStep,
        >());
    let decision_path_bytes = record.decision_path.as_ref().map_or(0, |path| {
        path.len()
            .saturating_mul(std::mem::size_of::<OccurrenceKey>())
    });
    let operand_bytes = record.operands.as_ref().map_or(0, |operands| {
        crate::result::value_bytes(&operands[0])
            .saturating_add(crate::result::value_bytes(&operands[1]))
    });
    let requested = std::mem::size_of::<SeparatingWitnessRecord>()
        .saturating_add(record.measured_bytes())
        .saturating_add(path_step_bytes)
        .saturating_add(decision_path_bytes)
        .saturating_add(operand_bytes);
    output_admission
        .admit_output_materialization(requested)
        .map_err(|failure| {
            ReplayRefusal::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    failure,
                ),
            )
        })?;
    Ok(record.clone())
}

/// FR-268's separation check, settled: it holds, it fails at a step for a
/// reason (FR-269), or the meter was exhausted (`NoValue`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SeparationOutcome {
    /// Every step passed.
    Holds,
    /// The step failed, for the reason.
    Failed(SeparationStep, SeparationReason),
    /// The meter was exhausted during a step.
    Exhausted,
}

/// FR-268: run the separation check of `record` over the state clause
/// named `clause` and its admitted `observations`, charged to `meter`, and
/// settle the answer: an `undefined` step evaluation as
/// `UndefinedEvaluation` naming the expression and its reason, a refused
/// one as its refusal record, an exhausted meter as
/// [`SeparationOutcome::Exhausted`].
pub(crate) fn separate(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    record: &SeparatingWitnessRecord,
    sources: &[Source],
    meter: &mut Meter,
    output_admission: &mut OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    if record.deciding_comparison.is_some() {
        return separate_comparison(
            package,
            clause,
            observations,
            record,
            meter,
            output_admission,
        );
    }
    // A state clause's record always carries its index (ADR-031 SW-5);
    // a record without one names no element to check.
    let Some(index) = record.index else {
        return Ok(SeparationOutcome::Failed(
            SeparationStep::Element,
            SeparationReason::Unmet,
        ));
    };
    let qualified =
        QualifiedName::unqualified(clause).map_err(|_| fault("state-clause-name-qualifies"))?;
    // A state clause's record always names its quantifier and a kernel value.
    let (Some(quantifier), DecidingElement::Value(element)) =
        (&record.quantifier, &record.deciding_element)
    else {
        return Ok(SeparationOutcome::Failed(
            SeparationStep::Element,
            SeparationReason::Unmet,
        ));
    };
    let claim = WitnessClaim {
        quantifier,
        element,
        index,
        value_path: &record.value_path,
    };
    let separation = match package.check_separation(&qualified, observations, claim, meter) {
        Ok(separation) => separation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        // Separation evaluates the checked package through the interpreter;
        // it has no host-body registration path.
        Err(CallFailure::Body(_)) => unreachable!("separation registers no host bodies"),
        Err(CallFailure::Storage { parameter, failure }) => {
            return Err(ReplayRefusal::Storage {
                position: parameter,
                failure,
            });
        }
        // The clause was resolved by name and admitted for that clause.
        Err(CallFailure::Input(_)) => {
            return Err(fault("separation-check-over-the-admitted-clause"));
        }
        // This state-clause path selects no protocol node or supplied binder;
        // checked-package protocol admission cannot be produced here.
        Err(CallFailure::Admission(_)) => {
            return Err(fault("separation-check-has-no-protocol-slot-admission"));
        }
        // This meter holds no `Cancel` handle, so no charge is cancelled.
        Err(CallFailure::Cancelled(_)) => return Err(fault("cancelled-without-a-handle")),
        // Clause separation admits no supplied-value argument: the admission
        // phase never runs here.
        Err(CallFailure::Supplied(_) | CallFailure::UnsupportedHelper(_)) => {
            return Err(fault("separation-check-runs-no-supplied-phase"));
        }
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        Err(CallFailure::Unsupported(_) | CallFailure::Limit(_)) => {
            return Err(fault("interpreter-returns-no-prepare-refusal"));
        }
    };
    match separation {
        Separation::Holds => Ok(SeparationOutcome::Holds),
        Separation::Unmet(step) => Ok(SeparationOutcome::Failed(step, SeparationReason::Unmet)),
        Separation::Stopped(step, evaluation) => {
            stopped_reason(*evaluation, package.checker_record(), sources).map(
                |reason| match reason {
                    Some(reason) => SeparationOutcome::Failed(step, reason),
                    None => SeparationOutcome::Exhausted,
                },
            )
        }
    }
}

/// FR-268's comparison-record separation check. It re-evaluates the pure
/// claim over the admitted observation and compares the derived path, both
/// operands and the comparison result to the record.
fn separate_comparison(
    package: &fsl_package::CheckedPackage,
    clause: &str,
    observations: &AdmittedObservations,
    record: &SeparatingWitnessRecord,
    meter: &mut Meter,
    output_admission: &mut OutputAdmission,
) -> Result<SeparationOutcome, ReplayRefusal> {
    let failed = |step| SeparationOutcome::Failed(step, SeparationReason::Unmet);
    if record.quantifier.is_some()
        || record.index.is_some()
        || record.trace_position.is_some()
        || record.operands.is_none()
        || record
            .decision_path
            .as_ref()
            .is_none_or(|path| path.is_empty())
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    let name = QualifiedName::unqualified(clause).map_err(|_| {
        ReplayRefusal::Fault(InternalFault::new("replay", "state-clause-name-qualifies"))
    })?;
    let evaluation = match package.evaluate_clause(&name, observations, meter) {
        Ok(evaluation) => evaluation,
        Err(CallFailure::Fault(fault)) => return Err(ReplayRefusal::Fault(fault)),
        Err(_) => return Ok(failed(SeparationStep::Domain)),
    };
    if matches!(
        evaluation.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Incomplete(_))
    ) {
        return Ok(SeparationOutcome::Exhausted);
    }
    let Some(declaration) = package.checked().state_clause(clause) else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "separation-check-resolves-state-clause",
        )));
    };
    let derived = crate::witness::derive_separating_witness(
        package.checker_record(),
        declaration,
        &evaluation,
    )
    .map_err(ReplayRefusal::Fault)?;
    let Some(expected) = derived.and_then(|derived| derived.record) else {
        return Ok(failed(SeparationStep::Domain));
    };
    if record.deciding_comparison != expected.deciding_comparison
        || record.decision_path != expected.decision_path
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    if !fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
        &record.value_path,
        &expected.value_path,
        output_admission,
    )
    .map_err(ReplayRefusal::RuntimeValuePathComparison)?
    {
        return Ok(failed(SeparationStep::Quantifier));
    }
    let (Some(given_operands), Some(expected_operands)) = (&record.operands, &expected.operands)
    else {
        return Ok(failed(SeparationStep::Element));
    };
    if !crate::result::same_element(&given_operands[0], &expected_operands[0])
        || !crate::result::same_element(&given_operands[1], &expected_operands[1])
    {
        return Ok(failed(SeparationStep::Element));
    }
    if record.deciding_element != expected.deciding_element {
        return Ok(failed(SeparationStep::Body));
    }
    Ok(SeparationOutcome::Holds)
}

/// FR-269: why a separation-check evaluation that completed no value
/// fails its step; `None` for an exhausted meter, which is not a witness
/// failure.
#[implements("FR-090-AC-27")]
pub(crate) fn stopped_reason(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    sources: &[Source],
) -> Result<Option<SeparationReason>, ReplayRefusal> {
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    let location = evaluation.location.clone();
    let outcome =
        convert_outcome(evaluation, graph, sources).map_err(|refusal| match *refusal {
            crate::spine::RunRefusal::Fault(fault) => ReplayRefusal::Fault(fault),
            _ => fault("separation-evaluation-maps-to-an-outcome"),
        })?;
    Ok(match outcome {
        CallOutcome::FamilyIncomplete(cause) => {
            return Err(ReplayRefusal::FamilyIncomplete(Box::new(cause)));
        }
        CallOutcome::Incomplete(_)
        | CallOutcome::RelationshipIncomplete(_)
        | CallOutcome::RelationshipLimit(_) => None,
        CallOutcome::Undefined { reason, .. } => Some(SeparationReason::UndefinedEvaluation {
            expression: location.ok_or_else(|| fault("undefined-evaluation-is-located"))?,
            cause: reason.to_owned(),
        }),
        CallOutcome::Refused(refusal) => {
            Some(SeparationReason::Refused(separation_refusal(refusal)))
        }
        CallOutcome::Completed(_) => return Err(fault("stopped-evaluation-completes-no-value")),
    })
}

/// Convert one evaluated-call refusal to its public separation record.
/// Shared by the separation check and the FR-269 derivation entry so both
/// preserve the same code, cause and fields.
pub(crate) fn separation_refusal(refusal: CallRefusal) -> SeparationRefusal {
    let (code, fields) = match refusal {
        CallRefusal::Record { code, fields, .. } => (code, fields),
        CallRefusal::Family { code, .. } => (code, std::collections::BTreeMap::new()),
    };
    SeparationRefusal {
        code: code.code().to_owned(),
        cause: code.cause().to_owned(),
        fields: fields
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value))
            .collect(),
    }
}
