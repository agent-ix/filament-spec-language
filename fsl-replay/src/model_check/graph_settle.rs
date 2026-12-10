// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169 (ADR-022 GV-1 to GV-7, GC-1 to GC-4): the one settlement map from
//! a state-graph item instance's FR-168 outcome to its terminal record.
//!
//! Evidence settles only through its replay (FR-170): the caller's `replay`
//! supplies the result. A `Witnessed`
//! or `Holds` outcome settles `proved` only after the core's own
//! [`check_state_graph`], which the map runs itself against the request's
//! own package, accepts its certificate: a rejected certificate settles
//! `Inconclusive(CertificateRejected{rule, at})` and a stopped check
//! settles `Incomplete`, whatever the replay would give, and a `Witnessed`
//! outcome is replayed only after its certificate is accepted. Every row is
//! built by FR-127's own row builders, so the two maps settle each shared
//! row alike.

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_exact::Cancel;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::StateKey;
use fsl_foundation::budget::OutputAdmission;
use fsl_package::TemporalClockSelection;
use ix_trace_rs::implements;

use crate::certificate::closure::TemporalCertificateCheck;
use crate::certificate::settlement::ModelCheckSettlementError;
use crate::certificate::state_graph::{
    check_state_graph, StateGraphCertificate, StateGraphCertificateRequest,
};
use crate::execute::ReplayRefusal;
use crate::model_check::identity::{ClauseRootRefusal, StateGraphIdentity};
use crate::model_check::limits::{ModelCheckLimit, ModelCheckLimits, ReachedLimit};
use crate::model_check::settle::{Execution, ResultLabel, Row, Truth};
use crate::model_check::state_graph::{
    GraphUndefined, GraphWitness, OpenCause, RunEnd, StateGraphInstanceOutcome, StateGraphOutcome,
    WitnessSource,
};
use crate::proof_result::{
    Certification, IncompleteCause, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
};
use crate::result::DisagreementCause;

/// How the replay of a state-graph outcome's evidence settled (FR-170).
#[derive(Debug)]
pub enum GraphReplaySettlement {
    /// `reproduced-with-evaluated-witness`: the evidence re-executed and
    /// every predicate it claims evaluated as claimed.
    Reproduced,
    /// `inconclusive`: the replay disagrees with the engine.
    Inconclusive(DisagreementCause),
    /// The replay of a trap's closure stopped at a limit.
    Stopped(ReachedLimit),
}

/// The result of replaying a state-graph outcome's evidence: the settlement
/// it was settled to.
#[derive(Debug)]
pub struct GraphReplayResult {
    /// The settlement.
    pub settlement: GraphReplaySettlement,
    /// Each claim predicate replay evaluated and its Boolean value, in
    /// evidence evaluation order.
    pub evaluated_predicates: Vec<(filament_checked::model::state_graph::PredicateRole, bool)>,
    /// The number of states in a replayed trap closure.
    pub closure_nodes: Option<u64>,
    /// The first target state's key in a replayed trap closure.
    pub first_target: Option<StateKey>,
    /// Whether the claim is a unique-path claim, whose end predicate FR-323
    /// names `to` in `evaluated_predicates` where other forms name `target`.
    pub unique_path: bool,
}

/// The method parameters of the run that decided the outcome: what every
/// FR-169 record states beside its value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StateGraphMethod {
    /// The run's limits, applied or defaulted.
    pub limits: ModelCheckLimits,
    /// The search horizon; `None` when the run set none.
    pub max_depth: Option<u64>,
    /// Phase 0's seed, applied or defaulted.
    pub seed: u64,
    /// Whether the run applied the state constraint selected in its request
    /// (FR-621-AC-25(k); the request member is specified by FR-160).
    pub state_constraint: bool,
}

/// One state-graph item instance's terminal record (FR-169 Outputs).
#[derive(Debug)]
pub struct StateGraphRecord {
    /// The terminal value.
    pub value: TerminalValue,
    /// Whether the run applied the state constraint selected in its request
    /// (FR-621-AC-25(k); the request member is specified by FR-160).
    pub state_constraint: bool,
    /// Its FSpec FR-360 label.
    pub label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub basis: SettlementBasis,
    /// The execution status.
    pub execution: Execution,
    /// The truth.
    pub truth: Truth,
    /// The settlement method: [`EXPLICIT_STATE`](crate::model_check::settle::EXPLICIT_STATE).
    pub method: &'static str,
    /// The search horizon, a method parameter and never a limit (FSpec
    /// FR-392).
    pub max_depth: Option<u64>,
    /// Each limit of the run with the value it used.
    pub limits: [(ModelCheckLimit, u64); 3],
    /// The limit the run, its replay or the certificate check reached.
    pub limit_reached: Option<ReachedLimit>,
    /// Phase 0's seed.
    pub seed: u64,
    /// Phase 0's walks per initial state.
    pub witness_samples: u64,
    /// The phase 0 walks `max_walk_steps` stopped (FR-166).
    pub walks_stopped: u64,
    /// How the run ended, which a `WellDefinednessUnchecked` record states.
    pub end: Option<RunEnd>,
    /// Where and why a claim predicate has no value, which a refuted
    /// `Undefined` record states (ADR-022 GV-7).
    pub undefined: Option<GraphUndefined>,
}

/// FR-169: settle `instance`, decided by a run under `method`, as one
/// terminal record. A `Witnessed` or `Holds` outcome's certificate is checked
/// by [`check_state_graph`] over `subject` for `claim`'s instance. Evidence is
/// handed to `replay` (FR-170) and settles by its result: reproduced settles
/// the outcome's row; a disagreement is
/// `ReplayParity`; a stopped trap replay is `Incomplete(LimitReached)`; a
/// refusal is `ReplayRefused`, except an internal fault, which is `Failed`.
/// # Errors
///
/// Returns the original physical native construction failure before publishing
/// a terminal record; a configured limit keeps its existing settlement rule.
/// Certificate retention uses the caller's request output admission.
/// A retention denial preserves the original rejection and admission failure.
/// The returned instance keeps the original evidence on both success and
/// failure; sharing a native stopped end never replaces its original cause.
/// Replay borrows this same output owner only for the callback invocation.
#[implements("FR-169-AC-19", "FR-160-AC-2")]
#[implements("FR-169-AC-4", "FR-169-AC-8")]
#[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
#[allow(
    clippy::result_large_err,
    reason = "Return the original native evidence instance on every settlement failure"
)]
pub fn settle_state_graph(
    instance: StateGraphInstanceOutcome,
    method: &StateGraphMethod,
    subject: &ModelSubject<'_>,
    claim: &CheckedStateGraphClaim,
    temporal_clock_selections: &[TemporalClockSelection],
    output: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &StateGraphInstanceOutcome,
        &mut OutputAdmission,
    ) -> Result<GraphReplayResult, ReplayRefusal>,
) -> Result<
    (StateGraphRecord, StateGraphInstanceOutcome),
    (StateGraphInstanceOutcome, ModelCheckSettlementError),
> {
    let instance = instance
        .try_into_shared_end(output)
        .map_err(|(instance, failure)| {
            (
                instance,
                ModelCheckSettlementError::RunEndAdmission { failure },
            )
        })?;
    let result = settle_shared_state_graph(
        &instance,
        method,
        subject,
        claim,
        temporal_clock_selections,
        output,
        cancel,
        replay,
    );
    match result {
        Ok(record) => Ok((record, instance)),
        Err(error) => Err((instance, error)),
    }
}

/// Settle borrowed evidence whose stopped run end has already been admitted.
#[implements("FR-169-AC-19", "FR-160-AC-2", "FR-169-AC-4", "FR-169-AC-8")]
#[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
fn settle_shared_state_graph(
    instance: &StateGraphInstanceOutcome,
    method: &StateGraphMethod,
    subject: &ModelSubject<'_>,
    claim: &CheckedStateGraphClaim,
    temporal_clock_selections: &[TemporalClockSelection],
    output: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &StateGraphInstanceOutcome,
        &mut OutputAdmission,
    ) -> Result<GraphReplayResult, ReplayRefusal>,
) -> Result<StateGraphRecord, ModelCheckSettlementError> {
    let walks_stopped = instance.walks_stopped;
    let initial = subject.simulation.initial.len();
    // FR-410 "Behavior": a claim the request's recompiled package gives no
    // root is a fault of the request. The item settles `Failed` (or
    // `Incomplete` when `cancel` stopped the emission) before any
    // certificate is checked or evidence replayed.
    // The claim is compared against the request package's own declaration
    // of it: the same name at the same occurrence. A claim of another
    // package can share the structural node key of a declaration here.
    // The package route's claim is the package form of the occurrence its
    // own bytes name ([`PackageModelInput::state_graph_claim`]): there is no
    // recompiled declaration to compare it with.
    match subject.simulation.source_package() {
        None if subject.simulation.input.admitted_package().is_some() => {}
        None => return Ok(record_of(Row::failed(), walks_stopped, method, None, None)),
        Some(package) => {
            let held = package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|own| own.name() == claim.name())
                .is_some_and(|own| own.occurrence() == claim.occurrence());
            if !held {
                return Ok(record_of(Row::failed(), walks_stopped, method, None, None));
            }
            if let Err(refusal) = StateGraphIdentity::resolve_for_run(
                &subject.simulation,
                package,
                claim,
                temporal_clock_selections,
                cancel,
            ) {
                let row = match refusal {
                    ClauseRootRefusal::Cancelled(source) => {
                        Row::incomplete(IncompleteCause::Cancelled { source }, None)
                    }
                    // The claim-root read reached a caller `i2.*` limit: the row
                    // names that setting and its bound (FR-255 Behavior 1).
                    ClauseRootRefusal::Limit(limit) => {
                        match ModelCheckLimit::from_setting(limit.setting()) {
                            Some(reached) => Row::stopped_run(
                                IncompleteCause::ResourceExhausted,
                                Some(ReachedLimit {
                                    limit: reached,
                                    value: limit.configured_bound(),
                                }),
                            ),
                            None => Row::failed(),
                        }
                    }
                    ClauseRootRefusal::Undeclared { .. }
                    | ClauseRootRefusal::Unresolved(_)
                    | ClauseRootRefusal::Package(_) => Row::failed(),
                };
                return Ok(record_of(row, walks_stopped, method, None, None));
            }
        }
    }
    // The checker reads its own model input from the package the run's
    // input names (FR-1051 "No producer objects"); the run's input itself
    // is not passed.
    let Some(checked) =
        super::settle::checked_subject(&subject.simulation, subject.proof_bounds.clone())
    else {
        return Ok(record_of(Row::failed(), walks_stopped, method, None, None));
    };
    let check = Certified {
        request: StateGraphCertificateRequest {
            subject: checked,
            claim,
            over: instance.over.clone(),
        },
        limits: &method.limits,
        cancel,
    };
    let mut end = None;
    let mut undefined = None;
    let row = match &instance.outcome {
        // FR-168 returns one witness per initial state, in order; any other
        // shape is the engine's broken invariant, never a proof.
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. }
            if !one_per_initial(paths, initial) =>
        {
            Row::failed()
        }
        StateGraphOutcome::HoldsReduced {
            witnesses: Some(paths),
            ..
        } if !one_per_initial(paths, initial) => Row::failed(),
        StateGraphOutcome::Witnessed { paths, certificate } => {
            check.row(certificate, output, |output| {
                replayed(replay(instance, output), || {
                    Row::proved(
                        ProofBasis::Witness {
                            sources: sources(paths),
                        },
                        SettlementBasis::DecisiveWitness,
                    )
                })
            })?
        }
        StateGraphOutcome::Holds { certificate } => check.row(certificate, output, |_| {
            Ok(if method.state_constraint {
                Row::proof(
                    ProofBasis::Exhaustive,
                    Certification::Uncertified,
                    SettlementBasis::ClosedScope,
                )
            } else {
                Row::proved(ProofBasis::Exhaustive, SettlementBasis::ClosedScope)
            })
        })?,
        StateGraphOutcome::HoldsReduced {
            reductions,
            witnesses: Some(_),
        } => replayed(replay(instance, output), || {
            Row::proof(
                ProofBasis::Reduced {
                    reductions: reductions.clone(),
                },
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            )
        })?,
        StateGraphOutcome::HoldsReduced {
            reductions,
            witnesses: None,
        } => Row::proof(
            ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        StateGraphOutcome::ReductionNotPreserving { reduction, form } => {
            Row::inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
                reduction: *reduction,
                form: *form,
            })
        }
        StateGraphOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        } => Row::inconclusive(InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits: *fingerprint_bits,
            fingerprint_seed: *fingerprint_seed,
            fingerprint_key_inputs: *fingerprint_key_inputs,
        }),
        StateGraphOutcome::WitnessedUnchecked {
            paths,
            end: run_end,
            ..
        } => {
            let replay_result = replay(instance, output);
            replayed(replay_result, || {
                let limit_reached = match &run_end {
                    RunEnd::StoppedShared { limit, .. } => *limit,
                    RunEnd::Completed => None,
                    RunEnd::Stopped { .. } => {
                        unreachable!("the owned entry normalizes native run ends")
                    }
                };
                // Only a `WellDefinednessUnchecked` record states the run's end
                // and the limit that stopped it.
                end = Some(shared_end(run_end));
                Row {
                    limit_reached,
                    ..Row::inconclusive(InconclusiveCause::WellDefinednessUnchecked {
                        sources: sources(paths),
                    })
                }
            })?
        }
        StateGraphOutcome::Trapped { .. } => replayed(replay(instance, output), || {
            Row::refuted(SettlementBasis::ClosedScope)
        })?,
        StateGraphOutcome::PathPair { .. } => replayed(replay(instance, output), || {
            Row::refuted(SettlementBasis::DecisiveCounterexample)
        })?,
        StateGraphOutcome::Undefined {
            undefined: found, ..
        } => replayed(replay(instance, output), || {
            undefined = Some(found.clone());
            Row::refuted(SettlementBasis::DecisiveCounterexample)
        })?,
        StateGraphOutcome::NoDecision {
            end: RunEnd::StoppedShared { cause, limit },
            ..
        } => Row::stopped_shared_run(cause, *limit),
        StateGraphOutcome::NoDecision {
            end: RunEnd::Stopped { .. },
            ..
        } => {
            unreachable!("the owned entry normalizes native run ends")
        }
        StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open,
        } => {
            let horizon_only =
                !open.is_empty() && open.iter().all(|cause| *cause == OpenCause::MaxDepth);
            match method.max_depth {
                _ if open.contains(&OpenCause::UndecidedSuccessor) => {
                    Row::inconclusive(InconclusiveCause::UndecidedSuccessor)
                }
                // V-6: a cut state may hide a refutation or a target.
                _ if open.contains(&OpenCause::ConstraintBoundary) => {
                    Row::inconclusive(InconclusiveCause::ConstraintReached {
                        boundary_states: instance.boundary_states,
                    })
                }
                // V-5: the horizon alone left nodes open.
                Some(depth) if horizon_only => {
                    Row::inconclusive(InconclusiveCause::BoundReached { depth })
                }
                // A completed run with no open node decides its claim, a
                // horizon node needs a horizon, and a completed run leaves no
                // node unexpanded: the engine broke an invariant.
                Some(_) | None => Row::failed(),
            }
        }
        StateGraphOutcome::NoInitialState => Row::inconclusive(InconclusiveCause::NoInitialState),
        StateGraphOutcome::NoInstance => Row::inconclusive(InconclusiveCause::NoInstance),
    };
    Ok(record_of(row, walks_stopped, method, end, undefined))
}

/// Forward only the handle of a run end normalized by the owned entry.
#[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
fn shared_end(end: &RunEnd) -> RunEnd {
    match end {
        RunEnd::Completed => RunEnd::Completed,
        RunEnd::StoppedShared { cause, limit } => RunEnd::StoppedShared {
            cause: std::sync::Arc::clone(cause),
            limit: *limit,
        },
        RunEnd::Stopped { .. } => unreachable!("the owned entry normalizes native run ends"),
    }
}

/// `row` as the terminal record of `instance` under `method`.
#[implements("FR-621-AC-25")]
fn record_of(
    row: Row,
    walks_stopped: u64,
    method: &StateGraphMethod,
    end: Option<RunEnd>,
    undefined: Option<GraphUndefined>,
) -> StateGraphRecord {
    StateGraphRecord {
        value: row.value,
        state_constraint: method.state_constraint,
        label: row.label,
        basis: row.basis,
        execution: row.execution,
        truth: row.truth,
        method: crate::model_check::settle::EXPLICIT_STATE,
        max_depth: method.max_depth,
        limits: method.limits.used(),
        limit_reached: row.limit_reached,
        seed: method.seed,
        witness_samples: method.limits.witness_samples,
        walks_stopped,
        end,
        undefined,
    }
}

/// The core check of a state-graph certificate for one instance.
struct Certified<'r, 'a> {
    request: StateGraphCertificateRequest<'a>,
    limits: &'r ModelCheckLimits,
    cancel: &'r Cancel,
}

impl Certified<'_, '_> {
    /// `accepted`'s row when the core accepts `certificate`; the check's row
    /// otherwise.
    #[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
    fn row(
        &self,
        certificate: &StateGraphCertificate,
        output: &mut OutputAdmission,
        accepted: impl FnOnce(&mut OutputAdmission) -> Result<Row, ModelCheckSettlementError>,
    ) -> Result<Row, ModelCheckSettlementError> {
        let checked = check_state_graph(&self.request, certificate, self.limits, self.cancel);
        match checked {
            Ok(TemporalCertificateCheck::Accepted) => accepted(output),
            checked => Row::of_check(
                checked,
                || unreachable!("the accepted check already invoked its callback"),
                output,
            ),
        }
    }
}

/// The row of a replay `result`: `reproduced`'s when it reproduced the
/// evidence.
#[implements("FSpec-FR-331-AC-87")]
fn replayed(
    result: Result<GraphReplayResult, ReplayRefusal>,
    reproduced: impl FnOnce() -> Row,
) -> Result<Row, ModelCheckSettlementError> {
    Ok(match result {
        Ok(GraphReplayResult { settlement, .. }) => match settlement {
            GraphReplaySettlement::Reproduced => reproduced(),
            GraphReplaySettlement::Inconclusive(cause) => {
                Row::inconclusive(InconclusiveCause::ReplayParity(cause))
            }
            GraphReplaySettlement::Stopped(reached) => Row::incomplete(
                IncompleteCause::LimitReached {
                    limit: reached.limit,
                    value: reached.value,
                    required: None,
                },
                Some(reached),
            ),
        },
        Err(refusal) => Row::refused(refusal)?,
    })
}

/// Each witness's source, in initial-state order.
fn sources(paths: &[GraphWitness]) -> Vec<WitnessSource> {
    paths.iter().map(|witness| witness.source.clone()).collect()
}

/// Whether `paths` holds exactly one witness per initial state of a subject
/// with `initial` states, in initial-state order.
fn one_per_initial(paths: &[GraphWitness], initial: usize) -> bool {
    paths.len() == initial
        && paths.iter().enumerate().all(|(index, witness)| {
            usize::try_from(witness.path.initial).is_ok_and(|at| at == index)
        })
}

#[cfg(test)]
mod stop_custody_tests {
    use super::*;
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    fn shared_family_stop_keeps_the_same_source_in_evidence_and_terminal_row() {
        let native = Box::new(SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        });
        let original = std::ptr::from_ref(native.as_ref());
        let cause = Arc::new(IncompleteCause::FamilySemanticIncomplete(native));
        let end = RunEnd::StoppedShared {
            cause: Arc::clone(&cause),
            limit: None,
        };
        let forwarded = shared_end(&end);
        let RunEnd::StoppedShared {
            cause: held,
            limit: None,
        } = forwarded
        else {
            panic!("evidence forwards the existing stop handle")
        };
        assert!(Arc::ptr_eq(&cause, &held));
        let row = Row::stopped_shared_run(&cause, None);
        assert_eq!(row.label, ResultLabel::Failed);
        assert_eq!(row.execution, Execution::ResourceIncomplete);
        assert_eq!(row.truth, Truth::Unavailable);
        assert_eq!(row.basis, SettlementBasis::Unavailable);
        assert_eq!(row.limit_reached, None);
        let TerminalValue::IncompleteShared(terminal) = row.value.native_value() else {
            panic!("family incompleteness forwards the source instead of reconstructing it")
        };
        assert!(Arc::ptr_eq(terminal, &held));
        let IncompleteCause::FamilySemanticIncomplete(native) = terminal.as_ref() else {
            panic!("the original native family payload remains intact")
        };
        assert!(std::ptr::eq(native.as_ref(), original));
    }

    #[test]
    #[trace("FR-169-AC-8")]
    fn terminal_limit_projection_leaves_the_original_run_cause_unchanged() {
        let cause = Arc::new(IncompleteCause::ResourceExhausted);
        let reached = ReachedLimit {
            limit: crate::ModelCheckLimit::MaxStates,
            value: 3,
        };
        let row = Row::stopped_shared_run(&cause, Some(reached));
        assert_eq!(row.limit_reached, Some(reached));
        assert!(matches!(
            row.value.native_value(),
            TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: crate::ModelCheckLimit::MaxStates,
                value: 3,
                required: None,
            })
        ));
        assert!(matches!(cause.as_ref(), IncompleteCause::ResourceExhausted));
        let row = Row::stopped_shared_run(&cause, None);
        let TerminalValue::IncompleteShared(terminal) = row.value.native_value() else {
            panic!("an unnamed resource stop preserves its original shared source")
        };
        assert!(Arc::ptr_eq(&cause, terminal));
    }
}

#[cfg(test)]
mod replay_refusal_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn replay_materialization_refusals_keep_the_original_typed_source() {
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let work = output.admit_work(1).unwrap_err();
        let bytes = output.admit_output_materialization(1).unwrap_err();
        for (refusal, admission, requested) in [
            (ReplayRefusal::OutputAdmission(work), Some(work), None),
            (ReplayRefusal::OutputAdmission(bytes), Some(bytes), None),
            (
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 17 },
                None,
                Some(17),
            ),
            (
                ReplayRefusal::ReplayMaterializationReservationSizeOverflow,
                None,
                None,
            ),
        ] {
            let Err(error) = replayed(Err(refusal), || {
                panic!("a refused replay cannot reproduce evidence")
            }) else {
                panic!("materialization refusal must not become a terminal verdict")
            };
            assert_eq!(error.admission_failure().copied(), admission);
            assert_eq!(error.native_allocation_requested(), requested);
            match error.replay_refusal() {
                Some(ReplayRefusal::OutputAdmission(failure)) => {
                    assert_eq!(Some(*failure), admission);
                    assert!(matches!(
                        failure,
                        OutputAdmissionFailure::Work {
                            limit: 0,
                            consumed: 0,
                            requested: 1
                        } | OutputAdmissionFailure::OutputBytes {
                            limit: 0,
                            consumed: 0,
                            requested: 1
                        }
                    ));
                }
                Some(ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                    requested: original,
                }) => assert_eq!(Some(*original), requested),
                Some(ReplayRefusal::ReplayMaterializationReservationSizeOverflow) => {
                    assert!(admission.is_none());
                    assert!(requested.is_none());
                }
                _ => panic!("the exact original refusal variant must survive graph settlement"),
            }
        }
    }
}
