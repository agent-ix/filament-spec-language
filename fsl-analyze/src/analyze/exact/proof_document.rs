// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own exact proof documents (FR-1051 P-3, FR-201, FR-200,
//! FR-1042 "Document", FSpec FR-411): each member of the document an
//! unbounded `eventually`, `until`, `always` or expected-reward claim is
//! certified with, derived here from the producer's own model graph.
//!
//! The producer chooses the profile as FR-201 orders it: the acyclic profile,
//! then the cyclic chain, then the cyclic MDP. For each it derives the
//! targets and the chain flag, the stopped graph's rows, the state-event
//! conversion of an `until` or `always` claim, the ranks (acyclic heights,
//! the chain's reverse distance to a target, the MDP's progress order with
//! a fair minimum's zero states), the reward objective and the fairness
//! records. A bounded formula's document is read from the producer's own
//! product and monitor. The checker reads every member again with its own
//! code; the two sides share the data types and the C-2 assembler
//! `assemble_probability_proof_document`, never a derivation.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::task::Workload;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, ObjectReference, Rational};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, PredicateReading};
use fsl_package::ObligationIdentity;
use fsl_replay::{
    assemble_probability_proof_document, ExactProbBuildIssue, ExactProbabilityCertificate,
    ExactProbabilityGraphError, ExactProbabilityValue, FairnessRecord,
    ProbabilityCertificateDocument, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityDocumentLimits, ProbabilityObjective,
    ProbabilityProductKey, ProbabilityProofDocument, ProbabilityRewardObjective,
    ProbabilityStateEvent, ProofProfile,
};
use ix_trace_rs::implements;

use super::model_graph::{self, charge, poll, Graph, Question, Reading, Scope};
use super::proof_mdp;
use super::reward_admission::{self, Profile};
use crate::exact_probabilistic::ItemExec;

/// The largest rank a document may carry (2^53 - 1).
pub(super) const MAX_RANK: u64 = 9_007_199_254_740_991;

/// One document attempt's ceilings and the execution context and storage
/// every attempt of one document spends.
pub(super) struct Cx<'a, 'e> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) identity: IdentityLimits,
    pub(super) exec: &'a ItemExec<'e>,
    pub(super) storage: u64,
}

impl<'a, 'e> Cx<'a, 'e> {
    /// Spend the item's execution context (FR-203-AC-29).
    #[implements("FR-203-AC-29")]
    pub(super) fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        exec: &'a ItemExec<'e>,
    ) -> Self {
        Self {
            limits,
            cancel,
            identity: IdentityLimits::default(),
            exec,
            storage: 0,
        }
    }

    pub(super) fn with_scope<R>(
        &mut self,
        operation: impl FnOnce(&mut Scope<'_, 'e>) -> R,
    ) -> R {
        let mut context = self.exec.ctx_mut();
        operation(&mut Scope {
            item: Some(self.exec),
            exec: &mut context,
            storage: &mut self.storage,
        })
    }

    pub(super) fn with_context<R>(&mut self, operation: impl FnOnce(&mut EvalContext<'e>) -> R) -> R {
        let mut context = self.exec.ctx_mut();
        operation(&mut context)
    }

    pub(super) fn tick(&mut self) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)
    }

    pub(super) fn charge(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        charge(
            &mut self.storage,
            self.limits.storage_bytes,
            u64::try_from(bytes).unwrap_or(u64::MAX),
        )
    }
}

/// The members a document's base takes before assembly.
pub(super) struct Base {
    pub(super) document: ProbabilityCertificateDocument,
    pub(super) profile: ProofProfile,
    pub(super) fairness: Vec<FairnessRecord>,
}

impl Base {
    pub(super) fn assemble(self) -> ProbabilityProofDocument {
        assemble_probability_proof_document(self.document, self.profile, self.fairness)
    }
}

test_support_public!(pub(super),
/// The producer's exact proof document of `claim` for `certificate`'s
/// values: the first eligible profile in FR-201's order, every attempt
/// charged to one storage ledger.
///
/// # Errors
/// `Unsupported` outside every profile; `MalformedMember("values")` for
/// values the cyclic MDP equations do not hold for; the exhausted ceiling;
/// the key owner's, stop or expansion refusal; an undefined or
/// refused predicate; or the cancellation cause.
#[implements("FR-203-AC-29")]
fn probability_proof_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    let mut cx = Cx::new(limits, cancel, exec);
    probability_proof_document_with_infinite_values(system, claim, item, certificate, &[], &mut cx)
}
);

/// Build a proof document while recording positive-infinite reward states
/// using the checked marker defined by FSpec FR-412.
pub(super) fn probability_proof_document_with_infinite_values(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    positive_infinity_values: &[fsl_replay::ProbabilityProductKey],
    cx: &mut Cx<'_, '_>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    proof_base(
        system,
        claim,
        item,
        certificate,
        positive_infinity_values,
        cx,
    )
    .map(Base::assemble)
}

test_support_public!(pub(super),
/// The producer's cyclic MDP document of `claim` alone: an unwindowed
/// `eventually`, `until` or `always` claim, or a finite expected reward,
/// with no profile tried before it (FR-201 "cyclic MDP").
///
/// # Errors
/// `Unsupported` for another form, and as [`probability_proof_document`].
#[implements("FR-201-AC-39", "FR-201-AC-42")]
#[cfg_attr(not(feature = "test-support"), allow(dead_code))]
fn cyclic_mdp_proof_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    poll(cancel)?;
    if !matches!(
        claim.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_) | ReachTarget::Until(..) | ReachTarget::Always(_),
            ..
        } | ProbForm::ExpectedReward { .. }
    ) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut cx = Cx::new(limits, cancel, exec);
    proof_mdp::construct(system, claim, item, certificate, &[], &mut cx, false).map(|document| {
        Base {
            document,
            profile: ProofProfile::CyclicMdp,
            fairness: Vec::new(),
        }
        .assemble()
    })
}
);

pub(super) fn proof_base(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    positive_infinity_values: &[fsl_replay::ProbabilityProductKey],
    cx: &mut Cx<'_, '_>,
) -> Result<Base, ProbabilityDocumentError> {
    if !positive_infinity_values.is_empty() {
        if !matches!(claim.form(), ProbForm::ExpectedReward { .. }) {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        if !claim.fairness().is_empty() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        return Ok(Base {
            document: proof_mdp::construct(
                system,
                claim,
                item,
                certificate,
                positive_infinity_values,
                cx,
                false,
            )?,
            profile: ProofProfile::CyclicMdp,
            fairness: Vec::new(),
        });
    }
    if !claim.fairness().is_empty() {
        super::fairness_records::admit_fair_profile(claim)?;
        if !is_eventual(claim) {
            // A fair bounded formula is read from the producer's product.
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let fairness = records(system, claim, cx)?;
        let mut document = proof_mdp::construct(system, claim, item, certificate, &[], cx, true)?;
        document.cyclic_dtmc = false;
        return Ok(Base {
            document,
            profile: ProofProfile::FairMdp,
            fairness,
        });
    }
    match unbounded_base(system, claim, item, certificate, cx) {
        Ok(document) => Ok(Base {
            document,
            profile: ProofProfile::Exact,
            fairness: Vec::new(),
        }),
        Err(error)
            if may_retry(&error)
                || (matches!(error, ProbabilityDocumentError::ObjectiveMismatch)
                    && state_event(claim).is_some()) =>
        {
            Ok(Base {
                document: proof_mdp::construct(
                    system,
                    claim,
                    item,
                    certificate,
                    positive_infinity_values,
                    cx,
                    false,
                )?,
                profile: ProofProfile::CyclicMdp,
                fairness: Vec::new(),
            })
        }
        Err(error) => Err(error),
    }
}

/// The claim's fairness records (FR-201 "fairness records"), derived by the
/// producer's own record derivation.
pub(super) fn records(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<FairnessRecord>, ProbabilityDocumentError> {
    super::fairness_records::fair_records(
        system,
        claim,
        cx.limits,
        cx.cancel,
        cx.exec,
    )
}

/// Whether the next profile is tried after `error`.
pub(super) fn may_retry(error: &ProbabilityDocumentError) -> bool {
    matches!(
        error,
        ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::UndefinedPredicate(_)
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle)
    ) || matches!(error, ProbabilityDocumentError::Build(issue)
            if matches!(issue.as_ref(), ExactProbBuildIssue::Predicate(_) | ExactProbBuildIssue::PredicateShared(_)))
}

pub(super) fn is_eventual(claim: fsl_replay::ClaimRef<'_>) -> bool {
    matches!(
        claim.form(),
        ProbForm::Reach {
            target: ReachTarget::Eventually(_),
            ..
        }
    )
}

/// The state-predicate event an `until` or `always` claim names.
pub(super) fn state_event(claim: fsl_replay::ClaimRef<'_>) -> Option<ProbabilityStateEvent> {
    match &claim.form() {
        ProbForm::Reach {
            target: ReachTarget::Until(..),
            ..
        } => Some(ProbabilityStateEvent::Until),
        ProbForm::Reach {
            target: ReachTarget::Always(_),
            ..
        } => Some(ProbabilityStateEvent::Always),
        _ => None,
    }
}

pub(super) fn infinite_trace(claim: fsl_replay::ClaimRef<'_>) -> bool {
    fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::InfiniteTrace)
}

pub(super) fn untimed(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &EvalContext<'_>,
) -> bool {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    matches!(
        TimedSystem::for_subject(system, claim.subject(), exec),
        Err(TimedSubjectRefusal::NoTimedModel { .. })
    )
}

/// The scheduler objective the claim fixes (FR-198): a workload has one
/// distribution; every scheduler takes the minimum for `>=` and the maximum
/// for `<=`.
pub(super) fn claim_optimization(scheduler: &ProbScheduler, bound: &Bound) -> ProbabilityObjective {
    match (scheduler, bound) {
        (ProbScheduler::Workload(_), _) => ProbabilityObjective::Workload,
        (ProbScheduler::Every, Bound::AtLeast(_)) => ProbabilityObjective::Minimum,
        (ProbScheduler::Every, Bound::AtMost(_)) => ProbabilityObjective::Maximum,
    }
}

pub(super) fn rational(
    value: i64,
    cx: &Cx<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let value = super::arithmetic::from_integer(
        cx.exec,
        &filament_exact::Integer::from(value),
    )
    .map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })?;
    super::arithmetic::owned_copy(cx.exec, &value).map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })
}

pub(super) fn compare(
    left: &Rational,
    right: &Rational,
    cx: &Cx<'_, '_>,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    super::arithmetic::compare(cx.exec, left, right).map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })
}

pub(super) fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    cx: &mut Cx<'_, '_>,
) -> Result<Rational, ProbabilityDocumentError> {
    poll(cx.cancel)?;
    if let filament_exact::RationalArithmetic::Divide(left, right) = operation {
        let value = cx
            .exec
            .div(left, right)
            .map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(record) => {
                    ProbabilityDocumentError::Stopped(record)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => {
                    ProbabilityDocumentError::Malformed
                }
            })?
            .ok_or(ProbabilityDocumentError::Malformed)?;
        return super::arithmetic::owned_copy(cx.exec, &value).map_err(|fail| match fail {
            crate::exact_probabilistic::Fail::Stopped(record) => {
                ProbabilityDocumentError::Stopped(record)
            }
            crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
        });
    }
    let value = match operation {
        filament_exact::RationalArithmetic::Add(left, right) => {
            super::arithmetic::add(cx.exec, left, right)
        }
        filament_exact::RationalArithmetic::Subtract(left, right) => {
            super::arithmetic::sub(cx.exec, left, right)
        }
        filament_exact::RationalArithmetic::Multiply(left, right) => {
            super::arithmetic::mul(cx.exec, left, right)
        }
        filament_exact::RationalArithmetic::Negate(value) => {
            super::arithmetic::neg(cx.exec, value)
        }
        filament_exact::RationalArithmetic::Divide(_, _) => {
            return Err(ProbabilityDocumentError::Malformed)
        }
    }
    .map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })?;
    super::arithmetic::owned_copy(cx.exec, &value).map_err(|fail| match fail {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    })
}

pub(super) fn key(bytes: &[u8]) -> ProbabilityProductKey {
    ProbabilityProductKey::from_canonical_bytes(bytes.to_vec())
}

/// The model graph's labels: complete FR-196 keys of the claim's binding,
/// or raw state keys as private equality labels; each expanded model state
/// is kept where `capture` is set.
pub(super) struct Keys<'a, 'm> {
    pub(super) system: &'a ModelSystem<'m>,
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) identity: IdentityLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) full: bool,
    pub(super) capture: Option<BTreeMap<Vec<u8>, ModelSimState>>,
}

impl Reading for Keys<'_, '_> {
    fn key(
        &mut self,
        scope: &mut Scope<'_, '_>,
        state: &ModelSimState,
        binding: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        poll(self.cancel)?;
        let exec: &EvalContext<'_> = scope.exec;
        let key = (|| {
            let raw = self
                .system
                .state_key_bytes_with_budget(state, self.identity, exec)?;
            if !self.full {
                return Ok(raw);
            }
            super::keys::model_state_key_with_budget(binding, &raw, self.identity, exec)
                .map(|key| key.as_bytes().to_vec())
        })()
        .map_err(|error| super::candidate::key_refusal(exec, error))?;
        // The label is retained in the graph: it counts against the
        // document's working storage.
        charge(scope.storage, self.limits.storage_bytes, key.len() as u64)?;
        Ok(key)
    }

    fn reserve(
        &mut self,
        scope: &mut Scope<'_, '_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        charge(scope.storage, self.limits.storage_bytes, bytes as u64)
    }

    fn visit(
        &mut self,
        scope: &mut Scope<'_, '_>,
        key: &[u8],
        state: &ModelSimState,
        _: Option<bool>,
        _: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError> {
        if let Some(capture) = self.capture.as_mut() {
            charge(
                scope.storage,
                self.limits.storage_bytes,
                (key.len() as u64)
                    .saturating_mul(2)
                    .saturating_add(std::mem::size_of::<ModelSimState>() as u64),
            )?;
            capture.insert(key.to_vec(), state.clone());
        }
        poll(self.cancel)
    }
}

/// One graph question over the claim's subject.
#[derive(Clone, Copy)]
pub(super) struct Ask<'a> {
    pub(super) target: Option<&'a CheckedPredicate>,
    pub(super) binding: Option<&'a ObjectReference>,
    pub(super) additional_bindings: &'a [ObjectReference],
    pub(super) workload: Option<&'a Workload>,
    pub(super) stop_at_target: bool,
    pub(super) full: bool,
    pub(super) capture: bool,
    pub(super) expand: Option<&'a BTreeSet<Vec<u8>>>,
}

/// Build the graph `ask` names; the captured model states where asked.
pub(super) fn graph(
    system: &ModelSystem<'_>,
    ask: Ask<'_>,
    cx: &mut Cx<'_, '_>,
) -> Result<(Graph, BTreeMap<Vec<u8>, ModelSimState>), ProbabilityDocumentError> {
    let limits = cx.limits;
    let question = Question {
        target: ask.target,
        binding: ask.binding,
        additional_bindings: ask.additional_bindings,
        workload: ask.workload,
        stop_at_target: ask.stop_at_target,
        visit_after_target: false,
        states: limits.states,
        edges: limits.edges,
        storage_bytes: limits.storage_bytes,
        identity: cx.identity,
        expand: ask.expand,
    };
    let mut reading = Keys {
        system,
        limits,
        identity: cx.identity,
        cancel: cx.cancel,
        full: ask.full,
        capture: ask.capture.then(BTreeMap::new),
    };
    let cancel = cx.cancel;
    let built = cx.with_scope(|scope| model_graph::build(system, question, &mut reading, scope, cancel))
        .map_err(|stop| super::cyclic_admission::shape(stop, limits))?;
    Ok((built, reading.capture.unwrap_or_default()))
}

/// The keys of the graph's target states, ascending: one unit for each graph
/// state taken up and each retained key's bytes and inline size charged
/// before the copy is made (FR-203-AC-38, FR-203-AC-39).
#[implements("FR-203-AC-38", "FR-203-AC-39")]
pub(super) fn charged_targets(
    graph: &Graph,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<ProbabilityProductKey>, ProbabilityDocumentError> {
    let mut targets = Vec::new();
    for (label, node) in &graph.states {
        cx.tick()?;
        if node.terminal == Some(true) {
            cx.charge(std::mem::size_of::<ProbabilityProductKey>().saturating_add(label.len()))?;
            targets.push(key(label));
        }
    }
    Ok(targets)
}

/// The ranking entries of `ranks`, ascending: one unit for each rank taken up
/// and each retained entry charged before it is made.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
pub(super) fn charged_ranking(
    ranks: impl IntoIterator<Item = (Vec<u8>, u64)>,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<(ProbabilityProductKey, u64)>, ProbabilityDocumentError> {
    let mut ranking = Vec::new();
    for (label, rank) in ranks {
        cx.tick()?;
        cx.charge(std::mem::size_of::<(ProbabilityProductKey, u64)>().saturating_add(label.len()))?;
        ranking.push((key(&label), rank));
    }
    Ok(ranking)
}

/// A copy of each of `rows`: one unit for each row taken up and each retained
/// row's key bytes and inline size charged before it is copied. A value's
/// rational was charged when the row was admitted.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
pub(super) fn charged_rows<'r>(
    rows: impl IntoIterator<Item = &'r ExactProbabilityValue>,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    let mut copied = Vec::new();
    for row in rows {
        cx.tick()?;
        cx.charge(
            std::mem::size_of::<ExactProbabilityValue>().saturating_add(row.state.as_bytes().len()),
        )?;
        copied.push(ExactProbabilityValue {
            state: ProbabilityProductKey::from_canonical_bytes(
                row.state.as_bytes().to_vec(),
            ),
            value: super::arithmetic::owned_copy(cx.exec, &row.value).map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(record) => {
                    ProbabilityDocumentError::Stopped(record)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => {
                    ProbabilityDocumentError::Malformed
                }
            })?,
        });
    }
    Ok(copied)
}

/// The members a certificate document retains from one assembly pass.
pub(super) struct Retained {
    pub(super) targets: Vec<ProbabilityProductKey>,
    pub(super) failures: Vec<ProbabilityProductKey>,
    pub(super) values: Vec<ExactProbabilityValue>,
    pub(super) ranking: Vec<(ProbabilityProductKey, u64)>,
}

/// The targets, failures, value rows and ranking one assembly pass retains,
/// each charged as [`charged_targets`], [`charged_rows`] and
/// [`charged_ranking`] charge theirs; each failure key is one unit and its
/// bytes and inline size.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
pub(super) fn charged_members<'r>(
    graph: &Graph,
    failures: &[Vec<u8>],
    rows: impl IntoIterator<Item = &'r ExactProbabilityValue>,
    ranks: impl IntoIterator<Item = (Vec<u8>, u64)>,
    cx: &mut Cx<'_, '_>,
) -> Result<Retained, ProbabilityDocumentError> {
    let values = charged_rows(rows, cx)?;
    let targets = charged_targets(graph, cx)?;
    let mut retained = Vec::new();
    for label in failures {
        cx.tick()?;
        cx.charge(std::mem::size_of::<ProbabilityProductKey>().saturating_add(label.len()))?;
        retained.push(key(label));
    }
    Ok(Retained {
        targets,
        failures: retained,
        values,
        ranking: charged_ranking(ranks, cx)?,
    })
}

/// A stopped subject graph and the members its profile reads from it.
pub(super) struct Subject {
    pub(super) graph: Graph,
    pub(super) optimization: ProbabilityObjective,
    pub(super) ranks: Option<BTreeMap<Vec<u8>, u64>>,
    pub(super) event: Option<ProbabilityStateEvent>,
    pub(super) failures: Vec<Vec<u8>>,
    pub(super) reward: Option<ProbabilityRewardObjective>,
}

/// The acyclic document, or the cyclic chain's where the acyclic profile
/// does not hold (FR-201's order).
fn unbounded_base(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    cx: &mut Cx<'_, '_>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let original = subject(system, claim, cx, false, None);
    let chain = match &original {
        Err(
            ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle),
        ) => true,
        Err(error) if matches!(claim.form(), ProbForm::ExpectedReward { .. }) => may_retry(error),
        _ => false,
    };
    let subject = if chain {
        subject(system, claim, cx, true, None)?
    } else {
        original?
    };
    document(claim, item, certificate, subject, chain, cx)
}

/// The base document of `subject`: its targets, rows, ranks and objective,
/// each retained entry charged by FR-203 "Certificate-production charges".
#[implements("FR-201-AC-11", "FR-203-AC-38", "FR-203-AC-39")]
fn document(
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    certificate: &ExactProbabilityCertificate,
    subject: Subject,
    chain: bool,
    cx: &mut Cx<'_, '_>,
) -> Result<ProbabilityCertificateDocument, ProbabilityDocumentError> {
    let ranks = match subject.ranks {
        Some(ranks) => {
            for rank in ranks.values() {
                poll(cx.cancel)?;
                if *rank > MAX_RANK {
                    return Err(rank_limit(*rank));
                }
            }
            ranks
        }
        None => heights(&subject.graph, cx)?,
    };
    // An `eventually`, `until`, `always` or reward graph stops at its decided
    // states, so rows held only past them are dropped.
    let stopped = matches!(
        claim.form(),
        ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. }
    );
    let mut values = Vec::new();
    let rows: Vec<&ExactProbabilityValue> = if chain && subject.event.is_some() {
        values = violated_values(&subject.graph, certificate, claim_bound(claim.claim())?, cx)?;
        Vec::new()
    } else {
        certificate
            .values
            .iter()
            .filter(|row| !stopped || subject.graph.states.contains_key(row.state.as_bytes()))
            .collect()
    };
    let retained = charged_members(&subject.graph, &subject.failures, rows, ranks, cx)?;
    values.extend(retained.values);
    Ok(ProbabilityCertificateDocument {
        cyclic_dtmc: chain,
        identity: item.clone(),
        targets: retained.targets,
        event: subject.event,
        failures: retained.failures,
        reward: subject.reward,
        optimization: subject.optimization,
        timed: None,
        values,
        ranking: retained.ranking,
        policy: None,
    })
}

pub(super) fn claim_bound(
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Result<&Bound, ProbabilityDocumentError> {
    match &claim.form() {
        ProbForm::Reach { bound, .. } => Ok(bound),
        _ => Err(ProbabilityDocumentError::Unsupported),
    }
}

pub(super) fn rank_limit(actual: u64) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::Rank,
        bound: MAX_RANK,
        actual,
    }
}

/// Each state's height: 0 at a decided state, else one more than its
/// highest positive successor.
fn heights(
    graph: &Graph,
    cx: &mut Cx<'_, '_>,
) -> Result<BTreeMap<Vec<u8>, u64>, ProbabilityDocumentError> {
    let mut ranks = BTreeMap::new();
    for label in model_graph::topological_order(graph, cx.cancel)?
        .into_iter()
        .rev()
    {
        poll(cx.cancel)?;
        let node = graph
            .states
            .get(&label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut rank = 0_u64;
        if node.terminal.is_none() {
            for edge in node.choices.iter().flatten() {
                if compare(&edge.probability, &rational(0, cx)?, cx)?
                    != std::cmp::Ordering::Greater
                {
                    continue;
                }
                let next = ranks
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                rank = rank.max(
                    u64::checked_add(*next, 1)
                        .filter(|rank| *rank <= MAX_RANK)
                        .ok_or_else(|| rank_limit(MAX_RANK + 1))?,
                );
            }
        }
        ranks.insert(label, rank);
    }
    Ok(ranks)
}

/// The claim's own quantity for a violated quantity `v`: `1 - v` for a
/// `>= θ` claim and `v` for a `<= θ` one, over exactly the graph's rows
/// (FR-201 "cyclic until and always").
#[implements("FR-203-AC-38", "FR-203-AC-39")]
pub(super) fn violated_values(
    graph: &Graph,
    certificate: &ExactProbabilityCertificate,
    bound: &Bound,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    let mut values = Vec::new();
    for row in &certificate.values {
        cx.tick()?;
        if !graph.states.contains_key(row.state.as_bytes()) {
            continue;
        }
        let value = match bound {
            Bound::AtLeast(_) => {
                let one = rational(1, cx)?;
                let complement = arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&one, &row.value),
                    cx,
                )?;
                super::cyclic_admission::scalar(&complement, cx.limits.scalar_bits)?;
                complement
            }
            Bound::AtMost(_) => super::arithmetic::owned_copy(cx.exec, &row.value).map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(record) => {
                    ProbabilityDocumentError::Stopped(record)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => {
                    ProbabilityDocumentError::Malformed
                }
            })?,
        };
        cx.charge(
            std::mem::size_of::<ExactProbabilityValue>().saturating_add(row.state.as_bytes().len()),
        )?;
        values.push(ExactProbabilityValue {
            state: row.state.clone(),
            value,
        });
    }
    Ok(values)
}

/// The subject graph of `claim`'s acyclic (`chain` false) or cyclic chain
/// profile, over the named states alone where `expand` is given.
#[implements("FR-1042-AC-11", "FR-1042-AC-25", "FR-201-AC-62")]
pub(super) fn subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    cx: &mut Cx<'_, '_>,
    chain: bool,
    expand: Option<&BTreeSet<Vec<u8>>>,
) -> Result<Subject, ProbabilityDocumentError> {
    poll(cx.cancel)?;
    if chain
        && (!matches!(
            claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Eventually(_)
                    | ReachTarget::Until(..)
                    | ReachTarget::Always(_),
                ..
            } | ProbForm::ExpectedReward { .. }
        ) || !infinite_trace(claim))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if !claim.fairness().is_empty() || !cx.with_context(|context| untimed(system, claim, context)) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if expand.is_some()
        && !matches!(claim.form(), ProbForm::ExpectedReward { .. })
        && super::partial_document::chain_of(claim) != Some(chain)
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let bindings = super::claim_subject::claim_bindings(system, claim)?;
    if chain
        && matches!(
            claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Until(..) | ReachTarget::Always(_),
                ..
            }
        )
        && bindings.len() > 1
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let references = bindings
        .iter()
        .map(|binding| binding.reference.clone())
        .collect::<Vec<_>>();
    let reference = references.first();
    let additional_bindings = references.get(1..).unwrap_or_default();
    let workload = super::claim_subject::claim_workload(system, claim)?;
    let bound = match &claim.form() {
        ProbForm::Reach { bound, .. } | ProbForm::ExpectedReward { bound, .. } => bound,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let optimization = claim_optimization(claim.scheduler(), bound);
    let plain = |graph, ranks| Subject {
        graph,
        optimization,
        ranks,
        event: None,
        failures: Vec::new(),
        reward: None,
    };
    match &claim.form() {
        ProbForm::ExpectedReward { .. } => {
            if !infinite_trace(claim) {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let (limits, cancel, identity) = (cx.limits, cx.cancel, cx.identity);
            let found = cx.with_scope(|scope| {
                reward_admission::reward_subject(
                    system,
                    claim,
                    if chain {
                        Profile::CyclicDtmc
                    } else {
                        Profile::Acyclic
                    },
                    limits,
                    cancel,
                    identity,
                    scope,
                    expand,
                )
            })?;
            let objective = found
                .objective
                .ok_or(ProbabilityDocumentError::Unsupported)?;
            Ok(Subject {
                reward: Some(objective),
                ..plain(found.graph, Some(found.ranks))
            })
        }
        ProbForm::Reach {
            target: target @ (ReachTarget::Until(..) | ReachTarget::Always(_)),
            ..
        } => {
            if chain {
                let found = state_classes(
                    system,
                    claim,
                    reference,
                    additional_bindings,
                    workload,
                    false,
                    cx,
                )?;
                Ok(Subject {
                    optimization: found.optimization,
                    event: state_event(claim),
                    ..plain(found.graph, found.ranks)
                })
            } else {
                if !infinite_trace(claim) {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let (graph, failures) = acyclic_state_events(
                    system,
                    target,
                    reference,
                    additional_bindings,
                    workload,
                    cx,
                )?;
                Ok(Subject {
                    event: state_event(claim),
                    failures,
                    ..plain(graph, None)
                })
            }
        }
        ProbForm::Reach {
            target: ReachTarget::Eventually(predicate),
            ..
        } if chain => {
            let (graph, ranks) = chain_eventual(
                system,
                predicate,
                reference,
                additional_bindings,
                workload,
                expand,
                cx,
            )?;
            Ok(plain(graph, Some(ranks)))
        }
        ProbForm::Reach {
            target: ReachTarget::Eventually(predicate),
            ..
        } => {
            let (graph, _) = graph(
                system,
                Ask {
                    target: Some(predicate),
                    binding: reference,
                    additional_bindings,
                    workload,
                    stop_at_target: true,
                    full: true,
                    capture: false,
                    expand,
                },
                cx,
            )?;
            model_graph::topological_order(&graph, cx.cancel)?;
            Ok(plain(graph, None))
        }
        _ => Err(ProbabilityDocumentError::Unsupported),
    }
}

/// The cyclic chain of an `eventually` claim: the whole graph has one
/// choice at each live state, stopped at the first target, ranked by
/// reverse distance to a target.
#[implements("FR-201-AC-11")]
fn chain_eventual(
    system: &ModelSystem<'_>,
    predicate: &CheckedPredicate,
    binding: Option<&ObjectReference>,
    additional_bindings: &[ObjectReference],
    workload: Option<&Workload>,
    expand: Option<&BTreeSet<Vec<u8>>>,
    cx: &mut Cx<'_, '_>,
) -> Result<(Graph, BTreeMap<Vec<u8>, u64>), ProbabilityDocumentError> {
    let (mut graph, _) = graph(
        system,
        Ask {
            target: Some(predicate),
            binding,
            additional_bindings,
            workload,
            stop_at_target: false,
            full: true,
            capture: false,
            expand,
        },
        cx,
    )?;
    for node in graph.states.values() {
        cx.tick()?;
        if node.choices.len() > 1 {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    stop_at_targets(&mut graph, cx)?;
    let (limits, cancel) = (cx.limits, cx.cancel);
    let ranks = cx.with_scope(|scope| reward_admission::progress_ranks(&graph, limits, cancel, scope))?;
    Ok((graph, ranks))
}

/// Keep the part reached from the initial state without passing a target;
/// a target keeps no choice. One unit for each state taken up and each edge
/// followed; the queue and seen set are dropped with the pass.
#[implements("FR-203-AC-38")]
pub(super) fn stop_at_targets(
    graph: &mut Graph,
    cx: &mut Cx<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let mut pending = VecDeque::from(graph.initials.clone());
    let mut seen = graph.initials.iter().cloned().collect::<BTreeSet<_>>();
    let mut stopped = BTreeMap::new();
    while let Some(label) = pending.pop_front() {
        cx.tick()?;
        let mut node = graph
            .states
            .remove(&label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if node.terminal == Some(true) {
            node.choices.clear();
        }
        for edge in node.choices.iter().flatten() {
            cx.tick()?;
            if seen.insert(edge.target.clone()) {
                pending.push_back(edge.target.clone());
            }
        }
        stopped.insert(label, node);
    }
    graph.states = stopped;
    Ok(())
}

/// A state's first-state outcome under an `until` or `always` target, and
/// whether it is an explicit failure (FR-201 "state-predicate events").
pub(super) fn outcome(
    system: &ModelSystem<'_>,
    target: &ReachTarget,
    binding: Option<&ObjectReference>,
    model: &ModelSimState,
    terminal: bool,
    cx: &mut Cx<'_, '_>,
) -> Result<(Option<bool>, bool), ProbabilityDocumentError> {
    let cancel = cx.cancel;
    let mut read = |predicate| -> Result<bool, ProbabilityDocumentError> {
        let readings = cx.with_context(|context| {
            system.state_predicates(model, &[(predicate, binding)], context)
        });
        poll(cancel)?;
        let readings = readings.map_err(|stop| {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
        })?;
        match readings.into_iter().next() {
            Some(PredicateReading::True) => Ok(true),
            Some(PredicateReading::False) => Ok(false),
            Some(PredicateReading::Refused(outcome)) => Err(ProbabilityDocumentError::Build(
                Box::new(ExactProbBuildIssue::PredicateShared(outcome)),
            )),
            Some(PredicateReading::Undefined { cause, .. }) => {
                Err(ProbabilityDocumentError::UndefinedPredicate(cause))
            }
            None => Err(ExactProbabilityGraphError::ExpansionRefused.into()),
        }
    };
    let (success, failure) = match target {
        ReachTarget::Until(from, target) => {
            let target = read(target)?;
            (target, !target && !read(from)?)
        }
        ReachTarget::Always(predicate) => {
            let holds = read(predicate)?;
            (holds && terminal, !holds)
        }
        ReachTarget::Eventually(_) => return Err(ProbabilityDocumentError::Unsupported),
    };
    Ok((
        if success {
            Some(true)
        } else if failure || terminal {
            Some(false)
        } else {
            None
        },
        failure,
    ))
}

/// The acyclic `until` or `always` graph: the whole graph is acyclic, then
/// the part reached before a decided state, with its explicit failures.
fn acyclic_state_events(
    system: &ModelSystem<'_>,
    target: &ReachTarget,
    binding: Option<&ObjectReference>,
    additional_bindings: &[ObjectReference],
    workload: Option<&Workload>,
    cx: &mut Cx<'_, '_>,
) -> Result<(Graph, Vec<Vec<u8>>), ProbabilityDocumentError> {
    let (mut whole, mut models) = graph(
        system,
        Ask {
            target: None,
            binding,
            additional_bindings,
            workload,
            stop_at_target: false,
            full: true,
            capture: true,
            expand: None,
        },
        cx,
    )?;
    model_graph::topological_order(&whole, cx.cancel)?;
    let mut failures = Vec::new();
    classify(
        &mut whole,
        &mut models,
        |model, terminal, cx| outcome(system, target, binding, model, terminal, cx),
        Some(&mut failures),
        cx,
    )?;
    Ok((whole, failures))
}

/// Read each state's outcome breadth-first from the initial state; a
/// decided state keeps no choice. One unit for each queue entry taken up and
/// each edge followed. A caller that retains the explicit failures passes
/// `failures`, which receives them ascending, each key charged.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
fn classify<M>(
    graph: &mut Graph,
    models: &mut BTreeMap<Vec<u8>, M>,
    mut outcome: impl FnMut(
        &M,
        bool,
        &mut Cx<'_, '_>,
    ) -> Result<(Option<bool>, bool), ProbabilityDocumentError>,
    mut failures: Option<&mut Vec<Vec<u8>>>,
    cx: &mut Cx<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let mut pending = VecDeque::from(graph.initials.clone());
    let mut classified = BTreeMap::new();
    while let Some(label) = pending.pop_front() {
        cx.tick()?;
        if classified.contains_key(&label) {
            continue;
        }
        let mut node = graph
            .states
            .remove(&label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let model = models
            .remove(&label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let (verdict, failure) = outcome(&model, node.choices.is_empty(), cx)?;
        node.terminal = verdict;
        if let Some(failures) = failures.as_deref_mut().filter(|_| failure) {
            cx.charge(label.len().saturating_add(std::mem::size_of::<Vec<u8>>()))?;
            failures.push(label.clone());
        }
        if verdict.is_some() {
            node.choices.clear();
        } else {
            for edge in node.choices.iter().flatten() {
                cx.tick()?;
                pending.push_back(edge.target.clone());
            }
        }
        classified.insert(label, node);
    }
    graph.states = classified;
    if let Some(failures) = failures {
        failures.sort();
    }
    Ok(())
}

/// The certificate graph of a cyclic `until` or `always` claim.
pub(super) struct StateClasses {
    pub(super) graph: Graph,
    pub(super) ranks: Option<BTreeMap<Vec<u8>, u64>>,
    pub(super) optimization: ProbabilityObjective,
}

/// FR-201's closed cyclic `until` and `always` profiles: the classification
/// graph where every decided state absorbs, its maximal end components, and
/// the certificate graph whose targets are the violating union: the decided
/// states that violate the claim and, where an undecided component violates
/// it, that component's states. The chain profile (`mdp` false) is ranked
/// by reverse distance to the union.
pub(super) fn state_classes(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    binding: Option<&ObjectReference>,
    additional_bindings: &[ObjectReference],
    workload: Option<&Workload>,
    mdp: bool,
    cx: &mut Cx<'_, '_>,
) -> Result<StateClasses, ProbabilityDocumentError> {
    let ProbForm::Reach { bound, target } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if state_event(claim).is_none() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (Bound::AtLeast(threshold) | Bound::AtMost(threshold)) = bound;
    if !claim.fairness().is_empty()
        || !infinite_trace(claim)
        || !cx.with_context(|context| untimed(system, claim, context))
        || compare(threshold, &rational(0, cx)?, cx)? != std::cmp::Ordering::Greater
        || compare(threshold, &rational(1, cx)?, cx)? != std::cmp::Ordering::Less
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if mdp && !matches!(claim.scheduler(), ProbScheduler::Every) {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let (mut graph, mut models) = graph(
        system,
        Ask {
            target: None,
            binding,
            additional_bindings,
            workload,
            stop_at_target: false,
            full: true,
            capture: true,
            expand: None,
        },
        cx,
    )?;
    let choosy = graph.states.values().any(|node| node.choices.len() > 1);
    for node in graph.states.values() {
        for choice in &node.choices {
            let mut mass = rational(0, cx)?;
            for edge in choice {
                cx.tick()?;
                if compare(&edge.probability, &rational(0, cx)?, cx)?
                    != std::cmp::Ordering::Greater
                {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                super::cyclic_admission::scalar(&edge.probability, cx.limits.scalar_bits)?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    cx,
                )?;
                super::cyclic_admission::scalar(&mass, cx.limits.scalar_bits)?;
            }
            if compare(&mass, &rational(1, cx)?, cx)? != std::cmp::Ordering::Equal {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
    }
    classify(
        &mut graph,
        &mut models,
        |model, terminal, cx| outcome(system, target, binding, model, terminal, cx),
        None,
        cx,
    )?;
    drop(models);
    // After classification, so an undefined predicate is reported first.
    if mdp != choosy {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let components = end_components(&graph, cx)?;
    // A `>= θ` claim is violated by a rejection, a `<= θ` claim by an
    // acceptance; a component holding no decided state accepts for always
    // and rejects for until.
    let violating = matches!(bound, Bound::AtMost(_));
    let undecided_accepts = matches!(target, ReachTarget::Always(_));
    let mut union = BTreeSet::new();
    for (label, node) in &graph.states {
        cx.tick()?;
        if node.terminal == Some(violating) {
            cx.charge(label.len().saturating_mul(2))?;
            union.insert(label.clone());
        }
    }
    if undecided_accepts == violating {
        for label in components.into_iter().flatten() {
            cx.tick()?;
            cx.charge(label.len().saturating_mul(2))?;
            union.insert(label);
        }
    }
    certificate_walk(&mut graph, &union, cx)?;
    let ranks = if mdp {
        None
    } else {
        let (limits, cancel) = (cx.limits, cx.cancel);
        Some(cx.with_scope(|scope| {
            reward_admission::progress_ranks(&graph, limits, cancel, scope)
        })?)
    };
    Ok(StateClasses {
        graph,
        ranks,
        optimization: match claim.scheduler() {
            ProbScheduler::Workload(_) => ProbabilityObjective::Workload,
            ProbScheduler::Every => ProbabilityObjective::Maximum,
        },
    })
}

/// The certificate graph of `graph`: reached from its initial state, each
/// state of `union` an absorbing target and each other decided state an
/// absorbing non-target. One unit for each queue entry taken up and each
/// edge followed.
#[implements("FR-203-AC-38")]
fn certificate_walk(
    graph: &mut Graph,
    union: &BTreeSet<Vec<u8>>,
    cx: &mut Cx<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    let mut pending = VecDeque::from(graph.initials.clone());
    let mut states = BTreeMap::new();
    while let Some(label) = pending.pop_front() {
        cx.tick()?;
        if states.contains_key(&label) {
            continue;
        }
        let mut node = graph
            .states
            .remove(&label)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if union.contains(&label) {
            node.terminal = Some(true);
            node.choices.clear();
        } else if node.terminal.is_some() {
            node.terminal = Some(false);
        } else {
            for edge in node.choices.iter().flatten() {
                cx.tick()?;
                pending.push_back(edge.target.clone());
            }
        }
        cx.charge(label.len().saturating_mul(3))?;
        states.insert(label, node);
    }
    graph.states = states;
    Ok(())
}

/// The maximal end components of `graph`, each as its state labels: a set
/// is refined by dropping every state with no action kept inside it, then
/// split by strongly connected components until it is one.
pub(super) fn end_components(
    graph: &Graph,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<Vec<Vec<u8>>>, ProbabilityDocumentError> {
    let labels: Vec<&Vec<u8>> = graph.states.keys().collect();
    let index: BTreeMap<&Vec<u8>, usize> = labels
        .iter()
        .enumerate()
        .map(|(at, label)| (*label, at))
        .collect();
    let mut actions: Vec<Vec<Vec<usize>>> = Vec::with_capacity(labels.len());
    for node in graph.states.values() {
        cx.tick()?;
        let mut rows = Vec::with_capacity(node.choices.len());
        for choice in &node.choices {
            let mut row = Vec::with_capacity(choice.len());
            for edge in choice {
                cx.tick()?;
                if compare(&edge.probability, &rational(0, cx)?, cx)?
                    == std::cmp::Ordering::Greater
                {
                    row.push(
                        *index
                            .get(&edge.target)
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                    );
                }
            }
            rows.push(row);
        }
        actions.push(rows);
    }
    cx.charge(
        actions
            .iter()
            .flatten()
            .map(Vec::len)
            .sum::<usize>()
            .saturating_add(labels.len())
            .saturating_mul(2 * std::mem::size_of::<usize>()),
    )?;
    let components =
        maximal_end_components(&actions, (0..labels.len()).collect(), &mut |_| true, cx)?;
    Ok(components
        .into_iter()
        .map(|set| set.into_iter().map(|at| labels[at].clone()).collect())
        .collect())
}

/// The maximal end components within `universe` of the action graph
/// `actions` (successor indexes per state and action), where `keep` says
/// whether an action may stay in a component.
pub(super) fn maximal_end_components(
    actions: &[Vec<Vec<usize>>],
    universe: BTreeSet<usize>,
    keep: &mut dyn FnMut((usize, usize)) -> bool,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<BTreeSet<usize>>, ProbabilityDocumentError> {
    let mut pending = VecDeque::from([universe]);
    let mut result = Vec::new();
    while let Some(mut set) = pending.pop_front() {
        loop {
            let mut kept = BTreeSet::new();
            for state in &set {
                cx.tick()?;
                if actions[*state].iter().enumerate().any(|(at, action)| {
                    !action.is_empty()
                        && keep((*state, at))
                        && action.iter().all(|next| set.contains(next))
                }) {
                    kept.insert(*state);
                }
            }
            if kept == set {
                break;
            }
            set = kept;
        }
        if set.is_empty() {
            continue;
        }
        let mut adjacent: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for state in &set {
            let row = adjacent.entry(*state).or_default();
            for (at, action) in actions[*state].iter().enumerate() {
                cx.tick()?;
                if !action.is_empty()
                    && keep((*state, at))
                    && action.iter().all(|next| set.contains(next))
                {
                    row.extend(action.iter().copied());
                }
            }
        }
        let parts = strongly_connected(&adjacent, cx)?;
        if parts.len() == 1 {
            result.push(set);
        } else {
            pending.extend(parts);
        }
    }
    result.sort();
    Ok(result)
}

/// The components of `adjacent` (edges to nodes outside it are ignored), from
/// the one shared SCC kernel, charging each of its units as a tick.
#[implements("FR-203-AC-41")]
fn strongly_connected(
    adjacent: &BTreeMap<usize, Vec<usize>>,
    cx: &mut Cx<'_, '_>,
) -> Result<Vec<BTreeSet<usize>>, ProbabilityDocumentError> {
    let nodes = adjacent.keys().copied().collect::<Vec<_>>();
    let local = nodes
        .iter()
        .enumerate()
        .map(|(index, node)| (*node, index))
        .collect::<BTreeMap<_, _>>();
    let inner = adjacent
        .values()
        .map(|row| {
            row.iter()
                .filter_map(|successor| local.get(successor).copied())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let groups = fsl_engine_kernel::model_check::scc::try_component_groups(
        nodes.len(),
        |node, at| inner[node].get(at).copied(),
        &mut || cx.tick(),
    )?;
    Ok(groups
        .into_iter()
        .map(|group| group.into_iter().map(|index| nodes[index]).collect())
        .collect())
}

/// Retain one bounded product state's ranking entry, and its target copy when
/// it is accepted: one unit for the state, then each copy's key bytes and
/// inline size, charged before the copy is made.
#[implements("FR-203-AC-38", "FR-203-AC-39")]
fn retain_bounded_state(
    cx: &mut Cx<'_, '_>,
    label: ProbabilityProductKey,
    rank: u64,
    accepted: bool,
    targets: &mut Vec<ProbabilityProductKey>,
    ranking: &mut Vec<(ProbabilityProductKey, u64)>,
) -> Result<(), ProbabilityDocumentError> {
    cx.tick()?;
    cx.charge(
        label
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, u64)>()),
    )?;
    if accepted {
        cx.charge(
            label
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
        )?;
        targets.push(label.clone());
    }
    ranking.push((label, rank));
    Ok(())
}

/// The producer's bounded formula document, read from its own product and
/// monitor (FR-201, FR-338): every product state's row key, the accepting
/// decided states as targets, each running state's monitor rank and 0 at a
/// decided state; with the fairness records of a fair bounded claim.
///
/// # Errors
/// `UnsupportedClaimForm` for a state with no formula control; the
/// monitor's refusal; the rank or key ceiling; the fair profile's or the
/// records' refusal; or the cancellation cause.
#[implements("FR-201-AC-48", "FR-203-AC-38", "FR-203-AC-39")]
#[allow(clippy::too_many_arguments)]
pub(super) fn bounded_proof_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    product: &crate::exact_probabilistic::ProbProduct,
    monitor: &fsl_eval::automaton::QualifiedBoundedMonitor,
    binding: Option<&ObjectReference>,
    certificate: &ExactProbabilityCertificate,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    use crate::exact_probabilistic::{FormulaState, MonitorState, MonitorVerdict};
    let mut cx = Cx::new(limits, cancel, exec);
    let ProbForm::Probability { bound, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let fairness = if claim.fairness().is_empty() {
        Vec::new()
    } else {
        super::fairness_records::admit_fair_profile(claim)?;
        records(system, claim, &mut cx)?
    };
    let io = fsl_replay::ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let mut targets = Vec::new();
    let mut ranking = Vec::with_capacity(product.states.len());
    for state in &product.states {
        // Each product state is taken up once for the document (one unit,
        // FR-203-AC-38, in `retain_bounded_state`); building the product was
        // charged by its owner.
        poll(cancel)?;
        let (rank, accepted) = match state.monitor {
            Some(MonitorState::Formula(FormulaState::Running(running))) => (
                monitor
                    .rank(running)
                    .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?,
                false,
            ),
            Some(MonitorState::Formula(FormulaState::Decided(verdict))) => {
                (0, verdict == MonitorVerdict::Accept)
            }
            _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
        };
        if rank > MAX_RANK {
            return Err(rank_limit(rank));
        }
        let label = super::bounded_product_key(state, binding, monitor, io, cancel)?;
        retain_bounded_state(&mut cx, label, rank, accepted, &mut targets, &mut ranking)?;
    }
    targets.sort();
    ranking.sort();
    let values = charged_rows(&certificate.values, &mut cx)?;
    Ok(assemble_probability_proof_document(
        ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            identity: item.clone(),
            targets,
            event: None,
            failures: Vec::new(),
            reward: None,
            optimization: claim_optimization(claim.scheduler(), bound),
            timed: None,
            values,
            ranking,
            policy: None,
        },
        ProofProfile::Exact,
        fairness,
    ))
}

/// Hand-written graphs and passes at a storage limit, shared by the document
/// producers' tests.
#[cfg(test)]
pub(super) mod pass_fixtures {
    use super::*;
    use crate::analyze::exact::model_graph::{Edge, Node};
    use crate::test_context::TestRoot;

    fn edge(target: &str) -> Edge {
        Edge {
            target: target.as_bytes().to_vec(),
            probability: fsl_replay::test_support::fixture_rational(1, 1),
        }
    }

    /// A graph from `(label, terminal, successors)` rows; the first row is
    /// initial and a row's successors form its one choice.
    pub(in crate::analyze::exact) fn graph(rows: &[(&str, Option<bool>, &[&str])]) -> Graph {
        Graph {
            initials: vec![rows[0].0.as_bytes().to_vec()],
            states: rows
                .iter()
                .map(|(label, terminal, successors)| {
                    let choice: Vec<Edge> = successors.iter().map(|target| edge(target)).collect();
                    (
                        label.as_bytes().to_vec(),
                        Node {
                            terminal: *terminal,
                            choices: if choice.is_empty() {
                                Vec::new()
                            } else {
                                vec![choice]
                            },
                        },
                    )
                })
                .collect(),
        }
    }

    fn limits(storage_bytes: u64) -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes,
            states: 16,
            edges: 16,
            scalar_bits: 128,
        }
    }

    pub(in crate::analyze::exact) type Pass<'p> =
        dyn Fn(&mut Cx<'_, '_>) -> Result<(), ProbabilityDocumentError> + 'p;

    /// Run `pass` with `storage` bytes of working storage.
    pub(in crate::analyze::exact) fn run(
        storage: u64,
        pass: &Pass<'_>,
    ) -> Result<(), ProbabilityDocumentError> {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let exec = ItemExec::new(root.exec(), u64::MAX);
        pass(&mut Cx::new(limits(storage), &cancel, &exec))
    }

    /// The pass completes on exactly `bytes` and stops one below.
    pub(in crate::analyze::exact) fn storage_limit(bytes: usize, pass: &Pass<'_>) {
        let bytes = u64::try_from(bytes).expect("a small byte count");
        run(bytes, pass).unwrap_or_else(|failure| panic!("{bytes} bytes: {failure:?}"));
        let short = run(bytes - 1, pass);
        assert!(
            matches!(
                short,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound,
                    ..
                }) if bound == bytes - 1
            ),
            "{} bytes: {short:?}",
            bytes - 1
        );
    }

    /// A set of keys the zero states are compared with.
    pub(in crate::analyze::exact) fn keys(labels: &[&str]) -> BTreeSet<Vec<u8>> {
        labels
            .iter()
            .map(|label| label.as_bytes().to_vec())
            .collect()
    }

    /// A one-byte-per-letter map of labels to `values`.
    pub(in crate::analyze::exact) fn labelled<T>(
        rows: impl IntoIterator<Item = (&'static str, T)>,
    ) -> BTreeMap<Vec<u8>, T> {
        rows.into_iter()
            .map(|(label, value)| (label.as_bytes().to_vec(), value))
            .collect()
    }
}

#[cfg(test)]
mod charge_tests {
    use super::pass_fixtures::{graph, keys, labelled, run, storage_limit};
    use super::*;
    use crate::test_context::TestRoot;
    use ix_trace_rs::trace;

    /// `stop_at_targets` over `a -> {b, c}`, `b` a target that returns to
    /// `a`: all three states stay and `b`'s edge is removed.
    #[trace("FR-203-AC-38")]
    #[test]
    fn the_stop_pass_keeps_every_state() {
        run(u64::MAX, &|cx| {
            let mut found = graph(&[
                ("a", None, &["b", "c"]),
                ("b", Some(true), &["a"]),
                ("c", Some(false), &[]),
            ]);
            stop_at_targets(&mut found, cx)?;
            assert_eq!(found.states.len(), 3);
            Ok(())
        })
        .expect("the pass completes");
    }

    /// `a -> {b, c}`: `b` decided true, `c` an explicit failure.
    fn classify_pass(
        cx: &mut Cx<'_, '_>,
        keep: bool,
    ) -> Result<Vec<Vec<u8>>, ProbabilityDocumentError> {
        let mut found = graph(&[("a", None, &["b", "c"]), ("b", None, &[]), ("c", None, &[])]);
        let mut models = labelled([("a", 'a'), ("b", 'b'), ("c", 'c')]);
        let mut failures = Vec::new();
        classify(
            &mut found,
            &mut models,
            |model, _, _| {
                Ok(match model {
                    'a' => (None, false),
                    'b' => (Some(true), false),
                    _ => (Some(false), true),
                })
            },
            keep.then_some(&mut failures),
            cx,
        )?;
        Ok(failures)
    }

    /// A retained failure is one key byte and one `Vec` inline; a caller
    /// that keeps no failures pays nothing.
    #[trace("FR-203-AC-39")]
    #[test]
    fn classification_charges_the_failures_it_retains() {
        storage_limit(1 + std::mem::size_of::<Vec<u8>>(), &|cx| {
            assert_eq!(classify_pass(cx, true)?, vec![b"c".to_vec()]);
            Ok(())
        });
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let mut cx = Cx::new(
            ProbabilityDocumentLimits {
                bytes: 1_000,
                storage_bytes: 0,
                states: 16,
                edges: 16,
                scalar_bits: 128,
            },
            &cancel,
            &exec,
        );
        assert!(classify_pass(&mut cx, false)
            .expect("the actual classification completes")
            .is_empty());
    }

    /// The certificate walk over the same shape with `c` in the union keeps
    /// all three states.
    #[trace("FR-203-AC-38")]
    #[test]
    fn the_certificate_walk_keeps_every_state() {
        run(u64::MAX, &|cx| {
            let mut found = graph(&[("a", None, &["b", "c"]), ("b", None, &[]), ("c", None, &[])]);
            certificate_walk(&mut found, &keys(&["c"]), cx)?;
            assert_eq!(found.states.len(), 3);
            Ok(())
        })
        .expect("the walk completes");
    }

    fn row(label: &str) -> ExactProbabilityValue {
        ExactProbabilityValue {
            state: key(label.as_bytes()),
            value: fsl_replay::test_support::fixture_rational(1, 1),
        }
    }

    fn members_graph() -> Graph {
        graph(&[
            ("a", None, &["b", "c"]),
            ("b", Some(true), &[]),
            ("c", Some(false), &[]),
        ])
    }

    /// The targets, failure, rows and ranking one assembly pass retains over
    /// `a -> {b, c}`: every key is one byte, so the storage is two rows, the
    /// target `b`, the failure `c` and two ranking entries.
    fn members_pass(cx: &mut Cx<'_, '_>) -> Result<(), ProbabilityDocumentError> {
        let rows = [row("a"), row("b")];
        let retained = charged_members(
            &members_graph(),
            &[b"c".to_vec()],
            &rows,
            [(b"a".to_vec(), 1_u64), (b"b".to_vec(), 0)],
            cx,
        )?;
        assert_eq!(retained.values.len(), 2);
        assert_eq!(retained.targets, vec![key(b"b")]);
        assert_eq!(retained.failures, vec![key(b"c")]);
        assert_eq!(retained.ranking.len(), 2);
        Ok(())
    }

    #[trace("FR-203-AC-39")]
    #[test]
    fn assembly_charges_each_retained_row_and_key_copy() {
        let rows = 2 * (std::mem::size_of::<ExactProbabilityValue>() + 1);
        let targets = std::mem::size_of::<ProbabilityProductKey>() + 1;
        let failures = std::mem::size_of::<ProbabilityProductKey>() + 1;
        let ranking = 2 * (std::mem::size_of::<(ProbabilityProductKey, u64)>() + 1);
        storage_limit(rows + targets + failures + ranking, &members_pass);
    }

    /// Two bounded states, `x` accepted and `y` not: the ranking entry of
    /// each plus the target copy of `x`.
    fn bounded_pass(cx: &mut Cx<'_, '_>) -> Result<(), ProbabilityDocumentError> {
        let (mut targets, mut ranking) = (Vec::new(), Vec::new());
        retain_bounded_state(cx, key(b"x"), 0, true, &mut targets, &mut ranking)?;
        retain_bounded_state(cx, key(b"y"), 3, false, &mut targets, &mut ranking)?;
        assert_eq!((targets.len(), ranking.len()), (1, 2));
        Ok(())
    }

    #[trace("FR-203-AC-39")]
    #[test]
    fn the_bounded_document_charges_each_retained_key_copy() {
        let entry = std::mem::size_of::<(ProbabilityProductKey, u64)>() + 1;
        let target = std::mem::size_of::<ProbabilityProductKey>() + 1;
        storage_limit(2 * entry + target, &bounded_pass);
    }

    /// A cancel during the document's decomposition returns the installed
    /// cause, never a result. `0 -> 1 -> 2 -> 0`, `2 -> 3`.
    #[trace("FR-203-AC-41")]
    #[test]
    fn the_document_decomposition_stops_on_cancel() {
        use filament_exact::CancelCause;
        use std::sync::atomic::{AtomicU64, Ordering};
        use std::sync::{Arc, OnceLock};

        let adjacent =
            BTreeMap::from([(0, vec![1]), (1, vec![2]), (2, vec![0, 3]), (3, Vec::new())]);
        // One decomposition under a handle that cancels with `cause` at its
        // `at`th poll: the result and the polls made.
        let decompose = |at: u64, cause: CancelCause| {
            let slot = Arc::new(OnceLock::<Cancel>::new());
            let weak = Arc::downgrade(&slot);
            let polls = Arc::new(AtomicU64::new(0));
            let observed = Arc::clone(&polls);
            let cancel = Cancel::observing(move || {
                if observed.fetch_add(1, Ordering::Relaxed) == at {
                    weak.upgrade()
                        .expect("the test owns the cancel slot")
                        .get()
                        .expect("the cancel slot is initialized")
                        .cancel(cause);
                }
            });
            slot.set(cancel.clone()).expect("initialize once");
            let root = TestRoot::with_cancel(&cancel);
            let exec = ItemExec::new(root.exec(), u64::MAX);
            let mut cx = Cx::new(
                ProbabilityDocumentLimits {
                    bytes: 1_000,
                    storage_bytes: 1_000,
                    states: 16,
                    edges: 16,
                    scalar_bits: 128,
                },
                &cancel,
                &exec,
            );
            let result = strongly_connected(&adjacent, &mut cx);
            (result, polls.load(Ordering::Relaxed))
        };
        let (complete, polls) = decompose(u64::MAX, CancelCause::Requested);
        assert_eq!(
            complete.expect("an uncancelled walk completes"),
            vec![BTreeSet::from([0, 1, 2]), BTreeSet::from([3])]
        );
        assert!(polls > 1, "the walk polls between its steps");
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            for at in [0, polls / 2] {
                let (result, _) = decompose(at, cause);
                assert!(
                    matches!(
                        result,
                        Err(ProbabilityDocumentError::Cancelled(found)) if found == cause
                    ),
                    "{at}"
                );
            }
        }
    }
}
