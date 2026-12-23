// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169 (ADR-022 GC-1 to GC-4): the certificate EN-1 returns with a
//! `Witnessed` or `Holds` state-graph outcome from an unreduced run, and
//! [`check_state_graph`], the core's checker of it.
//!
//! The checker reads nothing from the engine but the certificate. It
//! re-admits the subject through `ModelSystem` (FR-120), re-derives the
//! instance's `over` binding from the subject's universes, recomputes every
//! successor and evaluates every claim predicate with `fsl-eval`'s code. It
//! applies its rules in this order and rejects at the first failing state in
//! certificate order (ascending state key):
//!
//! 1. `Malformed`, before any recomputation: a closure entry is not a
//!    `filament.simulation.state-key/v1` encoding or is not strictly greater
//!    than the one before it, or a rank or count entry is unsorted,
//!    duplicated, names no closure state, counts above 2 or belongs to the
//!    list the claim's form does not carry;
//! 2. `InitialMissing`: an initial state is not in the closure;
//! 3. `SuccessorMissing`: a closure state the checker reached has a successor
//!    outside the closure; `BadState`: its expansion evaluated a contract
//!    conjunction undefined or refused, so its successors are not known, or
//!    it has no successor and FR-124 classifies it undefined or undecided,
//!    its `terminal when` predicates having no value there;
//! 4. `PredicateUndefined`: a claim predicate is undefined or refused at a
//!    reached state;
//! 5. by form: `possible` and `always possible` check ranks (`RankMissing`,
//!    `RankBroken`); `unique path` checks `H`'s order and counts
//!    (`OrderBroken`, `CountBroken`).
//!
//! Only states reached from the initial states are checked; an unreached
//! closure entry is never used, so it cannot help a false claim pass. The
//! reached states count against `max_states` and the recomputed successors
//! against `max_transitions`; `Malformed` reads the certificate once,
//! linearly, before any of that.
//!
//! **Counts.** A reached state with no count entry counts 0, so the states
//! with count 0 are closed under successors and hold no `to` node: none
//! reaches `to`. A state with count 0 or 1 that is no `to` node must have
//! every edge to a counted state go to an earlier state in the order, so its
//! count is well founded and exact; a count of 2 needs no order, since it
//! only refutes a `from` node and so is never trusted for acceptance. That
//! lets a cycle of `H` that no `from` node reaches be certified.

use ix_trace_rs::implements;
use std::collections::VecDeque;

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use filament_exact::{ObjectReference, Stop, ValueType};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelSimState, ModelSystem, NoClaimInstances, PredicateReading, TerminalClass,
};
use fsl_eval::simulation::{StateKey, StateKeyMap, StateKeySet, TransitionSystem};
use fsl_semantics::model::observation::AdmissionFailure;

use crate::certificate::check::{
    admit, expansion_halt, finish, stopped, widen, Budgets, Checker, Halt, Step,
};
use crate::certificate::closure::key_halt;
use crate::certificate::closure::{CertificateRejection, ClosureRefusal, TemporalCertificateCheck};
use crate::certificate::exact_ops::{growth, LentRoute, Route as _};
use crate::certificate::subject::CheckedSubject;
use crate::certificate::{CertificateLocus, CertificateRule};
use crate::limits::model_check_limits::ModelCheckLimits;
use crate::state_key::is_model_state_key;
pub(crate) use fsl_replay_base::model_check::state_graph_certificate::StateGraphCertificate;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// What [`check_state_graph`] checks: the model subject, re-admitted by the
/// checker from its own model input (FR-1051 "No producer objects"), the
/// claim and the instance's `over` binding.
pub struct StateGraphCertificateRequest<'a> {
    /// The model subject (FR-125): the package handle, binding, limits and
    /// proof bounds; the checker reads the model input from the package.
    pub subject: CheckedSubject<'a>,
    /// The checked claim.
    pub claim: &'a CheckedStateGraphClaim,
    /// The object the instance binds the claim's `over` parameter to; `None`
    /// for a claim with no `over`.
    pub over: Option<ObjectReference>,
}

/// FR-169: check `certificate` for `request`'s claim instance under
/// `limits` and the subject's own candidate bound, polling the execution
/// context at every state.
///
/// # Errors
///
/// [`ClosureRefusal`] when the subject does not admit, a root is unbounded,
/// the `over` binding is no instance of the subject, the subject has no
/// initial state, or a state cannot be encoded. A refusal is never an
/// acceptance.
#[implements("FR-125-AC-13", "FR-169-AC-9")]
pub fn check_state_graph(
    request: &StateGraphCertificateRequest<'_>,
    certificate: &StateGraphCertificate,
    limits: &ModelCheckLimits,
    exec: &mut EvalContext<'_>,
) -> Result<TemporalCertificateCheck, ClosureRefusal> {
    let requested_carried = Carried::of(request.claim.form());
    let shape = validate_certificate_shape(certificate, requested_carried, exec);
    if shape.is_err() {
        return finish(shape, &*exec);
    }
    let owned;
    let claim = match request.subject.package {
        super::subject::SubjectPackage::Source { package, .. } => package
            .checked()
            .state_graph_claims()
            .iter()
            .find(|claim| std::ptr::eq(*claim, request.claim))
            .ok_or_else(|| {
                ClosureRefusal::Item(fsl_replay_base::model_check::item::ItemRefusal::ClauseRoot(
                    fsl_replay_base::model_check::identity::ClauseRootRefusal::Undeclared {
                        name: request.claim.name().to_owned(),
                    },
                ))
            })?,
        super::subject::SubjectPackage::Package(owner) => {
            let occurrence = request
                .claim
                .occurrence()
                .ok_or(ClosureRefusal::NoInstance)?;
            owned = owner
                .state_graph_claim(
                    occurrence,
                    filament_semantic_value::checking::CheckingLimits::default().nodes(),
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|error| ClosureRefusal::NativeClause(Box::new(error)))?;
            &owned
        }
    };
    let carried = Carried::of(claim.form());
    if carried != requested_carried {
        let shape = validate_certificate_shape(certificate, carried, exec);
        if shape.is_err() {
            return finish(shape, &*exec);
        }
    }
    let simulation = crate::certificate::subject::subject_simulation(&request.subject);
    let budgets = Budgets::of(&simulation);
    let system = match admit(simulation, &request.subject.proof_bounds, exec) {
        Ok(system) => system,
        Err(ClosureRefusal::Admission(failure)) => match *failure {
            AdmissionFailure::Stopped(stop) => {
                return finish(Err(Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
                    crate::certificate::exact_ops::stopped_cause(Box::new(stop)),
                )))), &*exec);
            }
            failure => return Err(ClosureRefusal::Admission(Box::new(failure))),
        },
        Err(refusal) => return Err(refusal),
    };
    if claim.over().is_none()
        && system
            .try_initial(exec)
            .map_err(|stop| {
                ClosureRefusal::from_not_simulated(
                    fsl_eval::simulation::NotSimulated::native_construction(stop),
                )
            })?
            .is_empty()
    {
        return Err(ClosureRefusal::NoInitialState);
    }
    // FR-125 Instancing orders these refusals through `claim_instances`:
    // binding, no initial state, conflicting identity, then no instance.
    let over = bound_over(claim, request.over.as_ref(), &system, exec)?;
    let predicates = predicates(claim.form());
    let check = Check {
        system: &system,
        certificate,
        limits,
        budgets,
        exec: LentRoute::new(exec),
        over: over.as_ref(),
        claim,
        predicates: &predicates,
    };
    let run = check.run(claim.form());
    finish(run, &check.exec)
}

/// Checkpoint and admission cancellations carry the original cancellation source.
fn stop_halt(stop: Stop) -> Halt {
    match stop {
        Stop::Cancelled { cause } => Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
            IncompleteCause::Stopped {
                stop: Box::new(
                    fsl_foundation::stop_record::StopRecord::from_kernel(
                        Stop::Cancelled { cause },
                        "storage.workspace_bytes",
                    )
                    .expect("cancellation is a common stop record"),
                ),
            },
        ))),
        stop => Halt::Kernel(stop),
    }
}

/// The request's `over` binding, when it is one of the subject's instances
/// of the claim's `over` type (FR-125).
fn bound_over(
    claim: &CheckedStateGraphClaim,
    over: Option<&ObjectReference>,
    system: &ModelSystem<'_>,
    exec: &EvalContext<'_>,
) -> Result<Option<ObjectReference>, ClosureRefusal> {
    let stopped = |stop| {
        ClosureRefusal::from_not_simulated(fsl_eval::simulation::NotSimulated::Stopped(stop))
    };
    match (claim.over(), over) {
        (None, None) => Ok(None),
        (Some(parameter), Some(reference)) => {
            let instances = system
                .claim_instances(
                    &ValueType::Reference(parameter.object().clone()),
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|refusal| match refusal {
                    NoClaimInstances::NotSimulated(refusal) => {
                        ClosureRefusal::from_not_simulated(refusal)
                    }
                    NoClaimInstances::NoInitialState => ClosureRefusal::NoInitialState,
                    NoClaimInstances::NoInstance => ClosureRefusal::NoInstance,
                })?;
            for instance in instances.as_slice() {
                let bound = system
                    .written_reference(
                        parameter.object().clone(),
                        instance,
                        exec.bounds(),
                        exec.builder(),
                    )
                    .map_err(stopped)?
                    .map_err(ClosureRefusal::Fault)?;
                if bound == *reference {
                    return Ok(Some(bound));
                }
            }
            Err(ClosureRefusal::NoInstance)
        }
        (None, Some(_)) | (Some(_), None) => Err(ClosureRefusal::NoInstance),
    }
}

/// The roles of the claim's written predicates; an omitted `from` holds
/// everywhere and has none. Each is read through the evaluator port, keyed
/// by the claim's occurrence and the role.
fn predicates(form: &StateGraphForm) -> Vec<PredicateRole> {
    let all = match form.view() {
        StateGraphFormView::Possible { target } => vec![(PredicateRole::Target, target)],
        StateGraphFormView::AlwaysPossible { from, target } => {
            vec![(PredicateRole::From, from), (PredicateRole::Target, target)]
        }
        StateGraphFormView::UniquePath { from, to } => {
            vec![(PredicateRole::From, from), (PredicateRole::Target, to)]
        }
    };
    all.into_iter()
        .filter(|(_, predicate)| predicate.is_written())
        .map(|(role, _)| role)
        .collect()
}

/// The one entry list a certificate carries, by its claim's form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Carried {
    /// `possible` and `always possible`.
    Ranks,
    /// `unique path`.
    Counts,
}

impl Carried {
    fn of(form: &StateGraphForm) -> Self {
        match form.view() {
            StateGraphFormView::Possible { .. } | StateGraphFormView::AlwaysPossible { .. } => {
                Self::Ranks
            }
            StateGraphFormView::UniquePath { .. } => Self::Counts,
        }
    }
}

/// Stop at the first `Malformed` entry, reading the certificate once: closure
/// domain and order, then ranks, then counts, polling the execution context at every
/// closure state. Every entry of the list not `carried` is malformed.
fn validate_certificate_shape(
    certificate: &StateGraphCertificate,
    carried: Carried,
    exec: &EvalContext<'_>,
) -> Step<()> {
    let mut previous: Option<&StateKey> = None;
    for state in &certificate.closure {
        exec.bounds().poll().map_err(stop_halt)?;
        let encoded = is_model_state_key(state.as_bytes()).map_err(|_| {
            Halt::Check(Box::new(TemporalCertificateCheck::Stopped(
                IncompleteCause::ResourceExhausted,
            )))
        })?;
        let ordered = previous.is_none_or(|before| before < state);
        if !encoded || !ordered {
            return Err(reject(CertificateRule::Malformed, state.clone()));
        }
        previous = Some(state);
    }
    let entry = |index: u64| match usize::try_from(index)
        .ok()
        .and_then(|at| certificate.closure.get(at))
    {
        Some(state) => CertificateLocus::ModelKey(state.clone()),
        None => CertificateLocus::Entry { index },
    };
    let indices = certificate
        .ranks
        .iter()
        .map(|(index, _)| (*index, false))
        .collect::<Vec<_>>();
    let counted = certificate
        .counts
        .iter()
        .map(|(index, count, _)| (*index, *count > 2))
        .collect::<Vec<_>>();
    for (list, section) in [(Carried::Ranks, indices), (Carried::Counts, counted)] {
        let mut previous: Option<u64> = None;
        for (index, over) in section {
            let in_range = usize::try_from(index).is_ok_and(|at| at < certificate.closure.len());
            let ordered = previous.is_none_or(|before| before < index);
            if list != carried || !in_range || !ordered || over {
                return Err(Halt::Check(Box::new(TemporalCertificateCheck::Rejected(
                    CertificateRejection {
                        rule: CertificateRule::Malformed,
                        at: entry(index),
                    },
                ))));
            }
            previous = Some(index);
        }
    }
    Ok(())
}

fn reject(rule: CertificateRule, at: StateKey) -> Halt {
    Halt::Check(Box::new(TemporalCertificateCheck::Rejected(
        CertificateRejection {
            rule,
            at: CertificateLocus::ModelKey(at),
        },
    )))
}

/// A reached closure state: the successor of each of its edges, in
/// expansion order, one entry per edge.
struct Reached {
    state: ModelSimState,
    successors: Vec<StateKey>,
    /// Each written predicate's truth there.
    holds: Vec<(PredicateRole, bool)>,
}

impl Reached {
    /// Whether `role` holds; an unwritten predicate holds everywhere.
    fn holds(&self, role: PredicateRole) -> bool {
        self.holds
            .iter()
            .find(|(written, _)| *written == role)
            .is_none_or(|(_, holds)| *holds)
    }
}

struct Check<'c, 'a, 'e> {
    system: &'c ModelSystem<'a>,
    certificate: &'c StateGraphCertificate,
    limits: &'c ModelCheckLimits,
    budgets: Budgets,
    exec: LentRoute<'c, 'e>,
    over: Option<&'c ObjectReference>,
    claim: &'c CheckedStateGraphClaim,
    predicates: &'c [PredicateRole],
}

impl Check<'_, '_, '_> {
    fn poll(&self) -> Step<()> {
        self.exec.bounds().poll().map_err(stop_halt)
    }

    fn halt(&self, stop: &fsl_eval::simulation::ExpansionFailure) -> Halt {
        expansion_halt(stop, self.budgets, Checker::StateGraph)
    }

    fn member(&self, state: &StateKey) -> bool {
        self.certificate.closure.binary_search(state).is_ok()
    }

    /// The closure state an entry's index names; `malformed` admitted it.
    fn state_at(&self, index: u64) -> Step<StateKey> {
        usize::try_from(index)
            .ok()
            .and_then(|at| self.certificate.closure.get(at))
            .cloned()
            .ok_or_else(|| {
                Checker::StateGraph
                    .fault("admitted-entry-names-a-closure-state")
                    .into()
            })
    }

    #[implements("FR-169-AC-9")]
    fn run(&self, form: &StateGraphForm) -> Step<()> {
        self.poll()?;
        let mut initial = StateKeyMap::default();
        let initials = self
            .exec
            .eval(|ctx| self.system.try_initial(ctx))
            .map_err(|stop| {
                super::check::expansion_halt(&stop, self.budgets, Checker::StateGraph)
            })?;
        for state in initials {
            self.poll()?;
            let (bytes, _) = self
                .exec
                .read(|ctx| {
                    self.system.state_key(
                        &state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        ctx,
                    )
                })
                .map_err(key_halt)?;
            let key = StateKey::from_canonical_bytes(bytes);
            if !initial.contains_key(&key) {
                initial.insert(key, state);
            }
        }
        if let Some(missing) = initial
            .keys()
            .into_iter()
            .find(|state_key| !self.member(state_key))
        {
            return Err(reject(CertificateRule::InitialMissing, (*missing).clone()));
        }
        let mut reached = self.explore(&initial)?;
        self.read_predicates(reached.iter_mut())?;
        match form.view() {
            StateGraphFormView::Possible { .. } => {
                let ranks = self.ranks()?;
                if let Some(missing) = initial
                    .keys()
                    .into_iter()
                    .find(|state_key| !ranks.contains_key(state_key))
                {
                    return Err(reject(CertificateRule::RankMissing, missing.clone()));
                }
                self.check_ranks(&reached, &ranks)
            }
            StateGraphFormView::AlwaysPossible { .. } => {
                let ranks = self.ranks()?;
                if let Some((missing, _)) = reached.iter().into_iter().find(|(state_key, state)| {
                    state.holds(PredicateRole::From) && !ranks.contains_key(state_key)
                }) {
                    return Err(reject(CertificateRule::RankMissing, missing.clone()));
                }
                self.check_ranks(&reached, &ranks)
            }
            StateGraphFormView::UniquePath { .. } => self.check_counts(&reached),
        }
    }

    /// Every closure state reachable from `initial`, expanded, checking
    /// `SuccessorMissing` then `BadState` at the first failing state in
    /// certificate order.
    #[implements("FR-169-AC-11", "FR-169-AC-18")]
    fn explore(&self, initial: &StateKeyMap<ModelSimState>) -> Step<StateKeyMap<Reached>> {
        let mut reached: StateKeyMap<Reached> = StateKeyMap::default();
        let mut queue = VecDeque::new();
        let mut leaves = StateKeySet::default();
        let mut bad = StateKeySet::default();
        let mut edges: usize = 0;
        for (state_key, state) in initial.iter() {
            self.admit(&reached)?;
            reached.insert(
                state_key.clone(),
                Reached {
                    state: state.clone(),
                    successors: Vec::new(),
                    holds: Vec::new(),
                },
            );
            queue.push_back(state_key.clone());
        }
        while let Some(at) = queue.pop_front() {
            self.poll()?;
            let state = reached
                .get(&at)
                .map(|entry| entry.state.clone())
                .ok_or_else(|| Checker::StateGraph.fault("queued-state-is-reached"))?;
            let expansion = self
                .exec
                .eval(|ctx| self.system.successors(&state, ctx))
                .map_err(|stop| self.halt(&stop))?;
            if expansion.findings.iter().any(|finding| {
                finding.undefined_contract().is_some() || finding.is_refused_contract()
            }) {
                bad.insert(at.clone());
            } else if expansion.successors.is_empty() {
                // FR-124: `terminal when` is read where no transition is
                // enabled, and must have a value there.
                let class = self
                    .exec
                    .eval(|ctx| self.system.terminal_class(&state, false, ctx))
                    .map_err(|stop| self.halt(&stop))?;
                if matches!(
                    class,
                    TerminalClass::Undefined { .. } | TerminalClass::Undecided { .. }
                ) {
                    bad.insert(at.clone());
                }
            }
            let mut successors = Vec::new();
            growth(&mut successors, expansion.successors.len(), &self.exec)?;
            for (_, next) in expansion.successors {
                self.poll()?;
                if edges >= self.limits.limits.max_transitions {
                    return Err(stopped(
                        ModelCheckLimit::MaxTransitions,
                        widen(self.limits.limits.max_transitions),
                    ));
                }
                edges = edges.saturating_add(1);
                let (bytes, _) = self
                    .exec
                    .read(|ctx| {
                        self.system.state_key(
                            &next,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            ctx,
                        )
                    })
                    .map_err(key_halt)?;
                let key = StateKey::from_canonical_bytes(bytes);
                successors.push(key.clone());
                if !self.member(&key) {
                    leaves.insert(at.clone());
                    continue;
                }
                if !reached.contains_key(&key) {
                    self.admit(&reached)?;
                    reached.insert(
                        key.clone(),
                        Reached {
                            state: next,
                            successors: Vec::new(),
                            holds: Vec::new(),
                        },
                    );
                    queue.push_back(key);
                }
            }
            if let Some(entry) = reached.get_mut(&at) {
                entry.successors = successors;
            }
        }
        if let Some(first) = leaves.iter().next() {
            return Err(reject(CertificateRule::SuccessorMissing, (*first).clone()));
        }
        if let Some(first) = bad.iter().next() {
            return Err(reject(CertificateRule::BadState, (*first).clone()));
        }
        Ok(reached)
    }

    /// Refuse one more reached state past `max_states`.
    fn admit(&self, reached: &StateKeyMap<Reached>) -> Step<()> {
        if reached.len() >= self.limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                widen(self.limits.limits.max_states),
            ));
        }
        Ok(())
    }

    /// Read every written predicate at every reached state, in certificate
    /// order: `PredicateUndefined` at the first where one has no value.
    fn read_predicates<'r>(
        &self,
        states: impl Iterator<Item = (&'r StateKey, &'r mut Reached)>,
    ) -> Step<()> {
        let mut bodies = Vec::new();
        growth(&mut bodies, self.predicates.len(), &self.exec)?;
        for role in self.predicates {
            bodies.push((self.claim, *role, self.over));
        }
        for (state_key, entry) in states {
            self.poll()?;
            let readings = self
                .exec
                .eval(|ctx| {
                    self.system
                        .state_graph_predicates(&entry.state, &bodies, ctx)
                })
                .map_err(|stop| self.halt(&stop))?;
            let mut holds = Vec::new();
            growth(&mut holds, readings.len(), &self.exec)?;
            for (role, reading) in self.predicates.iter().zip(readings) {
                match reading {
                    PredicateReading::True => holds.push((*role, true)),
                    PredicateReading::False => holds.push((*role, false)),
                    PredicateReading::Undefined { .. } | PredicateReading::Refused(_) => {
                        return Err(reject(
                            CertificateRule::PredicateUndefined,
                            state_key.clone(),
                        ));
                    }
                }
            }
            entry.holds = holds;
        }
        Ok(())
    }

    fn ranks(&self) -> Step<StateKeyMap<u32>> {
        self.certificate
            .ranks
            .iter()
            .map(|(index, d)| Ok((self.state_at(*index)?, *d)))
            .collect()
    }

    /// `RankBroken`: a reached ranked state with `d = 0` where the target
    /// fails, or with `d > 0` and no successor ranked `d - 1`.
    fn check_ranks(&self, reached: &StateKeyMap<Reached>, ranks: &StateKeyMap<u32>) -> Step<()> {
        for (state_key, state) in reached.iter() {
            let Some(d) = ranks.get(state_key) else {
                continue;
            };
            let holds = match d.checked_sub(1) {
                None => state.holds(PredicateRole::Target),
                Some(next) => state
                    .successors
                    .iter()
                    .any(|successor| ranks.get(successor) == Some(&next)),
            };
            if !holds {
                return Err(reject(CertificateRule::RankBroken, state_key.clone()));
            }
        }
        Ok(())
    }

    /// `OrderBroken`, then `CountBroken`, over the reached states in
    /// certificate order (module docs, "Counts").
    fn check_counts(&self, reached: &StateKeyMap<Reached>) -> Step<()> {
        let counts: StateKeyMap<(u8, u64)> = self
            .certificate
            .counts
            .iter()
            .map(|(index, count, order)| Ok((self.state_at(*index)?, (*count, *order))))
            .collect::<Step<_>>()?;
        for (state_key, state) in reached.iter() {
            let Some((count, order)) = counts.get(state_key) else {
                continue;
            };
            if *count >= 2 || state.holds(PredicateRole::Target) {
                continue;
            }
            let backward = state.successors.iter().any(|successor| {
                counts
                    .get(successor)
                    .is_some_and(|(_, later)| later >= order)
            });
            if backward {
                return Err(reject(CertificateRule::OrderBroken, state_key.clone()));
            }
        }
        for (state_key, state) in reached.iter() {
            let count = counts.get(state_key).map_or(0, |(count, _)| *count);
            let expected = if state.holds(PredicateRole::Target) {
                1
            } else {
                state
                    .successors
                    .iter()
                    .map(|successor| counts.get(successor).map_or(0, |(count, _)| *count))
                    .fold(0u8, |sum, count| sum.saturating_add(count).min(2))
            };
            if count != expected || (state.holds(PredicateRole::From) && count != 1) {
                return Err(reject(CertificateRule::CountBroken, state_key.clone()));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// A state-key envelope ordered by `byte`, its first member.
    fn key(byte: u8) -> StateKey {
        StateKey::from_canonical_bytes(
            format!(
                "{{\"bounds\":{byte},\"control\":0,\"memory\":0,\"observations\":0,\
                 \"queues\":0,\"roles\":0,\"semantic\":0,\"type\":\"simulation-state\"}}"
            )
            .into_bytes(),
        )
    }

    /// The `Malformed` rule and locus `certificate` is rejected at, as a
    /// certificate carrying the `carried` list.
    fn at(
        carried: Carried,
        certificate: StateGraphCertificate,
    ) -> Option<(CertificateRule, CertificateLocus)> {
        let root = crate::exec_fixture::Root::new();
        let exec = root.ctx();
        match finish(
            validate_certificate_shape(&certificate, carried, &exec),
            &exec,
        ) {
            Ok(TemporalCertificateCheck::Accepted) => None,
            Ok(TemporalCertificateCheck::Rejected(rejection)) => {
                Some((rejection.rule, rejection.at))
            }
            other => panic!("the shape check neither stops nor refuses: {other:?}"),
        }
    }

    fn malformed_at(locus: CertificateLocus) -> Option<(CertificateRule, CertificateLocus)> {
        Some((CertificateRule::Malformed, locus))
    }

    fn comparison_owner() -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: u64::MAX,
            },
        )
    }

    fn assert_shape_rejection(
        _owner: &mut fsl_foundation::budget::OutputAdmission,
        actual: Option<(CertificateRule, CertificateLocus)>,
        expected: Option<(CertificateRule, CertificateLocus)>,
    ) {
        match (actual, expected) {
            (None, None) => {}
            (Some((actual_rule, actual)), Some((expected_rule, expected))) => {
                assert_eq!(actual_rule, expected_rule);
                match (actual, expected) {
                    (CertificateLocus::ModelKey(actual), CertificateLocus::ModelKey(expected)) => {
                        assert_eq!(
                            actual.as_bytes().cmp(expected.as_bytes()),
                            std::cmp::Ordering::Equal
                        )
                    }
                    (
                        CertificateLocus::Entry { index: actual },
                        CertificateLocus::Entry { index: expected },
                    ) => assert_eq!(actual, expected),
                    (actual, expected) => {
                        panic!("different certificate loci: {actual:?}, expected {expected:?}")
                    }
                }
            }
            (actual, expected) => panic!(
                "different certificate rejection presence: {actual:?}, expected {expected:?}"
            ),
        }
    }

    /// FR-169's `Malformed` rule, applied before any recomputation: an
    /// unsorted or duplicated closure, a rank naming no closure state, an
    /// unsorted rank and a count above 2 each reject at their entry.
    #[trace("TC-644")]
    #[test]
    fn malformed_entries_reject_before_recomputation() {
        let mut comparison = comparison_owner();
        let closure = vec![key(1), key(2)];
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    closure: vec![key(2), key(1)],
                    ..StateGraphCertificate::default()
                },
            ),
            malformed_at(CertificateLocus::ModelKey(key(1))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    closure: vec![key(1), key(1)],
                    ..StateGraphCertificate::default()
                },
            ),
            malformed_at(CertificateLocus::ModelKey(key(1))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    closure: closure.clone(),
                    ranks: vec![(0, 1), (2, 0)],
                    counts: Vec::new(),
                },
            ),
            malformed_at(CertificateLocus::Entry { index: 2 }),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    closure: closure.clone(),
                    ranks: vec![(1, 0), (0, 1)],
                    counts: Vec::new(),
                },
            ),
            malformed_at(CertificateLocus::ModelKey(key(1))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Counts,
                StateGraphCertificate {
                    closure: closure.clone(),
                    ranks: Vec::new(),
                    counts: vec![(1, 3, 0)],
                },
            ),
            malformed_at(CertificateLocus::ModelKey(key(2))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    closure: closure.clone(),
                    ranks: vec![(0, 1), (1, 0)],
                    counts: Vec::new(),
                },
            ),
            None,
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Counts,
                StateGraphCertificate {
                    closure,
                    ranks: Vec::new(),
                    counts: vec![(0, 1, 1), (1, 2, 0)],
                },
            ),
            None,
        );
    }

    /// FR-169-AC-15: an entry of the list the claim's form does not carry
    /// rejects at the state its index names, after the carried list's
    /// entries and, for `unique path`, before the counts.
    #[trace("TC-644", "FR-169-AC-15")]
    #[test]
    fn the_other_forms_list_is_malformed_in_stored_order() {
        let mut comparison = comparison_owner();
        let both = || StateGraphCertificate {
            closure: vec![key(1), key(2)],
            ranks: vec![(1, 0)],
            counts: vec![(0, 1, 1)],
        };
        assert_shape_rejection(
            &mut comparison,
            at(Carried::Ranks, both()),
            malformed_at(CertificateLocus::ModelKey(key(1))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(Carried::Counts, both()),
            malformed_at(CertificateLocus::ModelKey(key(2))),
        );
        assert_shape_rejection(
            &mut comparison,
            at(
                Carried::Ranks,
                StateGraphCertificate {
                    ranks: vec![(2, 0)],
                    ..both()
                },
            ),
            malformed_at(CertificateLocus::Entry { index: 2 }),
        );
    }

    /// FR-169-AC-14: a closure entry that is not a state-key encoding
    /// rejects at that entry, whatever its order: bytes that are no JSON,
    /// JSON that is no model state, and a model state not in RFC 8785 text.
    #[trace("TC-1197", "FR-169-AC-14")]
    #[test]
    fn a_closure_entry_that_is_no_state_key_is_malformed() {
        let mut comparison = comparison_owner();
        let spaced = [b" ".as_slice(), key(2).as_bytes()].concat();
        for bytes in [b"not-a-state-key".to_vec(), b"2".to_vec(), spaced] {
            let entry = StateKey::from_canonical_bytes(bytes);
            let certificate = StateGraphCertificate {
                closure: vec![entry.clone(), key(3)],
                ..StateGraphCertificate::default()
            };
            assert_shape_rejection(
                &mut comparison,
                at(Carried::Ranks, certificate),
                malformed_at(CertificateLocus::ModelKey(entry)),
            );
        }
    }
}
