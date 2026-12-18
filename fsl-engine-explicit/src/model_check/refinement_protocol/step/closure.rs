// SPDX-License-Identifier: AGPL-3.0-or-later
//! The protocol closure's discovery index is separate from exact replay witnesses.
use super::{
    charge_closure_path, fault, protocol_class, stop_verdict, AbstractProtocolSystem, Budget,
    ModelCheckLimit, ModelFinding, ProtocolCandidate, ProtocolTrace, ReachedLimit, RefinementRead,
    StepVerdict,
};
use filament_exact::Cancel;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_replay_base::model_check::fingerprint::{fingerprint, FingerprintOptions};
use fsl_replay_base::model_check::spill::{Resident, Scratch, SeenSet, SpillStorageError};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use ix_trace_rs::implements;

/// A protocol closure shares the product's resident ledger, seed and count.
pub(crate) struct ClosureSearch<'a> {
    resident: &'a Resident,
    ceiling: Option<u64>,
    fingerprint: Option<FingerprintOptions>,
    inputs: &'a mut u64,
    accounting: Option<&'a mut Result<ItemAccounting, AccountingError>>,
    output_owner: &'a mut OutputAdmission,
    cancel: &'a Cancel,
}

impl<'a> ClosureSearch<'a> {
    /// Bind the transient closure index to the enclosing refinement.
    pub(crate) fn new(
        resident: &'a Resident,
        ceiling: Option<u64>,
        fingerprint: Option<FingerprintOptions>,
        inputs: &'a mut u64,
        accounting: Option<&'a mut Result<ItemAccounting, AccountingError>>,
        output_owner: &'a mut OutputAdmission,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            resident,
            ceiling,
            fingerprint,
            inputs,
            accounting,
            output_owner,
            cancel,
        }
    }

    pub(super) fn admit_work(&mut self) -> Result<(), Box<StepVerdict>> {
        if self.cancel.poll() {
            if let Some(source) = self.cancel.cause() {
                return Err(Box::new(StepVerdict::Cancelled(source)));
            }
        }
        self.output_owner
            .admit_work(1)
            .map_err(|failure| match failure {
                OutputAdmissionFailure::Work { limit, .. } => {
                    Box::new(StepVerdict::Stopped(ReachedLimit {
                        limit: ModelCheckLimit::EvaluationMeter {
                            counter: filament_exact::LimitKind::WorkUnits,
                        },
                        value: limit,
                    }))
                }
                OutputAdmissionFailure::OutputBytes { .. } => {
                    Box::new(fault("closure-work-is-work"))
                }
            })
    }

    #[implements("FR-126-AC-33", "FR-621-AC-37")]
    fn identity<'k>(&mut self, key: &'k [u8]) -> std::borrow::Cow<'k, [u8]> {
        let Some(options) = self.fingerprint else {
            return key.into();
        };
        *self.inputs = self.inputs.saturating_add(1);
        if let Some(accounting) = self.accounting.as_deref_mut() {
            if let Ok(core) = accounting {
                if let Err(error) =
                    core.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                {
                    *accounting = Err(error);
                }
            }
        }
        fingerprint(options, key).into()
    }
}

#[derive(Debug)]
pub(crate) enum ClosureError {
    Verdict(Box<StepVerdict>),
    Storage(SpillStorageError),
}

impl From<Box<StepVerdict>> for ClosureError {
    fn from(verdict: Box<StepVerdict>) -> Self {
        Self::Verdict(verdict)
    }
}

impl From<SpillStorageError> for ClosureError {
    fn from(error: SpillStorageError) -> Self {
        Self::Storage(error)
    }
}

#[implements("FR-148-AC-15")]
#[implements("FR-148-AC-8")]
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub(crate) fn protocol_closure_traces(
    refinement: &dyn RefinementRead,
    system: &AbstractProtocolSystem<'_>,
    seeds: Vec<ProtocolTrace>,
    remaining_transitions: u64,
    transition_limit: u64,
    retained: Option<&Budget>,
    mut search: ClosureSearch<'_>,
) -> Result<
    (
        Vec<fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef>,
        u64,
    ),
    ClosureError,
> {
    let internal: std::collections::BTreeSet<&str> =
        super::super::read::abstract_internal_names(refinement).collect();
    let mut expanded = 0_u64;
    use fsl_replay_base::certificate::simulation::vocabulary::{ProtocolPathNode, ProtocolPathRef};
    let mut paths = Vec::<ProtocolPathRef>::new();
    let mut expansions = std::collections::BTreeMap::<
        Vec<u8>,
        Vec<(
            std::sync::Arc<fsl_eval::simulation::protocol::ProtocolTransition>,
            std::sync::Arc<ProtocolCandidate>,
        )>,
    >::new();
    let mut findings = std::collections::BTreeMap::<Vec<u8>, Option<_>>::new();
    let mut closure_states =
        std::collections::BTreeMap::<Vec<u8>, std::sync::Arc<ProtocolCandidate>>::new();
    let mut closure_transitions = std::collections::BTreeMap::new();
    for seed in seeds.into_iter().map(std::sync::Arc::new) {
        let resident = search.resident;
        let _nested = if let Some(value) = search.ceiling {
            Some(
                resident
                    .try_reserve(Resident::nested_index_bytes())
                    .ok_or_else(|| {
                        Box::new(StepVerdict::Stopped(ReachedLimit {
                            limit: ModelCheckLimit::SpillMemoryBytes,
                            value,
                        }))
                    })?,
            )
        } else {
            None
        };
        let mut known = SeenSet::new();
        let mut scratch = None;
        let outcome = (|| -> Result<(), ClosureError> {
            let mut closure_paths = Vec::new();
            let seed_candidate = seed.candidates.last().unwrap_or(&seed.start);
            let seed_key = system
                .state_key(seed_candidate)
                .map_err(|_| Box::new(fault("protocol-state-encodes")))?
                .0;
            if !closure_states.contains_key(&seed_key) {
                charge_closure_path(retained, &seed_key)?;
            }
            closure_states
                .entry(seed_key.clone())
                .or_insert_with(|| std::sync::Arc::new(seed_candidate.clone()));
            // Discovery ordinals in the retained witness vector are the FIFO.
            // Only this seed's newly discovered paths participate in this walk.
            let first = paths.len();
            let mut cursor = first;
            known.insert(
                &search.identity(&seed_key),
                first,
                search.ceiling,
                &mut scratch,
            )?;
            paths.push(ProtocolPathRef {
                seed: seed.clone(),
                tail: None,
            });
            while cursor < paths.len() {
                let at = cursor;
                cursor += 1;
                let previous = paths[at].tail.clone();
                let key = previous
                    .as_ref()
                    .map_or(&seed_key, |tail| &tail.candidate_key);
                let state = closure_states
                    .get(key)
                    .ok_or_else(|| Box::new(fault("protocol-closure-queue-has-candidate")))?
                    .clone();
                if !expansions.contains_key(key) {
                    if expanded >= remaining_transitions {
                        return Err(Box::new(StepVerdict::Stopped(ReachedLimit {
                            limit: ModelCheckLimit::MaxTransitions,
                            value: transition_limit,
                        }))
                        .into());
                    }
                    search.admit_work()?;
                    let expansion = system
                        .successors(state.as_ref())
                        .map_err(|stop| Box::new(stop_verdict(system.model(), stop)))?;
                    expanded = expanded.saturating_add(
                        u64::try_from(expansion.successors.len()).unwrap_or(u64::MAX),
                    );
                    if expanded > remaining_transitions {
                        return Err(Box::new(StepVerdict::Stopped(ReachedLimit {
                            limit: ModelCheckLimit::MaxTransitions,
                            value: transition_limit,
                        }))
                        .into());
                    }
                    let finding = expansion.findings.iter().find_map(|finding| {
                        let ModelFinding::ContractUndetermined {
                            transition, clause, ..
                        } = finding
                        else {
                            return None;
                        };
                        Some((transition.clone(), clause.clone()))
                    });
                    let mut closure_successors = Vec::new();
                    for (transition, post) in expansion.successors {
                        let Some(class) = protocol_class(system, &transition) else {
                            continue;
                        };
                        if !internal.contains(class.as_str()) {
                            continue;
                        }
                        let (post_key, _) = system
                            .state_key(&post)
                            .map_err(|_| Box::new(fault("protocol-state-encodes")))?;
                        let transition_key = system
                            .transition_key(&transition)
                            .map_err(|_| Box::new(fault("protocol-transition-encodes")))?;
                        let edge_key = (key.clone(), transition_key, post_key.clone());
                        let is_new_candidate = !closure_states.contains_key(&post_key);
                        if is_new_candidate
                            && u64::try_from(closure_states.len()).unwrap_or(u64::MAX)
                                >= system.model().max_candidates()
                        {
                            return Err(Box::new(StepVerdict::Stopped(ReachedLimit {
                                limit: ModelCheckLimit::MaxCandidates,
                                value: system.model().max_candidates(),
                            }))
                            .into());
                        }
                        search.admit_work()?;
                        if is_new_candidate {
                            charge_closure_path(retained, &post_key)?;
                        }
                        if !closure_transitions.contains_key(&edge_key) {
                            charge_closure_path(retained, &edge_key.1)?;
                        }
                        let shared_transition = closure_transitions
                            .entry(edge_key)
                            .or_insert_with(|| std::sync::Arc::new(transition))
                            .clone();
                        let shared_candidate = closure_states
                            .entry(post_key)
                            .or_insert_with(|| std::sync::Arc::new(post))
                            .clone();
                        closure_successors.push((shared_transition, shared_candidate));
                    }
                    findings.insert(key.clone(), finding);
                    expansions.insert(key.clone(), closure_successors);
                }
                let closure_finding = findings
                    .get(key)
                    .ok_or_else(|| Box::new(fault("protocol-closure-finding-is-cached")))?;
                if let Some((transition, clause)) = closure_finding {
                    let transition = transition.clone();
                    let clause = clause.clone();
                    let path =
                        fsl_replay_base::certificate::simulation::vocabulary::ProtocolPathRef {
                            seed: seed.clone(),
                            tail: previous.clone(),
                        };
                    let trace = super::super::path::materialize_protocol_path(&path);
                    return Err(Box::new(StepVerdict::ProtocolContractUndetermined {
                        candidate: Box::new(state.as_ref().clone()),
                        transition,
                        clause,
                        trace: Box::new(trace),
                    })
                    .into());
                }
                let closure_successors = expansions
                    .get(key)
                    .ok_or_else(|| Box::new(fault("protocol-closure-expansion-is-cached")))?;
                let repeated_start = closure_paths.len();
                for (transition, post_candidate) in closure_successors {
                    let post_key = system
                        .state_key(post_candidate.as_ref())
                        .map_err(|_| Box::new(fault("protocol-state-encodes")))?
                        .0;
                    let identity = search.identity(&post_key);
                    let hit = known.get(&identity)?;
                    // Witnesses already retain the complete candidate keys. On a
                    // digest collision consult those keys before discarding a
                    // match that may establish an abstract implementation.
                    let repeated = hit.and_then(|id| {
                        if paths
                            .get(id)
                            .is_some_and(|path| path.endpoint_key() == post_key)
                        {
                            Some(id)
                        } else {
                            paths[first..]
                                .iter()
                                .position(|path| path.endpoint_key() == post_key)
                                .map(|offset| first + offset)
                        }
                    });
                    if let Some(target) = repeated {
                        // The transition interner above keys each Arc by the full
                        // source, transition and target. Keep the first such edge.
                        if !closure_paths[repeated_start..]
                            .iter()
                            .any(|(_, edge, _)| std::sync::Arc::ptr_eq(edge, transition))
                        {
                            closure_paths.push((at, transition.clone(), target));
                        }
                        continue;
                    }
                    charge_closure_path(retained, &post_key)?;
                    if hit.is_none() {
                        known.insert(&identity, paths.len(), search.ceiling, &mut scratch)?;
                    }
                    paths.push(ProtocolPathRef {
                        seed: seed.clone(),
                        tail: Some(std::sync::Arc::new(ProtocolPathNode {
                            previous: previous.clone(),
                            transition: transition.clone(),
                            candidate: post_candidate.clone(),
                            candidate_key: post_key,
                        })),
                    });
                }
            }
            // The stable final sort groups endpoint keys. For equal endpoints
            // discovery paths must still precede recurring edges for this seed.
            for (at, transition, target) in closure_paths {
                let post_key = paths[target].endpoint_key();
                let candidate = closure_states
                    .get(post_key)
                    .ok_or_else(|| Box::new(fault("protocol-closure-target-has-candidate")))?;
                let previous = paths[at].tail.clone();
                charge_closure_path(retained, post_key)?;
                paths.push(ProtocolPathRef {
                    seed: seed.clone(),
                    tail: Some(std::sync::Arc::new(ProtocolPathNode {
                        previous,
                        transition,
                        candidate: candidate.clone(),
                        candidate_key: post_key.to_vec(),
                    })),
                });
            }
            Ok(())
        })();
        let cleanup = known
            .close()
            .and(scratch.as_mut().map_or(Ok(()), Scratch::remove));
        if !matches!(outcome, Err(ClosureError::Storage(_))) {
            cleanup?;
        }
        outcome?;
    }
    paths.sort_by(|left, right| left.endpoint_key().cmp(right.endpoint_key()));
    Ok((paths, expanded))
}
