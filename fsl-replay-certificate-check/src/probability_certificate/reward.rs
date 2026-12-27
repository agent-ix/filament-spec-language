// SPDX-License-Identifier: AGPL-3.0-or-later
//! Named-reward admission, first-target graphs and independently evaluated costs.

use super::*;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_exact::{Identifier, Value as ExactValue, ValueType};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum RewardProfile {
    Acyclic,
    CyclicDtmc,
    CyclicMdp,
}

test_support_public!(pub(crate),
/// Actual independently checked cyclic reward stages.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RewardProbabilityPhase {
    /// Checked reward identity and unit resolution.
    Unit,
    /// Full original-subject admission.
    Original,
    /// Raw and full key construction.
    Key,
    /// Initial first-target traversal.
    Stopped,
    /// A stopped-traversal predicate has actually been read.
    Predicate,
    /// Qualified outgoing draws have actually been expanded.
    Draw,
    /// One actual draw's reward is about to be evaluated.
    Reward,
    /// Reverse-distance witness construction.
    Ranks,
    /// Offered properness rank checking.
    Progress,
    /// Exact reward Bellman arithmetic.
    Arithmetic,
});

pub(super) struct RewardControl<'a> {
    cancel: &'a Cancel,
    #[cfg(feature = "test-support")]
    observe: std::cell::RefCell<Option<&'a mut dyn FnMut(RewardProbabilityPhase)>>,
}
impl<'a> RewardControl<'a> {
    pub(super) fn new(cancel: &'a Cancel) -> Self {
        Self {
            cancel,
            #[cfg(feature = "test-support")]
            observe: std::cell::RefCell::new(None),
        }
    }
    #[cfg(feature = "test-support")]
    pub(super) fn observing(
        cancel: &'a Cancel,
        observe: &'a mut dyn FnMut(RewardProbabilityPhase),
    ) -> Self {
        Self {
            cancel,
            observe: std::cell::RefCell::new(Some(observe)),
        }
    }
    pub(super) fn phase(
        &self,
        phase: RewardProbabilityPhase,
    ) -> Result<(), ProbabilityDocumentError> {
        #[cfg(feature = "test-support")]
        if let Some(observe) = self.observe.borrow_mut().as_mut() {
            observe(phase);
        }
        #[cfg(not(feature = "test-support"))]
        let _ = phase;
        poll_cancel(self.cancel)?;
        Ok(())
    }
}

pub(super) struct RewardGraph {
    pub(super) objective: ProbabilityRewardObjective,
    pub(super) costs: BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>,
}

/// Check a finite DTMC action's Bellman value. An edge to an infinite state
/// gives no finite value. Only an arithmetic bit stop permits trying the
/// equivalent factored sum for an action with a uniform immediate reward.
#[implements("FR-201-AC-35", "FR-201-AC-38")]
pub(super) fn exact_dtmc_action_value(
    choice: &[ProbabilityEdge],
    costs: Option<&[Rational]>,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    infinite: &BTreeSet<ProbabilityProductKey>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let value = (|| {
        let mut sum = meter.integer(0)?;
        for (index, edge) in choice.iter().enumerate() {
            visit(cancel, meter)?;
            if edge.probability.is_zero() {
                continue;
            }
            if infinite.contains(&edge.target) {
                return Ok(None);
            }
            let continuation = values
                .get(&edge.target)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let cost = costs
                .and_then(|costs| costs.get(index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let term = meter.mul(&edge.probability, &meter.add(cost, continuation)?)?;
            sum = super::document::arithmetic(
                filament_exact::RationalArithmetic::Add(&sum, &term),
                meter,
                cancel,
            )?;
        }
        Ok(Some(sum))
    })();
    match value {
        Err(error)
            if matches!(&error, ProbabilityDocumentError::Stopped(stop)
                if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && stop.setting == Some("value.integer_bits")) =>
        {
            let factored = uniform_charge_value(choice, costs, values, infinite, meter, cancel)?;
            factored.map_or(Err(error), |value| Ok(Some(value)))
        }
        value => value,
    }
}

fn uniform_charge_value(
    choice: &[ProbabilityEdge],
    costs: Option<&[Rational]>,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    infinite: &BTreeSet<ProbabilityProductKey>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let Some(costs) = costs.filter(|costs| costs.len() == choice.len()) else {
        return Ok(None);
    };
    let mut charge = None;
    for (edge, cost) in choice.iter().zip(costs) {
        visit(cancel, meter)?;
        if edge.probability.is_zero() {
            continue;
        }
        if negative(&edge.probability)
            || infinite.contains(&edge.target)
            || charge.is_some_and(|charge| charge != cost)
        {
            return Ok(None);
        }
        charge = Some(cost);
    }
    let Some(charge) = charge else {
        return Ok(None);
    };
    let mut mass = meter.integer(0)?;
    let mut future = meter.integer(0)?;
    for edge in choice {
        visit(cancel, meter)?;
        if edge.probability.is_zero() {
            continue;
        }
        let Some(continuation) = values.get(&edge.target) else {
            return Ok(None);
        };
        mass = meter.add(&mass, &edge.probability)?;
        let term = meter.mul(&edge.probability, continuation)?;
        future = meter.add(&future, &term)?;
    }
    if !meter.cmp(&mass, &meter.integer(1)?)?.is_eq() {
        return Ok(None);
    }
    // For unit total mass, the common charge contributes exactly once.
    meter.add(charge, &future).map(Some)
}

/// Resolve the actual checked model reward and selected numeric unit.
#[implements("FR-940-AC-39")]
pub(super) fn objective(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    name: &Identifier,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    storage: &mut u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityRewardObjective, ProbabilityDocumentError> {
    let value_type = system
        .reward_value_type(claim.subject(), name.as_str())
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    charge(storage, limits.storage_bytes, name.as_str().len() as u64)?;
    let unit = match value_type {
        ValueType::Integer | ValueType::Int(_) => None,
        ValueType::Quantity(unit) => {
            if let Some(terms) = unit.compound_terms() {
                for (_, exponent) in terms {
                    poll_cancel(cancel)?;
                    let bits = exponent.magnitude_bits();
                    if bits > limits.scalar_bits {
                        return Err(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::RationalBits,
                            bound: limits.scalar_bits,
                            actual: bits,
                        });
                    }
                    charge(
                        storage,
                        limits.storage_bytes,
                        (std::mem::size_of::<(filament_exact::NodeKey, Integer)>() as u64)
                            .saturating_add(bits.div_ceil(8)),
                    )?;
                }
            }
            Some(unit.clone())
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let model = if let Some(package) = system.source_package() {
        package
            .checker_record()
            .model_roots()
            .find(|(selection, _)| **selection == claim.subject().package)
            .map(|(_, node)| node)
            .ok_or(ProbabilityDocumentError::Unsupported)?
    } else {
        let package = system
            .input()
            .package_owner()
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .package();
        let occurrence =
            super::claim_occurrence(system, claim).ok_or(ProbabilityDocumentError::Unsupported)?;
        let node_key = |node| {
            package
                .node_key(node, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))
        };
        let mut found = None;
        for read in package.package().probabilistic_claims() {
            poll_cancel(cancel)?;
            if node_key(&read.node)?.as_ref() == Some(occurrence.node()) {
                found = Some(read);
                break;
            }
        }
        let read = found.ok_or(ProbabilityDocumentError::Unsupported)?;
        node_key(&read.subject)?.ok_or(ProbabilityDocumentError::Unsupported)?
    };
    Ok(ProbabilityRewardObjective {
        model,
        name: name.clone(),
        unit,
    })
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FR-201-AC-68")]
#[implements("FR-201-AC-91", "FSpec-FR-412-AC-45")]
pub(super) fn enumerate(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    name: &Identifier,
    until: &CheckedPredicate,
    bindings: &[Option<&ObjectReference>],
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    profile: RewardProfile,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    meter: &ProbabilityCheck<'_>,
    used: &mut u64,
    control: &RewardControl<'_>,
) -> Result<
    (
        CheckerGraph,
        BTreeMap<ProbabilityProductKey, u64>,
        RewardGraph,
    ),
    ProbabilityDocumentError,
> {
    poll_cancel(cancel)?;
    let storage = std::cell::RefCell::new(used);
    control.phase(RewardProbabilityPhase::Unit)?;
    let objective = objective(
        system,
        claim,
        name,
        limits,
        cancel,
        &mut storage.borrow_mut(),
        meter,
    )?;
    let costs = std::cell::RefCell::new(BTreeMap::new());
    let failure = std::cell::RefCell::new(None);
    let issue = std::cell::RefCell::new(None);
    let mut remaining_edges = limits.edges;
    let key_of = |state: &ModelSimState, binding: Option<&ObjectReference>| {
        control
            .phase(RewardProbabilityPhase::Key)
            .map_err(|error| {
                *failure.borrow_mut() = Some(error);
                ExactProbabilityGraphError::ExpansionRefused
            })?;
        let mut storage = storage.borrow_mut();
        let mut admission =
            ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, cancel);
        let encoded = (|| {
            let bytes =
                system.state_key_bytes_with_budget(state, identity, &admission.meter().ctx())?;
            model_product_key_with_budget(binding, &bytes, identity, &admission.meter().ctx())
        })();
        encoded
            .map_err(|error| admission.refusal(error))
            .map_err(|error| {
                *failure.borrow_mut() = Some(error);
                ExactProbabilityGraphError::ExpansionRefused
            })
    };
    let collect_costs = std::cell::Cell::new(profile == RewardProfile::Acyclic);
    let mut explore = |target: Option<&CheckedPredicate>, stop_at_target: bool| {
        enumerate_model_graph_visiting_bindings(
            system,
            target,
            bindings,
            limits.states,
            limits.edges,
            cancel,
            meter,
            stop_at_target,
            expand,
            &key_of,
            &mut |bytes| {
                charge(
                    &mut storage.borrow_mut(),
                    limits.storage_bytes,
                    bytes as u64,
                )
                .map_err(|error| {
                    *failure.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })
            },
            &mut |state, _| {
                let mut storage = storage.borrow_mut();
                let mut admission =
                    ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, cancel);
                model_distributions_with_budget(
                    system,
                    state,
                    workload,
                    identity,
                    &mut admission,
                    cancel,
                )
                .map_err(|error| {
                    *failure.borrow_mut() = Some(error);
                    ExactProbabilityGraphError::ExpansionRefused
                })
            },
            if profile == RewardProfile::Acyclic {
                ModelVisitPhase::BeforeTarget
            } else {
                ModelVisitPhase::AfterTarget
            },
            &mut |key, state, terminal| {
                if collect_costs.get() && profile != RewardProfile::Acyclic {
                    control
                        .phase(RewardProbabilityPhase::Predicate)
                        .map_err(|error| {
                            *failure.borrow_mut() = Some(error);
                            ExactProbabilityGraphError::ExpansionRefused
                        })?;
                }
                if !collect_costs.get()
                    || profile != RewardProfile::Acyclic && terminal == Some(true)
                {
                    return Ok(());
                }
                let mut storage = storage.borrow_mut();
                let result = charge(
                    &mut storage,
                    limits.storage_bytes,
                    (key.as_bytes().len() as u64)
                        .saturating_add(std::mem::size_of::<Vec<Vec<Rational>>>() as u64),
                )
                .and_then(|()| {
                    step_costs(
                        system,
                        state,
                        &objective,
                        workload,
                        limits,
                        cancel,
                        identity,
                        &mut storage,
                        meter,
                        &mut remaining_edges,
                        control,
                    )
                });
                match result {
                    Ok(rows) => {
                        costs.borrow_mut().insert(key.clone(), rows);
                        Ok(())
                    }
                    Err(error) => {
                        *failure.borrow_mut() = Some(error);
                        Err(ExactProbabilityGraphError::ExpansionRefused)
                    }
                }
            },
            &mut |cause| {
                *failure.borrow_mut() = Some(ProbabilityDocumentError::UndefinedPredicate(cause))
            },
            &mut |failure| *issue.borrow_mut() = Some(failure),
        )
    };
    if profile != RewardProfile::Acyclic {
        // Original model admission does not evaluate the query predicate or
        // accumulated costs. Its full exploration remains caller-controlled.
        control.phase(RewardProbabilityPhase::Original)?;
        let original = finish_graph(explore(None, false), &failure, &issue)?;
        for state in original.states.values() {
            poll_cancel(cancel)?;
            if profile == RewardProfile::CyclicDtmc
                && !state.choices.is_empty()
                && state.choices.len() != 1
            {
                return Err(ProbabilityDocumentError::Unsupported);
            }
        }
    }
    collect_costs.set(true);
    if profile != RewardProfile::Acyclic {
        control.phase(RewardProbabilityPhase::Stopped)?;
    }
    let mut graph = finish_graph(
        explore(Some(until), profile != RewardProfile::Acyclic),
        &failure,
        &issue,
    )?;
    let mut costs = costs.into_inner();
    if profile == RewardProfile::CyclicMdp {
        return Ok((graph, BTreeMap::new(), RewardGraph { objective, costs }));
    }
    if profile == RewardProfile::CyclicDtmc {
        let ranks = progress_ranks(
            &graph,
            limits,
            cancel,
            &mut storage.borrow_mut(),
            meter,
            control,
        )?;
        return Ok((graph, ranks, RewardGraph { objective, costs }));
    }
    // The original graph must terminate even beyond an early target.
    reserve_order(
        &graph,
        &mut storage.borrow_mut(),
        limits.storage_bytes,
        cancel,
    )?;
    topological_order(&graph, cancel)?;
    // A state a partial product leaves unexpanded has no choices to read, so
    // only an expanded one can be a non-target terminal.
    if graph.states.iter().any(|(key, state)| {
        expand.is_none_or(|named| named.contains(key))
            && state.choices.is_empty()
            && state.terminal != Some(true)
    }) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    for key in graph.states.keys() {
        poll_cancel(cancel)?;
        let bytes = (key.as_bytes().len() as u64)
            .saturating_mul(2)
            .saturating_add(std::mem::size_of::<ProbabilityProductKey>() as u64)
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>() as u64);
        charge(&mut storage.borrow_mut(), limits.storage_bytes, bytes)?;
    }
    let mut pending = VecDeque::from(graph.initial_states.clone());
    let mut queued = graph
        .initial_states
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>();
    let mut stopped = BTreeMap::new();
    while let Some(key) = pending.pop_front() {
        poll_cancel(cancel)?;
        if stopped.contains_key(&key) {
            continue;
        }
        let mut state = graph
            .states
            .remove(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if state.terminal == Some(true) {
            state.choices.clear();
            costs.remove(&key);
        } else {
            for edge in state.choices.iter().flatten() {
                if queued.insert(edge.target.clone()) {
                    pending.push_back(edge.target.clone());
                }
            }
        }
        stopped.insert(key, state);
    }
    graph.states = stopped;
    costs.retain(|key, _| graph.states.contains_key(key));
    reserve_order(
        &graph,
        &mut storage.borrow_mut(),
        limits.storage_bytes,
        cancel,
    )?;
    for key in graph.states.keys() {
        poll_cancel(cancel)?;
        charge(
            &mut storage.borrow_mut(),
            limits.storage_bytes,
            (key.as_bytes().len() as u64)
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, u64)>() as u64),
        )?;
    }
    let mut ranks = BTreeMap::new();
    for key in topological_order(&graph, cancel)?.into_iter().rev() {
        poll_cancel(cancel)?;
        let state = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut rank = 0_u64;
        for edge in state.choices.iter().flatten() {
            let successor: &u64 = ranks
                .get(&edge.target)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            rank = rank.max(
                successor
                    .checked_add(1)
                    .filter(|rank| *rank <= 9_007_199_254_740_991)
                    .ok_or(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::Rank,
                        bound: 9_007_199_254_740_991,
                        actual: u64::MAX,
                    })?,
            );
        }
        ranks.insert(key, rank);
    }
    Ok((graph, ranks, RewardGraph { objective, costs }))
}

/// [`enumerate`] over every admitted `over` binding, retaining separate
/// complete product keys for each binding's initial vector.
#[allow(clippy::too_many_arguments)]
pub(super) fn enumerate_bindings(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    name: &Identifier,
    until: &CheckedPredicate,
    bindings: &[ObjectReference],
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    profile: RewardProfile,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    meter: &ProbabilityCheck<'_>,
    used: &mut u64,
    control: &RewardControl<'_>,
) -> Result<
    (
        CheckerGraph,
        BTreeMap<ProbabilityProductKey, u64>,
        RewardGraph,
    ),
    ProbabilityDocumentError,
> {
    let bindings: Vec<Option<&ObjectReference>> = if bindings.is_empty() {
        vec![None]
    } else {
        bindings.iter().map(Some).collect()
    };
    enumerate(
        system, claim, name, until, &bindings, workload, limits, cancel, identity, profile, expand,
        meter, used, control,
    )
}

fn finish_graph(
    result: Result<CheckerGraph, ExactProbabilityGraphError>,
    failure: &std::cell::RefCell<Option<ProbabilityDocumentError>>,
    issue: &std::cell::RefCell<Option<crate::ExactProbBuildIssue>>,
) -> Result<CheckerGraph, ProbabilityDocumentError> {
    if let Some(error) = failure.borrow_mut().take() {
        return Err(error);
    }
    if let Some(issue) = issue.borrow_mut().take() {
        return Err(ProbabilityDocumentError::Build(Box::new(issue)));
    }
    Ok(result?)
}

/// Derive one finite progress witness without changing graph boundaries or
/// assigning probability-zero values to non-reaching reward states.
fn progress_ranks(
    graph: &CheckerGraph,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    storage: &mut u64,
    meter: &ProbabilityCheck<'_>,
    control: &RewardControl<'_>,
) -> Result<BTreeMap<ProbabilityProductKey, u64>, ProbabilityDocumentError> {
    let mut reverse = BTreeMap::<&ProbabilityProductKey, Vec<&ProbabilityProductKey>>::new();
    let mut ranks = BTreeMap::<ProbabilityProductKey, u64>::new();
    let mut pending = VecDeque::new();
    for (key, state) in &graph.states {
        control.phase(RewardProbabilityPhase::Ranks)?;
        visit(cancel, meter)?;
        charge(
            storage,
            limits.storage_bytes,
            (key.as_bytes().len() as u64)
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, u64)>() as u64),
        )?;
        ranks.insert(key.clone(), 0);
        if state.terminal == Some(true) {
            charge(
                storage,
                limits.storage_bytes,
                std::mem::size_of::<&ProbabilityProductKey>() as u64,
            )?;
            pending
                .try_reserve_exact(1)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            pending.push_back(key);
        }
        for edge in state.choices.iter().flatten() {
            visit(cancel, meter)?;
            if positive(&edge.probability) {
                charge(
                    storage,
                    limits.storage_bytes,
                    (std::mem::size_of::<(&ProbabilityProductKey, Vec<&ProbabilityProductKey>)>()
                        + std::mem::size_of::<&ProbabilityProductKey>()) as u64,
                )?;
                let previous = reverse.entry(&edge.target).or_default();
                previous
                    .try_reserve_exact(1)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                previous.push(key);
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(key) = pending.pop_front() {
        visit(cancel, meter)?;
        let next = ranks
            .get(key)
            .copied()
            .ok_or(ProbabilityDocumentError::Malformed)?
            .checked_add(1)
            .filter(|rank| *rank <= 9_007_199_254_740_991)
            .ok_or(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Rank,
                bound: 9_007_199_254_740_991,
                actual: u64::MAX,
            })?;
        for previous in reverse.get(key).into_iter().flatten() {
            visit(cancel, meter)?;
            if graph
                .states
                .get(*previous)
                .is_some_and(|state| state.terminal != Some(true))
                && !seen.contains(previous)
            {
                charge(
                    storage,
                    limits.storage_bytes,
                    (2 * std::mem::size_of::<&ProbabilityProductKey>()) as u64,
                )?;
                seen.insert(*previous);
                ranks.insert((*previous).clone(), next);
                pending
                    .try_reserve_exact(1)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                pending.push_back(*previous);
            }
        }
    }
    // Unreachable nodes retain rank zero. The checker rejects their offered
    // finite evidence as RankBroken, while a producer retains core infinity.
    Ok(ranks)
}

pub(super) fn visit(
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityDocumentError> {
    poll_cancel(cancel)?;
    meter.visit()
}

fn reserve_order(
    graph: &CheckerGraph,
    storage: &mut u64,
    bound: u64,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    for key in graph.states.keys() {
        poll_cancel(cancel)?;
        // Topological traversal retains one indegree, ready-set and output key.
        let bytes = (key.as_bytes().len() as u64)
            .saturating_mul(3)
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, usize)>() as u64)
            .saturating_add(
                (std::mem::size_of::<ProbabilityProductKey>() as u64).saturating_mul(2),
            );
        charge(storage, bound, bytes)?;
    }
    Ok(())
}

fn charge(storage: &mut u64, bound: u64, bytes: u64) -> Result<(), ProbabilityDocumentError> {
    let actual = storage.saturating_add(bytes);
    if actual > bound {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound,
            actual,
        });
    }
    *storage = actual;
    Ok(())
}

/// Evaluate one actual draw's checked numeric magnitude; missing reward is zero.
pub(super) fn magnitude(
    rewards: &[(Identifier, ExactValue)],
    objective: &ProbabilityRewardObjective,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    storage: &mut u64,
    remaining: &mut usize,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    poll_cancel(cancel)?;
    if *remaining == 0 {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: limits.edges as u64,
            actual: (limits.edges as u64).saturating_add(1),
        });
    }
    *remaining -= 1;
    charge(
        storage,
        limits.storage_bytes,
        std::mem::size_of::<Rational>() as u64,
    )?;
    let Some((_, value)) = rewards.iter().find(|(name, _)| name == &objective.name) else {
        return meter.integer(0);
    };
    let (numerator, denominator) = match value {
        ExactValue::Integer(integer) => (integer.magnitude_bits(), 1),
        ExactValue::Quantity(quantity) => (
            quantity.magnitude().numerator().magnitude_bits(),
            quantity.magnitude().denominator().magnitude_bits(),
        ),
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    if numerator.max(denominator) > limits.scalar_bits {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: limits.scalar_bits,
            actual: numerator.max(denominator),
        });
    }
    charge(
        storage,
        limits.storage_bytes,
        numerator
            .div_ceil(8)
            .saturating_add(denominator.div_ceil(8)),
    )?;
    let value = match (value, &objective.unit) {
        (ExactValue::Integer(integer), None) => meter.from_integer(integer)?,
        (ExactValue::Quantity(quantity), Some(unit)) if quantity.unit() == unit => {
            meter.copy(quantity.magnitude())?
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    if negative(&value) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    super::document::check_scalar(&value, limits)?;
    Ok(value)
}

#[allow(clippy::too_many_arguments)]
fn step_costs(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    objective: &ProbabilityRewardObjective,
    workload: Option<&Workload>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    storage: &mut u64,
    meter: &ProbabilityCheck<'_>,
    remaining_edges: &mut usize,
    control: &RewardControl<'_>,
) -> Result<Vec<Vec<Rational>>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TransitionId, Unsteppable};
    let unsteppable = |stop| {
        ProbabilityDocumentError::Build(Box::new(match stop {
            Unsteppable::NotMarkov(cause) => crate::ExactProbBuildIssue::NotMarkov(cause),
            Unsteppable::UndecidedSuccessor(_) => crate::ExactProbBuildIssue::UndecidedSuccessor,
        }))
        .retain_reference_output(system, meter.bounds(), meter.storage())
    };
    if let Some(workload) = workload {
        let mut admission =
            ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
        let steps = system
            .weighted_steps_with_budget(state, workload, identity, &mut admission.meter().ctx_mut())
            .map_err(|error| admission.expansion_refusal(error))?
            .map_err(unsteppable)?;
        control.phase(RewardProbabilityPhase::Draw)?;
        if steps
            .iter()
            .any(|step| step.transition == TransitionId::Stutter)
        {
            return if steps.len() == 1 {
                Ok(Vec::new())
            } else {
                Err(ProbabilityDocumentError::Unsupported)
            };
        }
        let mut costs = Vec::new();
        charge(
            storage,
            limits.storage_bytes,
            std::mem::size_of::<Vec<Rational>>() as u64,
        )?;
        for step in steps {
            poll_cancel(cancel)?;
            if !step.probability.is_zero() {
                control.phase(RewardProbabilityPhase::Reward)?;
                let value = magnitude(
                    &step.rewards,
                    objective,
                    limits,
                    cancel,
                    storage,
                    remaining_edges,
                    meter,
                )?;
                costs
                    .try_reserve_exact(1)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                costs.push(value);
            }
        }
        return Ok(vec![costs]);
    }
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    let actions = system
        .actions_with_budget(state, identity, &mut admission.meter().ctx_mut())
        .map_err(|error| admission.expansion_refusal(error))?
        .map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::UndecidedSuccessor,
            ))
        })?;
    control.phase(RewardProbabilityPhase::Draw)?;
    let mut rows = Vec::new();
    for action in actions {
        poll_cancel(cancel)?;
        let mut costs = Vec::new();
        charge(
            storage,
            limits.storage_bytes,
            std::mem::size_of::<Vec<Rational>>() as u64,
        )?;
        for draw in action.draws {
            poll_cancel(cancel)?;
            if draw.probability.is_zero() {
                continue;
            }
            if draw.successors.len() != 1 {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            control.phase(RewardProbabilityPhase::Reward)?;
            let value = magnitude(
                &draw.rewards,
                objective,
                limits,
                cancel,
                storage,
                remaining_edges,
                meter,
            )?;
            costs
                .try_reserve_exact(1)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            costs.push(value);
        }
        rows.try_reserve_exact(1)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        rows.push(costs);
    }
    Ok(rows)
}
