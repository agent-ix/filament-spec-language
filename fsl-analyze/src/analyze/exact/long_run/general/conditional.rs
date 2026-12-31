// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Each history, active envelopes and proper root-specific conditioning.

use super::*;

#[path = "conditional/ratio.rs"]
mod ratio;
#[cfg(test)]
#[path = "conditional/tests.rs"]
mod tests;
use crate::analyze::exact::candidate::{ranks, sort, CandidateBudget};
use crate::exact_probabilistic::{
    policy_action, ExactProbLimits, Fail, ProbEdge, ProbKey, ProbStateId, UnboundedError,
};
use fsl_replay::{
    GeneralLongRunDocument, LongRunPolicyChoice, LongRunPolicyRow, ProbabilityConditional,
};

#[derive(Debug)]
pub(super) enum Failure {
    Unavailable,
    Document(ProbabilityDocumentError),
    Source(kernel::SourceError),
    Numerical(UnboundedError),
}
impl From<ProbabilityDocumentError> for Failure {
    fn from(value: ProbabilityDocumentError) -> Self {
        Self::Document(value)
    }
}
impl From<kernel::SourceError> for Failure {
    fn from(value: kernel::SourceError) -> Self {
        Self::Source(value)
    }
}
impl From<UnboundedError> for Failure {
    fn from(value: UnboundedError) -> Self {
        Self::Numerical(value)
    }
}
impl From<Fail> for Failure {
    fn from(value: Fail) -> Self {
        match value {
            Fail::Stopped(record) => Self::Numerical(UnboundedError::Stopped(record.into())),
            Fail::Kernel(_) => Self::Unavailable,
        }
    }
}
impl From<ProductRefusal> for Failure {
    fn from(value: ProductRefusal) -> Self {
        Self::Source(kernel::SourceError::Product(Box::new(value)))
    }
}

struct ConditionalPart {
    source: kernel::Source,
    reference: Option<ObjectReference>,
    activation: ObjectReference,
    post: ProbProduct,
    original: Vec<usize>,
    mapped: Vec<Option<usize>>,
    solution: Option<LongRunResult>,
    roots: Vec<(ProbStateId, Rational)>,
    can_activate: Vec<bool>,
    resettable: Vec<bool>,
}

enum Prepared {
    Native(fsl_replay::ProofBasis),
    Candidate(Vec<ConditionalPart>, Box<GeneralLongRunDocument>),
    Stopped(Box<EngineReport>),
}

enum InitialValues {
    ActiveContinuation,
    WorkloadRatio,
}

/// A root that is already active has the established continuation value.
/// A root that cannot activate has no numeric entry.
#[implements("FR-196-AC-16", "FR-201-AC-53", "FR-204-AC-46")]
fn ordinary_initial_values(
    parts: &[ConditionalPart],
    reading: InitialValues,
    bound: &Bound,
    route: &ItemExec<'_>,
) -> Step<Option<fsl_replay::ProofBasis>> {
    let Some(first) = parts.first() else {
        return Ok(None);
    };
    let initials = first.source.product.initial.len();
    let mut entries = Vec::new();
    let mut worst = None;
    for part in parts {
        let product = &part.source.product;
        let mut ratios = part.roots.iter();
        if product.initial.len() != initials || part.can_activate.len() != product.states.len() {
            return stop(broken());
        }
        for (index, (ordinal, binding, root)) in product.initial.iter().enumerate() {
            if usize::try_from(*ordinal).ok() != Some(index)
                || binding.is_some() != part.reference.is_some()
                || product
                    .states
                    .get(root.index())
                    .is_none_or(|key| key.binding != *binding)
            {
                return stop(broken());
            }
            if !part.can_activate[root.index()] {
                continue;
            }
            let value = match reading {
                InitialValues::ActiveContinuation => {
                    if !part.source.active(*root) {
                        return Ok(None);
                    }
                    let Some(mapped) = part.mapped.get(root.index()).copied().flatten() else {
                        return stop(broken());
                    };
                    let Some(ExtRational::Finite(value)) = part
                        .solution
                        .as_ref()
                        .and_then(|solution| solution.values.get(mapped))
                    else {
                        return stop(broken());
                    };
                    value
                }
                InitialValues::WorkloadRatio => {
                    let Some((solved_root, value)) = ratios.next() else {
                        return stop(broken());
                    };
                    if solved_root != root {
                        return stop(broken());
                    }
                    value
                }
            };
            if !ordinary::holds(bound, value, route)? {
                return Ok(None);
            }
            let replace = match worst {
                Some(previous) => {
                    let ordering = ordinary::compare(route, value, previous)?;
                    match bound {
                        Bound::AtLeast(_) => ordering.is_lt(),
                        Bound::AtMost(_) => ordering.is_gt(),
                    }
                }
                None => true,
            };
            if replace {
                worst = Some(value);
            }
            if entries.try_reserve(1).is_err() {
                return stop(EngineReport::Exact(Box::new(
                    ExactReport::ResourceExhausted,
                )));
            }
            entries.push(fsl_replay::ExactEntry {
                initial: *ordinal,
                binding: part.reference.clone(),
                instance: Some(part.activation.clone()),
                value: fsl_replay::ExactOrBounds::Exact {
                    value: ordinary::rational(value, route)?,
                },
                extremum: None,
            });
        }
        if ratios.next().is_some() {
            return stop(broken());
        }
    }
    let basis = match worst {
        None => fsl_replay::ProofBasis::Exhaustive,
        Some(value) => {
            entries.sort_by_key(|entry| entry.initial);
            fsl_replay::ProofBasis::ExactValue {
                value: ordinary::rational(value, route)?,
                entries,
                reductions: Vec::new(),
            }
        }
    };
    Ok(Some(basis))
}

#[implements("FR-204-AC-45")]
fn scalar_buffer<'item: 'exec, 'exec, T>(
    count: usize,
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Vec<T>, ProbabilityDocumentError> {
    let mut values = Vec::new();
    kernel::reserve_source_capacity(candidate.admission(), &mut values, count)?;
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn reserve_scalar_append<'item: 'exec, 'exec, T>(
    values: &mut Vec<T>,
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<(), ProbabilityDocumentError> {
    kernel::reserve_source_capacity(candidate.admission(), values, 1)
}

#[implements("FR-204-AC-45")]
fn filled_mask<'item: 'exec, 'exec>(
    count: usize,
    value: bool,
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let mut values = scalar_buffer(count, candidate)?;
    values.resize(count, value);
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn phase_mask<'item: 'exec, 'exec>(
    source: &kernel::Source,
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let mut values = scalar_buffer(source.product.states.len(), candidate)?;
    for state in source.product.ids() {
        values.push(source.active(state));
    }
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn accepting_indices<'item: 'exec, 'exec>(
    components: &[Vec<usize>],
    mask: &[bool],
    mapped: &[Option<usize>],
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Vec<Vec<usize>>, ProbabilityDocumentError> {
    let mut accepting = Vec::new();
    for component in components {
        let mut active = true;
        for state in component {
            if !mask[*state] {
                active = false;
                break;
            }
        }
        if !active {
            continue;
        }
        let mut projected = scalar_buffer(component.len(), candidate)?;
        for state in component {
            projected.push(mapped[*state].ok_or(ProbabilityDocumentError::Malformed)?);
        }
        reserve_scalar_append(&mut accepting, candidate)?;
        accepting.push(projected);
    }
    Ok(accepting)
}

fn state(product: &ProbProduct, index: usize) -> Result<ProbStateId, ProbabilityDocumentError> {
    product
        .ids()
        .nth(index)
        .ok_or(ProbabilityDocumentError::Malformed)
}

/// A retained subgraph, its original state indices and the index mapping back.
type Projection = (ProbProduct, Vec<usize>, Vec<Option<usize>>);

/// A value-free native graph view. Complete source keys and actions retain
/// their original history; only state indices change for the numerical owner.
#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
fn project<'item: 'exec, 'exec>(
    source: &ProbProduct,
    retained: &[bool],
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Projection, ProbabilityDocumentError> {
    candidate.reserve(
        source
            .states
            .len()
            .saturating_mul(3 * std::mem::size_of::<usize>()),
    )?;
    let mut original = Vec::new();
    let mut mapped = vec![None; source.states.len()];
    let mut states = Vec::new();
    let mut labels = Vec::new();
    for state in source.ids() {
        candidate.poll()?;
        if !retained[state.index()] {
            continue;
        }
        let row = &source.states[state.index()];
        candidate
            .reserve(std::mem::size_of::<ProbKey>() + row.model.len().saturating_mul(3) + 128)?;
        mapped[state.index()] = Some(states.len());
        original.push(state.index());
        states.push(row.clone());
        labels.push(source.labels[state.index()].clone());
    }
    let mut result = ProbProduct {
        states,
        kind: source.kind,
        edges: Vec::new(),
        initial: Vec::new(),
        decided: Vec::new(),
        labels,
        fairness_operations: source.fairness_operations.clone(),
        fairness: source.fairness.clone(),
    };
    for edge in &source.edges {
        candidate.poll()?;
        let (Some(from), Some(to)) = (mapped[edge.from.index()], mapped[edge.to.index()]) else {
            continue;
        };
        candidate.reserve(
            std::mem::size_of::<ProbEdge>()
                + source.states[edge.from.index()].model.len()
                + source.states[edge.to.index()].model.len().saturating_mul(3),
        )?;
        let mut copied = edge.clone();
        copied.from = state(&result, from)?;
        copied.to = state(&result, to)?;
        result.edges.push(copied);
    }
    for (old, value) in &source.decided {
        if let Some(index) = mapped[old.index()] {
            result.decided.push((state(&result, index)?, *value));
        }
    }
    Ok((result, original, mapped))
}

#[implements("FR-196-AC-16", "FSpec-FR-725-AC-15")]
fn predecessors<'item: 'exec, 'exec>(
    product: &ProbProduct,
    reached: Vec<bool>,
    candidate: &mut CandidateBudget<'item, 'exec>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    kernel::support_predecessors(product, reached, |_| true, candidate.admission())
}

#[implements(
    "FR-196-AC-16",
    "FR-196-AC-18",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-421-AC-19"
)]
#[implements("FR-204-AC-45")]
fn reset<'item: 'exec, 'exec>(
    system: &ModelSystem<'_>,
    part: &ConditionalPart,
    root: ProbStateId,
    (ordinal, root_count): (u32, usize),
    candidate: &mut CandidateBudget<'item, 'exec>,
    route: &'item ItemExec<'exec>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    output: &mut GeneralLongRunDocument,
) -> Result<Rational, Failure> {
    let mut exec = route.ctx_mut();
    let (can_activate, resettable) = (&part.can_activate, &part.resettable);
    let product = &part.source.product;
    let post = part
        .solution
        .as_ref()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut reachable = filled_mask(product.states.len(), false, candidate)?;
    reachable[root.index()] = true;
    loop {
        let mut changed = false;
        for edge in &product.edges {
            drop(exec);
            candidate.poll()?;
            exec = route.ctx_mut();
            if reachable[edge.from.index()] && !part.source.active(edge.from) {
                drop(exec);
                let zero = super::super::arithmetic::from_integer(
                    route,
                    &filament_exact::Integer::from(0_u64),
                )?;
                let positive = super::super::arithmetic::compare(route, &edge.probability, &zero)?
                    == std::cmp::Ordering::Greater;
                exec = route.ctx_mut();
                if positive && !reachable[edge.to.index()] {
                    reachable[edge.to.index()] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    let (mut process, original, mapped) = project(product, &reachable, candidate)?;
    process.decided.clear();
    let initial = mapped[root.index()].ok_or(ProbabilityDocumentError::Malformed)?;
    drop(exec);
    candidate.reserve(
        process
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Option<Rational>>()),
    )?;
    exec = route.ctx_mut();
    let mut terminal: Vec<Option<crate::exact_probabilistic::Q>> = vec![None; process.states.len()];
    let mut waiting = filled_mask(process.states.len(), false, candidate)?;
    for (state, source) in original.iter().copied().enumerate() {
        drop(exec);
        candidate.poll()?;
        exec = route.ctx_mut();
        if part.source.active(self::state(product, source)?) {
            let at = part.mapped[source].ok_or(ProbabilityDocumentError::Malformed)?;
            let ExtRational::Finite(value) = &post.values[at] else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            drop(exec);
            terminal[state] = Some(route.copy(value)?);
            exec = route.ctx_mut();
        } else {
            waiting[state] = true;
            let key = product.states[source]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let reset_key = fsl_replay::reset_product_key_with_budget(
                key,
                ordinal,
                root_count,
                candidate.identity,
                &*exec,
            )
            .map_err(|error| candidate::key_refusal(&*exec, error))?;
            // The reset key is retained in the process graph.
            drop(exec);
            candidate.reserve(reset_key.as_bytes().len())?;
            exec = route.ctx_mut();
            process.states[state].certificate_state = Some(reset_key);
        }
    }
    // Native product rows are contiguous by their source. Keep that owner
    // invariant while adding the reset choice beside each original row.
    drop(exec);
    candidate.reserve(
        process
            .edges
            .len()
            .saturating_mul(std::mem::size_of::<ProbEdge>()),
    )?;
    exec = route.ctx_mut();
    let mut ordinary = std::mem::take(&mut process.edges).into_iter().peekable();
    for (state, source) in original.iter().copied().enumerate() {
        drop(exec);
        candidate.poll()?;
        exec = route.ctx_mut();
        while ordinary
            .peek()
            .is_some_and(|edge| edge.from.index() == state)
        {
            drop(exec);
            candidate.poll()?;
            exec = route.ctx_mut();
            let edge = ordinary.next().ok_or(ProbabilityDocumentError::Malformed)?;
            if waiting[state] && can_activate[source] {
                process.edges.push(edge);
            }
        }
        if !waiting[state] || (can_activate[source] && !resettable[source]) {
            continue;
        }
        drop(exec);
        candidate.reserve(std::mem::size_of::<ProbEdge>())?;
        if process.edges.len() >= limits.model.limits.max_transitions {
            return Err(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::Edges,
                bound: u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX),
                actual: u64::try_from(process.edges.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            }
            .into());
        }
        let probability =
            super::super::arithmetic::from_integer(route, &filament_exact::Integer::from(1_u64))?;
        let elapsed =
            super::super::arithmetic::from_integer(route, &filament_exact::Integer::from(0_u64))?;
        process.edges.push(ProbEdge {
            from: self::state(&process, state)?,
            to: self::state(&process, initial)?,
            choice: ProductAction::Reset,
            action: None,
            draw: None,
            probability,
            elapsed,
            rewards: route.boxed(Vec::new())?,
        });
        exec = route.ctx_mut();
    }
    let objective = match part.post.kind {
        crate::exact_probabilistic::ProductKind::Mdp => match output.certificate.optimization {
            fsl_replay::LongRunOptimization::Minimum
            | fsl_replay::LongRunOptimization::WorkloadMinimum => UnboundedObjective::Min,
            fsl_replay::LongRunOptimization::Maximum
            | fsl_replay::LongRunOptimization::WorkloadMaximum => UnboundedObjective::Max,
            fsl_replay::LongRunOptimization::Workload => {
                return Err(ProbabilityDocumentError::OptimizationMismatch.into())
            }
        },
        _ => return Err(ProbabilityDocumentError::OptimizationMismatch.into()),
    };
    drop(exec);
    let solution = crate::exact_probabilistic::decide_proper_terminal(
        &process, &terminal, objective, limits, route,
    )?;
    exec = route.ctx_mut();
    let mut committed = scalar_buffer(terminal.len(), candidate)?;
    for value in &terminal {
        committed.push(value.is_some());
    }
    drop(exec);
    candidate.reserve(
        process.states.len().saturating_mul(96) + process.edges.len().saturating_mul(16),
    )?;
    let ranking = ranks(&process, &solution.policy, &committed, candidate, route)?;
    exec = route.ctx_mut();
    for (state, source) in original.iter().copied().enumerate() {
        if !waiting[state] {
            continue;
        }
        drop(exec);
        candidate.poll()?;
        exec = route.ctx_mut();
        let key = process.states[state]
            .certificate_state
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let ExtRational::Finite(value) = &solution.values[state] else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        drop(exec);
        candidate.reserve(3 * key.as_bytes().len() + 256)?;
        let value_copy = super::super::arithmetic::owned_copy(route, value)?;
        exec = route.ctx_mut();
        output.certificate.values.push(ExactProbabilityValue {
            state: key.clone(),
            value: value_copy,
        });
        output.ranking.push((
            key.clone(),
            ranking[state].ok_or(ProbabilityDocumentError::Malformed)?,
        ));
        drop(exec);
        let selected = match policy_action(
            &process,
            self::state(&process, state)?,
            &solution.policy,
            route,
        ) {
            Ok(Some(action)) => action,
            Ok(None) => return Err(ProbabilityDocumentError::Malformed.into()),
            Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
                return Err(UnboundedError::Stopped(stop).into())
            }
            Err(_) => return Err(ProbabilityDocumentError::Malformed.into()),
        };
        let choice = match selected {
            ProductAction::Reset => {
                LongRunPolicyChoice::Deterministic(fsl_replay::ProductAction::Reset)
            }
            other => LongRunPolicyChoice::Deterministic(action(
                system,
                &part.source,
                self::state(product, source)?,
                &other,
                candidate,
                route,
            )?),
        };
        output.policy.push(LongRunPolicyRow {
            state: key.clone(),
            choice,
        });
        exec = route.ctx_mut();
    }
    let ExtRational::Finite(value) = &solution.values[initial] else {
        return Err(ProbabilityDocumentError::Malformed.into());
    };
    drop(exec);
    Ok(super::super::arithmetic::owned_copy(route, value)?)
}

#[implements(
    "FR-196-AC-15",
    "FR-196-AC-16",
    "FR-204-AC-44",
    "FR-204-AC-45",
    "FR-204-AC-46",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-15"
)]
#[implements("FSpec-FR-421-AC-19")]
fn prepare<'item: 'exec, 'exec>(
    (system, timed): (&ModelSystem<'_>, &TimedSystem<'_, '_>),
    claim: fsl_replay::ClaimRef<'_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    document_limits: ProbabilityDocumentLimits,
    candidate: &mut CandidateBudget<'item, 'exec>,
    route: &'item ItemExec<'exec>,
    accounting: &mut accounting::Capture,
) -> Result<Prepared, Failure> {
    let Some(value_type) = claim.activation().value_type() else {
        return Err(Failure::Unavailable);
    };
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(Failure::Unavailable);
    };
    let identity = crate::engine_kernel::claim_identity::claim_identity(claim)
        .map_err(|_| ProbabilityDocumentError::IdentityMismatch)?;
    let bindings = reset_long_run::bindings(system, claim, route)?;
    let instances = system
        .claim_bindings(value_type, route.bounds(), route.storage())
        .map_err(ProductRefusal::not_simulated)?
        .into_instances();
    candidate.reserve(
        instances
            .len()
            .saturating_mul(std::mem::size_of::<ObjectReference>()),
    )?;
    let activations = instances
        .iter()
        .map(|instance| {
            system
                .written_reference(object.clone(), instance, route.bounds(), route.storage())
                .map_err(|record| {
                    ProductRefusal::Stopped(crate::exact_probabilistic::ProductStop::Record(
                        Box::new(record),
                    ))
                })?
                .map_err(ProductRefusal::Internal)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let objective = match &claim.form() {
        ProbForm::LongRunFraction {
            bound: Bound::AtLeast(_),
            ..
        } => UnboundedObjective::Min,
        ProbForm::LongRunFraction {
            bound: Bound::AtMost(_),
            ..
        } => UnboundedObjective::Max,
        _ => return Err(Failure::Unavailable),
    };
    let mut originals = Vec::new();
    for (instance, reference) in bindings {
        for activation in &activations {
            candidate.poll()?;
            let mut source = kernel::every_free_native(
                kernel::SourceSubject {
                    timed,
                    claim,
                    instance: instance.clone(),
                    binding: reference.as_ref(),
                    activation: Some(activation),
                    grid,
                },
                document_limits,
                cancel,
                candidate::NativeProbabilityAdmission::new(route),
            )?;
            if source.product.initial.is_empty() {
                return Err(Failure::Unavailable);
            }
            source.mark_ready_persistent_locks(timed, candidate.admission())?;
            {
                let active = phase_mask(&source, candidate)?;
                let can_activate = kernel::support_predecessors(
                    &source.product,
                    active,
                    |_| true,
                    candidate.admission(),
                )?;
                for state in source.product.ids() {
                    candidate.poll()?;
                    if !can_activate[state.index()]
                        || !source.waiting_end_position(state, candidate.admission())?
                    {
                        continue;
                    }
                    if source.waiting_physical_end(state, candidate.admission())? {
                        if matches!(claim.scheduler(), ProbScheduler::Workload(_)) {
                            source.residual_choice = true;
                        }
                    } else if source.product.decided.iter().any(|(old, _)| *old == state) {
                        let model = source
                            .model_at(state)
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                        let quiescent = {
                            let mut exec = route.ctx_mut();
                            timed
                                .is_quiescent_with_budget(
                                    model,
                                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                                    &mut *exec,
                                )
                                .map_err(|error| candidate::key_refusal(&*exec, error))?
                        }
                        .map_err(kernel::SourceError::Timed)?;
                        if !quiescent {
                            return Err(Failure::Unavailable);
                        }
                    }
                }
            }
            candidate.reserve(std::mem::size_of::<(
                kernel::Source,
                Option<ObjectReference>,
                ObjectReference,
            )>())?;
            originals.push((source, reference.clone(), activation.clone()));
        }
    }
    if matches!(claim.scheduler(), ProbScheduler::Workload(_))
        && originals
            .iter()
            .all(|(source, _, _)| !source.residual_choice)
    {
        return ratio::prepare(
            originals,
            system,
            timed,
            claim,
            grid,
            limits,
            document_limits,
            candidate,
            route,
            accounting,
        );
    }
    let mut parts = Vec::new();
    for (mut source, reference, activation) in originals {
        if !source.dead.is_empty() {
            let mut needed = filled_mask(source.product.states.len(), false, candidate)?;
            for state in &source.dead {
                needed[state.index()] = true;
            }
            super::refine_source_locks(&mut source, timed, claim, grid, &needed, limits, route)?;
            if !source.dead.is_empty() {
                return Err(Failure::Unavailable);
            }
        }
        let components = source
            .accepting_components(route)
            .map_err(|error| match error {
                crate::exact_probabilistic::FairProductError::Product(error) => {
                    Failure::Numerical(error)
                }
                _ => Failure::Unavailable,
            })?;
        super::complete_source_locks(
            &mut source,
            &components,
            timed,
            claim,
            grid,
            limits,
            candidate,
            route,
        )?;
        let mut targets = filled_mask(source.product.states.len(), false, candidate)?;
        let mut resettable = filled_mask(source.product.states.len(), false, candidate)?;
        for component in &components {
            let mut active = true;
            for index in component {
                if !source
                    .product
                    .ids()
                    .nth(*index)
                    .is_some_and(|state| source.active(state))
                {
                    active = false;
                    break;
                }
            }
            for state in component {
                if active {
                    targets[*state] = true;
                } else {
                    resettable[*state] = true;
                }
            }
        }
        for (state, _) in &source.product.decided {
            if source.active(*state) {
                targets[state.index()] = true;
            }
        }
        {
            for state in source.product.ids() {
                candidate.poll()?;
                if source.waiting_physical_end(state, candidate.admission())? {
                    resettable[state.index()] = true;
                }
            }
        }
        let mask = phase_mask(&source, candidate)?;
        let (mut post, original, mapped) = project(&source.product, &mask, candidate)?;
        let accepting = accepting_indices(&components, &mask, &mapped, candidate)?;
        let mut target = filled_mask(post.states.len(), false, candidate)?;
        for component in &accepting {
            for state in component {
                target[*state] = true;
            }
        }
        for (state, _) in &post.decided {
            target[state.index()] = true;
        }
        // Establish the active continuation domain before using its
        // targets to decide whether any original root can activate.
        // Missing lock facts must not make an actual activation vacuous.
        let covered = {
            let graph = Graph::new(&post, route)?;
            let covered = graph.almost_sure_reach(&target, route)?;
            covered
        };
        if covered.iter().any(|covered| !*covered) {
            let mut needed = filled_mask(source.product.states.len(), false, candidate)?;
            for (index, covered) in covered.iter().enumerate() {
                if !covered {
                    needed[original[index]] = true;
                }
            }
            if !super::refine_source_locks(&mut source, timed, claim, grid, &needed, limits, route)?
            {
                return Err(Failure::Unavailable);
            }
            for (state, value) in &source.product.decided {
                candidate.poll()?;
                if let Some(index) = mapped[state.index()] {
                    targets[state.index()] = true;
                    target[index] = true;
                    let projected = self::state(&post, index)?;
                    if !post.decided.iter().any(|(old, _)| *old == projected) {
                        reserve_scalar_append(&mut post.decided, candidate)?;
                        post.decided.push((projected, *value));
                    }
                }
            }
            // New facts came from the complete original source; this
            // active view copies their indices and never reauthors origin.
            let graph = Graph::new(&post, route)?;
            let covered = graph.almost_sure_reach(&target, route)?;
            if covered.iter().any(|covered| !*covered) {
                return Err(Failure::Unavailable);
            }
        }
        let can_activate = predecessors(&source.product, targets, candidate)?;
        let solution = if source
            .product
            .initial
            .iter()
            .any(|(_, _, root)| can_activate[root.index()])
        {
            let mut predicate = scalar_buffer(post.labels.len(), candidate)?;
            for labels in &post.labels {
                predicate.push(labels[0]);
            }
            let solution = decide_general_delay_long_run_mdp(
                &post, &predicate, &accepting, objective, limits, route,
            )?;
            Some(solution)
        } else {
            None
        };
        candidate.reserve(std::mem::size_of::<ConditionalPart>() + 256)?;
        parts.push(ConditionalPart {
            source,
            reference,
            activation,
            post,
            original,
            mapped,
            solution,
            roots: Vec::new(),
            can_activate,
            resettable,
        });
    }
    if !route.evidence_mode().is_checked() && claim.fairness().is_empty() {
        let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
            return Err(Failure::Unavailable);
        };
        match ordinary_initial_values(&parts, InitialValues::ActiveContinuation, bound, route) {
            Ok(Some(basis)) => return Ok(Prepared::Native(basis)),
            Ok(None) => {}
            Err(report) => return Ok(Prepared::Stopped(report)),
        }
    }
    let fairness = fairness_records::fair_records(system, claim, document_limits, route)?;
    let mut included = Vec::new();
    for (part, data) in parts.iter().enumerate() {
        if data.solution.is_some() {
            reserve_scalar_append(&mut included, candidate)?;
            included.push(part);
        }
    }
    let mut borrowed = scalar_buffer(included.len(), candidate)?;
    for part in &included {
        borrowed.push((
            &parts[*part].post,
            parts[*part]
                .solution
                .as_ref()
                .expect("included numerical part"),
        ));
    }
    let post = document::document(
        document::Subject {
            identity: identity.clone(),
            claim,
            unit: timed.source().unit_node().clone(),
            scale: grid.scale,
            residual_choice: parts.iter().any(|part| part.source.residual_choice),
        },
        &borrowed,
        fairness.clone(),
        candidate,
        route,
        |part, state, choice, candidate, _exec| {
            let data = &parts[included[part]];
            action(
                system,
                &data.source,
                self::state(&data.source.product, data.original[state.index()])?,
                choice,
                candidate,
                route,
            )
        },
    )?;
    let mut outer = document::document(
        document::Subject {
            identity: identity.clone(),
            claim,
            unit: timed.source().unit_node().clone(),
            scale: grid.scale,
            residual_choice: parts.iter().any(|part| part.source.residual_choice),
        },
        &[],
        fairness,
        candidate,
        route,
        |_, _, _, _, _| Err(ProbabilityDocumentError::Malformed),
    )?;
    for data in &parts {
        for state in data.source.product.ids() {
            candidate.poll()?;
            if data.source.product.labels[state.index()][0] {
                let key = data.source.product.states[state.index()]
                    .certificate_state
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                candidate.reserve(key.as_bytes().len())?;
                outer.certificate.predicate_states.push(key.clone());
            }
        }
    }
    sort(&mut outer.certificate.predicate_states, |key| key, route)?;
    if parts.iter().all(|part| part.solution.is_none()) {
        outer.conditional = Some(ProbabilityConditional::Vacuous);
        return Ok(Prepared::Candidate(parts, Box::new(outer)));
    }
    let mut reset_document = document::document(
        document::Subject {
            identity,
            claim,
            unit: timed.source().unit_node().clone(),
            scale: grid.scale,
            residual_choice: parts.iter().any(|part| part.source.residual_choice),
        },
        &[],
        outer.certificate.fairness.clone(),
        candidate,
        route,
        |_, _, _, _, _| Err(ProbabilityDocumentError::Malformed),
    )?;
    let root_count = parts
        .first()
        .map_or(0, |part| part.source.product.initial.len());
    for data in &mut parts {
        if data.solution.is_none() {
            continue;
        }
        candidate.reserve(
            data.source
                .product
                .initial
                .len()
                .saturating_mul(std::mem::size_of::<(ProbStateId, Rational)>()),
        )?;
        let mut roots = scalar_buffer(data.source.product.initial.len(), candidate)?;
        for (ordinal, _, root) in &data.source.product.initial {
            roots.push((*ordinal, *root));
        }
        for (ordinal, root) in roots {
            candidate.poll()?;
            if !data.can_activate[root.index()] {
                continue;
            }
            let value = if data.source.active(root) {
                let index = data.mapped[root.index()].ok_or(ProbabilityDocumentError::Malformed)?;
                match &data
                    .solution
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Malformed)?
                    .values[index]
                {
                    ExtRational::Finite(value) => {
                        let copy = super::super::arithmetic::owned_copy(route, value)?;
                        copy
                    }
                    _ => return Err(ProbabilityDocumentError::Malformed.into()),
                }
            } else {
                let value = reset(
                    system,
                    data,
                    root,
                    (ordinal, root_count),
                    candidate,
                    route,
                    limits,
                    cancel,
                    &mut reset_document,
                )?;
                value
            };
            let key = data.source.product.states[root.index()]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            candidate.reserve(key.as_bytes().len() + 256)?;
            let wire_value = super::super::arithmetic::owned_copy(route, &value)?;
            outer.certificate.values.push(ExactProbabilityValue {
                state: key.clone(),
                value: wire_value,
            });
            data.roots.push((root, value));
        }
    }
    sort(
        &mut reset_document.certificate.values,
        |row| &row.state,
        route,
    )?;
    sort(&mut reset_document.ranking, |(key, _)| key, route)?;
    sort(&mut reset_document.policy, |row| &row.state, route)?;
    sort(&mut outer.certificate.values, |row| &row.state, route)?;
    let post_bytes =
        write_general_long_run_probability_certificate(&post, document_limits, cancel)?;
    let reset_bytes = fsl_replay::write_general_long_run_reset_probability_certificate(
        &reset_document,
        root_count,
        document_limits,
        cancel,
    )?;
    outer.conditional = Some(ProbabilityConditional::Optimum {
        post: post_bytes,
        reset: reset_bytes,
    });
    Ok(Prepared::Candidate(parts, Box::new(outer)))
}

#[implements("FR-204-AC-46", "FR-196-AC-16", "FR-920-AC-11", "FSpec-FR-725-AC-15")]
#[implements("FR-940-AC-39")]
pub(super) fn run<'item: 'exec, 'exec>(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    route: &'item ItemExec<'exec>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: route.bounds().limits(),
    };
    let unavailable = || {
        settled(
            ExactProbBuildIssue::RegionNotBuilt(RegionCause::DelayWeightedFraction),
            subject,
            route,
        )
    };
    if !matches!(
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()),
        Some(TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension)
    ) {
        return unavailable();
    }
    let system = match admit_in_scope(simulation.clone(), route, cancel) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject, route),
    };
    let mut exec = route.ctx_mut();
    let timed = match TimedSystem::for_subject(&system, claim.subject(), &*exec) {
        Ok(timed) => timed,
        Err(_) => return unavailable(),
    };
    if !matches!(
        timed.source().source().clone(),
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        return unavailable();
    }
    // Grid derivation reads the same ItemExec context through the funding
    // adapter. End this guard before entering that nested evaluator path.
    drop(exec);
    let document_limits = ProbabilityDocumentLimits::for_exact(&request.limits);
    let mut candidate = CandidateBudget::new(document_limits, route);
    let grid = match kernel::derive_grid(&timed, claim, &request.limits, candidate.admission()) {
        Ok(grid) => grid,
        Err(error) => return reset_long_run::build_error(error, subject, route),
    };
    let prepared = prepare(
        (&system, &timed),
        claim,
        &grid,
        &request.limits,
        cancel,
        document_limits,
        &mut candidate,
        route,
        accounting,
    );
    let (parts, mut document) = match prepared {
        Ok(Prepared::Native(basis)) => return ordinary::proof(basis, &system, route),
        Ok(Prepared::Candidate(parts, document)) => (parts, *document),
        Ok(Prepared::Stopped(report)) => return *report,
        Err(error)
            if matches!(
                &error,
                Failure::Document(ProbabilityDocumentError::UndefinedPredicate(_))
                    | Failure::Source(kernel::SourceError::Document(
                        ProbabilityDocumentError::UndefinedPredicate(_)
                    ))
                    | Failure::Source(kernel::SourceError::Timed(
                        fsl_eval::simulation::model::TimedStop::Undefined(_)
                            | fsl_eval::simulation::model::TimedStop::Undecided(_)
                    ))
            ) || matches!(
                &error,
                Failure::Source(kernel::SourceError::Kernel(error))
                    if matches!(error.as_ref(), crate::exact_probabilistic::reset_long_run::BuildError::UndefinedReplay)
            ) =>
        {
            return super::super::run(request, cancel, route, tamper, tamper_witness, accounting);
        }
        Err(Failure::Unavailable) => return unavailable(),
        Err(Failure::Document(error))
        | Err(Failure::Source(kernel::SourceError::Document(error))) => {
            return document_failure(error, subject, route)
        }
        Err(Failure::Numerical(error)) => {
            return unbounded_failure(error, &request.limits, subject, route)
        }
        Err(Failure::Source(kernel::SourceError::Product(error))) => {
            return build_refusal(*error, subject, route)
        }
        Err(Failure::Source(kernel::SourceError::Kernel(error))) => {
            return reset_long_run::build_error(*error, subject, route)
        }
        Err(Failure::Source(kernel::SourceError::Timed(error))) => {
            return reset_long_run::build_error(
                crate::exact_probabilistic::reset_long_run::timed_error(error, route),
                subject,
                route,
            )
        }
    };
    let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
        return broken();
    };
    let threshold = match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => threshold,
    };
    let mut failing = None;
    'parts: for (part, data) in parts.iter().enumerate() {
        for (state, value) in &data.roots {
            let comparison = match super::super::arithmetic::compare(route, value, threshold) {
                Ok(comparison) => comparison,
                Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                    return unbounded_failure(
                        UnboundedError::Stopped(record.into()),
                        &request.limits,
                        subject,
                        route,
                    )
                }
                Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
            };
            let holds = match bound {
                Bound::AtLeast(_) => comparison != std::cmp::Ordering::Less,
                Bound::AtMost(_) => comparison != std::cmp::Ordering::Greater,
            };
            if !holds {
                failing = Some((part, *state));
                break 'parts;
            }
        }
    }
    let checker = match check_subject(&simulation, route) {
        Some(Ok(checker)) => checker,
        Some(Err(error)) => return EngineReport::Refused(admission(&error)),
        None => return broken(),
    };
    let certificate_values = match document
        .certificate
        .values
        .iter()
        .map(|row| {
            Ok(ExactProbabilityValue {
                state: row.state.clone(),
                value: super::super::arithmetic::owned_copy(route, &row.value)
                    .map_err(super::candidate::arithmetic_error)?,
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
    {
        Ok(values) => values,
        Err(error) => return document_failure(error, subject, route),
    };
    let mut certificate = ExactProbabilityCertificate {
        values: certificate_values,
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
        document.certificate.values = match certificate
            .values
            .iter()
            .map(|row| {
                Ok(ExactProbabilityValue {
                    state: row.state.clone(),
                    value: super::super::arithmetic::owned_copy(route, &row.value)
                        .map_err(super::candidate::arithmetic_error)?,
                })
            })
            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
        {
            Ok(values) => values,
            Err(error) => return document_failure(error, subject, route),
        };
    }
    let bytes =
        match write_general_long_run_probability_certificate(&document, document_limits, cancel) {
            Ok(bytes) => bytes,
            Err(error) => return document_failure(error, subject, route),
        };
    if let Some((part, state)) = failing {
        let data = &parts[part];
        let Some(initial) = data.source.model_at(state) else {
            return broken();
        };
        let Some(initial_key) = data.source.product.states[state.index()]
            .certificate_state
            .as_ref()
        else {
            return broken();
        };
        let subsystem = match subsystem_from_bytes(&bytes, document_limits, cancel) {
            Ok(subsystem) => subsystem,
            Err(error) => return document_failure(error, subject, route),
        };
        let mut witness = ProbabilisticCounterexample {
            item: document.certificate.identity.clone(),
            binding: data.reference.clone(),
            instance: Some(data.activation.clone()),
            initial: initial.clone(),
            initial_key: initial_key.clone(),
            scheduler: Vec::new(),
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper_witness {
            tamper(&mut witness);
        }
        return finish_replay(
            checker.replay_witness(
                &document.certificate.identity,
                &witness,
                &request.limits,
                cancel,
            ),
            claim,
            &system,
            ReplayWitness {
                witness: &witness,
                scheduler: &[],
            },
            &request.limits,
            subject,
            cancel,
            route,
        );
    }
    let claims = match simulation.input.source_probabilistic {
        Some(probabilistic) => probabilistic.claims(),
        None => return broken(),
    };
    let checked = checker.check_document_as(
        claims,
        &document.certificate.identity,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        document_limits,
        cancel,
    );
    checked_report(checked, certificate, None, None, subject, route)
}

#[cfg(test)]
mod mask_retention_tests {
    use super::*;
    use crate::test_context::TestRoot;
    use filament_exact::CancelCause;
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    fn with_native_source(
        activate: bool,
        check: impl for<'route> FnOnce(
            &kernel::Source,
            &mut CandidateBudget<'route, 'route>,
            &'route ItemExec<'route>,
        ),
    ) {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("pulse", &["x"])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\n\
                pre Pulse using v on M::Call::pulse {{ self.x = 1 ms }}\n\
                post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n\
                probabilistic Q using inf on M over (c: M::Call) under every scheduler \
                on each (q: M::Call) when ({activate}) {{\
                long_run_fraction holds(c.x <= rational(1,2) ms) weighted by delay >= rational(1,2) }}\n",
                crate::timed_world::DENSE),
        );
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let base = world.system();
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let system = base.probability_worker(&mut exec).unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject(), &exec).unwrap();
        let item = ItemExec::new(exec, u64::MAX);
        let limits = ExactProbLimits::default();
        let document = ProbabilityDocumentLimits::for_exact(&limits);
        let mut candidate = CandidateBudget::new(document, &item);
        let grid = kernel::derive_grid(&timed, claim, &limits, candidate.admission()).unwrap();
        let instance = system
            .claim_bindings(&claim.over().unwrap().1, item.bounds(), item.storage())
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let reference = world.reference("c");
        let source = kernel::every_free_native(
            kernel::SourceSubject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: Some(&reference),
                grid: &grid,
            },
            document,
            &cancel,
            candidate::NativeProbabilityAdmission::new(&item),
        )
        .unwrap();
        check(&source, &mut candidate, &item);
    }

    #[trace("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-45")]
    #[test]
    fn conditional_mask_family_keeps_native_phase_root_and_same_buffer_provenance() {
        with_native_source(true, |source, candidate, _| {
            let count = source.product.states.len();
            let root = source.product.initial[0].2;
            let phase = phase_mask(source, candidate).unwrap();
            assert_eq!(phase.len(), count);
            assert!(phase[root.index()]);
            for state in source.product.ids() {
                assert_eq!(phase[state.index()], source.active(state));
            }
            let original_pointer = phase.as_ptr();
            let reached = predecessors(&source.product, phase, candidate).unwrap();
            assert_eq!(reached.as_ptr(), original_pointer);
            assert!(reached[root.index()]);
            assert!(filled_mask(count, false, candidate)
                .unwrap()
                .iter()
                .all(|value| !value));
            assert!(filled_mask(count, true, candidate)
                .unwrap()
                .iter()
                .all(|value| *value));
            let mut roots = scalar_buffer(source.product.initial.len(), candidate).unwrap();
            for (ordinal, _, state) in &source.product.initial {
                roots.push((*ordinal, *state));
            }
            for ((ordinal, state), (expected_ordinal, _, expected_state)) in
                roots.iter().zip(&source.product.initial)
            {
                assert_eq!((*ordinal, *state), (*expected_ordinal, *expected_state));
            }
        });
    }

    fn exact_layout<'route, T>(
        source: &kernel::Source,
        candidate: &mut CandidateBudget<'route, 'route>,
        item: &ItemExec<'_>,
    ) {
        let count = source.product.states.len();
        assert!(count > 0 && std::mem::size_of::<T>() > 0);
        let bytes = count.checked_mul(std::mem::size_of::<T>()).unwrap();
        let before = item.storage().live();
        let buffer = scalar_buffer::<T>(count, candidate).unwrap();
        assert_eq!(
            item.storage().live() - before,
            u64::try_from(bytes).unwrap()
        );
        assert!(buffer.is_empty() && buffer.capacity() >= count);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn conditional_scalar_family_admits_exact_native_destination_layouts() {
        with_native_source(true, |source, candidate, item| {
            exact_layout::<bool>(source, candidate, item);
            exact_layout::<usize>(source, candidate, item);
            exact_layout::<Vec<usize>>(source, candidate, item);
            exact_layout::<(u32, ProbStateId)>(source, candidate, item);
            exact_layout::<(&ProbProduct, &LongRunResult)>(source, candidate, item);
        });
    }

    #[trace("FR-196-AC-15", "FR-204-AC-45")]
    #[test]
    fn conditional_accepting_indices_preserve_native_mapping_and_child_first_stops() {
        for case in 0..4 {
            with_native_source(true, |source, candidate, item| {
                let components = source.accepting_components(item).unwrap();
                assert!(
                    !components.is_empty(),
                    "the original timed cycle has a real accepting component"
                );
                let mask = phase_mask(source, candidate).unwrap();
                let (_, original, mut mapped) = project(&source.product, &mask, candidate).unwrap();
                let component = &components[0];
                assert!(!component.is_empty());
                assert!(component.iter().all(|state| mask[*state]));
                if case == 0 {
                    let accepted =
                        accepting_indices(&components, &mask, &mapped, candidate).unwrap();
                    assert_eq!(accepted.len(), components.len());
                    for (projected, component) in accepted.iter().zip(&components) {
                        assert_eq!(projected.len(), component.len());
                        for (index, native) in projected.iter().zip(component) {
                            assert_eq!(original[*index], *native);
                        }
                    }
                    return;
                }
                let bytes = component
                    .len()
                    .checked_mul(std::mem::size_of::<usize>())
                    .unwrap();
                let bytes = u64::try_from(bytes).unwrap();
                let storage = item.storage();
                if case == 1 {
                    mapped[component[0]] = None;
                    let before = storage.live();
                    assert!(matches!(
                        accepting_indices(&components[..1], &mask, &mapped, candidate),
                        Err(ProbabilityDocumentError::Malformed)
                    ));
                    assert_eq!(storage.live(), before + bytes);
                    return;
                }
                let available = if case == 2 { bytes } else { 0 };
                let _fill = storage
                    .reserve(storage.bound() - storage.live() - available)
                    .unwrap();
                let before = storage.live();
                if case == 3 {
                    item.cancel().cancel(CancelCause::Deadline);
                }
                let result = accepting_indices(&components[..1], &mask, &mapped, candidate);
                match (case, result) {
                    (2, Err(ProbabilityDocumentError::Stopped(record))) => {
                        assert_eq!(storage.live(), storage.bound());
                        let parent_bytes =
                            u64::try_from(std::mem::size_of::<Vec<usize>>()).unwrap();
                        let stopped = storage.reserve(parent_bytes).unwrap_err();
                        assert_eq!(record, item.stop_record(stopped).unwrap());
                    }
                    (3, Err(ProbabilityDocumentError::Stopped(record))) => {
                        assert_eq!(record.cause, StopCause::Deadline);
                        assert_eq!(record, item.poll().unwrap_err());
                        assert_eq!(storage.live(), before);
                    }
                    (_, result) => panic!("original nested scalar cause survives: {result:?}"),
                }
            });
        }
    }
    #[trace("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-45")]
    #[test]
    fn conditional_accepting_filter_keeps_original_lazy_unmapped_branch() {
        with_native_source(false, |source, candidate, item| {
            let components = source.accepting_components(item).unwrap();
            assert!(!components.is_empty());
            let mask = phase_mask(source, candidate).unwrap();
            assert!(mask.iter().all(|active| !active));
            let (post, _, mapped) = project(&source.product, &mask, candidate).unwrap();
            assert!(post.states.is_empty());
            assert!(mapped.iter().all(Option::is_none));
            let before = item.storage().live();
            assert!(accepting_indices(&components, &mask, &mapped, candidate)
                .unwrap()
                .is_empty());
            assert_eq!(
                item.storage().live(),
                before,
                "an inactive original component neither maps a child nor allocates a parent row"
            );
        });
    }
}
