// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Each history, active envelopes and proper root-specific conditioning.

use super::*;
use crate::exact_probabilistic::SolveControl;

#[path = "conditional/ratio.rs"]
mod ratio;
#[cfg(test)]
#[path = "conditional/tests.rs"]
mod tests;
use crate::analyze::exact::candidate::{ranks, sort, CandidateBudget};
use crate::exact_probabilistic::{
    policy_action, ExactProbLimits, ProbEdge, ProbKey, ProbStateId, UnboundedError,
};
use filament_exact::IntegerDecimalBudget;
use fsl_eval::simulation::model::ModelKeyError;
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

fn tick(candidate: &mut CandidateBudget<'_>) -> Result<(), ProbabilityDocumentError> {
    let mut admission = candidate.admission();
    admission
        .work(1)
        .map_err(|_| admission.refusal(ModelKeyError::Denied))
}

#[implements("FR-204-AC-45")]
fn scalar_buffer<T>(
    count: usize,
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<T>, ProbabilityDocumentError> {
    let mut values = Vec::new();
    kernel::reserve_source_capacity(&mut candidate.admission(), &mut values, count)?;
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn scalar_work(
    count: usize,
    candidate: &mut CandidateBudget<'_>,
) -> Result<(), ProbabilityDocumentError> {
    kernel::source_collection_work(&mut candidate.admission(), Some(count))
}

#[implements("FR-204-AC-45")]
fn reserve_scalar_append<T>(
    values: &mut Vec<T>,
    candidate: &mut CandidateBudget<'_>,
) -> Result<(), ProbabilityDocumentError> {
    kernel::reserve_source_capacity(&mut candidate.admission(), values, 1)
}

#[implements("FR-204-AC-45")]
fn filled_mask(
    count: usize,
    value: bool,
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let mut values = scalar_buffer(count, candidate)?;
    scalar_work(count, candidate)?;
    values.resize(count, value);
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn phase_mask(
    source: &kernel::Source,
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let mut values = scalar_buffer(source.product.states.len(), candidate)?;
    for state in source.product.ids() {
        scalar_work(1, candidate)?;
        values.push(source.active(state));
    }
    Ok(values)
}

#[implements("FR-204-AC-45")]
fn accepting_indices(
    components: &[Vec<usize>],
    mask: &[bool],
    mapped: &[Option<usize>],
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<Vec<usize>>, ProbabilityDocumentError> {
    let mut accepting = Vec::new();
    for component in components {
        let mut active = true;
        for state in component {
            scalar_work(1, candidate)?;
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
            scalar_work(1, candidate)?;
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
fn project(
    source: &ProbProduct,
    retained: &[bool],
    candidate: &mut CandidateBudget<'_>,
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
        tick(candidate)?;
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
        tick(candidate)?;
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
fn predecessors(
    product: &ProbProduct,
    reached: Vec<bool>,
    candidate: &mut CandidateBudget<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    kernel::support_predecessors(product, reached, |_| true, &mut candidate.admission())
}

#[implements(
    "FR-196-AC-16",
    "FR-196-AC-18",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-421-AC-19"
)]
#[implements("FR-204-AC-45")]
fn reset(
    system: &ModelSystem<'_>,
    part: &ConditionalPart,
    root: ProbStateId,
    (ordinal, root_count): (u32, usize),
    candidate: &mut CandidateBudget<'_>,
    control: SolveControl<'_>,
    output: &mut GeneralLongRunDocument,
) -> Result<Rational, Failure> {
    let SolveControl { limits, cancel } = control;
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
            tick(candidate)?;
            if reachable[edge.from.index()]
                && !part.source.active(edge.from)
                && edge.probability > Rational::from_integer(filament_exact::Integer::from(0_u64))
                && !reachable[edge.to.index()]
            {
                reachable[edge.to.index()] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let (mut process, original, mapped) = project(product, &reachable, candidate)?;
    process.decided.clear();
    let initial = mapped[root.index()].ok_or(ProbabilityDocumentError::Malformed)?;
    candidate.reserve(
        process
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Option<Rational>>()),
    )?;
    let mut terminal = vec![None; process.states.len()];
    let mut waiting = filled_mask(process.states.len(), false, candidate)?;
    for (state, source) in original.iter().copied().enumerate() {
        tick(candidate)?;
        if part.source.active(self::state(product, source)?) {
            let at = part.mapped[source].ok_or(ProbabilityDocumentError::Malformed)?;
            let ExtRational::Finite(value) = &post.values[at] else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            terminal[state] = Some(value.clone());
        } else {
            waiting[state] = true;
            let key = product.states[source]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let identity = candidate.identity;
            let mut admission = candidate.admission();
            process.states[state].certificate_state = Some(
                fsl_replay::reset_product_key_with_budget(
                    key,
                    ordinal,
                    root_count,
                    identity,
                    &mut admission,
                    cancel,
                )
                .map_err(|error| admission.refusal(error))?,
            );
        }
    }
    // Native product rows are contiguous by their source. Keep that owner
    // invariant while adding the reset choice beside each original row.
    candidate.reserve(
        process
            .edges
            .len()
            .saturating_mul(std::mem::size_of::<ProbEdge>()),
    )?;
    let mut ordinary = std::mem::take(&mut process.edges).into_iter().peekable();
    for (state, source) in original.iter().copied().enumerate() {
        tick(candidate)?;
        while ordinary
            .peek()
            .is_some_and(|edge| edge.from.index() == state)
        {
            tick(candidate)?;
            let edge = ordinary.next().ok_or(ProbabilityDocumentError::Malformed)?;
            if waiting[state] && can_activate[source] {
                process.edges.push(edge);
            }
        }
        if !waiting[state] || (can_activate[source] && !resettable[source]) {
            continue;
        }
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
        process.edges.push(ProbEdge {
            from: self::state(&process, state)?,
            to: self::state(&process, initial)?,
            choice: ProductAction::Reset,
            action: None,
            draw: None,
            probability: Rational::from_integer(filament_exact::Integer::from(1_u64)),
            elapsed: Rational::from_integer(filament_exact::Integer::from(0_u64)),
            rewards: Vec::new(),
        });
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
    let solution = crate::exact_probabilistic::decide_proper_terminal(
        &process,
        &terminal,
        objective,
        crate::exact_probabilistic::ExactProbabilityControls { limits, cancel },
        &mut candidate.meter,
        &mut candidate.retained,
        candidate::NativeProbabilityOperations,
    )?;
    let mut committed = scalar_buffer(terminal.len(), candidate)?;
    for value in &terminal {
        scalar_work(1, candidate)?;
        committed.push(value.is_some());
    }
    candidate.reserve(
        process.states.len().saturating_mul(96) + process.edges.len().saturating_mul(16),
    )?;
    let ranking = ranks(&process, &solution.policy, &committed, candidate)?;
    for (state, source) in original.iter().copied().enumerate() {
        if !waiting[state] {
            continue;
        }
        tick(candidate)?;
        let key = process.states[state]
            .certificate_state
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let ExtRational::Finite(value) = &solution.values[state] else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        candidate.reserve(3 * key.as_bytes().len() + 256)?;
        output.certificate.values.push(ExactProbabilityValue {
            state: key.clone(),
            value: value.clone(),
        });
        output.ranking.push((
            key.clone(),
            ranking[state].ok_or(ProbabilityDocumentError::Malformed)?,
        ));
        let selected = policy_action(&process, self::state(&process, state)?, &solution.policy)
            .ok_or(ProbabilityDocumentError::Malformed)?;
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
            )?),
        };
        output.policy.push(LongRunPolicyRow {
            state: key.clone(),
            choice,
        });
    }
    let ExtRational::Finite(value) = &solution.values[initial] else {
        return Err(ProbabilityDocumentError::Malformed.into());
    };
    Ok(value.clone())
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
fn prepare(
    (system, timed): (&ModelSystem<'_>, &TimedSystem<'_, '_>),
    claim: fsl_replay::ClaimRef<'_>,
    grid: &kernel::Grid,
    control: SolveControl<'_>,
    document_limits: ProbabilityDocumentLimits,
    candidate: &mut CandidateBudget<'_>,
    accounting: &mut accounting::Capture,
) -> Result<(Vec<ConditionalPart>, GeneralLongRunDocument), Failure> {
    let SolveControl { limits, cancel } = control;
    let Some(value_type) = claim.activation().value_type() else {
        return Err(Failure::Unavailable);
    };
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(Failure::Unavailable);
    };
    let identity = crate::engine_kernel::claim_identity::claim_identity(claim)
        .map_err(|_| ProbabilityDocumentError::IdentityMismatch)?;
    let bindings = reset_long_run::bindings(system, claim)?;
    let instances = system
        .claim_bindings(value_type)
        .map_err(ProductRefusal::NotSimulated)?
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
                .written_reference(object.clone(), instance)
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
            tick(candidate)?;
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
                candidate.admission(),
            )?;
            if source.product.initial.is_empty() {
                return Err(Failure::Unavailable);
            }
            source.mark_ready_persistent_locks(timed, &mut candidate.admission())?;
            {
                let active = phase_mask(&source, candidate)?;
                let can_activate = kernel::support_predecessors(
                    &source.product,
                    active,
                    |_| true,
                    &mut candidate.admission(),
                )?;
                for state in source.product.ids() {
                    tick(candidate)?;
                    if !can_activate[state.index()]
                        || !source.waiting_end_position(state, &mut candidate.admission())?
                    {
                        continue;
                    }
                    if source.waiting_physical_end(state, &mut candidate.admission())? {
                        if matches!(claim.scheduler(), ProbScheduler::Workload(_)) {
                            source.residual_choice = true;
                        }
                    } else if source.product.decided.iter().any(|(old, _)| *old == state) {
                        let mut admission = candidate.admission();
                        let model = source
                            .model_at(state)
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                        let quiescent = timed
                            .is_quiescent_with_budget(
                                model,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &mut admission,
                                cancel,
                            )
                            .map_err(|error| admission.refusal(error))?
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
            cancel,
            candidate,
            accounting,
        );
    }
    let mut parts = Vec::new();
    for (mut source, reference, activation) in originals {
        if !source.dead.is_empty() {
            let mut needed = filled_mask(source.product.states.len(), false, candidate)?;
            for state in &source.dead {
                scalar_work(1, candidate)?;
                needed[state.index()] = true;
            }
            super::refine_source_locks(
                &mut source,
                timed,
                claim,
                grid,
                &needed,
                limits,
                document_limits.storage_bytes,
                candidate,
                cancel,
            )?;
            if !source.dead.is_empty() {
                return Err(Failure::Unavailable);
            }
        }
        let components = source
            .accepting_components(&mut candidate.meter, cancel)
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
            document_limits.storage_bytes,
            candidate,
            cancel,
        )?;
        let mut targets = filled_mask(source.product.states.len(), false, candidate)?;
        let mut resettable = filled_mask(source.product.states.len(), false, candidate)?;
        for component in &components {
            let mut active = true;
            for index in component {
                scalar_work(1, candidate)?;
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
                scalar_work(1, candidate)?;
                if active {
                    targets[*state] = true;
                } else {
                    resettable[*state] = true;
                }
            }
        }
        for (state, _) in &source.product.decided {
            scalar_work(1, candidate)?;
            if source.active(*state) {
                targets[state.index()] = true;
            }
        }
        {
            for state in source.product.ids() {
                tick(candidate)?;
                if source.waiting_physical_end(state, &mut candidate.admission())? {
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
                scalar_work(1, candidate)?;
                target[*state] = true;
            }
        }
        for (state, _) in &post.decided {
            scalar_work(1, candidate)?;
            target[state.index()] = true;
        }
        // Establish the active continuation domain before using its
        // targets to decide whether any original root can activate.
        // Missing lock facts must not make an actual activation vacuous.
        let covered = {
            let graph = Graph::new(&post)?;
            graph.almost_sure_reach_with_work(&target, &mut || {
                crate::exact_probabilistic::charge_refinement_work(&mut candidate.meter, cancel)
            })?
        };
        if covered.iter().any(|covered| !*covered) {
            let mut needed = filled_mask(source.product.states.len(), false, candidate)?;
            for (index, covered) in covered.iter().enumerate() {
                scalar_work(1, candidate)?;
                if !covered {
                    needed[original[index]] = true;
                }
            }
            if !super::refine_source_locks(
                &mut source,
                timed,
                claim,
                grid,
                &needed,
                limits,
                document_limits.storage_bytes,
                candidate,
                cancel,
            )? {
                return Err(Failure::Unavailable);
            }
            for (state, value) in &source.product.decided {
                tick(candidate)?;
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
            let graph = Graph::new(&post)?;
            if graph
                .almost_sure_reach_with_work(&target, &mut || {
                    crate::exact_probabilistic::charge_refinement_work(&mut candidate.meter, cancel)
                })?
                .iter()
                .any(|covered| !*covered)
            {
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
                scalar_work(1, candidate)?;
                predicate.push(labels[0]);
            }
            Some(decide_general_delay_long_run_mdp(
                &post,
                &predicate,
                &accepting,
                objective,
                limits,
                cancel,
                &mut candidate.meter,
            )?)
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
    let fairness = fairness_records::fair_records(
        system,
        claim,
        document_limits,
        cancel,
        &mut candidate.meter,
        &mut candidate.retained,
    )?;
    let mut included = Vec::new();
    for (part, data) in parts.iter().enumerate() {
        scalar_work(1, candidate)?;
        if data.solution.is_some() {
            reserve_scalar_append(&mut included, candidate)?;
            included.push(part);
        }
    }
    let mut borrowed = scalar_buffer(included.len(), candidate)?;
    for part in &included {
        scalar_work(1, candidate)?;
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
        |part, state, choice, candidate| {
            let data = &parts[included[part]];
            action(
                system,
                &data.source,
                self::state(&data.source.product, data.original[state.index()])?,
                choice,
                candidate,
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
        |_, _, _, _| Err(ProbabilityDocumentError::Malformed),
    )?;
    for data in &parts {
        for state in data.source.product.ids() {
            tick(candidate)?;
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
    sort(
        &mut outer.certificate.predicate_states,
        |key| key,
        &mut candidate.meter,
        cancel,
    )?;
    if parts.iter().all(|part| part.solution.is_none()) {
        outer.conditional = Some(ProbabilityConditional::Vacuous);
        return Ok((parts, outer));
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
        |_, _, _, _| Err(ProbabilityDocumentError::Malformed),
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
            scalar_work(1, candidate)?;
            roots.push((*ordinal, *root));
        }
        for (ordinal, root) in roots {
            tick(candidate)?;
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
                    ExtRational::Finite(value) => value.clone(),
                    _ => return Err(ProbabilityDocumentError::Malformed.into()),
                }
            } else {
                reset(
                    system,
                    data,
                    root,
                    (ordinal, root_count),
                    candidate,
                    control,
                    &mut reset_document,
                )?
            };
            let key = data.source.product.states[root.index()]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            candidate.reserve(key.as_bytes().len() + 256)?;
            outer.certificate.values.push(ExactProbabilityValue {
                state: key.clone(),
                value: value.clone(),
            });
            data.roots.push((root, value));
        }
    }
    sort(
        &mut reset_document.certificate.values,
        |row| &row.state,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut reset_document.ranking,
        |(key, _)| key,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut reset_document.policy,
        |row| &row.state,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut outer.certificate.values,
        |row| &row.state,
        &mut candidate.meter,
        cancel,
    )?;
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
    Ok((parts, outer))
}

#[implements("FR-204-AC-46", "FR-196-AC-16", "FR-920-AC-11", "FSpec-FR-725-AC-15")]
#[implements("FR-940-AC-39")]
pub(super) fn run_in_scope(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    work: WorkScope,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: &simulation.limits.meter,
    };
    let unavailable = || {
        settled(
            ExactProbBuildIssue::RegionNotBuilt(RegionCause::DelayWeightedFraction),
            subject,
        )
    };
    if !matches!(
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()),
        Some(TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension)
    ) {
        return unavailable();
    }
    let system = match admit_in_scope_with_policy(
        simulation.clone(), work.clone(), cancel, accounting.policy(),
    ) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject),
    };
    let timed = match TimedSystem::for_subject(&system, claim.subject()) {
        Ok(timed) => timed,
        Err(_) => return unavailable(),
    };
    if !matches!(
        timed.source().source().clone(),
        filament_checked::model::temporal::TimeSourceKind::Dense
    ) {
        return unavailable();
    }
    let document_limits =
        ProbabilityDocumentLimits::for_exact(&request.limits, simulation.limits.meter);
    let mut candidate = CandidateBudget::new(document_limits, &work, cancel);
    let grid = match kernel::derive_grid(
        &timed,
        claim,
        &request.limits,
        cancel,
        &mut candidate.admission(),
    ) {
        Ok(grid) => grid,
        Err(error) => return reset_long_run::build_error(error, subject),
    };
    let prepared = prepare(
        (&system, &timed),
        claim,
        &grid,
        SolveControl {
            limits: &request.limits,
            cancel,
        },
        document_limits,
        &mut candidate,
        accounting,
    );
    let (parts, mut document) = match prepared {
        Ok(prepared) => prepared,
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
            ) => {
            return super::super::run_in_scope(
                request,
                cancel,
                tamper,
                tamper_witness,
                work,
                accounting,
            );
        }
        Err(Failure::Unavailable) => return unavailable(),
        Err(Failure::Document(error))
        | Err(Failure::Source(kernel::SourceError::Document(error))) => {
            return document_failure(error, subject)
        }
        Err(Failure::Numerical(error)) => {
            return unbounded_failure(error, &request.limits, subject)
        }
        Err(Failure::Source(kernel::SourceError::Product(error))) => {
            return build_refusal(*error, subject)
        }
        Err(Failure::Source(kernel::SourceError::Kernel(error))) => {
            return reset_long_run::build_error(*error, subject)
        }
        Err(Failure::Source(kernel::SourceError::Timed(error))) => {
            return reset_long_run::build_error(
                crate::exact_probabilistic::reset_long_run::timed_error(error),
                subject,
            )
        }
    };
    let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
        return broken();
    };
    let failing = parts.iter().enumerate().find_map(|(part, data)| {
        data.roots
            .iter()
            .find(|(_, value)| !holds(bound, value))
            .map(|(state, _)| (part, *state))
    });
    let checker = match check_subject(&simulation, cancel) {
        Some(Ok(checker)) => checker,
        Some(Err(error)) => return EngineReport::Refused(admission(&error)),
        None => return broken(),
    };
    let mut certificate = ExactProbabilityCertificate {
        values: document.certificate.values.clone(),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
        document.certificate.values = certificate.values.clone();
    }
    let bytes =
        match write_general_long_run_probability_certificate(&document, document_limits, cancel) {
            Ok(bytes) => bytes,
            Err(error) => return document_failure(error, subject),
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
            Err(error) => return document_failure(error, subject),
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
            checker.replay_witness_with_policy(
                &document.certificate.identity,
                &witness,
                &request.limits,
                cancel,
                &work,
                accounting.policy(),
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
        );
    }
    let claims = match simulation.input.source_probabilistic {
        Some(probabilistic) => probabilistic.claims(),
        None => return broken(),
    };
    let checked = checker.check_document_as_with_work_scope(
        claims,
        &document.certificate.identity,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        document_limits,
        cancel,
        &work,
    );
    checked_report(checked, certificate, None, None, subject)
}

#[cfg(test)]
mod mask_retention_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, Integer, LimitKind};
    use ix_trace_rs::trace;

    fn with_native_source(
        activate: bool,
        check: impl FnOnce(
            &kernel::Source,
            &mut CandidateBudget<'_>,
            &WorkScope,
            &Cancel,
            ProbabilityDocumentLimits,
            u64,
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
        let work_limit = base.meter_limits().work_units;
        let work = WorkScope::new(base.meter_limits());
        let cancel = Cancel::new();
        let system = base
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let limits = ExactProbLimits::default();
        let document = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
        let mut candidate = CandidateBudget::new(document, &work, &cancel);
        let grid = kernel::derive_grid(&timed, claim, &limits, &cancel, &mut candidate.admission())
            .unwrap();
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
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
            candidate.admission(),
        )
        .unwrap();
        check(
            &source,
            &mut candidate,
            &work,
            &cancel,
            document,
            work_limit,
        );
    }

    #[trace("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-45")]
    #[test]
    fn conditional_mask_family_keeps_native_phase_root_and_same_buffer_provenance() {
        with_native_source(true, |source, candidate, _, _, _, _| {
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
                scalar_work(1, candidate).unwrap();
                roots.push((*ordinal, *state));
            }
            for ((ordinal, state), (expected_ordinal, _, expected_state)) in
                roots.iter().zip(&source.product.initial)
            {
                assert_eq!((*ordinal, *state), (*expected_ordinal, *expected_state));
            }
        });
    }

    fn exact_layout<T>(source: &kernel::Source, candidate: &mut CandidateBudget<'_>) {
        let count = source.product.states.len();
        assert!(count > 0 && std::mem::size_of::<T>() > 0);
        let bytes = count.checked_mul(std::mem::size_of::<T>()).unwrap();
        let before = candidate.retained;
        let buffer = scalar_buffer::<T>(count, candidate).unwrap();
        assert_eq!(candidate.retained - before, u64::try_from(bytes).unwrap());
        assert!(buffer.is_empty() && buffer.capacity() >= count);
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn conditional_scalar_family_admits_exact_native_destination_layouts() {
        with_native_source(true, |source, candidate, _, _, _, _| {
            exact_layout::<bool>(source, candidate);
            exact_layout::<usize>(source, candidate);
            exact_layout::<Vec<usize>>(source, candidate);
            exact_layout::<(u32, ProbStateId)>(source, candidate);
            exact_layout::<(&ProbProduct, &LongRunResult)>(source, candidate);
        });
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn conditional_mask_family_keeps_paid_capacity_before_initializer_work_refusal() {
        with_native_source(true, |source, candidate, work, _, _, work_limit| {
            let count = source.product.states.len();
            assert!(count > 0);
            let paid = candidate.retained;
            let owner_work = 1 + u64::try_from(count).unwrap();
            let remaining = work_limit.checked_sub(work.consumed_work()).unwrap();
            work.meter()
                .charge(
                    Charge::new(ChargePoint::GraphEdge)
                        .work(Integer::from(remaining.checked_sub(owner_work).unwrap())),
                )
                .unwrap();
            assert!(matches!(filled_mask(count, false, candidate),
                Err(ProbabilityDocumentError::Accounting(record))
                if record.limit_kind == LimitKind::WorkUnits));
            assert_eq!(candidate.retained, paid + u64::try_from(count).unwrap());
        });
    }

    #[trace("FR-196-AC-15", "FR-204-AC-45")]
    #[test]
    fn conditional_accepting_indices_preserve_native_mapping_and_child_first_stops() {
        for case in 0..5 {
            with_native_source(
                true,
                |source, candidate, work, cancel, document, work_limit| {
                    let components = source
                        .accepting_components(&mut candidate.meter, cancel)
                        .unwrap();
                    assert!(
                        !components.is_empty(),
                        "the original timed cycle has a real accepting component"
                    );
                    let mask = phase_mask(source, candidate).unwrap();
                    let (_, original, mut mapped) =
                        project(&source.product, &mask, candidate).unwrap();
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
                    if case == 1 {
                        mapped[component[0]] = None;
                        let paid = candidate.retained;
                        assert!(matches!(
                            accepting_indices(&components[..1], &mask, &mapped, candidate),
                            Err(ProbabilityDocumentError::Malformed)
                        ));
                        assert_eq!(candidate.retained, paid + u64::try_from(bytes).unwrap());
                        return;
                    }
                    let available = if case == 2 {
                        u64::try_from(bytes).unwrap()
                    } else {
                        0
                    };
                    let fill = document
                        .storage_bytes
                        .checked_sub(candidate.retained)
                        .unwrap()
                        .checked_sub(available)
                        .unwrap();
                    candidate.reserve(usize::try_from(fill).unwrap()).unwrap();
                    let paid = candidate.retained;
                    if case == 3 {
                        let remaining = work_limit.checked_sub(work.consumed_work()).unwrap();
                        work.meter()
                            .charge(
                                Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)),
                            )
                            .unwrap();
                    }
                    if case == 4 {
                        cancel.cancel(CancelCause::Deadline);
                    }
                    let result = accepting_indices(&components[..1], &mask, &mapped, candidate);
                    match (case, result) {
                        (
                            2,
                            Err(ProbabilityDocumentError::Limit {
                                limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                                bound,
                                actual,
                            }),
                        ) => {
                            assert_eq!(bound, document.storage_bytes);
                            assert_eq!(
                                actual,
                                bound + u64::try_from(std::mem::size_of::<Vec<usize>>()).unwrap()
                            );
                            assert_eq!(candidate.retained, bound);
                        }
                        (3, Err(ProbabilityDocumentError::Accounting(record))) => {
                            assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                            assert_eq!(candidate.retained, paid);
                        }
                        (4, Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))) => {
                            assert_eq!(candidate.retained, paid);
                        }
                        (_, result) => panic!("original nested scalar cause survives: {result:?}"),
                    }
                },
            );
        }
    }
    #[trace("FR-196-AC-15", "FR-196-AC-16", "FR-204-AC-45")]
    #[test]
    fn conditional_accepting_filter_keeps_original_lazy_unmapped_branch() {
        with_native_source(false, |source, candidate, _, cancel, _, _| {
            let components = source
                .accepting_components(&mut candidate.meter, cancel)
                .unwrap();
            assert!(!components.is_empty());
            let mask = phase_mask(source, candidate).unwrap();
            assert!(mask.iter().all(|active| !active));
            let (post, _, mapped) = project(&source.product, &mask, candidate).unwrap();
            assert!(post.states.is_empty());
            assert!(mapped.iter().all(Option::is_none));
            let paid = candidate.retained;
            assert!(accepting_indices(&components, &mask, &mapped, candidate)
                .unwrap()
                .is_empty());
            assert_eq!(
                candidate.retained, paid,
                "an inactive original component neither maps a child nor allocates a parent row"
            );
        });
    }
}
