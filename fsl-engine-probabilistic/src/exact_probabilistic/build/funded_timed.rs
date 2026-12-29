// SPDX-License-Identifier: AGPL-3.0-or-later
//! Existing timed dispatch and configured product construction.

use super::*;

#[implements("FR-125-AC-9", "FR-230-AC-78")]
pub(super) fn build_configured<'i, N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    item: &'i ItemExec<'i>,
    cancel: &Cancel,
    key_policy: Option<&KeyPolicy>,
    region: Option<bool>,
    operations: N,
) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), BudgetedProductError> {
    #[cfg(feature = "test-support")]
    super::super::PRODUCT_CONSTRUCTION.with(|counts| {
        let mut next = counts.get();
        if key_policy.is_some_and(|policy| policy.stationary.is_some()) {
            next.stationary_layers += 1;
        } else {
            next.builds += 1;
        }
        counts.set(next);
    });
    let ProductRequest {
        subject,
        claim,
        limits,
        ..
    } = request;
    let limits_all = limits;
    let limits = limits_all.model;
    let probabilistic = subject.simulation.input.probabilistic;

    let system = admit_in_scope(subject.simulation, item, cancel)?;
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx());
    match timed {
        Ok(timed) => {
            if key_policy.is_some() {
                return Err(Box::new(ModelKeyError::Unsupported(
                    "untimed budgeted probabilistic product",
                ))
                .into());
            }
            return super::super::digital::build(
                &system,
                timed,
                claim,
                &limits_all,
                item,
                region,
                operations,
            )
            .map(|build| (build, None))
            .map_err(BudgetedProductError::Product);
        }
        Err(TimedSubjectRefusal::NoTimedModel { .. }) => {}
        Err(TimedSubjectRefusal::Construction(stop)) => {
            return Err(ProductRefusal::expansion(stop).into());
        }
        Err(TimedSubjectRefusal::Cancelled(source)) => {
            return Err(ProductRefusal::Stopped(
                crate::exact_probabilistic::ProductStop::Cancelled(source),
            )
            .into());
        }
        Err(TimedSubjectRefusal::NotSimulated(refusal)) => {
            return Err(ProductRefusal::not_simulated(refusal).into());
        }
        Err(TimedSubjectRefusal::Unbounded { .. }) => {
            return Err(crate::exact_probabilistic::product_fault(
                "timed-clock-owners-have-universes",
            )
            .into());
        }
    }
    let (kind, workload) = match &claim.scheduler() {
        filament_checked::model::probabilistic::ProbScheduler::Workload(name) => {
            let workload = probabilistic.workload(name).ok_or_else(|| {
                crate::exact_probabilistic::product_fault("claim-workload-is-declared")
            })?;
            (ProductKind::Dtmc, Some(workload))
        }
        filament_checked::model::probabilistic::ProbScheduler::Every => (ProductKind::Mdp, None),
    };
    let (plan, reads) = Plan::of(claim, limits.max_automaton_states, item).map_err(|fault| {
        plan_refusal(
            fault,
            claim.claim().occurrence(),
            fsl_semantics::check::timed_form_member_path(claim.claim()),
            item,
        )
    })?;
    let bindings = match &claim.over() {
        None => vec![(None, None)],
        Some(over) => {
            let ValueType::Reference(object) = over.1 else {
                return Err(
                    crate::exact_probabilistic::product_fault("over-is-an-object-type").into(),
                );
            };
            // FR-125-AC-13: the empty claim (no initial state, no instance)
            // is settled by the caller before this build reads a product,
            // so only the instances of a non-empty claim are read here.
            system
                .claim_bindings(over.1, item.bounds(), item.storage())
                .map_err(ProductRefusal::not_simulated)?
                .into_instances()
                .into_iter()
                .map(|instance| {
                    let reference = system
                        .written_reference(object.clone(), &instance, item.bounds(), item.storage())
                        .map_err(kernel_stop_refusal)?
                        .map_err(ProductRefusal::Internal)?;
                    Ok((Some(instance), Some(reference)))
                })
                .collect::<Result<Vec<_>, ProductRefusal>>()?
        }
    };
    let builder = Builder {
        system: &system,
        key_policy,
        target_mode: if key_policy.is_some()
            && matches!(
                claim.form(),
                filament_checked::model::probabilistic::ProbForm::ExpectedReward { .. }
            ) {
            CandidateTargetMode::FirstRewardTarget
        } else if key_policy.is_some()
            && matches!(
                claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Every
            )
            && matches!(
                claim.form(),
                filament_checked::model::probabilistic::ProbForm::Reach {
                    target: filament_checked::model::probabilistic::ReachTarget::Eventually(_),
                    ..
                }
            )
        {
            CandidateTargetMode::FirstMdpTarget
        } else {
            CandidateTargetMode::Continue
        },
        workload,
        kind,
        plan,
        event_horizon: match &claim.form() {
            filament_checked::model::probabilistic::ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula { horizon, .. },
                ..
            } => Some(*horizon),
            _ => None,
        },
        item,
        reads,
        bindings,
        max_states: limits.limits.max_states,
        max_transitions: limits.limits.max_transitions,
        nodes: Product::default(),
        index: SourceMap::new(false),
        pending_keys: SourceSet::new(false),
        readings: BTreeMap::new(),
        queue: VecDeque::new(),
        fairness_operations: claim
            .fairness()
            .iter()
            .filter_map(|constraint| {
                system
                    .operation_text(
                        constraint.operation().declaring_type(),
                        constraint.operation().name(),
                    )
                    .map(|text| FairnessOperationIdentity {
                        operation: constraint.operation().clone(),
                        text: text.to_owned(),
                    })
            })
            .collect(),
        fairness: claim.fairness().to_vec(),
        partial: false,
        omitted: Vec::new(),
        key_lease: std::cell::RefCell::new(None),
        path_lease: std::cell::RefCell::new(None),
    };
    builder.run()
}
