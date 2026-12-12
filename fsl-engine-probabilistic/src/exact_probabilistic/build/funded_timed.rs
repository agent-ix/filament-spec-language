// SPDX-License-Identifier: AGPL-3.0-or-later
//! Existing timed dispatch and configured product construction.

use super::*;

#[implements("FR-125-AC-9")]
pub(super) fn build_configured<N: ProbabilityOperations>(
    request: ProductRequest<'_>,
    work: WorkScope,
    cancel: &Cancel,
    key_policy: Option<&KeyPolicy<'_>>,
    region: Option<bool>,
    operations: &N,
) -> Result<(ProbBuild, Option<Monitor<PropertyAutomaton>>), BudgetedProductError> {
    let ProductRequest {
        subject,
        claim,
        limits,
    } = request;
    let limits_all = limits;
    let limits = limits_all.model;
    let probabilistic = subject.simulation.input.probabilistic;
    let automaton_meter = work.meter().with_cancel(cancel.clone());
    let system = admit_in_scope(subject.simulation, work, cancel)?;
    match TimedSystem::for_subject(&system, claim.subject()) {
        Ok(timed) => {
            if key_policy.is_some() {
                return Err(
                    ModelKeyError::Unsupported("untimed budgeted probabilistic product").into(),
                );
            }
            return super::super::digital::build(
                &system,
                timed,
                claim,
                &limits_all,
                cancel,
                region,
                operations,
            )
            .map(|build| (build, None))
            .map_err(BudgetedProductError::Product);
        }
        Err(TimedSubjectRefusal::NoTimedModel { .. }) => {}
        Err(TimedSubjectRefusal::NotSimulated(refusal)) => {
            return Err(ProductRefusal::NotSimulated(refusal).into());
        }
        Err(TimedSubjectRefusal::ParameterizedGuard { .. }) => {
            return Err(crate::exact_probabilistic::product_fault(
                "timed-guard-reads-no-operation-parameter",
            )
            .into());
        }
        Err(TimedSubjectRefusal::NestedUnboundedCollection { .. }) => {
            return Err(crate::exact_probabilistic::product_fault(
                "timed-clocks-nest-no-unbounded-collections",
            )
            .into());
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
    let (plan, reads) =
        Plan::of(claim, limits.max_automaton_states, automaton_meter).map_err(|fault| {
            plan_refusal(
                fault,
                claim.claim().occurrence(),
                fsl_semantics::check::timed_form_member_path(claim.claim()),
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
                .claim_bindings(over.1)
                .map_err(ProductRefusal::NotSimulated)?
                .into_instances()
                .into_iter()
                .map(|instance| {
                    let reference = system
                        .written_reference(object.clone(), &instance)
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
        measure_meter: system.fresh_meter().with_cancel(cancel.clone()),
        reads,
        bindings,
        max_states: limits.limits.max_states,
        max_transitions: limits.limits.max_transitions,
        cancel,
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
    };
    builder.run()
}
