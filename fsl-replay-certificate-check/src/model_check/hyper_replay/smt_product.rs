// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned normalization of the selected hyper subject's identity rows.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::key::DeclarationKey;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::model_check::subject_identity::project_settlement_scope;

use crate::certificate::subject::{subject_simulation, CheckedSubject};
use crate::execute::ReplayRefusal;

/// SMT product identity admits universe keys even with no initial states
/// (FR-315-AC-59); ordinary trace replay's nonempty-initial guard differs.
#[implements("FR-315-AC-59", "FR-1051-AC-43")]
pub(super) fn admit_instance(
    request: &super::HyperReplayRequest<'_, '_>,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    systems: &[fsl_eval::simulation::model::ModelSystem<'_>],
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    crate::model_check::replay::poll_cancel(ctx)?;
    if request.instance.len() != clause.parameters().len() {
        return Err(super::shape_error(
            "SMT instance differs from checked parameter count",
        ));
    }
    for (parameter, (name, key)) in clause.parameters().iter().zip(&request.instance) {
        crate::model_check::replay::poll_cancel(ctx)?;
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|alias| alias.as_str() == parameter.alias())
            .ok_or_else(|| super::shape_error("SMT parameter names no checked alias"))?;
        if name != parameter.name() {
            return Err(super::shape_error(
                "SMT instance differs from checked parameter order",
            ));
        }
        let listed = systems
            .get(slot)
            .ok_or_else(|| super::shape_error("SMT parameter has no checked subject"))?
            .hyper_bindable(parameter.object(), ctx.bounds(), ctx.builder())
            .map_err(|refusal| {
                super::refused(super::ModelTraceRefusal::NotSimulated(Box::new(refusal)))
            })?;
        if !listed.iter().any(|instance| &instance.key == key) {
            return Err(super::shape_error(
                "SMT instance key is outside its checked population",
            ));
        }
    }
    Ok(())
}

#[implements("FR-1051-AC-43")]
fn fund(owner: &mut OutputAdmission, bytes: usize) -> Result<(), ReplayRefusal> {
    owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(ReplayRefusal::OutputAdmission)
}

#[implements("FR-1051-AC-43")]
fn text(value: &str, owner: &mut OutputAdmission) -> Result<String, ReplayRefusal> {
    owner
        .admit_work(u64::try_from(value.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    fund(owner, value.len())?;
    let mut result = String::new();
    result.try_reserve_exact(value.len()).map_err(|_| {
        ReplayRefusal::ReplayMaterializationHostAllocationFailed {
            requested: value.len(),
        }
    })?;
    result.push_str(value);
    Ok(result)
}

/// Normalize only the original checked binding; the shared writer receives
/// already canonical component rows and performs no semantic normalization.
#[implements("FR-1051-AC-43")]
pub(super) fn checked_scope(
    subject: &CheckedSubject<'_>,
    owner: &mut OutputAdmission,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<serde_json::Value, ReplayRefusal> {
    let mut initial = BTreeSet::new();
    for document in &subject.binding.initial {
        fund(owner, std::mem::size_of::<(String, String)>())?;
        initial.insert((
            text(&document.authority, owner)?,
            text(&document.identity, owner)?,
        ));
    }
    let mut universes: BTreeMap<DeclarationKey, Vec<String>> = BTreeMap::new();
    for universe in &subject.binding.universes {
        if !universes.contains_key(&universe.population) {
            fund(owner, std::mem::size_of::<(DeclarationKey, Vec<String>)>())?;
            universes.insert(
                DeclarationKey {
                    package: text(&universe.population.package, owner)?,
                    node: text(&universe.population.node, owner)?,
                },
                Vec::new(),
            );
        }
        let members = universes
            .get_mut(&universe.population)
            .expect("the checker inserted this population");
        for member in &universe.keys {
            fund(owner, std::mem::size_of::<String>())?;
            members.try_reserve_exact(1).map_err(|_| {
                ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                    requested: std::mem::size_of::<String>(),
                }
            })?;
            members.push(text(member, owner)?);
        }
    }
    let mut packages = BTreeSet::new();
    let simulation = subject_simulation(subject);
    for selection in simulation.input.model_selections {
        fund(owner, std::mem::size_of::<String>())?;
        packages.insert(text(&selection.identity, owner)?);
    }
    let requested = subject
        .proof_bounds
        .len()
        .checked_mul(std::mem::size_of::<&fsl_foundation::bound::ProofBound>())
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    fund(owner, requested)?;
    let mut bounds = Vec::new();
    bounds
        .try_reserve_exact(subject.proof_bounds.len())
        .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })?;
    bounds.extend(subject.proof_bounds.iter());
    order_bounds(&mut bounds, owner)?;
    owner
        .admit_work(u64::try_from(bounds.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    bounds.dedup();
    project_settlement_scope(
        &initial,
        &universes,
        &packages,
        &bounds,
        owner,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|error| scope_refusal(ctx, error))
}

/// The replay refusal of settlement metadata that was not projected: the
/// owner's denial, the allocator's refusal, or the carried kernel stop.
pub(super) fn scope_refusal(
    ctx: &fsl_eval::context::EvalContext<'_>,
    error: fsl_replay_base::model_check::subject_identity::ScopeProjectionError,
) -> ReplayRefusal {
    use fsl_replay_base::model_check::subject_identity::ScopeProjectionError as E;
    match error {
        E::Policy(failure) => ReplayRefusal::OutputAdmission(failure),
        E::Allocation { requested } => {
            ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested }
        }
        E::Capacity { .. } => ReplayRefusal::ReplayMaterializationReservationSizeOverflow,
        E::Stopped(stop) => crate::model_check::replay::stop_refusal(ctx, stop),
    }
}

/// Stop before an unpaid comparison; the canonical order never depends on
/// whether a comparison happened before or after an admission denial.
#[implements("FR-1051-AC-43")]
fn order_bounds(
    bounds: &mut [&fsl_foundation::bound::ProofBound],
    owner: &mut OutputAdmission,
) -> Result<(), ReplayRefusal> {
    for index in 1..bounds.len() {
        let mut at = index;
        while at > 0 {
            owner
                .admit_work(1)
                .map_err(ReplayRefusal::OutputAdmission)?;
            let (earlier, later) = (bounds[at - 1], bounds[at]);
            if (earlier.domain(), earlier.kind(), earlier.bound())
                <= (later.domain(), later.kind(), later.bound())
            {
                break;
            }
            bounds.swap(at - 1, at);
            at -= 1;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::bound::{DomainKind, FiniteBound, ProofBound};
    use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay_base::test_support::fixture_key;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1051-AC-43", "FSpec-FR-331-AC-87")]
    fn canonical_bound_ordering_stops_at_the_original_owner_denial() {
        let domain = filament_semantic_value::bound::DomainKey::Node {
            node: fixture_key(
                "p",
                vec![filament_exact::PathSegment::Text("N".to_owned())],
                0,
            ),
            path: Vec::new(),
        };
        let bounds = [1, 2, 3].map(|maximum| {
            ProofBound::new(
                domain.clone(),
                Some(DomainKind::Population),
                FiniteBound::Cardinality { maximum },
            )
            .unwrap()
        });
        for allowance in 0..=3 {
            let mut owner = OutputAdmission::new(OutputAdmissionLimits {
                work_units: allowance,
                output_bytes: 4096,
            });
            let mut rows = [&bounds[2], &bounds[1], &bounds[0]];
            let result = order_bounds(&mut rows, &mut owner);
            if allowance == 3 {
                result.expect("the three canonical comparisons are funded");
                assert_eq!(rows, [&bounds[0], &bounds[1], &bounds[2]]);
            } else {
                assert!(matches!(
                    result,
                    Err(ReplayRefusal::OutputAdmission(OutputAdmissionFailure::Work {
                        limit, consumed, requested: 1,
                    })) if limit == allowance && consumed == allowance
                ));
            }
        }
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 3,
            output_bytes: 4096,
        });
        owner.admit_work(3).unwrap();
        let mut rows = [&bounds[2], &bounds[1], &bounds[0]];
        assert!(matches!(
            order_bounds(&mut rows, &mut owner),
            Err(ReplayRefusal::OutputAdmission(
                OutputAdmissionFailure::Work {
                    limit: 3,
                    consumed: 3,
                    requested: 1,
                }
            ))
        ));
    }
}
