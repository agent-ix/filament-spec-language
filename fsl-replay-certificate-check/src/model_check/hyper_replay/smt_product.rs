// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned normalization of the selected hyper subject's identity rows.

use std::collections::{BTreeMap, BTreeSet};
use ix_trace_rs::implements;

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
) -> Result<(), ReplayRefusal> {
    crate::model_check::replay::poll_cancel(request.cancel)?;
    if request.instance.len() != clause.parameters().len() {
        return Err(super::shape_error(
            "SMT instance differs from checked parameter count",
        ));
    }
    for (parameter, (name, key)) in clause.parameters().iter().zip(&request.instance) {
        crate::model_check::replay::poll_cancel(request.cancel)?;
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
            .hyper_bindable(parameter.object())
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

fn fund(owner: &mut OutputAdmission, bytes: usize) -> Result<(), ReplayRefusal> {
    owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    owner
        .admit_output_materialization(bytes)
        .map_err(ReplayRefusal::OutputAdmission)
}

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
    let mut failure = None;
    bounds.sort_unstable_by(|a, b| {
        if failure.is_some() {
            return std::cmp::Ordering::Equal;
        }
        match owner.admit_work(1) {
            Ok(()) => a.cmp(b),
            Err(denial) => {
                failure = Some(denial);
                std::cmp::Ordering::Equal
            }
        }
    });
    if let Some(failure) = failure {
        return Err(ReplayRefusal::OutputAdmission(failure));
    }
    owner
        .admit_work(u64::try_from(bounds.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    bounds.dedup();
    project_settlement_scope(&initial, &universes, &packages, &bounds, owner)
        .map_err(ReplayRefusal::ValueMaterialization)
}
