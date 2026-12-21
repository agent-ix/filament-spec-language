// SPDX-License-Identifier: AGPL-3.0-or-later
//! A checked claim read over every initial root of the checker's own graph
//! (FR-201, FR-203): its value, and the value kept for each root.

use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::probabilistic::{Bound, CheckedProbabilisticClaim, ProbForm};
use filament_exact::{Cancel, ObjectReference, Rational};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_package_base::ObligationIdentity;
use ix_trace_rs::implements;

use super::{
    bind_claim, claim_bindings, CheckedInitialValues, CheckerGraph,
    ExactProbabilityCertificateCheck, ExactProbabilityGraphError, ProbabilityDocumentError,
    ProbabilityDocumentLimits, ProbabilityKeyAdmission, ProbabilityProductKey,
};

pub(super) struct InitialRoot {
    pub(super) index: u32,
    pub(super) binding: Option<ObjectReference>,
    pub(super) key: ProbabilityProductKey,
}

/// Rebuild initial identities from the admitted subject, in authored order.
#[implements("FR-1042-AC-37", "FR-203-AC-23", "FR-203-AC-24", "FR-203-AC-25")]
pub(super) fn model_roots(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Vec<InitialRoot>, ProbabilityDocumentError> {
    let claim = bind_claim(claims, item, cancel)?;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        let bindings = claim_bindings(system, claim, meter.bounds(), meter.storage())?;
        let references: Vec<Option<&ObjectReference>> = if bindings.is_empty() {
            vec![None]
        } else {
            bindings
                .iter()
                .map(|binding| Some(&binding.reference))
                .collect()
        };
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let mut storage = 0_u64;
        let mut roots = Vec::new();
        for (index, state) in initials.iter().enumerate() {
            let index = match u32::try_from(index) {
                Ok(index) => index,
                Err(_) => return Err(ProbabilityDocumentError::Malformed),
            };
            for reference in &references {
                let mut admission =
                    ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, cancel);
                let key = system
                    .state_key_bytes_with_budget(state, identity, &admission.meter().ctx())
                    .and_then(|bytes| {
                        super::document::model_product_key_with_budget(
                            *reference,
                            &bytes,
                            identity,
                            &admission.meter().ctx(),
                        )
                    })
                    .map_err(|error| admission.refusal(error))?;
                roots.push(InitialRoot {
                    index,
                    binding: reference.cloned(),
                    key,
                });
            }
        }
        Ok(roots)
    })
}

/// The initial root the claim is read at: the one of least value under `>=`
/// and of greatest value under `<=`, the first such root in root order.
/// Read the checked value map; a root without a value is malformed.
#[implements("FR-1042-AC-36", "FR-203-AC-23", "FR-203-AC-24")]
pub(super) fn least_favourable<'g>(
    graph: &'g CheckerGraph,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    bound: &Bound,
    meter: &ProbabilityCheck<'_>,
) -> Result<&'g ProbabilityProductKey, ProbabilityDocumentError> {
    let mut selected: Option<(&ProbabilityProductKey, &Rational)> = None;
    for root in &graph.initial_states {
        meter.poll()?;
        let offered = values
            .get(root)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let replaces = match selected {
            None => true,
            Some((_, held)) => match bound {
                Bound::AtLeast(_) => meter.lt(offered, held)?,
                Bound::AtMost(_) => meter.gt(offered, held)?,
            },
        };
        if replaces {
            selected = Some((root, offered));
        }
    }
    selected
        .map(|(root, _)| root)
        .ok_or_else(|| ExactProbabilityGraphError::NoInitialState.into())
}

/// Keep each initial root's checked value on an acceptance over several
/// roots, in initial-state then binding order, reading the accepted
/// certificate's own rows. A rejection, a measure that keeps its own coverage
/// and exact profiles using another product retain their
/// own coverage. A finite bound without a row for an admitted root is malformed.
#[implements("FR-1042-AC-36", "FR-203-AC-23", "FR-203-AC-24")]
pub(super) fn retain(
    check: ExactProbabilityCertificateCheck,
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let ExactProbabilityCertificateCheck::Accepted(accepted) = &check else {
        return Ok(check);
    };
    if accepted.initial_values.is_some() {
        return Ok(check);
    }
    let claim = bind_claim(claims, item, cancel)?;
    if !matches!(
        claim.form(),
        ProbForm::Reach { .. } | ProbForm::Probability { .. } | ProbForm::ExpectedReward { .. }
    ) {
        return Ok(check);
    }
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let initials = ProbabilityCheck::within(work, &own_bounds, |meter| {
        system
            .try_initial(&mut meter.ctx_mut())
            .map(|initials| initials.len())
    })?;
    if initials < 2 {
        return Ok(check);
    }
    let roots = model_roots(system, claims, item, limits, cancel, work)?;
    let infinite = if accepted.bound.is_none()
        && matches!(claim.form(), ProbForm::ExpectedReward { .. })
        && roots.iter().any(|root| {
            accepted
                .certificate
                .values
                .binary_search_by(|row| row.state.cmp(&root.key))
                .is_err()
        }) {
        // The immutable bytes belong to an acceptance whose checker already
        // validated every infinity marker against its independently built graph.
        let bytes = accepted
            .document
            .as_deref()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let document =
            super::document::read_probability_proof_document_in_scope(bytes, limits, cancel, work)?;
        document.positive_infinity_values().to_vec()
    } else {
        Vec::new()
    };
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        retain_checked(check, roots, &infinite, meter)
    })
}

/// Missing finite rows may be skipped only for independently validated markers.
#[implements("FR-1042-AC-36", "FR-203-AC-23", "FR-203-AC-24", "FR-203-AC-25")]
pub(super) fn retain_checked(
    check: ExactProbabilityCertificateCheck,
    roots: Vec<InitialRoot>,
    infinite: &[ProbabilityProductKey],
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let ExactProbabilityCertificateCheck::Accepted(mut accepted) = check else {
        return Ok(check);
    };
    let unchanged = |accepted| Ok(ExactProbabilityCertificateCheck::Accepted(accepted));
    let mut read = BTreeSet::new();
    let mut coverage = CheckedInitialValues {
        values: Vec::new(),
        bindings: Vec::new(),
        instances: None,
    };
    for InitialRoot {
        index,
        binding,
        key,
    } in roots
    {
        if infinite.contains(&key) {
            continue;
        }
        let rows = &accepted.certificate.values;
        let Ok(Some(row)) = rows
            .binary_search_by(|row| row.state.cmp(&key))
            .map(|position| rows.get(position))
        else {
            return if accepted.bound.is_some() || !infinite.is_empty() {
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    super::ProbabilityCertificateRejection {
                        rule: super::ProbabilityCertificateRule::Malformed,
                        at: super::ProbabilityCertificateLocus::Member("values"),
                    },
                ))
            } else {
                unchanged(accepted)
            };
        };
        if !read.insert(key) {
            continue;
        }
        coverage.values.push((index, Some(meter.copy(&row.value)?)));
        coverage.bindings.push(binding);
    }
    accepted.initial_values = Some(coverage);
    unchanged(accepted)
}
