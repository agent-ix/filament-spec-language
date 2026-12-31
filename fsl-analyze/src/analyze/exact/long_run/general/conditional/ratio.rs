// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conditional chain roles retain the whole original activation history.

use super::*;
use crate::exact_probabilistic::UnboundedResult;
use fsl_engine_probabilistic::exact_probabilistic::item::Stopped;
use fsl_replay::{
    ProbabilityCertificateDocument, ProbabilityObjective, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute,
};

#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
#[implements("FR-204-AC-45")]
fn solve_activation<'item: 'exec, 'exec>(
    part: &mut ConditionalPart,
    limits: &ExactProbLimits,
    candidate: &mut CandidateBudget<'item, 'exec>,
    exec: &'item ItemExec<'exec>,
) -> Result<UnboundedResult, Failure> {
    let count = part.post.states.len();
    candidate.reserve(count.saturating_mul(std::mem::size_of::<Option<Rational>>()))?;
    let mut terminal = std::iter::repeat_with(|| None)
        .take(count)
        .collect::<Vec<_>>();
    for (at, original) in part.original.iter().copied().enumerate() {
        candidate.poll()?;
        let active = part.source.active(state(&part.source.product, original)?);
        if active || !part.can_activate[original] {
            terminal[at] = Some(match if active { exec.one() } else { exec.zero() } {
                Ok(value) => value,
                Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                    return Err(Failure::Numerical(UnboundedError::Stopped(Stopped(record))))
                }
                Err(crate::exact_probabilistic::Fail::Kernel(_)) => {
                    return Err(Failure::Unavailable)
                }
            });
        }
    }
    // Physical long-run payoff zero is not an activation failure. This view
    // keeps every original edge and absorbs only first activation/no-reach.
    let decided = std::mem::take(&mut part.post.decided);
    let solved = crate::exact_probabilistic::decide_proper_terminal(
        &part.post,
        &terminal,
        UnboundedObjective::Min,
        limits,
        exec,
    );
    part.post.decided = decided;
    solved.map_err(Failure::from)
}

#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
fn activation_document<'item: 'exec, 'exec>(
    part: &mut ConditionalPart,
    solved: &UnboundedResult,
    identity: fsl_package_base::ObligationIdentity,
    timed: &TimedSystem<'_, '_>,
    grid: &kernel::Grid,
    candidate: &mut CandidateBudget<'item, 'exec>,
    exec: &'item ItemExec<'exec>,
) -> Result<ProbabilityCertificateDocument, Failure> {
    let count = part.post.states.len();
    let mut committed = filled_mask(count, false, candidate)?;
    let mut targets = Vec::new();
    for (at, original) in part.original.iter().copied().enumerate() {
        candidate.poll()?;
        let active = part.source.active(state(&part.source.product, original)?);
        committed[at] = active || !part.can_activate[original];
        if active {
            let key = part.post.states[at]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            candidate
                .reserve(key.as_bytes().len() + std::mem::size_of::<ProbabilityProductKey>())?;
            targets.push(key.clone());
        }
    }
    let decided = std::mem::take(&mut part.post.decided);
    let ranks = crate::analyze::exact::candidate::ranks_where(
        &part.post,
        &solved.policy,
        &committed,
        |state| part.can_activate[part.original[state.index()]],
        candidate,
        exec,
    );
    part.post.decided = decided;
    let ranks = ranks?;
    candidate.reserve(count.saturating_mul(
        std::mem::size_of::<ExactProbabilityValue>()
            + std::mem::size_of::<(ProbabilityProductKey, u64)>(),
    ))?;
    let mut values = Vec::with_capacity(count);
    let mut ranking = Vec::with_capacity(count);
    for at in part.post.ids() {
        candidate.poll()?;
        let ExtRational::Finite(value) = &solved.values[at.index()] else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        let row = document::value_row(&part.post, at, value, candidate, exec)?;
        candidate.reserve(
            row.state.as_bytes().len() + std::mem::size_of::<(ProbabilityProductKey, u64)>(),
        )?;
        ranking.push((
            row.state.clone(),
            if part.can_activate[part.original[at.index()]] {
                ranks[at.index()].ok_or(ProbabilityDocumentError::Malformed)?
            } else {
                0
            },
        ));
        values.push(row);
    }
    sort(&mut targets, |key| key, exec)?;
    sort(&mut values, |row| &row.state, exec)?;
    sort(&mut ranking, |(key, _)| key, exec)?;
    Ok(ProbabilityCertificateDocument {
        cyclic_dtmc: true,
        identity,
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Workload,
        timed: Some(TimedProbabilityObjective {
            route: TimedProbabilityRoute::Region,
            unit: timed.source().unit_node().clone(),
            scale: grid.scale,
            form: TimedProbabilityForm::Reach,
            chain: None,
        }),
        values,
        ranking,
        policy: None,
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "Borrow existing original source and numerical owners without a second budget."
)]
#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
#[implements("FSpec-FR-421-AC-19")]
#[implements("FR-204-AC-45")]
#[implements("FR-203-AC-42")]
pub(super) fn prepare<'item: 'exec, 'exec>(
    originals: Vec<(kernel::Source, Option<ObjectReference>, ObjectReference)>,
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    candidate: &mut CandidateBudget<'item, 'exec>,
    exec: &'item ItemExec<'exec>,
    accounting: &mut accounting::Capture,
) -> Result<Prepared, Failure> {
    let identity = crate::engine_kernel::claim_identity::claim_identity(claim)
        .map_err(|_| ProbabilityDocumentError::IdentityMismatch)?;
    let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
        return Err(Failure::Unavailable);
    };
    let objective = match bound {
        Bound::AtLeast(_) => UnboundedObjective::Min,
        Bound::AtMost(_) => UnboundedObjective::Max,
    };
    let mut parts = Vec::new();
    let mut denominators = scalar_buffer(originals.len(), candidate)?;
    for (mut source, reference, activation) in originals {
        let solution = super::super::solve::original(
            &mut source,
            timed,
            claim,
            grid,
            limits,
            candidate,
            exec,
            objective,
            accounting,
        )?;
        let active = phase_mask(&source, candidate)?;
        let can_activate = predecessors(&source.product, active, candidate)?;
        if source.residual_choice {
            return Err(Failure::Unavailable);
        }
        let all = filled_mask(source.product.states.len(), true, candidate)?;
        let (post, original, mapped) = project(&source.product, &all, candidate)?;
        candidate.reserve(std::mem::size_of::<ConditionalPart>())?;
        let mut part = ConditionalPart {
            source,
            reference,
            activation,
            post,
            original,
            mapped,
            solution: Some(solution),
            roots: Vec::new(),
            can_activate,
            resettable: Vec::new(),
        };
        let activation_solution = solve_activation(&mut part, limits, candidate, exec)?;
        for (_, _, root) in &part.source.product.initial {
            candidate.poll()?;
            let original = part.mapped[root.index()].ok_or(ProbabilityDocumentError::Malformed)?;
            let Some(ExtRational::Finite(probability)) = activation_solution.values.get(original)
            else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            let ExtRational::Finite(numerator) = &part
                .solution
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .values[original]
            else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            if numerator.numerator().is_negative()
                || probability.numerator().is_negative()
                || exec.cmp(numerator, probability)?.is_gt()
                || probability.is_zero() == part.can_activate[root.index()]
            {
                return Err(ProbabilityDocumentError::Malformed.into());
            }
            if probability.is_zero() {
                continue;
            }
            let quotient = exec
                .div(numerator, probability)?
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if quotient.max_part_bits() > limits.max_rational_bits {
                return Err(UnboundedError::MaxRationalBits.into());
            }
            candidate.reserve(
                std::mem::size_of::<(ProbStateId, Rational)>()
                    + crate::analyze::exact::candidate::rational_bytes(&quotient),
            )?;
            part.roots.push((
                *root,
                crate::analyze::exact::arithmetic::owned_copy(exec, &quotient)?,
            ));
        }
        denominators.push(activation_solution);
        parts.push(part);
    }
    if !exec.evidence_mode().is_checked() && claim.fairness().is_empty() {
        match ordinary_initial_values(&parts, bound, exec) {
            Ok(Some(basis)) => return Ok(Prepared::Native(basis)),
            Ok(None) => {}
            Err(report) => return Ok(Prepared::Stopped(report)),
        }
    }
    let mut denominator_document: Option<ProbabilityCertificateDocument> = None;
    for (part, solution) in parts.iter_mut().zip(denominators) {
        let mut exact = activation_document(
            part,
            &solution,
            identity.clone(),
            timed,
            grid,
            candidate,
            exec,
        )?;
        if let Some(merged) = &mut denominator_document {
            merged.targets.append(&mut exact.targets);
            merged.values.append(&mut exact.values);
            merged.ranking.append(&mut exact.ranking);
        } else {
            denominator_document = Some(exact);
        }
    }
    let fairness = fairness_records::fair_records(system, claim, document_limits, exec)?;
    let subject = || document::Subject {
        identity: identity.clone(),
        claim,
        unit: timed.source().unit_node().clone(),
        scale: grid.scale,
        residual_choice: false,
    };
    let mut outer = document::document(
        subject(),
        &[],
        fairness.clone(),
        candidate,
        exec,
        |_, _, _, _, _| Err(ProbabilityDocumentError::Malformed),
    )?;
    for part in &parts {
        for at in part.post.ids() {
            if part.post.labels[at.index()][0] {
                let key = part.post.states[at.index()]
                    .certificate_state
                    .as_ref()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                candidate
                    .reserve(key.as_bytes().len() + std::mem::size_of::<ProbabilityProductKey>())?;
                outer.certificate.predicate_states.push(key.clone());
            }
        }
        for (root, value) in &part.roots {
            outer.certificate.values.push(document::value_row(
                &part.source.product,
                *root,
                value,
                candidate,
                exec,
            )?);
        }
    }
    sort(&mut outer.certificate.predicate_states, |key| key, exec)?;
    sort(&mut outer.certificate.values, |row| &row.state, exec)?;
    if parts.iter().all(|part| part.roots.is_empty()) {
        outer.conditional = Some(ProbabilityConditional::Vacuous);
        return Ok(Prepared::Candidate(parts, Box::new(outer)));
    }
    let mut borrowed = scalar_buffer(parts.len(), candidate)?;
    for part in &parts {
        borrowed.push((
            &part.post,
            part.solution.as_ref().expect("solved original source"),
        ));
    }
    let numerator = document::document(
        subject(),
        &borrowed,
        fairness,
        candidate,
        exec,
        |part, state, choice, candidate, _eval| {
            action(
                system,
                &parts[part].source,
                self::state(
                    &parts[part].source.product,
                    parts[part].original[state.index()],
                )?,
                choice,
                candidate,
                exec,
            )
        },
    )?;
    let mut denominator = denominator_document.ok_or(ProbabilityDocumentError::Malformed)?;
    sort(&mut denominator.targets, |key| key, exec)?;
    sort(&mut denominator.values, |row| &row.state, exec)?;
    sort(&mut denominator.ranking, |(key, _)| key, exec)?;
    outer.conditional = Some(ProbabilityConditional::Ratio {
        numerator: write_general_long_run_probability_certificate(
            &numerator,
            document_limits,
            exec.cancel(),
        )?,
        denominator: fsl_replay::write_general_activation_probability_certificate(
            &denominator,
            document_limits,
            exec.cancel(),
        )?,
    });
    Ok(Prepared::Candidate(parts, Box::new(outer)))
}
