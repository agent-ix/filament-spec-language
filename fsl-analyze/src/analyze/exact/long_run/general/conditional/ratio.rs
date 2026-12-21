// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conditional chain roles retain the whole original activation history.

use super::*;
use fsl_replay::{
    ProbabilityCertificateDocument, ProbabilityObjective, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute,
};
use fsl_engine_probabilistic::exact_probabilistic::item::Stopped;

#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
#[implements("FR-204-AC-45")]
fn denominator(
    part: &mut ConditionalPart,
    identity: fsl_package_base::ObligationIdentity,
    timed: &TimedSystem<'_, '_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    candidate: &mut CandidateBudget<'_>,
    exec: &ItemExec<'_>,
) -> Result<ProbabilityCertificateDocument, Failure> {
    let count = part.post.states.len();
    let mut context = exec.ctx_mut();
    candidate.reserve(
        &mut context,
        count.saturating_mul(std::mem::size_of::<Option<Rational>>()),
    )?;
    let mut terminal = std::iter::repeat_with(|| None).take(count).collect::<Vec<_>>();
    let mut committed = filled_mask(count, false, candidate, &mut context)?;
    let mut targets = Vec::new();
    for (at, original) in part.original.iter().copied().enumerate() {
        candidate.poll(&mut context)?;
        let active = part.source.active(state(&part.source.product, original)?);
        if active || !part.can_activate[original] {
            terminal[at] = Some(match if active { exec.one() } else { exec.zero() } {
                Ok(value) => value,
                Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                    return Err(Failure::Numerical(UnboundedError::Stopped(
                        Stopped(record),
                    )))
                }
                Err(crate::exact_probabilistic::Fail::Kernel(_)) => {
                    return Err(Failure::Unavailable)
                }
            });
            committed[at] = true;
        }
        if active {
            let key = part.post.states[at]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            candidate.reserve(
                &mut context,
                key.as_bytes().len() + std::mem::size_of::<ProbabilityProductKey>(),
            )?;
            targets.push(key.clone());
        }
    }
    drop(context);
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
    let solved = match solved {
        Ok(solved) => solved,
        Err(error) => {
            part.post.decided = decided;
            return Err(error.into());
        }
    };
    let ranks = crate::analyze::exact::candidate::ranks_where(
        &part.post,
        &solved.policy,
        &committed,
        |state| part.can_activate[part.original[state.index()]],
        candidate,
        &mut exec.ctx_mut(),
    );
    part.post.decided = decided;
    let ranks = ranks?;
    candidate.reserve(
        &mut exec.ctx_mut(),
        count.saturating_mul(
            std::mem::size_of::<ExactProbabilityValue>()
                + std::mem::size_of::<(ProbabilityProductKey, u64)>(),
        ),
    )?;
    let mut values = Vec::with_capacity(count);
    let mut ranking = Vec::with_capacity(count);
    for at in part.post.ids() {
        candidate.poll(&mut exec.ctx_mut())?;
        let ExtRational::Finite(value) = &solved.values[at.index()] else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        let row = document::value_row(&part.post, at, value, candidate, exec)?;
        candidate.reserve(
            &mut exec.ctx_mut(),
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
    sort(&mut targets, |key| key, exec.cancel())?;
    sort(&mut values, |row| &row.state, exec.cancel())?;
    sort(&mut ranking, |(key, _)| key, exec.cancel())?;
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
pub(super) fn prepare(
    originals: Vec<(kernel::Source, Option<ObjectReference>, ObjectReference)>,
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    candidate: &mut CandidateBudget<'_>,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> Result<(Vec<ConditionalPart>, GeneralLongRunDocument), Failure> {
    let identity = crate::engine_kernel::claim_identity::claim_identity(claim)
        .map_err(|_| ProbabilityDocumentError::IdentityMismatch)?;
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
    let mut parts = Vec::new();
    let mut denominator_document: Option<ProbabilityCertificateDocument> = None;
    for (mut source, reference, activation) in originals {
        let solution = super::super::solve::original(
            &mut source,
            timed,
            claim,
            grid,
            limits,
            document_limits,
            candidate,
            exec,
            objective,
            accounting,
        )?;
        let active = phase_mask(&source, candidate, &mut exec.ctx_mut())?;
        let can_activate = predecessors(&source.product, active, candidate, &mut exec.ctx_mut())?;
        if source.residual_choice {
            return Err(Failure::Unavailable);
        }
        let all = filled_mask(source.product.states.len(), true, candidate, &mut exec.ctx_mut())?;
        let (post, original, mapped) = project(&source.product, &all, candidate, &mut exec.ctx_mut())?;
        candidate.reserve(&mut exec.ctx_mut(), std::mem::size_of::<ConditionalPart>())?;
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
        let mut exact = denominator(
            &mut part,
            identity.clone(),
            timed,
            grid,
            limits,
            candidate,
            exec,
        )?;
        for (_, _, root) in &part.source.product.initial {
            let original = part.mapped[root.index()].ok_or(ProbabilityDocumentError::Malformed)?;
            let key = part.post.states[original]
                .certificate_state
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let probability = exact
                .values
                .iter()
                .find(|row| &row.state == key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if probability.value.is_zero() {
                continue;
            }
            let ExtRational::Finite(numerator) = &part
                .solution
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .values[original]
            else {
                return Err(ProbabilityDocumentError::Malformed.into());
            };
            let operation =
                filament_exact::RationalArithmetic::Divide(numerator, &probability.value);
            let quotient = match filament_exact::evaluate_rational_arithmetic(
                operation,
                None,
                exec.bounds(),
                exec.storage(),
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Stopped(stop) => {
                    return Err(match exec.fail(stop) {
                        crate::exact_probabilistic::Fail::Stopped(record) => {
                            ProbabilityDocumentError::Stopped(record)
                        }
                        crate::exact_probabilistic::Fail::Kernel(_) => {
                            ProbabilityDocumentError::Malformed
                        }
                    }
                    .into());
                }
            };
            if quotient.max_part_bits() > limits.max_rational_bits {
                return Err(UnboundedError::MaxRationalBits.into());
            }
            candidate.reserve(
                &mut exec.ctx_mut(),
                std::mem::size_of::<(ProbStateId, Rational)>()
                    + crate::analyze::exact::candidate::rational_bytes(&quotient),
            )?;
            part.roots.push((*root, quotient));
        }
        if let Some(merged) = &mut denominator_document {
            merged.targets.append(&mut exact.targets);
            merged.values.append(&mut exact.values);
            merged.ranking.append(&mut exact.ranking);
        } else {
            denominator_document = Some(exact);
        }
        parts.push(part);
    }
    let fairness = fairness_records::fair_records(
        system,
        claim,
        document_limits,
        exec.cancel(),
        &*exec.ctx(),
        &mut candidate.retained,
    )?;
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
                candidate.reserve(
                    &mut exec.ctx_mut(),
                    key.as_bytes().len() + std::mem::size_of::<ProbabilityProductKey>(),
                )?;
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
    sort(&mut outer.certificate.predicate_states, |key| key, exec.cancel())?;
    sort(&mut outer.certificate.values, |row| &row.state, exec.cancel())?;
    if parts.iter().all(|part| part.roots.is_empty()) {
        outer.conditional = Some(ProbabilityConditional::Vacuous);
        return Ok((parts, outer));
    }
    let mut borrowed = scalar_buffer(parts.len(), candidate, &mut exec.ctx_mut())?;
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
        |part, state, choice, candidate, exec| {
            action(
                system,
                &parts[part].source,
                self::state(
                    &parts[part].source.product,
                    parts[part].original[state.index()],
                )?,
                choice,
                candidate,
                &mut exec.ctx_mut(),
            )
        },
    )?;
    let mut denominator = denominator_document.ok_or(ProbabilityDocumentError::Malformed)?;
    sort(&mut denominator.targets, |key| key, exec.cancel())?;
    sort(&mut denominator.values, |row| &row.state, exec.cancel())?;
    sort(&mut denominator.ranking, |(key, _)| key, exec.cancel())?;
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
    Ok((parts, outer))
}
