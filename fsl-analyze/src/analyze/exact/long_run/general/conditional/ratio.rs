// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conditional chain roles retain the whole original activation history.

use super::*;
use fsl_replay::{
    ProbabilityCertificateDocument, ProbabilityObjective, TimedProbabilityForm,
    TimedProbabilityObjective, TimedProbabilityRoute,
};

#[implements("FR-196-AC-15", "FR-204-AC-46", "FSpec-FR-725-AC-15")]
fn denominator(
    part: &mut ConditionalPart,
    identity: fsl_package::ObligationIdentity,
    timed: &TimedSystem<'_, '_>,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    candidate: &mut CandidateBudget<'_>,
    cancel: &Cancel,
) -> Result<ProbabilityCertificateDocument, Failure> {
    let count = part.post.states.len();
    candidate.reserve(
        count.saturating_mul(std::mem::size_of::<Option<Rational>>() + std::mem::size_of::<bool>()),
    )?;
    let mut terminal = vec![None; count];
    let mut committed = vec![false; count];
    let mut targets = Vec::new();
    for (at, original) in part.original.iter().copied().enumerate() {
        tick(candidate)?;
        let active = part.source.active(state(&part.source.product, original)?);
        if active || !part.can_activate[original] {
            terminal[at] = Some(Rational::from_integer(filament_exact::Integer::from(
                u64::from(active),
            )));
            committed[at] = true;
        }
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
    // Physical long-run payoff zero is not an activation failure. This view
    // keeps every original edge and absorbs only first activation/no-reach.
    let decided = std::mem::take(&mut part.post.decided);
    let solved = crate::exact_probabilistic::decide_proper_terminal(
        &part.post,
        &terminal,
        UnboundedObjective::Min,
        limits,
        cancel,
        &mut candidate.meter,
        &mut candidate.retained,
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
        tick(candidate)?;
        let ExtRational::Finite(value) = &solved.values[at.index()] else {
            return Err(ProbabilityDocumentError::Malformed.into());
        };
        let row = document::value_row(&part.post, at, value, candidate)?;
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
    sort(&mut targets, |key| key, &mut candidate.meter, cancel)?;
    sort(&mut values, |row| &row.state, &mut candidate.meter, cancel)?;
    sort(&mut ranking, |(key, _)| key, &mut candidate.meter, cancel)?;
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
            unit: timed.source().unit_node.clone(),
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
pub(super) fn prepare(
    originals: Vec<(kernel::Source, Option<ObjectReference>, ObjectReference)>,
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    grid: &kernel::Grid,
    limits: &ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    candidate: &mut CandidateBudget<'_>,
) -> Result<(Vec<ConditionalPart>, GeneralLongRunDocument), Failure> {
    let identity = claim_subject::claim_identity(claim)
        .map_err(|_| ProbabilityDocumentError::IdentityMismatch)?;
    let objective = match &claim.form {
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
            cancel,
            objective,
        )?;
        candidate.reserve(source.product.states.len().saturating_mul(2))?;
        let active = source
            .product
            .ids()
            .map(|state| source.active(state))
            .collect::<Vec<_>>();
        let can_activate = predecessors(&source.product, active, candidate)?;
        if source
            .product
            .decided
            .iter()
            .any(|(state, _)| !source.active(*state) && can_activate[state.index()])
        {
            return Err(Failure::Unavailable);
        }
        let all = vec![true; source.product.states.len()];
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
        let mut exact = denominator(
            &mut part,
            identity.clone(),
            timed,
            grid,
            limits,
            candidate,
            cancel,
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
            let bits = filament_exact::rational_arithmetic_bits(operation)
                .to_u64()
                .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
            candidate.reserve(
                usize::try_from(bits.div_ceil(8))
                    .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
            )?;
            let quotient = match filament_exact::evaluate_rational_arithmetic(
                operation,
                None,
                &mut candidate.meter,
            ) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Incomplete(error) => {
                    return Err(match cancel.tripped() {
                        Some(cause) => ProbabilityDocumentError::Cancelled(cause),
                        None => ProbabilityDocumentError::Accounting(Box::new(error)),
                    }
                    .into());
                }
                filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                    return Err(ProbabilityDocumentError::Malformed.into())
                }
            };
            if quotient.max_part_bits() > limits.max_rational_bits {
                return Err(UnboundedError::MaxRationalBits.into());
            }
            candidate.reserve(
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
        cancel,
        &mut candidate.meter,
        &mut candidate.retained,
    )?;
    let subject = || document::Subject {
        identity: identity.clone(),
        claim,
        unit: timed.source().unit_node.clone(),
        scale: grid.scale,
        residual_choice: false,
    };
    let mut outer =
        document::document(subject(), &[], fairness.clone(), candidate, |_, _, _, _| {
            Err(ProbabilityDocumentError::Malformed)
        })?;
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
            )?);
        }
    }
    sort(
        &mut outer.certificate.predicate_states,
        |key| key,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut outer.certificate.values,
        |row| &row.state,
        &mut candidate.meter,
        cancel,
    )?;
    if parts.iter().all(|part| part.roots.is_empty()) {
        outer.conditional = Some(ProbabilityConditional::Vacuous);
        return Ok((parts, outer));
    }
    candidate.reserve(
        parts
            .len()
            .saturating_mul(std::mem::size_of::<(&ProbProduct, &LongRunResult)>()),
    )?;
    let borrowed = parts
        .iter()
        .map(|part| {
            (
                &part.post,
                part.solution.as_ref().expect("solved original source"),
            )
        })
        .collect::<Vec<_>>();
    let numerator = document::document(
        subject(),
        &borrowed,
        fairness,
        candidate,
        |part, state, choice, candidate| {
            action(
                system,
                &parts[part].source,
                self::state(
                    &parts[part].source.product,
                    parts[part].original[state.index()],
                )?,
                choice,
                candidate,
            )
        },
    )?;
    let mut denominator = denominator_document.ok_or(ProbabilityDocumentError::Malformed)?;
    sort(
        &mut denominator.targets,
        |key| key,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut denominator.values,
        |row| &row.state,
        &mut candidate.meter,
        cancel,
    )?;
    sort(
        &mut denominator.ranking,
        |(key, _)| key,
        &mut candidate.meter,
        cancel,
    )?;
    outer.conditional = Some(ProbabilityConditional::Ratio {
        numerator: write_general_long_run_probability_certificate(
            &numerator,
            document_limits,
            cancel,
        )?,
        denominator: fsl_replay::write_general_activation_probability_certificate(
            &denominator,
            document_limits,
            cancel,
        )?,
    });
    Ok((parts, outer))
}
