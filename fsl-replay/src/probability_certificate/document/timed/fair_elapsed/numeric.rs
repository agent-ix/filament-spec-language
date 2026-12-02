// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cumulative ordinary row, rank and Bellman checks for the bounded U0 graph.

use filament_exact::{Rational, RationalArithmetic};
use ix_trace_rs::implements;

use super::kernel::Source;
use super::product::Product;
use super::proper::{self, Budget};
use super::{outside, zero};
use crate::probability_certificate::document::{
    ProbabilityCertificateDocument, ProbabilityDocumentError as Error,
};
use crate::{
    ProbabilityCertificateLocus, ProbabilityCertificateRejection, ProbabilityCertificateRule,
    ProbabilityProductKey,
};

#[implements("FR-921-AC-37", "FR-921-AC-29", "FR-922-AC-16")]
pub(super) fn check(
    source: &Source,
    product: &Product,
    document: &ProbabilityCertificateDocument,
    maximum: bool,
    budget: &mut Budget<'_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    let count = product.nodes.len();
    budget.work(count.saturating_mul(2))?;
    budget.retain(count.saturating_mul(
        std::mem::size_of::<Option<usize>>().saturating_add(std::mem::size_of::<Option<u64>>()),
    ))?;
    let mut values = vec![None; count];
    let mut ranks = vec![None; count];
    for (index, row) in document.values.iter().enumerate() {
        budget.scalar(&row.value)?;
        let Some(at) = locate(product, &row.state, budget)? else {
            return reject(ProbabilityCertificateRule::Malformed, &row.state, budget);
        };
        if values[at].replace(index).is_some() || budget.compare(&row.value, &zero())?.is_lt() {
            return reject(ProbabilityCertificateRule::Malformed, &row.state, budget);
        }
    }
    for (key, rank) in &document.ranking {
        let Some(at) = locate(product, key, budget)? else {
            return reject(ProbabilityCertificateRule::RankMissing, key, budget);
        };
        if ranks[at].replace(*rank).is_some() {
            return reject(ProbabilityCertificateRule::RankBroken, key, budget);
        }
    }
    let mut targets = 0_usize;
    for (at, node) in product.nodes.iter().enumerate() {
        budget.work(1)?;
        if values[at].is_none() {
            return reject(ProbabilityCertificateRule::Malformed, &node.key, budget);
        }
        if ranks[at].is_none() {
            return reject(ProbabilityCertificateRule::RankMissing, &node.key, budget);
        }
        if source.roots[node.root].goal {
            targets += 1;
            let mut found = 0_usize;
            for target in &document.targets {
                budget.work(
                    node.key
                        .as_bytes()
                        .len()
                        .saturating_add(target.as_bytes().len()),
                )?;
                if target == &node.key {
                    found += 1
                }
            }
            if found != 1 {
                return Err(Error::ObjectiveMismatch);
            }
        }
    }
    if document.targets.len() != targets {
        return Err(Error::ObjectiveMismatch);
    }
    for target in &document.targets {
        let at = locate(product, target, budget)?.ok_or(Error::ObjectiveMismatch)?;
        if !source.roots[product.nodes[at].root].goal {
            return Err(Error::ObjectiveMismatch);
        }
    }
    for (at, node) in product.nodes.iter().enumerate() {
        budget.work(1)?;
        let value = row(document, &values, at)?;
        let rank = ranks[at].ok_or(Error::MalformedMember("ranking"))?;
        if source.roots[node.root].goal {
            if *value != zero() || rank != 0 {
                return reject(ProbabilityCertificateRule::RankBroken, &node.key, budget);
            }
            continue;
        }
        if node.actions.is_empty() || rank == 0 {
            return reject(ProbabilityCertificateRule::RankBroken, &node.key, budget);
        }
        let mut tight = false;
        for action in &node.actions {
            budget.work(1)?;
            budget.scalar(&action.cost)?;
            if budget.compare(&action.cost, &zero())?.is_lt() {
                return Err(outside());
            }
            let mut expected = zero();
            let mut mass = zero();
            let mut descends = false;
            for (target, probability) in &action.successors {
                budget.work(1)?;
                budget.scalar(probability)?;
                if !budget.compare(probability, &zero())?.is_gt() {
                    return Err(outside());
                }
                let next = row(document, &values, *target)?;
                let step = budget.calculate(RationalArithmetic::Add(&action.cost, next))?;
                let weighted =
                    budget.calculate(RationalArithmetic::Multiply(probability, &step))?;
                expected = budget.calculate(RationalArithmetic::Add(&expected, &weighted))?;
                mass = budget.calculate(RationalArithmetic::Add(&mass, probability))?;
                descends |= ranks
                    .get(*target)
                    .copied()
                    .flatten()
                    .is_some_and(|next| next < rank);
            }
            if mass != super::one() {
                return Err(outside());
            }
            if !descends {
                return reject(ProbabilityCertificateRule::RankBroken, &node.key, budget);
            }
            let order = budget.compare(&expected, value)?;
            if (maximum && order.is_gt()) || (!maximum && order.is_lt()) {
                return reject(
                    ProbabilityCertificateRule::InequalityFails,
                    &node.key,
                    budget,
                );
            }
            tight |= order.is_eq();
        }
        if !tight {
            return reject(
                ProbabilityCertificateRule::InequalityFails,
                &node.key,
                budget,
            );
        }
    }
    let mut root_values = Vec::new();
    for root in &product.roots {
        let value = budget.copy(row(document, &values, *root)?)?;
        budget.push(&mut root_values, value)?;
    }
    let Some(proof) = proper::analyze(&source.roots, 0, &root_values, maximum, budget)? else {
        return Err(outside());
    };
    if !proof.attained {
        return Err(outside());
    }
    Ok(None)
}

fn row<'a>(
    document: &'a ProbabilityCertificateDocument,
    values: &[Option<usize>],
    at: usize,
) -> Result<&'a Rational, Error> {
    values
        .get(at)
        .copied()
        .flatten()
        .and_then(|index| document.values.get(index))
        .map(|row| &row.value)
        .ok_or(Error::MalformedMember("values"))
}

fn locate(
    product: &Product,
    key: &ProbabilityProductKey,
    budget: &mut Budget<'_>,
) -> Result<Option<usize>, Error> {
    for (at, node) in product.nodes.iter().enumerate() {
        budget.work(
            node.key
                .as_bytes()
                .len()
                .saturating_add(key.as_bytes().len()),
        )?;
        if &node.key == key {
            return Ok(Some(at));
        }
    }
    Ok(None)
}

fn reject(
    rule: ProbabilityCertificateRule,
    key: &ProbabilityProductKey,
    budget: &mut Budget<'_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    budget.work(key.as_bytes().len())?;
    budget.retain(key.as_bytes().len())?;
    Ok(Some(ProbabilityCertificateRejection {
        rule,
        at: ProbabilityCertificateLocus::ProductState(key.clone()),
    }))
}

#[cfg(test)]
mod tests {
    use super::super::product::{self, tests::with_fixture};
    use super::*;
    use filament_exact::Integer;
    use ix_trace_rs::trace;

    fn document(
        source: &Source,
        product: &Product,
        maximum: bool,
    ) -> ProbabilityCertificateDocument {
        let mut document = crate::probability_certificate::document::tests::document();
        document.targets = product
            .nodes
            .iter()
            .filter(|node| source.roots[node.root].goal)
            .map(|node| node.key.clone())
            .collect();
        document.values = product
            .nodes
            .iter()
            .map(|node| {
                let upper =
                    Rational::from_integer(Integer::from(if maximum { 2_u64 } else { 1_u64 }));
                let value = if source.roots[node.root].goal {
                    zero()
                } else {
                    upper.sub(&node.elapsed).max(zero())
                };
                crate::ExactProbabilityValue {
                    state: node.key.clone(),
                    value,
                }
            })
            .collect();
        // The fixture has six ordered delay primitives and one terminal root.
        // Operations at every enabled region go directly to that terminal.
        assert_eq!(product.nodes.len(), 8);
        document.ranking = product
            .nodes
            .iter()
            .zip([7_u64, 0, 6, 5, 4, 3, 2, 1])
            .map(|(node, rank)| (node.key.clone(), rank))
            .collect();
        document
    }

    #[trace("FR-921-AC-37", "FR-922-AC-15")]
    #[test]
    fn every_primitive_bellman_row_certifies_the_two_hand_valued_extrema() {
        with_fixture(|timed, source, grid, budget| {
            let product = product::reconstruct(timed, source, grid, None, budget).unwrap();
            for maximum in [false, true] {
                let document = document(source, &product, maximum);
                assert!(check(source, &product, &document, maximum, budget)
                    .unwrap()
                    .is_none());
            }
        });
    }

    #[trace("FR-921-AC-37")]
    #[test]
    fn forged_values_and_nonprogressing_ranks_are_rejected() {
        with_fixture(|timed, source, grid, budget| {
            let product = product::reconstruct(timed, source, grid, None, budget).unwrap();
            let mut offered = document(source, &product, false);
            offered.values[0].value = Rational::from_integer(Integer::from(2_u64));
            assert_eq!(
                check(source, &product, &offered, false, budget)
                    .unwrap()
                    .unwrap()
                    .rule,
                ProbabilityCertificateRule::InequalityFails
            );
            let mut offered = document(source, &product, false);
            offered.ranking[0].1 = 0;
            assert_eq!(
                check(source, &product, &offered, false, budget)
                    .unwrap()
                    .unwrap()
                    .rule,
                ProbabilityCertificateRule::RankBroken
            );
        });
    }

    #[trace("FR-921-AC-37", "FR-922-AC-16")]
    #[test]
    fn selected_unattained_side_stays_unbuilt_while_the_opposite_side_is_attained() {
        with_fixture(|timed, source, grid, budget| {
            source.roots[0].actions[0].lower_included = false;
            let product = product::reconstruct(timed, source, grid, None, budget).unwrap();
            super::super::correspondence::check(source, &product, budget).unwrap();
            let minimum = check(
                source,
                &product,
                &document(source, &product, false),
                false,
                budget,
            )
            .err()
            .unwrap();
            assert!(
                matches!(minimum, Error::Build(issue) if matches!(*issue, crate::ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness)))
            );
            assert!(check(
                source,
                &product,
                &document(source, &product, true),
                true,
                budget
            )
            .unwrap()
            .is_none());
        });
    }
}
