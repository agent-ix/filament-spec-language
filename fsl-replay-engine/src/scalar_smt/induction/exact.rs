// SPDX-License-Identifier: AGPL-3.0-or-later
//! Guarded exact finite-domain formulas for authored induction.

use super::{Encoder, Encoding, RankRelation, Term};

#[derive(Clone)]
pub(super) struct Role {
    pub(super) defined: Term,
    pub(super) value: Term,
}

impl Role {
    pub(super) fn total(value: Term) -> Self {
        Self {
            defined: Term::truth(true),
            value,
        }
    }

    fn copy(&self, encoder: &mut Encoder<'_, '_>) -> Encoding<Self> {
        encoder.admit_copies([&self.defined, &self.value])?;
        Ok(self.clone())
    }

    fn holds(self) -> Term {
        Term::all([self.defined, self.value])
    }

    fn false_value(self) -> Term {
        Term::all([self.defined, !self.value])
    }

    fn failure(self, encoder: &mut Encoder<'_, '_>) -> Encoding<Term> {
        let undefined = !self.copy(encoder)?.defined;
        Ok(Term::any([undefined, self.false_value()]))
    }
}

pub(super) struct Unary {
    pub(super) domain: Term,
    pub(super) predecessor_domain: Term,
    pub(super) base: Role,
    pub(super) property: Role,
    pub(super) coverage: Role,
    pub(super) rank: Role,
}

pub(super) struct Binary {
    pub(super) predecessor_domain: Term,
    pub(super) next_domain: Term,
    pub(super) edge: Role,
    pub(super) predecessor_property: Role,
    pub(super) next_property: Role,
    pub(super) predecessor_rank: Role,
    pub(super) next_rank: Role,
}

pub(super) fn formulae(
    unary: Unary,
    binary: Binary,
    encoder: &mut Encoder<'_, '_>,
) -> Encoding<[Term; 4]> {
    let Unary {
        domain,
        predecessor_domain,
        base,
        property,
        coverage,
        rank,
    } = unary;
    encoder.admit_copies([&domain, &predecessor_domain])?;
    let base_witness = Term::all([
        domain.clone(),
        base.copy(encoder)?.holds(),
        property.copy(encoder)?.false_value(),
    ]);
    let failing_base = Term::any([
        !base.copy(encoder)?.defined,
        Term::all([base.copy(encoder)?.holds(), property.failure(encoder)?]),
    ]);
    let missing_predecessor = Term::all([
        base.false_value(),
        Term::any([
            !predecessor_domain.clone(),
            Term::all([predecessor_domain, coverage.failure(encoder)?]),
        ]),
    ]);
    encoder.admit_copies([&rank.defined])?;
    let floor_cases = encoder.rank_cases(
        rank.value,
        Term::Int(super::IntLiteral::zero()),
        RankRelation::Strict,
    )?;
    let bad_floor = Term::any([
        !rank.defined.clone(),
        Term::all([rank.defined, Term::any(floor_cases)]),
    ]);
    let base_query = Term::all([
        domain,
        Term::any([failing_base, missing_predecessor, bad_floor]),
    ]);

    let Binary {
        predecessor_domain,
        next_domain,
        edge,
        predecessor_property,
        next_property,
        predecessor_rank,
        next_rank,
    } = binary;
    encoder.admit_copies([&predecessor_domain, &next_domain])?;
    let predecessor = predecessor_rank.copy(encoder)?;
    let next = next_rank.copy(encoder)?;
    let decreases =
        Term::any(encoder.rank_cases(predecessor.value, next.value, RankRelation::Strict)?);
    let step_witness = Term::all([
        predecessor_domain.clone(),
        next_domain.clone(),
        edge.copy(encoder)?.holds(),
        predecessor_property.copy(encoder)?.holds(),
        next_property.copy(encoder)?.false_value(),
        predecessor.defined,
        next.defined,
        decreases,
    ]);
    let failing_step = Term::any([
        !edge.copy(encoder)?.defined,
        Term::all([
            edge.copy(encoder)?.holds(),
            Term::any([
                !predecessor_property.copy(encoder)?.defined,
                Term::all([
                    predecessor_property.holds(),
                    next_property.failure(encoder)?,
                ]),
            ]),
        ]),
    ]);
    encoder.admit_copies([&predecessor_rank.defined, &next_rank.defined])?;
    let nondecrease = Term::any(encoder.rank_cases(
        predecessor_rank.value,
        next_rank.value,
        RankRelation::Nondecreasing,
    )?);
    let bad_descent = Term::all([
        edge.holds(),
        Term::any([
            !predecessor_rank.defined.clone(),
            Term::all([
                predecessor_rank.defined,
                Term::any([
                    !next_rank.defined.clone(),
                    Term::all([next_rank.defined, nondecrease]),
                ]),
            ]),
        ]),
    ]);
    let step_query = Term::all([
        predecessor_domain,
        next_domain,
        Term::any([failing_step, bad_descent]),
    ]);

    Ok([base_query, step_query, base_witness, step_witness])
}
