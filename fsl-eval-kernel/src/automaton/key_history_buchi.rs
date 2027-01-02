// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural facts for FR-338's mixed-history Büchi alternative.

use super::key::KeyRefusal;
use super::key_buchi::BuchiPhase;
use super::key_state::{normal, sorted_set, Configuration, Obligation, Occurrence, Window};
use crate::Enc;

/// The checked past occurrence and the exact operand claiming a truth.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryAssertionOwner {
    /// Signed checked path to the past operator.
    pub past: Occurrence,
    /// Zero for a unary or left operand, one for a right operand.
    pub operand: u64,
}

impl HistoryAssertionOwner {
    fn enc(&self) -> Enc {
        let mut fields = self.past.enc();
        fields.push(Enc::text(self.operand.to_string()));
        Enc::Array(fields)
    }
}

/// An ordinary normalized obligation or window required by a history claim.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum HistoryDebt {
    /// A signed current or continued proposition.
    Obligation(Obligation),
    /// A future deadline, extent, offsets, or shift.
    Window(Window),
}

impl HistoryDebt {
    pub(super) fn occurrence(&self) -> &Occurrence {
        match self {
            Self::Obligation(fact) => fact.occurrence(),
            Self::Window(fact) => fact.occurrence(),
        }
    }

    fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        match self {
            Self::Obligation(fact) => Ok(fact.enc()),
            Self::Window(fact) => fact.enc(max_bytes),
        }
    }
}

/// One outstanding assertion required by a sampled operand's truth.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryAssertion {
    /// The selected past operand.
    pub owner: HistoryAssertionOwner,
    /// The independent signed obligation.
    pub debt: HistoryDebt,
}

/// Membership in one history assertion's least-fixed-point acceptance set.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryMembership {
    /// The selected past operand.
    pub owner: HistoryAssertionOwner,
    /// The signed future occurrence for this set.
    pub occurrence: Occurrence,
}

/// A reached elementary configuration with explicit history assertions.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryBuchiState {
    /// An absent phase means origin activation.
    pub phase: Option<BuchiPhase>,
    /// The ordinary branch, including its finite past memories.
    pub branch: Configuration,
    /// The retained mixed-past assertions.
    pub assertions: Vec<HistoryAssertion>,
    /// Reached history acceptance memberships.
    pub acceptance: Vec<HistoryMembership>,
}

impl HistoryBuchiState {
    pub(super) fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let phase = match self.phase {
            None => "origin",
            Some(BuchiPhase::Waiting) => "waiting",
            Some(BuchiPhase::Active) => "active",
        };
        let mut facts: Vec<HistoryAssertion> = Vec::new();
        for assertion in &self.assertions {
            if let HistoryDebt::Window(window) = &assertion.debt {
                if facts.iter_mut().any(|fact| {
                    if fact.owner != assertion.owner {
                        return false;
                    }
                    match &mut fact.debt {
                        HistoryDebt::Window(held) => held.merge(window),
                        HistoryDebt::Obligation(_) => false,
                    }
                }) {
                    continue;
                }
            }
            facts.push(assertion.clone());
        }
        let assertions = facts
            .iter()
            .map(|entry| {
                Ok(Enc::Array(vec![
                    entry.owner.enc(),
                    entry.debt.enc(max_bytes)?,
                ]))
            })
            .collect::<Result<_, KeyRefusal>>()?;
        let acceptance = self
            .acceptance
            .iter()
            .map(|entry| Enc::Array(vec![entry.owner.enc(), Enc::Array(entry.occurrence.enc())]))
            .collect();
        let branch = normal(std::slice::from_ref(&self.branch), max_bytes)?
            .into_iter()
            .next()
            .ok_or(KeyRefusal::Members)?;
        Ok(Enc::Array(vec![
            Enc::text("history-buchi/v1"),
            Enc::text(phase),
            branch.enc(max_bytes)?,
            sorted_set(assertions, max_bytes)?,
            sorted_set(acceptance, max_bytes)?,
        ]))
    }
}
