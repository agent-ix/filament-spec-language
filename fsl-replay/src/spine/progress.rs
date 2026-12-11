// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-502: the progress vocabulary of the spine facade. The ledger itself is
//! the evaluator's; these types are the facade's own spelling of its inputs and
//! outputs (FR-100-AC-8: no public `fsl_replay::spine` item names a `fsl_eval`
//! path), converted at the boundary.

use std::collections::BTreeMap;

use fsl_eval::temporal as eval;
pub(crate) use fsl_eval::temporal::{
    ContradictedDimension, LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction,
};

/// Whether the first position of a progressed trace is the origin of the
/// history or only a cutoff within it (FR-504 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProgressLowerBoundary {
    /// History before the first position is empty.
    AuthoritativeOrigin,
    /// History before the first position exists but was not supplied.
    HistoryCutoff,
}

/// One side of a contradiction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProgressValue {
    /// A watermark.
    Watermark(u64),
    /// A completeness assertion.
    Completeness(ProgressCompleteness),
    /// The decision scope's closure.
    DecisionScope(ProgressClosure),
    /// The surrounding execution's closure.
    SurroundingExecution(ProgressClosure),
    /// A position the retained completeness assertion did not cover.
    Position(ObservedPosition),
}

/// The covered-position set outgrew its capacity (FR-502, FR-255).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgressLimitReached {
    /// The limit's kind, `node count`.
    pub limit: &'static str,
    /// The capacity in this run.
    pub value: u64,
    /// The setting that raises it, `progress.covered_positions`.
    pub setting: &'static str,
}

/// What one binding has retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgressLedgerEntry {
    assertion: ProgressAssertion,
    covered: crate::spine_eval_api::SpineEvalCoveredList,
}

impl ProgressLedgerEntry {
    /// The retained watermark.
    pub fn watermark(&self) -> u64 {
        self.assertion.watermark
    }

    /// The retained completeness assertion.
    pub fn completeness(&self) -> ProgressCompleteness {
        self.assertion.completeness
    }

    /// The retained decision-scope closure.
    pub fn scope(&self) -> ProgressClosure {
        self.assertion.scope
    }

    /// The retained surrounding-execution closure.
    pub fn execution(&self) -> ProgressClosure {
        self.assertion.execution
    }

    /// The identity and stamp of every position an accepted request of this
    /// binding supplied, in identity-then-stamp order.
    pub fn covered(&self) -> impl Iterator<Item = ObservedPosition> + '_ {
        self.covered.iter().cloned().map(Into::into)
    }

    /// The covered positions as the evaluator's shared set (FR-820).
    pub(super) fn covered_list(&self) -> &eval::CoveredList {
        &self.covered
    }

    /// The retained assertion.
    pub(super) fn assertion(&self) -> ProgressAssertion {
        self.assertion
    }
}

/// Progress retained per binding across requests (FR-502).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ProgressLedger {
    entries: BTreeMap<LedgerBinding, ProgressLedgerEntry>,
}

impl ProgressLedger {
    /// An empty ledger.
    pub fn new() -> Self {
        Self::default()
    }

    /// The entry retained under `binding`, where that binding has asserted
    /// any.
    pub fn entry(&self, binding: &LedgerBinding) -> Option<&ProgressLedgerEntry> {
        self.entries.get(binding)
    }

    /// Every binding with an entry, in binding order.
    pub fn bindings(&self) -> impl Iterator<Item = &LedgerBinding> {
        self.entries.keys()
    }

    /// How many bindings have an entry.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether no binding has an entry.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// Why admitting a request's progress returned no ledger.
pub(super) enum Refusal {
    Contradiction(Box<ProgressContradiction>),
    LimitReached(ProgressLimitReached),
}

impl ProgressLedger {
    /// FR-502: the evaluator's ledger admits `assertion` under `binding` over
    /// `positions` against `capacity`; this ledger is handed to it as it is,
    /// each covered set shared, and is updated by its answer.
    pub(super) fn admit(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        positions: &[ObservedPosition],
        capacity: u64,
    ) -> Result<Self, Refusal> {
        let covered = self
            .entries
            .get(binding)
            .map(|entry| entry.covered.clone())
            .unwrap_or_default();
        self.admit_continued(binding, assertion, covered, positions, capacity)
    }

    /// FR-820: [`Self::admit`] for a carried state that admitted the
    /// trace's earlier positions already: `covered` is the retained entry's
    /// set with them added, and only `positions`, the ones after them, are
    /// checked and added (`eval::ProgressLedger::admit_continued`).
    pub(super) fn admit_continued(
        &self,
        binding: &LedgerBinding,
        assertion: ProgressAssertion,
        covered: eval::CoveredList,
        positions: &[ObservedPosition],
        capacity: u64,
    ) -> Result<Self, Refusal> {
        let carried =
            eval::ProgressLedger::from_entries(self.entries.iter().map(|(held, entry)| {
                (
                    held.clone(),
                    eval::LedgerEntry::new(entry.assertion, entry.covered.clone()),
                )
            }));
        carried
            .admit_continued(binding, assertion, covered, &positions, capacity)
            .map(Self::from)
            .map_err(Refusal::from)
    }
}

impl From<eval::ProgressLedger> for ProgressLedger {
    fn from(ledger: eval::ProgressLedger) -> Self {
        let entries = ledger
            .bindings()
            .filter_map(|binding| {
                let entry = ledger.entry(binding)?;
                Some((
                    binding.clone(),
                    ProgressLedgerEntry {
                        assertion: ProgressAssertion {
                            watermark: entry.watermark(),
                            completeness: entry.completeness(),
                            scope: entry.scope(),
                            execution: entry.execution(),
                        },
                        covered: entry.covered_list().clone(),
                    },
                ))
            })
            .collect();
        Self { entries }
    }
}

impl From<eval::LedgerRefusal> for Refusal {
    fn from(refusal: eval::LedgerRefusal) -> Self {
        match refusal {
            eval::LedgerRefusal::Contradiction(contradiction) => {
                Self::Contradiction(Box::new(contradiction.into()))
            }
            eval::LedgerRefusal::LimitReached(reached) => Self::LimitReached(reached.into()),
        }
    }
}

impl From<eval::CoveredPositionsLimitReached> for ProgressLimitReached {
    fn from(reached: eval::CoveredPositionsLimitReached) -> Self {
        Self {
            limit: reached.limit,
            value: reached.value,
            setting: reached.setting,
        }
    }
}

impl ProgressLedgerEntry {
    /// An entry retaining `assertion` and the positions an accepted request
    /// covered (FR-641's ledger file form).
    pub fn new(
        assertion: ProgressAssertion,
        covered: impl IntoIterator<Item = ObservedPosition>,
    ) -> Self {
        Self {
            assertion,
            covered: covered.into_iter().map(Into::into).collect(),
        }
    }
}

impl ProgressLedger {
    /// Every binding with its entry, in binding order.
    pub fn entries(&self) -> impl Iterator<Item = (&LedgerBinding, &ProgressLedgerEntry)> {
        self.entries.iter()
    }

    /// A ledger holding `entries`, one per binding.
    pub fn from_entries(
        entries: impl IntoIterator<Item = (LedgerBinding, ProgressLedgerEntry)>,
    ) -> Self {
        Self {
            entries: entries.into_iter().collect(),
        }
    }
}
