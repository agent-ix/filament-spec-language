// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked probabilistic claims (FR-400, FR-186).
//!
//! The provider's `CheckedProbabilisticClaim` carries what an evaluator
//! reads. What the checker and the lowering also know is kept here, one
//! [`ClaimFacts`] per claim at the claim's index in
//! `CheckedProbabilisticModel::claims`. A claim's state predicates are
//! reached in the order of `form_predicates`: the `holds` conditions of a
//! formula by atom index, then the predicates of a measure, fraction, target
//! or `until`, each in its written order. [`ClaimFacts::predicate`] gives the
//! facts of the predicate at that position; a clock-reading predicate keeps
//! the facts of its parts and of their data predicates inside its own
//! [`ClaimPredicateFacts`].

use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::{
    BoundedMeasure, CheckedPredicate, CheckedProbabilisticClaim, Event, ProbForm, ReachTarget,
};
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::Span;

use crate::check::source_facts::TimedSite;
use crate::check::ClaimNormalForm;
use crate::check::Statement;

/// The FSL-only facts of one clock part of a predicate.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ClockPartFacts {
    pub(crate) sites: Vec<TimedSite>,
    pub(crate) data: Option<Box<ClaimPredicateFacts>>,
}

impl ClockPartFacts {
    /// The site of each clock constraint of the part, beside
    /// `ClaimClockPart::clocks`.
    pub fn sites(&self) -> &[TimedSite] {
        &self.sites
    }

    /// The facts of the part's data predicate.
    pub fn data(&self) -> Option<&ClaimPredicateFacts> {
        self.data.as_deref()
    }
}

/// The FSL-only facts of one claim predicate.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ClaimPredicateFacts {
    pub(crate) slot_names: Vec<String>,
    pub(crate) normal_form: Option<Vec<u8>>,
    pub(crate) parts: Vec<ClockPartFacts>,
}

impl ClaimPredicateFacts {
    /// The name each evaluation slot was bound under.
    pub fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// The predicate's normal form (FR-174); `None` for an admitted package
    /// predicate.
    pub fn normal_form(&self) -> Option<&[u8]> {
        self.normal_form.as_deref()
    }

    /// The facts of the predicate's clock parts, beside
    /// `CheckedPredicate::clock_parts`.
    pub fn parts(&self) -> &[ClockPartFacts] {
        &self.parts
    }
}

/// The FSL-only facts of one probabilistic claim.
#[derive(Clone, Debug)]
pub struct ClaimFacts {
    pub(crate) span: Span,
    pub(crate) profile: Option<DefinitionRef>,
    pub(crate) fairness_declaring: Vec<Option<DeclarationKey>>,
    pub(crate) normal_form: Option<ClaimNormalForm>,
    pub(crate) declared: usize,
    pub(crate) content: Option<fsl_forms::SignificantContent>,
    pub(crate) occurrence: Option<OccurrenceKey>,
    pub(crate) time_unit: Option<NodeKey>,
    pub(crate) statement: Option<Statement>,
    pub(crate) guard_slot_names: Vec<String>,
    pub(crate) guard_normal_form: Option<Vec<u8>>,
    pub(crate) predicates: Vec<ClaimPredicateFacts>,
    pub(crate) formula_normal_forms: Vec<Option<Vec<u8>>>,
    pub(crate) elapsed_spans: Vec<Span>,
}

impl ClaimFacts {
    /// The span of the claim declaration.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// The authored temporal profile selection of the claim.
    pub fn profile(&self) -> Option<&DefinitionRef> {
        self.profile.as_ref()
    }

    /// The declaration key of the operation each fairness constraint names,
    /// beside `CheckedProbabilisticClaim::fairness`.
    pub(crate) fn fairness_declaring(&self) -> &[Option<DeclarationKey>] {
        &self.fairness_declaring
    }

    /// The claim's normal form (FR-174); `None` for an admitted package claim.
    pub fn normal_form(&self) -> Option<&ClaimNormalForm> {
        self.normal_form.as_ref()
    }

    /// The claim's declaration index, the site of its locations.
    pub(crate) const fn declared(&self) -> usize {
        self.declared
    }

    /// The claim's significant content, when checked from source.
    pub fn content(&self) -> Option<&fsl_forms::SignificantContent> {
        self.content.as_ref()
    }

    /// The claim's `claim` occurrence, once assembled.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    /// The node of the subject model's time unit.
    pub fn time_unit(&self) -> Option<&NodeKey> {
        self.time_unit.as_ref()
    }

    /// What the claim states once lowered.
    pub fn statement(&self) -> Option<&Statement> {
        self.statement.as_ref()
    }

    /// The names the `on each` guard's slots were bound under.
    pub fn guard_slot_names(&self) -> &[String] {
        &self.guard_slot_names
    }

    /// The `on each` guard's normal form.
    pub fn guard_normal_form(&self) -> Option<&[u8]> {
        self.guard_normal_form.as_deref()
    }

    /// The facts of the predicate at `position` of `form_predicates`.
    pub(crate) fn predicate(&self, position: usize) -> Option<&ClaimPredicateFacts> {
        self.predicates.get(position)
    }

    /// The normal form of the temporal formula of the claim's event.
    pub fn formula_normal_form(&self) -> Option<&[u8]> {
        self.formula_normal_forms.first().and_then(Option::as_deref)
    }

    /// The span of the `elapsed` measure at `position` of the claim's
    /// measures, in written order.
    pub fn elapsed_span(&self, position: usize) -> Option<Span> {
        self.elapsed_spans.get(position).copied()
    }
}

/// The FSL-only facts of the checked probabilistic model: one entry per
/// claim, in `CheckedProbabilisticModel::claims` order.
#[derive(Clone, Debug, Default)]
pub struct ProbabilisticModelFacts {
    pub(crate) claims: Vec<ClaimFacts>,
}

impl ProbabilisticModelFacts {
    /// The facts of the claim at `index` of `CheckedProbabilisticModel::claims`.
    pub fn claim(&self, index: usize) -> Option<&ClaimFacts> {
        self.claims.get(index)
    }

    /// The facts of every claim.
    pub fn claims(&self) -> &[ClaimFacts] {
        &self.claims
    }
}

/// The state predicates of a bounded measure, in written order.
fn measure_predicates(measure: &BoundedMeasure) -> Vec<&CheckedPredicate> {
    match measure {
        BoundedMeasure::Accumulate { from, until, .. }
        | BoundedMeasure::Steps { from, until, .. }
        | BoundedMeasure::Elapsed { from, until, .. } => vec![from, until],
        BoundedMeasure::Fraction(fraction) => vec![fraction.predicate()],
    }
}

/// The state predicates of `form`, in the order [`ClaimFacts::predicate`]
/// numbers them.
pub(crate) fn form_predicates(form: &ProbForm) -> Vec<&CheckedPredicate> {
    match form {
        ProbForm::Probability {
            event: Event::Formula { formula, .. },
            ..
        } => formula.conditions().values().collect(),
        ProbForm::Probability {
            event: Event::Compare { measure, .. },
            ..
        }
        | ProbForm::Quantile { measure, .. } => measure_predicates(measure),
        ProbForm::MeanOfFraction { fraction, .. } => vec![fraction.predicate()],
        ProbForm::LongRunFraction { predicate, .. } => vec![predicate],
        ProbForm::Reach { target, .. } => match target {
            ReachTarget::Eventually(predicate) | ReachTarget::Always(predicate) => {
                vec![predicate]
            }
            ReachTarget::Until(left, right) => vec![left, right],
        },
        ProbForm::ExpectedReward { until, .. } | ProbForm::MeanTime { until, .. } => {
            vec![until]
        }
    }
}

/// The state predicates of `claim`, with each one's facts from `facts`.
pub fn claim_predicates<'a>(
    claim: &'a CheckedProbabilisticClaim,
    facts: &'a ClaimFacts,
) -> Vec<(&'a CheckedPredicate, Option<&'a ClaimPredicateFacts>)> {
    form_predicates(claim.form())
        .into_iter()
        .enumerate()
        .map(|(position, predicate)| (predicate, facts.predicate(position)))
        .collect()
}
