// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a published claim answers beyond its provider record (FR-400): the
//! forms, requirement record, locations and member paths that read the
//! provider's [`CheckedProbabilisticClaim`] and its
//! [`ClaimFacts`](crate::check::source_facts::ClaimFacts).

use std::collections::BTreeMap;

use filament_checked::model::capability::Capability;
use filament_checked::model::probabilistic::{
    CheckedPredicate, CheckedProbabilisticClaim, Event, ProbForm, ProbScheduler,
};
use filament_exact::NodeKey;
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::bound::DomainKind;

use super::claim::ClaimMemberPath;
use super::model::{site_location, Site};
use super::node_key::Statement;
use crate::check::source_facts::{form_predicates, ClaimFacts};
use crate::family::{ClaimEvidence, ClaimExtent, Requirements};

/// Whether the claim's form is one only exact evidence decides: an unbounded
/// reachability or expected-reward form.
pub fn claim_exact_only_form(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(
        claim.form(),
        ProbForm::Reach { .. } | ProbForm::ExpectedReward { .. } | ProbForm::MeanTime { .. }
    )
}

/// Whether only exact evidence decides the claim (ADR-028 XF-7): an
/// unbounded reachability or expected-reward form, a claim `under every
/// scheduler`, or a claim that states no confidence parameters (ADR-024
/// PF-10). Statistical evidence for such a claim is refused at negotiation.
pub fn claim_exact_only(claim: &CheckedProbabilisticClaim) -> bool {
    claim_exact_only_form(claim)
        || *claim.scheduler() == ProbScheduler::Every
        || claim.confidence().is_none()
}

/// Whether the claim consumes the shared bounded measure/fraction control.
pub fn claim_bounded_measure(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(
        claim.form(),
        ProbForm::Quantile { .. }
            | ProbForm::MeanOfFraction { .. }
            | ProbForm::Probability {
                event: Event::Compare { .. },
                ..
            }
    )
}

/// Whether a state predicate of the claim reads a clock (FSpec FR-420
/// "Windows on an idle tail"), which only the sampled route reads.
pub fn claim_reads_clock(claim: &CheckedProbabilisticClaim) -> bool {
    form_predicates(claim.form())
        .into_iter()
        .any(CheckedPredicate::reads_clock)
}

/// The claim's requirement record content (FR-195 "Requirement record"):
/// `probabilistic-satisfaction` over an unbounded extent whose one domain
/// names the claim's node, as FR-165 names a state-graph claim's, with the
/// evidence kind S3 records: `exact` when [`claim_exact_only`], `statistical`
/// otherwise. The evidence kind enters neither the normal form nor the
/// obligation identity.
pub fn probabilistic_claim_requirements(
    claim: &CheckedProbabilisticClaim,
    node: NodeKey,
) -> Requirements {
    let domains = BTreeMap::from([(
        DomainKey::Node {
            node,
            path: Vec::new(),
        },
        DomainKind::InfiniteTrace,
    )]);
    let evidence = if claim_exact_only(claim) {
        ClaimEvidence::Exact
    } else {
        ClaimEvidence::Statistical
    };
    Requirements::new(
        Capability::ProbabilisticSatisfaction,
        ClaimExtent::from_domains(domains),
    )
    .with_evidence(evidence)
}

/// The location of the whole claim declaration: its `claim` occurrence's site.
pub fn claim_declaration_location(facts: &ClaimFacts) -> Location {
    site_location(facts.declared(), Site::Declaration)
}

/// The location of the probabilistic declaration at `declared` (a random
/// parameter, workload, delay or reward): its `declaration` occurrence's site.
pub fn probabilistic_declaration_location(declared: usize) -> Location {
    site_location(declared, Site::Declaration)
}

/// The location of the claim's `over` binding.
pub fn claim_over_location(facts: &ClaimFacts) -> Location {
    site_location(facts.declared(), Site::Over)
}

/// The whole application of the interval-bearing operator at arena `node` of
/// the claim's temporal event.
pub fn claim_application_location(facts: &ClaimFacts, node: usize) -> Location {
    site_location(facts.declared(), Site::Application(node))
}

/// The written interval of the operator at arena `node`.
pub fn claim_interval_location(facts: &ClaimFacts, node: usize) -> Location {
    site_location(facts.declared(), Site::Interval(node))
}

/// The member path of a timed form this claim's exact product does not
/// admit, other than an event formula: `[form]`, or the `measure` the form
/// holds (`[form, measure]`, `[form, event, measure]`). `None` for a claim
/// with no identity.
#[must_use]
pub fn timed_form_member_path(claim: &CheckedProbabilisticClaim) -> Option<ClaimMemberPath> {
    claim.occurrence()?;
    let body = match claim.form() {
        ProbForm::Probability {
            event: Event::Compare { .. },
            ..
        } => vec!["form", "event", "measure"],
        ProbForm::Probability {
            event: Event::Formula { .. },
            ..
        } => vec!["form", "event", "formula"],
        ProbForm::Quantile { .. } | ProbForm::MeanOfFraction { .. } => {
            vec!["form", "measure"]
        }
        ProbForm::LongRunFraction { .. }
        | ProbForm::Reach { .. }
        | ProbForm::ExpectedReward { .. }
        | ProbForm::MeanTime { .. } => vec!["form"],
    };
    Some(ClaimMemberPath {
        body,
        formulas: Vec::new(),
    })
}

/// The member path of the event formula node reached from the root by
/// `chain`, the `FormulaNodeId` indices outermost first (the root's own
/// index first). `None` for a claim with no identity, no lowered formula or
/// an index the formula does not hold.
#[must_use]
pub fn formula_member_path(
    claim: &CheckedProbabilisticClaim,
    facts: &ClaimFacts,
    chain: &[usize],
) -> Option<ClaimMemberPath> {
    claim.occurrence()?;
    let Statement::Aggregate(members) = facts.statement()? else {
        return None;
    };
    let member = |members: &'_ [(&'static str, Statement)], name: &str| {
        members
            .iter()
            .find(|(held, _)| *held == name)
            .map(|(_, v)| v.clone())
    };
    let form = member(members, "form")?;
    let Statement::Aggregate(form) = &form else {
        return None;
    };
    let event = member(form, "event")?;
    let Statement::Aggregate(event) = &event else {
        return None;
    };
    let formula = member(event, "formula")?;
    let Statement::Formula { nodes, .. } = &formula else {
        return None;
    };
    let formulas = chain
        .iter()
        .map(|index| nodes.get(*index).cloned())
        .collect::<Option<Vec<_>>>()?;
    Some(ClaimMemberPath {
        body: vec!["form", "event", "formula"],
        formulas,
    })
}
