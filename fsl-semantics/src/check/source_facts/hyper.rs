// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked hyper clauses and step relations (FR-400,
//! FR-172, FR-180).
//!
//! The provider's `CheckedHyperClause` and `CheckedModelRelation` carry no
//! source span, no source expression, no model population list and no
//! operator table. Each record's facts are kept here, by its position in the
//! unit's declaration-ordered list: the entry at `i` of the graph's facts
//! belongs to the record at `i` of `SourceCheckedGraph::hyper_clauses` (or
//! `step_relations`). An object parameter's populations are keyed by the
//! parameter's index, a `holds` atom's span by its arena index and a `match`
//! conjunct's facts by its index in its part.

use std::collections::BTreeMap;
use std::sync::Arc;

use fsl_foundation::bound::DomainKind;
use fsl_forms::{ExprId, Expression, ExpressionSpans};
use fsl_foundation::Span;

use crate::check::hyper_clause::MatchPart;
use crate::check::temporal_clause::CheckedOperator;
use filament_checked::model::population::PopulationDomain;

/// The source facts of one top-level conjunct of a `match` block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MatchConjunctFacts {
    pub(crate) root: ExprId,
    pub(crate) span: Span,
}

impl MatchConjunctFacts {
    /// The conjunct's root node in [`HyperClauseFacts::match_expression`].
    pub fn root(&self) -> ExprId {
        self.root
    }

    /// The conjunct's span.
    pub fn span(&self) -> Span {
        self.span
    }
}

/// What the checker knows of one hyper clause over `behaviours` beside the
/// provider's record.
#[derive(Clone, Debug)]
pub struct HyperClauseFacts {
    pub(crate) span: Span,
    pub(crate) subject_models: Option<BTreeMap<String, Arc<str>>>,
    pub(crate) populations: Vec<Vec<PopulationDomain>>,
    pub(crate) match_expression: Option<Expression>,
    pub(crate) universal: Vec<MatchConjunctFacts>,
    pub(crate) existential: Vec<MatchConjunctFacts>,
    pub(crate) operators: Vec<CheckedOperator>,
    pub(crate) atom_spans: BTreeMap<usize, Span>,
    pub(crate) fairness_spans: Vec<Vec<Span>>,
}

impl HyperClauseFacts {
    /// The span of the clause's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Authenticated model identities of a package form's subject aliases.
    /// Source clauses retain no package mapping and resolve through their
    /// graph.
    pub fn package_subject_models(&self) -> Option<&BTreeMap<String, Arc<str>>> {
        self.subject_models.as_ref()
    }

    /// Every population of the model of object parameter `parameter`'s alias
    /// that overlaps its type, in declaration-key order; empty when none does.
    pub fn parameter_populations(&self, parameter: usize) -> &[PopulationDomain] {
        self.populations.get(parameter).map_or(&[], Vec::as_slice)
    }

    /// Replace the populations of every object parameter, as a package
    /// rebuild binds them from the admitted model.
    pub fn bind_populations(&mut self, populations: Vec<Vec<PopulationDomain>>) {
        self.populations = populations;
    }

    /// The `match` block's expression; `None` when there is no block.
    pub fn match_expression(&self) -> Option<&Expression> {
        self.match_expression.as_ref()
    }

    /// The `match` conjuncts that read universal variables only (`mu_U`).
    pub fn mu_universal(&self) -> &[MatchConjunctFacts] {
        &self.universal
    }

    /// The `match` conjuncts that read an existential variable (`mu_E`).
    pub fn mu_existential(&self) -> &[MatchConjunctFacts] {
        &self.existential
    }

    /// Both parts' `match` conjuncts in source order, as `(part, index in
    /// that part)`, ordered by span start (FR-488 "Inputs"). The package
    /// keeps no part or index, so the split between `mu_U` and `mu_E` is
    /// recomputed from the checked clause.
    pub fn conjuncts(&self) -> Vec<(MatchPart, usize)> {
        let mut ordered: Vec<(usize, MatchPart, usize)> = self
            .universal
            .iter()
            .enumerate()
            .map(|(index, conjunct)| (conjunct.span.start, MatchPart::Universal, index))
            .chain(
                self.existential
                    .iter()
                    .enumerate()
                    .map(|(index, conjunct)| (conjunct.span.start, MatchPart::Existential, index)),
            )
            .collect();
        ordered.sort_by_key(|(start, _, _)| *start);
        ordered
            .into_iter()
            .map(|(_, part, index)| (part, index))
            .collect()
    }

    /// Every operator node of the body, connectives included, in arena order.
    pub fn operators(&self) -> &[CheckedOperator] {
        &self.operators
    }

    /// The span of the `holds` atom at arena index `index`: its own from the
    /// source form, the claim's declaration region from a package.
    pub fn atom_span(&self, index: usize) -> Option<Span> {
        self.atom_spans.get(&index).copied()
    }

    /// The span of each quantifier's written fairness constraints, one per
    /// member of its fairness set.
    pub(crate) fn fairness_spans(&self) -> &[Vec<Span>] {
        &self.fairness_spans
    }
}

/// What the checker knows of one step relation beside the provider's record.
#[derive(Clone, Debug)]
pub struct RelationFacts {
    pub(crate) span: Span,
    pub(crate) execution_aliases: Vec<String>,
    pub(crate) body: Expression,
    pub(crate) body_spans: ExpressionSpans,
    pub(crate) code_domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
}

impl RelationFacts {
    /// The span of the relation's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The selected model alias for each execution, in source order.
    pub fn execution_aliases(&self) -> &[String] {
        &self.execution_aliases
    }

    /// The relation's source body.
    pub fn body(&self) -> &Expression {
        &self.body
    }

    /// The source spans of the checked relation body.
    pub(crate) fn body_spans(&self) -> &ExpressionSpans {
        &self.body_spans
    }

    pub(crate) fn code_domains(&self) -> &BTreeMap<(usize, Vec<u32>), DomainKind> {
        &self.code_domains
    }
}
