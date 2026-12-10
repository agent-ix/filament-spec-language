// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts of the checked temporal clauses (FR-400, FR-337).
//!
//! The provider's `CheckedTemporalClause` and its formula, claim and window
//! records carry no source spans, no operator table, no clock binding and no
//! fairness order. Each clause's facts are kept here, by the clause's
//! position in the unit's declaration-ordered clause list: the entry at
//! `i` of the graph's facts belongs to the clause at `i` of
//! `SourceCheckedGraph::temporal_clauses`. A formula node's facts are keyed by
//! its arena index in that clause, and a protocol fairness member's span by
//! its index in the clause's `protocol_fairness`.

use std::collections::BTreeMap;

use filament_checked::model::temporal::{FormulaNodeId, ModelTimeBinding};
use filament_exact::NodeKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::Span;

use crate::check::temporal_clause::{CheckedFairnessMember, CheckedOperator, TimeNominalNode};

/// What the checker knows of one temporal clause beside the provider's record.
#[derive(Clone, Debug)]
pub struct TemporalClauseFacts {
    pub(crate) span: Span,
    pub(crate) profile_ref: DefinitionRef,
    pub(crate) operators: Vec<CheckedOperator>,
    pub(crate) formula_spans: Vec<Span>,
    pub(crate) atom_spans: BTreeMap<usize, Span>,
    pub(crate) first_fairness_span: Option<Span>,
    pub(crate) fairness_sources: Vec<usize>,
    pub(crate) fairness_order: Vec<CheckedFairnessMember>,
    pub(crate) protocol_fairness_spans: Vec<Span>,
    pub(crate) time_binding: Option<ModelTimeBinding>,
    pub(crate) role_unit: Option<String>,
    pub(crate) timed: bool,
    pub(crate) punctual: Option<Span>,
    pub(crate) window_nominal_nodes: BTreeMap<usize, Vec<TimeNominalNode>>,
    pub(crate) capture_parameters: Vec<NodeKey>,
}

impl PartialEq for TemporalClauseFacts {
    /// Source positions the package keeps none of (`formula_spans`,
    /// `first_fairness_span`) are no part of a clause's identity: a clause
    /// rebuilt from a package equals its source form.
    fn eq(&self, other: &Self) -> bool {
        let Self {
            span,
            profile_ref,
            operators,
            formula_spans: _,
            atom_spans,
            first_fairness_span: _,
            fairness_sources,
            fairness_order,
            protocol_fairness_spans,
            time_binding,
            role_unit,
            timed,
            punctual,
            window_nominal_nodes,
            capture_parameters,
        } = self;
        *span == other.span
            && *profile_ref == other.profile_ref
            && *operators == other.operators
            && *atom_spans == other.atom_spans
            && *fairness_sources == other.fairness_sources
            && *fairness_order == other.fairness_order
            && *protocol_fairness_spans == other.protocol_fairness_spans
            && *time_binding == other.time_binding
            && *role_unit == other.role_unit
            && *timed == other.timed
            && *punctual == other.punctual
            && *window_nominal_nodes == other.window_nominal_nodes
            && *capture_parameters == other.capture_parameters
    }
}

impl TemporalClauseFacts {
    /// The span of the clause's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The definition reference of the profile the clause was checked under.
    pub(crate) fn profile_ref(&self) -> &DefinitionRef {
        &self.profile_ref
    }

    /// Every operator node of the formula (connectives included), in arena
    /// order, each with its interval when it is a temporal operator.
    pub fn operators(&self) -> &[CheckedOperator] {
        &self.operators
    }

    /// The source span of the formula node `id`, `None` for a clause rebuilt
    /// from a package.
    pub fn formula_span(&self, id: FormulaNodeId) -> Option<Span> {
        self.formula_spans.get(id.index()).copied()
    }

    /// The span of the `holds` or aggregate atom at arena index `index`,
    /// from the source form or the package alike.
    pub fn atom_span(&self, index: usize) -> Option<Span> {
        self.atom_spans.get(&index).copied()
    }

    /// The source span of the first `fair` constraint the clause writes,
    /// `None` when it writes none or was rebuilt from a package.
    pub fn first_fairness_span(&self) -> Option<Span> {
        self.first_fairness_span
    }

    /// The index among written constraints of each operation fairness
    /// member's first occurrence, in operation-set order.
    pub(crate) fn fairness_sources(&self) -> &[usize] {
        &self.fairness_sources
    }

    /// The first-occurrence order shared by operation and protocol targets.
    pub(crate) fn fairness_order(&self) -> &[CheckedFairnessMember] {
        &self.fairness_order
    }

    /// The span of the first occurrence of the name of each protocol
    /// fairness member, beside the provider clause's `protocol_fairness`.
    pub fn protocol_fairness_spans(&self) -> &[Span] {
        &self.protocol_fairness_spans
    }

    /// The clause's `model-time` binding (FR-233), under the timed profile
    /// only.
    pub fn time_binding(&self) -> Option<&ModelTimeBinding> {
        self.time_binding.as_ref()
    }

    /// The clause's binding unit under the timed profile (FR-933): the
    /// `model-time` binding's unit over a model, or the unit of the clock
    /// role's `timed` configuration over a record trace subject.
    pub fn binding_unit(&self) -> Option<&str> {
        self.time_binding
            .as_ref()
            .map(ModelTimeBinding::unit)
            .or(self.role_unit.as_deref())
    }

    /// FR-243: whether the clause's subject is a timed model, of a `dense`
    /// or a `tick` source, under any profile, so its item routes to EN-6.
    pub fn timed(&self) -> bool {
        self.timed
    }

    /// The span of the punctual interval for which the request writer
    /// disposes the clause's item `Unsupported`, `PunctualInterval`
    /// (FR-234 "Punctuality").
    pub fn unsupported_punctual(&self) -> Option<Span> {
        self.punctual
    }

    /// The nominal dimension and unit nodes of the `duration` window of the
    /// aggregate at formula arena index `index`, its dependency closure.
    pub(crate) fn window_nominal_nodes(&self, index: usize) -> &[TimeNominalNode] {
        self.window_nominal_nodes
            .get(&index)
            .map_or(&[], Vec::as_slice)
    }

    /// Every aggregate's window nominal nodes, by formula arena index.
    pub fn all_window_nominal_nodes(&self) -> &BTreeMap<usize, Vec<TimeNominalNode>> {
        &self.window_nominal_nodes
    }

    /// The capture parameter nodes, in declaration order, including unread
    /// captures retained by S3.
    pub fn capture_parameters(&self) -> &[NodeKey] {
        &self.capture_parameters
    }

    /// These facts with the clause's capture parameter nodes set.
    #[must_use]
    pub(crate) fn with_capture_parameters(mut self, parameters: Vec<NodeKey>) -> Self {
        self.capture_parameters = parameters;
        self
    }
}
