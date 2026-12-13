// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124: the intended terminal states of a state model, from the unit's
//! `terminal` declarations (ADR-018 DL-1).
//!
//! The assembler resolves each declaration into a
//! [`TerminalClauseDeclaration`] and refuses a second declaration for one
//! model alias. S3 checks a `when` predicate as the one clause checker checks
//! an invariant (FR-104), so a read of a parameter, a result or a pre-state
//! refuses as it does in an invariant. The graph keeps one
//! [`CheckedTerminal`] per selected model: [`TerminalDeclaration::None`] for a
//! model with no declaration.
//!
//! The predicate's `self` is the model's state object: the one object type
//! the model's populations range over, so `self.value = 3` holds at a state
//! exactly when it holds for every object of that population, as an
//! invariant's does.

use crate::check::Edge;
use std::collections::BTreeMap;

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_forms::ExpressionForm;
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::Span;
use ix_trace_rs::string_edge;

use super::node_key::{BindingValue, BodyTerm, LeafTerm, LiteralValue, MemberTerm, NodeTag};
use super::refusal::{CheckCause, SemanticCheckRefusal};
use super::state_clause::{ClauseDeclarations, ClauseView};
use super::SemanticNode;
use super::SourceCheckedGraph;
use crate::family::CheckContext;
use filament_checked::model::population::PopulationDomain;
use filament_checked::model::terminal::{CheckedTerminal, TerminalDeclaration};

/// One `terminal` declaration the assembler resolved (FR-124 "Inputs"): its
/// `using` alias to a profile selection and its model alias to a selected
/// model.
#[derive(Clone, Debug)]
pub struct TerminalClauseDeclaration {
    /// The declared name.
    pub name: String,
    /// The model alias the declaration is on.
    pub model: String,
    /// The identity of the domain package the declaration's unit binds the
    /// model alias to (FR-480 "Selections and imports").
    pub package: String,
    /// The profile selection the `using` alias resolved to.
    pub selection: AuthoredProfileSelection,
    /// The span of the whole declaration.
    pub span: Span,
    /// Which terminal states the declaration marks intended.
    pub kind: TerminalClauseKind,
}

/// The two forms of a `terminal` declaration, resolved.
#[derive(Clone, Debug)]
pub enum TerminalClauseKind {
    /// `terminal any`: every terminal state is intended.
    Any,
    /// `terminal when { P }`: a terminal state satisfying `P` is intended.
    When {
        /// The predicate as S2 built it.
        predicate: Box<ExpressionForm>,
        /// The model's state object, when the predicate reads `self`.
        context: Option<EffectiveId>,
        /// The population the object type ranges over.
        population: Option<PopulationDomain>,
    },
}

/// One selected model's terminal declaration while checking and lowering:
/// the provider declaration, the predicate's slot names lowering binds, and
/// the occurrence set once the package is built. Published once as the
/// provider [`CheckedTerminal`] when the graph is assembled.
pub(crate) struct TerminalDraft {
    pub(crate) model: String,
    pub(crate) package: String,
    pub(crate) name: Option<String>,
    pub(crate) declaration: TerminalDeclaration,
    pub(crate) slot_names: Vec<String>,
    /// The `claim` occurrence `[node, "claim", ordinal]` of the declaration's
    /// `temporal`/`terminal` node, set when a package is built; `None` for a
    /// model with no declaration.
    pub(crate) occurrence: Option<OccurrenceKey>,
}

impl TerminalDraft {
    /// The provider record of this draft.
    pub(crate) fn publish(self) -> CheckedTerminal {
        filament_checked::construct::checked_terminal(
            self.model,
            self.package,
            self.name,
            self.declaration,
            self.occurrence,
        )
    }
}

/// A refusal of a `terminal when` predicate's checking: the declaration it is
/// about and the refusal itself.
pub struct TerminalRefusal {
    /// The declaration's index among the package's `terminal` declarations.
    pub declaration: usize,
    /// The checking refusal.
    pub cause: CheckCause,
}

/// Checks the `terminal` declaration `declaration`, the `index`th of the
/// package, and returns it with the package's running node total after it.
pub(crate) fn check_terminal<'a>(
    index: usize,
    declaration: &TerminalClauseDeclaration,
    declarations: &ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
) -> Result<(TerminalDeclaration, Vec<String>, u64), SemanticCheckRefusal> {
    let TerminalClauseKind::When {
        predicate,
        context,
        population,
    } = &declaration.kind
    else {
        return Ok((
            TerminalDeclaration::Any,
            Vec::new(),
            declarations.nodes_used,
        ));
    };
    let view = ClauseView {
        source_owner: None,
        domain_owner: None,
        kind: StateClauseKind::Invariant,
        complete_value: super::state_clause::is_complete_value(&declaration.selection),
        context: context.clone(),
        receiver: context
            .clone()
            .map(|context| ("self", ValueType::Reference(context))),
        operation: None,
        authored_operation: None,
        context_population: population.clone(),
        frame_population: None,
        binders: &[],
        presence_places: &[],
        body: &predicate.expression,
    };
    let named =
        super::check::NamedScope::of(declarations.models, declarations.scope, declarations.unit);
    let typed = super::state_clause::check_clause_named(
        &view,
        declarations,
        &mut cx.reborrow(declarations.scope),
        named,
    )
    .map_err(|refusal| SemanticCheckRefusal {
        location: refusal.location,
        cause: Box::new(CheckCause::Terminal(Edge::new(TerminalRefusal {
            declaration: index,
            cause: *refusal.cause,
        }))),
    })?;
    Ok((
        TerminalDeclaration::When(filament_checked::construct::checked_terminal_predicate(
            typed.parameters,
            typed.body,
            typed.slots,
        )),
        typed.slot_names,
        typed.nodes_used,
    ))
}

/// The mode of a `temporal`/`terminal` node (FSpec FR-476).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TerminalMode {
    /// `when`: a terminal state is intended when the condition holds.
    When,
    /// `any`: every terminal state is intended.
    Any,
}

impl TerminalMode {
    /// The mode's spelling in the node's `mode` literal (FSpec FR-476).
    pub(crate) const fn wire(self) -> &'static str {
        match self {
            Self::When => "when",
            Self::Any => "any",
        }
    }

    /// The mode a node's `mode` literal spells. `#[string_edge]`: the one
    /// place the written text is read (FR-064).
    #[string_edge]
    fn from_wire(text: &str) -> Option<Self> {
        [Self::When, Self::Any]
            .into_iter()
            .find(|mode| mode.wire() == text)
    }
}

/// Whether `node` is a `temporal`/`terminal` node. `#[string_edge]`: the node
/// form is read by its spelling (FR-064).
#[string_edge]
fn is_terminal_node(node: &SemanticNode) -> bool {
    node.node_tag() == NodeTag::Temporal && node.semantic_form() == "terminal"
}

/// One `temporal`/`terminal` node of a checked graph (FR-411), read from the
/// graph's own semantic nodes: no emission is needed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TerminalNode {
    /// The node.
    pub node: NodeKey,
    /// The `model` node it is on.
    pub model: NodeKey,
    /// The node's mode.
    pub mode: TerminalMode,
}

impl TerminalNode {
    /// The node read from `body`, the aggregate `lowering` writes: `model`
    /// and `mode` first. `None` for a body of another shape, which no
    /// lowering writes under this tag and form.
    fn of(node: NodeKey, body: &BodyTerm) -> Option<Self> {
        let BodyTerm::Aggregate(aggregate) = body else {
            return None;
        };
        let mut members = aggregate.members.iter().map(|member| match member {
            MemberTerm::Binding(binding) => match &binding.value {
                BindingValue::Leaf(leaf) => Some((binding.name.as_str(), leaf)),
                _ => None,
            },
            _ => None,
        });
        let (("model", LeafTerm::Reference { target }), ("mode", LeafTerm::Literal { value, .. })) =
            (members.next()??, members.next()??)
        else {
            return None;
        };
        let LiteralValue::Text(mode) = value else {
            return None;
        };
        let mode = TerminalMode::from_wire(mode)?;
        Some(Self {
            node,
            model: target.admitted()?.clone(),
            mode,
        })
    }
}

impl SourceCheckedGraph {
    /// FR-411: every `temporal`/`terminal` node of this graph, ascending by
    /// key. The node, not the S3 value, says whether a model declares a
    /// terminal and in which mode.
    pub fn terminal_nodes(&self) -> Vec<TerminalNode> {
        self.semantic_graph()
            .nodes()
            .filter(|node| is_terminal_node(node))
            .filter_map(|node| TerminalNode::of(node.key(), node.body()))
            .collect()
    }
}

/// The `TypeDeclaration` owner name the `when` predicate of the `terminal`
/// declaration at `index` is located under, on either route: `index` is the
/// declaration's index among the unit's `terminal` declarations, in source
/// order (FR-411, FR-940).
pub fn terminal_predicate_site(index: usize) -> String {
    super::lowering::terminal_site(index, super::lowering::TerminalSite::Predicate)
}
