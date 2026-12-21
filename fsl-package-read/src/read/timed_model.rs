// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projection of FSpec FR-322's admitted timed-model graph.

use filament_contract_model::{
    CheckedDeclaration, CheckedNodeId, CheckedNodeOwner, CheckedNodeTag, CheckedOccurrence,
    CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, LiteralKind, TimedModelForm,
};
use ix_trace_rs::implements;

mod error;
mod funding;
#[cfg(test)]
mod input_preparation_tests;
#[cfg(test)]
mod owned_guard_tests;
pub use funding::TimedModelReadFailure;

pub use error::TimedModelError;

/// One admitted timed model, reconstructed from its closed graph nodes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedModelNodes {
    /// The root node's identity and checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The model node this temporal model describes.
    pub model: CheckedNodeId,
    /// The time dimension node.
    pub time_dimension: CheckedNodeId,
    /// Its unique time source.
    pub source: CheckedTimeSource,
    /// Clock places in the root's declared order.
    pub clock_places: Vec<CheckedClockPlace>,
    /// Clock resets in the root's declared order.
    pub resets: Vec<ClockResetNode>,
    /// One guard for each guarded operation, in the root's declared order.
    pub guards: Vec<ClockGuardNode>,
    /// Time invariants in the root's declared order.
    pub invariants: Vec<TimeInvariantNode>,
    /// Urgency declarations in the root's declared order.
    pub urgencies: Vec<UrgencyNode>,
    /// Every constraint a guard part or an invariant names, in the root's
    /// declared order.
    pub constraints: Vec<ClockConstraintNode>,
    /// Primitive scalar type identities used by timed-node literals.
    pub literal_types: TimedLiteralTypes,
}

/// Checked outer metadata retained for one timed node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedNodeMetadata {
    /// Stable node identity.
    pub node_id: CheckedNodeId,
    /// Schema version.
    pub schema_version: Box<str>,
    /// Semantic type identity.
    pub semantic_type: CheckedNodeId,
    /// Sorted dependency identities.
    pub dependencies: Vec<CheckedNodeId>,
    /// Source occurrence identities.
    pub occurrences: Vec<CheckedOccurrence>,
    /// Recursion group, absent for timed nodes.
    pub recursion_group: Option<Box<str>>,
    /// Declaration name, present for the root.
    pub declaration: Option<CheckedDeclaration>,
    /// Structural owner, present for the root.
    pub owner: Option<CheckedNodeOwner>,
}

/// Primitive scalar types needed to write timed-node literals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedLiteralTypes {
    /// Text literal type.
    pub text: CheckedNodeId,
    /// Integer literal type.
    pub integer: Option<CheckedNodeId>,
}

/// The comparison of a `clock_constraint` (FSpec FR-322 "Clause nodes"),
/// declared in the rank the aggregate order compares it by: `lt`, `le`,
/// `eq`, `ge`, `gt`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ClockComparison {
    /// `lt`.
    Lt,
    /// `le`.
    Le,
    /// `eq`.
    Eq,
    /// `ge`.
    Ge,
    /// `gt`.
    Gt,
}

impl ClockComparison {
    /// The wire word.
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Eq => "eq",
            Self::Ge => "ge",
            Self::Gt => "gt",
        }
    }

    /// The comparison a wire word names, `None` for any other word.
    // Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
    #[ix_trace_rs::string_edge]
    pub fn from_wire(word: &str) -> Option<Self> {
        Some(match word {
            "lt" => Self::Lt,
            "le" => Self::Le,
            "eq" => Self::Eq,
            "ge" => Self::Ge,
            "gt" => Self::Gt,
            _ => return None,
        })
    }
}

/// What a `clock_constraint` bounds (FSpec FR-322 "Clause nodes").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedConstraintTarget {
    /// Kind `place`: the clock of one instance of a template place.
    Place {
        /// The `clock_place` template.
        place: CheckedNodeId,
        /// The owner term, an expression of the place's owner type.
        owner: CheckedNodeId,
        /// One term for each `slot` step of the place's path.
        slots: Vec<CheckedNodeId>,
    },
    /// Kind `parameter`: the clock an operation's `Clock` parameter binds.
    Parameter {
        /// The no-point `state`/`operation_anchor` of the operation.
        operation: CheckedNodeId,
        /// The parameter's declared name.
        parameter: String,
    },
}

/// What a `clock_reset` writes (FSpec FR-322 "Clause nodes").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedResetTarget {
    /// Kind `place`: each instance of a template place the binders select
    /// where the condition holds.
    Place {
        /// The `clock_place` template.
        place: CheckedNodeId,
        /// The owner term.
        owner: CheckedNodeId,
        /// One term for each `slot` step of the place's path.
        slots: Vec<CheckedNodeId>,
        /// The `parameter` nodes the reset quantifies, each one of `slots`,
        /// in slot order.
        binders: Vec<CheckedNodeId>,
        /// The Boolean expression under which the reset happens.
        condition: CheckedNodeId,
    },
    /// Kind `parameter`: the clock an operation's `Clock` parameter binds.
    Parameter {
        /// The parameter's declared name.
        parameter: String,
    },
}

/// One part of a `clock_guard`: the constraints that hold in the operation
/// when the predicate does.
#[derive(Eq)]
pub struct CheckedGuardPart {
    /// The part's Boolean expression node.
    pub predicate: CheckedNodeId,
    /// The `parameter` nodes the guard quantifies, in slot order.
    pub binders: Vec<CheckedNodeId>,
    /// The collection quantifier for an unbounded clock family, absent for
    /// an ordinary or bounded guard part.
    pub quantifier: Option<CheckedGuardQuantifier>,
    /// Scoped families conjoined with the part's own constraints.
    pub families: Vec<CheckedGuardFamily>,
    /// The part's `clock_constraint` nodes, in aggregate order.
    pub constraints: Vec<CheckedNodeId>,
}

/// A quantifier over the union of its child parts at each selected slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedGuardFamily {
    /// The admitted presence-read application over the original collection.
    pub domain: CheckedNodeId,
    /// The ordered selector parameters, including inherited selectors.
    pub binders: Vec<CheckedNodeId>,
    /// Whether every or some selected slot enables a child part.
    pub quantifier: CheckedGuardQuantifier,
    /// The nonempty per-slot disjunction; child scopes may nest.
    pub parts: Vec<CheckedGuardPart>,
}

impl Drop for CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        filament_walk::drop_children(self, |part, pending| {
            for family in &mut part.families {
                pending.append(&mut family.parts);
            }
        });
    }
}

impl Clone for CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        self.clone_in_order(|_, _| {})
    }
}

impl CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn clone_in_order(&self, mut visit: impl FnMut(&'static str, &CheckedNodeId)) -> Self {
        enum Step<'a> {
            Part(&'a CheckedGuardPart),
            Family(&'a CheckedGuardFamily),
            FinishPart(CheckedGuardPart, &'a CheckedGuardPart),
            FinishFamily(CheckedGuardFamily, usize),
        }
        let mut pending = vec![Step::Part(self)];
        let mut parts = Vec::new();
        let mut families = Vec::new();
        while let Some(step) = pending.pop() {
            match step {
                Step::Part(part) => {
                    visit("predicate", &part.predicate);
                    let predicate = part.predicate.clone();
                    visit("binders", &part.predicate);
                    let binders = part.binders.clone();
                    visit("quantifier", &part.predicate);
                    let header = Self {
                        predicate,
                        binders,
                        quantifier: part.quantifier,
                        families: Vec::new(),
                        constraints: Vec::new(),
                    };
                    pending.push(Step::FinishPart(header, part));
                    pending.extend(part.families.iter().rev().map(Step::Family));
                }
                Step::Family(family) => {
                    visit("domain", &family.domain);
                    let domain = family.domain.clone();
                    visit("binders", &family.domain);
                    let binders = family.binders.clone();
                    visit("quantifier", &family.domain);
                    let header = CheckedGuardFamily {
                        domain,
                        binders,
                        quantifier: family.quantifier,
                        parts: Vec::new(),
                    };
                    pending.push(Step::FinishFamily(header, family.parts.len()));
                    pending.extend(family.parts.iter().rev().map(Step::Part));
                }
                Step::FinishFamily(mut family, count) => {
                    family.parts = parts.split_off(parts.len() - count);
                    families.push(family);
                }
                Step::FinishPart(mut part, source) => {
                    part.families = families.split_off(families.len() - source.families.len());
                    visit("constraints", &source.predicate);
                    part.constraints = source.constraints.clone();
                    parts.push(part);
                }
            }
        }
        parts.pop().expect("one root was cloned")
    }
}

impl PartialEq for CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        self.eq_in_order(other, |_, _| {})
    }
}

impl CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn eq_in_order(
        &self,
        other: &Self,
        mut visit: impl FnMut(&'static str, &CheckedNodeId),
    ) -> bool {
        enum Step<'a> {
            Part(&'a CheckedGuardPart, &'a CheckedGuardPart),
            Family(&'a CheckedGuardFamily, &'a CheckedGuardFamily),
            Parts(
                std::iter::Zip<
                    std::slice::Iter<'a, CheckedGuardPart>,
                    std::slice::Iter<'a, CheckedGuardPart>,
                >,
            ),
            Families(
                std::iter::Zip<
                    std::slice::Iter<'a, CheckedGuardFamily>,
                    std::slice::Iter<'a, CheckedGuardFamily>,
                >,
            ),
            Constraints(&'a CheckedGuardPart, &'a CheckedGuardPart),
        }
        let mut pending = vec![Step::Part(self, other)];
        while let Some(step) = pending.pop() {
            match step {
                Step::Part(left, right) => {
                    visit("predicate", &left.predicate);
                    if left.predicate != right.predicate {
                        return false;
                    }
                    visit("binders", &left.predicate);
                    if left.binders != right.binders {
                        return false;
                    }
                    visit("quantifier", &left.predicate);
                    if left.quantifier != right.quantifier {
                        return false;
                    }
                    if left.families.len() != right.families.len() {
                        return false;
                    }
                    pending.push(Step::Constraints(left, right));
                    pending.push(Step::Families(left.families.iter().zip(&right.families)));
                }
                Step::Family(left, right) => {
                    visit("domain", &left.domain);
                    if left.domain != right.domain {
                        return false;
                    }
                    visit("binders", &left.domain);
                    if left.binders != right.binders {
                        return false;
                    }
                    visit("quantifier", &left.domain);
                    if left.quantifier != right.quantifier {
                        return false;
                    }
                    if left.parts.len() != right.parts.len() {
                        return false;
                    }
                    pending.push(Step::Parts(left.parts.iter().zip(&right.parts)));
                }
                Step::Parts(mut rest) => {
                    if let Some((left, right)) = rest.next() {
                        pending.push(Step::Parts(rest));
                        pending.push(Step::Part(left, right));
                    }
                }
                Step::Families(mut rest) => {
                    if let Some((left, right)) = rest.next() {
                        pending.push(Step::Families(rest));
                        pending.push(Step::Family(left, right));
                    }
                }
                Step::Constraints(left, right) => {
                    visit("constraints", &left.predicate);
                    if left.constraints != right.constraints {
                        return false;
                    }
                }
            }
        }
        true
    }
}

impl std::fmt::Debug for CheckedGuardPart {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use fsl_foundation::walk::{debug_tree, DebugField as F, DebugNode};
        enum Node<'a> {
            Part(&'a CheckedGuardPart),
            Family(&'a CheckedGuardFamily),
        }
        debug_tree(out, Node::Part(self), |node| match node {
            Node::Part(part) => DebugNode::record(
                "CheckedGuardPart",
                [
                    ("predicate", F::Value(&part.predicate)),
                    ("binders", F::Value(&part.binders)),
                    ("quantifier", F::Value(&part.quantifier)),
                    (
                        "families",
                        F::Nodes(part.families.iter().map(Node::Family).collect()),
                    ),
                    ("constraints", F::Value(&part.constraints)),
                ],
            ),
            Node::Family(family) => DebugNode::record(
                "CheckedGuardFamily",
                [
                    ("domain", F::Value(&family.domain)),
                    ("binders", F::Value(&family.binders)),
                    ("quantifier", F::Value(&family.quantifier)),
                    (
                        "parts",
                        F::Nodes(family.parts.iter().map(Node::Part).collect()),
                    ),
                ],
            ),
        })
    }
}

/// The collection quantifier on a family guard part.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedGuardQuantifier {
    /// Every collection member must enable the part.
    Each,
    /// At least one collection member must enable the part.
    Some,
}

/// One operation's `clock_guard`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockGuardNode {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The no-point `state`/`operation_anchor` of the guarded operation.
    pub operation: CheckedNodeId,
    /// The nonempty disjunction of parts.
    pub parts: Vec<CheckedGuardPart>,
    /// The point-qualified `operation_anchor` of a point-bound guard, its
    /// final `point_anchor` binding (FSpec FR-322-AC-454, FR-342-AC-13).
    pub point_anchor: Option<CheckedNodeId>,
}

/// One `time_invariant`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimeInvariantNode {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The Boolean expression node where the bounds hold.
    pub predicate: CheckedNodeId,
    /// The `parameter` nodes the invariant quantifies, in slot order.
    pub binders: Vec<CheckedNodeId>,
    /// The nonempty upper bounds, `clock_constraint` nodes of kind `place`
    /// in aggregate order.
    pub bounds: Vec<CheckedNodeId>,
}

/// The closed kind of an admitted time source.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedTimeSourceKind {
    /// Continuous dense time.
    Dense,
    /// Discrete ticks from the selected model operation.
    Tick,
}

impl CheckedTimeSourceKind {
    /// The original checked-wire spelling.
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Dense => "dense",
            Self::Tick => "tick",
        }
    }
}

/// A dense or tick time source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedTimeSource {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The closed admitted source kind.
    pub kind: CheckedTimeSourceKind,
    /// The selected time unit node.
    pub unit: CheckedNodeId,
    /// Tick model, when the source is `tick`.
    pub model: Option<CheckedNodeId>,
    /// Tick operation anchor, when the source is `tick`.
    pub operation: Option<CheckedNodeId>,
    /// Positive tick period in reduced `numerator/denominator` form.
    pub period: Option<String>,
    /// Rational type of the tick period.
    pub period_type: Option<CheckedNodeId>,
}

/// A field, tuple, union or collection-slot step in a clock-place path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClockPathStep {
    /// A named field.
    Field(String),
    /// A tuple element.
    Tuple(u64),
    /// A named union case.
    Union(String),
    /// A collection slot of a template place (FSpec FR-322 "Timed-model
    /// nodes"): every element's place is one instance of it.
    Slot {
        /// The collection kind.
        collection: String,
        /// The symbolic element selector: the type node of the selector's
        /// domain, `Integer` for a position and the key type for a `Map`.
        selector: CheckedNodeId,
        /// Declared lower bound.
        minimum: u64,
        /// Declared upper bound, or `None` when unbounded.
        maximum: Option<u64>,
    },
}

/// One resolved row for a clock-place path step.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolvedClockPathStep {
    /// The zero-based path position.
    pub path_step: u64,
    /// The declaring type identity.
    pub declaring_type: String,
    /// The member identity.
    pub member_identity: String,
    /// The selected member's declared type.
    pub member_type: String,
    /// The collection kind, or `none` for a non-collection step.
    pub collection_kind: String,
    /// The declared lower bound, empty when not a collection step.
    pub minimum: String,
    /// The declared upper bound, empty when not a collection step.
    pub maximum: String,
}

/// One clock place and its resolved declaration path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedClockPlace {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The path from its owning model object to the clock field.
    pub path: Vec<ClockPathStep>,
    /// The IR-admitted path resolution rows.
    pub resolved_path: Vec<ResolvedClockPathStep>,
    /// The model node this place belongs to.
    pub model: CheckedNodeId,
}

/// A checked clock reset with an exact normalized nonnegative value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockResetNode {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The no-point `state`/`operation_anchor` of the resetting operation.
    pub operation: CheckedNodeId,
    /// The reset clock.
    pub target: CheckedResetTarget,
    /// The reduced reset quantity.
    pub value: String,
    /// Quantity type, which is the selected unit node.
    pub value_type: CheckedNodeId,
    /// The point-qualified `operation_anchor` of a point-bound reset, its
    /// final `point_anchor` binding (FSpec FR-322-AC-454, FR-342-AC-13).
    pub point_anchor: Option<CheckedNodeId>,
}

/// A data-predicate or operation urgency.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UrgencyNode {
    /// `urgent when predicate`.
    When {
        /// The urgency node.
        metadata: TimedNodeMetadata,
        /// The checked predicate node.
        predicate: CheckedNodeId,
    },
    /// `urgent operation name`.
    Operation {
        /// The urgency node.
        metadata: TimedNodeMetadata,
        /// The model node.
        model: CheckedNodeId,
        /// The declared operation name.
        operation_name: String,
    },
}

/// One exact normalized clock bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockConstraintNode {
    /// The node's checked wire metadata.
    pub metadata: TimedNodeMetadata,
    /// The constrained clock.
    pub target: CheckedConstraintTarget,
    /// The comparison.
    pub comparison: ClockComparison,
    /// The reduced rational bound.
    pub bound: String,
    /// Quantity type, which is the selected unit node.
    pub bound_type: CheckedNodeId,
}

impl CheckedClockPlace {
    /// The typed place of the emitted `clock_place` node `node`.
    pub(crate) fn project(
        node: &CheckedSemanticNodeV2,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, TimedModelReadFailure> {
        project_place(node, bounds, storage)
    }

    /// The admitted direct model-union path needed to recover guarded
    /// presence without copying arbitrary-length clock paths.
    #[implements("FR-940-AC-29")]
    pub(crate) fn direct_union_presence_path(
        node: &CheckedSemanticNodeV2,
    ) -> Result<Option<(String, String)>, TimedModelError> {
        if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Place) {
            return Err(TimedModelError::ClockPlaceReferenceHasWrongForm);
        }
        let path = aggregate(binding(&node.body, "path")?)?;
        let [field, union] = path else {
            return Ok(None);
        };
        match (project_path_step(field)?, project_path_step(union)?) {
            (ClockPathStep::Field(field), ClockPathStep::Union(case)) => Ok(Some((field, case))),
            _ => Ok(None),
        }
    }
}

impl TimedModelNodes {
    /// Reconstruct every admitted timed-model root and its typed children.
    ///
    /// IR admission has already checked each closed body and all typed edges;
    /// this projection nevertheless returns an error if its internal view no
    /// longer agrees with that admitted shape.
    #[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
    ///
    /// # Errors
    /// A shape the closed form does not admit, or the caller's stop.
    pub fn from_admitted(
        package: &CheckedPackageV2,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Vec<Self>, TimedModelReadFailure> {
        let funding = funding::Funding::unfunded(bounds, storage);
        let models = Self::project_admitted(package.resolved_graph().nodes.iter(), &funding);
        funding.finish(models)
    }

    /// Project once on the caller's original native allowance and cancellation.
    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    #[cfg(feature = "test-support")]
    pub fn from_admitted_funded(
        package: &CheckedPackageV2,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<Vec<Self>, TimedModelReadFailure> {
        Self::project_admitted_funded(package, preparation)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    #[cfg(not(feature = "test-support"))]
    pub(crate) fn from_admitted_funded(
        package: &CheckedPackageV2,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<Vec<Self>, TimedModelReadFailure> {
        Self::project_admitted_funded(package, preparation)
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    fn project_admitted_funded(
        package: &CheckedPackageV2,
        preparation: &mut crate::input_preparation::InputPreparation<'_>,
    ) -> Result<Vec<Self>, TimedModelReadFailure> {
        let funding = funding::Funding::new(preparation);
        let result = Self::project_admitted(package.resolved_graph().nodes.iter(), &funding);
        match funding.take_failure() {
            Some(failure) => Err(failure),
            None => result.map_err(TimedModelReadFailure::Shape),
        }
    }

    #[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
    #[cfg(test)]
    pub(crate) fn from_nodes(
        wire_nodes: &[CheckedSemanticNodeV2],
    ) -> Result<Vec<Self>, TimedModelError> {
        fixture_funded(|funding| Self::project_admitted(wire_nodes.iter(), funding))
    }

    #[implements("FR-940-AC-39", "FR-940-AC-67")]
    #[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
    fn project_admitted<'a>(
        wire_nodes: impl Iterator<Item = &'a CheckedSemanticNodeV2>,
        funding: &funding::Funding<'_, '_>,
    ) -> Result<Vec<Self>, TimedModelError> {
        let mut nodes: Vec<&CheckedSemanticNodeV2> = Vec::new();
        let mut roots: Vec<&CheckedSemanticNodeV2> = Vec::new();
        for node in wire_nodes {
            funding.work(1)?;
            if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::TimedModel) {
                continue;
            }
            funding.temporary(std::mem::size_of::<&CheckedSemanticNodeV2>())?;
            let mut node_at = 0;
            while node_at < nodes.len()
                && funding.compare(&nodes[node_at].node_id, &node.node_id)?
                    == std::cmp::Ordering::Less
            {
                node_at += 1;
            }
            funding.work((nodes.len() - node_at) as u128)?;
            nodes.insert(node_at, node);
            if TimedModelForm::from_wire(&node.semantic_form) == Some(TimedModelForm::Model) {
                let mut at = 0;
                while at < roots.len()
                    && funding.compare(&roots[at].node_id, &node.node_id)?
                        != std::cmp::Ordering::Greater
                {
                    at += 1;
                }
                funding.work((roots.len() - at) as u128)?;
                funding.temporary(std::mem::size_of::<&CheckedSemanticNodeV2>())?;
                roots.insert(at, node);
            }
        }
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let literal_types = TimedLiteralTypes {
            text: find_literal_type_funded(&nodes, "text", funding)
                .ok_or(TimedModelError::TimedNodesLackATextType)?,
            integer: find_literal_type_funded(&nodes, "integer", funding),
        };
        let mut projected = Vec::new();
        for root in roots {
            projected.push(project_root_funded(root, &nodes, &literal_types, funding)?);
        }
        Ok(projected)
    }
}

#[cfg(test)]
fn checked_id(key: impl std::borrow::Borrow<filament_exact::NodeKey>) -> CheckedNodeId {
    crate::wire_id::structural_id(key.borrow())
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_root_funded(
    root: &CheckedSemanticNodeV2,
    nodes: &[&CheckedSemanticNodeV2],
    literal_types: &TimedLiteralTypes,
    funding: &funding::Funding<'_, '_>,
) -> Result<TimedModelNodes, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<TimedModelNodes>())?;
    let body = &root.body;
    let model = reference_funded(binding_funded(body, "model", funding)?, funding)?;
    let time_dimension =
        reference_funded(binding_funded(body, "time_dimension", funding)?, funding)?;
    let source_node =
        referenced_node_funded(binding_funded(body, "source", funding)?, nodes, funding)?;
    let source = project_source_funded(source_node, funding)?;
    let clock_places =
        reference_list_funded(binding_funded(body, "clock_places", funding)?, funding)?
            .into_iter()
            .map(|id| {
                project_place_funded(referenced_node_by_id_funded(&id, nodes, funding)?, funding)
            })
            .collect::<Result<Vec<_>, _>>()?;
    let resets = reference_list_funded(binding_funded(body, "resets", funding)?, funding)?
        .into_iter()
        .map(|id| project_reset_funded(referenced_node_by_id_funded(&id, nodes, funding)?, funding))
        .collect::<Result<Vec<_>, _>>()?;
    let guards = reference_list_funded(binding_funded(body, "guards", funding)?, funding)?
        .into_iter()
        .map(|id| project_guard_funded(referenced_node_by_id_funded(&id, nodes, funding)?, funding))
        .collect::<Result<Vec<_>, _>>()?;
    let invariants = reference_list_funded(binding_funded(body, "invariants", funding)?, funding)?
        .into_iter()
        .map(|id| {
            project_invariant_funded(referenced_node_by_id_funded(&id, nodes, funding)?, funding)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let urgencies = reference_list_funded(binding_funded(body, "urgencies", funding)?, funding)?
        .into_iter()
        .map(|id| {
            project_urgency_funded(referenced_node_by_id_funded(&id, nodes, funding)?, funding)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let constraints =
        reference_list_funded(binding_funded(body, "constraints", funding)?, funding)?
            .into_iter()
            .map(|id| {
                project_constraint_funded(
                    referenced_node_by_id_funded(&id, nodes, funding)?,
                    funding,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
    Ok(TimedModelNodes {
        metadata: funding.metadata(root)?,
        model,
        time_dimension,
        source,
        clock_places,
        resets,
        guards,
        invariants,
        urgencies,
        constraints,
        literal_types: funding.literal_types(literal_types)?,
    })
}

// Intake proof: time_source_intake_is_total_and_preserves_dense_and_tick_wire.
// The wire literal is consumed once into CheckedTimeSourceKind; unknown or
// mistyped payloads refuse instead of escaping as a dispatch string.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_source_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<CheckedTimeSource, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<CheckedTimeSource>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Source) {
        return Err(TimedModelError::TimedSourceReferenceHasWrongForm);
    }
    let body = &node.body;
    let kind = literal_text_funded(binding_funded(body, "kind", funding)?, funding)?;
    let unit = reference_funded(binding_funded(body, "unit", funding)?, funding)?;
    let (kind, model, operation, period) = match kind {
        "tick" => (
            CheckedTimeSourceKind::Tick,
            Some(reference_funded(
                binding_funded(body, "model", funding)?,
                funding,
            )?),
            Some(reference_funded(
                binding_funded(body, "operation", funding)?,
                funding,
            )?),
            Some(normalized_rational_funded(
                literal_string_funded(binding_funded(body, "period", funding)?, funding)?,
                funding,
            )?),
        ),
        "dense" => (CheckedTimeSourceKind::Dense, None, None, None),
        _ => return Err(TimedModelError::UnknownTimedSourceKind),
    };
    Ok(CheckedTimeSource {
        metadata: funding.metadata(node)?,
        kind,
        unit,
        model,
        operation,
        period,
        period_type: if binding_funded(body, "period", funding).is_ok() {
            Some(literal_type_funded(
                binding_funded(body, "period", funding)?,
                funding,
            )?)
        } else {
            None
        },
    })
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_place_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<CheckedClockPlace, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<CheckedClockPlace>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Place) {
        return Err(TimedModelError::ClockPlaceReferenceHasWrongForm);
    }
    let body = &node.body;
    let path_value = binding_funded(body, "path", funding)?;
    let path = aggregate_funded(path_value, funding)?
        .iter()
        .map(|entry| project_path_step_funded(entry, funding))
        .collect::<Result<Vec<_>, _>>()?;
    let resolved_path = aggregate_funded(binding_funded(body, "resolved_path", funding)?, funding)?
        .iter()
        .map(|entry| project_resolved_step_funded(entry, funding))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(CheckedClockPlace {
        metadata: funding.metadata(node)?,
        path,
        resolved_path,
        model: reference_funded(binding_funded(body, "model", funding)?, funding)?,
    })
}

// Intake proof: clock_path_intake_is_total_for_each_closed_step_and_rejects_unknown_or_mistyped.
// Every accepted wire kind becomes a ClockPathStep variant; unknown kinds refuse.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_path_step_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<ClockPathStep, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<ClockPathStep>())?;
    let kind = literal_text_funded(binding_funded(value, "kind", funding)?, funding)?;
    match kind {
        "field" => Ok(ClockPathStep::Field(funding.copy_text(
            literal_text_funded(binding_funded(value, "name", funding)?, funding)?,
        )?)),
        "tuple" => Ok(ClockPathStep::Tuple(literal_u64_funded(
            binding_funded(value, "index", funding)?,
            funding,
        )?)),
        "union" => Ok(ClockPathStep::Union(funding.copy_text(
            literal_text_funded(binding_funded(value, "case", funding)?, funding)?,
        )?)),
        "slot" => {
            // The selector is symbolic; an index literal is no template
            // step (FSpec FR-322-AC-148).
            let selector = reference_funded(binding_funded(value, "selector", funding)?, funding)?;
            let maximum_value = binding_funded(value, "maximum", funding)?;
            let maximum = if literal_text_funded(maximum_value, funding).ok() == Some("unbounded") {
                None
            } else {
                Some(literal_u64_funded(maximum_value, funding)?)
            };
            Ok(ClockPathStep::Slot {
                collection: funding.copy_text(literal_text_funded(
                    binding_funded(value, "collection", funding)?,
                    funding,
                )?)?,
                selector,
                minimum: literal_u64_funded(binding_funded(value, "minimum", funding)?, funding)?,
                maximum,
            })
        }
        _ => Err(TimedModelError::UnknownClockPathStep),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_resolved_step_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<ResolvedClockPathStep, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<ResolvedClockPathStep>())?;
    Ok(ResolvedClockPathStep {
        path_step: literal_u64_funded(binding_funded(value, "path_step", funding)?, funding)?,
        declaring_type: funding.copy_text(literal_text_funded(
            binding_funded(value, "declaring_type", funding)?,
            funding,
        )?)?,
        member_identity: funding.copy_text(literal_text_funded(
            binding_funded(value, "member_identity", funding)?,
            funding,
        )?)?,
        member_type: funding.copy_text(literal_text_funded(
            binding_funded(value, "member_type", funding)?,
            funding,
        )?)?,
        collection_kind: funding.copy_text(literal_text_funded(
            binding_funded(value, "collection_kind", funding)?,
            funding,
        )?)?,
        minimum: funding.copy_text(literal_text_funded(
            binding_funded(value, "minimum", funding)?,
            funding,
        )?)?,
        maximum: funding.copy_text(literal_text_funded(
            binding_funded(value, "maximum", funding)?,
            funding,
        )?)?,
    })
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// The `kind` word is consumed once into CheckedResetTarget; an unknown kind
// refuses.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_reset_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<ClockResetNode, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<ClockResetNode>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Reset) {
        return Err(TimedModelError::ClockResetReferenceHasWrongForm);
    }
    let body = &node.body;
    let target = match literal_text_funded(binding_funded(body, "kind", funding)?, funding)? {
        "place" => CheckedResetTarget::Place {
            place: reference_funded(binding_funded(body, "place", funding)?, funding)?,
            owner: reference_funded(binding_funded(body, "owner", funding)?, funding)?,
            slots: reference_list_funded(binding_funded(body, "slots", funding)?, funding)?,
            binders: reference_list_funded(binding_funded(body, "binders", funding)?, funding)?,
            condition: reference_funded(binding_funded(body, "condition", funding)?, funding)?,
        },
        "parameter" => CheckedResetTarget::Parameter {
            parameter: funding.copy_text(literal_text_funded(
                binding_funded(body, "parameter", funding)?,
                funding,
            )?)?,
        },
        _ => return Err(TimedModelError::UnknownClockResetKind),
    };
    Ok(ClockResetNode {
        metadata: funding.metadata(node)?,
        operation: reference_funded(binding_funded(body, "operation", funding)?, funding)?,
        target,
        value: normalized_rational_funded(
            literal_string_funded(binding_funded(body, "value", funding)?, funding)?,
            funding,
        )?,
        value_type: literal_type_funded(binding_funded(body, "value", funding)?, funding)?,
        point_anchor: optional_binding_funded(body, "point_anchor", funding)
            .map(|entry| reference_funded(entry, funding))
            .transpose()?,
    })
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// A part's leading binding must be `predicate`; any other name refuses.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
#[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
fn project_guard_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<ClockGuardNode, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<ClockGuardNode>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Guard) {
        return Err(TimedModelError::ClockGuardReferenceHasWrongForm);
    }
    let body = &node.body;
    let parts = project_guard_parts(
        aggregate_funded(binding_funded(body, "parts", funding)?, funding)?,
        funding,
    )?;
    Ok(ClockGuardNode {
        metadata: funding.metadata(node)?,
        operation: reference_funded(binding_funded(body, "operation", funding)?, funding)?,
        parts,
        point_anchor: optional_binding_funded(body, "point_anchor", funding)
            .map(|entry| reference_funded(entry, funding))
            .transpose()?,
    })
}

/// Build nested parts in postorder without using the native call stack.
// Intake proof: guard_families_reader_preserves_authored_scopes_and_refusals.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
#[implements("FR-940-AC-67")]
fn project_guard_parts(
    terms: &[CheckedTerm],
    funding: &funding::Funding<'_, '_>,
) -> Result<Vec<CheckedGuardPart>, TimedModelError> {
    enum Frame<'a> {
        Enter(&'a CheckedTerm),
        Finish(CheckedGuardPart, Vec<usize>),
    }
    funding.work(terms.len() as u128)?;
    funding.temporary(terms.len() * std::mem::size_of::<Frame<'_>>())?;
    let mut pending: Vec<_> = terms.iter().rev().map(Frame::Enter).collect();
    let mut built: Vec<CheckedGuardPart> = Vec::new();
    while let Some(frame) = pending.pop() {
        funding.work(1)?;
        match frame {
            Frame::Finish(mut part, counts) => {
                funding.work(counts.len() as u128)?;
                let total: usize = counts.iter().sum();
                funding.work(total as u128 + counts.len() as u128)?;
                funding.temporary(total * std::mem::size_of::<CheckedGuardPart>())?;
                let children = built.split_off(built.len() - total);
                let mut children = children.into_iter();
                for (family, count) in part.families.iter_mut().zip(counts) {
                    family.parts.extend(children.by_ref().take(count));
                }
                built.push(part);
            }
            Frame::Enter(part) => {
                funding.temporary(std::mem::size_of::<Frame<'_>>())?;
                funding.storage(1, std::mem::size_of::<CheckedGuardPart>())?;
                let members = aggregate_funded(part, funding)?;
                let (predicate, remaining) = members
                    .split_first()
                    .ok_or(TimedModelError::AGuardPartIsEmpty)?;
                let CheckedTerm::Binding { name, value, .. } = predicate else {
                    return Err(TimedModelError::AGuardPartDoesNotBeginWithItsPredicate);
                };
                if name.as_ref() != "predicate" {
                    return Err(TimedModelError::AGuardPartDoesNotBeginWithItsPredicate);
                }
                let (binders, remaining) = match remaining.split_first() {
                    Some((CheckedTerm::Binding { name, value, .. }, rest))
                        if name.as_ref() == "binders" =>
                    {
                        (reference_list_funded(value, funding)?, rest)
                    }
                    _ => (Vec::new(), remaining),
                };
                let (quantifier, remaining) = match remaining.split_first() {
                    Some((CheckedTerm::Binding { name, value, .. }, rest))
                        if name.as_ref() == "quantifier" =>
                    {
                        let quantifier = match literal_text_funded(value, funding)? {
                            "each" => CheckedGuardQuantifier::Each,
                            "some" => CheckedGuardQuantifier::Some,
                            _ => return Err(TimedModelError::AGuardPartHasAnUnknownQuantifier),
                        };
                        (Some(quantifier), rest)
                    }
                    _ => (None, remaining),
                };
                let mut families = Vec::new();
                let mut counts = Vec::new();
                let mut children = Vec::new();
                let constraints = match remaining.split_first() {
                    Some((CheckedTerm::Binding { name, value, .. }, rest))
                        if name.as_ref() == "families" =>
                    {
                        for family in aggregate_funded(value, funding)? {
                            funding.work(1)?;
                            funding.storage(1, std::mem::size_of::<CheckedGuardFamily>())?;
                            let parts = aggregate_funded(
                                binding_funded(family, "parts", funding)?,
                                funding,
                            )?;
                            funding.temporary(parts.len() * std::mem::size_of::<Frame<'_>>())?;
                            funding.work(parts.len() as u128)?;
                            funding.temporary(parts.len() * std::mem::size_of::<&CheckedTerm>())?;
                            funding.temporary(std::mem::size_of::<usize>())?;
                            families.push(CheckedGuardFamily {
                                domain: reference_funded(
                                    binding_funded(family, "domain", funding)?,
                                    funding,
                                )?,
                                binders: reference_list_funded(
                                    binding_funded(family, "binders", funding)?,
                                    funding,
                                )?,
                                quantifier: match literal_text_funded(
                                    binding_funded(family, "quantifier", funding)?,
                                    funding,
                                )? {
                                    "each" => CheckedGuardQuantifier::Each,
                                    "some" => CheckedGuardQuantifier::Some,
                                    _ => {
                                        return Err(
                                            TimedModelError::AGuardPartHasAnUnknownQuantifier,
                                        )
                                    }
                                },
                                parts: Vec::new(),
                            });
                            counts.push(parts.len());
                            children.extend(parts);
                        }
                        rest
                    }
                    _ => remaining,
                };
                if quantifier.is_some() && (binders.is_empty() || constraints.is_empty()) {
                    return Err(TimedModelError::AFamilyGuardPartNeedsBindersAndConstraints);
                }
                let part = CheckedGuardPart {
                    predicate: reference_funded(value, funding)?,
                    binders,
                    quantifier,
                    families,
                    constraints: constraints
                        .iter()
                        .map(|entry| reference_funded(entry, funding))
                        .collect::<Result<_, _>>()?,
                };
                pending.push(Frame::Finish(part, counts));
                pending.extend(children.into_iter().rev().map(Frame::Enter));
            }
        }
    }
    Ok(built)
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_invariant_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<TimeInvariantNode, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<TimeInvariantNode>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Invariant) {
        return Err(TimedModelError::TimeInvariantReferenceHasWrongForm);
    }
    let body = &node.body;
    let binders = optional_binding_funded(body, "binders", funding)
        .map(|entry| reference_list_funded(entry, funding))
        .transpose()?
        .unwrap_or_default();
    Ok(TimeInvariantNode {
        metadata: funding.metadata(node)?,
        predicate: reference_funded(binding_funded(body, "predicate", funding)?, funding)?,
        binders,
        bounds: reference_list_funded(binding_funded(body, "bounds", funding)?, funding)?,
    })
}

// Intake proof: urgency_intake_is_total_and_preserves_both_variants_or_refuses_unknown.
// No wire kind escapes the UrgencyNode variant conversion.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_urgency_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<UrgencyNode, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<UrgencyNode>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Urgency) {
        return Err(TimedModelError::UrgencyReferenceHasWrongForm);
    }
    let body = &node.body;
    match literal_text_funded(binding_funded(body, "kind", funding)?, funding)? {
        "when" => Ok(UrgencyNode::When {
            metadata: funding.metadata(node)?,
            predicate: reference_funded(binding_funded(body, "predicate", funding)?, funding)?,
        }),
        "operation" => Ok(UrgencyNode::Operation {
            metadata: funding.metadata(node)?,
            model: reference_funded(binding_funded(body, "model", funding)?, funding)?,
            operation_name: funding.copy_text(literal_text_funded(
                binding_funded(body, "operation_name", funding)?,
                funding,
            )?)?,
        }),
        _ => Err(TimedModelError::UnknownUrgencyKind),
    }
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// The `kind` word is consumed once into CheckedConstraintTarget and the
// comparison once into ClockComparison; unknown words refuse.
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn project_constraint_funded(
    node: &CheckedSemanticNodeV2,
    funding: &funding::Funding<'_, '_>,
) -> Result<ClockConstraintNode, TimedModelError> {
    funding.work(1)?;
    funding.storage(1, std::mem::size_of::<ClockConstraintNode>())?;
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Constraint) {
        return Err(TimedModelError::ClockConstraintReferenceHasWrongForm);
    }
    let body = &node.body;
    let target = match literal_text_funded(binding_funded(body, "kind", funding)?, funding)? {
        "place" => CheckedConstraintTarget::Place {
            place: reference_funded(binding_funded(body, "place", funding)?, funding)?,
            owner: reference_funded(binding_funded(body, "owner", funding)?, funding)?,
            slots: reference_list_funded(binding_funded(body, "slots", funding)?, funding)?,
        },
        "parameter" => CheckedConstraintTarget::Parameter {
            operation: reference_funded(binding_funded(body, "operation", funding)?, funding)?,
            parameter: funding.copy_text(literal_text_funded(
                binding_funded(body, "parameter", funding)?,
                funding,
            )?)?,
        },
        _ => return Err(TimedModelError::UnknownClockConstraintKind),
    };
    Ok(ClockConstraintNode {
        metadata: funding.metadata(node)?,
        target,
        comparison: ClockComparison::from_wire(literal_text_funded(
            binding_funded(body, "comparison", funding)?,
            funding,
        )?)
        .ok_or(TimedModelError::UnknownClockComparison)?,
        bound: normalized_rational_funded(
            literal_string_funded(binding_funded(body, "bound", funding)?, funding)?,
            funding,
        )?,
        bound_type: literal_type_funded(binding_funded(body, "bound", funding)?, funding)?,
    })
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn referenced_node_funded<'a>(
    value: &CheckedTerm,
    nodes: &'a [&'a CheckedSemanticNodeV2],
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a CheckedSemanticNodeV2, TimedModelError> {
    funding.work(1)?;
    let id = reference_funded(value, funding)?;
    referenced_node_by_id_funded(&id, nodes, funding)
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn referenced_node_by_id_funded<'a>(
    id: &CheckedNodeId,
    nodes: &'a [&'a CheckedSemanticNodeV2],
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a CheckedSemanticNodeV2, TimedModelError> {
    funding.work(1)?;
    for node in nodes.iter().rev() {
        if funding.compare(&node.node_id, id)? == std::cmp::Ordering::Equal {
            return Ok(*node);
        }
    }
    Err(TimedModelError::AdmittedTimedModelEdgeIsAbsent)
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn binding_funded<'a>(
    value: &'a CheckedTerm,
    name: &str,
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a CheckedTerm, TimedModelError> {
    funding.work(1)?;
    for member in aggregate_funded(value, funding)? {
        funding.work(1)?;
        if let CheckedTerm::Binding {
            name: member_name,
            value,
            ..
        } = member
        {
            if funding.text_equal(member_name.as_ref(), name)? {
                return Ok(value.as_ref());
            }
        }
    }
    Err(TimedModelError::AdmittedTimedModelBindingIsAbsent)
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn optional_binding_funded<'a>(
    value: &'a CheckedTerm,
    name: &str,
    funding: &funding::Funding<'_, '_>,
) -> Option<&'a CheckedTerm> {
    binding_funded(value, name, funding).ok()
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn aggregate_funded<'a>(
    value: &'a CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a [CheckedTerm], TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotAnAggregate),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn reference_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<CheckedNodeId, TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Reference { target } => funding.copy_id(target),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotAReference),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn reference_list_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<Vec<CheckedNodeId>, TimedModelError> {
    funding.work(1)?;
    aggregate_funded(value, funding)?
        .iter()
        .map(|entry| reference_funded(entry, funding))
        .collect()
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn literal_text_funded<'a>(
    value: &'a CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a str, TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Text,
            value,
            ..
        } => value
            .as_str()
            .ok_or(TimedModelError::TextLiteralIsMalformed),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotText),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn literal_string_funded<'a>(
    value: &'a CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<&'a str, TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Literal { value, .. } => value
            .as_str()
            .ok_or(TimedModelError::LiteralStringIsMalformed),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotALiteral),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn literal_type_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<CheckedNodeId, TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Literal { type_id, .. } => funding.copy_id(type_id),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotALiteral),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn literal_u64_funded(
    value: &CheckedTerm,
    funding: &funding::Funding<'_, '_>,
) -> Result<u64, TimedModelError> {
    funding.work(1)?;
    match value {
        CheckedTerm::Literal {
            value_kind: LiteralKind::Integer,
            value,
            ..
        } => value
            .as_u64()
            .ok_or(TimedModelError::IntegerLiteralIsMalformed),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotAnInteger),
    }
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn normalized_rational_funded(
    value: &str,
    funding: &funding::Funding<'_, '_>,
) -> Result<String, TimedModelError> {
    funding.work(value.len() as u128 + 1)?;
    funding.storage(1, value.len().saturating_mul(4))?;
    let (numerator, denominator) = value.split_once('/').unwrap_or((value, "1"));
    let numerator = funding
        .exact(|bounds, storage| crate::exact::integer(numerator, bounds, storage))?
        .ok_or(TimedModelError::RationalNumeratorIsMalformed)?;
    let denominator = funding
        .exact(|bounds, storage| crate::exact::integer(denominator, bounds, storage))?
        .ok_or(TimedModelError::RationalDenominatorIsMalformed)?;
    let rational = funding
        .exact(|bounds, storage| crate::exact::ratio(&numerator, &denominator, bounds, storage))?
        .ok_or(TimedModelError::RationalDenominatorIsZero)?;
    let numerator =
        funding.exact(|bounds, storage| rational.numerator().to_decimal_text(bounds, storage))?;
    let denominator =
        funding.exact(|bounds, storage| rational.denominator().to_decimal_text(bounds, storage))?;
    Ok(format!("{numerator}/{denominator}"))
}

#[implements("FR-940-AC-39", "FR-940-AC-67")]
fn find_literal_type_funded(
    nodes: &[&CheckedSemanticNodeV2],
    kind: &str,
    funding: &funding::Funding<'_, '_>,
) -> Option<CheckedNodeId> {
    for node in nodes {
        if funding.work(1).is_err() {
            return None;
        }
        let mut pending = vec![&node.body];
        while let Some(term) = pending.pop() {
            if funding.work(1).is_err() {
                return None;
            }
            match term {
                CheckedTerm::Literal {
                    type_id,
                    value_kind,
                    ..
                } if matches!(
                    (value_kind, kind),
                    (LiteralKind::Text, "text") | (LiteralKind::Integer, "integer")
                ) =>
                {
                    return funding.copy_id(type_id).ok()
                }
                CheckedTerm::Aggregate { members, .. } => {
                    for child in members.iter().rev() {
                        if funding
                            .temporary(std::mem::size_of::<&CheckedTerm>())
                            .is_err()
                        {
                            return None;
                        }
                        pending.push(child);
                    }
                }
                CheckedTerm::Binding { value, .. } => {
                    if funding
                        .temporary(std::mem::size_of::<&CheckedTerm>())
                        .is_err()
                    {
                        return None;
                    }
                    pending.push(value);
                }
                _ => {}
            }
        }
    }
    None
}

fn project_place(
    node: &CheckedSemanticNodeV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<CheckedClockPlace, TimedModelReadFailure> {
    let funding = funding::Funding::unfunded(bounds, storage);
    let place = project_place_funded(node, &funding);
    funding.finish(place)
}

/// Project `node` with a fixture allowance-free context.
#[cfg(test)]
fn fixture_funded<T>(
    project: impl FnOnce(&funding::Funding<'_, '_>) -> Result<T, TimedModelError>,
) -> Result<T, TimedModelError> {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let execution = fsl_package_base::V2ReadLimits::fixture().native_join_budget(bounds);
    project(&funding::Funding::unfunded(execution.bounds(), execution.storage()))
}

#[cfg(test)]
fn project_source(node: &CheckedSemanticNodeV2) -> Result<CheckedTimeSource, TimedModelError> {
    fixture_funded(|funding| project_source_funded(node, funding))
}

#[cfg(test)]
fn project_reset(node: &CheckedSemanticNodeV2) -> Result<ClockResetNode, TimedModelError> {
    fixture_funded(|funding| project_reset_funded(node, funding))
}

#[cfg(test)]
fn project_constraint(
    node: &CheckedSemanticNodeV2,
) -> Result<ClockConstraintNode, TimedModelError> {
    fixture_funded(|funding| project_constraint_funded(node, funding))
}

fn project_path_step(value: &CheckedTerm) -> Result<ClockPathStep, TimedModelError> {
    project_path_step_funded(value, &funding::Funding::shape_only())
}

#[cfg(test)]
fn project_urgency(node: &CheckedSemanticNodeV2) -> Result<UrgencyNode, TimedModelError> {
    fixture_funded(|funding| project_urgency_funded(node, funding))
}

fn aggregate(value: &CheckedTerm) -> Result<&[CheckedTerm], TimedModelError> {
    aggregate_funded(value, &funding::Funding::shape_only())
}

#[cfg(test)]
fn literal_type(value: &CheckedTerm) -> Result<CheckedNodeId, TimedModelError> {
    literal_type_funded(value, &funding::Funding::shape_only())
}

#[cfg(test)]
fn reference(value: &CheckedTerm) -> Result<CheckedNodeId, TimedModelError> {
    reference_funded(value, &funding::Funding::shape_only())
}

fn binding<'a>(value: &'a CheckedTerm, name: &str) -> Result<&'a CheckedTerm, TimedModelError> {
    binding_funded(value, name, &funding::Funding::shape_only())
}
#[cfg(test)]
mod intake_proofs {
    use super::*;

    fn fixture_node(form: &str) -> CheckedSemanticNodeV2 {
        let fixture = if form == "time_source" {
            "fixtures/positive-tick-timed-model-nodes.json"
        } else {
            "fixtures/positive-timed-model-nodes.json"
        };
        fixture_nodes(fixture)
            .into_iter()
            .find(|node| node.semantic_form.as_ref() == form)
            .unwrap()
    }

    fn replace_binding(body: &mut CheckedTerm, name: &str, replacement: CheckedTerm) {
        let CheckedTerm::Aggregate { members, .. } = body else {
            panic!("fixture body is aggregate")
        };
        let value = members
            .iter_mut()
            .find_map(|member| match member {
                CheckedTerm::Binding {
                    name: actual,
                    value,
                    ..
                } if actual.as_ref() == name => Some(value),
                _ => None,
            })
            .expect("fixture binding exists");
        **value = replacement;
    }

    /// The admitted graph nodes of the published fixture `fixture`.
    fn fixture_nodes(fixture: &str) -> Vec<CheckedSemanticNodeV2> {
        crate::read::tests::admitted_fixture_graph(fixture, None).0
    }

    /// FSpec FR-322-AC-261, FR-322-AC-266 (TC-367 CK-32): the clause
    /// fixture's closed forms, every clause in both kinds, reconstruct as
    /// one typed model, and the writer gives back every timed node of the
    /// fixture exactly; an unknown kind or comparison word refuses.
    #[ix_trace_rs::trace("FSpec-FR-322-AC-261", "FSpec-FR-322-AC-266")]
    #[test]
    fn clause_intake_is_total_for_the_clause_fixture() {
        let nodes = fixture_nodes("fixtures/positive-timed-clause-nodes.json");
        let models = TimedModelNodes::from_nodes(&nodes).expect("the clause fixture projects");
        let [model] = models.as_slice() else {
            panic!("one timed model");
        };
        assert_eq!(model.clock_places.len(), 9);
        assert_eq!(model.resets.len(), 5);
        assert_eq!(model.guards.len(), 2);
        assert_eq!(model.invariants.len(), 2);
        assert_eq!(model.urgencies.len(), 2);
        assert_eq!(model.constraints.len(), 7);
        let parameter_resets = model
            .resets
            .iter()
            .filter(|reset| matches!(reset.target, CheckedResetTarget::Parameter { .. }))
            .count();
        assert_eq!(parameter_resets, 1);
        let parameter_constraints = model
            .constraints
            .iter()
            .filter(|constraint| {
                matches!(constraint.target, CheckedConstraintTarget::Parameter { .. })
            })
            .count();
        assert_eq!(parameter_constraints, 1);
        assert_eq!(
            model.guards[0]
                .parts
                .iter()
                .map(|part| part.constraints.len())
                .collect::<Vec<_>>(),
            [2, 1]
        );
        let timed: Vec<&CheckedSemanticNodeV2> = nodes
            .iter()
            .filter(|node| node.node_tag.as_ref() == "timed_model")
            .collect();
        let text = |node: &CheckedSemanticNodeV2| {
            literal_type(binding(&node.body, "kind").unwrap()).unwrap()
        };
        let mut reset = timed
            .iter()
            .find(|node| node.semantic_form.as_ref() == "clock_reset")
            .map(|node| (*node).clone())
            .unwrap();
        let text_type = text(&reset);
        replace_binding(
            &mut reset.body,
            "kind",
            CheckedTerm::literal_text(text_type.clone(), "other"),
        );
        assert_eq!(
            project_reset(&reset).map_err(TimedModelError::invariant),
            Err("unknown clock reset kind")
        );
        let mut constraint = timed
            .iter()
            .find(|node| node.semantic_form.as_ref() == "clock_constraint")
            .map(|node| (*node).clone())
            .unwrap();
        replace_binding(
            &mut constraint.body,
            "comparison",
            CheckedTerm::literal_text(text_type.clone(), "ne"),
        );
        assert_eq!(
            project_constraint(&constraint).map_err(TimedModelError::invariant),
            Err("unknown clock comparison")
        );
        replace_binding(
            &mut constraint.body,
            "kind",
            CheckedTerm::literal_text(text_type, "other"),
        );
        assert_eq!(
            project_constraint(&constraint).map_err(TimedModelError::invariant),
            Err("unknown clock constraint kind")
        );
    }

    #[test]
    fn time_source_intake_is_total_and_preserves_dense_and_tick_wire() {
        let tick = fixture_node("time_source");
        let projected = project_source(&tick).unwrap();
        assert_eq!(projected.kind, CheckedTimeSourceKind::Tick);
        let text_type = literal_type(binding(&tick.body, "kind").unwrap()).unwrap();
        let mut dense = tick.clone();
        replace_binding(
            &mut dense.body,
            "kind",
            CheckedTerm::literal_text(text_type.clone(), "dense"),
        );
        let projected = project_source(&dense).unwrap();
        assert_eq!(projected.kind, CheckedTimeSourceKind::Dense);
        assert!(
            projected.model.is_none()
                && projected.operation.is_none()
                && projected.period.is_none()
        );
        let mut unknown = tick.clone();
        replace_binding(
            &mut unknown.body,
            "kind",
            CheckedTerm::literal_text(text_type.clone(), "other"),
        );
        assert_eq!(
            project_source(&unknown).map_err(TimedModelError::invariant),
            Err("unknown timed source kind")
        );
        replace_binding(
            &mut unknown.body,
            "kind",
            CheckedTerm::literal_integer(text_type, 0),
        );
        assert_eq!(
            project_source(&unknown).map_err(TimedModelError::invariant),
            Err("admitted timed-model term is not text")
        );
        let CheckedTerm::Aggregate { members, .. } = &mut unknown.body else {
            panic!("fixture body is aggregate")
        };
        members.retain(|member| !matches!(member, CheckedTerm::Binding { name, .. } if name.as_ref() == "unit"));
        assert_eq!(
            project_source(&unknown).map_err(TimedModelError::invariant),
            Err("admitted timed-model term is not text"),
            "kind decoding still precedes the unit lookup"
        );
    }

    #[test]
    fn clock_path_intake_is_total_for_each_closed_step_and_rejects_unknown_or_mistyped() {
        let source = fixture_node("time_source");
        let text_type = literal_type(binding(&source.body, "kind").unwrap()).unwrap();
        let text = |value: &str| CheckedTerm::literal_text(text_type.clone(), value);
        let integer = |value| CheckedTerm::literal_integer(text_type.clone(), value);
        let (bounds, storage) = crate::term_scan::deep::limits();
        let integer_type = || {
            checked_id(
                fsl_semantics::check::builtin_integer_type_key(
                    &source.node_id.package,
                    &bounds,
                    &storage,
                )
                    .expect("the built-in integer key"),
            )
        };
        let step = |kind: &str, name: &str, value| {
            CheckedTerm::aggregate(vec![
                CheckedTerm::binding("kind", text(kind)),
                CheckedTerm::binding(name, value),
            ])
        };
        assert_eq!(
            project_path_step(&step("field", "name", text("clock"))),
            Ok(ClockPathStep::Field("clock".into()))
        );
        assert_eq!(
            project_path_step(&step("tuple", "index", integer(2))),
            Ok(ClockPathStep::Tuple(2))
        );
        assert_eq!(
            project_path_step(&step("union", "case", text("open"))),
            Ok(ClockPathStep::Union("open".into()))
        );
        let slot = |maximum| {
            CheckedTerm::aggregate(vec![
                CheckedTerm::binding("kind", text("slot")),
                CheckedTerm::binding("collection", text("sequence")),
                CheckedTerm::binding("selector", CheckedTerm::reference(integer_type())),
                CheckedTerm::binding("minimum", integer(0)),
                CheckedTerm::binding("maximum", maximum),
            ])
        };
        // An index literal is no symbolic selector (FSpec FR-322-AC-148).
        let indexed = CheckedTerm::aggregate(vec![
            CheckedTerm::binding("kind", text("slot")),
            CheckedTerm::binding("collection", text("sequence")),
            CheckedTerm::binding("selector", integer(1)),
            CheckedTerm::binding("minimum", integer(0)),
            CheckedTerm::binding("maximum", integer(3)),
        ]);
        assert!(project_path_step(&indexed).is_err());
        for (maximum, expected) in [(integer(3), Some(3)), (text("unbounded"), None)] {
            assert_eq!(
                project_path_step(&slot(maximum)),
                Ok(ClockPathStep::Slot {
                    collection: "sequence".into(),
                    selector: integer_type(),
                    minimum: 0,
                    maximum: expected,
                })
            );
        }
        assert_eq!(
            project_path_step(&step("other", "name", text("clock")))
                .map_err(TimedModelError::invariant),
            Err("unknown clock path step")
        );
        assert_eq!(
            project_path_step(&step("tuple", "index", text("2")))
                .map_err(TimedModelError::invariant),
            Err("admitted timed-model term is not an integer")
        );
    }

    #[test]
    fn urgency_intake_is_total_and_preserves_both_variants_or_refuses_unknown() {
        let source = fixture_node("time_source");
        let mut node = fixture_node("urgency");
        let type_id = literal_type(binding(&source.body, "kind").unwrap()).unwrap();
        let text = |value: &str| CheckedTerm::literal_text(type_id.clone(), value);
        let target = reference(binding(&source.body, "model").unwrap()).unwrap();
        node.body = CheckedTerm::aggregate(vec![
            CheckedTerm::binding("kind", text("when")),
            CheckedTerm::binding("predicate", CheckedTerm::reference(target.clone())),
        ]);
        assert!(
            matches!(project_urgency(&node), Ok(UrgencyNode::When { predicate, .. }) if predicate == target)
        );
        node.body = CheckedTerm::aggregate(vec![
            CheckedTerm::binding("kind", text("operation")),
            CheckedTerm::binding("model", CheckedTerm::reference(target.clone())),
            CheckedTerm::binding("operation_name", text("advance")),
        ]);
        assert!(
            matches!(project_urgency(&node), Ok(UrgencyNode::Operation { model, operation_name, .. }) if model == target && operation_name == "advance")
        );
        replace_binding(&mut node.body, "kind", text("other"));
        assert_eq!(
            project_urgency(&node).map_err(TimedModelError::invariant),
            Err("unknown urgency kind")
        );
        replace_binding(
            &mut node.body,
            "kind",
            CheckedTerm::literal_integer(type_id, 0),
        );
        assert_eq!(
            project_urgency(&node).map_err(TimedModelError::invariant),
            Err("admitted timed-model term is not text")
        );
    }
}
