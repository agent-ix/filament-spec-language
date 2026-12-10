// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projection of FSpec FR-322's admitted timed-model graph.

use std::collections::BTreeMap;
use std::str::FromStr;

use filament_contract_model::{
    CheckedDeclaration, CheckedNodeId, CheckedNodeOwner, CheckedNodeTag, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm, LiteralKind,
    TimedModelForm,
};
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;

mod error;

pub(crate) use error::ClockPlaces;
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedGuardPart {
    /// The part's Boolean expression node.
    pub predicate: CheckedNodeId,
    /// The `parameter` nodes the guard quantifies, in slot order.
    pub binders: Vec<CheckedNodeId>,
    /// The collection quantifier for an unbounded clock family, absent for
    /// an ordinary or bounded guard part.
    pub quantifier: Option<CheckedGuardQuantifier>,
    /// The part's `clock_constraint` nodes, in aggregate order.
    pub constraints: Vec<CheckedNodeId>,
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
    pub(crate) fn project(node: &CheckedSemanticNodeV2) -> Result<Self, TimedModelError> {
        project_place(node)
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
    /// Construct the timed root and source represented by one S3 time
    /// declaration. The emitter rekeys both placeholders from their bodies.
    pub(crate) fn from_checked_time_source(
        source: &fsl_semantics::check::ModelTimeSource,
        source_id: CheckedNodeId,
        root_id: CheckedNodeId,
        owner: CheckedNodeOwner,
        text_type: CheckedNodeId,
        rational_type: CheckedNodeId,
        source_alias: &str,
    ) -> Option<Self> {
        let model = checked_id(&source.model_node);
        let source_metadata = TimedNodeMetadata {
            node_id: source_id.clone(),
            schema_version: "filament.checked-semantic-graph/v2".into(),
            semantic_type: source_id,
            dependencies: Vec::new(),
            occurrences: vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Expression,
                ordinal: 0,
            }],
            recursion_group: None,
            declaration: None,
            owner: None,
        };
        let (kind, model_ref, operation, period, period_type) = match &source.source {
            filament_checked::model::temporal::TimeSourceKind::Dense => {
                (CheckedTimeSourceKind::Dense, None, None, None, None)
            }
            filament_checked::model::temporal::TimeSourceKind::Tick { period, .. } => (
                CheckedTimeSourceKind::Tick,
                Some(model.clone()),
                Some(checked_id(source.tick_operation_anchor.as_ref()?)),
                Some(format!("{}/{}", period.numerator(), period.denominator())),
                Some(rational_type),
            ),
        };
        let timed_source = CheckedTimeSource {
            metadata: source_metadata,
            kind,
            unit: checked_id(&source.unit_node),
            model: model_ref,
            operation,
            period,
            period_type,
        };
        let root_metadata = TimedNodeMetadata {
            node_id: root_id.clone(),
            schema_version: "filament.checked-semantic-graph/v2".into(),
            semantic_type: root_id,
            dependencies: Vec::new(),
            occurrences: vec![CheckedOccurrence {
                role: CheckedOccurrenceRole::Declaration,
                ordinal: 0,
            }],
            recursion_group: None,
            declaration: Some(CheckedDeclaration {
                qualified_name: fsl_semantics::value::node_path::timed_root_name(source_alias)
                    .into_iter()
                    .map(Into::into)
                    .collect(),
            }),
            owner: Some(owner),
        };
        Some(Self {
            metadata: root_metadata,
            model: model.clone(),
            time_dimension: checked_id(&source.time_dimension),
            source: timed_source,
            clock_places: Vec::new(),
            resets: Vec::new(),
            guards: Vec::new(),
            invariants: Vec::new(),
            urgencies: Vec::new(),
            constraints: Vec::new(),
            literal_types: TimedLiteralTypes {
                text: text_type,
                integer: None,
            },
        })
    }

    /// Reconstruct every admitted timed-model root and its typed children.
    ///
    /// IR admission has already checked each closed body and all typed edges;
    /// this projection nevertheless returns an error if its internal view no
    /// longer agrees with that admitted shape.
    pub fn from_admitted(package: &CheckedPackageV2) -> Result<Vec<Self>, TimedModelError> {
        let nodes = package
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
            })
            .cloned()
            .collect::<Vec<_>>();
        Self::from_nodes(&nodes)
    }

    /// Reconstruct typed models from generated wire nodes in this crate's
    /// round-trip conformance tests.
    pub(crate) fn from_nodes(
        wire_nodes: &[CheckedSemanticNodeV2],
    ) -> Result<Vec<Self>, TimedModelError> {
        let nodes = wire_nodes
            .iter()
            .filter(|node| {
                CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
            })
            .map(|node| (node.node_id.clone(), node))
            .collect::<BTreeMap<_, _>>();
        let mut roots = nodes
            .values()
            .filter(|node| {
                TimedModelForm::from_wire(&node.semantic_form) == Some(TimedModelForm::Model)
            })
            .copied()
            .collect::<Vec<_>>();
        roots.sort_by(|a, b| a.node_id.cmp(&b.node_id));
        if roots.is_empty() {
            return Ok(Vec::new());
        }
        let literal_types = TimedLiteralTypes {
            text: find_literal_type(&nodes, "text")
                .ok_or(TimedModelError::TimedNodesLackATextType)?,
            integer: find_literal_type(&nodes, "integer"),
        };
        roots
            .into_iter()
            .map(|root| project_root(root, &nodes, &literal_types))
            .collect()
    }

    /// Write all timed nodes from this typed model in FR-322 graph order.
    pub(crate) fn write_nodes(&self) -> Result<Vec<CheckedSemanticNodeV2>, TimedModelError> {
        let types = &self.literal_types;
        let mut nodes = Vec::with_capacity(
            2 + self.clock_places.len()
                + self.resets.len()
                + self.guards.len()
                + self.invariants.len()
                + self.urgencies.len()
                + self.constraints.len(),
        );
        nodes.push(write_source(&self.source, types));
        for place in &self.clock_places {
            nodes.push(write_place(place, types)?);
        }
        nodes.extend(self.resets.iter().map(|reset| write_reset(reset, types)));
        nodes.extend(self.guards.iter().map(|guard| write_guard(guard, types)));
        nodes.extend(self.invariants.iter().map(write_invariant));
        nodes.extend(
            self.urgencies
                .iter()
                .map(|urgency| write_urgency(urgency, types)),
        );
        nodes.extend(
            self.constraints
                .iter()
                .map(|constraint| write_constraint(constraint, types)),
        );
        nodes.push(write_root(self));
        Ok(nodes)
    }
}

fn checked_id(key: impl std::borrow::Borrow<filament_exact::NodeKey>) -> CheckedNodeId {
    fsl_semantics::check::wire_id::structural_id(key.borrow())
}

impl TimedNodeMetadata {
    fn from_node(node: &CheckedSemanticNodeV2) -> Self {
        Self {
            node_id: node.node_id.clone(),
            schema_version: node.schema_version.as_ref().into(),
            semantic_type: node.semantic_type.clone(),
            dependencies: node.dependencies.clone(),
            occurrences: node.occurrences.clone(),
            recursion_group: node.recursion_group.as_deref().map(Into::into),
            declaration: node.declaration.clone(),
            owner: node.owner.clone(),
        }
    }

    fn node(&self, form: TimedModelForm, body: CheckedTerm) -> CheckedSemanticNodeV2 {
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: self.node_id.clone(),
            schema_version: self.schema_version.as_ref().into(),
            node_tag: CheckedNodeTag::TimedModel.as_wire().into(),
            semantic_form: form.as_wire().into(),
            semantic_type: self.semantic_type.clone(),
            dependencies: self.dependencies.clone(),
            occurrences: self.occurrences.clone(),
            recursion_group: self.recursion_group.as_deref().map(Into::into),
            declaration: self.declaration.clone(),
            owner: self.owner.clone(),
            body,
        }
    }
}

fn write_source(source: &CheckedTimeSource, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let mut fields = vec![
        binding_term("kind", text_literal(&types.text, source.kind.as_wire())),
        binding_term("unit", reference_term(&source.unit)),
    ];
    if let (Some(model), Some(operation), Some(period), Some(period_type)) = (
        &source.model,
        &source.operation,
        &source.period,
        &source.period_type,
    ) {
        fields.extend([
            binding_term("model", reference_term(model)),
            binding_term("operation", reference_term(operation)),
            binding_term(
                "period",
                CheckedTerm::literal_rational(period_type.clone(), period.as_str()),
            ),
        ]);
    }
    source
        .metadata
        .node(TimedModelForm::Source, aggregate_term(fields))
}

fn write_place(
    place: &CheckedClockPlace,
    types: &TimedLiteralTypes,
) -> Result<CheckedSemanticNodeV2, TimedModelError> {
    let path = place
        .path
        .iter()
        .map(|step| -> Result<CheckedTerm, TimedModelError> {
            Ok(match step {
                ClockPathStep::Field(name) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "field")),
                    binding_term("name", text_literal(&types.text, name)),
                ]),
                ClockPathStep::Tuple(index) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "tuple")),
                    binding_term("index", integer_literal(types, *index)?),
                ]),
                ClockPathStep::Union(case) => aggregate_term(vec![
                    binding_term("kind", text_literal(&types.text, "union")),
                    binding_term("case", text_literal(&types.text, case)),
                ]),
                ClockPathStep::Slot {
                    collection,
                    selector,
                    minimum,
                    maximum,
                } => {
                    let selector = reference_term(selector);
                    let maximum = match maximum {
                        Some(value) => integer_literal(types, *value)?,
                        None => text_literal(&types.text, "unbounded"),
                    };
                    aggregate_term(vec![
                        binding_term("kind", text_literal(&types.text, "slot")),
                        binding_term("collection", text_literal(&types.text, collection)),
                        binding_term("selector", selector),
                        binding_term("minimum", integer_literal(types, *minimum)?),
                        binding_term("maximum", maximum),
                    ])
                }
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let resolved_path = place
        .resolved_path
        .iter()
        .map(|step| -> Result<CheckedTerm, TimedModelError> {
            Ok(aggregate_term(vec![
                binding_term("path_step", integer_literal(types, step.path_step)?),
                binding_term(
                    "declaring_type",
                    text_literal(&types.text, &step.declaring_type),
                ),
                binding_term(
                    "member_identity",
                    text_literal(&types.text, &step.member_identity),
                ),
                binding_term("member_type", text_literal(&types.text, &step.member_type)),
                binding_term(
                    "collection_kind",
                    text_literal(&types.text, &step.collection_kind),
                ),
                binding_term("minimum", text_literal(&types.text, &step.minimum)),
                binding_term("maximum", text_literal(&types.text, &step.maximum)),
            ]))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(place.metadata.node(
        TimedModelForm::Place,
        aggregate_term(vec![
            binding_term("model", reference_term(&place.model)),
            binding_term("path", aggregate_term(path)),
            binding_term("resolved_path", aggregate_term(resolved_path)),
        ]),
    ))
}

fn write_reset(reset: &ClockResetNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let value = binding_term(
        "value",
        CheckedTerm::literal_quantity(reset.value_type.clone(), reset.value.as_str()),
    );
    let operation = binding_term("operation", reference_term(&reset.operation));
    let members = match &reset.target {
        CheckedResetTarget::Place {
            place,
            owner,
            slots,
            binders,
            condition,
        } => vec![
            binding_term("kind", text_literal(&types.text, "place")),
            operation,
            binding_term("place", reference_term(place)),
            binding_term("owner", reference_term(owner)),
            binding_term("slots", reference_terms(slots)),
            binding_term("binders", reference_terms(binders)),
            binding_term("condition", reference_term(condition)),
            value,
        ]
        .into_iter()
        .chain(point_anchor_term(reset.point_anchor.as_ref()))
        .collect(),
        CheckedResetTarget::Parameter { parameter } => vec![
            binding_term("kind", text_literal(&types.text, "parameter")),
            operation,
            binding_term("parameter", text_literal(&types.text, parameter)),
            value,
        ]
        .into_iter()
        .chain(point_anchor_term(reset.point_anchor.as_ref()))
        .collect(),
    };
    reset
        .metadata
        .node(TimedModelForm::Reset, aggregate_term(members))
}

fn write_guard(guard: &ClockGuardNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    let parts = guard
        .parts
        .iter()
        .map(|part| {
            let binders = (!part.binders.is_empty())
                .then(|| binding_term("binders", reference_terms(&part.binders)));
            let quantifier = part.quantifier.map(|quantifier| {
                let spelling = match quantifier {
                    CheckedGuardQuantifier::Each => "each",
                    CheckedGuardQuantifier::Some => "some",
                };
                binding_term("quantifier", text_literal(&types.text, spelling))
            });
            aggregate_term(
                std::iter::once(binding_term("predicate", reference_term(&part.predicate)))
                    .chain(binders)
                    .chain(quantifier)
                    .chain(part.constraints.iter().map(reference_term))
                    .collect(),
            )
        })
        .collect();
    guard.metadata.node(
        TimedModelForm::Guard,
        aggregate_term(
            [
                binding_term("operation", reference_term(&guard.operation)),
                binding_term("parts", aggregate_term(parts)),
            ]
            .into_iter()
            .chain(point_anchor_term(guard.point_anchor.as_ref()))
            .collect(),
        ),
    )
}

/// FSpec FR-322-AC-454: the final `point_anchor` binding of a point-bound
/// `clock_guard` or `clock_reset`, none for a point-free one.
fn point_anchor_term(anchor: Option<&CheckedNodeId>) -> Option<CheckedTerm> {
    anchor.map(|anchor| binding_term("point_anchor", reference_term(anchor)))
}

fn write_invariant(invariant: &TimeInvariantNode) -> CheckedSemanticNodeV2 {
    let binders = (!invariant.binders.is_empty())
        .then(|| binding_term("binders", reference_terms(&invariant.binders)));
    invariant.metadata.node(
        TimedModelForm::Invariant,
        aggregate_term(
            std::iter::once(binding_term(
                "predicate",
                reference_term(&invariant.predicate),
            ))
            .chain(binders)
            .chain(std::iter::once(binding_term(
                "bounds",
                reference_terms(&invariant.bounds),
            )))
            .collect(),
        ),
    )
}

fn write_urgency(urgency: &UrgencyNode, types: &TimedLiteralTypes) -> CheckedSemanticNodeV2 {
    match urgency {
        UrgencyNode::When {
            metadata,
            predicate,
        } => metadata.node(
            TimedModelForm::Urgency,
            aggregate_term(vec![
                binding_term("kind", text_literal(&types.text, "when")),
                binding_term("predicate", reference_term(predicate)),
            ]),
        ),
        UrgencyNode::Operation {
            metadata,
            model,
            operation_name,
        } => metadata.node(
            TimedModelForm::Urgency,
            aggregate_term(vec![
                binding_term("kind", text_literal(&types.text, "operation")),
                binding_term("model", reference_term(model)),
                binding_term("operation_name", text_literal(&types.text, operation_name)),
            ]),
        ),
    }
}

fn write_constraint(
    constraint: &ClockConstraintNode,
    types: &TimedLiteralTypes,
) -> CheckedSemanticNodeV2 {
    let tail = [
        binding_term(
            "comparison",
            text_literal(&types.text, constraint.comparison.as_wire()),
        ),
        binding_term(
            "bound",
            CheckedTerm::literal_quantity(constraint.bound_type.clone(), constraint.bound.as_str()),
        ),
    ];
    let head = match &constraint.target {
        CheckedConstraintTarget::Place {
            place,
            owner,
            slots,
        } => vec![
            binding_term("kind", text_literal(&types.text, "place")),
            binding_term("place", reference_term(place)),
            binding_term("owner", reference_term(owner)),
            binding_term("slots", reference_terms(slots)),
        ],
        CheckedConstraintTarget::Parameter {
            operation,
            parameter,
        } => vec![
            binding_term("kind", text_literal(&types.text, "parameter")),
            binding_term("operation", reference_term(operation)),
            binding_term("parameter", text_literal(&types.text, parameter)),
        ],
    };
    constraint.metadata.node(
        TimedModelForm::Constraint,
        aggregate_term(head.into_iter().chain(tail).collect()),
    )
}

fn write_root(model: &TimedModelNodes) -> CheckedSemanticNodeV2 {
    let references =
        |ids: Vec<&CheckedNodeId>| aggregate_term(ids.into_iter().map(reference_term).collect());
    model.metadata.node(
        TimedModelForm::Model,
        aggregate_term(vec![
            binding_term("model", reference_term(&model.model)),
            binding_term("time_dimension", reference_term(&model.time_dimension)),
            binding_term("source", reference_term(&model.source.metadata.node_id)),
            binding_term(
                "clock_places",
                references(
                    model
                        .clock_places
                        .iter()
                        .map(|place| &place.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "resets",
                references(
                    model
                        .resets
                        .iter()
                        .map(|reset| &reset.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "guards",
                references(
                    model
                        .guards
                        .iter()
                        .map(|guard| &guard.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "invariants",
                references(
                    model
                        .invariants
                        .iter()
                        .map(|item| &item.metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "urgencies",
                references(
                    model
                        .urgencies
                        .iter()
                        .map(urgency_metadata)
                        .map(|metadata| &metadata.node_id)
                        .collect(),
                ),
            ),
            binding_term(
                "constraints",
                references(
                    model
                        .constraints
                        .iter()
                        .map(|constraint| &constraint.metadata.node_id)
                        .collect(),
                ),
            ),
        ]),
    )
}

fn urgency_metadata(urgency: &UrgencyNode) -> &TimedNodeMetadata {
    match urgency {
        UrgencyNode::When { metadata, .. } | UrgencyNode::Operation { metadata, .. } => metadata,
    }
}

fn reference_term(id: &CheckedNodeId) -> CheckedTerm {
    CheckedTerm::reference(id.clone())
}

fn reference_terms(ids: &[CheckedNodeId]) -> CheckedTerm {
    aggregate_term(ids.iter().map(reference_term).collect())
}

fn binding_term(name: &str, value: CheckedTerm) -> CheckedTerm {
    CheckedTerm::binding(name, value)
}

fn aggregate_term(members: Vec<CheckedTerm>) -> CheckedTerm {
    CheckedTerm::aggregate(members)
}

fn text_literal(type_id: &CheckedNodeId, value: &str) -> CheckedTerm {
    CheckedTerm::literal_text(type_id.clone(), value)
}

fn integer_literal(types: &TimedLiteralTypes, value: u64) -> Result<CheckedTerm, TimedModelError> {
    let type_id = types
        .integer
        .as_ref()
        .ok_or(TimedModelError::TimedModelNeedsAnIntegerLiteralTypeToWriteThisClockPath)?;
    Ok(CheckedTerm::literal_integer(type_id.clone(), value))
}

fn project_root(
    root: &CheckedSemanticNodeV2,
    nodes: &BTreeMap<CheckedNodeId, &CheckedSemanticNodeV2>,
    literal_types: &TimedLiteralTypes,
) -> Result<TimedModelNodes, TimedModelError> {
    let body = &root.body;
    let model = reference(binding(body, "model")?)?;
    let time_dimension = reference(binding(body, "time_dimension")?)?;
    let source_node = referenced_node(binding(body, "source")?, nodes)?;
    let source = project_source(source_node)?;
    let clock_places = reference_list(binding(body, "clock_places")?)?
        .into_iter()
        .map(|id| project_place(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    let resets = reference_list(binding(body, "resets")?)?
        .into_iter()
        .map(|id| project_reset(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    let guards = reference_list(binding(body, "guards")?)?
        .into_iter()
        .map(|id| project_guard(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    let invariants = reference_list(binding(body, "invariants")?)?
        .into_iter()
        .map(|id| project_invariant(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    let urgencies = reference_list(binding(body, "urgencies")?)?
        .into_iter()
        .map(|id| project_urgency(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    let constraints = reference_list(binding(body, "constraints")?)?
        .into_iter()
        .map(|id| project_constraint(referenced_node_by_id(&id, nodes)?))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(TimedModelNodes {
        metadata: TimedNodeMetadata::from_node(root),
        model,
        time_dimension,
        source,
        clock_places,
        resets,
        guards,
        invariants,
        urgencies,
        constraints,
        literal_types: literal_types.clone(),
    })
}

// Intake proof: time_source_intake_is_total_and_preserves_dense_and_tick_wire.
// The wire literal is consumed once into CheckedTimeSourceKind; unknown or
// mistyped payloads refuse instead of escaping as a dispatch string.
#[ix_trace_rs::string_edge]
fn project_source(node: &CheckedSemanticNodeV2) -> Result<CheckedTimeSource, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Source) {
        return Err(TimedModelError::TimedSourceReferenceHasWrongForm);
    }
    let body = &node.body;
    let kind = literal_text(binding(body, "kind")?)?;
    let unit = reference(binding(body, "unit")?)?;
    let (kind, model, operation, period) = match kind {
        "tick" => (
            CheckedTimeSourceKind::Tick,
            Some(reference(binding(body, "model")?)?),
            Some(reference(binding(body, "operation")?)?),
            Some(normalized_rational(literal_string(binding(
                body, "period",
            )?)?)?),
        ),
        "dense" => (CheckedTimeSourceKind::Dense, None, None, None),
        _ => return Err(TimedModelError::UnknownTimedSourceKind),
    };
    Ok(CheckedTimeSource {
        metadata: TimedNodeMetadata::from_node(node),
        kind,
        unit,
        model,
        operation,
        period,
        period_type: if binding(body, "period").is_ok() {
            Some(literal_type(binding(body, "period")?)?)
        } else {
            None
        },
    })
}

fn project_place(node: &CheckedSemanticNodeV2) -> Result<CheckedClockPlace, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Place) {
        return Err(TimedModelError::ClockPlaceReferenceHasWrongForm);
    }
    let body = &node.body;
    let path_value = binding(body, "path")?;
    let path = aggregate(path_value)?
        .iter()
        .map(project_path_step)
        .collect::<Result<Vec<_>, _>>()?;
    let resolved_path = aggregate(binding(body, "resolved_path")?)?
        .iter()
        .map(project_resolved_step)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(CheckedClockPlace {
        metadata: TimedNodeMetadata::from_node(node),
        path,
        resolved_path,
        model: reference(binding(body, "model")?)?,
    })
}

// Intake proof: clock_path_intake_is_total_for_each_closed_step_and_rejects_unknown_or_mistyped.
// Every accepted wire kind becomes a ClockPathStep variant; unknown kinds refuse.
#[ix_trace_rs::string_edge]
fn project_path_step(value: &CheckedTerm) -> Result<ClockPathStep, TimedModelError> {
    let kind = literal_text(binding(value, "kind")?)?;
    match kind {
        "field" => Ok(ClockPathStep::Field(
            literal_text(binding(value, "name")?)?.to_owned(),
        )),
        "tuple" => Ok(ClockPathStep::Tuple(literal_u64(binding(value, "index")?)?)),
        "union" => Ok(ClockPathStep::Union(
            literal_text(binding(value, "case")?)?.to_owned(),
        )),
        "slot" => {
            // The selector is symbolic; an index literal is no template
            // step (FSpec FR-322-AC-148).
            let selector = reference(binding(value, "selector")?)?;
            let maximum_value = binding(value, "maximum")?;
            let maximum = if literal_text(maximum_value).ok() == Some("unbounded") {
                None
            } else {
                Some(literal_u64(maximum_value)?)
            };
            Ok(ClockPathStep::Slot {
                collection: literal_text(binding(value, "collection")?)?.to_owned(),
                selector,
                minimum: literal_u64(binding(value, "minimum")?)?,
                maximum,
            })
        }
        _ => Err(TimedModelError::UnknownClockPathStep),
    }
}

fn project_resolved_step(value: &CheckedTerm) -> Result<ResolvedClockPathStep, TimedModelError> {
    Ok(ResolvedClockPathStep {
        path_step: literal_u64(binding(value, "path_step")?)?,
        declaring_type: literal_text(binding(value, "declaring_type")?)?.to_owned(),
        member_identity: literal_text(binding(value, "member_identity")?)?.to_owned(),
        member_type: literal_text(binding(value, "member_type")?)?.to_owned(),
        collection_kind: literal_text(binding(value, "collection_kind")?)?.to_owned(),
        minimum: literal_text(binding(value, "minimum")?)?.to_owned(),
        maximum: literal_text(binding(value, "maximum")?)?.to_owned(),
    })
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// The `kind` word is consumed once into CheckedResetTarget; an unknown kind
// refuses.
#[ix_trace_rs::string_edge]
fn project_reset(node: &CheckedSemanticNodeV2) -> Result<ClockResetNode, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Reset) {
        return Err(TimedModelError::ClockResetReferenceHasWrongForm);
    }
    let body = &node.body;
    let target = match literal_text(binding(body, "kind")?)? {
        "place" => CheckedResetTarget::Place {
            place: reference(binding(body, "place")?)?,
            owner: reference(binding(body, "owner")?)?,
            slots: reference_list(binding(body, "slots")?)?,
            binders: reference_list(binding(body, "binders")?)?,
            condition: reference(binding(body, "condition")?)?,
        },
        "parameter" => CheckedResetTarget::Parameter {
            parameter: literal_text(binding(body, "parameter")?)?.to_owned(),
        },
        _ => return Err(TimedModelError::UnknownClockResetKind),
    };
    Ok(ClockResetNode {
        metadata: TimedNodeMetadata::from_node(node),
        operation: reference(binding(body, "operation")?)?,
        target,
        value: normalized_rational(literal_string(binding(body, "value")?)?)?,
        value_type: literal_type(binding(body, "value")?)?,
        point_anchor: optional_binding(body, "point_anchor")
            .map(reference)
            .transpose()?,
    })
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// A part's leading binding must be `predicate`; any other name refuses.
#[ix_trace_rs::string_edge]
fn project_guard(node: &CheckedSemanticNodeV2) -> Result<ClockGuardNode, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Guard) {
        return Err(TimedModelError::ClockGuardReferenceHasWrongForm);
    }
    let body = &node.body;
    let parts = aggregate(binding(body, "parts")?)?
        .iter()
        .map(|part| {
            let members = aggregate(part)?;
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
                    (reference_list(value)?, rest)
                }
                _ => (Vec::new(), remaining),
            };
            let (quantifier, constraints) = match remaining.split_first() {
                Some((CheckedTerm::Binding { name, value, .. }, rest))
                    if name.as_ref() == "quantifier" =>
                {
                    let quantifier = match literal_text(value)? {
                        "each" => CheckedGuardQuantifier::Each,
                        "some" => CheckedGuardQuantifier::Some,
                        _ => return Err(TimedModelError::AGuardPartHasAnUnknownQuantifier),
                    };
                    (Some(quantifier), rest)
                }
                _ => (None, remaining),
            };
            if quantifier.is_some() && (binders.is_empty() || constraints.is_empty()) {
                return Err(TimedModelError::AFamilyGuardPartNeedsBindersAndConstraints);
            }
            Ok(CheckedGuardPart {
                predicate: reference(value)?,
                binders,
                quantifier,
                constraints: constraints
                    .iter()
                    .map(reference)
                    .collect::<Result<_, _>>()?,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ClockGuardNode {
        metadata: TimedNodeMetadata::from_node(node),
        operation: reference(binding(body, "operation")?)?,
        parts,
        point_anchor: optional_binding(body, "point_anchor")
            .map(reference)
            .transpose()?,
    })
}

fn project_invariant(node: &CheckedSemanticNodeV2) -> Result<TimeInvariantNode, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Invariant) {
        return Err(TimedModelError::TimeInvariantReferenceHasWrongForm);
    }
    let body = &node.body;
    let binders = optional_binding(body, "binders")
        .map(reference_list)
        .transpose()?
        .unwrap_or_default();
    Ok(TimeInvariantNode {
        metadata: TimedNodeMetadata::from_node(node),
        predicate: reference(binding(body, "predicate")?)?,
        binders,
        bounds: reference_list(binding(body, "bounds")?)?,
    })
}

// Intake proof: urgency_intake_is_total_and_preserves_both_variants_or_refuses_unknown.
// No wire kind escapes the UrgencyNode variant conversion.
#[ix_trace_rs::string_edge]
fn project_urgency(node: &CheckedSemanticNodeV2) -> Result<UrgencyNode, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Urgency) {
        return Err(TimedModelError::UrgencyReferenceHasWrongForm);
    }
    let body = &node.body;
    match literal_text(binding(body, "kind")?)? {
        "when" => Ok(UrgencyNode::When {
            metadata: TimedNodeMetadata::from_node(node),
            predicate: reference(binding(body, "predicate")?)?,
        }),
        "operation" => Ok(UrgencyNode::Operation {
            metadata: TimedNodeMetadata::from_node(node),
            model: reference(binding(body, "model")?)?,
            operation_name: literal_text(binding(body, "operation_name")?)?.to_owned(),
        }),
        _ => Err(TimedModelError::UnknownUrgencyKind),
    }
}

// Intake proof: clause_intake_is_total_and_round_trips_the_clause_fixture.
// The `kind` word is consumed once into CheckedConstraintTarget and the
// comparison once into ClockComparison; unknown words refuse.
#[ix_trace_rs::string_edge]
fn project_constraint(
    node: &CheckedSemanticNodeV2,
) -> Result<ClockConstraintNode, TimedModelError> {
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Constraint) {
        return Err(TimedModelError::ClockConstraintReferenceHasWrongForm);
    }
    let body = &node.body;
    let target = match literal_text(binding(body, "kind")?)? {
        "place" => CheckedConstraintTarget::Place {
            place: reference(binding(body, "place")?)?,
            owner: reference(binding(body, "owner")?)?,
            slots: reference_list(binding(body, "slots")?)?,
        },
        "parameter" => CheckedConstraintTarget::Parameter {
            operation: reference(binding(body, "operation")?)?,
            parameter: literal_text(binding(body, "parameter")?)?.to_owned(),
        },
        _ => return Err(TimedModelError::UnknownClockConstraintKind),
    };
    Ok(ClockConstraintNode {
        metadata: TimedNodeMetadata::from_node(node),
        target,
        comparison: ClockComparison::from_wire(literal_text(binding(body, "comparison")?)?)
            .ok_or(TimedModelError::UnknownClockComparison)?,
        bound: normalized_rational(literal_string(binding(body, "bound")?)?)?,
        bound_type: literal_type(binding(body, "bound")?)?,
    })
}

fn referenced_node<'a>(
    value: &CheckedTerm,
    nodes: &'a BTreeMap<CheckedNodeId, &'a CheckedSemanticNodeV2>,
) -> Result<&'a CheckedSemanticNodeV2, TimedModelError> {
    let id = reference(value)?;
    referenced_node_by_id(&id, nodes)
}

fn referenced_node_by_id<'a>(
    id: &CheckedNodeId,
    nodes: &'a BTreeMap<CheckedNodeId, &'a CheckedSemanticNodeV2>,
) -> Result<&'a CheckedSemanticNodeV2, TimedModelError> {
    nodes
        .get(id)
        .copied()
        .ok_or(TimedModelError::AdmittedTimedModelEdgeIsAbsent)
}

fn binding<'a>(value: &'a CheckedTerm, name: &str) -> Result<&'a CheckedTerm, TimedModelError> {
    aggregate(value)?
        .iter()
        .find_map(|member| match member {
            CheckedTerm::Binding {
                name: member_name,
                value,
                ..
            } if member_name.as_ref() == name => Some(value.as_ref()),
            _ => None,
        })
        .ok_or(TimedModelError::AdmittedTimedModelBindingIsAbsent)
}

fn optional_binding<'a>(value: &'a CheckedTerm, name: &str) -> Option<&'a CheckedTerm> {
    aggregate(value)
        .ok()?
        .iter()
        .find_map(|member| match member {
            CheckedTerm::Binding {
                name: member_name,
                value,
                ..
            } if member_name.as_ref() == name => Some(value.as_ref()),
            _ => None,
        })
}

fn aggregate(value: &CheckedTerm) -> Result<&[CheckedTerm], TimedModelError> {
    match value {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotAnAggregate),
    }
}

fn reference(value: &CheckedTerm) -> Result<CheckedNodeId, TimedModelError> {
    match value {
        CheckedTerm::Reference { target } => Ok(target.clone()),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotAReference),
    }
}

fn reference_list(value: &CheckedTerm) -> Result<Vec<CheckedNodeId>, TimedModelError> {
    aggregate(value)?.iter().map(reference).collect()
}

fn literal_text(value: &CheckedTerm) -> Result<&str, TimedModelError> {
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

fn literal_string(value: &CheckedTerm) -> Result<&str, TimedModelError> {
    match value {
        CheckedTerm::Literal { value, .. } => value
            .as_str()
            .ok_or(TimedModelError::LiteralStringIsMalformed),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotALiteral),
    }
}

fn literal_type(value: &CheckedTerm) -> Result<CheckedNodeId, TimedModelError> {
    match value {
        CheckedTerm::Literal { type_id, .. } => Ok(type_id.clone()),
        _ => Err(TimedModelError::AdmittedTimedModelTermIsNotALiteral),
    }
}

fn literal_u64(value: &CheckedTerm) -> Result<u64, TimedModelError> {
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

fn normalized_rational(value: &str) -> Result<String, TimedModelError> {
    let (numerator, denominator) = value.split_once('/').unwrap_or((value, "1"));
    let numerator =
        Integer::from_str(numerator).map_err(|_| TimedModelError::RationalNumeratorIsMalformed)?;
    let denominator = Integer::from_str(denominator)
        .map_err(|_| TimedModelError::RationalDenominatorIsMalformed)?;
    let rational = Rational::new(numerator, denominator)
        .map_err(|_| TimedModelError::RationalDenominatorIsZero)?;
    Ok(format!(
        "{}/{}",
        rational.numerator(),
        rational.denominator()
    ))
}

fn find_literal_type(
    nodes: &BTreeMap<CheckedNodeId, &CheckedSemanticNodeV2>,
    kind: &str,
) -> Option<CheckedNodeId> {
    nodes
        .values()
        .find_map(|node| crate::term_scan::first_literal_type(&node.body, kind))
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
        crate::checked_v2::tests::admitted_fixture_graph(fixture, None).0
    }

    /// FSpec FR-322-AC-261, FR-322-AC-266 (TC-367 CK-32): the clause
    /// fixture's closed forms, every clause in both kinds, reconstruct as
    /// one typed model, and the writer gives back every timed node of the
    /// fixture exactly; an unknown kind or comparison word refuses.
    #[ix_trace_rs::trace("FSpec-FR-322-AC-261", "FSpec-FR-322-AC-266")]
    #[test]
    fn clause_intake_is_total_and_round_trips_the_clause_fixture() {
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
        let written = model.write_nodes().expect("the clause model writes");
        let timed: Vec<&CheckedSemanticNodeV2> = nodes
            .iter()
            .filter(|node| node.node_tag.as_ref() == "timed_model")
            .collect();
        assert_eq!(written.len(), timed.len());
        for node in &written {
            let published = timed
                .iter()
                .find(|published| published.node_id == node.node_id)
                .unwrap_or_else(|| panic!("{} is a published node", node.semantic_form));
            assert_eq!(
                serde_json::to_value(node).unwrap(),
                serde_json::to_value(published).unwrap(),
                "{} round trips",
                node.semantic_form
            );
        }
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
        let types = TimedLiteralTypes {
            text: text_type.clone(),
            integer: None,
        };
        assert_eq!(write_source(&projected, &types).body, tick.body);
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
        let integer_type = || {
            checked_id(
                fsl_semantics::check::builtin_integer_type_key(&source.node_id.package)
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
