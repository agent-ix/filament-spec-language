// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-640, FSL FR-740: the checked random parameters, workloads and delays
//! written as `probabilistic` nodes of the checked-package/v2 graph.
//!
//! A node's identity is `["probabilistic", form, operand...]` in the unit's
//! package: the model type's node, the operation and parameter (or the
//! workload's name), and the canonical spelling of the node's values and
//! weights, so a changed weight or support value changes the identity
//! (FSpec FR-640-AC-3). Each node holds the one `declaration` occurrence of its
//! declaration's label span, and the nodes are appended in node-id order, so
//! neither the order the unit declares them in nor the order a workload
//! writes its weights in reaches the bytes.

use filament_checked::key::DeclarationKey;
use filament_contract_model::{
    CheckedLiteralValue, CheckedNodeId, CheckedNodeOwner, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRegion, CheckedTerm, LiteralKind,
};
use fsl_semantics::check::BuiltinScalar;

use crate::wire_id::StructuralIds;
use filament_checked::model::probabilistic::{
    CheckedDelay, CheckedRandomParameter, CheckedReward, DelayDistribution, ProbForm, ProbScheduler,
};
use filament_checked::model::task::Workload;
use filament_exact::{Bounds, NodeKey, Rational, Stop, StorageBudget, UnitId, Value};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    claim_declaration_location, claim_reads, claim_reward_read, declaration_location,
    delay_node_key, random_parameter_node_key, reward_node_key, workload_model_node_key,
    workload_node_key, ClaimReadFault, ProbabilisticFeature, SchedulerRead, Statement,
};
use ix_trace_rs::implements;
use std::collections::HashMap;
use std::marker::PhantomData;

use super::{
    body_reference_targets, checked_literal_json, claim_aggregate, claim_binding, node_id,
    node_index::WrittenGraph, source_artifact, Admission, CheckedNodeTag, EmitRefusal, Location,
    GRAPH_V2,
};

/// A written node with its declaration occurrence's `region`.
struct Pending {
    node: CheckedSemanticNodeV2,
    region: CheckedSourceRegion,
}

/// Write a `probabilistic` node for each checked random parameter, workload,
/// delay and reward of `graph`, with its source-map entry.
///
/// # Errors
///
/// A declaration that cannot be written refuses with its feature, its name
/// and the declaration's region.
pub(super) fn append_probabilistic_nodes(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    let model = graph.checked().probabilistic_model();
    let mut package = WrittenGraph::new(nodes, source_map);
    let mut dense = DenseUnits::default();
    let mut pending = Vec::new();
    for random in model.random_parameters() {
        pending.push(random_parameter_node(
            ids,
            graph,
            &mut package,
            random,
            bounds,
            storage,
        )?);
    }
    for workload in model.workloads() {
        pending.push(workload_node(
            ids,
            graph,
            &mut package,
            workload,
            bounds,
            storage,
        )?);
    }
    for delay in model.delays() {
        pending.push(delay_node(
            ids,
            graph,
            &mut package,
            &mut dense,
            delay,
            Admission { bounds, storage },
        )?);
    }
    for reward in model.rewards() {
        pending.push(reward_node(
            ids,
            graph,
            &mut package,
            reward,
            bounds,
            storage,
        )?);
    }
    pending.sort_by(|left, right| left.node.node_id.cmp(&right.node.node_id));
    for Pending { node, region } in pending {
        let entry = CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: node.node_id.clone(),
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
            regions: vec![region],
        };
        package.push(node, entry);
    }
    Ok(())
}

/// The refusal of a declaration of `feature` named `declaration`, located at
/// `region`.
fn refusal(
    graph: &SourceCheckedGraph,
    feature: ProbabilisticFeature,
    declaration: String,
    location: &Location,
) -> EmitRefusal {
    match graph.region(location) {
        Some(region) => fsl_package_base::EmitRefusal::ProbabilisticModelNotEmitted {
            declaration,
            feature,
            profile: graph.header_layers().last().map(|layer| layer.identity()),
            region,
        },
        None => fsl_package_base::EmitRefusal::SourceMapInvariant,
    }
}

fn text_literal(type_id: &CheckedNodeId, value: &str) -> Result<CheckedTerm, EmitRefusal> {
    literal(type_id, LiteralKind::Text, &value)
}

fn literal(
    type_id: &CheckedNodeId,
    kind: LiteralKind,
    value: &impl serde::Serialize,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Literal {
        type_id: type_id.clone(),
        value_kind: kind,
        value: checked_literal_json(value)?,
    })
}

/// An exact weight: the FR-205 canonical spelling `n` or `n/d` of a reduced
/// rational.
fn weight_literal(
    rational_type: &CheckedNodeId,
    weight: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    literal(
        rational_type,
        LiteralKind::Rational,
        &spelling(weight, bounds, storage)?,
    )
}

fn spelling(value: &Rational, bounds: &Bounds, storage: &StorageBudget) -> Result<String, Stop> {
    let numerator = value.numerator().to_decimal_text(bounds, storage)?;
    if value.is_integer() {
        return Ok(numerator.as_str().into());
    }
    let denominator = value.denominator().to_decimal_text(bounds, storage)?;
    Ok(format!("{}/{}", numerator.as_str(), denominator.as_str()))
}

fn reference(target: CheckedNodeId) -> CheckedTerm {
    CheckedTerm::Reference { target }
}

/// The key and node of the model object type `declaration` names, when the
/// graph holds its node.
fn model_node(
    ids: &StructuralIds,
    package_name: &str,
    package: &mut WrittenGraph<'_>,
    declaration: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(NodeKey, CheckedNodeId)>, Stop> {
    let Some(key) =
        fsl_semantics::model::key::declaring_node_key(declaration, package_name, bounds, storage)?
    else {
        return Ok(None);
    };
    let id = node_id(ids, &key);
    Ok(package.holds(&id).then_some((key, id)))
}

/// The built-in scalar type node of `form`, written beside the declaration
/// when the graph holds none.
fn scalar_type(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    package: &mut WrittenGraph<'_>,
    scalar: BuiltinScalar,
    region: &CheckedSourceRegion,
    admission: Admission<'_>,
) -> Result<CheckedNodeId, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let form = scalar.form();
    let key = fsl_semantics::check::builtin_scalar_type_key(
        graph.checked().package_name(),
        scalar,
        bounds,
        storage,
    )?;
    let id = node_id(ids, key);
    package.push_scalar_type(&id, form, region);
    Ok(id)
}

fn node(
    ids: &StructuralIds,
    form: &str,
    key: &NodeKey,
    body: CheckedTerm,
) -> CheckedSemanticNodeV2 {
    let id = node_id(ids, key);
    CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: id.clone(),
        schema_version: GRAPH_V2.into(),
        node_tag: CheckedNodeTag::Probabilistic.as_wire().into(),
        semantic_form: form.into(),
        semantic_type: id,
        dependencies: body_reference_targets(&body),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner: None,
        body,
    }
}

fn region_of(
    graph: &SourceCheckedGraph,
    location: &Location,
) -> Result<CheckedSourceRegion, EmitRefusal> {
    let region = graph
        .region(location)
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    Ok(CheckedSourceRegion {
        source: source_artifact(region.source()),
        start: region.start(),
        end: region.end(),
    })
}

fn random_parameter_node(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    package: &mut WrittenGraph<'_>,
    random: &CheckedRandomParameter,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Pending, EmitRefusal> {
    let operation = random.operation();
    let name = format!("{}({})", operation.name(), random.parameter());
    let location = declaration_location(random.declared());
    let unwritable = || {
        refusal(
            graph,
            ProbabilisticFeature::RandomParameter,
            name.clone(),
            &location,
        )
    };
    let region = region_of(graph, &location)?;
    let (_, declaring) = model_node(
        ids,
        graph.checked().package_name(),
        package,
        operation.declaring_key().ok_or_else(unwritable)?,
        bounds,
        storage,
    )?
    .ok_or_else(unwritable)?;
    let key = random_parameter_node_key(random, graph.checked().package_name(), bounds, storage)?
        .ok_or_else(unwritable)?;
    let text = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Text,
        &region,
        Admission { bounds, storage },
    )?;
    let rational = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Rational,
        &region,
        Admission { bounds, storage },
    )?;
    let mut rows = Vec::with_capacity(random.support().len());
    for support in random.support() {
        let value = match &support.value().0 {
            Value::Boolean(value) => {
                let type_id = scalar_type(
                    ids,
                    graph,
                    package,
                    BuiltinScalar::Boolean,
                    &region,
                    Admission { bounds, storage },
                )?;
                literal(&type_id, LiteralKind::Boolean, &value)?
            }
            Value::Integer(value) => {
                let type_id = scalar_type(
                    ids,
                    graph,
                    package,
                    BuiltinScalar::Integer,
                    &region,
                    Admission { bounds, storage },
                )?;
                literal(
                    &type_id,
                    LiteralKind::Integer,
                    &value.to_decimal_text(bounds, storage)?.as_str(),
                )?
            }
            Value::Rational(value) => literal(
                &rational,
                LiteralKind::Rational,
                &spelling(value, bounds, storage)?,
            )?,
            Value::Text(value) => text_literal(&text, value.retained())?,
            Value::Quantity(value) => {
                let unit = match value.unit() {
                    UnitId::Declared(key) => node_id(ids, key),
                    UnitId::Compound(_) => return Err(unwritable()),
                };
                if !package.holds(&unit) {
                    return Err(unwritable());
                }
                literal(
                    &unit,
                    LiteralKind::Quantity,
                    &spelling(value.magnitude(), bounds, storage)?,
                )?
            }
            Value::Enum(member) => {
                let owner = node_id(ids, member.variant().owner());
                if !package.holds(&owner) {
                    return Err(unwritable());
                }
                literal(&owner, LiteralKind::Enum, &member.variant().case())?
            }
            _ => return Err(unwritable()),
        };
        rows.push(claim_aggregate(vec![
            claim_binding("value", value),
            claim_binding(
                "weight",
                weight_literal(&rational, support.weight(), bounds, storage)?,
            ),
        ]));
    }
    let body = claim_aggregate(vec![
        claim_binding("declaring", reference(declaring)),
        claim_binding("operation", text_literal(&text, operation.name())?),
        claim_binding("parameter", text_literal(&text, random.parameter())?),
        claim_binding("support", claim_aggregate(rows)),
    ]);
    Ok(Pending {
        node: node(ids, "random_parameter", &key, body),
        region,
    })
}

#[implements("FR-740-AC-9")]
fn workload_node(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    package: &mut WrittenGraph<'_>,
    workload: &Workload,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Pending, EmitRefusal> {
    let location = declaration_location(workload.declared());
    let unwritable = || {
        refusal(
            graph,
            ProbabilisticFeature::Workload,
            workload.name().to_owned(),
            &location,
        )
    };
    let region = region_of(graph, &location)?;
    let text = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Text,
        &region,
        Admission { bounds, storage },
    )?;
    let rational = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Rational,
        &region,
        Admission { bounds, storage },
    )?;
    let model_key =
        workload_model_node_key(workload, graph.checked().package_name(), bounds, storage)?
            .ok_or_else(unwritable)?;
    let model = node_id(ids, model_key);
    if !package.holds(&model) {
        return Err(unwritable());
    }
    let key = workload_node_key(workload, graph.checked().package_name(), bounds, storage)?
        .ok_or_else(unwritable)?;
    let mut weights = Vec::with_capacity(workload.operations().len());
    for (operation, weight) in workload.operations() {
        let (_, declaring) = model_node(
            ids,
            graph.checked().package_name(),
            package,
            operation.declaring_key().ok_or_else(unwritable)?,
            bounds,
            storage,
        )?
        .ok_or_else(unwritable)?;
        weights.push((declaring, operation.name().to_owned(), weight));
    }
    weights.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
    let rows = weights
        .iter()
        .map(|(declaring, operation, weight)| {
            Ok(claim_aggregate(vec![
                claim_binding("declaring", reference(declaring.clone())),
                claim_binding("operation", text_literal(&text, operation)?),
                claim_binding(
                    "weight",
                    weight_literal(&rational, weight, bounds, storage)?,
                ),
            ]))
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let body = claim_aggregate(vec![
        claim_binding("model", reference(model)),
        claim_binding("name", text_literal(&text, workload.name())?),
        claim_binding("weights", claim_aggregate(rows)),
    ]);
    Ok(Pending {
        node: node(ids, "workload", &key, body),
        region,
    })
}

/// The member `position` of an aggregate `term`, bound or not.
fn member(term: &CheckedTerm, position: usize) -> Option<&CheckedTerm> {
    match term {
        CheckedTerm::Aggregate { members, .. } => match members.get(position)? {
            CheckedTerm::Binding { value, .. } => Some(value),
            _ => None,
        },
        _ => None,
    }
}

fn target_of(term: Option<&CheckedTerm>) -> Option<&CheckedNodeId> {
    match term {
        Some(CheckedTerm::Reference { target }) => Some(target),
        _ => None,
    }
}

/// The units of the `dense` time sources a graph's timed roots name, each
/// source read once. The graph gains no timed root between two reads.
#[derive(Default)]
pub(super) struct DenseUnits {
    roots: Option<TimedRoots>,
    /// The unit of each model node read, by its position.
    of_models: HashMap<usize, Option<CheckedNodeId>>,
    /// The unit of each source unit read, by its authority and identity.
    of_sources: HashMap<(String, String), Option<CheckedNodeId>>,
}

/// Where a graph's timed roots are, read in one pass over it.
#[derive(Default)]
struct TimedRoots {
    /// The first timed root over each model node, both by position.
    first: HashMap<usize, usize>,
    /// The model nodes each source unit declares and a timed root names, in
    /// root order.
    by_source: HashMap<(String, String), Vec<usize>>,
}

/// The authority and identity of the source unit that owns `node`.
fn source_owner(node: &CheckedSemanticNodeV2) -> Option<(String, String)> {
    match &node.owner {
        Some(CheckedNodeOwner::Source {
            authority,
            identity,
        }) => Some((authority.to_string(), identity.to_string())),
        _ => None,
    }
}

impl TimedRoots {
    fn read(package: &mut WrittenGraph<'_>) -> Self {
        let named: Vec<(usize, bool, CheckedNodeId)> = package
            .nodes()
            .iter()
            .enumerate()
            .filter(|(_, node)| {
                CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
            })
            .filter_map(|(root, node)| {
                let model = target_of(member(&node.body, 0))?.clone();
                Some((root, &*node.semantic_form == "timed_model", model))
            })
            .collect();
        let mut roots = Self::default();
        for (root, is_root, model) in named {
            let Some(at) = package.position(&model) else {
                continue;
            };
            if is_root {
                roots.first.entry(at).or_insert(root);
            }
            if let Some(owner) = package.nodes().get(at).and_then(source_owner) {
                roots.by_source.entry(owner).or_default().push(at);
            }
        }
        roots
    }
}

impl DenseUnits {
    fn roots(&mut self, package: &mut WrittenGraph<'_>) -> &TimedRoots {
        self.roots.get_or_insert_with(|| TimedRoots::read(package))
    }

    /// The unit node of the `dense` time source of the timed model rooted on
    /// `declaring`, read from the timed nodes already written. IR's reader
    /// types each delay time by this node (FR-640 Reader rule 5).
    pub(super) fn of_model(
        &mut self,
        package: &mut WrittenGraph<'_>,
        declaring: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<CheckedNodeId>, Stop> {
        match package.position(declaring) {
            Some(model) => self.of_position(package, model, bounds, storage),
            None => Ok(None),
        }
    }

    #[ix_trace_rs::string_edge]
    fn of_position(
        &mut self,
        package: &mut WrittenGraph<'_>,
        model: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<CheckedNodeId>, Stop> {
        if let Some(unit) = self.of_models.get(&model) {
            return Ok(unit.clone());
        }
        let source = self
            .roots(package)
            .first
            .get(&model)
            .and_then(|root| package.nodes().get(*root))
            .and_then(|root| target_of(member(&root.body, 2)))
            .cloned();
        let source = source.and_then(|source| package.node(&source));
        let unit = match source.and_then(|source| Some((source, member(&source.body, 0)?))) {
            Some((source, kind)) => kind
                .literal_read(bounds, storage)?
                .is_some_and(|read| matches!(read.value, CheckedLiteralValue::Text("dense")))
                .then(|| target_of(member(&source.body, 1)).cloned())
                .flatten(),
            None => None,
        };
        self.of_models.insert(model, unit.clone());
        Ok(unit)
    }

    /// The unit of the `dense` source of the timed model of the source unit
    /// that declares `declaring`: the timed roots over the types of that unit
    /// alone type a delay on any of its types, as FR-230 gives each unit's
    /// source model one time member. `None` when the unit has no such root or
    /// its roots disagree.
    fn of_source(
        &mut self,
        package: &mut WrittenGraph<'_>,
        declaring: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<CheckedNodeId>, Stop> {
        let Some(owner) = package.node(declaring).and_then(source_owner) else {
            return Ok(None);
        };
        if let Some(unit) = self.of_sources.get(&owner) {
            return Ok(unit.clone());
        }
        let models = self
            .roots(package)
            .by_source
            .get(&owner)
            .cloned()
            .unwrap_or_default();
        let mut unit: Option<CheckedNodeId> = None;
        for model in models {
            let Some(found) = self.of_position(package, model, bounds, storage)? else {
                continue;
            };
            match &unit {
                None => unit = Some(found),
                Some(first) if *first == found => {}
                Some(_) => {
                    unit = None;
                    break;
                }
            }
        }
        self.of_sources.insert(owner, unit.clone());
        Ok(unit)
    }
}

fn delay_node(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    package: &mut WrittenGraph<'_>,
    dense: &mut DenseUnits,
    delay: &CheckedDelay,
    admission: Admission<'_>,
) -> Result<Pending, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let operation = delay.operation();
    let location = declaration_location(delay.declared());
    let unwritable = || {
        refusal(
            graph,
            ProbabilisticFeature::Delay,
            operation.name().to_owned(),
            &location,
        )
    };
    let region = region_of(graph, &location)?;
    let (_, declaring) = model_node(
        ids,
        graph.checked().package_name(),
        package,
        operation.declaring_key().ok_or_else(unwritable)?,
        bounds,
        storage,
    )?
    .ok_or_else(unwritable)?;
    let key = delay_node_key(delay, graph.checked().package_name(), bounds, storage)?
        .ok_or_else(unwritable)?;
    // IR's reader admits a delay only on a model with a timed root whose
    // source is `dense`, and types every time by that source's unit.
    let unit = match dense.of_model(package, &declaring, bounds, storage)? {
        Some(unit) => Some(unit),
        None if operation.model().is_empty() => {
            dense.of_source(package, &declaring, bounds, storage)?
        }
        None => None,
    }
    .ok_or_else(unwritable)?;
    let text = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Text,
        &region,
        Admission { bounds, storage },
    )?;
    let rational = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Rational,
        &region,
        Admission { bounds, storage },
    )?;
    let time = |value: &Rational| -> Result<CheckedTerm, EmitRefusal> {
        literal(
            &unit,
            LiteralKind::Quantity,
            &spelling(value, bounds, storage)?,
        )
    };
    let (family, parameters) = match delay.distribution() {
        DelayDistribution::Uniform => ("uniform", claim_aggregate(Vec::new())),
        DelayDistribution::UniformRange { lower: a, upper: b } => (
            "uniform_interval",
            claim_aggregate(vec![
                claim_binding("lower", time(a)?),
                claim_binding("upper", time(b)?),
            ]),
        ),
        DelayDistribution::Exponential { rate } => (
            "exponential",
            claim_aggregate(vec![claim_binding(
                "rate",
                weight_literal(&rational, rate, bounds, storage)?,
            )]),
        ),
        DelayDistribution::Discrete(rows) => {
            let mut written = Vec::with_capacity(rows.len());
            for (delay, weight) in rows {
                written.push(claim_aggregate(vec![
                    claim_binding("delay", time(delay)?),
                    claim_binding(
                        "weight",
                        weight_literal(&rational, weight, bounds, storage)?,
                    ),
                ]));
            }
            ("discrete", claim_aggregate(written))
        }
    };
    let body = claim_aggregate(vec![
        claim_binding("declaring", reference(declaring)),
        claim_binding("operation", text_literal(&text, operation.name())?),
        claim_binding("family", text_literal(&text, family)?),
        claim_binding("parameters", parameters),
    ]);
    Ok(Pending {
        node: node(ids, "delay_distribution", &key, body),
        region,
    })
}

/// The `(tag, form)` of the type nodes FSpec FR-640 admits as a reward's
/// `value_type`: an integer, a unit, a compound unit, a carried or bounded
/// quantity, or an integer range.
const REWARD_TYPE_FORMS: [(&str, &str); 6] = [
    ("scalar_type", "integer"),
    ("scalar_type", "unit"),
    ("scalar_type", "compound_unit"),
    ("scalar_type", "carried_quantity"),
    ("scalar_type", "bounded_quantity"),
    ("bounded_domain", "integer_range"),
];

/// FSpec FR-640 `reward`: `declaring`, `operation`, `name`, `value_type` and
/// `expression`, the reference to the clause function S3 lowered the
/// reward's expression to. The `value_type` is the function's own type, which
/// the reader requires to be the reward's.
fn reward_node(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    package: &mut WrittenGraph<'_>,
    reward: &CheckedReward,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Pending, EmitRefusal> {
    let operation = reward.operation();
    let location = declaration_location(reward.declared());
    let unwritable = || {
        refusal(
            graph,
            ProbabilisticFeature::Reward,
            reward.name().to_owned(),
            &location,
        )
    };
    let region = region_of(graph, &location)?;
    let declaring_key = reward.declaring_node().ok_or_else(unwritable)?.clone();
    let declaring = node_id(ids, &declaring_key);
    if !package.holds(&declaring) {
        return Err(unwritable());
    }
    // The key carries the content operand: the key of the expression node the
    // function computes (keyed by that expression's content), or a literal
    // body's text, because the function's own key holds no content. Changing
    // the expression changes the identity (FSpec FR-640-AC-3).
    let key = reward_node_key(reward, graph.checked().package_name(), bounds, storage)?
        .ok_or_else(unwritable)?;
    let function_key = reward.function().ok_or_else(unwritable)?;
    let function = node_id(ids, function_key);
    let function_node = package.node(&function).ok_or_else(unwritable)?;
    let value_type = function_node.semantic_type.clone();
    let typed = package.node(&value_type).is_some_and(|node| {
        REWARD_TYPE_FORMS
            .iter()
            .any(|(tag, form)| node.node_tag.as_ref() == *tag && &*node.semantic_form == *form)
    });
    if !typed {
        return Err(unwritable());
    }
    let text = scalar_type(
        ids,
        graph,
        package,
        BuiltinScalar::Text,
        &region,
        Admission { bounds, storage },
    )?;
    let body = claim_aggregate(vec![
        claim_binding("declaring", reference(declaring)),
        claim_binding("operation", text_literal(&text, operation.name())?),
        claim_binding("name", text_literal(&text, reward.name())?),
        claim_binding("value_type", reference(value_type)),
        claim_binding("expression", reference(function)),
    ]);
    Ok(Pending {
        node: node(ids, "reward", &key, body),
        region,
    })
}

/// The id of `key` when the graph holds its node.
fn emitted(
    ids: &StructuralIds,
    package: &mut WrittenGraph<'_>,
    key: &NodeKey,
) -> Option<CheckedNodeId> {
    let id = node_id(ids, key);
    package.holds(&id).then_some(id)
}

/// A reference to the node of each of `keys`; `None` when one is not emitted.
fn references(
    ids: &StructuralIds,
    package: &mut WrittenGraph<'_>,
    keys: &[NodeKey],
) -> Option<Vec<CheckedTerm>> {
    keys.iter()
        .map(|key| emitted(ids, package, key).map(reference))
        .collect()
}

/// The term of `statement` in a claim body: a text as a text literal, a
/// reference as a reference to its emitted node, an exact value as a literal of
/// its type node. A referenced node is named by its current id
/// ([`current_key`]). `None` when a node it names is not emitted.
#[ix_trace_rs::string_edge]
fn statement_term(
    ids: &StructuralIds,
    package: &mut WrittenGraph<'_>,
    text: &CheckedNodeId,
    renamed: &[(NodeKey, NodeKey)],
    statement: &Statement,
) -> Option<Result<CheckedTerm, EmitRefusal>> {
    match fold(
        &mut StatementFold {
            ids,
            package,
            text,
            renamed,
            statements: PhantomData,
        },
        statement,
    ) {
        Ok(term) => Some(Ok(term)),
        Err(None) => None,
        Err(Some(refusal)) => Some(Err(refusal)),
    }
}

/// Writes a [`Statement`] as a claim-body term bottom-up. The walk's error
/// is `None` for a node that is not emitted, or the refusal that ended it.
struct StatementFold<'a, 'g, 't> {
    ids: &'a StructuralIds,
    package: &'a mut WrittenGraph<'g>,
    text: &'a CheckedNodeId,
    renamed: &'a [(NodeKey, NodeKey)],
    statements: PhantomData<&'t Statement>,
}

impl<'t> Fold for StatementFold<'_, '_, 't> {
    type Node = &'t Statement;
    /// The names of an aggregate's bindings, in member order.
    type Frame = &'t [(&'static str, Statement)];
    type Out = CheckedTerm;
    type Err = Option<EmitRefusal>;

    fn enter(
        &mut self,
        statement: &'t Statement,
        kids: &mut Kids<'_, '_, &'t Statement>,
    ) -> Result<Entered<Self::Frame, CheckedTerm>, Option<EmitRefusal>> {
        let mut emitted = |key: &NodeKey| {
            emitted(
                self.ids,
                self.package,
                super::current_key(self.renamed, key),
            )
        };
        let term = match statement {
            Statement::Text(value) => text_literal(self.text, value),
            Statement::Ref(key) | Statement::Formula { root: key, .. } => {
                Ok(reference(emitted(key).ok_or(None)?))
            }
            Statement::Exact {
                kind,
                ty,
                text: value,
            } => {
                let kind = match *kind {
                    "integer" => LiteralKind::Integer,
                    "quantity" => LiteralKind::Quantity,
                    _ => LiteralKind::Rational,
                };
                literal(&emitted(ty).ok_or(None)?, kind, value)
            }
            Statement::Aggregate(members) => {
                kids.extend(members.iter().map(|(_, value)| value));
                return Ok(Entered::Open(members));
            }
        };
        term.map(Entered::Done).map_err(Some)
    }

    fn exit(
        &mut self,
        members: Self::Frame,
        written: &mut [CheckedTerm],
    ) -> Result<CheckedTerm, Option<EmitRefusal>> {
        Ok(claim_aggregate(
            members
                .iter()
                .zip(written)
                .map(|((name, _), value)| {
                    claim_binding(name, core::mem::replace(value, claim_aggregate(Vec::new())))
                })
                .collect(),
        ))
    }
}

/// FSpec FR-640 "Probabilistic claim node": write the body of each claim node
/// S3 keyed, the five bindings `subject`, `scheduler`, `reward`,
/// `distributions` and `delays`, referencing the nodes the claim's path holds.
/// Neither a table nor a sidecar row carries what a claim reads. `renamed`
/// holds the ids the timed writer changed ([`current_key`]).
///
/// # Errors
///
/// A claim that is not keyed, or that reads a workload, reward or other node
/// that has no emitted node.
#[implements("FR-254-AC-14", "FR-940-AC-39")]
pub(super) fn write_claim_bodies(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    renamed: &[(NodeKey, NodeKey)],
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    let model = graph.checked().probabilistic_model();
    let package_name = graph.checked().package_name();
    let rewards: Vec<Option<NodeKey>> = model
        .rewards()
        .iter()
        .map(|reward| reward_node_key(reward, package_name, bounds, storage))
        .collect::<Result<_, Stop>>()?;
    let mut package = WrittenGraph::new(nodes, source_map);
    for (claim, facts) in model
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
    {
        let unkeyed = || fsl_package_base::EmitRefusal::UnkeyedProbabilisticClaim {
            claim: claim.name().to_owned(),
        };
        let claim_id = claim
            .occurrence()
            .map(|occurrence| node_id(ids, super::current_key(renamed, occurrence.node())))
            .ok_or_else(unkeyed)?;
        let reads = claim_reads(claim, facts, package_name, model, &rewards, bounds, storage)?;
        match &reads.fault {
            Some(ClaimReadFault::Workload(workload)) => {
                return Err(fsl_package_base::EmitRefusal::UnresolvedClaimWorkload {
                    claim: claim.name().to_owned(),
                    workload: workload.clone(),
                });
            }
            Some(ClaimReadFault::Reward(reward)) => {
                return Err(fsl_package_base::EmitRefusal::UnresolvedClaimReward {
                    claim: claim.name().to_owned(),
                    reward: reward.clone(),
                });
            }
            Some(ClaimReadFault::Subject) => {
                return Err(fsl_package_base::EmitRefusal::UnresolvedNodeReference)
            }
            None => {}
        }
        let region = region_of(graph, &claim_declaration_location(facts))?;
        let text = scalar_type(
            ids,
            graph,
            &mut package,
            BuiltinScalar::Text,
            &region,
            Admission { bounds, storage },
        )?;
        let missing = || fsl_package_base::EmitRefusal::UnresolvedNodeReference;
        let subject = emitted(ids, &mut package, &reads.subject).ok_or_else(missing)?;
        let scheduler = match &reads.scheduler {
            Some(SchedulerRead::Workload(workload)) => {
                let workload_id = emitted(ids, &mut package, workload).ok_or_else(|| {
                    fsl_package_base::EmitRefusal::UnresolvedClaimWorkload {
                        claim: claim.name().to_owned(),
                        workload: match claim.scheduler() {
                            ProbScheduler::Workload(name) => name.clone(),
                            ProbScheduler::Every => String::new(),
                        },
                    }
                })?;
                reference(workload_id)
            }
            Some(SchedulerRead::Every(fairness)) => {
                let mut members = Vec::with_capacity(fairness.len());
                for constraint in fairness {
                    let declaring =
                        emitted(ids, &mut package, &constraint.declaring).ok_or_else(missing)?;
                    members.push(claim_aggregate(vec![
                        claim_binding("kind", text_literal(&text, constraint.kind)?),
                        claim_binding("granularity", text_literal(&text, constraint.granularity)?),
                        claim_binding("declaring", reference(declaring)),
                        claim_binding("operation", text_literal(&text, &constraint.operation)?),
                    ]));
                }
                claim_aggregate(vec![claim_binding("fairness", claim_aggregate(members))])
            }
            None => return Err(missing()),
        };
        let read_rewards = references(ids, &mut package, &reads.rewards).ok_or_else(|| {
            fsl_package_base::EmitRefusal::UnresolvedClaimReward {
                claim: claim.name().to_owned(),
                reward: claim_reward_read(claim).unwrap_or_default().to_owned(),
            }
        })?;
        let distributions =
            references(ids, &mut package, &reads.distributions).ok_or_else(missing)?;
        let delays = references(ids, &mut package, &reads.delays).ok_or_else(missing)?;
        let statement = facts.statement().ok_or_else(unkeyed)?;
        let mut statement =
            statement_term(ids, &mut package, &text, renamed, statement).ok_or_else(missing)??;
        let CheckedTerm::Aggregate {
            members: stated, ..
        } = &mut statement
        else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let mut members = vec![
            claim_binding("subject", reference(subject)),
            claim_binding("scheduler", scheduler),
            claim_binding("reward", claim_aggregate(read_rewards)),
            claim_binding("distributions", claim_aggregate(distributions)),
            claim_binding("delays", claim_aggregate(delays)),
        ];
        members.append(stated);
        let temporal_profile = if matches!(
            claim.form(),
            ProbForm::LongRunFraction { .. }
                | ProbForm::Probability { .. }
                | ProbForm::Quantile { .. }
                | ProbForm::MeanOfFraction { .. }
        ) {
            let profile = facts
                .profile()
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            Some(filament_contract_model::CheckedArtifactRef {
                authority: profile.authority().into(),
                identity: profile.identity().into(),
            })
        } else {
            None
        };
        let body = CheckedTerm::Aggregate {
            members,
            temporal_profile,
        };
        package.set_body(&claim_id, body).ok_or_else(unkeyed)?;
    }
    Ok(())
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::term_scan::deep::{dismantle, on_small_stack, DEPTH};
    use filament_exact::PathSegment;

    fn key(ordinal: u64) -> NodeKey {
        crate::emit::tests::node_key("pkg", vec![PathSegment::Text("k".to_owned())], ordinal)
    }

    /// The recursive form of `statement_term` this module's walk replaced.
    fn recursive_statement(
        ids: &StructuralIds,
        nodes: &[CheckedSemanticNodeV2],
        text: &CheckedNodeId,
        renamed: &[(NodeKey, NodeKey)],
        statement: &Statement,
    ) -> Option<Result<CheckedTerm, EmitRefusal>> {
        let emitted = |key: &NodeKey| {
            let id = node_id(ids, super::super::current_key(renamed, key));
            nodes.iter().any(|node| node.node_id == id).then_some(id)
        };
        Some(match statement {
            Statement::Text(value) => text_literal(text, value),
            Statement::Ref(key) | Statement::Formula { root: key, .. } => {
                Ok(reference(emitted(key)?))
            }
            Statement::Exact {
                kind,
                ty,
                text: value,
            } => {
                let kind = match *kind {
                    "integer" => LiteralKind::Integer,
                    "quantity" => LiteralKind::Quantity,
                    _ => LiteralKind::Rational,
                };
                literal(&emitted(ty)?, kind, value)
            }
            Statement::Aggregate(members) => {
                let mut written = Vec::with_capacity(members.len());
                for (name, value) in members {
                    match recursive_statement(ids, nodes, text, renamed, value)? {
                        Ok(value) => written.push(claim_binding(name, value)),
                        Err(refusal) => return Some(Err(refusal)),
                    }
                }
                Ok(claim_aggregate(written))
            }
        })
    }

    fn emitted_nodes(ids: &StructuralIds, ordinals: &[u64]) -> Vec<CheckedSemanticNodeV2> {
        ordinals
            .iter()
            .map(|ordinal| node(ids, "reward", &key(*ordinal), claim_aggregate(Vec::new())))
            .collect()
    }

    fn statement() -> Statement {
        Statement::Aggregate(vec![
            ("a", Statement::Text("x".to_owned())),
            ("b", Statement::Ref(key(1))),
            (
                "c",
                Statement::Aggregate(vec![
                    (
                        "d",
                        Statement::Exact {
                            kind: "integer",
                            ty: key(2),
                            text: "5".to_owned(),
                        },
                    ),
                    (
                        "e",
                        Statement::Formula {
                            root: key(3),
                            nodes: Vec::new(),
                        },
                    ),
                    ("f", Statement::Aggregate(Vec::new())),
                ]),
            ),
            ("g", Statement::Ref(key(10))),
        ])
    }

    /// [`statement_term`] over a graph of `nodes`.
    fn term_over(
        ids: &StructuralIds,
        nodes: &[CheckedSemanticNodeV2],
        text: &CheckedNodeId,
        renamed: &[(NodeKey, NodeKey)],
        statement: &Statement,
    ) -> Option<Result<CheckedTerm, EmitRefusal>> {
        let (mut nodes, mut source_map) = (nodes.to_vec(), Vec::new());
        let mut package = WrittenGraph::new(&mut nodes, &mut source_map);
        statement_term(ids, &mut package, text, renamed, statement)
    }

    /// The fold writes an ordinary statement as the recursive form did, and
    /// stops at a node that is not emitted with the same outcome.
    #[test]
    fn statement_term_matches_the_recursive_form() {
        let ids = StructuralIds::default();
        let text = node_id(&ids, key(0));
        let renamed = [(key(10), key(11))];
        // Emitted: every node the statement names; missing: ordinal 3.
        for ordinals in [vec![0, 1, 2, 3, 11], vec![0, 1, 2, 11], vec![0, 1], vec![]] {
            let nodes = emitted_nodes(&ids, &ordinals);
            assert_eq!(
                term_over(&ids, &nodes, &text, &renamed, &statement()),
                recursive_statement(&ids, &nodes, &text, &renamed, &statement()),
                "{ordinals:?}"
            );
        }
        let nodes = emitted_nodes(&ids, &[0, 1, 2, 3, 11]);
        assert!(matches!(
            term_over(&ids, &nodes, &text, &renamed, &statement()),
            Some(Ok(_))
        ));
        assert_eq!(
            term_over(&ids, &nodes[..1], &text, &renamed, &statement()),
            None
        );
    }

    /// A statement nested 100,000 aggregates deep is written on a 512 KiB
    /// stack.
    #[test]
    fn statement_term_writes_a_deep_statement_on_a_small_stack() {
        on_small_stack(|| {
            let ids = StructuralIds::default();
            let text = node_id(&ids, key(0));
            let nodes = emitted_nodes(&ids, &[0]);
            let statement = (0..DEPTH).fold(Statement::Text("x".to_owned()), |inner, _| {
                Statement::Aggregate(vec![("n", inner)])
            });
            let term = term_over(&ids, &nodes, &text, &[], &statement)
                .expect("every node is emitted")
                .expect("a writable statement");
            assert!(matches!(term, CheckedTerm::Aggregate { .. }));
            dismantle(term);
        });
    }
}
