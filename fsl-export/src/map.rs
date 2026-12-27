// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-811 classification and FR-814 name mangling. An obligation whose
//! dependency closure holds a construct the target cannot state is
//! `unrepresented`, with one `target-unrepresentable` cause per such node. An
//! obligation the target can state is lowered by FR-812 and FR-813 when its
//! state and temporal constructs are in the supported subset; an unsupported
//! specified construct stops the export with a typed capability refusal.

use crate::layout::Layout;
use crate::lower;
use crate::EffectiveLimits;
use crate::{mangle, module_name, Disposition, Mapped, Record, Unlowered};
use crate::{ExportError, MapSelection, Result, Target};
use filament_contract_model::{
    CheckedBindingNameKind, CheckedNodeId, CheckedNodeOwner, CheckedNodePathSegment,
    CheckedPackageV2, CheckedTerm, LiteralKind,
};
use filament_exact::NodeKey;
use fsl_eval::context::EvalContext;
use fsl_package::wire_id::WireGraph;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

mod hybrid;

/// The construct marker of a hyperproperty obligation. No mapper lowers a
/// hyperproperty yet, so a requested one stops the export with the typed
/// capability refusal at its node (FSpec FR-811 "Decision").
pub(crate) const HYPERPROPERTY: &str = "claim/hyperproperty";

/// One authored clause of the program an obligation name may resolve to.
pub struct ClauseFact {
    /// Authored clause name.
    name: String,
    /// The clause's node when it is an obligation (an invariant or a
    /// temporal clause); `None` for a precondition, postcondition or
    /// constraint (FR-651 `refused`: not an obligation).
    obligation: Option<NodeKey>,
    /// The `node_tag`/`semantic_form` of an obligation's clause node.
    construct: &'static str,
    /// Whether a `bound` declaration bounds a population the clause ranges
    /// over (FSpec FR-812 "State and actions").
    bounded: bool,
    /// Authored population maxima selected by this clause, when the source
    /// route retained their original declaration identities.
    population_bounds: Vec<PopulationBound>,
}

impl ClauseFact {
    /// Build one clause fact from an admitted package or source declaration.
    pub fn new(
        name: String,
        obligation: Option<NodeKey>,
        construct: &'static str,
        bounded: bool,
        population_bounds: Vec<PopulationBound>,
    ) -> Self {
        Self {
            name,
            obligation,
            construct,
            bounded,
            population_bounds,
        }
    }

    /// Whether the clause is a hyperproperty obligation.
    #[ix_trace_rs::string_edge]
    pub(crate) fn is_hyperproperty(&self) -> bool {
        self.construct == HYPERPROPERTY
    }
}

/// One authored population bound selected by an obligation.
#[derive(Clone, Debug)]
pub struct PopulationBound {
    /// Authored label of the bound.
    pub(crate) label: String,
    /// Identity of the bounded population.
    pub(crate) population: String,
    /// Maximum population size.
    pub(crate) maximum: u64,
    /// Source region that authored the bound, if retained.
    pub(crate) source_region: Option<String>,
}

impl PopulationBound {
    /// Build one authored finite population bound.
    pub fn new(
        label: String,
        population: String,
        maximum: u64,
        source_region: Option<String>,
    ) -> Self {
        Self {
            label,
            population,
            maximum,
            source_region,
        }
    }
}

/// Resolve export obligations from the admitted V2 package's name rows.
/// No source program is read or compiled on this route.
#[implements("FSpec-FR-121-AC-1")]
pub fn package_clauses(
    package: &CheckedPackageV2,
    exec: &EvalContext<'_>,
) -> Result<Vec<ClauseFact>> {
    let nodes = &package.resolved_graph().nodes;
    let wire = WireGraph::new(
        nodes.iter().map(|node| &node.node_id),
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| wire_error(error, "the package's node identities do not rebuild"))?;
    let mut clauses = Vec::new();
    // `None` means the admitted optional carrier was absent. Strict V2
    // admission rejects a claim-bearing node whose required name row is
    // missing, so it denotes a package with no declarations in that table.
    for row in package.claim_names().unwrap_or_default() {
        let node = nodes
            .iter()
            .find(|node| node.node_id == row.declaration)
            .ok_or_else(|| internal("a claim name has no package node"))?;
        let key = wire
            .key(&row.declaration, exec.bounds(), exec.builder())
            .map_err(|error| wire_error(error, "a claim name has no structural key"))?
            .clone();
        let kind = package.node_kind(&row.declaration);
        let (obligation, construct) = match kind {
            Some(filament_contract_model::CheckedNodeKind::State(
                filament_contract_model::StateForm::StateClause,
            )) => {
                let body = serde_json::to_value(&node.body)
                    .map_err(|_| internal("a state clause does not serialize"))?;
                let invariant = body
                    .pointer("/operation/member/clause")
                    .and_then(Value::as_str)
                    == Some("invariant");
                (invariant.then_some(key), "state/state_clause")
            }
            Some(filament_contract_model::CheckedNodeKind::Claim(
                filament_contract_model::ClaimForm::Hyperproperty,
            )) => (Some(key), HYPERPROPERTY),
            _ => (None, "claim"),
        };
        clauses.push(ClauseFact {
            name: row.name.to_string(),
            obligation,
            construct,
            bounded: false,
            population_bounds: Vec::new(),
        });
    }
    for row in package.temporal_clause_names().unwrap_or_default() {
        let key = wire
            .key(&row.declaration, exec.bounds(), exec.builder())
            .map_err(|error| wire_error(error, "a temporal claim name has no structural key"))?
            .clone();
        clauses.push(ClauseFact {
            name: row.name.to_string(),
            obligation: Some(key),
            construct: "temporal/temporal_clause",
            bounded: false,
            population_bounds: Vec::new(),
        });
    }
    Ok(clauses)
}

fn internal(reason: &str) -> ExportError {
    ExportError::Mapper {
        construct: "checked package".to_owned(),
        reason: reason.to_owned(),
    }
}

fn wire_error(error: fsl_package::wire_id::WireIdError, reason: &str) -> ExportError {
    match error {
        fsl_package::wire_id::WireIdError::Stopped(stop) => ExportError::Stopped(stop),
        _ => internal(reason),
    }
}

/// The target node of a named checked-term binding on a protocol node.
fn binding_reference(
    graph: &Graph<'_>,
    node: &filament_contract_model::CheckedSemanticNodeV2,
    name: &str,
) -> Option<usize> {
    let CheckedTerm::Application { arguments, .. } = &node.body else {
        return None;
    };
    let target = arguments.iter().find_map(|argument| match argument {
        CheckedTerm::Binding {
            name: binding,
            value,
            ..
        } if matches!(binding.kind(), CheckedBindingNameKind::Other(bound) if bound == name) => {
            match value.as_ref() {
                CheckedTerm::Reference { target } => Some(target),
                _ => None,
            }
        }
        _ => None,
    })?;
    graph.position(target)
}

/// The selected model object type identity of a reference-typed parameter.
fn parameter_object_type(graph: &Graph<'_>, position: usize) -> Option<(String, String)> {
    let parameter = graph.node(position);
    let term = graph.package.term(&parameter.semantic_type)?;
    let target = object_reference(term, |target| {
        graph.package.node_kind(target)
            == Some(filament_contract_model::CheckedNodeKind::Model(
                filament_contract_model::ModelForm::ObjectType,
            ))
    })?;
    let position = graph.position(target)?;
    let node = graph.node(position);
    let CheckedNodeOwner::Model { identity, .. } = node.owner.as_ref()? else {
        return None;
    };
    let CheckedNodePathSegment::Name(object_type_identity) = node.node_id.path.last()? else {
        return None;
    };
    Some((object_type_identity.to_string(), identity.to_string()))
}

/// The first reference in `term`, in pre-order, whose target `object_type`
/// holds: a model object type for [`parameter_object_type`].
#[implements("FR-356-AC-10")]
fn object_reference(
    term: &CheckedTerm,
    object_type: impl Fn(&CheckedNodeId) -> bool,
) -> Option<&CheckedNodeId> {
    struct References<'a, F>(F, std::marker::PhantomData<&'a CheckedTerm>);
    impl<'a, F: Fn(&CheckedNodeId) -> bool> filament_walk::Walk for References<'a, F> {
        type Node = &'a CheckedTerm;
        type Frame = ();
        type Stop = &'a CheckedNodeId;

        fn enter(
            &mut self,
            term: &'a CheckedTerm,
            children: &mut filament_walk::Children<'_, &'a CheckedTerm>,
        ) -> std::ops::ControlFlow<&'a CheckedNodeId> {
            match term {
                CheckedTerm::Reference { target } if (self.0)(target) => {
                    return std::ops::ControlFlow::Break(target);
                }
                CheckedTerm::Application { arguments, .. }
                | CheckedTerm::Aggregate {
                    members: arguments, ..
                } => children.extend(arguments),
                CheckedTerm::Binding { value, .. } => children.push(value.as_ref()),
                _ => {}
            }
            std::ops::ControlFlow::Continue(())
        }

        fn exit(&mut self, (): ()) -> std::ops::ControlFlow<&'a CheckedNodeId> {
            std::ops::ControlFlow::Continue(())
        }
    }
    filament_walk::walk(&mut References(object_type, std::marker::PhantomData), term).break_value()
}

/// The type identity named by a protocol's `over` parameter.
fn protocol_over_type(
    graph: &Graph<'_>,
    protocol: &filament_contract_model::CheckedSemanticNodeV2,
) -> Option<(String, String)> {
    let over = binding_reference(graph, protocol, "over")?;
    parameter_object_type(graph, over)
}

enum RoleModelBinding {
    Type(Option<String>),
    WholeModel(String),
}

/// The model selected for a role. Whole-model roles carry a text literal and
/// are auto-bound by FR-425 instead of appearing in the request.
fn role_model_binding(
    graph: &Graph<'_>,
    node: &filament_contract_model::CheckedSemanticNodeV2,
) -> Result<RoleModelBinding> {
    let CheckedTerm::Application { arguments, .. } = &node.body else {
        return Err(internal("a protocol role has no model binding"));
    };
    let value = arguments
        .iter()
        .find_map(|argument| match argument {
            CheckedTerm::Binding { name, value, .. }
                if matches!(name.kind(), CheckedBindingNameKind::Other("model")) =>
            {
                Some(value.as_ref())
            }
            _ => None,
        })
        .ok_or_else(|| internal("a protocol role has no model binding"))?;
    match value {
        CheckedTerm::Reference { target } => {
            let position = graph
                .position(target)
                .ok_or_else(|| internal("a protocol role model type names no node"))?;
            let node = graph.node(position);
            let model = match node.owner.as_ref() {
                Some(CheckedNodeOwner::Model { identity, .. }) => Some(identity.to_string()),
                Some(CheckedNodeOwner::Source { .. } | CheckedNodeOwner::ModelRoot { .. })
                | None => None,
            };
            Ok(RoleModelBinding::Type(model))
        }
        CheckedTerm::Literal {
            value_kind: LiteralKind::Text,
            value,
            ..
        } => {
            let selection = value
                .as_str()
                .ok_or_else(|| internal("a whole-model role has no selected model identity"))?;
            Ok(RoleModelBinding::WholeModel(selection.to_owned()))
        }
        _ => Err(internal(
            "a protocol role model binding has an unreadable shape",
        )),
    }
}

/// Validate FR-785's request values against the symbolic capacities declared
/// by the checked protocol. The shared evaluator parser supplies the same
/// canonical decimal rule used by analyze and replay admission.
fn validate_capacity_bindings(
    graph: &Graph<'_>,
    view: &fsl_package::protocol_view::ProtocolView<'_>,
    binding: &fsl_analyze::analyze::document::ProtocolSelection,
    binding_index: usize,
) -> Result<()> {
    let mut declared = BTreeSet::new();
    for queue_id in view.queues() {
        let Some(position) = graph.position(queue_id) else {
            return Err(internal("a protocol queue names no package node"));
        };
        match fsl_package::protocol_view::queue_capacity(graph.node(position))
            .map_err(|_| internal("a protocol queue has no readable capacity"))?
        {
            fsl_package::protocol_view::QueueCapacity::Symbolic(name) => {
                declared.insert(name.to_owned());
            }
            fsl_package::protocol_view::QueueCapacity::Literal(_) => {}
        }
    }
    for (name, value) in &binding.capacities {
        let path = format!(
            "/request/export/protocols/{binding_index}/capacities/{}",
            pointer_token(name)
        );
        if !declared.contains(name) {
            return Err(ExportError::Request {
                path,
                cause: "unknown-member",
                reason: format!("capacity `{name}` is not declared by the protocol"),
            });
        }
        if let Err(error) = fsl_eval::simulation::protocol::capacity_value(name, value) {
            return Err(ExportError::Request {
                path,
                cause: error.cause(),
                reason: error.to_string(),
            });
        }
    }
    Ok(())
}

/// The distinct package nodes admitted for one projection.
struct ProjectionProgress<'a> {
    limits: &'a EffectiveLimits,
    nodes: u64,
    remaining_steps: u64,
}

impl ProjectionProgress<'_> {
    /// The node limit owns a denial at a node that would exceed both limits.
    #[implements("FR-1015-AC-11", "FSpec-FR-817-AC-11")]
    fn admit_node(&mut self) -> std::result::Result<(), (&'static str, u64)> {
        if self.nodes == self.limits.nodes {
            return Err(("export.nodes", self.limits.nodes));
        }
        self.nodes += 1;
        self.admit_step().map_err(|bound| ("export.steps", bound))
    }

    fn admit_step(&mut self) -> std::result::Result<(), u64> {
        self.remaining_steps = self
            .remaining_steps
            .checked_sub(1)
            .ok_or(self.limits.steps)?;
        Ok(())
    }
}

/// The dependency and type edges read for this projection, in traversal order.
#[derive(Default)]
struct DependencyClosures(BTreeMap<usize, Vec<usize>>);

impl DependencyClosures {
    #[implements("FR-1015-AC-12", "FSpec-FR-817-AC-12")]
    fn admit(
        &mut self,
        root: usize,
        progress: &mut ProjectionProgress<'_>,
        mut read: impl FnMut(usize) -> Vec<usize>,
    ) -> std::result::Result<BTreeSet<usize>, (&'static str, u64)> {
        self.walk(root, |position| {
            progress.admit_node()?;
            Ok(read(position))
        })
    }

    fn walk<E>(
        &mut self,
        root: usize,
        mut read: impl FnMut(usize) -> std::result::Result<Vec<usize>, E>,
    ) -> std::result::Result<BTreeSet<usize>, E> {
        use std::collections::btree_map::Entry;

        let mut seen = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(position) = pending.pop() {
            if seen.insert(position) {
                let edges = match self.0.entry(position) {
                    Entry::Occupied(entry) => entry.into_mut(),
                    Entry::Vacant(entry) => entry.insert(read(position)?),
                };
                pending.extend(edges.iter().copied());
            }
        }
        Ok(seen)
    }
}

/// The package as the classification reads it.
pub(super) struct Graph<'a> {
    pub package: &'a CheckedPackageV2,
    by_key: BTreeMap<NodeKey, usize>,
    by_id: BTreeMap<String, usize>,
    closures: std::cell::RefCell<DependencyClosures>,
    cached_flows: std::cell::RefCell<BTreeMap<usize, Vec<usize>>>,
}

impl<'a> Graph<'a> {
    pub(super) fn new(package: &'a CheckedPackageV2, exec: &EvalContext<'_>) -> Result<Self> {
        let nodes = &package.resolved_graph().nodes;
        let wire = WireGraph::new(
            nodes.iter().map(|node| &node.node_id),
            exec.bounds(),
            exec.builder(),
        )
        .map_err(|error| wire_error(error, "the package's node identities do not rebuild"))?;
        let mut by_key = BTreeMap::new();
        let mut by_id = BTreeMap::new();
        for (position, node) in nodes.iter().enumerate() {
            let key = wire
                .key(&node.node_id, exec.bounds(), exec.builder())
                .map_err(|error| wire_error(error, "a package node has no structural key"))?;
            by_key.insert(key, position);
            let id = serde_json::to_value(&node.node_id)
                .and_then(|id| serde_json::to_string(&id))
                .map_err(|_| internal("a package node id does not serialize"))?;
            by_id.insert(id, position);
        }
        Ok(Self {
            package,
            by_key,
            by_id,
            closures: Default::default(),
            cached_flows: Default::default(),
        })
    }

    pub(super) fn node(&self, position: usize) -> &filament_contract_model::CheckedSemanticNodeV2 {
        &self.package.resolved_graph().nodes[position]
    }

    /// The position of the node a serialized node id names.
    pub(super) fn position_of(&self, id: &Value) -> Option<usize> {
        serde_json::to_string(id)
            .ok()
            .and_then(|id| self.by_id.get(&id).copied())
    }

    pub(super) fn position(&self, id: &CheckedNodeId) -> Option<usize> {
        serde_json::to_value(id)
            .and_then(|id| serde_json::to_string(&id))
            .ok()
            .and_then(|id| self.by_id.get(&id).copied())
    }

    /// The nodes reachable from a supporting declaration used during lowering.
    pub(super) fn closure(&self, root: usize) -> BTreeSet<usize> {
        self.closures
            .borrow_mut()
            .walk(root, |position| {
                Ok::<_, std::convert::Infallible>(self.dependencies(position))
            })
            .unwrap_or_else(|never| match never {})
    }

    fn dependencies(&self, position: usize) -> Vec<usize> {
        let node = self.node(position);
        node.dependencies
            .iter()
            .chain(std::iter::once(&node.semantic_type))
            .filter_map(|id| self.position(id))
            .collect()
    }

    /// Charge before the first read of each node in the selected closures.
    fn admit_closure(
        &self,
        root: usize,
        progress: &mut ProjectionProgress<'_>,
    ) -> std::result::Result<BTreeSet<usize>, (&'static str, u64)> {
        self.closures
            .borrow_mut()
            .admit(root, progress, |position| self.dependencies(position))
    }

    /// Admit the unsupported root itself before locating the refusal.
    fn admit_refusal_node(
        &self,
        root: usize,
        progress: &mut ProjectionProgress<'_>,
    ) -> std::result::Result<(), (&'static str, u64)> {
        if self.closures.borrow().0.contains_key(&root) {
            return Ok(());
        }
        progress.admit_node()
    }

    /// The flow-equation nodes (each mode's `rates`) of the hybrid modes in
    /// `closure`, once each, in node order.
    fn flows(&self, closure: &BTreeSet<usize>) -> Result<BTreeSet<usize>> {
        use std::collections::btree_map::Entry;

        let mut cached = self.cached_flows.borrow_mut();
        let mut flows = BTreeSet::new();
        for &position in closure {
            let positions = match cached.entry(position) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => entry.insert(self.flow_positions(position)?),
            };
            flows.extend(positions.iter().copied());
        }
        Ok(flows)
    }

    #[ix_trace_rs::string_edge]
    fn flow_positions(&self, position: usize) -> Result<Vec<usize>> {
        let node = self.node(position);
        if self.package.node_kind(&node.node_id)
            != Some(filament_contract_model::CheckedNodeKind::Hybrid(
                filament_contract_model::HybridForm::Mode,
            ))
        {
            return Ok(Vec::new());
        }
        let body = serde_json::to_value(&node.body)
            .map_err(|_| internal("a hybrid mode does not serialize"))?;
        let rates = body["members"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|member| member["name"] == "rates")
            .and_then(|member| member["value"]["members"].as_array())
            .ok_or_else(|| internal("a hybrid mode has no rates"))?;
        rates
            .iter()
            .map(|rate| {
                let id = serde_json::to_string(&rate["target"])
                    .map_err(|_| internal("a rate does not serialize"))?;
                self.by_id
                    .get(&id)
                    .copied()
                    .ok_or_else(|| internal("a rate names no package node"))
            })
            .collect()
    }

    /// The node id and the FR-203 region of the node at `position`.
    fn locate(&self, position: usize) -> Result<(String, Value)> {
        let node = self.node(position);
        let id = fsl_replay::shared_wire::node_id_text::node_text(&node.node_id)
            .map_err(|_| internal("a package node id does not spell"))?;
        let locus = self
            .package
            .source_map()
            .iter()
            .filter(|entry| entry.node_id == node.node_id)
            .find_map(|entry| entry.regions.first())
            .and_then(|region| serde_json::to_value(region).ok())
            .map_or(Value::Null, |mut region| {
                region["kind"] = json!("region");
                region
            });
        Ok((id, locus))
    }

    /// The `node_tag/semantic_form` of the node at `position`.
    /// An obligation the mapper does not lower, at the node at `position`.
    #[implements("FR-1015-AC-19")]
    fn unlowered(
        &self,
        obligation: &str,
        position: usize,
        construct: Option<&str>,
        detail: &str,
        fault: bool,
    ) -> Result<Unlowered> {
        let (node, locus) = self.locate(position)?;
        Ok(Unlowered {
            obligation: obligation.to_owned(),
            construct: construct.map_or_else(|| self.construct(position), str::to_owned),
            detail: detail.to_owned(),
            node,
            locus,
            fault,
        })
    }

    pub(super) fn construct(&self, position: usize) -> String {
        let node = self.node(position);
        format!("{}/{}", node.node_tag, node.semantic_form)
    }

    /// The FSpec FR-811 cause for the unrepresentable node at `position`.
    fn cause(&self, target: Target, position: usize) -> Result<Value> {
        let (id, locus) = self.locate(position)?;
        Ok(json!({
            "kind": "target-unrepresentable",
            "target": target.family(),
            "construct": self.construct(position),
            "node": id,
            "locus": locus,
        }))
    }
}

/// Classify the requested obligations and, when none stops the export,
/// assemble the module of the obligations the target can state.
///
/// # Errors
///
/// A mapper failure when the package does not read as the mapper expects,
/// or when an obligation the target states has no record or no region.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-121-AC-1", "FSpec-FR-121-AC-3", "FSpec-FR-811-AC-7")]
#[implements("FSpec-FR-813-AC-24")]
pub fn map_package(
    package: &CheckedPackageV2,
    exec: &EvalContext<'_>,
    identity: &str,
    clauses: &[ClauseFact],
    models: &[Vec<u8>],
    initial: Option<&Value>,
    selection: &MapSelection<'_>,
    effective: &EffectiveLimits,
) -> Result<Mapped> {
    let graph = Graph::new(package, exec)?;
    validate_protocol_bindings(&graph, exec, clauses, initial, selection)?;
    let mut progress = ProjectionProgress {
        limits: effective,
        nodes: 0,
        remaining_steps: effective.steps,
    };
    // One slot per requested name, in request order. The slot of an
    // obligation the target can state stays empty until lowering gives it
    // its disposition and regions; no record is assumed `preserved`.
    let mut slots: Vec<Option<Record>> = Vec::with_capacity(selection.obligations.len());
    let mut unlowered = None;
    let mut lowerable: Vec<(String, usize, usize)> = Vec::new();
    let mut unrepresented: Vec<String> = Vec::new();
    for name in selection.obligations {
        let Some((clause, key)) = clauses
            .iter()
            .find(|clause| &clause.name == name)
            .and_then(|clause| clause.obligation.as_ref().map(|key| (clause, key)))
        else {
            slots.push(Some(Record {
                obligation: name.clone(),
                disposition: Disposition::Refused,
                conditions: Vec::new(),
                causes: vec![json!({"kind": "not-an-obligation", "name": name})],
                regions: Vec::new(),
            }));
            continue;
        };
        let root = *graph
            .by_key
            .get(key)
            .ok_or_else(|| internal("an obligation's clause is not a node of the package"))?;
        if clause.construct == HYPERPROPERTY {
            if let Err((setting, bound)) = graph.admit_refusal_node(root, &mut progress) {
                return Ok(Mapped::Incomplete { setting, bound });
            }
            unlowered = Some(graph.unlowered(
                name,
                root,
                None,
                "this build does not lower hyperproperties",
                false,
            )?);
            break;
        }
        let closure = match graph.admit_closure(root, &mut progress) {
            Ok(closure) => closure,
            Err((setting, bound)) => return Ok(Mapped::Incomplete { setting, bound }),
        };
        let index = slots.len();
        slots.push(None);
        let flows = graph.flows(&closure)?;
        if !flows.is_empty() {
            if let Some(slot) = slots.last_mut() {
                *slot = Some(Record {
                    obligation: name.clone(),
                    disposition: Disposition::Unrepresented,
                    conditions: Vec::new(),
                    causes: flows
                        .into_iter()
                        .map(|position| graph.cause(selection.target, position))
                        .collect::<Result<_>>()?,
                    regions: Vec::new(),
                });
            }
            unrepresented.push(name.clone());
            continue;
        }
        if !matches!(
            clause.construct,
            "state/state_clause" | "temporal/temporal_clause"
        ) {
            unlowered = Some(graph.unlowered(name, root, Some(clause.construct), "", false)?);
            break;
        } else if clause.bounded && clause.population_bounds.is_empty() {
            unlowered = Some(graph.unlowered(
                name,
                root,
                Some("model/bound"),
                "a `bound` declaration bounds the population, and this build does not lower population bounds",
                false,
            )?);
            break;
        } else {
            lowerable.push((name.clone(), root, index));
        }
    }
    let module = module_name(identity);
    let mut lowered = None;
    if unlowered.is_none() && !lowerable.is_empty() {
        let wanted: Vec<(String, usize)> = lowerable
            .iter()
            .map(|(name, root, _)| (name.clone(), *root))
            .collect();
        let selected_obligations: BTreeSet<&str> =
            lowerable.iter().map(|(name, _, _)| name.as_str()).collect();
        let population_bounds = clauses
            .iter()
            .filter(|clause| selected_obligations.contains(clause.name.as_str()))
            .flat_map(|clause| clause.population_bounds.iter().cloned())
            .collect::<Vec<_>>();
        match lower::lower(
            &graph,
            exec,
            models,
            initial,
            selection.target,
            &module,
            &wanted,
            &population_bounds,
        ) {
            Ok(mut done) => {
                for (name, _, index) in &lowerable {
                    let conditions = done.conditions.remove(name).unwrap_or_default();
                    let Some(slot) = slots.get_mut(*index) else {
                        continue;
                    };
                    *slot = Some(Record {
                        obligation: name.clone(),
                        disposition: if conditions.is_empty() {
                            Disposition::Preserved
                        } else {
                            Disposition::Conditional
                        },
                        conditions,
                        causes: Vec::new(),
                        regions: done.regions.remove(name).unwrap_or_default(),
                    });
                }
                lowered = Some(done);
            }
            Err(lower::LowerFailure::Stop(stop)) => return Err(ExportError::Stopped(stop)),
            Err(lower::LowerFailure::Refusal(refusal)) => {
                let obligation = match refusal.obligation {
                    Some(obligation) => obligation,
                    None => lowerable
                        .first()
                        .map(|(name, _, _)| name.clone())
                        .ok_or_else(|| internal("a lowering refusal has no obligation"))?,
                };
                let at = refusal.node.or_else(|| {
                    lowerable
                        .iter()
                        .find(|(name, _, _)| *name == obligation)
                        .map(|(_, root, _)| *root)
                });
                let fault = refusal.construct == "checked package";
                unlowered = Some(
                    graph.unlowered(
                        &obligation,
                        at.unwrap_or_default(),
                        (refusal.node.is_none()
                            || refusal.construct == "timed_model/clock_guard/families")
                            .then_some(refusal.construct.as_str()),
                        &refusal.detail,
                        fault,
                    )?,
                );
            }
        }
    }
    let mut skeleton = None;
    if unlowered.is_none() && !unrepresented.is_empty() {
        match hybrid_mode_skeleton(
            &graph,
            clauses,
            &unrepresented,
            selection.target,
            lowered.is_some(),
        )? {
            hybrid::Skeleton::Assembled(body) => skeleton = Some(body),
            hybrid::Skeleton::Unlowered(refusal) => unlowered = Some(refusal),
            hybrid::Skeleton::Absent => {
                let name = unrepresented
                    .first()
                    .ok_or_else(|| internal("an unrepresented obligation has no name"))?;
                let root = clauses
                    .iter()
                    .find(|clause| &clause.name == name)
                    .and_then(|clause| clause.obligation.as_ref())
                    .and_then(|key| graph.by_key.get(key).copied())
                    .ok_or_else(|| internal("an unrepresented obligation has no clause node"))?;
                unlowered = Some(graph.unlowered(
                    name,
                    root,
                    None,
                    "this build writes the representable skeleton of exactly one hybrid model per export",
                    false,
                )?);
            }
        }
    }
    if unlowered.is_some() {
        return Ok(Mapped::Assembled {
            text: String::new(),
            name_map: Vec::new(),
            records: slots.into_iter().flatten().collect(),
            unlowered,
            projected_nodes: progress.nodes,
            regions_written: 0,
        });
    }
    let mut records = settle(slots)?;
    let (layout, name_map) = match (lowered, skeleton) {
        (Some(done), None) => (done.layout, done.name_map),
        (None, Some(body)) => body.module(&module)?,
        (Some(done), Some(body)) => {
            let mut shift = 0;
            let overflow = || internal("a joined output region overflows");
            let joined = body.join((done.layout, done.name_map), &mut shift)?;
            for record in &mut records {
                for region in &mut record.regions {
                    *region = (
                        region.0.checked_add(shift).ok_or_else(overflow)?,
                        region.1.checked_add(shift).ok_or_else(overflow)?,
                    );
                }
            }
            joined
        }
        (None, None) => {
            if records
                .iter()
                .any(|record| record.disposition != Disposition::Refused)
            {
                return Err(internal("an obligation the export states has no output"));
            }
            // FSpec FR-811: a module with no definitions only when no
            // requested name resolves to an obligation.
            let layout = match selection.target {
                Target::Tla => Layout::new(format!("---- MODULE {module} ----\n"), "====\n"),
                Target::Lean => {
                    Layout::new(format!("namespace {module}\n"), format!("end {module}\n"))
                }
            };
            (layout, Vec::new())
        }
    };
    let (text, regions_written) = if records.iter().any(|record| record.fails(selection.floor)) {
        (String::new(), 0)
    } else {
        match layout.write(effective.output_bytes, || progress.admit_step()) {
            Ok(written) => written,
            Err((setting, bound)) => return Ok(Mapped::Incomplete { setting, bound }),
        }
    };
    Ok(Mapped::Assembled {
        text,
        name_map,
        records,
        unlowered: None,
        projected_nodes: progress.nodes,
        regions_written,
    })
}

/// FSpec FR-121: every requested name has exactly one record, and every
/// `preserved` or `conditional` record claims at least one output region. A
/// mapper that leaves a slot empty or writes no region for an obligation it
/// states fails (FR-817 exit `30`) rather than assembling a package that
/// omits the obligation.
#[implements("FSpec-FR-121-AC-1", "FSpec-FR-121-AC-2", "FSpec-FR-121-AC-3")]
fn settle(slots: Vec<Option<Record>>) -> Result<Vec<Record>> {
    slots
        .into_iter()
        .map(|slot| {
            let record = slot.ok_or_else(|| internal("a requested obligation has no record"))?;
            if matches!(
                record.disposition,
                Disposition::Preserved | Disposition::Conditional
            ) && record.regions.is_empty()
            {
                return Err(ExportError::Mapper {
                    construct: record.obligation.clone(),
                    reason: format!(
                        "the mapper wrote no output region for the {} obligation",
                        record.disposition.name()
                    ),
                });
            }
            Ok(record)
        })
        .collect()
}

/// Keep the selected hybrid's discrete model when its flow-dependent claim
/// is unrepresented, under either target, and beside the module of the
/// other lowered obligations when `joined`.
#[implements("FSpec-FR-811-AC-7", "FSpec-FR-812-AC-7", "FR-1035-AC-2")]
fn hybrid_mode_skeleton(
    graph: &Graph<'_>,
    clauses: &[ClauseFact],
    requested: &[String],
    target: Target,
    joined: bool,
) -> Result<hybrid::Skeleton> {
    let selected: BTreeSet<&str> = requested.iter().map(String::as_str).collect();
    let closure: BTreeSet<usize> = clauses
        .iter()
        .filter(|clause| selected.contains(clause.name.as_str()))
        .filter_map(|clause| clause.obligation.as_ref())
        .filter_map(|key| graph.by_key.get(key).copied())
        .flat_map(|root| graph.closure(root))
        .collect();
    let model_positions: BTreeSet<usize> = closure
        .iter()
        .copied()
        .filter(|&position| {
            let node = graph.node(position);
            graph.package.node_kind(&node.node_id)
                == Some(filament_contract_model::CheckedNodeKind::Hybrid(
                    filament_contract_model::HybridForm::Model,
                ))
        })
        .collect();
    if model_positions.len() != 1 {
        return Ok(hybrid::Skeleton::Absent);
    }
    let Some(&model_position) = model_positions.iter().next() else {
        return Ok(hybrid::Skeleton::Absent);
    };
    hybrid::lower(
        graph,
        model_position,
        requested,
        target,
        joined,
        &closure,
        clauses,
    )
}

/// Ensure a protocol-required temporal subject has the static role bindings
/// that the analyzer would require before the exporter classifies it.
#[ix_trace_rs::string_edge]
fn validate_protocol_bindings(
    graph: &Graph<'_>,
    exec: &EvalContext<'_>,
    clauses: &[ClauseFact],
    initial: Option<&Value>,
    selection: &MapSelection<'_>,
) -> Result<()> {
    let selected: BTreeSet<_> = selection.obligations.iter().map(String::as_str).collect();
    if selection.has_universes {
        return Err(ExportError::Request {
            path: "/request/export/universes".to_owned(),
            cause: "unsupported-selection",
            reason: "explicit universes are outside the lowered temporal protocol subset"
                .to_owned(),
        });
    }
    let mut required_protocols = BTreeSet::new();
    for clause in clauses
        .iter()
        .filter(|clause| selected.contains(clause.name.as_str()))
    {
        let Some(key) = &clause.obligation else {
            continue;
        };
        let Some(root) = graph.by_key.get(key).copied() else {
            continue;
        };
        if clause.construct != "temporal/temporal_clause" {
            continue;
        }
        let node = graph.node(root);
        // Formula expansion can exhaust the bounded temporal view before it
        // exposes requirements. The admitted activation relation carries the
        // requirement edges independently, so preflight can still validate
        // supplied bindings without replacing the lowerer's typed refusal.
        let protocols: Vec<CheckedNodeId> = match fsl_package::checked_views::temporal_subject(
            graph.package,
            &node.node_id,
            exec.bounds(),
            exec.builder(),
        ) {
            Err(stop) => return Err(ExportError::Stopped(stop)),
            Ok(Ok(subject)) => subject
                .requirements()
                .iter()
                .map(|id| (*id).clone())
                .collect(),
            Ok(Err(_)) => graph
                .package
                .protocol_activation_relation()
                .into_iter()
                .filter(|row| row.required_temporal == node.node_id)
                .map(|row| row.clause)
                .collect(),
        };
        for protocol_id in &protocols {
            let Some(protocol_position) = graph.position(protocol_id) else {
                return Err(internal("a temporal requirement names no package protocol"));
            };
            let protocol_node = graph.node(protocol_position);
            let Ok((_, protocol_name)) = fsl_package::protocol_view::declaration(protocol_node)
            else {
                return Err(internal(
                    "a temporal requirement has no protocol declaration",
                ));
            };
            if protocol_name.is_empty() {
                return Err(internal(
                    "a temporal requirement has an empty protocol name",
                ));
            }
            let protocol_name = protocol_name
                .iter()
                .map(|part| part.as_ref())
                .collect::<Vec<_>>()
                .join("::");
            required_protocols.insert(protocol_name.to_owned());
            let Some((binding_index, binding)) = selection
                .protocols
                .iter()
                .enumerate()
                .find(|(_, binding)| binding.protocol == protocol_name)
            else {
                return Err(ExportError::Request {
                    path: "/request/export/protocols".to_owned(),
                    cause: "wrong-role-mapping",
                    reason: format!("the required protocol `{protocol_name}` has no binding"),
                });
            };
            if binding.over.is_none() {
                return Err(ExportError::Request {
                    path: format!("/request/export/protocols/{binding_index}/over"),
                    cause: "wrong-role-mapping",
                    reason: "the required protocol binding has no `over` selection".to_owned(),
                });
            }
            let selected_models: Vec<_> = graph.package.selected_model_packages().collect();
            let selected_model = initial
                .and_then(|state| state.pointer("/model/identity"))
                .and_then(Value::as_str);
            if selected_model.is_some_and(|identity| !selected_models.contains(&identity)) {
                return Err(ExportError::Request {
                    path: format!("/request/export/protocols/{binding_index}/over"),
                    cause: "wrong-role-mapping",
                    reason: "the initial snapshot does not belong to a selected model package"
                        .to_owned(),
                });
            }
            let Some(over) = binding.over.as_ref() else {
                return Err(internal(
                    "the protocol over selection disappeared after validation",
                ));
            };
            if let Some(initial) = initial {
                let population = initial
                    .get("populations")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .find(|row| {
                        row.get("population").and_then(Value::as_str)
                            == Some(over.reference.population.as_str())
                    });
                if !population.is_some_and(|row| row.get("complete") == Some(&Value::Bool(true))) {
                    return Err(ExportError::Request {
                        path: format!("/request/export/protocols/{binding_index}/over"),
                        cause: "wrong-role-mapping",
                        reason: "the selected `over` population must be complete in the initial snapshot"
                            .to_owned(),
                    });
                }
                let selected_object = population
                    .and_then(|row| row.get("objects"))
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .find(|object| {
                        object.get("key").and_then(Value::as_str)
                            == Some(over.reference.key.as_str())
                    });
                let Some((protocol_over_type, owner_model)) =
                    protocol_over_type(graph, protocol_node)
                else {
                    return Err(ExportError::Request {
                        path: format!("/request/export/protocols/{binding_index}/over"),
                        cause: "wrong-role-mapping",
                        reason:
                            "the protocol `over` parameter has no selected object type identity"
                                .to_owned(),
                    });
                };
                if selected_model.is_some_and(|model| model != owner_model)
                    || selected_object.is_none_or(|object| {
                        object.get("type").and_then(Value::as_str)
                            != Some(protocol_over_type.as_str())
                    })
                {
                    return Err(ExportError::Request {
                        path: format!("/request/export/protocols/{binding_index}/over"),
                        cause: "wrong-role-mapping",
                        reason: "the selected `over` population, key, and protocol input type must identify one object in the initial snapshot"
                            .to_owned(),
                    });
                }
            }
            let view =
                fsl_package::protocol_view::protocol_view(graph.package, &protocol_node.node_id)
                    .map_err(|_| internal("a required protocol has no readable view"))?;
            validate_capacity_bindings(graph, &view, binding, binding_index)?;
            let mut required_roles = BTreeSet::new();
            for role_id in view.roles() {
                let Some(role_position) = graph.position(role_id) else {
                    return Err(internal("a protocol role names no package node"));
                };
                let role_node = graph.node(role_position);
                let Ok((_, role_name)) = fsl_package::protocol_view::declaration(role_node) else {
                    return Err(internal("a protocol role has no declaration"));
                };
                let Some(role_name) = role_name.last() else {
                    return Err(internal("a protocol role has an empty declaration name"));
                };
                let role_name = role_name.as_ref();
                let role_path = pointer_token(role_name);
                if fsl_package::protocol_view::role_is_replicated(role_node)
                    .map_err(|_| internal("a protocol role has no readable replication mode"))?
                {
                    return Err(ExportError::Request {
                        path: format!(
                            "/request/export/protocols/{binding_index}/roles/{role_path}"
                        ),
                        cause: "unsupported-selection",
                        reason: "replicated protocol roles are outside the lowered subset"
                            .to_owned(),
                    });
                }
                let role_model = match role_model_binding(graph, role_node)? {
                    RoleModelBinding::Type(Some(model)) => Some(model),
                    RoleModelBinding::Type(None) => {
                        return Err(ExportError::Request {
                            path: format!(
                                "/request/export/protocols/{binding_index}/roles/{role_path}"
                            ),
                            cause: "wrong-role-mapping",
                            reason: format!(
                                "the static role `{role_name}` is not declared on a selected model type"
                            ),
                        });
                    }
                    RoleModelBinding::WholeModel(selection) => {
                        if !selected_models.contains(&selection.as_str()) {
                            return Err(ExportError::Request {
                                path: format!(
                                    "/request/export/protocols/{binding_index}/roles/{role_path}"
                                ),
                                cause: "wrong-role-mapping",
                                reason: format!(
                                    "the whole-model role is auto-bound to a selected model and cannot select `{selection}`"
                                ),
                            });
                        }
                        None
                    }
                };
                let type_bound = role_model.is_some();
                if let Some(role_model) = &role_model {
                    required_roles.insert(role_name.to_owned());
                    if !selected_models.contains(&role_model.as_str()) {
                        return Err(ExportError::Request {
                            path: format!(
                                "/request/export/protocols/{binding_index}/roles/{role_path}"
                            ),
                            cause: "wrong-role-mapping",
                            reason: format!(
                                "the static role `{role_name}` is declared on unselected model `{role_model}`"
                            ),
                        });
                    }
                }
                let role_binding_is_valid = if let Some(role_model) = role_model {
                    binding.roles.get(role_name).is_some_and(|role| {
                        role.kind == "model-binding" && role.selection == role_model
                    })
                } else {
                    !binding.roles.contains_key(role_name)
                };
                if !role_binding_is_valid {
                    return Err(ExportError::Request {
                        path: format!(
                            "/request/export/protocols/{binding_index}/roles/{role_path}"
                        ),
                        cause: "wrong-role-mapping",
                        reason: if type_bound {
                            format!("the required static role `{role_name}` has no model binding")
                        } else {
                            format!(
                                "the whole-model role `{role_name}` is auto-bound and must not have a request binding"
                            )
                        },
                    });
                }
            }
            if binding
                .roles
                .keys()
                .any(|role| !required_roles.contains(role))
            {
                return Err(ExportError::Request {
                    path: format!("/request/export/protocols/{binding_index}/roles"),
                    cause: "wrong-role-mapping",
                    reason:
                        "the protocol binding names a role that is not declared by the protocol"
                            .to_owned(),
                });
            }
        }
    }
    if selection
        .protocols
        .iter()
        .any(|binding| !required_protocols.contains(&binding.protocol))
    {
        return Err(ExportError::Request {
            path: "/request/export/protocols".to_owned(),
            cause: "wrong-role-mapping",
            reason:
                "the request binds a protocol that is not required by a selected temporal clause"
                    .to_owned(),
        });
    }
    Ok(())
}

fn pointer_token(value: &str) -> String {
    value.replace('~', "~0").replace('/', "~1")
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_eval::context::EvalContext;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1015-AC-11", "FR-1015-AC-12", "FSpec-FR-817-AC-12")]
    fn classification_reads_only_admitted_unique_nodes() {
        for (nodes, steps, expected, observed) in [
            (3, 0, "export.steps", &[][..]),
            (3, 1, "export.steps", &[0][..]),
            (1, 1, "export.nodes", &[0][..]),
        ] {
            let limits = EffectiveLimits {
                output_bytes: 0,
                nodes,
                steps,
            };
            let mut progress = ProjectionProgress {
                limits: &limits,
                nodes: 0,
                remaining_steps: steps,
            };
            let mut read = Vec::new();
            assert_eq!(
                DependencyClosures::default().admit(0, &mut progress, |position| {
                    read.push(position);
                    vec![1]
                }),
                Err((expected, steps))
            );
            assert_eq!(read, observed);
        }

        let limits = EffectiveLimits {
            output_bytes: 0,
            nodes: 3,
            steps: 3,
        };
        let mut progress = ProjectionProgress {
            limits: &limits,
            nodes: 0,
            remaining_steps: 3,
        };
        let mut closures = DependencyClosures::default();
        let mut read = Vec::new();
        let mut dependencies = |position| {
            read.push(position);
            match position {
                0 | 2 => vec![1],
                1 => Vec::new(),
                _ => panic!("a denied node must not be read"),
            }
        };
        assert_eq!(
            closures.admit(0, &mut progress, &mut dependencies),
            Ok(BTreeSet::from([0, 1]))
        );
        assert_eq!(
            closures.admit(2, &mut progress, &mut dependencies),
            Ok(BTreeSet::from([1, 2]))
        );
        assert_eq!(
            closures.admit(3, &mut progress, &mut dependencies),
            Err(("export.nodes", 3))
        );
        assert_eq!(read, [0, 1, 2]);
        assert_eq!(progress.nodes, 3);
        assert_eq!(progress.remaining_steps, 0);
    }

    fn guard_family_refusal(target: Target) {
        let bounds = fsl_replay_spine::route::test_bounds();
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let directory = fsl_package::test_support::fspec_directory().unwrap();
        let mut wire: Value = serde_json::from_slice(
            &std::fs::read(
                directory
                    .path()
                    .join("proposals/checked-package-v2/fixtures/positive-guard-families.json"),
            )
            .unwrap(),
        )
        .unwrap();
        let population_carrier = serde_json::from_str(include_str!(
            "../../tests/fixtures/guard-families-base-bound-carrier-patch.json"
        ))
        .unwrap();
        fsl_package::test_support::apply_json_patch(&mut wire, &population_carrier).unwrap();
        let patch: Value = serde_json::from_str(include_str!(
            "../../tests/fixtures/guard-families-selected-subject-patch.json"
        ))
        .unwrap();
        fsl_package::test_support::apply_json_patch(&mut wire, &patch).unwrap();
        let bytes =
            include_bytes!("../../tests/fixtures/guard-families-selected-subject.canonical.json");
        assert_eq!(
            serde_json::from_slice::<Value>(bytes).unwrap(),
            wire,
            "stored input matches the authored claim patch"
        );
        let admitted = fsl_package::test_support::admitted_fixture_bytes(
            "fixtures/positive-guard-families.json",
            bytes,
        )
        .unwrap();
        let document = std::fs::read(
            directory
                .path()
                .join("proposals/checked-package-v2/domain-package-acme-guard-families.json"),
        )
        .unwrap();
        let nodes = &admitted.resolved_graph().nodes;
        assert_eq!(nodes[27].semantic_type, nodes[65].semantic_type);
        assert_ne!(nodes[99].semantic_type, nodes[27].semantic_type);
        assert_eq!(nodes[99].semantic_type, nodes[98].node_id);
        assert_eq!(
            serde_json::to_value(&nodes[98].body).unwrap()["members"][0]["target"],
            serde_json::to_value(&nodes[97].node_id).unwrap()
        );
        assert_eq!(
            serde_json::to_value(&nodes[97].node_id).unwrap()["path"][2],
            "ix://acme/orders/Gadget"
        );
        let mapped_for = |package: &CheckedPackageV2, name: &str| {
            let clauses = package_clauses(package, &exec).unwrap();
            let names = vec![name.to_owned()];
            let selection = MapSelection::new(target, &names, &[], false);
            map_package(
                package,
                &exec,
                "guard-families",
                &clauses,
                std::slice::from_ref(&document),
                None,
                &selection,
                &crate::ExportRequestLimits::default().effective(),
            )
            .unwrap()
        };
        for name in ["GroupedSubject", "Clause0"] {
            let mapped = mapped_for(&admitted, name);
            let Mapped::Assembled {
                text,
                unlowered: Some(unlowered),
                records,
                ..
            } = mapped
            else {
                panic!("{} must expose a typed unsupported family", target.family())
            };
            assert_eq!(unlowered.construct, "timed_model/clock_guard/families");
            assert!(unlowered.detail.contains("selected-slot union"));
            assert_eq!(unlowered.obligation, name);
            assert!(!unlowered.fault);
            let actual = &admitted.resolved_graph().nodes[94].node_id;
            assert_eq!(
                unlowered.node,
                fsl_replay::shared_wire::node_id_text::node_text(actual).unwrap()
            );
            let mut locus = serde_json::to_value(
                &admitted
                    .source_map()
                    .iter()
                    .find(|row| row.node_id == *actual)
                    .unwrap()
                    .regions[0],
            )
            .unwrap();
            locus["kind"] = json!("region");
            assert_eq!(unlowered.locus, locus);
            assert!(text.is_empty(), "no partial target source");
            assert!(records
                .iter()
                .all(|record| record.disposition != Disposition::Preserved));
        }
        let legacy = fsl_package::test_support::admitted_fixture_bytes(
            "fixtures/positive-guard-families.json",
            include_bytes!("../../tests/fixtures/guard-families-legacy.canonical.json"),
        )
        .unwrap();
        assert!(fsl_package::TimedModelNodes::from_admitted(
            &legacy,
            exec.bounds(),
            exec.builder()
        )
        .unwrap()
        .iter()
        .flat_map(|model| &model.guards)
        .all(|guard| guard.parts.iter().all(|part| part.families.is_empty())));
        assert!(legacy
            .resolved_graph()
            .nodes
            .iter()
            .any(|node| node.node_id == nodes[97].node_id));
        let with_family = mapped_for(&admitted, "UnrelatedSubject");
        let without_family = mapped_for(&legacy, "UnrelatedSubject");
        assert_same_family_mapping(&with_family, &without_family, &admitted, &legacy, &exec);
    }

    fn assert_same_family_mapping(
        left: &Mapped,
        right: &Mapped,
        left_package: &CheckedPackageV2,
        right_package: &CheckedPackageV2,
        exec: &EvalContext<'_>,
    ) {
        let (
            Mapped::Assembled {
                text: lt,
                name_map: ln,
                records: lr,
                unlowered: Some(lu),
                projected_nodes: lw,
                regions_written: lg,
            },
            Mapped::Assembled {
                text: rt,
                name_map: rn,
                records: rr,
                unlowered: Some(ru),
                projected_nodes: rw,
                regions_written: rg,
            },
        ) = (left, right)
        else {
            panic!("both selected subjects retain their full unsupported outcome")
        };
        assert_eq!(lt, rt);
        assert_eq!(ln, rn);
        assert_eq!(lr, rr);
        assert_eq!(lw, rw);
        assert_eq!(lg, rg);
        assert_eq!(
            (
                &lu.obligation,
                &lu.construct,
                &lu.detail,
                &lu.locus,
                lu.fault
            ),
            (
                &ru.obligation,
                &ru.construct,
                &ru.detail,
                &ru.locus,
                ru.fault
            )
        );
        assert_eq!(
            gadget_clause_key(left_package, &lu.node, exec),
            gadget_clause_key(right_package, &ru.node, exec),
            "the exact native node fields resolve to the same structural clause key"
        );
        assert_eq!(lu.obligation, "UnrelatedSubject");
        assert_eq!(lu.construct, "temporal/temporal_clause");
        assert!(lu.detail.contains("outside the supported infinite-trace"));
    }

    fn gadget_clause_key(
        package: &CheckedPackageV2,
        native_node: &str,
        exec: &EvalContext<'_>,
    ) -> NodeKey {
        let graph = Graph::new(package, exec).unwrap();
        let id: Value = serde_json::from_str(native_node).unwrap();
        let position = graph
            .position_of(&id)
            .expect("the reported native node exists unchanged");
        let clauses = package_clauses(package, exec).unwrap();
        let clause = clauses
            .iter()
            .find(|clause| clause.name == "UnrelatedSubject")
            .unwrap();
        let key = clause.obligation.as_ref().unwrap();
        assert_eq!(graph.by_key.get(key), Some(&position));
        let body = serde_json::to_value(&graph.node(position).body).unwrap();
        let over = graph.position_of(&body["arguments"][0]["target"]).unwrap();
        let ty = graph.position(&graph.node(over).semantic_type).unwrap();
        let reference = serde_json::to_value(&graph.node(ty).body).unwrap();
        let subject = graph
            .position_of(&reference["members"][0]["target"])
            .unwrap();
        assert_eq!(
            serde_json::to_value(&graph.node(subject).node_id).unwrap()["path"],
            json!(["model", "object_type", "ix://acme/orders/Gadget"])
        );
        key.clone()
    }

    #[test]
    #[trace("FSpec-FR-813-AC-24")]
    fn guard_families_tla_consumer_names_the_guard_and_construct() {
        guard_family_refusal(Target::Tla);
    }

    #[test]
    #[trace("FSpec-FR-813-AC-24")]
    fn guard_families_lean_consumer_names_the_guard_and_construct() {
        guard_family_refusal(Target::Lean);
    }

    fn node(name: &str) -> CheckedNodeId {
        CheckedNodeId {
            package: "fixture".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 0,
        }
    }

    fn record(disposition: Disposition, regions: Vec<(usize, usize)>) -> Record {
        Record {
            obligation: "Bounded".to_owned(),
            disposition,
            conditions: Vec::new(),
            causes: Vec::new(),
            regions,
        }
    }

    /// FSpec FR-121-AC-1/AC-3: a requested name left with no record, and a
    /// `preserved` or `conditional` record with no output region, are mapper
    /// failures, never an assembled record set; a stated record with its
    /// region and an unrepresented record with none settle.
    #[trace("FSpec-TC-154", "FSpec-FR-121-AC-3")]
    #[trace("FSpec-TC-150", "FSpec-FR-121-AC-1")]
    #[test]
    fn an_obligation_with_no_record_or_no_region_fails_the_mapper() {
        assert!(matches!(
            settle(vec![
                Some(record(Disposition::Preserved, vec![(0, 4)])),
                None
            ]),
            Err(ExportError::Mapper { .. })
        ));
        for disposition in [Disposition::Preserved, Disposition::Conditional] {
            assert!(matches!(
                settle(vec![Some(record(disposition, Vec::new()))]),
                Err(ExportError::Mapper { construct, .. }) if construct == "Bounded"
            ));
        }
        let settled = settle(vec![
            Some(record(Disposition::Preserved, vec![(0, 4)])),
            Some(record(Disposition::Unrepresented, Vec::new())),
        ])
        .expect("complete records settle");
        assert_eq!(settled.len(), 2);
    }

    /// FR-356-AC-10: a 100,000-deep checked term whose innermost member
    /// references the object type is walked on a 512 KiB stack, and the
    /// first matching reference in pre-order is that target. The term is
    /// leaked rather than dropped.
    #[trace("TC-3246", "FR-356-AC-10")]
    #[test]
    fn a_100000_deep_checked_term_finds_its_object_reference_on_a_small_stack() {
        let found = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut term = CheckedTerm::Aggregate {
                    members: vec![
                        CheckedTerm::Reference {
                            target: node("Other"),
                        },
                        CheckedTerm::Reference {
                            target: node("Target"),
                        },
                    ],
                    temporal_profile: None,
                };
                for _ in 0..100_000 {
                    term = CheckedTerm::Aggregate {
                        members: vec![term],
                        temporal_profile: None,
                    };
                }
                let term: &'static CheckedTerm = Box::leak(Box::new(term));
                let target = node("Target");
                object_reference(term, |found| *found == target).cloned()
            })
            .expect("spawn the small-stack thread")
            .join()
            .expect("the small-stack thread finishes");
        assert_eq!(found, Some(node("Target")));
    }
}
