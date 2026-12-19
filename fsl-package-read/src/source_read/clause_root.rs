// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337 "Outputs" and "Behavior", FR-337-AC-5 (TC-1079): the I2 lookup of
//! a temporal clause's root from an admitted `filament.checked-package/v3`.
//!
//! Each `claim` occurrence of a `temporal`/`temporal_clause` node is one
//! declaration of the clause: its identity triple is `[node, "claim",
//! ordinal]` (an O-07 occurrence key), and its `over` node is the
//! `value`/`parameter` node the first argument of its
//! `filament.op.temporal.clause` application references. A consumer takes
//! both from the package alone (FR-337 "Behavior"), never from its caller.
//!
//! A triple naming a node the package does not hold, a node that is not a
//! `temporal`/`temporal_clause` node, or an occurrence the node does not
//! carry (another role, another ordinal) is [`ClauseRootUnresolved`]: a
//! lookup result, not an FR-370 package refusal, since the package itself
//! is well formed. The caller decides what it means (FR-338).

use ix_trace_rs::implements;

use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrence, CheckedOccurrenceRole, CheckedPackage as IrCheckedPackage,
    CheckedSemanticNodeV2, CheckedTerm, TemporalForm,
};

use crate::wire_id::WireGraph;
use filament_exact::{NodeKey, Origin, Role};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;

/// One declaration of an admitted temporal clause: its identity triple and
/// its `over` node (FR-337 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseRoot {
    occurrence: OccurrenceKey,
    over: Option<NodeKey>,
    captures: Vec<Option<NodeKey>>,
}

impl ClauseRoot {
    /// The identity triple `[node, "claim", ordinal]`.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The `value`/`parameter` node of the clause's `over` parameter, or
    /// `None` for a clause with no `over` parameter (a valid result, not a
    /// refusal).
    pub fn over(&self) -> Option<&NodeKey> {
        self.over.as_ref()
    }

    /// Capture parameter identities in declaration order. An unread parameter
    /// absent from the clause's reachable graph has no identity here.
    pub fn captures(&self) -> &[Option<NodeKey>] {
        &self.captures
    }
}

/// Resolve capture binders through the admitted temporal and predicate views.
/// Those views expand node-held operand slots before following references.
#[implements("FR-338-AC-27")]
fn capture_parameters(
    package: &IrCheckedPackage,
    declaration: &filament_contract_model::CheckedNodeId,
) -> Result<Vec<Option<NodeKey>>, InternalFault> {
    use crate::checked_views::temporal_subject;
    let subject = temporal_subject(package, declaration).map_err(|_| NODE_ID_FAULT)?;
    let graph = super::wire_graph(package).map_err(|_| NODE_ID_FAULT)?;
    subject
        .capture_parameters()
        .iter()
        .map(|parameter| {
            parameter
                .map(|parameter| graph.key(parameter).map_err(|_| NODE_ID_FAULT))
                .transpose()
        })
        .collect()
}

pub use crate::read::ClauseRootUnresolved;

/// A broken invariant between IR's admission and this lookup.
const NODE_ID_FAULT: InternalFault = InternalFault::new("I2", "admitted-node-id-is-a-wire-node-id");

/// Whether `node` is a `temporal`/`temporal_clause` node.
fn is_clause(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
}

/// The `over` node of the clause node `node`: the `target` of its body
/// application's first argument, which IR's reader admitted as a reference
/// to a `value`/`parameter` node (FSpec FR-370 reader order). `None` when
/// that argument names no target.
#[implements("FR-621-AC-31")]
fn over_of(
    graph: &WireGraph,
    node: &CheckedSemanticNodeV2,
) -> Result<Option<NodeKey>, InternalFault> {
    over_target(node)
        .map(|target| graph.key(target).map_err(|_| NODE_ID_FAULT))
        .transpose()
}

#[implements("FR-621-AC-31")]
fn over_target(node: &CheckedSemanticNodeV2) -> Option<&filament_contract_model::CheckedNodeId> {
    let CheckedTerm::Application { arguments, .. } = &node.body else {
        return None;
    };
    let Some(CheckedTerm::Reference { target }) = arguments.first() else {
        return None;
    };
    Some(target)
}

#[implements("FR-621-AC-31")]
#[doc(hidden)]
pub fn emitted_identity(
    graph: &WireGraph,
    holder: usize,
    node: &CheckedSemanticNodeV2,
) -> Result<Option<fsl_package_base::EmissionIdentity>, InternalFault> {
    if !is_clause(node) {
        return Ok(None);
    }
    let over = over_target(node)
        .map(|target| graph.key_in_row(holder, target).map_err(|_| NODE_ID_FAULT))
        .transpose()?;
    Ok(Some(fsl_package_base::internal::emission_identity(
        fsl_package_base::EmissionIdentityKind::Temporal,
        over,
    )))
}

/// Bind a graph-only row to the original checked declaration. The writer
/// cannot choose a parameter or make an unconfigured clock available.
///
/// # Errors
/// Refuses a different occurrence, parameter or missing declaration clock.
#[implements("FR-337-AC-5", "FR-621-AC-31")]
pub fn retained_temporal_over(
    package: &fsl_package_base::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    occurrence: &OccurrenceKey,
    identity: &fsl_package_base::EmissionIdentity,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<NodeKey, ClauseRootUnresolved> {
    let unresolved = || ClauseRootUnresolved {
        root: occurrence.clone(),
    };
    if *occurrence != OccurrenceKey::new(node.identity().clone(), node.claim().clone())
        || identity.over() != Some(node.over())
    {
        return Err(unresolved());
    }
    validate_temporal_clock_selection(package, node, occurrence, selections)?;
    Ok(node.over().clone())
}

/// Validate the selected declaration's clock even when root lookup uses a held
/// read, package view or reference literal instead of the retained graph route.
///
/// # Errors
/// Preserves the unresolved declaration and required configuration identity.
pub fn validate_temporal_clock_selection(
    package: &fsl_package_base::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    occurrence: &OccurrenceKey,
    selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<(), ClauseRootUnresolved> {
    use filament_checked::model::temporal::TemporalProfile;
    use filament_contract_model::ClockConfiguration;
    let unresolved = || ClauseRootUnresolved {
        root: occurrence.clone(),
    };
    let record = package.checker_record();
    let facts = record
        .temporal_clause_facts_of(node)
        .ok_or_else(unresolved)?;
    if *occurrence != OccurrenceKey::new(node.identity().clone(), node.claim().clone()) {
        return Err(unresolved());
    }
    let profile = node.clause().profile();
    let needs_clock = match profile {
        TemporalProfile::InfiniteTrace => false,
        TemporalProfile::Timed => !matches!(
            node.clause().over().1,
            filament_exact::ValueType::Reference(_)
        ),
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow => true,
    };
    if needs_clock {
        let region = record
            .checked()
            .occurrences()
            .resolve(node.identity(), node.claim())
            .and_then(|location| record.region(location))
            .ok_or_else(unresolved)?;
        let source = region.source();
        let mut matching = selections.iter().filter(|selection| {
            &selection.source == source
                && selection.declaration_span == facts.span()
                && selection.trace.is_none()
        });
        let selection = matching.next().ok_or_else(unresolved)?;
        if matching.next().is_some()
            || Some(fsl_package_base::clock_kind(&selection.clock))
                != fsl_package_base::profile_clock_kind(profile)
            || fsl_package_base::clock_configuration_invalid_field(&selection.clock).is_some()
            || !filament_semantic_value::selection::valid_selection_identity(node.clause().clock())
            || selection.definition.authority.as_ref() != "agent-ix"
            || selection.definition.identity.as_ref() != profile.identity()
        {
            return Err(unresolved());
        }
        if let ClockConfiguration::TimestampedEvent { timestamp_unit } = &selection.clock {
            if fsl_semantics::source::duration_window_units(node.clause())
                .any(|unit| !fsl_semantics::check::is_clock_unit_node(unit, timestamp_unit))
            {
                return Err(unresolved());
            }
        }
    }
    Ok(())
}
fn root(
    node: NodeKey,
    occurrence: &CheckedOccurrence,
    over: Option<NodeKey>,
    captures: Vec<Option<NodeKey>>,
) -> ClauseRoot {
    ClauseRoot {
        occurrence: OccurrenceKey::new(
            node,
            Origin::new(
                Role::new(CheckedOccurrenceRole::Claim.as_wire()),
                occurrence.ordinal,
            ),
        ),
        over,
        captures,
    }
}

/// Every declaration of every temporal clause of `package`: one
/// [`ClauseRoot`] per `claim` occurrence, in graph order and then
/// occurrence order.
pub fn clause_roots(package: &IrCheckedPackage) -> Result<Vec<ClauseRoot>, InternalFault> {
    let mut roots = Vec::new();
    // A hyper clause's body wrapper is a `temporal_clause` node that is no
    // clause root of its own (FR-488 "Outputs").
    let wrappers = super::hyper_wrappers(package);
    let graph = super::wire_graph(package).map_err(|_| NODE_ID_FAULT)?;
    for (node, id) in package
        .resolved_graph()
        .nodes
        .iter()
        .zip(graph.keys())
        .filter(|(node, _)| is_clause(node) && !wrappers.contains(&node.node_id))
    {
        let over = over_of(&graph, node)?;
        let captures = capture_parameters(package, &node.node_id)?;
        roots.extend(
            node.occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
                .map(|occurrence| root(id.clone(), occurrence, over.clone(), captures.clone())),
        );
    }
    Ok(roots)
}

/// Resolve the clause root `triple` in `package`: the declaration it names,
/// or [`ClauseRootUnresolved`] at `triple`.
pub(crate) fn resolve_clause_root_base(
    package: &IrCheckedPackage,
    triple: &OccurrenceKey,
) -> Result<ClauseRoot, ClauseRootUnresolved> {
    let unresolved = || ClauseRootUnresolved {
        root: triple.clone(),
    };
    let graph = super::wire_graph(package).map_err(|_| unresolved())?;
    let node = graph
        .index_of(triple.node())
        .and_then(|at| {
            package
                .resolved_graph()
                .nodes
                .get(usize::try_from(at).ok()?)
        })
        .filter(|node| is_clause(node))
        .ok_or_else(unresolved)?;
    if super::hyper_wrappers(package).contains(&node.node_id) {
        return Err(unresolved());
    }
    if CheckedOccurrenceRole::from_wire(triple.origin().role().as_str())
        != Some(CheckedOccurrenceRole::Claim)
    {
        return Err(unresolved());
    }
    let occurrence = node
        .occurrences
        .iter()
        .find(|occurrence| {
            occurrence.role == CheckedOccurrenceRole::Claim
                && occurrence.ordinal == triple.origin().ordinal()
        })
        .ok_or_else(unresolved)?;
    Ok(root(
        triple.node().clone(),
        occurrence,
        over_of(&graph, node).map_err(|_| unresolved())?,
        Vec::new(),
    ))
}

/// Resolve an admitted clause occurrence and its read capture parameters.
/// The occurrence-only lookup also serves the temporal view's own validation,
/// keeping capture projection from recursively resolving the same view.
#[implements("FR-338-AC-27")]
pub fn resolve_clause_root(
    package: &IrCheckedPackage,
    triple: &OccurrenceKey,
) -> Result<ClauseRoot, ClauseRootUnresolved> {
    let mut root = resolve_clause_root_base(package, triple)?;
    let graph = super::wire_graph(package).map_err(|_| ClauseRootUnresolved {
        root: triple.clone(),
    })?;
    let node = graph
        .index_of(triple.node())
        .and_then(|slot| usize::try_from(slot).ok())
        .and_then(|slot| package.resolved_graph().nodes.get(slot))
        .ok_or_else(|| ClauseRootUnresolved {
            root: triple.clone(),
        })?;
    root.captures =
        capture_parameters(package, &node.node_id).map_err(|_| ClauseRootUnresolved {
            root: triple.clone(),
        })?;
    Ok(root)
}
