// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337 "Outputs" and "Behavior", FR-337-AC-5 (TC-1079): the I2 lookup of
//! a temporal clause's root from an admitted `filament.checked-package/v2`.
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
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrence, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, TemporalForm,
};

use crate::read::unless_stopped;
use crate::wire_id::WireGraph;
use filament_exact::{
    Bounds, Needed, NodeKey, PhysicalStop, Stop, StorageBox, StorageBudget, StorageLease,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;

/// One declaration of an admitted temporal clause: its identity triple and
/// its `over` node (FR-337 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseRoot {
    occurrence: OccurrenceKey,
    over: Option<NodeKey>,
    captures: Option<StorageBox<RetainedCaptures>>,
}

struct RetainedCaptures {
    keys: Vec<Option<NodeKey>>,
    _storage: StorageLease,
}

impl std::fmt::Debug for RetainedCaptures {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.keys.fmt(formatter)
    }
}

impl PartialEq for RetainedCaptures {
    fn eq(&self, other: &Self) -> bool {
        self.keys == other.keys
    }
}

impl Eq for RetainedCaptures {}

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
        self.captures
            .as_ref()
            .map_or(&[], |captures| captures.keys.as_slice())
    }
}

pub(super) struct ClauseRootCache {
    storage: StorageBudget,
    roots: Vec<ClauseRoot>,
    entries_storage: Option<StorageLease>,
}

impl ClauseRootCache {
    pub(super) fn new(storage: StorageBudget) -> Self {
        Self {
            storage,
            roots: Vec::new(),
            entries_storage: None,
        }
    }

    pub(super) fn resolve(
        &mut self,
        package: &CheckedPackageV2,
        occurrence: &OccurrenceKey,
        bounds: &Bounds,
    ) -> Stopped<Result<ClauseRoot, ClauseRootUnresolved>> {
        bounds.poll()?;
        let index = match self
            .roots
            .binary_search_by(|root| root.occurrence().cmp(occurrence))
        {
            Ok(index) => return Ok(Ok(self.roots[index].clone())),
            Err(index) => index,
        };
        let root = match resolve_clause_root(package, occurrence, bounds, &self.storage)? {
            Ok(root) => root,
            Err(unresolved) => return Ok(Err(unresolved)),
        };
        if self.roots.len() == self.roots.capacity() {
            let capacity = self
                .roots
                .capacity()
                .max(2)
                .checked_mul(2)
                .ok_or_else(capacity_stop)?;
            let (mut roots, lease) = admitted_vec(capacity, &self.storage)?;
            roots.append(&mut self.roots);
            self.roots = roots;
            self.entries_storage = Some(lease);
        }
        self.roots.insert(index, root.clone());
        Ok(Ok(root))
    }
}

fn capacity_stop() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn admitted_vec<T>(capacity: usize, storage: &StorageBudget) -> Stopped<(Vec<T>, StorageLease)> {
    let bytes = std::alloc::Layout::array::<T>(capacity)
        .map_err(|_| capacity_stop())?
        .size();
    let lease = storage.reserve(u64::try_from(bytes).map_err(|_| capacity_stop())?)?;
    let mut values = Vec::new();
    values.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    })?;
    Ok((values, lease))
}

/// Resolve capture binders through the admitted temporal and predicate views.
/// Those views expand node-held operand slots before following references.
#[implements("FR-338-AC-27")]
fn capture_parameters(
    package: &CheckedPackageV2,
    declaration: &filament_contract_model::CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<Option<StorageBox<RetainedCaptures>>, InternalFault>> {
    use crate::checked_views::temporal_subject;
    let Ok(subject) = temporal_subject(package, declaration, bounds, storage)? else {
        return Ok(Err(NODE_ID_FAULT));
    };
    let parameters = subject.capture_parameters();
    if parameters.is_empty() {
        return Ok(Ok(None));
    }
    let graph = match unless_stopped(super::wire_graph(package, bounds, storage), || {
        NODE_ID_FAULT
    })? {
        Ok(graph) => graph,
        Err(fault) => return Ok(Err(fault)),
    };
    let (mut keys, lease) = admitted_vec(parameters.len(), storage)?;
    for parameter in parameters {
        keys.push(match parameter {
            Some(parameter) => {
                match unless_stopped(graph.key(parameter, bounds, storage), || NODE_ID_FAULT)? {
                    Ok(key) => Some(key),
                    Err(fault) => return Ok(Err(fault)),
                }
            }
            None => None,
        });
    }
    Ok(Ok(Some(StorageBox::admitted(
        RetainedCaptures {
            keys,
            _storage: lease,
        },
        bounds,
        storage,
    )?)))
}

/// A lookup's stop is the caller's (outer); its result is inner.
type Stopped<T> = Result<T, filament_exact::Stop>;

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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<Option<NodeKey>, InternalFault>> {
    Ok(match over_target(node) {
        Some(target) => {
            unless_stopped(graph.key(target, bounds, storage), || NODE_ID_FAULT)?.map(Some)
        }
        None => Ok(None),
    })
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<Option<fsl_package_base::EmissionIdentity>, InternalFault>> {
    if !is_clause(node) {
        return Ok(Ok(None));
    }
    let over = match over_target(node) {
        Some(target) => {
            match unless_stopped(graph.key_in_row(holder, target, bounds, storage), || {
                NODE_ID_FAULT
            })? {
                Ok(key) => Some(key),
                Err(fault) => return Ok(Err(fault)),
            }
        }
        None => None,
    };
    Ok(Ok(Some(fsl_package_base::internal::emission_identity(
        fsl_package_base::EmissionIdentityKind::Temporal,
        over,
    ))))
}

/// Bind a graph-only row to the original checked declaration. The writer
/// cannot choose a parameter or make an unconfigured clock available.
///
/// # Errors
/// Refuses a different occurrence, parameter or missing declaration clock
/// (inner); a stop of `bounds` or `storage` is outer.
#[implements("FR-337-AC-5", "FR-621-AC-31")]
pub fn retained_temporal_over(
    package: &fsl_package_base::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    occurrence: &OccurrenceKey,
    identity: &fsl_package_base::EmissionIdentity,
    selections: &[fsl_package_base::TemporalClockSelection],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<NodeKey, ClauseRootUnresolved>> {
    let unresolved = || ClauseRootUnresolved {
        root: occurrence.clone(),
    };
    if *occurrence != OccurrenceKey::new(node.identity().clone(), node.claim().clone())
        || identity.over() != Some(node.over())
    {
        return Ok(Err(unresolved()));
    }
    if let Err(refused) =
        validate_temporal_clock_selection(package, node, occurrence, selections, bounds, storage)?
    {
        return Ok(Err(refused));
    }
    Ok(Ok(node.over().clone()))
}

/// Validate the selected declaration's clock even when root lookup uses a held
/// read, package view or reference literal instead of the retained graph route.
///
/// # Errors
/// Preserves the unresolved declaration and required configuration identity
/// (inner); a stop of `bounds` or `storage` is outer.
pub fn validate_temporal_clock_selection(
    package: &fsl_package_base::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    occurrence: &OccurrenceKey,
    selections: &[fsl_package_base::TemporalClockSelection],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<(), ClauseRootUnresolved>> {
    let stopped = std::cell::Cell::new(None);
    let checked = clock_selection(package, node, occurrence, selections, &|unit, timestamp| {
        fsl_semantics::check::is_clock_unit_node(unit, timestamp, bounds, storage).unwrap_or_else(
            |stop| {
                stopped.set(Some(stop));
                false
            },
        )
    });
    match stopped.into_inner() {
        Some(stop) => Err(stop),
        None => Ok(checked),
    }
}

/// The clock-selection check, with `is_clock_unit` deciding each duration
/// window unit; a unit it records a stop for counts as no clock unit.
fn clock_selection(
    package: &fsl_package_base::CheckedPackage,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
    occurrence: &OccurrenceKey,
    selections: &[fsl_package_base::TemporalClockSelection],
    is_clock_unit: &dyn Fn(&NodeKey, &str) -> bool,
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
                .any(|unit| !is_clock_unit(unit, timestamp_unit))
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
    captures: Option<StorageBox<RetainedCaptures>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<ClauseRoot> {
    Ok(ClauseRoot {
        occurrence: OccurrenceKey::new(
            node,
            crate::exact::origin(
                CheckedOccurrenceRole::Claim.as_wire(),
                occurrence.ordinal,
                bounds,
                storage,
            )?,
        ),
        over,
        captures,
    })
}

/// Every declaration of every temporal clause of `package`: one
/// [`ClauseRoot`] per `claim` occurrence, in graph order and then
/// occurrence order.
///
/// # Errors
/// A broken admission invariant (inner); a stop of `bounds` or `storage`
/// (outer).
pub fn clause_roots(
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<Vec<ClauseRoot>, InternalFault>> {
    let mut roots = Vec::new();
    // A hyper clause's body wrapper is a `temporal_clause` node that is no
    // clause root of its own (FR-488 "Outputs").
    let wrappers = super::hyper_wrappers(package);
    let graph = match unless_stopped(super::wire_graph(package, bounds, storage), || {
        NODE_ID_FAULT
    })? {
        Ok(graph) => graph,
        Err(fault) => return Ok(Err(fault)),
    };
    for (node, id) in package
        .resolved_graph()
        .nodes
        .iter()
        .zip(graph.keys())
        .filter(|(node, _)| is_clause(node) && !wrappers.contains(&node.node_id))
    {
        let over = match over_of(&graph, node, bounds, storage)? {
            Ok(over) => over,
            Err(fault) => return Ok(Err(fault)),
        };
        let captures = match capture_parameters(package, &node.node_id, bounds, storage)? {
            Ok(captures) => captures,
            Err(fault) => return Ok(Err(fault)),
        };
        for occurrence in &node.occurrences {
            if occurrence.role == CheckedOccurrenceRole::Claim {
                roots.push(root(
                    id.clone(),
                    occurrence,
                    over.clone(),
                    captures.clone(),
                    bounds,
                    storage,
                )?);
            }
        }
    }
    Ok(Ok(roots))
}

/// Resolve the clause root `triple` in `package`: the declaration it names,
/// or [`ClauseRootUnresolved`] at `triple`.
pub(crate) fn resolve_clause_root_base(
    package: &CheckedPackageV2,
    triple: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<ClauseRoot, ClauseRootUnresolved>> {
    let unresolved = || ClauseRootUnresolved {
        root: triple.clone(),
    };
    let Ok(graph) = unless_stopped(super::wire_graph(package, bounds, storage), unresolved)? else {
        return Ok(Err(unresolved()));
    };
    let Some(node) = clause_node(package, &graph, triple) else {
        return Ok(Err(unresolved()));
    };
    let Some(occurrence) = node.occurrences.iter().find(|occurrence| {
        occurrence.role == CheckedOccurrenceRole::Claim
            && occurrence.ordinal == triple.origin().ordinal()
    }) else {
        return Ok(Err(unresolved()));
    };
    let Ok(over) = over_of(&graph, node, bounds, storage)? else {
        return Ok(Err(unresolved()));
    };
    Ok(Ok(root(
        triple.node().clone(),
        occurrence,
        over,
        None,
        bounds,
        storage,
    )?))
}

/// The `temporal_clause` node `triple` names with a `claim` role, when it is
/// a clause root (no hyper wrapper).
fn clause_node<'p>(
    package: &'p CheckedPackageV2,
    graph: &WireGraph,
    triple: &OccurrenceKey,
) -> Option<&'p CheckedSemanticNodeV2> {
    let node = graph
        .index_of(triple.node())
        .and_then(|at| {
            package
                .resolved_graph()
                .nodes
                .get(usize::try_from(at).ok()?)
        })
        .filter(|node| is_clause(node))?;
    if super::hyper_wrappers(package).contains(&node.node_id)
        || CheckedOccurrenceRole::from_wire(triple.origin().role().as_str())
            != Some(CheckedOccurrenceRole::Claim)
    {
        return None;
    }
    Some(node)
}

/// Resolve an admitted clause occurrence and its read capture parameters.
/// The occurrence-only lookup also serves the temporal view's own validation,
/// keeping capture projection from recursively resolving the same view.
///
/// # Errors
/// [`ClauseRootUnresolved`] (inner); a stop of `bounds` or `storage` (outer).
#[implements("FR-338-AC-27")]
pub fn resolve_clause_root(
    package: &CheckedPackageV2,
    triple: &OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Stopped<Result<ClauseRoot, ClauseRootUnresolved>> {
    let unresolved = || ClauseRootUnresolved {
        root: triple.clone(),
    };
    let mut root = match resolve_clause_root_base(package, triple, bounds, storage)? {
        Ok(root) => root,
        Err(refused) => return Ok(Err(refused)),
    };
    // The graph is released before the capture lookup rebuilds its own.
    let node = {
        let Ok(graph) = unless_stopped(super::wire_graph(package, bounds, storage), unresolved)?
        else {
            return Ok(Err(unresolved()));
        };
        graph
            .index_of(triple.node())
            .and_then(|slot| usize::try_from(slot).ok())
            .and_then(|slot| package.resolved_graph().nodes.get(slot))
    };
    let Some(node) = node else {
        return Ok(Err(unresolved()));
    };
    let Ok(captures) = capture_parameters(package, &node.node_id, bounds, storage)? else {
        return Ok(Err(unresolved()));
    };
    root.captures = captures;
    Ok(Ok(root))
}
