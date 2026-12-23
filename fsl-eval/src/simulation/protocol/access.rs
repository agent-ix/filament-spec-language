// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-220 "Sharing and classification" and "Access shape" at EN-1 (ADR-025
//! MA-1, MA-2, MA-4): which locations a weak `parallel` shares, what each
//! instantiated attempt in it is, and the access shapes the pre-check
//! settles `WeakAccessShape`.
//!
//! EN-1 instantiates each attempt's read and write footprints per admitted
//! FR-120 application, over the receivers and argument vectors whose
//! selected effective preconditions hold, with the clauses its `contracts`
//! select (ADR-025 MA-1; ADR-027 FT-1). A location is shared in an outermost weak
//! `parallel` when two attempts in different branches of one `parallel` of
//! its subtree touch it and one of them writes it, a write meeting what the
//! other touches (FR-155's `affects`); every other location an attempt
//! touches is branch-local. An instance whose shared footprint is one field
//! location is a load (read only), a store (written with no pre-state
//! read) or a read-modify-write (both); one with none is local; any other
//! is not one access (MA-4).
//!
//! An attempt's read footprint holds its pre-state reads and the post-state
//! reads outside its own writes (FR-155 "Derivation"), so a write whose
//! postcondition only fixes the new value is a store.

use crate::context::EvalContext;
use filament_checked::model::protocol::{CheckedProtocol, ControlStep};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::AccessClass;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Value, ValueType};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};

use ix_trace_rs::implements;

use super::identity::ThreadPath;
use super::program::Program;
use super::ProtocolRefusal;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::footprint::Location;
use crate::simulation::model::encode::{reference_enc, value_enc, Enc, EncOwnership};
use crate::simulation::model::{Cell, ModelSimState, ModelSystem, OperationRef};

/// What one instantiated attempt is (ADR-025 MA-2, MA-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InstanceAccess {
    /// One access of its class; the shared location for a load, store or
    /// read-modify-write, none for a local attempt.
    Access {
        /// Its class.
        class: AccessClass,
        /// Its one shared location.
        location: Option<Location>,
    },
    /// Not one access: its shared footprint holds two or more locations, an
    /// any-object location or a population membership.
    Shape {
        /// The shared locations.
        locations: Vec<Location>,
        /// The shared locations the application reads.
        reads: Vec<Location>,
        /// The shared locations the application writes.
        writes: Vec<Location>,
    },
}

/// One instantiated attempt: its FR-120 transition identity, what it is,
/// and the branch-local locations it touches.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AttemptInstance {
    /// The application's transition identity.
    pub transition: ModelTransition,
    /// What it is.
    pub access: InstanceAccess,
    /// The locations it touches that are not shared.
    pub local: Vec<Location>,
}

/// One attempt of a weak `parallel` (FR-220 "Outputs").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeakAttempt {
    /// The attempt node's static declaration path.
    pub node: String,
    /// Its outermost weak `parallel`'s static declaration path.
    pub parallel: String,
    /// Its `ordering`, when written.
    pub ordering: Option<AccessOrdering>,
    /// Its instances, in ascending transition identity.
    pub instances: Vec<AttemptInstance>,
}

impl WeakAttempt {
    /// What the instance with `transition` is.
    pub fn instance(&self, transition: &ModelTransition) -> Option<&InstanceAccess> {
        self.instances
            .binary_search_by(|instance| instance.transition.cmp(transition))
            .ok()
            .and_then(|at| self.instances.get(at))
            .map(|instance| &instance.access)
    }
}

/// A load-buffering shape of a branch under `ra` (FR-226, ADR-025 MX-4): a
/// `relaxed` or non-atomic load of a shared location followed in program
/// order by a store to another shared location, with no acquire-or-stronger
/// load or acquire fence between them.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LoadBufferingShape {
    /// The load's transition identity.
    pub load: ModelTransition,
    /// The store's transition identity.
    pub store: ModelTransition,
}

/// A pre-check's `WeakAccessShape` shape (FSpec FR-439).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AccessShape {
    /// `multi-location`: the shared locations of one attempt instance.
    MultiLocation {
        /// The locations.
        locations: Vec<Location>,
    },
    /// `join-policy`: a weak `parallel` whose join is not `all` with no
    /// `outstanding` clause.
    JoinPolicy,
    /// An instantiated access class does not admit its selected ordering.
    OrderingMismatch {
        /// The instantiated access class.
        access: AccessClass,
        /// The ordering, `None` for an RMW with no ordering.
        ordering: Option<AccessOrdering>,
    },
}

/// One entry in the pre-check's V-8 `WeakAccessShape.failures` list
/// (ADR-025 MA-4, MV-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeakAccessFailure {
    /// The node's static declaration path.
    pub site: String,
    /// The attempt instance's model transition; none for a reader or join
    /// policy.
    pub transition: Option<ModelTransition>,
    /// The shape that failed.
    pub shape: AccessShape,
    wire: Enc,
}

/// The pre-check's V-8 cause `WeakAccessShape{failures}` (ADR-025 MA-4,
/// MV-1). The headline fields retain the first failure for callers that need
/// a concise diagnostic; `failures` carries every failure at the state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WeakAccessShape {
    /// The node it is found at, by its static declaration path: the attempt,
    /// or the `parallel`.
    pub site: String,
    /// The attempt instance's transition identity; none for a node failure.
    pub transition: Option<ModelTransition>,
    /// The shape.
    pub shape: AccessShape,
    /// Every failure, in deterministic pre-check order.
    pub failures: Vec<WeakAccessFailure>,
    /// The shape in FSpec FR-439's typed form.
    wire: Enc,
}

impl WeakAccessShape {
    /// Build the canonical aggregate shape from ordered or unordered failures.
    ///
    /// The failures are sorted by their protocol transition identity before
    /// the headline entry and wire form are derived.
    ///
    /// # Errors
    ///
    /// [`ProtocolRefusal`] when a transition identity cannot be encoded.
    pub fn from_failures(
        failures: Vec<WeakAccessFailure>,
    ) -> Result<Option<Self>, ProtocolRefusal> {
        let mut keyed = failures
            .into_iter()
            .map(|failure| {
                let transition_bytes = failure
                    .transition
                    .as_ref()
                    .map(|transition| {
                        transition
                            .canonical_bytes(filament_canonical::Limits::new(u64::MAX))
                            .map_err(|_| ProtocolRefusal::fault("a-weak-access-transition-encodes"))
                    })
                    .transpose()?
                    .unwrap_or_default();
                Ok((
                    failure.transition.is_none(),
                    transition_bytes,
                    failure.site.clone(),
                    failure,
                ))
            })
            .collect::<Result<Vec<_>, ProtocolRefusal>>()?;
        keyed.sort_by(|left, right| {
            left.0
                .cmp(&right.0)
                .then_with(|| left.1.cmp(&right.1))
                .then_with(|| left.2.cmp(&right.2))
        });
        let (failures, transition_texts): (Vec<_>, Vec<_>) = keyed
            .into_iter()
            .map(|(_, bytes, _, failure)| {
                let transition_text =
                    if bytes.is_empty() {
                        None
                    } else {
                        Some(String::from_utf8(bytes).map_err(|_| {
                            ProtocolRefusal::fault("a-weak-access-transition-is-utf8")
                        })?)
                    };
                Ok((failure, transition_text))
            })
            .collect::<Result<Vec<_>, ProtocolRefusal>>()?
            .into_iter()
            .unzip();
        let Some(first) = failures.first().cloned() else {
            return Ok(None);
        };
        let wire = Enc::Array(
            failures
                .iter()
                .zip(transition_texts)
                .map(|(failure, transition_text)| {
                    Enc::Object(vec![
                        ("site", Enc::text(failure.site.clone())),
                        ("transition", transition_text.map_or(Enc::Null, Enc::text)),
                        ("shape", failure.wire.clone()),
                    ])
                })
                .collect(),
        );
        Ok(Some(Self {
            site: first.site.clone(),
            transition: first.transition.clone(),
            shape: first.shape.clone(),
            failures,
            wire,
        }))
    }

    /// Every `{site, transition, shape}` failure as canonical JSON.
    ///
    /// # Errors
    ///
    /// [`filament_canonical::Error`] when the text exceeds the identity limits.
    pub fn failures_text(&self) -> Result<String, filament_canonical::Error> {
        self.wire
            .canonical_text(filament_canonical::Limits::new(u64::MAX))
    }

    /// The first failure's shape as canonical JSON.
    pub fn shape_text(&self) -> Result<String, filament_canonical::Error> {
        self.failures
            .first()
            .ok_or_else(|| filament_canonical::Error::Serialize("no weak-access failures".into()))?
            .shape_text()
    }
}

impl WeakAccessFailure {
    /// The shape's canonical text.
    pub fn shape_text(&self) -> Result<String, filament_canonical::Error> {
        self.wire
            .canonical_text(filament_canonical::Limits::new(u64::MAX))
    }
}

/// EN-1's sharing and classification of every weak `parallel` of one
/// protocol subject.
#[derive(Clone, Debug, Default)]
pub struct WeakAccesses {
    attempts: BTreeMap<ProtocolNodeId, WeakAttempt>,
    /// Potential load locations and the transitions that can read each one,
    /// indexed once from the static potential classification.
    load_candidates: BTreeMap<ProtocolNodeId, BTreeMap<Location, BTreeSet<ModelTransition>>>,
    /// Each `event`, `effect`, `commit`, `send` or `receive` node of a weak
    /// `parallel` whose constraint reads a shared location: its static
    /// declaration path and the shared locations it reads.
    readers: BTreeMap<ProtocolNodeId, (String, Vec<Location>)>,
    shared: BTreeSet<Location>,
    cells: BTreeMap<Location, Cell>,
}

/// Identity of one live attempt observation in one reachable protocol state.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct ThreadAttempt {
    pub(crate) instance: u64,
    pub(crate) path: ThreadPath,
    pub(crate) node: ProtocolNodeId,
}

/// One admitted operation application at a live thread observation.
pub(crate) struct EnabledApplication {
    pub(crate) key: ThreadAttempt,
    pub(crate) transition: ModelTransition,
    pub(crate) reads: BTreeSet<Location>,
    pub(crate) writes: BTreeSet<Location>,
}

/// One live protocol node whose constraint reads model locations.
pub(crate) struct EnabledReader {
    pub(crate) instance: u64,
    pub(crate) path: ThreadPath,
    pub(crate) node: ProtocolNodeId,
    pub(crate) locations: BTreeSet<Location>,
}

/// EN-1's enabled classification for one reachable protocol state.
#[derive(Clone, Debug, Default)]
pub(crate) struct StateWeakAccesses {
    pub(super) attempts: BTreeMap<ThreadAttempt, WeakAttempt>,
    pub(super) shared: BTreeSet<Location>,
    cells: BTreeMap<Location, Cell>,
    readers: Vec<(String, BTreeSet<Location>)>,
}

/// One weak parallel above a protocol control, with the branch label and
/// static path needed by runtime observations.
#[derive(Clone, Debug)]
pub(crate) struct WeakAncestor {
    pub(crate) parallel: ProtocolNodeId,
    pub(crate) path: String,
    pub(crate) branch: String,
    pub(crate) is_branch_context: bool,
}

/// The weak-parallel ancestors of each control, inner to outer. The program
/// and governing models are fixed for a protocol system, so derive these
/// chains once instead of walking the control tree during every expansion.
pub(crate) fn weak_ancestors(
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, filament_semantic_value::memory::MemoryModelName>,
) -> Result<BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>, ProtocolRefusal> {
    let mut chains = BTreeMap::new();
    for node in program.controls.keys() {
        let mut chain = Vec::new();
        let mut below = *node;
        while let Some(above) = program.parent(below)? {
            if governing.get(&above).is_some_and(|model| model.is_weak()) {
                chain.push(WeakAncestor {
                    parallel: above,
                    path: program.text(above)?.to_owned(),
                    branch: program.control(below)?.name.clone(),
                    is_branch_context: program.control(above)?.step == ControlStep::Parallel
                        && program.control(below)?.step == ControlStep::Branch,
                });
            }
            below = above;
        }
        chains.insert(*node, chain);
    }
    Ok(chains)
}

impl StateWeakAccesses {
    pub(crate) fn attempt(&self, key: &ThreadAttempt) -> Option<&WeakAttempt> {
        self.attempts.get(key)
    }

    pub(crate) fn shared(&self) -> &BTreeSet<Location> {
        &self.shared
    }

    /// The shared locations read by the live node at `node`.
    pub(crate) fn reader_locations(&self, node: &str) -> BTreeSet<Location> {
        self.readers
            .iter()
            .find(|(candidate, _)| candidate == node)
            .map_or_else(BTreeSet::new, |(_, locations)| locations.clone())
    }

    pub(crate) fn has_non_atomic_access(&self) -> bool {
        self.attempts.values().any(|attempt| {
            attempt.ordering.is_none()
                && attempt.instances.iter().any(|instance| {
                    matches!(
                        instance.access,
                        InstanceAccess::Access {
                            class: AccessClass::Load | AccessClass::Store,
                            location: Some(_),
                        }
                    )
                })
        })
    }

    pub(crate) fn cell(&self, location: &Location) -> Option<&Cell> {
        self.cells.get(location)
    }
}

impl WeakAccesses {
    /// Union classifications made for each value of a finite protocol
    /// `over` input. Access is state-free with respect to that binder, but a
    /// guard may select different applications for different values.
    pub(crate) fn extend(&mut self, other: Self) {
        for (node, mut attempt) in other.attempts {
            let Some(current) = self.attempts.get_mut(&node) else {
                self.attempts.insert(node, attempt);
                continue;
            };
            current.instances.append(&mut attempt.instances);
            current
                .instances
                .sort_by(|left, right| left.transition.cmp(&right.transition));
            current
                .instances
                .dedup_by(|left, right| left.transition == right.transition);
        }
        for (node, candidates) in other.load_candidates {
            let current = self.load_candidates.entry(node).or_default();
            for (location, transitions) in candidates {
                current.entry(location).or_default().extend(transitions);
            }
        }
        for (node, (path, mut locations)) in other.readers {
            let entry = self.readers.entry(node).or_insert((path, Vec::new()));
            entry.1.append(&mut locations);
            entry.1.sort();
            entry.1.dedup();
        }
        self.shared.extend(other.shared);
        self.cells.extend(other.cells);
    }

    /// Every attempt of a weak `parallel`, by its node's static declaration
    /// path.
    pub fn attempts(&self) -> impl Iterator<Item = &WeakAttempt> {
        self.attempts.values()
    }

    /// The attempt at the static declaration path `node`.
    pub fn attempt(&self, node: &str) -> Option<&WeakAttempt> {
        self.attempts.values().find(|attempt| attempt.node == node)
    }

    pub(crate) fn of(&self, node: ProtocolNodeId) -> Option<&WeakAttempt> {
        self.attempts.get(&node)
    }

    /// Potential load locations and their selected transitions for `node`.
    pub(crate) fn load_candidates(
        &self,
        node: ProtocolNodeId,
    ) -> Option<&BTreeMap<Location, BTreeSet<ModelTransition>>> {
        self.load_candidates.get(&node)
    }

    /// The shared locations the constraint of the node at the static
    /// declaration path `node` reads; empty for a node that is no reader or
    /// reads none (ADR-025 MA-1).
    pub fn node_reads(&self, node: &str) -> &[Location] {
        self.readers
            .values()
            .find(|(path, _)| path == node)
            .map_or(&[], |(_, locations)| locations.as_slice())
    }

    /// Every shared location, of every weak `parallel`.
    pub fn shared(&self) -> &BTreeSet<Location> {
        &self.shared
    }

    /// The cell a touched field location names.
    pub fn cell(&self, location: &Location) -> Option<&Cell> {
        self.cells.get(location)
    }

    /// Unordered load or store candidates for race summaries and item
    /// selection. A single location can remain shared when the other
    /// potential conflicts of a multi-location footprint are disabled.
    #[implements("FR-224-AC-3", "FR-224-AC-7", "FR-224-AC-8")]
    pub fn non_atomic(&self) -> BTreeSet<Location> {
        let mut candidates = BTreeSet::new();
        for instance in self
            .attempts
            .values()
            .filter(|attempt| attempt.ordering.is_none())
            .flat_map(|attempt| &attempt.instances)
        {
            match &instance.access {
                InstanceAccess::Access {
                    class: AccessClass::Load | AccessClass::Store,
                    location: Some(location),
                } => {
                    candidates.insert(location.clone());
                }
                InstanceAccess::Shape {
                    locations,
                    reads,
                    writes,
                } => {
                    // classify_instance projects both sorted lists from the same
                    // ordered location set. A read and write together stay RMW.
                    for location in locations {
                        if matches!(location, Location::Field { .. })
                            && (reads.binary_search(location).is_ok()
                                != writes.binary_search(location).is_ok())
                        {
                            candidates.insert(location.clone());
                        }
                    }
                }
                InstanceAccess::Access { .. } => {}
            }
        }
        candidates
    }
}

/// FSpec FR-435's typed form of a location: `{"type":"location","object":
/// <reference>,"field":"<name>"}`, `{"type":"location","object_type":
/// "<type>","field":"<name>"}` for any object, `{"type":"location",
/// "population":"<population>"}` for a membership.
pub(crate) fn location_enc(location: &Location, cell: Option<&Cell>) -> Enc {
    let field_name = |field: &filament_checked::key::DeclarationKey| {
        cell.map_or_else(
            || {
                field
                    .node
                    .rsplit_once('/')
                    .map_or(field.node.clone(), |(_, name)| name.to_owned())
            },
            |cell| cell.name.clone(),
        )
    };
    match location {
        Location::Field { object, field } => Enc::tagged(
            "location",
            vec![
                ("object", reference_enc(object)),
                ("field", Enc::text(field_name(field))),
            ],
        ),
        Location::AnyField { field } => Enc::tagged(
            "location",
            vec![
                (
                    "object_type",
                    Enc::text(
                        field
                            .node
                            .rsplit_once('/')
                            .map_or(field.node.clone(), |(owner, _)| owner.to_owned()),
                    ),
                ),
                ("field", Enc::text(field_name(field))),
            ],
        ),
        Location::Membership { population, .. } | Location::AnyMembership { population } => {
            Enc::tagged(
                "location",
                vec![("population", Enc::text(population.node.clone()))],
            )
        }
        Location::Protocol(_) => Enc::Unencodable("a protocol location"),
    }
}

/// A node's outermost weak `parallel` and the (`parallel`, branch label)
/// pairs above it, innermost first.
type Chain = (ProtocolNodeId, Vec<(ProtocolNodeId, String)>);

/// One touch of a location by an attempt instance or a reader node.
struct Touch {
    location: Location,
    write: bool,
    attempt: ProtocolNodeId,
}

/// One instance's footprint, model locations only.
struct Footprinted {
    transition: ModelTransition,
    reads: BTreeSet<Location>,
    writes: BTreeSet<Location>,
}

/// Restrict the authored ordering to the actual access kind that takes it.
#[implements("FR-220-AC-14")]
pub(super) fn effective_ordering(
    class: AccessClass,
    ordering: Option<AccessOrdering>,
) -> Option<AccessOrdering> {
    match (class, ordering) {
        (AccessClass::Load, Some(AccessOrdering::Release)) => Some(AccessOrdering::Relaxed),
        (AccessClass::Load, Some(AccessOrdering::AcqRel)) => Some(AccessOrdering::Acquire),
        (AccessClass::Store, Some(AccessOrdering::Acquire)) => Some(AccessOrdering::Relaxed),
        (AccessClass::Store, Some(AccessOrdering::AcqRel)) => Some(AccessOrdering::Release),
        _ => ordering,
    }
}

/// The class and ordering of one actual application, before any identity
/// deduplication. The comparison concerns only the shared cell: a local
/// mutation elsewhere cannot turn its unchanged RMW into a shared write.
/// A writing RMW retains its class and ordering for one atomic memory step.
#[implements("FR-229-AC-3", "FR-220-AC-14")]
pub(super) fn effective_access(
    class: AccessClass,
    ordering: Option<AccessOrdering>,
    shared_cell_unchanged: bool,
) -> (AccessClass, Option<AccessOrdering>) {
    let class = if class == AccessClass::Rmw && shared_cell_unchanged {
        AccessClass::Load
    } else {
        class
    };
    (class, effective_ordering(class, ordering))
}

/// Compare just the shared cell's canonical values, preserving native absence.
/// This ordinary-runtime comparison creates value encodings. Diagnostic
/// callers must admit that traversal and temporary storage, or compare the
/// borrowed `ModelSimState::cell` values under their existing owner and pass
/// the result directly to `effective_access`.
#[implements("FR-229-AC-3")]
pub(super) fn cell_unchanged(
    model: &ModelSystem<'_>,
    observed: &ModelSimState,
    post: &ModelSimState,
    cell: &Cell,
) -> bool {
    observed
        .cell(cell)
        .map(|value| value_enc(value, model.typing()))
        == post
            .cell(cell)
            .map(|value| value_enc(value, model.typing()))
}

/// Which EN-1 footprint set to derive (ADR-025 MA-1).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClassificationMode {
    /// All candidate footprints for item selection and memory-model backing.
    Potential,
    /// Initial applications satisfying selected operation contracts, for
    /// legacy warning advice. This does not test protocol predicates.
    Contracted,
}

/// The refusal a stop of EN-1's classification over an initial state is: a
/// budget the expansion reached, or another stop it settles, stops
/// construction with that stop (FR-120 "Post-states"); a broken invariant
/// is a fault.
fn classification_stop(stop: ExpansionFailure) -> ProtocolRefusal {
    match stop {
        ExpansionFailure::Stopped(record) => ProtocolRefusal::Stopped(record),
        ExpansionFailure::Allocation { requested_bytes } => {
            ProtocolRefusal::Allocation { requested_bytes }
        }
        ExpansionFailure::Fault(_) => ProtocolRefusal::fault("attempt-identities-list"),
    }
}

/// EN-1 (MA-1, MA-2): instantiate and classify every attempt of every
/// `parallel` `governing` resolves weak, over the identities of `initial`.
///
/// # Errors
///
/// [`ProtocolRefusal`] when an application has no footprint;
/// [`ProtocolRefusal::Stopped`] when listing the identities stops on a
/// budget, and [`ProtocolRefusal::Fault`] when it breaks an invariant.
pub(crate) fn classify(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    over: Over<'_>,
    mode: ClassificationMode,
    ctx: &mut EvalContext<'_>,
) -> Result<WeakAccesses, ProtocolRefusal> {
    classify_with(
        model,
        ClassificationSource::Checked(protocol),
        program,
        governing,
        over,
        mode,
        ctx,
    )
}

/// FR-940 package form of EN-1 classification. The package program carries
/// its access orderings and no source slot bodies.
pub(crate) fn classify_package(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    package: &super::PackageProtocolProgram<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    over: Over<'_>,
    mode: ClassificationMode,
    ctx: &mut EvalContext<'_>,
) -> Result<WeakAccesses, ProtocolRefusal> {
    classify_with(
        model,
        ClassificationSource::Package {
            over: &package.over_key,
            controls: &package.controls,
        },
        program,
        governing,
        over,
        mode,
        ctx,
    )
}

/// The `over` value one classification runs for, and the initial state whose
/// identities it lists; no initial state classifies nothing.
#[derive(Clone, Copy)]
pub(crate) struct Over<'a> {
    pub(crate) initial: Option<&'a ModelSimState>,
    pub(crate) value: &'a Value,
}

/// The selected route's source of binders and attempt orderings.
enum ClassificationSource<'a> {
    Checked(&'a CheckedProtocol),
    Package {
        over: &'a filament_exact::NodeKey,
        controls: &'a BTreeMap<ProtocolNodeId, super::package_program::PackageControl>,
    },
}

#[implements("FR-220-AC-16", "FR-224-AC-7", "FR-224-AC-8", "FR-226-AC-1")]
fn classify_with(
    model: &ModelSystem<'_>,
    source: ClassificationSource<'_>,
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    over: Over<'_>,
    mode: ClassificationMode,
    ctx: &mut EvalContext<'_>,
) -> Result<WeakAccesses, ProtocolRefusal> {
    let Over {
        initial,
        value: over,
    } = over;
    let (protocol, package_constraints) = match source {
        ClassificationSource::Checked(protocol) => (Some(protocol), None),
        ClassificationSource::Package { over, controls } => (None, Some((over, controls))),
    };
    let Some(initial) = initial else {
        return Ok(WeakAccesses::default());
    };
    // Each node's chain: its outermost weak `parallel` and every
    // (`parallel`, branch label) above it, innermost first.
    let chain_of = |node: ProtocolNodeId| -> Result<Option<Chain>, ProtocolRefusal> {
        let mut chain = Vec::new();
        let mut outermost = None;
        let mut below = node;
        while let Some(above) = program.parent(below)? {
            if governing.contains_key(&above) {
                let label = program.control(below)?.name.clone();
                chain.push((above, label));
                outermost = Some(above);
            }
            below = above;
        }
        Ok(outermost
            .filter(|parallel| governing.get(parallel).is_some_and(|m| m.is_weak()))
            .map(|outermost| (outermost, chain)))
    };
    let mut chains: BTreeMap<ProtocolNodeId, Chain> = BTreeMap::new();
    for node in program.attempts.keys() {
        if let Some(chain) = chain_of(*node)? {
            chains.insert(*node, chain);
        }
    }
    // MA-1: an `event`, `effect`, `commit`, `send` or `receive` node of a
    // weak `parallel` whose constraint reads a model location is a reader of
    // it. A `finish` and a node outside every weak `parallel` are not.
    let mut node_reads: BTreeMap<ProtocolNodeId, BTreeSet<Location>> = BTreeMap::new();
    let mut reader_chains: BTreeMap<ProtocolNodeId, Chain> = BTreeMap::new();
    let mut parameters: Vec<(String, ValueType)> = Vec::new();
    for binder in protocol
        .into_iter()
        .flat_map(|protocol| protocol.slots().scopes().binders().iter())
    {
        let value_type = binder
            .value_type()
            .checked_copy(ctx.bounds(), ctx.builder())?;
        parameters.push((binder.name().to_owned(), value_type));
    }
    let constraints = program
        .events
        .iter()
        .map(|(node, record)| (node, record.constraint))
        .chain(
            program
                .messages
                .iter()
                .map(|(node, message)| (node, message.record.constraint)),
        );
    for (node, constraint) in constraints {
        let Some(chain) = chain_of(*node)? else {
            continue;
        };
        let over = match over {
            Value::Reference(over) => Some(over),
            _ => None,
        };
        let path = program.text(*node)?;
        let reads = match (constraint, package_constraints) {
            (None, None) => continue,
            (Some(body), None) => model
                .node_reads(path, &parameters, body, over, ctx)
                .map_err(|error| {
                    super::footprint_refusal(error, path, "a-node-constraint-has-a-footprint")
                })?,
            (None, Some((over_key, controls))) => {
                let slot = controls
                    .get(node)
                    .and_then(|control| control.constraint.as_ref())
                    .ok_or_else(|| {
                        ProtocolRefusal::fault("a-package-message-has-a-constraint-slot")
                    })?;
                let package_name = model
                    .input()
                    .admitted_package()
                    .ok_or_else(|| {
                        ProtocolRefusal::fault("a-package-footprint-has-an-admitted-package")
                    })?
                    .name();
                model
                    .package_node_reads(path, slot, over_key, over, ctx)
                    .map_err(|error| {
                        super::node_read_refusal(package_name, path.to_owned(), error)
                    })?
            }
            _ => {
                return Err(ProtocolRefusal::fault(
                    "a-constraint-has-its-selected-route-form",
                ))
            }
        }
        .ok_or_else(|| {
            ProtocolRefusal::fault("a-weak-node-model-read-has-a-reference-over-input")
        })?;
        node_reads.insert(*node, reads);
        reader_chains.insert(*node, chain);
    }

    let mut footprints: BTreeMap<ProtocolNodeId, Vec<Footprinted>> = BTreeMap::new();
    for node in chains.keys() {
        let attempt = program
            .attempts
            .get(node)
            .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
        let operation = OperationRef {
            declaring: attempt.declaring.clone(),
            name: &attempt.operation,
            receiver: attempt.receiver.clone(),
        };
        let transitions = match mode {
            ClassificationMode::Potential => model
                .attempt_identities(initial, &operation, ctx)
                .map_err(classification_stop)?,
            ClassificationMode::Contracted => {
                let selected = |clause| attempt.contracts.contains(&clause);
                model
                    .apply_operation(initial, &operation, &selected, &mut model.budget(), ctx)
                    .map_err(classification_stop)?
                    .successors
                    .into_iter()
                    .map(|applied| applied.transition)
                    .collect()
            }
        };
        let mut instances = BTreeMap::new();
        let path = program.text(*node)?;
        for transition in transitions {
            let footprint = model
                .footprint_selecting(&transition, Some(&attempt.contracts), ctx)
                .map_err(|error| {
                    super::footprint_refusal(error, path, "an-attempt-transition-has-a-footprint")
                })?;
            let model_only = |locations: BTreeSet<Location>| -> BTreeSet<Location> {
                locations
                    .into_iter()
                    .filter(|location| !matches!(location, Location::Protocol(_)))
                    .collect()
            };
            instances
                .entry(transition.clone())
                .or_insert_with(|| Footprinted {
                    transition,
                    reads: model_only(footprint.reads),
                    writes: model_only(footprint.writes),
                });
        }
        footprints.insert(*node, instances.into_values().collect());
    }

    // MA-1: two touches in different branches of one `parallel` conflict
    // when one writes a location that meets the other's.
    let mut touches: Vec<Touch> = Vec::new();
    for (node, reads) in &node_reads {
        for location in reads {
            touches.push(Touch {
                location: location.clone(),
                write: false,
                attempt: *node,
            });
        }
    }
    for (node, instances) in &footprints {
        for instance in instances {
            for location in &instance.reads {
                touches.push(Touch {
                    location: location.clone(),
                    write: instance.writes.contains(location),
                    attempt: *node,
                });
            }
            for location in instance.writes.difference(&instance.reads) {
                touches.push(Touch {
                    location: location.clone(),
                    write: true,
                    attempt: *node,
                });
            }
        }
    }
    let apart = |left: ProtocolNodeId, right: ProtocolNodeId| {
        let chain = |node: ProtocolNodeId| chains.get(&node).or_else(|| reader_chains.get(&node));
        let (Some((_, left)), Some((_, right))) = (chain(left), chain(right)) else {
            return false;
        };
        left.iter().any(|(parallel, label)| {
            right
                .iter()
                .any(|(other, other_label)| other == parallel && other_label != label)
        })
    };
    let mut shared = BTreeSet::new();
    for (index, first) in touches.iter().enumerate() {
        for second in touches.iter().skip(index + 1) {
            if !apart(first.attempt, second.attempt) {
                continue;
            }
            let conflict = (first.write && first.location.affects(&second.location))
                || (second.write && second.location.affects(&first.location));
            if conflict {
                shared.insert(first.location.clone());
                shared.insert(second.location.clone());
            }
        }
    }

    let mut cells = BTreeMap::new();
    for touch in &touches {
        if let std::collections::btree_map::Entry::Vacant(slot) =
            cells.entry(touch.location.clone())
        {
            if let Some(cell) = model
                .cell_of(initial, &touch.location, ctx)
                .map_err(classification_stop)?
            {
                slot.insert(cell);
            }
        }
    }

    let ordering_of: BTreeMap<ProtocolNodeId, Option<AccessOrdering>> = match package_constraints {
        Some((_, controls)) => controls
            .values()
            .filter(|control| {
                control.operation == fsl_package_read::protocol_view::ControlOperation::Attempt
            })
            .map(|control| (control.id, control.ordering))
            .collect(),
        None => protocol
            .into_iter()
            .flat_map(|protocol| protocol.memory().accesses().iter())
            .map(|access| (access.node(), access.ordering()))
            .collect(),
    };
    let mut attempts = BTreeMap::new();
    for (node, instances) in footprints {
        let Some((parallel, _)) = chains.get(&node) else {
            continue;
        };
        let classified = instances
            .into_iter()
            .map(|instance| classify_instance(instance, &shared))
            .collect();
        attempts.insert(
            node,
            WeakAttempt {
                node: program.text(node)?.to_owned(),
                parallel: program.text(*parallel)?.to_owned(),
                ordering: ordering_of.get(&node).copied().flatten(),
                instances: classified,
            },
        );
    }
    let mut readers = BTreeMap::new();
    for (node, reads) in node_reads {
        let shared_reads = reads
            .into_iter()
            .filter(|location| shared.contains(location))
            .collect();
        readers.insert(node, (program.text(node)?.to_owned(), shared_reads));
    }
    let load_candidates = if mode == ClassificationMode::Potential {
        attempts
            .iter()
            .map(|(node, attempt)| {
                let mut by_location: BTreeMap<Location, BTreeSet<ModelTransition>> =
                    BTreeMap::new();
                for candidate in &attempt.instances {
                    match &candidate.access {
                        InstanceAccess::Access {
                            class: AccessClass::Load | AccessClass::Rmw,
                            location: Some(location),
                        } => {
                            by_location
                                .entry(location.clone())
                                .or_default()
                                .insert(candidate.transition.clone());
                        }
                        InstanceAccess::Shape { locations, .. } => {
                            for location in locations {
                                by_location
                                    .entry(location.clone())
                                    .or_default()
                                    .insert(candidate.transition.clone());
                            }
                        }
                        InstanceAccess::Access { .. } => {}
                    }
                }
                (*node, by_location)
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    Ok(WeakAccesses {
        attempts,
        load_candidates,
        readers,
        shared,
        cells,
    })
}

/// One reachable protocol state's model state and the applications and
/// readers enabled at it.
pub(crate) struct EnabledState<'a> {
    pub(crate) observed: &'a ModelSimState,
    pub(crate) applications: Vec<EnabledApplication>,
    pub(crate) readers: Vec<EnabledReader>,
}

/// Classify only the applications and readers enabled at one reachable
/// protocol state. Applications have already passed their selected
/// preconditions and attempt constraints over their thread observations.
pub(crate) fn classify_enabled_state(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    enabled: EnabledState<'_>,
    ctx: &EvalContext<'_>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
    let ordering_of = protocol
        .memory()
        .accesses()
        .iter()
        .map(|access| (access.node(), access.ordering()))
        .collect();
    classify_enabled_with_orderings(model, program, weak_ancestors, enabled, &ordering_of, ctx)
}

/// FR-940 package form of the state-local EN-1 classification.
pub(crate) fn classify_enabled_package_state(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    enabled: EnabledState<'_>,
    orderings: &BTreeMap<ProtocolNodeId, Option<AccessOrdering>>,
    ctx: &EvalContext<'_>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
    classify_enabled_with_orderings(model, program, weak_ancestors, enabled, orderings, ctx)
}

fn classify_enabled_with_orderings(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    enabled: EnabledState<'_>,
    ordering_of: &BTreeMap<ProtocolNodeId, Option<AccessOrdering>>,
    ctx: &EvalContext<'_>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
    let EnabledState {
        observed,
        applications,
        readers,
    } = enabled;
    let chain_of = |node: ProtocolNodeId| {
        weak_ancestors
            .get(&node)
            .map(Vec::as_slice)
            .ok_or_else(|| ProtocolRefusal::fault("a-classified-node-has-weak-ancestors"))
    };
    let in_weak = |node| -> Result<bool, ProtocolRefusal> { Ok(!chain_of(node)?.is_empty()) };
    let is_apart = |left_instance: u64,
                    left_path: &ThreadPath,
                    left_node: ProtocolNodeId,
                    right_instance: u64,
                    right_path: &ThreadPath,
                    right_node: ProtocolNodeId|
     -> Result<bool, ProtocolRefusal> {
        if left_instance != right_instance {
            return Ok(false);
        }
        let left_chain = chain_of(left_node)?;
        let right_chain = chain_of(right_node)?;
        for ancestor in left_chain {
            if !right_chain
                .iter()
                .any(|other| other.parallel == ancestor.parallel)
            {
                continue;
            }
            for left_step in &left_path.steps {
                let super::identity::PathStep::Branch {
                    node: left_parallel,
                    branch: left_branch,
                    ordinal: left_ordinal,
                } = left_step
                else {
                    continue;
                };
                if left_parallel != &ancestor.path {
                    continue;
                }
                if right_path.steps.iter().any(|right_step| {
                    matches!(
                        right_step,
                        super::identity::PathStep::Branch {
                            node: right_parallel,
                            branch: right_branch,
                            ordinal: right_ordinal,
                        } if right_parallel == &ancestor.path
                            && right_ordinal == left_ordinal
                            && right_branch != left_branch
                    )
                }) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    };

    let mut footprints: BTreeMap<ThreadAttempt, Vec<Footprinted>> = BTreeMap::new();
    for application in applications {
        if !in_weak(application.key.node)? {
            continue;
        }
        footprints
            .entry(application.key)
            .or_default()
            .push(Footprinted {
                transition: application.transition,
                reads: application.reads,
                writes: application.writes,
            });
    }

    let mut touches: Vec<(u64, ThreadPath, ProtocolNodeId, Location, bool)> = Vec::new();
    for (key, instances) in &footprints {
        for instance in instances {
            for location in &instance.reads {
                touches.push((
                    key.instance,
                    key.path.clone(),
                    key.node,
                    location.clone(),
                    instance.writes.contains(location),
                ));
            }
            for location in instance.writes.difference(&instance.reads) {
                touches.push((
                    key.instance,
                    key.path.clone(),
                    key.node,
                    location.clone(),
                    true,
                ));
            }
        }
    }
    let mut active_readers = Vec::new();
    for reader in readers {
        if !in_weak(reader.node)? {
            continue;
        }
        for location in &reader.locations {
            touches.push((
                reader.instance,
                reader.path.clone(),
                reader.node,
                location.clone(),
                false,
            ));
        }
        active_readers.push(reader);
    }
    let mut shared = BTreeSet::new();
    for (index, first) in touches.iter().enumerate() {
        for second in touches.iter().skip(index + 1) {
            if !first.4 && !second.4 {
                continue;
            }
            if is_apart(first.0, &first.1, first.2, second.0, &second.1, second.2)?
                && ((first.4 && first.3.affects(&second.3))
                    || (second.4 && second.3.affects(&first.3)))
            {
                shared.insert(first.3.clone());
                shared.insert(second.3.clone());
            }
        }
    }
    let mut cells = BTreeMap::new();
    for (_, _, _, location, _) in &touches {
        if let std::collections::btree_map::Entry::Vacant(slot) = cells.entry(location.clone()) {
            if let Some(cell) = model.cell_of(observed, location, ctx)? {
                slot.insert(cell);
            }
        }
    }

    let mut attempts = BTreeMap::new();
    for (key, instances) in footprints {
        let parallel = chain_of(key.node)?
            .last()
            .map(|ancestor| ancestor.parallel)
            .ok_or_else(|| ProtocolRefusal::fault("a-classified-attempt-is-in-a-weak-parallel"))?;
        if !program.attempts.contains_key(&key.node) {
            return Err(ProtocolRefusal::fault("an-enabled-attempt-is-an-attempt"));
        }
        let mut by_transition = BTreeMap::new();
        for instance in instances {
            by_transition
                .entry(instance.transition.clone())
                .or_insert_with(|| classify_instance(instance, &shared));
        }
        let instances = by_transition.into_values().collect();
        let node = key.node;
        let node_text = program.text(node)?.to_owned();
        let parallel_text = program.text(parallel)?.to_owned();
        let ordering = ordering_of.get(&node).copied().flatten();
        attempts.insert(
            key,
            WeakAttempt {
                node: node_text,
                parallel: parallel_text,
                ordering,
                instances,
            },
        );
    }
    let readers = active_readers
        .into_iter()
        .map(|reader| {
            let shared_reads = reader.locations.intersection(&shared).cloned().collect();
            Ok((program.text(reader.node)?.to_owned(), shared_reads))
        })
        .collect::<Result<Vec<_>, ProtocolRefusal>>()?;
    Ok(StateWeakAccesses {
        attempts,
        shared,
        cells,
        readers,
    })
}

/// MA-2 and MA-4 over one instance's footprint.
fn classify_instance(instance: Footprinted, shared: &BTreeSet<Location>) -> AttemptInstance {
    let touched: BTreeSet<&Location> = instance.reads.union(&instance.writes).collect();
    let (on, local): (Vec<&Location>, Vec<&Location>) = touched
        .into_iter()
        .partition(|location| shared.contains(*location));
    let access = match on.as_slice() {
        [] => InstanceAccess::Access {
            class: AccessClass::Local,
            location: None,
        },
        [location @ Location::Field { .. }] => {
            let read = instance.reads.contains(*location);
            let write = instance.writes.contains(*location);
            let class = match (read, write) {
                (true, true) => AccessClass::Rmw,
                (false, true) => AccessClass::Store,
                (true, false) | (false, false) => AccessClass::Load,
            };
            InstanceAccess::Access {
                class,
                location: Some((*location).clone()),
            }
        }
        _ => {
            let locations: Vec<_> = on.into_iter().cloned().collect();
            let reads = locations
                .iter()
                .filter(|location| instance.reads.contains(*location))
                .cloned()
                .collect();
            let writes = locations
                .iter()
                .filter(|location| instance.writes.contains(*location))
                .cloned()
                .collect();
            InstanceAccess::Shape {
                locations,
                reads,
                writes,
            }
        }
    };
    AttemptInstance {
        transition: instance.transition,
        access,
        local: local.into_iter().cloned().collect(),
    }
}

/// FR-226 (ADR-025 MX-4): every load-buffering shape of a `parallel` that
/// `governing` resolves to `ra`, over the classification `accesses`.
///
/// A branch is read in program order along every path through it: a
/// `sequence` runs its children in order, the cases of a `choice` are
/// alternatives, a `repeat` body runs zero or more times and its `exhausted`
/// control follows a completed body, an `await` takes its `then` or its
/// `timeout`, and a nested `parallel` starts each branch afresh. A load
/// stays pending along a path until an acquire load or an acquire fence
/// meets it. A shared location is touched by another branch, as `accesses`
/// decides.
///
/// # Errors
///
/// [`ProtocolRefusal`] when the program names a node it does not hold.
pub(crate) fn load_buffering_shapes(
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    accesses: &WeakAccesses,
) -> Result<BTreeSet<LoadBufferingShape>, ProtocolRefusal> {
    let mut walk = Walk {
        program,
        governing,
        accesses,
        pending: Pending::new(),
        found: BTreeSet::new(),
    };
    fold(&mut walk, (program.root, false))?;
    Ok(walk.found)
}

/// The relaxed or non-atomic loads of a branch not yet followed by an
/// acquire on some path: each with its shared location.
type Pending = BTreeSet<(Location, ModelTransition)>;

/// The program-order walk of [`load_buffering_shapes`], on an explicit heap
/// stack so a control tree of any depth walks in constant native stack.
///
/// A node's loads pending before it and after it are threaded through
/// `pending`: a node's walk starts with the loads pending before it there
/// and leaves the loads pending after it there. Each control's frame keeps
/// what its later children start from and what it gathers over its paths,
/// and sets `pending` before each child is entered.
struct Walk<'a, 'p> {
    program: &'a Program<'p>,
    governing: &'a BTreeMap<ProtocolNodeId, MemoryModelName>,
    accesses: &'a WeakAccesses,
    /// The loads pending at the current point of the walk.
    pending: Pending,
    /// The shapes found so far.
    found: BTreeSet<LoadBufferingShape>,
}

/// An open control of [`Walk`]: what it does between and after its
/// children.
enum Open {
    /// A `parallel`: each branch starts afresh, and the loads pending before
    /// it are pending after it.
    Parallel { before: Pending },
    /// A `choice` with at least one case: each case starts from `before`,
    /// and the loads pending after it are those after any case.
    Choice {
        before: Pending,
        after: Pending,
        left: usize,
    },
    /// A `repeat`: `passes` passes of its body, each starting from the
    /// previous one's end, then its `exhausted` control from the last pass's
    /// end. The loads pending after it are those before it and after any
    /// pass or `exhausted`.
    Repeat {
        exits: Pending,
        passes: u64,
        done: u64,
    },
    /// An `await`: its event from `before`, its `then` from the event's end,
    /// its `timeout` from `before`.
    Await {
        before: Option<Pending>,
        after: Pending,
        done: u8,
    },
    /// Any other control: its children in order, each starting from the
    /// previous one's end.
    Sequence,
}

impl Fold for Walk<'_, '_> {
    /// A control and whether `ra` governs it.
    type Node = (ProtocolNodeId, bool);
    type Frame = Open;
    type Out = ();
    type Err = ProtocolRefusal;

    fn enter(
        &mut self,
        (node, ra): (ProtocolNodeId, bool),
        kids: &mut Kids<'_, '_, (ProtocolNodeId, bool)>,
    ) -> Result<Entered<Open, ()>, ProtocolRefusal> {
        let control = self.program.control(node)?;
        Ok(match control.step {
            ControlStep::Parallel => {
                let ra = self
                    .governing
                    .get(&node)
                    .map_or(ra, |model| *model == MemoryModelName::Ra);
                kids.extend(control.children.iter().map(|child| (*child, ra)));
                let before = std::mem::take(&mut self.pending);
                Entered::Open(Open::Parallel { before })
            }
            ControlStep::Attempt => {
                let pending = std::mem::take(&mut self.pending);
                self.pending = attempt(self.accesses, node, ra, pending, &mut self.found);
                Entered::Done(())
            }
            ControlStep::Fence => {
                if acquires(Some(self.program.fence_ordering(node)?)) {
                    self.pending = Pending::new();
                }
                Entered::Done(())
            }
            ControlStep::Choice if control.children.is_empty() => Entered::Done(()),
            ControlStep::Choice => {
                kids.extend(control.children.iter().map(|child| (*child, ra)));
                let before = self.pending.clone();
                Entered::Open(Open::Choice {
                    before,
                    after: Pending::new(),
                    left: control.children.len() - 1,
                })
            }
            ControlStep::Repeat => {
                let looped = self.program.repeat(node)?;
                // A third pass adds no pair: the loads pending after two are
                // those pending after any more.
                let passes = looped.max.map_or(2, |max| max.min(2));
                for _ in 0..passes {
                    kids.push((looped.body, ra));
                }
                if let Some(exhausted) = looped.exhausted {
                    kids.push((exhausted, ra));
                }
                Entered::Open(Open::Repeat {
                    exits: self.pending.clone(),
                    passes,
                    done: 0,
                })
            }
            ControlStep::Await => {
                let awaited = self.program.awaited(node)?;
                kids.extend([
                    (awaited.event, ra),
                    (awaited.then, ra),
                    (awaited.timeout, ra),
                ]);
                Entered::Open(Open::Await {
                    before: Some(self.pending.clone()),
                    after: Pending::new(),
                    done: 0,
                })
            }
            _ => {
                kids.extend(control.children.iter().map(|child| (*child, ra)));
                Entered::Open(Open::Sequence)
            }
        })
    }

    fn after_child(&mut self, open: &mut Open, (): &()) -> Result<Flow, ProtocolRefusal> {
        match open {
            Open::Parallel { .. } => self.pending = Pending::new(),
            Open::Choice {
                before,
                after,
                left,
            } => {
                after.extend(std::mem::take(&mut self.pending));
                if *left > 0 {
                    *left -= 1;
                    self.pending = before.clone();
                }
            }
            Open::Repeat {
                exits,
                passes,
                done,
            } => {
                if *done < *passes {
                    *done += 1;
                    exits.extend(self.pending.iter().cloned());
                } else {
                    exits.extend(std::mem::take(&mut self.pending));
                }
            }
            Open::Await {
                before,
                after,
                done,
            } => {
                *done += 1;
                if *done == 2 {
                    *after = std::mem::take(&mut self.pending);
                    self.pending = before.take().unwrap_or_default();
                } else if *done == 3 {
                    after.extend(std::mem::take(&mut self.pending));
                }
            }
            Open::Sequence => {}
        }
        Ok(Flow::Continue)
    }

    fn exit(&mut self, open: Open, _: &mut [()]) -> Result<(), ProtocolRefusal> {
        match open {
            Open::Parallel { before } => self.pending = before,
            Open::Choice { after, .. } => self.pending = after,
            Open::Repeat { exits, .. } => self.pending = exits,
            Open::Await { after, .. } => self.pending = after,
            Open::Sequence => {}
        }
        Ok(())
    }
}

/// The loads pending after the attempt `node`, over each of its
/// instances: an acquire load clears them, a relaxed or non-atomic load
/// of a shared location joins them, and a store to a shared location is
/// a shape with each pending load of another location.
fn attempt(
    accesses: &WeakAccesses,
    node: ProtocolNodeId,
    ra: bool,
    pending: Pending,
    found: &mut BTreeSet<LoadBufferingShape>,
) -> Pending {
    let Some(attempt) = accesses.of(node).filter(|_| ra) else {
        return pending;
    };
    if attempt.instances.is_empty() {
        return pending;
    }
    let mut after = Pending::new();
    for instance in &attempt.instances {
        let mut here = pending.clone();
        if let InstanceAccess::Access { class, location } = &instance.access {
            match (class, location) {
                (AccessClass::Load, _) if acquires(attempt.ordering) => {
                    here.clear();
                }
                (AccessClass::Load, Some(location)) => {
                    here.insert((location.clone(), instance.transition.clone()));
                }
                (AccessClass::Store, Some(location)) => {
                    for (loaded, load) in &pending {
                        if loaded != location {
                            found.insert(LoadBufferingShape {
                                load: load.clone(),
                                store: instance.transition.clone(),
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        after.extend(here);
    }
    after
}

/// Whether `ordering` is `acquire` or stronger, as a load or a fence.
fn acquires(ordering: Option<AccessOrdering>) -> bool {
    matches!(
        ordering,
        Some(AccessOrdering::Acquire | AccessOrdering::AcqRel | AccessOrdering::SeqCst)
    )
}

impl AccessShape {
    #[implements("FR-895-AC-54")]
    fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        match self {
            Self::MultiLocation { locations } => scope.vector(locations, |value| {
                super::identity::own_location(value, scope)
            }),
            Self::JoinPolicy | Self::OrderingMismatch { .. } => Ok(()),
        }
    }
}
impl WeakAccessFailure {
    #[implements("FR-895-AC-54")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.text(|| &self.site)?;
        if let Some(transition) = &self.transition {
            crate::simulation::model::own_transition(transition, scope)?;
        }
        self.shape.admit_prefix_ownership(scope)?;
        self.wire.admit_prefix_ownership(scope)
    }
}
impl WeakAccessShape {
    #[implements("FR-895-AC-54")]
    pub(super) fn admit_prefix_ownership(
        &self,
        scope: &crate::simulation::model::OwnershipScope<'_>,
    ) -> Result<(), crate::simulation::model::ModelKeyError> {
        scope.visit()?;
        scope.text(|| &self.site)?;
        if let Some(transition) = &self.transition {
            crate::simulation::model::own_transition(transition, scope)?;
        }
        self.shape.admit_prefix_ownership(scope)?;
        scope.vector(&self.failures, |failure| {
            failure.admit_prefix_ownership(scope)
        })?;
        self.wire.admit_prefix_ownership(scope)
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::LimitKind;
    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::expansion::ExpansionLimit;
    use crate::simulation::model::{BROKEN, EXHAUSTED};

    /// A no-write RMW takes its read ordering; a writing RMW remains one atomic access.
    #[trace("FR-229-AC-3", "FR-220-AC-14")]
    #[test]
    fn no_write_rmw_effects_use_load_ordering_without_splitting_writes() {
        use AccessOrdering::{AcqRel, Acquire, Relaxed, Release, SeqCst};

        for (written, read) in [
            (None, None),
            (Some(Relaxed), Some(Relaxed)),
            (Some(Release), Some(Relaxed)),
            (Some(Acquire), Some(Acquire)),
            (Some(AcqRel), Some(Acquire)),
            (Some(SeqCst), Some(SeqCst)),
        ] {
            assert_eq!(
                effective_access(AccessClass::Rmw, written, true),
                (AccessClass::Load, read),
                "the unchanged shared cell supplies a load: {written:?}"
            );
            assert_eq!(
                effective_access(AccessClass::Rmw, written, false),
                (AccessClass::Rmw, written),
                "the writing alternative stays indivisible: {written:?}"
            );
            assert_eq!(
                effective_access(AccessClass::Rmw, written, true)
                    .1
                    .is_some(),
                written.is_some(),
                "restricting read ordering preserves atomicity: {written:?}"
            );
        }
    }

    /// Shared-cell equality does not reclassify a local, load-only or store-only effect.
    #[trace("FR-220-AC-14")]
    #[test]
    fn effective_single_sided_accesses_restrict_only_their_own_ordering() {
        use AccessOrdering::{AcqRel, Acquire, Relaxed, Release, SeqCst};

        for shared_cell_unchanged in [false, true] {
            for (written, load, store) in [
                (None, None, None),
                (Some(Relaxed), Some(Relaxed), Some(Relaxed)),
                (Some(Release), Some(Relaxed), Some(Release)),
                (Some(Acquire), Some(Acquire), Some(Relaxed)),
                (Some(AcqRel), Some(Acquire), Some(Release)),
                (Some(SeqCst), Some(SeqCst), Some(SeqCst)),
            ] {
                for (class, expected) in [
                    (AccessClass::Local, written),
                    (AccessClass::Load, load),
                    (AccessClass::Store, store),
                ] {
                    assert_eq!(
                        effective_access(class, written, shared_cell_unchanged),
                        (class, expected),
                        "{class:?}/{written:?}/unchanged={shared_cell_unchanged}"
                    );
                }
            }
        }
    }

    /// A classification stop on a caller-raisable budget stops construction
    /// with that stop; one that broke an invariant stays a fault.
    #[trace("TC-665", "FR-220-AC-16")]
    #[test]
    fn a_budget_stop_is_a_stop_and_a_broken_one_a_fault() {
        for limit in [
            ExpansionLimit::MaxCandidates,
            ExpansionLimit::ValueLimit(LimitKind::ValueOccurrences),
            ExpansionLimit::Storage(filament_exact::StorageClass::Workspace),
        ] {
            let stop = || {
                let (cause, setting, unit) = match limit {
                    ExpansionLimit::MaxCandidates => (
                        fsl_foundation::stop_record::StopCause::SearchLimit,
                        "expansion.max_candidates",
                        fsl_foundation::stop_record::StopUnit::Count,
                    ),
                    ExpansionLimit::ValueLimit(kind) => (
                        fsl_foundation::stop_record::StopCause::ValueLimit,
                        fsl_foundation::stop_record::limit_setting(kind),
                        fsl_foundation::stop_record::StopUnit::of_limit(kind),
                    ),
                    ExpansionLimit::Storage(class) => (
                        fsl_foundation::stop_record::StopCause::StorageLimit,
                        match class {
                            filament_exact::StorageClass::Workspace => "storage.workspace_bytes",
                            filament_exact::StorageClass::Builder => "storage.builder_bytes",
                            filament_exact::StorageClass::Pending => "storage.pending_bytes",
                            filament_exact::StorageClass::Retained => "storage.retained_bytes",
                            filament_exact::StorageClass::Cache => "storage.cache_bytes",
                        },
                        fsl_foundation::stop_record::StopUnit::Bytes,
                    ),
                };
                ExpansionFailure::Stopped(
                    fsl_foundation::stop_record::StopRecord::named_limit(
                        cause, setting, 0, 1, unit,
                    )
                    .expect("a named storage or value bound"),
                )
            };
            let stop = stop();
            let record = stop
                .stop_record()
                .expect("candidate bound is a stop")
                .clone();
            let refusal = classification_stop(stop);
            assert!(
                matches!(&refusal, ProtocolRefusal::Stopped(stopped) if *stopped == record),
                "{refusal:?}"
            );
            assert_eq!(
                (refusal.code().as_str(), refusal.cause()),
                ("resource_exhausted", "insufficient-next-charge")
            );
        }
        let refusal = classification_stop(ExpansionFailure::fault(BROKEN));
        let ProtocolRefusal::Fault(fault) = &refusal else {
            panic!("{refusal:?}");
        };
        assert_eq!(fault.invariant(), "attempt-identities-list");
    }

    use crate::simulation::protocol::program::run_tree;
    use crate::simulation::protocol::program::{Await, Control, Loop, LoopGuard};
    use filament_checked::key::DeclarationKey;

    /// The recursive program-order walk [`Walk`] replaces, kept as the
    /// oracle it is compared with.
    fn oracle(
        program: &Program<'_>,
        governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
        accesses: &WeakAccesses,
        node: ProtocolNodeId,
        ra: bool,
        pending: Pending,
        found: &mut BTreeSet<LoadBufferingShape>,
    ) -> Result<Pending, ProtocolRefusal> {
        let control = program.control(node)?;
        match control.step {
            ControlStep::Parallel => {
                let ra = governing
                    .get(&node)
                    .map_or(ra, |model| *model == MemoryModelName::Ra);
                for child in &control.children {
                    oracle(
                        program,
                        governing,
                        accesses,
                        *child,
                        ra,
                        Pending::new(),
                        found,
                    )?;
                }
                Ok(pending)
            }
            ControlStep::Attempt => Ok(attempt(accesses, node, ra, pending, found)),
            ControlStep::Fence => {
                if acquires(Some(program.fence_ordering(node)?)) {
                    Ok(Pending::new())
                } else {
                    Ok(pending)
                }
            }
            ControlStep::Choice => {
                let mut after = Pending::new();
                for child in &control.children {
                    after.extend(oracle(
                        program,
                        governing,
                        accesses,
                        *child,
                        ra,
                        pending.clone(),
                        found,
                    )?);
                }
                if control.children.is_empty() {
                    after = pending;
                }
                Ok(after)
            }
            ControlStep::Repeat => {
                let looped = program.repeat(node)?;
                let mut exits = pending.clone();
                let mut entry = pending;
                let passes = looped.max.map_or(2, |max| max.min(2));
                for _ in 0..passes {
                    entry = oracle(program, governing, accesses, looped.body, ra, entry, found)?;
                    exits.extend(entry.iter().cloned());
                }
                if let Some(exhausted) = looped.exhausted {
                    exits.extend(oracle(
                        program, governing, accesses, exhausted, ra, entry, found,
                    )?);
                }
                Ok(exits)
            }
            ControlStep::Await => {
                let awaited = program.awaited(node)?;
                let matched = oracle(
                    program,
                    governing,
                    accesses,
                    awaited.event,
                    ra,
                    pending.clone(),
                    found,
                )?;
                let mut after = oracle(
                    program,
                    governing,
                    accesses,
                    awaited.then,
                    ra,
                    matched,
                    found,
                )?;
                after.extend(oracle(
                    program,
                    governing,
                    accesses,
                    awaited.timeout,
                    ra,
                    pending,
                    found,
                )?);
                Ok(after)
            }
            _ => {
                let mut pending = pending;
                for child in &control.children {
                    pending = oracle(program, governing, accesses, *child, ra, pending, found)?;
                }
                Ok(pending)
            }
        }
    }

    /// A `run` tree under construction, with the weak accesses and memory
    /// models its walk reads.
    #[derive(Default)]
    struct Tree {
        controls: BTreeMap<ProtocolNodeId, Control>,
        loops: BTreeMap<ProtocolNodeId, Loop<'static>>,
        awaits: BTreeMap<ProtocolNodeId, Await>,
        fences: BTreeMap<ProtocolNodeId, AccessOrdering>,
        governing: BTreeMap<ProtocolNodeId, MemoryModelName>,
        accesses: WeakAccesses,
        next: usize,
    }

    impl Tree {
        fn id(&mut self) -> ProtocolNodeId {
            self.next += 1;
            ProtocolNodeId::new(self.next)
        }

        fn control(&mut self, step: ControlStep, children: Vec<ProtocolNodeId>) -> ProtocolNodeId {
            let id = self.id();
            self.controls.insert(
                id,
                Control {
                    step,
                    name: String::new(),
                    text: String::new(),
                    parent: None,
                    children,
                },
            );
            id
        }

        fn repeat(
            &mut self,
            body: ProtocolNodeId,
            exhausted: Option<ProtocolNodeId>,
            max: Option<u64>,
        ) -> ProtocolNodeId {
            let id = self.control(ControlStep::Repeat, Vec::new());
            self.loops.insert(
                id,
                Loop {
                    body,
                    exhausted,
                    max,
                    post_test: false,
                    guard: LoopGuard::Package,
                    proof: None,
                },
            );
            id
        }

        fn awaiting(
            &mut self,
            event: ProtocolNodeId,
            then: ProtocolNodeId,
            timeout: ProtocolNodeId,
        ) -> ProtocolNodeId {
            let id = self.control(ControlStep::Await, Vec::new());
            self.awaits.insert(
                id,
                Await {
                    event,
                    then,
                    timeout,
                },
            );
            id
        }

        fn fence(&mut self, ordering: Option<AccessOrdering>) -> ProtocolNodeId {
            let id = self.control(ControlStep::Fence, Vec::new());
            if let Some(ordering) = ordering {
                self.fences.insert(id, ordering);
            }
            id
        }

        /// An attempt whose instances are `(class, location)` accesses.
        fn attempt(
            &mut self,
            ordering: Option<AccessOrdering>,
            instances: &[(AccessClass, Option<usize>)],
        ) -> ProtocolNodeId {
            let id = self.control(ControlStep::Attempt, Vec::new());
            let instances = instances
                .iter()
                .enumerate()
                .map(|(at, (class, location))| AttemptInstance {
                    transition: ModelTransition::new(
                        format!("\"op{}x{at}\"", id.index()),
                        None,
                        Vec::new(),
                        filament_canonical::Limits::new(4096),
                    )
                    .expect("a short transition text is valid"),
                    access: InstanceAccess::Access {
                        class: *class,
                        location: location.map(field),
                    },
                    local: Vec::new(),
                })
                .collect();
            self.accesses.attempts.insert(
                id,
                WeakAttempt {
                    node: format!("n{}", id.index()),
                    parallel: String::new(),
                    ordering,
                    instances,
                },
            );
            id
        }

        /// The program of the tree rooted at `root`. A `Program` borrows
        /// what it holds, so each call copies the tree into a new one.
        fn program(&self, root: ProtocolNodeId) -> Program<'static> {
            let controls = self
                .controls
                .iter()
                .map(|(id, control)| {
                    let copy = Control {
                        step: control.step,
                        name: String::new(),
                        text: String::new(),
                        parent: None,
                        children: control.children.clone(),
                    };
                    (*id, copy)
                })
                .collect();
            let loops = self
                .loops
                .iter()
                .map(|(id, looped)| {
                    let copy = Loop {
                        body: looped.body,
                        exhausted: looped.exhausted,
                        max: looped.max,
                        post_test: false,
                        guard: LoopGuard::Package,
                        proof: None,
                    };
                    (*id, copy)
                })
                .collect();
            let awaits = self
                .awaits
                .iter()
                .map(|(id, awaited)| {
                    let copy = Await {
                        event: awaited.event,
                        then: awaited.then,
                        timeout: awaited.timeout,
                    };
                    (*id, copy)
                })
                .collect();
            run_tree::program(root, controls, loops, awaits, self.fences.clone())
        }

        /// The shapes the walk finds from `root`.
        fn walked(
            &self,
            root: ProtocolNodeId,
        ) -> Result<BTreeSet<LoadBufferingShape>, ProtocolRefusal> {
            load_buffering_shapes(&self.program(root), &self.governing, &self.accesses)
        }

        /// The shapes the recursive oracle finds from `root`.
        fn recursive(
            &self,
            root: ProtocolNodeId,
        ) -> Result<BTreeSet<LoadBufferingShape>, ProtocolRefusal> {
            let mut found = BTreeSet::new();
            oracle(
                &self.program(root),
                &self.governing,
                &self.accesses,
                root,
                false,
                Pending::new(),
                &mut found,
            )
            .map(|_| found)
        }
    }

    fn field(location: usize) -> Location {
        Location::AnyField {
            field: DeclarationKey {
                package: "test".to_owned(),
                node: format!("f{location}"),
            },
        }
    }

    #[trace("FR-224-AC-3", "FR-224-AC-7", "FR-224-AC-8")]
    #[test]
    fn candidate_locations_keep_plain_sides_of_a_multi_location_footprint() {
        let location = |field: &str| {
            let (bounds, storage) = crate::test_support::context();
            Location::Field {
                object: crate::test_support::built(filament_exact::ObjectReference::construct(
                    crate::test_ids::universe_id(b"cells"),
                    crate::test_ids::effective_id(b"Cell"),
                    crate::test_support::built(filament_exact::ObjectId::construct(
                        "x".to_owned(),
                        &bounds,
                        &storage,
                    )),
                    &bounds,
                    &storage,
                )),
                field: DeclarationKey {
                    package: "cells".to_owned(),
                    node: field.to_owned(),
                },
            }
        };
        let (load, store, rmw) = (location("a"), location("b"), location("c"));
        let mut tree = Tree::default();
        let node = tree.attempt(None, &[(AccessClass::Rmw, Some(0))]);
        assert!(tree.accesses.non_atomic().is_empty());
        for (ordering, expected) in [
            (None, BTreeSet::from([load.clone(), store.clone()])),
            (Some(AccessOrdering::Relaxed), BTreeSet::new()),
        ] {
            let attempt = tree.accesses.attempts.get_mut(&node).unwrap();
            attempt.ordering = ordering;
            attempt.instances[0].access = InstanceAccess::Shape {
                locations: vec![load.clone(), store.clone(), rmw.clone()],
                reads: vec![load.clone(), rmw.clone()],
                writes: vec![store.clone(), rmw.clone()],
            };
            assert_eq!(tree.accesses.non_atomic(), expected);
        }
        let attempt = tree.accesses.attempts.get_mut(&node).unwrap();
        attempt.ordering = None;
        let both = vec![load, store];
        attempt.instances[0].access = InstanceAccess::Shape {
            locations: both.clone(),
            reads: both.clone(),
            writes: both,
        };
        assert!(tree.accesses.non_atomic().is_empty());
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// A random control of at most `depth` levels and about `budget` nodes;
    /// one in about two hundred references is broken (a missing control,
    /// ordering, loop or await), so the walk's refusals are exercised too.
    fn random(rng: &mut Rng, tree: &mut Tree, depth: usize, budget: &mut usize) -> ProtocolNodeId {
        if rng.below(200) == 0 {
            return ProtocolNodeId::new(usize::MAX - rng.below(4));
        }
        let leaf = depth == 0 || *budget == 0;
        *budget = budget.saturating_sub(1);
        let choice = if leaf { rng.below(2) } else { rng.below(8) };
        let children = |rng: &mut Rng, tree: &mut Tree, budget: &mut usize, most: usize| {
            let count = rng.below(most + 1);
            (0..count)
                .map(|_| random(rng, tree, depth - 1, budget))
                .collect::<Vec<_>>()
        };
        match choice {
            0 => {
                let ordering = [
                    None,
                    Some(AccessOrdering::Relaxed),
                    Some(AccessOrdering::Acquire),
                ][rng.below(3)];
                let classes = [
                    AccessClass::Load,
                    AccessClass::Store,
                    AccessClass::Rmw,
                    AccessClass::Local,
                ];
                let instances: Vec<_> = (0..rng.below(3))
                    .map(|_| {
                        let location = match rng.below(4) {
                            0 => None,
                            location => Some(location),
                        };
                        (classes[rng.below(4)], location)
                    })
                    .collect();
                tree.attempt(ordering, &instances)
            }
            1 => {
                let ordering = [
                    None,
                    Some(AccessOrdering::Relaxed),
                    Some(AccessOrdering::Acquire),
                    Some(AccessOrdering::SeqCst),
                    Some(AccessOrdering::Release),
                ][rng.below(5)];
                let ordering = if ordering.is_none() && rng.below(3) != 0 {
                    Some(AccessOrdering::Relaxed)
                } else {
                    ordering
                };
                tree.fence(ordering)
            }
            2 | 3 => {
                let kids = children(rng, tree, budget, 3);
                tree.control(ControlStep::Sequence, kids)
            }
            4 => {
                let kids = children(rng, tree, budget, 3);
                let id = tree.control(ControlStep::Parallel, kids);
                match rng.below(3) {
                    0 => {}
                    1 => {
                        tree.governing.insert(id, MemoryModelName::Sc);
                    }
                    _ => {
                        tree.governing.insert(id, MemoryModelName::Ra);
                    }
                }
                id
            }
            5 => {
                let kids = children(rng, tree, budget, 3);
                tree.control(ControlStep::Choice, kids)
            }
            6 => {
                let body = random(rng, tree, depth - 1, budget);
                let exhausted = (rng.below(2) == 0).then(|| random(rng, tree, depth - 1, budget));
                let max = [None, Some(0), Some(1), Some(2), Some(7)][rng.below(5)];
                if rng.below(40) == 0 {
                    // A `repeat` control with no loop record.
                    return tree.control(ControlStep::Repeat, Vec::new());
                }
                tree.repeat(body, exhausted, max)
            }
            _ => {
                let event = random(rng, tree, depth - 1, budget);
                let then = random(rng, tree, depth - 1, budget);
                let timeout = random(rng, tree, depth - 1, budget);
                if rng.below(40) == 0 {
                    // An `await` control with no await record.
                    return tree.control(ControlStep::Await, Vec::new());
                }
                tree.awaiting(event, then, timeout)
            }
        }
    }

    /// The heap-stack walk finds the same load-buffering shapes, and the same
    /// refusal, as the recursive walk it replaces, on random `run` trees 1 to
    /// 40 levels deep of every control kind.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn walk_matches_the_recursive_walk_on_random_run_trees() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let (mut shapes, mut refusals) = (0, 0);
        for round in 0..4000 {
            let mut tree = Tree::default();
            let depth = 1 + round % 40;
            let mut budget = 60;
            let inner = random(&mut rng, &mut tree, depth, &mut budget);
            // Most roots are an `ra` parallel of two branches, the first a
            // relaxed load, `inner` and stores to two other locations, so a
            // load left pending through any control of `inner` makes a shape.
            let root = if rng.below(4) == 0 {
                inner
            } else {
                let store = tree.attempt(
                    None,
                    &[(AccessClass::Store, Some(1)), (AccessClass::Store, Some(2))],
                );
                let load = tree.attempt(
                    Some(AccessOrdering::Relaxed),
                    &[(AccessClass::Load, Some(3))],
                );
                let first = tree.control(ControlStep::Sequence, vec![load, inner, store]);
                let other = random(&mut rng, &mut tree, depth, &mut budget);
                let root = tree.control(ControlStep::Parallel, vec![first, other]);
                tree.governing.insert(root, MemoryModelName::Ra);
                root
            };
            let (walked, recursive) = (tree.walked(root), tree.recursive(root));
            assert_eq!(walked, recursive, "round {round}");
            match &walked {
                Ok(found) => shapes += usize::from(!found.is_empty()),
                Err(_) => refusals += 1,
            }
        }
        assert!(shapes > 200, "the generator finds shapes: {shapes}");
        assert!(
            refusals > 200,
            "the generator exercises refusals: {refusals}"
        );
    }

    const DEPTH: usize = 100_000;

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack")
    }

    /// An `ra` parallel whose one branch is `inner` then a store to location
    /// 2: the relaxed load of location 1 that `inner` leaves pending forms the
    /// one shape with it.
    fn load_then_store(
        tree: &mut Tree,
        inner: ProtocolNodeId,
        load: ProtocolNodeId,
    ) -> ProtocolNodeId {
        let store = tree.attempt(None, &[(AccessClass::Store, Some(2))]);
        let branch = tree.control(ControlStep::Sequence, vec![inner, store]);
        let root = tree.control(ControlStep::Parallel, vec![branch]);
        tree.governing.insert(root, MemoryModelName::Ra);
        let shape = LoadBufferingShape {
            load: tree.accesses.attempts[&load].instances[0]
                .transition
                .clone(),
            store: tree.accesses.attempts[&store].instances[0]
                .transition
                .clone(),
        };
        let found = tree.walked(root).expect("the walk completes");
        assert_eq!(found, BTreeSet::from([shape]));
        root
    }

    /// A 100,000-deep nest of `sequence`s, each the first child of the one
    /// above with an attempt after it, walks on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn deep_nested_sequences_walk_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = Tree::default();
            let load = tree.attempt(None, &[(AccessClass::Load, Some(1))]);
            let mut inner = load;
            for _ in 0..DEPTH {
                let local = tree.attempt(None, &[(AccessClass::Local, None)]);
                inner = tree.control(ControlStep::Sequence, vec![inner, local]);
            }
            load_then_store(&mut tree, inner, load);
        });
    }

    /// A 100,000-deep nest of `repeat`s, each the one-pass body of the one
    /// above with an `exhausted` fence, walks on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn deep_repeat_bodies_walk_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = Tree::default();
            let load = tree.attempt(None, &[(AccessClass::Load, Some(1))]);
            let relaxed = tree.fence(Some(AccessOrdering::Relaxed));
            let mut inner = load;
            for _ in 0..DEPTH {
                inner = tree.repeat(inner, Some(relaxed), Some(1));
            }
            load_then_store(&mut tree, inner, load);
        });
    }

    /// A 100,000-deep chain of `await`s, each the `then` of the one above,
    /// walks on a 512 KiB stack; every event, `then` and `timeout` is read.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn deep_await_chain_walks_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = Tree::default();
            let load = tree.attempt(None, &[(AccessClass::Load, Some(1))]);
            let event = tree.attempt(None, &[(AccessClass::Local, None)]);
            let timeout = tree.fence(Some(AccessOrdering::Relaxed));
            let mut inner = load;
            for _ in 0..DEPTH {
                inner = tree.awaiting(event, inner, timeout);
            }
            load_then_store(&mut tree, inner, load);
        });
    }

    /// A broken reference at the bottom of a 100,000-deep nest of
    /// `sequence`s, `parallel`s and `choice`s is the walk's refusal, on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_broken_reference_is_refused_on_a_small_stack() {
        on_small_stack(|| {
            let mut tree = Tree::default();
            let mut inner = ProtocolNodeId::new(usize::MAX);
            let steps = [
                ControlStep::Sequence,
                ControlStep::Parallel,
                ControlStep::Choice,
            ];
            for level in 0..DEPTH {
                inner = tree.control(steps[level % 3], vec![inner]);
            }
            assert_eq!(
                tree.walked(inner),
                Err(ProtocolRefusal::fault("a-node-is-a-control"))
            );
        });
    }
}
