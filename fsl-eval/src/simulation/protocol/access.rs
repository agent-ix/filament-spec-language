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

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::AccessClass;
use filament_exact::{Value, ValueType};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::protocol::AccessOrdering;
use fsl_semantics::source::{CheckedProtocol, ControlStep, ProtocolNodeId};
use ix_trace_rs::implements;

use super::identity::ThreadPath;
use super::program::Program;
use super::ProtocolRefusal;
use crate::simulation::expansion::ExpansionStop;
use crate::simulation::footprint::Location;
use crate::simulation::model::encode::{reference_enc, value_enc, Enc};
use crate::simulation::model::FootprintError;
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
                            .canonical_bytes(quire_canonical::Limits::new(u64::MAX))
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
    /// [`quire_canonical::Error`] when the text exceeds the identity limits.
    pub fn failures_text(&self) -> Result<String, quire_canonical::Error> {
        self.wire
            .canonical_text(quire_canonical::Limits::new(u64::MAX))
    }

    /// The first failure's shape as canonical JSON.
    pub fn shape_text(&self) -> Result<String, quire_canonical::Error> {
        self.failures
            .first()
            .ok_or_else(|| quire_canonical::Error::Serialize("no weak-access failures".into()))?
            .shape_text()
    }
}

impl WeakAccessFailure {
    /// The shape's canonical text.
    pub fn shape_text(&self) -> Result<String, quire_canonical::Error> {
        self.wire
            .canonical_text(quire_canonical::Limits::new(u64::MAX))
    }
}

/// EN-1's sharing and classification of every weak `parallel` of one
/// protocol subject.
#[derive(Clone, Debug, Default)]
pub struct WeakAccesses {
    attempts: BTreeMap<ProtocolNodeId, WeakAttempt>,
    /// Effective concrete application alternatives used only by the warning walk.
    warning_attempts: BTreeMap<ProtocolNodeId, Vec<WarningApplication>>,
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
    attempts: BTreeMap<ThreadAttempt, WeakAttempt>,
    shared: BTreeSet<Location>,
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
    #[implements("FR-226-AC-4")]
    pub(crate) fn extend(&mut self, other: Self) {
        for (node, alternatives) in other.warning_attempts {
            self.warning_attempts
                .entry(node)
                .or_default()
                .extend(alternatives);
        }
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

    /// The shared locations some attempt of a weak `parallel` loads or
    /// stores with no `ordering`, a non-atomic access (ADR-025 MA-2): the
    /// locations that carry a race summary (DR-3). A subject with none has
    /// no race-freedom item (DR-4).
    pub fn non_atomic(&self) -> BTreeSet<Location> {
        self.attempts
            .values()
            .filter(|attempt| attempt.ordering.is_none())
            .flat_map(|attempt| &attempt.instances)
            .filter_map(|instance| match &instance.access {
                InstanceAccess::Access {
                    class: AccessClass::Load | AccessClass::Store,
                    location: Some(location),
                } => Some(location.clone()),
                _ => None,
            })
            .collect()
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

/// A concrete application's shared-cell effects, before identity deduplication.
struct ApplicationEffect {
    transition: ModelTransition,
    unchanged: BTreeSet<Location>,
}

/// One effective access alternative; distinct post-states may share an identity.
#[derive(Clone, Debug)]
struct WarningApplication {
    transition: ModelTransition,
    access: InstanceAccess,
    ordering: Option<AccessOrdering>,
}

/// Restrict an ordering to the access kind that takes it (FR-902).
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

/// An unchanged shared RMW application reads with its load ordering (MA-5).
#[implements("FR-226-AC-4", "FR-229-AC-3")]
pub(super) fn effective_access(
    class: AccessClass,
    ordering: Option<AccessOrdering>,
    unchanged: bool,
) -> (AccessClass, Option<AccessOrdering>) {
    let class = if class == AccessClass::Rmw && unchanged {
        AccessClass::Load
    } else {
        class
    };
    (class, effective_ordering(class, ordering))
}

/// Compare the shared cell's canonical values in one real application.
#[implements("FR-226-AC-4", "FR-229-AC-3")]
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
pub(crate) enum ClassificationMode {
    /// Guard-agnostic footprints that reserve memory-model backing.
    Potential,
    /// Applications enabled in the supplied model observation.
    Enabled,
    /// Enabled concrete successor effects retained for load-buffering warnings.
    Warning,
}

/// The refusal a stop of EN-1's classification over an initial state is: a
/// budget the expansion reached, or another stop it settles, stops
/// construction with that stop (FR-120 "Post-states"); a broken invariant
/// is a fault.
fn classification_stop(stop: ExpansionStop) -> ProtocolRefusal {
    if stop.is_internal_failure() {
        ProtocolRefusal::fault("attempt-identities-list")
    } else {
        ProtocolRefusal::InitialStop(stop)
    }
}

/// EN-1 (MA-1, MA-2): instantiate and classify every attempt of every
/// `parallel` `governing` resolves weak, over the identities of `initial`.
///
/// # Errors
///
/// [`ProtocolRefusal`] when an application has no footprint;
/// [`ProtocolRefusal::InitialStop`] when listing the identities stops on a
/// budget, and [`ProtocolRefusal::Fault`] when it breaks an invariant.
#[implements("FR-220-AC-11", "FR-226-AC-4")]
pub(crate) fn classify(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    initial: Option<&ModelSimState>,
    over: &Value,
    mode: ClassificationMode,
) -> Result<WeakAccesses, ProtocolRefusal> {
    classify_with(
        model,
        ClassificationSource::Checked(protocol),
        program,
        governing,
        initial,
        over,
        mode,
    )
}

/// The selected route's source of binders and attempt orderings.
#[derive(Clone, Copy)]
pub(super) enum ClassificationSource<'a> {
    Checked(&'a CheckedProtocol),
    Package {
        package: &'a super::PackageProtocolProgram<'a>,
        subject: &'a crate::model_subject::ProtocolSubject<'a>,
    },
}

/// An application contributes only when its attempt predicate is true.
#[implements("FR-220-AC-11", "FR-226-AC-4")]
fn admits_application(
    model: &ModelSystem<'_>,
    source: ClassificationSource<'_>,
    program: &Program<'_>,
    node: ProtocolNodeId,
    over: &Value,
    observed: &ModelSimState,
    applied: &crate::simulation::model::Applied,
) -> Result<bool, ProtocolRefusal> {
    let attempt = program
        .attempts
        .get(&node)
        .ok_or_else(|| ProtocolRefusal::fault("an-attempt-node-is-an-attempt"))?;
    let package_constraint = match source {
        ClassificationSource::Checked(_) => None,
        ClassificationSource::Package { package, .. } => package
            .controls
            .get(&node)
            .and_then(|control| control.constraint.as_ref()),
    };
    if attempt.constraint.is_none() && package_constraint.is_none() {
        return Ok(true);
    }
    let mut frame = vec![None; program.slots.len()];
    if let Some(entry) = frame.first_mut() {
        *entry = Some(over.clone());
    }
    if let (Some(slot), Some(result)) = (attempt.binds, applied.result.as_ref()) {
        if let Some(entry) = frame.get_mut(slot) {
            *entry = Some(result.clone());
        }
    }
    let verdict = match (source, attempt.constraint, package_constraint) {
        (ClassificationSource::Checked(_), Some(body), None) => super::evaluate_source_predicate(
            model,
            body,
            frame,
            &model
                .observation_of(observed)
                .map_err(classification_stop)?,
        ),
        (ClassificationSource::Package { package, subject }, None, Some(slot)) => {
            super::evaluate_package_predicate(
                model, package, subject, program, slot, frame, observed,
            )
        }
        _ => {
            return Err(ProtocolRefusal::fault(
                "an-attempt-constraint-has-its-selected-route-form",
            ))
        }
    }
    .map_err(classification_stop)?;
    Ok(matches!(verdict, crate::simulation::model::Verdict::True))
}

#[implements("FR-226-AC-4", "FR-220-AC-11")]
pub(super) fn classify_with(
    model: &ModelSystem<'_>,
    source: ClassificationSource<'_>,
    program: &Program<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
    initial: Option<&ModelSimState>,
    over: &Value,
    mode: ClassificationMode,
) -> Result<WeakAccesses, ProtocolRefusal> {
    let (protocol, package_constraints) = match source {
        ClassificationSource::Checked(protocol) => (Some(protocol), None),
        ClassificationSource::Package { package, .. } => {
            (None, Some((&package.over_key, &package.controls)))
        }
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
    let parameters: Vec<(String, ValueType)> = protocol
        .into_iter()
        .flat_map(|protocol| protocol.slots.binders.iter())
        .map(|binder| (binder.name.clone(), binder.value_type.clone()))
        .collect();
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
        let reads =
            match (constraint, package_constraints) {
                (None, None) => continue,
                (Some(body), None) => model.node_reads(path, &parameters, body, over).map_err(
                    |error| match error {
                        FootprintError::Refused(refusal) => ProtocolRefusal::NodeFootprint {
                            node: path.to_owned(),
                            refusal,
                        },
                        FootprintError::UnknownTransition | FootprintError::UnknownConstraint => {
                            ProtocolRefusal::fault("a-node-constraint-has-a-footprint")
                        }
                    },
                )?,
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
                        .package_node_reads(path, slot, over_key, over)
                        .map_err(|error| match error {
                            crate::simulation::model::ProtocolNodeReadError::Selection(failure) => {
                                ProtocolRefusal::PackageNodeFootprint {
                                    package: package_name.to_owned(),
                                    node: path.to_owned(),
                                    failure,
                                }
                            }
                            crate::simulation::model::ProtocolNodeReadError::Footprint(refusal) => {
                                ProtocolRefusal::NodeFootprint {
                                    node: path.to_owned(),
                                    refusal,
                                }
                            }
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
    let mut effects: BTreeMap<ProtocolNodeId, Vec<ApplicationEffect>> = BTreeMap::new();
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
        let transitions: Vec<(ModelTransition, Option<ModelSimState>)> = match mode {
            ClassificationMode::Potential => model
                .attempt_identities(initial, &operation)
                .map_err(classification_stop)?
                .into_iter()
                .map(|transition| (transition, None))
                .collect(),
            ClassificationMode::Enabled | ClassificationMode::Warning => {
                let selected = |clause| attempt.contracts.contains(&clause);
                let applications = model
                    .apply_operation(initial, &operation, &selected, &mut model.budget())
                    .map_err(classification_stop)?;
                let mut admitted = Vec::new();
                for applied in applications.successors {
                    if !admits_application(model, source, program, *node, over, initial, &applied)?
                    {
                        continue;
                    }
                    let post = (mode == ClassificationMode::Warning).then_some(applied.state);
                    admitted.push((applied.transition, post));
                }
                admitted
            }
        };
        let mut instances = BTreeMap::new();
        let path = program.text(*node)?;
        for (transition, post) in transitions {
            let footprint = model
                .footprint_selecting(&transition, Some(&attempt.contracts))
                .map_err(|error| match error {
                    FootprintError::Refused(refusal) => ProtocolRefusal::NodeFootprint {
                        node: path.to_owned(),
                        refusal,
                    },
                    FootprintError::UnknownTransition | FootprintError::UnknownConstraint => {
                        ProtocolRefusal::fault("an-attempt-transition-has-a-footprint")
                    }
                })?;
            if let Some(post) = post {
                let mut unchanged = BTreeSet::new();
                for location in &footprint.writes {
                    let cell = model
                        .cell_of(initial, location)
                        .map_err(classification_stop)?;
                    if cell.is_some_and(|cell| cell_unchanged(model, initial, &post, &cell)) {
                        unchanged.insert(location.clone());
                    }
                }
                effects.entry(*node).or_default().push(ApplicationEffect {
                    transition: transition.clone(),
                    unchanged,
                });
            }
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
                .cell_of(initial, &touch.location)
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
                control.operation == fsl_package::protocol_view::ControlOperation::Attempt
            })
            .map(|control| (control.id, control.ordering))
            .collect(),
        None => protocol
            .into_iter()
            .flat_map(|protocol| protocol.memory.accesses.iter())
            .map(|access| {
                (
                    access.node,
                    access
                        .ordering
                        .map(fsl_semantics::evaluator::access_ordering),
                )
            })
            .collect(),
    };
    let mut attempts = BTreeMap::new();
    let mut warning_attempts = BTreeMap::new();
    for (node, instances) in footprints {
        let Some((parallel, _)) = chains.get(&node) else {
            continue;
        };
        let classified: Vec<_> = instances
            .into_iter()
            .map(|instance| classify_instance(instance, &shared))
            .collect();
        let ordering = ordering_of.get(&node).copied().flatten();
        let mut alternatives = Vec::new();
        for effect in effects.remove(&node).unwrap_or_default() {
            let at = classified
                .binary_search_by(|instance| instance.transition.cmp(&effect.transition))
                .map_err(|_| ProtocolRefusal::fault("a-warning-application-has-a-footprint"))?;
            let instance = &classified[at];
            let (access, ordering) = match &instance.access {
                InstanceAccess::Access { class, location } => {
                    let unchanged = location
                        .as_ref()
                        .is_some_and(|at| effect.unchanged.contains(at));
                    let (class, ordering) = effective_access(*class, ordering, unchanged);
                    (
                        InstanceAccess::Access {
                            class,
                            location: location.clone(),
                        },
                        ordering,
                    )
                }
                access @ InstanceAccess::Shape { .. } => (access.clone(), ordering),
            };
            alternatives.push(WarningApplication {
                transition: effect.transition,
                access,
                ordering,
            });
        }
        if !alternatives.is_empty() {
            warning_attempts.insert(node, alternatives);
        }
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
        warning_attempts,
        load_candidates,
        readers,
        shared,
        cells,
    })
}

/// Classify only the applications and readers enabled at one reachable
/// protocol state. Applications have already passed their selected
/// preconditions and attempt constraints over their thread observations.
pub(crate) fn classify_enabled_state(
    model: &ModelSystem<'_>,
    protocol: &CheckedProtocol,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    observed: &ModelSimState,
    applications: Vec<EnabledApplication>,
    readers: Vec<EnabledReader>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
    let ordering_of = protocol
        .memory
        .accesses
        .iter()
        .map(|access| {
            (
                access.node,
                access
                    .ordering
                    .map(fsl_semantics::evaluator::access_ordering),
            )
        })
        .collect();
    classify_enabled_with_orderings(
        model,
        program,
        weak_ancestors,
        observed,
        applications,
        readers,
        &ordering_of,
    )
}

/// FR-940 package form of the state-local EN-1 classification.
pub(crate) fn classify_enabled_package_state(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    observed: &ModelSimState,
    applications: Vec<EnabledApplication>,
    readers: Vec<EnabledReader>,
    orderings: &BTreeMap<ProtocolNodeId, Option<AccessOrdering>>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
    classify_enabled_with_orderings(
        model,
        program,
        weak_ancestors,
        observed,
        applications,
        readers,
        orderings,
    )
}

fn classify_enabled_with_orderings(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    weak_ancestors: &BTreeMap<ProtocolNodeId, Vec<WeakAncestor>>,
    observed: &ModelSimState,
    applications: Vec<EnabledApplication>,
    readers: Vec<EnabledReader>,
    ordering_of: &BTreeMap<ProtocolNodeId, Option<AccessOrdering>>,
) -> Result<StateWeakAccesses, ProtocolRefusal> {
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
            if let Some(cell) = model
                .cell_of(observed, location)
                .map_err(|_| ProtocolRefusal::fault("enabled-footprint-cell-is-listable"))?
            {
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
    let walk = Walk {
        program,
        governing,
        accesses,
    };
    let mut found = BTreeSet::new();
    walk.node(program.root, false, Pending::new(), &mut found)?;
    Ok(found)
}

/// The relaxed or non-atomic loads of a branch not yet followed by an
/// acquire on some path: each with its shared location.
type Pending = BTreeSet<(Location, ModelTransition)>;

struct Walk<'a, 'p> {
    program: &'a Program<'p>,
    governing: &'a BTreeMap<ProtocolNodeId, MemoryModelName>,
    accesses: &'a WeakAccesses,
}

impl Walk<'_, '_> {
    /// Walk `node` with the loads `pending` before it; the loads pending
    /// after it, over every path through it. Shapes found are added to
    /// `found` when `ra` governs.
    #[implements("FR-226-AC-5")]
    fn node(
        &self,
        node: ProtocolNodeId,
        ra: bool,
        pending: Pending,
        found: &mut BTreeSet<LoadBufferingShape>,
    ) -> Result<Pending, ProtocolRefusal> {
        use fsl_semantics::source::ControlStep;
        let control = self.program.control(node)?;
        match control.step {
            ControlStep::Parallel => {
                let ra = self
                    .governing
                    .get(&node)
                    .map_or(ra, |model| *model == MemoryModelName::Ra);
                for child in &control.children {
                    self.node(*child, ra, Pending::new(), found)?;
                }
                Ok(pending)
            }
            ControlStep::Attempt => Ok(self.attempt(node, ra, pending, found)),
            ControlStep::Fence => {
                if acquires(Some(self.program.fence_ordering(node)?)) {
                    Ok(Pending::new())
                } else {
                    Ok(pending)
                }
            }
            ControlStep::Choice => {
                let mut after = Pending::new();
                for child in &control.children {
                    after.extend(self.node(*child, ra, pending.clone(), found)?);
                }
                if control.children.is_empty() {
                    after = pending;
                }
                Ok(after)
            }
            ControlStep::Repeat => {
                let looped = self.program.repeat(node)?;
                let mut exits = pending.clone();
                let mut entry = pending;
                // A third pass adds no pair: the loads pending after two are
                // those pending after any more.
                let passes = looped.max.map_or(2, |max| max.min(2));
                for _ in 0..passes {
                    entry = self.node(looped.body, ra, entry, found)?;
                    exits.extend(entry.iter().cloned());
                }
                if let Some(exhausted) = looped.exhausted {
                    exits.extend(self.node(exhausted, ra, entry, found)?);
                }
                Ok(exits)
            }
            ControlStep::Await => {
                let awaited = self.program.awaited(node)?;
                let matched = self.node(awaited.event, ra, pending.clone(), found)?;
                let mut after = self.node(awaited.then, ra, matched, found)?;
                after.extend(self.node(awaited.timeout, ra, pending, found)?);
                Ok(after)
            }
            _ => {
                let mut pending = pending;
                for child in &control.children {
                    pending = self.node(*child, ra, pending, found)?;
                }
                Ok(pending)
            }
        }
    }

    /// The loads pending after the attempt `node`, over each of its
    /// instances: an acquire load clears them, a relaxed or non-atomic load
    /// of a shared location joins them, and a store to a shared location is
    /// a shape with each pending load of another location.
    #[implements("FR-226-AC-4")]
    fn attempt(
        &self,
        node: ProtocolNodeId,
        ra: bool,
        pending: Pending,
        found: &mut BTreeSet<LoadBufferingShape>,
    ) -> Pending {
        let Some(alternatives) = self.accesses.warning_attempts.get(&node).filter(|_| ra) else {
            return pending;
        };
        if alternatives.is_empty() {
            return pending;
        }
        let mut after = Pending::new();
        for instance in alternatives {
            let mut here = pending.clone();
            if let InstanceAccess::Access { class, location } = &instance.access {
                match (class, location) {
                    (AccessClass::Load, _) if acquires(instance.ordering) => {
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
}

/// Whether `ordering` is `acquire` or stronger, as a load or a fence.
fn acquires(ordering: Option<AccessOrdering>) -> bool {
    matches!(
        ordering,
        Some(AccessOrdering::Acquire | AccessOrdering::AcqRel | AccessOrdering::SeqCst)
    )
}

#[cfg(test)]
mod tests {
    use filament_exact::LimitKind;
    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::expansion::ExpansionLimit;
    use crate::simulation::model::{BROKEN, EXHAUSTED};

    /// No-write RMWs use the read part of every ordering; writing RMWs
    /// retain their class and ordering before the memory model steps them.
    #[trace("FR-226-AC-4", "FR-220-AC-14", "FR-229-AC-3")]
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
            let (class, effective) = effective_access(AccessClass::Rmw, written, true);
            assert_eq!(class, AccessClass::Load, "{written:?}");
            assert_eq!(effective, read, "{written:?}");
            assert_eq!(
                effective.is_some(),
                written.is_some(),
                "atomicity: {written:?}"
            );
            assert_eq!(
                effective_access(AccessClass::Rmw, written, false),
                (AccessClass::Rmw, written),
                "a writing RMW remains indivisible: {written:?}"
            );
        }
    }

    /// A classification stop on a caller-raisable budget stops construction
    /// with that stop; one that broke an invariant stays a fault.
    #[trace("TC-665", "FR-220-AC-16")]
    #[test]
    fn a_budget_stop_is_a_stop_and_a_broken_one_a_fault() {
        for limit in [
            ExpansionLimit::MaxCandidates,
            ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits),
        ] {
            let stop = ExpansionStop {
                cause: EXHAUSTED,
                limit: Some(limit),
            };
            let refusal = classification_stop(stop);
            assert!(
                matches!(&refusal, ProtocolRefusal::InitialStop(stopped) if *stopped == stop),
                "{refusal:?}"
            );
            assert_eq!(
                (refusal.code().as_str(), refusal.cause()),
                ("resource_exhausted", "insufficient-next-charge")
            );
        }
        let refusal = classification_stop(ExpansionStop {
            cause: BROKEN,
            limit: None,
        });
        let ProtocolRefusal::Fault(fault) = &refusal else {
            panic!("{refusal:?}");
        };
        assert_eq!(fault.invariant(), "attempt-identities-list");
    }
}
