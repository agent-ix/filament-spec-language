// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-166 and FR-168 Outputs (ADR-022 GV-1 to GV-7, GX-1): what EN-1
//! decides for one state-graph item instance, and the evidence it carries.
//!
//! The engine is `fsl-analyze`'s; the core owns this vocabulary because the
//! settlement map and the replay of the evidence read it (ADR-029 CB-2).

use ix_trace_rs::implements;
use std::collections::BTreeSet;

use crate::identity::{DeclaredDomain, ProfileSelection};
use filament_exact::{NodeKey, ObjectReference, ScalarLimits};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_eval::simulation::SampleProvenance;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::BackendId;
use fsl_foundation::ReductionKind;
use fsl_package::ObligationIdentity;
use fsl_route::deadlock::ItemObligation;
use fsl_semantics::check::PredicateRole;
use fsl_semantics::check::StateGraphForm;
use serde::{Deserialize, Serialize, Serializer};

use crate::certificate::state_graph::StateGraphCertificate;
use crate::model_check::counterexample::ModelStep;
use crate::model_check::limits::ReachedLimit;
use crate::model_check::subject_identity::SubjectIdentity;
use crate::proof_result::{AppliedReduction, IncompleteCause};

/// A path of the subject's state graph (ADR-022 GX-1): an initial state and
/// the steps taken from it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelPath {
    /// The index of the path's initial state in the subject's initial list.
    pub initial: u32,
    /// The steps, in order: transition identity and post-state key.
    pub steps: Vec<ModelStep>,
}

/// A lasso of the subject's state graph in ADR-018 CX-2's step and loop shape
/// (FR-170, FR-181): a path whose steps are the stem and then the loop.
///
/// The loop re-enters at the position `loop_entry`, so its steps are the
/// path's steps from `loop_entry` on and the last post-state of the path is
/// the state at `loop_entry`. A loop that is the one terminal stutter step
/// (ADR-018 SM-4) has no model step: `loop_entry` is the path's length, the
/// position of the terminal state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelLasso {
    /// The stem and the loop.
    pub path: ModelPath,
    /// The position the loop re-enters, in `0..=path.steps.len()`.
    pub loop_entry: u32,
}

/// The form name carried when a selected reduction does not preserve a
/// state-graph claim (FR-167, FR-169).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateGraphPropertyForm {
    /// `possible`.
    Possible,
    /// `always possible`.
    AlwaysPossible,
    /// `unique path`.
    UniquePath,
}

impl StateGraphPropertyForm {
    /// The FR-331 wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Possible => "possible",
            Self::AlwaysPossible => "always-possible",
            Self::UniquePath => "unique-path",
        }
    }
}

impl From<&StateGraphForm> for StateGraphPropertyForm {
    fn from(form: &StateGraphForm) -> Self {
        match form {
            StateGraphForm::Possible { .. } => Self::Possible,
            StateGraphForm::AlwaysPossible { .. } => Self::AlwaysPossible,
            StateGraphForm::UniquePath { .. } => Self::UniquePath,
        }
    }
}

/// One initial state's HP-5 witness: a lasso on which the body is true and
/// whose loop is fair, and its source (FR-181).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LassoWitness {
    /// The lasso.
    pub lasso: ModelLasso,
    /// How it was found.
    pub source: WitnessSource,
}

/// How a witness for one initial state was found (ADR-022 GV-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WitnessSource {
    /// A phase 0 walk, named by its seed and trace index (FR-166).
    Sampled(SampleProvenance),
    /// Phase 1's canonical shortest path over the explored graph (FR-168).
    Explored,
    /// An unrolled witness whose finite depth was selected by FR-181.
    Unrolled {
        /// The explored depth that produced the path.
        depth: u64,
    },
}

/// FSpec FR-393's witness source on the wire: numeric provenance values are
/// decimal strings, never JSON numbers.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "kebab-case", deny_unknown_fields)]
pub enum WitnessSourceWire {
    /// A seeded walk.
    Sampled {
        /// The run's seed.
        seed: String,
        /// The walk's index in the run.
        trace_index: String,
    },
    /// A path over the explored graph.
    Explored,
    /// An unrolled witness.
    Unrolled {
        /// The depth that produced the path.
        depth: String,
    },
}

impl From<&WitnessSource> for WitnessSourceWire {
    fn from(source: &WitnessSource) -> Self {
        match source {
            WitnessSource::Sampled(provenance) => Self::Sampled {
                seed: provenance.seed.to_string(),
                trace_index: provenance.trace.to_string(),
            },
            WitnessSource::Explored => Self::Explored,
            WitnessSource::Unrolled { depth } => Self::Unrolled {
                depth: depth.to_string(),
            },
        }
    }
}

impl Serialize for WitnessSource {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        WitnessSourceWire::from(self).serialize(serializer)
    }
}

/// One initial state's witness: a path ending at a node where the target
/// holds, and its source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphWitness {
    /// The path.
    pub path: ModelPath,
    /// How it was found.
    pub source: WitnessSource,
}

/// The path a state-graph witness records, or a fair temporal product lasso
/// that FR-181 replays through its own product system (FR-170, GX-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WitnessPath {
    /// A finite path ending at a state where the claim's target holds.
    Path(ModelPath),
    /// A temporal product lasso routed to FR-181.
    Lasso(ModelLasso),
}

/// Which closure system a trap belongs to (FR-170).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrapClosure {
    /// The forward closure in the model state graph.
    StateGraph,
    /// One initial state's part of a temporal product; FR-181 owns replay.
    Product,
}

/// FR-170's typed state-graph evidence. `S` is how each witness path was
/// found: [`WitnessSource`] as an engine knows it, or [`WitnessSourceWire`]
/// as an FSpec FR-393 document records it. Replay reads no source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GraphEvidence<S = WitnessSource> {
    /// One path for each initial state, with the source of each path.
    Witness {
        /// The paths in initial-state order and how each was found.
        paths: Vec<(WitnessPath, S)>,
        /// The instance: see [`GraphEvidence::over`].
        over: Vec<fsl_eval::model_subject::ModelInstance>,
    },
    /// A stem to a state whose forward closure is claimed to have no target.
    Trap {
        /// The path to the trap state.
        stem: ModelPath,
        /// The closure system used by the claim that produced it.
        closure: TrapClosure,
        /// The instance: see [`GraphEvidence::over`].
        over: Vec<fsl_eval::model_subject::ModelInstance>,
    },
    /// Two distinct paths from one `from` state to their first `to` state.
    PathPair {
        /// The path to the `from` state.
        stem: ModelPath,
        /// The first path from the stem's final state.
        first: Vec<ModelStep>,
        /// The second path from the stem's final state.
        second: Vec<ModelStep>,
        /// The instance: see [`GraphEvidence::over`].
        over: Vec<fsl_eval::model_subject::ModelInstance>,
    },
    /// A path to the first state where a claim predicate has no value.
    Undefined {
        /// The path to the undefined evaluation.
        stem: ModelPath,
        /// The undefined predicate and its location.
        undefined: GraphUndefined,
        /// The instance: see [`GraphEvidence::over`].
        over: Vec<fsl_eval::model_subject::ModelInstance>,
    },
}

impl<S> GraphEvidence<S> {
    /// The instance the evidence is for: one bound object per object
    /// parameter, in parameter order, and none for a claim without one. A
    /// state-graph claim has at most one `over` parameter; an HP-5 clause may
    /// have several.
    #[must_use]
    pub fn over(&self) -> &[fsl_eval::model_subject::ModelInstance] {
        match self {
            Self::Witness { over, .. }
            | Self::Trap { over, .. }
            | Self::PathPair { over, .. }
            | Self::Undefined { over, .. } => over,
        }
    }
}

/// FR-393's model-graph replay envelope. Its obligation identity is the claim
/// triple and the subject part, and names no instance; unlike backend and
/// input replay envelopes it has no replay target or nested transcript/input
/// source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphEvidenceEnvelope {
    obligation_identity: ObligationIdentity,
    subject_obligation: ItemObligation<SubjectIdentity>,
    occurrence_key: filament_semantic_value::provenance::OccurrenceKey,
    claim_node: NodeKey,
    profile_selections: Vec<ProfileSelection>,
    run_limits: ScalarLimits,
    declared_domains: Vec<DeclaredDomain>,
    backend: BackendId,
    family_payload: Vec<u8>,
    zone_certificate: Option<Box<crate::ZoneCertificate<ItemObligation<()>>>>,
}

impl GraphEvidenceEnvelope {
    /// Build a typed model-graph evidence envelope.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-170-AC-11")]
    pub fn new(
        obligation_identity: ObligationIdentity,
        subject_obligation: ItemObligation<SubjectIdentity>,
        occurrence_key: filament_semantic_value::provenance::OccurrenceKey,
        claim_node: NodeKey,
        profile_selections: Vec<ProfileSelection>,
        run_limits: ScalarLimits,
        declared_domains: Vec<DeclaredDomain>,
        backend: BackendId,
        family_payload: Vec<u8>,
    ) -> Self {
        Self {
            obligation_identity,
            subject_obligation,
            occurrence_key,
            claim_node,
            profile_selections,
            run_limits,
            declared_domains,
            backend,
            family_payload,
            zone_certificate: None,
        }
    }

    /// Attach FR-712's replayed timed-zone certificate.
    #[must_use]
    pub fn with_zone_certificate(
        mut self,
        certificate: crate::ZoneCertificate<ItemObligation<()>>,
    ) -> Self {
        self.zone_certificate = Some(Box::new(certificate));
        self
    }

    /// The claim triple of the obligation identity: the checked claim node,
    /// no model, and the ordinal. It names no subject, so two envelopes with
    /// one triple are one obligation only where their
    /// [`Self::subject_obligation`] parts are equal too.
    pub fn claim_triple(&self) -> ObligationIdentity {
        self.obligation_identity.clone()
    }

    /// The subject part of the obligation identity: the model subject, the
    /// claim's authored occurrence and the item's reductions.
    pub fn subject_obligation(&self) -> &ItemObligation<SubjectIdentity> {
        &self.subject_obligation
    }

    /// The claim's checked occurrence key.
    pub fn occurrence_key(&self) -> &filament_semantic_value::provenance::OccurrenceKey {
        &self.occurrence_key
    }

    /// The checked package node that owns the claim.
    pub fn claim_node(&self) -> &NodeKey {
        &self.claim_node
    }

    /// The semantic profile selections of the proving run.
    pub fn profile_selections(&self) -> &[ProfileSelection] {
        &self.profile_selections
    }

    /// The accounting limits of the proving run.
    pub fn run_limits(&self) -> ScalarLimits {
        self.run_limits
    }

    /// The finite domains the proving run declared.
    pub fn declared_domains(&self) -> &[DeclaredDomain] {
        &self.declared_domains
    }

    /// The backend identity of the proving run.
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }

    /// The evidence: the RFC 8785 bytes of its FSpec FR-393 `graph-evidence`
    /// document, which replay reads and checks.
    pub fn family_payload(&self) -> &[u8] {
        &self.family_payload
    }

    /// The timed-zone certificate, when this is a timed state-graph item.
    pub fn zone_certificate(&self) -> Option<&crate::ZoneCertificate<ItemObligation<()>>> {
        self.zone_certificate.as_deref()
    }

    pub(crate) fn measured_bytes(&self) -> usize {
        std::mem::size_of_val(self)
            .saturating_add(self.occurrence_key.to_string().len())
            .saturating_add(
                self.profile_selections
                    .iter()
                    .map(|selection| selection.profile().len() + selection.value().len())
                    .sum::<usize>(),
            )
            .saturating_add(self.backend.as_str().len())
            .saturating_add(self.family_payload.len())
            .saturating_add(self.zone_certificate.as_ref().map_or(0, |certificate| {
                certificate.nodes.len() * std::mem::size_of::<crate::CertNode>()
                    + certificate.edges.len() * std::mem::size_of::<crate::CertEdge>()
            }))
    }
}

/// Why a node was not fully expanded (ADR-022 GM-6): its outgoing edges are
/// not known.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum OpenCause {
    /// The node is at the search horizon and has a successor the run did not
    /// follow.
    MaxDepth,
    /// The selected state constraint is false at the node, so it is not
    /// expanded (FR-158).
    ConstraintBoundary,
    /// The node's expansion evaluated a contract conjunction undecided; or
    /// the selected state constraint is undefined at the node; or a refused
    /// `terminal when` leaves the node, which has no successor, undecided;
    /// or, in one instance's outcome only, a predicate of that instance read
    /// refused at the node.
    UndecidedSuccessor,
    /// The node was discovered and not expanded when a limit or a
    /// cancellation stopped the run.
    NotExpanded,
}

/// How an exploration ended (FR-167).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RunEnd {
    /// The frontier emptied.
    Completed,
    /// A limit or a cancellation stopped the run.
    Stopped {
        /// `ResourceExhausted` for a limit, `Cancelled` for a cancellation.
        cause: IncompleteCause,
        /// The limit reached; `None` for a cancellation or a stop no named
        /// limit caused.
        limit: Option<ReachedLimit>,
    },
}

/// FSpec FR-391's `where` and `cause` of an undefined evaluation of a claim
/// predicate or of one of the subject's expressions (ADR-022 GV-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphUndefined {
    /// The claim predicate that has no value; absent for an undefined
    /// transition guard, terminal predicate, or state constraint (FR-170).
    pub predicate: Option<PredicateRole>,
    /// The transition whose guard has no value, when this names a guard.
    pub transition: Option<filament_semantic_value::model_transition::ModelTransition>,
    /// The `filament.simulation.state-key/v1` state key of the node.
    pub state_key: StateKey,
    /// The expression with no value, when the evaluator located it.
    pub locus: Option<Location>,
    /// The catalogued reason.
    pub cause: UndefinedCause,
}

impl GraphUndefined {
    /// Whether `found` is this evaluation's cause. FSpec FR-391 writes a cause
    /// as its catalogued reason only, so two causes agree when their reasons
    /// do; a family record's `fields` are not on the wire.
    #[must_use]
    pub fn has_cause(&self, found: &UndefinedCause) -> bool {
        crate::outcome::undefined_reason(&self.cause) == crate::outcome::undefined_reason(found)
    }
}

/// FR-168's decision for one state-graph item instance, or its item-level
/// `NoInstance` marker when FR-125 derives no instances.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StateGraphOutcome {
    /// A witness for every initial state, in initial-state order, on a run
    /// that completed with no open node.
    Witnessed {
        /// One witness per initial state.
        paths: Vec<GraphWitness>,
        /// The run's certificate that every initial state reaches a target
        /// (FR-169, ADR-022 GC-1).
        certificate: StateGraphCertificate,
    },
    /// A witness for every initial state on a run that a limit stopped or
    /// that ended with open nodes: a reachable undefined evaluation of the
    /// target is not ruled out.
    WitnessedUnchecked {
        /// One witness per initial state.
        paths: Vec<GraphWitness>,
        /// How the run ended.
        end: RunEnd,
        /// The causes of the run's open nodes.
        open: BTreeSet<OpenCause>,
    },
    /// A path to a trap node: a closed node whose forward closure is closed
    /// and holds no target node.
    Trapped {
        /// The canonical path to the trap.
        stem: ModelPath,
    },
    /// Two distinct step sequences from one node where `from` holds, each
    /// ending at its first `to` node.
    PathPair {
        /// The canonical path to the node.
        stem: ModelPath,
        /// The shortest path from it, ties broken by canonical edge order.
        first: Vec<ModelStep>,
        /// The least path that first deviates from `first`.
        second: Vec<ModelStep>,
    },
    /// The claim holds over every reachable node: the run completed with no
    /// open node, unreduced.
    Holds {
        /// The run's certificate of the claim (FR-169, ADR-022 GC-1).
        certificate: StateGraphCertificate,
    },
    /// The state-graph claim held over a reduced graph. No core certificate
    /// covers that quotient, so settlement retains the reductions and marks
    /// the proof uncertified (FR-169, ADR-021 RV-1). A reduced `Possible`
    /// result also carries one concrete witness per initial state.
    HoldsReduced {
        /// The applied reductions, in symmetry then partial-order order.
        reductions: Vec<AppliedReduction>,
        /// Concrete witnesses for a reduced `Possible` proof, one per
        /// initial state. `None` for `AlwaysPossible`.
        witnesses: Option<Vec<GraphWitness>>,
    },
    /// The fingerprinted exploration completed without a decisive witness;
    /// collisions make its clean closure insufficient for a proof.
    FingerprintComplete {
        /// The selected fingerprint width, in bits.
        fingerprint_bits: u8,
        /// The exact run seed used by HMAC-SHA-256.
        fingerprint_seed: [u8; 32],
        /// Every canonical-key input occurrence, including repeats.
        fingerprint_key_inputs: u64,
    },
    /// A selected reduction's preservation table rejects this form before
    /// expansion (FR-169, ADR-021 RV-2).
    ReductionNotPreserving {
        /// The first selected reduction that the form does not preserve.
        reduction: ReductionKind,
        /// The claim form.
        form: StateGraphPropertyForm,
    },
    /// No decisive evidence.
    NoDecision {
        /// How the run ended.
        end: RunEnd,
        /// The causes of the run's open nodes.
        open: BTreeSet<OpenCause>,
    },
    /// A predicate of the claim, or a guard, the `terminal when` predicate
    /// or a state constraint of the subject, has no value at an explored node
    /// (FR-168).
    Undefined {
        /// The canonical path to the first such node in discovery order.
        stem: ModelPath,
        /// Where and why.
        undefined: GraphUndefined,
    },
    /// The subject has no initial state.
    NoInitialState,
    /// FR-125 produced no instances for the item. This is an item-level
    /// settlement marker, not a decision for a state-graph instance.
    NoInstance,
}

/// The result for one state-graph item instance, or the item-level
/// `NoInstance` marker when the item has no instances.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphInstanceOutcome {
    /// The object the instance binds the claim's `over` parameter to; `None`
    /// for a claim with no `over`.
    pub over: Option<ObjectReference>,
    /// The decision.
    pub outcome: StateGraphOutcome,
    /// Phase 0's witness per initial state, in initial-state order, or none
    /// where no walk reached the target (FR-166 Outputs); empty when phase 0
    /// drew no walk for the instance.
    pub sampled: Vec<Option<GraphWitness>>,
    /// The phase 0 walks of a `possible` instance that `max_walk_steps`
    /// stopped before they visited a target state (FR-166); 0 for every
    /// other form.
    pub walks_stopped: u64,
    /// The boundary states of the selected state constraint the exploration
    /// stored (FR-158); 0 with no constraint, or with no exploration.
    pub boundary_states: u64,
}
