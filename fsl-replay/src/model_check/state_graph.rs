// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-166 and FR-168 Outputs (ADR-022 GV-1 to GV-7, GX-1): what EN-1
//! decides for one state-graph item instance, and the evidence it carries.
//!
//! The engine is `fsl-analyze`'s; the core owns this vocabulary because the
//! settlement map and the replay of the evidence read it (ADR-029 CB-2).

use ix_trace_rs::implements;
use std::collections::BTreeSet;
use std::sync::Arc;

use crate::identity::{DeclaredDomain, ProfileSelection};
use filament_checked::model::state_graph::PredicateRole;
use filament_checked::model::state_graph::{StateGraphForm, StateGraphFormView};
use filament_exact::{NodeKey, ObjectReference, ScalarLimits};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_eval::simulation::SampleProvenance;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::BackendId;
use fsl_foundation::ReductionKind;
use fsl_package_base::ObligationIdentity;
use fsl_route::deadlock::ItemObligation;
use serde::{Deserialize, Serialize, Serializer};

use crate::model_check::counterexample::ModelStep;
use crate::model_check::limits::ReachedLimit;
use crate::model_check::subject_identity::SubjectIdentity;
use crate::proof_result::state_graph_certificate::StateGraphCertificate;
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
        match form.view() {
            StateGraphFormView::Possible { .. } => Self::Possible,
            StateGraphFormView::AlwaysPossible { .. } => Self::AlwaysPossible,
            StateGraphFormView::UniquePath { .. } => Self::UniquePath,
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

/// FR-712's timed-zone certificate as [`GraphEvidenceEnvelope`] retains it.
/// The certificate checker, which owns the certificate type, implements this.
pub(crate) trait RetainedZoneCertificate: std::fmt::Debug + Send + Sync {
    /// The bytes of the certificate's nodes and edges.
    fn retained_bytes(&self) -> usize;
    /// The certificate itself, for its owner to recover.
    fn as_any(&self) -> &dyn std::any::Any;
    /// Whether `other` is a certificate equal to this one.
    fn equals_retained(&self, other: &dyn std::any::Any) -> bool;
    /// A copy of the certificate.
    fn clone_retained(&self) -> Box<dyn RetainedZoneCertificate>;
}

/// The envelope's one slot for a retained certificate.
struct ZoneSlot(Box<dyn RetainedZoneCertificate>);

impl Clone for ZoneSlot {
    fn clone(&self) -> Self {
        Self(self.0.clone_retained())
    }
}

impl PartialEq for ZoneSlot {
    fn eq(&self, other: &Self) -> bool {
        self.0.equals_retained(other.0.as_any())
    }
}

impl Eq for ZoneSlot {}

impl std::fmt::Debug for ZoneSlot {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.0, formatter)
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
    zone_certificate: Option<Box<ZoneSlot>>,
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

    pub(crate) fn retain_certificate(&mut self, certificate: Box<dyn RetainedZoneCertificate>) {
        self.zone_certificate = Some(Box::new(ZoneSlot(certificate)));
    }

    pub(crate) fn retained_certificate(&self) -> Option<&dyn RetainedZoneCertificate> {
        self.zone_certificate.as_deref().map(|slot| &*slot.0)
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
            .saturating_add(
                self.retained_certificate()
                    .map_or(0, RetainedZoneCertificate::retained_bytes),
            )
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
#[derive(Debug)]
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
    /// The same original stop retained by sibling instances and terminal rows.
    StoppedShared {
        /// The original cause in request-admitted storage.
        cause: Arc<IncompleteCause>,
        /// The limit reached, if the stop names one.
        limit: Option<ReachedLimit>,
    },
}

impl RunEnd {
    /// Admit one original stop for sharing, retaining an already shared handle
    /// without allocating or charging the request again. Completed ends stay inline.
    ///
    /// # Errors
    /// Returns the untouched native end and the actual admission failure.
    #[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial returns the original native end without allocation"
    )]
    pub fn try_into_shared(
        self,
        output: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        let Self::Stopped { cause, limit } = self else {
            return Ok(self);
        };
        let bytes = Self::shared_stop_bytes();
        if let Err(failure) = output.admit_output_materialization(bytes) {
            return Err((Self::Stopped { cause, limit }, failure));
        }
        Ok(Self::StoppedShared {
            cause: Arc::new(cause),
            limit,
        })
    }

    #[implements("FSpec-FR-331-AC-87")]
    fn shared_stop_bytes() -> usize {
        std::alloc::Layout::new::<(
            std::sync::atomic::AtomicUsize,
            std::sync::atomic::AtomicUsize,
        )>()
        .extend(std::alloc::Layout::new::<IncompleteCause>())
        .expect("Arc header and native incomplete cause fit address space")
        .0
        .pad_to_align()
        .size()
    }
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
#[derive(Debug)]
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
#[derive(Debug)]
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

impl StateGraphInstanceOutcome {
    /// Normalize the one run end before evidence and settlement share it.
    #[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Return the original evidence instance without allocating on denial"
    )]
    pub(super) fn try_into_shared_end(
        self,
        output: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        let Self {
            over,
            outcome,
            sampled,
            walks_stopped,
            boundary_states,
        } = self;
        let (outcome, failure) = match outcome {
            StateGraphOutcome::WitnessedUnchecked { paths, end, open } => {
                let (end, failure) = match end.try_into_shared(output) {
                    Ok(end) => (end, None),
                    Err((end, failure)) => (end, Some(failure)),
                };
                (
                    StateGraphOutcome::WitnessedUnchecked { paths, end, open },
                    failure,
                )
            }
            StateGraphOutcome::NoDecision { end, open } => {
                let (end, failure) = match end.try_into_shared(output) {
                    Ok(end) => (end, None),
                    Err((end, failure)) => (end, Some(failure)),
                };
                (StateGraphOutcome::NoDecision { end, open }, failure)
            }
            outcome => (outcome, None),
        };
        let instance = Self {
            over,
            outcome,
            sampled,
            walks_stopped,
            boundary_states,
        };
        match failure {
            Some(failure) => Err((instance, failure)),
            None => Ok(instance),
        }
    }
}

#[cfg(test)]
mod shared_run_end_tests {
    use super::*;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use ix_trace_rs::trace;

    fn family_cause() -> Box<SemanticIncomplete> {
        Box::new(SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        })
    }

    #[test]
    #[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    fn shared_run_end_preserves_native_cause_identity_and_cumulative_admission() {
        let bytes = u64::try_from(RunEnd::shared_stop_bytes()).unwrap();
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: bytes,
        });
        let cause = family_cause();
        let original = std::ptr::from_ref(cause.as_ref());
        let end = RunEnd::Stopped {
            cause: IncompleteCause::FamilySemanticIncomplete(cause),
            limit: None,
        }
        .try_into_shared(&mut output)
        .unwrap();
        let RunEnd::StoppedShared {
            cause: held,
            limit: None,
        } = &end
        else {
            panic!("the native stop must be admitted once")
        };
        let held = Arc::clone(held);
        let IncompleteCause::FamilySemanticIncomplete(cause) = held.as_ref() else {
            panic!("the family source remains native")
        };
        assert!(std::ptr::eq(cause.as_ref(), original));
        assert_eq!(output.output_bytes(), bytes);

        let end = end.try_into_shared(&mut output).unwrap();
        let RunEnd::StoppedShared { cause, limit: None } = end else {
            panic!("the shared stop must stay shared")
        };
        assert!(Arc::ptr_eq(&held, &cause));
        assert_eq!(output.output_bytes(), bytes);

        let original = family_cause();
        let original_pointer = std::ptr::from_ref(original.as_ref());
        let (returned, failure) = RunEnd::Stopped {
            cause: IncompleteCause::FamilySemanticIncomplete(original),
            limit: None,
        }
        .try_into_shared(&mut output)
        .unwrap_err();
        let RunEnd::Stopped {
            cause: IncompleteCause::FamilySemanticIncomplete(cause),
            limit: None,
        } = returned
        else {
            panic!("denial returns the original unshared native end")
        };
        assert!(std::ptr::eq(cause.as_ref(), original_pointer));
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: bytes,
                consumed: bytes,
                requested: bytes,
            }
        );
        assert_eq!(output.output_bytes(), bytes);
        assert!(matches!(
            RunEnd::Completed.try_into_shared(&mut output),
            Ok(RunEnd::Completed)
        ));
    }

    #[test]
    #[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    fn instance_normalization_denial_returns_original_native_evidence() {
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let original = family_cause();
        let original_pointer = std::ptr::from_ref(original.as_ref());
        let sampled = vec![None];
        let sampled_pointer = sampled.as_ptr();
        let instance = StateGraphInstanceOutcome {
            over: None,
            outcome: StateGraphOutcome::WitnessedUnchecked {
                paths: Vec::new(),
                end: RunEnd::Stopped {
                    cause: IncompleteCause::FamilySemanticIncomplete(original),
                    limit: None,
                },
                open: BTreeSet::from([OpenCause::NotExpanded]),
            },
            sampled,
            walks_stopped: 7,
            boundary_states: 9,
        };
        let (instance, failure) = instance.try_into_shared_end(&mut output).unwrap_err();
        assert!(
            matches!(failure, OutputAdmissionFailure::OutputBytes { limit: 0, consumed: 0, requested } if requested == u64::try_from(RunEnd::shared_stop_bytes()).unwrap())
        );
        assert!(instance.over.is_none());
        assert_eq!(instance.sampled.as_ptr(), sampled_pointer);
        assert_eq!(instance.sampled.len(), 1);
        assert_eq!(instance.walks_stopped, 7);
        assert_eq!(instance.boundary_states, 9);
        let StateGraphOutcome::WitnessedUnchecked {
            paths,
            end:
                RunEnd::Stopped {
                    cause: IncompleteCause::FamilySemanticIncomplete(cause),
                    limit: None,
                },
            open,
        } = instance.outcome
        else {
            panic!("the original unchecked evidence survives normalization denial")
        };
        assert!(paths.is_empty());
        assert_eq!(open, BTreeSet::from([OpenCause::NotExpanded]));
        assert!(std::ptr::eq(cause.as_ref(), original_pointer));
    }

    #[test]
    #[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    fn named_limit_sharing_preserves_the_original_resource_cause() {
        let limit = ReachedLimit {
            limit: crate::ModelCheckLimit::MaxStates,
            value: 3,
        };
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::try_from(RunEnd::shared_stop_bytes()).unwrap(),
        });
        let end = RunEnd::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(limit),
        }
        .try_into_shared(&mut output)
        .unwrap();
        let RunEnd::StoppedShared {
            cause,
            limit: Some(held),
        } = end
        else {
            panic!("an admitted limit stop must stay named")
        };
        assert_eq!(held, limit);
        assert!(matches!(cause.as_ref(), IncompleteCause::ResourceExhausted));
        let (end, _) = RunEnd::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(limit),
        }
        .try_into_shared(&mut output)
        .unwrap_err();
        assert!(
            matches!(end, RunEnd::Stopped { cause: IncompleteCause::ResourceExhausted, limit: Some(held) } if held == limit)
        );
    }
}
