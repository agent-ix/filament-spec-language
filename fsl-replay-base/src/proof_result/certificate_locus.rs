// SPDX-License-Identifier: AGPL-3.0-or-later
//! Where a certificate rejection occurred, which an `inconclusive` cause
//! holds, and FSpec FR-331's table of the rules listed at each locus, which
//! the cause readers consult. The checkers that find a rejection are
//! `certificate` and `hybrid_replay`.

use filament_contract_model::CertificateMember;
use fsl_eval::simulation::StateKey;
use ix_trace_rs::implements;
use serde::{ser::SerializeStruct, Serialize, Serializer};

use crate::probability_certificate_data::ProbabilityCertificatePart;
use crate::model_check::outcome::{product_key_wire, HyperTransitionTuple};
use crate::product_action::ProbabilityProductKey;
use crate::proof_result::certificate_rule::CertificateRule;
use crate::proof_result::failed_step::FailedStep;
use crate::proof_result::proof_certificate::ProductStateRef;
use crate::shared_wire::{state_key_from_text, StateLocus};

/// FR-314's part of an SMT proof obligation.
///
/// It serializes with FSpec FR-331's query-part spelling: `unrolling`,
/// `base`, `step`, and `step/<r>` for a refinement certificate's step row
/// `r` (FR-338 "Locus spelling").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QueryPart {
    /// The bounded-complete unrolling query.
    Unrolling,
    /// The induction base query, or a refinement certificate's initial
    /// query.
    Base,
    /// The induction step query (`row: None`), or a refinement
    /// certificate's step query of the zero-based step row `row`.
    Step {
        /// The refinement step row, for a refinement certificate.
        row: Option<u64>,
    },
}

impl Serialize for QueryPart {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Unrolling => serializer.serialize_str("unrolling"),
            Self::Base => serializer.serialize_str("base"),
            Self::Step { row: None } => serializer.serialize_str("step"),
            Self::Step { row: Some(row) } => serializer.serialize_str(&format!("step/{row}")),
        }
    }
}

/// FR-338 and FR-314: where a certificate rejection occurred.
///
/// A product-state locus, a hyper product state locus and a hyper transition
/// tuple serialize in FSpec FR-331's forms, each model state key in them, and
/// a model state locus itself, as its State object `{key}`. Query loci
/// serialize with FSpec FR-331's query-part spelling. A proof-step
/// locus serializes as an object containing its part and its canonical decimal
/// `u64` index string. A zone node, edge or component locus writes its index
/// as an integer, FR-331's `Count`.
#[non_exhaustive]
#[derive(Debug)]
pub enum CertificateLocus {
    /// The complete canonical hyper product key, including its witness set.
    HyperProductState(StateKey),
    /// An HP-1 state member, with no temporal automaton or witness set.
    HyperState(StateKey),
    /// The complete labelled transition tuple of an HP-1 body evaluation.
    HyperTransitionTuple(HyperTransitionTuple),
    /// The complete probabilistic product identity at which a rule failed
    /// (FR-201), transported as base64url canonical octets.
    ProbabilityProductState(ProbabilityProductKey),
    /// A conditional probability certificate's complete key and failing part.
    ProbabilityProductPart {
        /// Complete probabilistic product identity.
        key: ProbabilityProductKey,
        /// Independently checked conditional component.
        part: ProbabilityCertificatePart,
    },
    /// The product state of a closure certificate at which a rule failed.
    ProductState(ProductStateRef),
    /// The query whose encoding or certificate shape failed.
    Query {
        /// The query's proof obligation part.
        part: QueryPart,
    },
    /// The model state of a state-graph certificate at which a rule failed
    /// (FR-169): its `filament.simulation.state-key/v1` state key.
    ModelState(StateKey),
    /// The full canonical model state key of an FR-169 certificate rejection.
    ModelKey(StateKey),
    /// A state-graph certificate entry whose closure index names no closure
    /// state (FR-169).
    Entry {
        /// The closure index the entry names.
        index: u64,
    },
    /// The position, and the edge out of it, of a simulation certificate at
    /// which a rule failed (FR-149).
    SimulationStep {
        /// The certificate position the rule concerns.
        position: u64,
        /// The index of the listed edge when the rule concerns one.
        edge: Option<u64>,
        /// What `check_step` returned, for `StepFails`.
        verdict: Option<Box<FailedStep>>,
    },
    /// The proof step whose derivation or conclusion failed.
    ProofStep {
        /// The query containing the proof step.
        part: QueryPart,
        /// The step's index in that query's proof.
        index: u64,
    },
    /// A malformed member of a certificate (FR-163, FR-245).
    CertificateMember(CertificateMember),
    /// The FR-418 `non_zeno` certificate member (not yet in the pinned
    /// contract-model member catalogue).
    NonZenoMember,
    /// A zone certificate node, by its position in `nodes` (FR-245).
    ZoneNode {
        /// The node's position.
        node: u64,
    },
    /// A zone certificate edge, by its position in `edges` (FR-245): FSpec
    /// FR-331's zone edge, or its zone edge step under `StepFails`.
    ZoneEdge {
        /// The edge's position.
        edge: u64,
        /// What `check_step` returned, for `StepFails`.
        verdict: Option<Box<FailedStep>>,
    },
    /// A zone certificate component, by its index (FR-245).
    ZoneComponent {
        /// The component's index.
        component: u64,
    },
    /// A hybrid certificate member, by its RFC 6901 pointer rooted at
    /// `/certificate` (FR-751), written as that string.
    CertificatePointer(String),
}

impl CertificateRule {
    /// Whether FSpec FR-331's Certification table lists this rule at `locus`.
    ///
    /// A rule the table does not list at the locus form is refused, and so is
    /// a locus whose members contradict the rule (a simulation step or zone
    /// edge step whose `edge` or `verdict` the rule does not take, a hybrid
    /// pointer outside `/certificate`). A rule this match does not name is
    /// not listed anywhere.
    #[must_use]
    #[implements("FR-338-AC-13")]
    pub fn listed_at(&self, locus: &CertificateLocus) -> bool {
        use CertificateRule as R;
        match locus {
            CertificateLocus::Query { .. } => matches!(
                self,
                R::QueryMismatch | R::ShapeMismatch | R::Malformed | R::NotRefutation
            ),
            CertificateLocus::ProofStep { .. } => {
                matches!(self, R::ProofStepInvalid | R::NotRefutation)
            }
            CertificateLocus::ProductState(_) => matches!(
                self,
                R::InitialMissing
                    | R::SuccessorMissing
                    | R::BadState
                    | R::NotPartition
                    | R::BackwardEdge
                    | R::WitnessFails
                    | R::ShapeMismatch
            ),
            CertificateLocus::HyperProductState(_) | CertificateLocus::HyperState(_) => matches!(
                self,
                R::InitialMissing
                    | R::SuccessorMissing
                    | R::NotPartition
                    | R::BackwardEdge
                    | R::WitnessFails
                    | R::Malformed
                    | R::UndefinedMember
                    | R::ViolatingMember
            ),
            CertificateLocus::HyperTransitionTuple(_) => {
                matches!(self, R::UndefinedMember | R::ViolatingMember)
            }
            CertificateLocus::ModelState(_) | CertificateLocus::ModelKey(_) => matches!(
                self,
                R::InitialMissing
                    | R::SuccessorMissing
                    | R::BadState
                    | R::PredicateUndefined
                    | R::RankMissing
                    | R::RankBroken
                    | R::OrderBroken
                    | R::CountBroken
                    | R::Malformed
            ),
            CertificateLocus::Entry { .. } => matches!(self, R::Malformed),
            CertificateLocus::ProbabilityProductState(_)
            | CertificateLocus::ProbabilityProductPart { .. } => matches!(
                self,
                R::InequalityFails | R::RankMissing | R::RankBroken | R::ThresholdMissed
            ),
            CertificateLocus::SimulationStep { edge, verdict, .. } => match self {
                R::InitialMismatch | R::SuccessorsDiffer | R::BadState | R::Malformed => {
                    edge.is_none() && verdict.is_none()
                }
                R::PostDiffers => edge.is_some() && verdict.is_none(),
                R::StepFails => edge.is_some() && verdict.is_some(),
                _ => false,
            },
            CertificateLocus::CertificateMember(_) => matches!(self, R::Malformed),
            CertificateLocus::NonZenoMember => {
                matches!(self, R::Malformed | R::NonZenoMismatch)
            }
            CertificateLocus::ZoneNode { .. } => matches!(
                self,
                R::SuccessorMissing
                    | R::BadState
                    | R::WitnessFails
                    | R::InitialMismatch
                    | R::UnreachedNode
            ),
            CertificateLocus::ZoneEdge { verdict, .. } => match self {
                R::BackwardEdge | R::PostDiffers | R::ExtraEdge => verdict.is_none(),
                R::StepFails => verdict.is_some(),
                _ => false,
            },
            CertificateLocus::ZoneComponent { .. } => matches!(self, R::WitnessFails),
            CertificateLocus::CertificatePointer(pointer) => {
                let rooted = pointer == "/certificate" || pointer.starts_with("/certificate/");
                rooted && matches!(self, R::Hybrid(rule) if rule.is_proof_rule())
            }
        }
    }
}

/// Writes each state key in `tuple`'s `states` as FSpec FR-331's State locus,
/// `{"key": <base64url key octets>}`.
fn write_state_loci(tuple: &mut serde_json::Value) {
    let states = tuple
        .get_mut("states")
        .and_then(serde_json::Value::as_array_mut);
    for state in states.into_iter().flatten() {
        if let Some(key) = state.as_str().and_then(state_key_from_text) {
            *state = serde_json::json!(StateLocus::from(key));
        }
    }
}

impl Serialize for CertificateLocus {
    #[implements("FR-169-AC-14", "FR-245-AC-7", "FR-338-AC-12")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::ProbabilityProductState(state) => {
                use base64::Engine as _;
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                let key = base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(state.as_bytes());
                object.serialize_field("product_key", &key)?;
                object.end()
            }
            Self::ProbabilityProductPart { key, part } => {
                use base64::Engine as _;
                let mut object = serializer.serialize_struct("CertificateLocus", 2)?;
                let key = base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(key.as_bytes());
                object.serialize_field("product_key", &key)?;
                object.serialize_field("part", part.as_str())?;
                object.end()
            }
            Self::ProductState(state) => {
                use base64::Engine as _;
                let engine = &base64::engine::general_purpose::URL_SAFE_NO_PAD;
                let mut object = serializer.serialize_struct("CertificateLocus", 2)?;
                let model_state = StateLocus::from(&state.model_state);
                object.serialize_field("model_state", &model_state)?;
                let automaton_state = engine.encode(state.automaton_state.as_bytes());
                object.serialize_field("automaton_state", &automaton_state)?;
                object.end()
            }
            Self::HyperProductState(state) => {
                let mut written = product_key_wire(state).map_err(serde::ser::Error::custom)?;
                write_state_loci(&mut written);
                let witnesses = written
                    .get_mut("witness_set")
                    .and_then(serde_json::Value::as_array_mut);
                witnesses.into_iter().flatten().for_each(write_state_loci);
                written.serialize(serializer)
            }
            Self::HyperState(state) => {
                let mut object = serializer.serialize_struct("HyperState", 1)?;
                object.serialize_field("states", &[StateLocus::from(state)])?;
                object.end()
            }
            Self::HyperTransitionTuple(tuple) => tuple.serialize(serializer),
            Self::ModelState(state) | Self::ModelKey(state) => {
                StateLocus::from(state).serialize(serializer)
            }
            Self::Entry { index } => {
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                let index = index.to_string();
                object.serialize_field("entry", &index)?;
                object.end()
            }
            Self::SimulationStep {
                position,
                edge,
                verdict,
            } => {
                let mut object = serializer.serialize_struct("CertificateLocus", 3)?;
                let position = position.to_string();
                object.serialize_field("position", &position)?;
                let edge = edge.map(|edge| edge.to_string());
                object.serialize_field("edge", &edge)?;
                object.serialize_field("verdict", &verdict.as_deref())?;
                object.end()
            }
            Self::Query { part } => part.serialize(serializer),
            Self::CertificatePointer(pointer) => serializer.serialize_str(pointer),
            Self::CertificateMember(member) => {
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                object.serialize_field("member", member.as_str())?;
                object.end()
            }
            Self::NonZenoMember => {
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                object.serialize_field("member", "non_zeno")?;
                object.end()
            }
            Self::ZoneNode { node } => {
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                object.serialize_field("node", node)?;
                object.end()
            }
            Self::ZoneEdge { edge, verdict } => {
                let fields = 1 + usize::from(verdict.is_some());
                let mut object = serializer.serialize_struct("CertificateLocus", fields)?;
                object.serialize_field("edge", edge)?;
                if let Some(verdict) = verdict {
                    object.serialize_field("verdict", verdict.as_ref())?;
                }
                object.end()
            }
            Self::ZoneComponent { component } => {
                let mut object = serializer.serialize_struct("CertificateLocus", 1)?;
                object.serialize_field("component", component)?;
                object.end()
            }
            Self::ProofStep { part, index } => {
                let mut object = serializer.serialize_struct("CertificateLocus", 2)?;
                object.serialize_field("part", part)?;
                let index = index.to_string();
                object.serialize_field("index", &index)?;
                object.end()
            }
        }
    }
}
