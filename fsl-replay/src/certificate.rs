// SPDX-License-Identifier: AGPL-3.0-or-later
//! The in-core certificate checkers' own arithmetic (ADR-029 CB-2).
//!
//! [`zone`] holds the zone certificate checker's difference-bound matrices
//! (ADR-026 CF-3, CF-6; FR-245): separate code from the zone engine's DBM in
//! `fsl-analyze`, so a fault in one cannot hide a fault in the other.
//! [`zone_certificate`] holds FR-244's zone certificate and FR-245's check
//! of it.
//! [`closure`] holds FR-338's closure certificate and its checker (ADR-018
//! PC-3); [`scc`] holds FR-339's component certificate witnesses and the
//! partition check of them (ADR-018 PC-4); [`simulation`] holds FR-149's
//! simulation certificate of a refinement and its checker. FR-338 and FR-314's rejection vocabulary retains the failing rule
//! and product-state, query or proof-step locus independently of any checker
//! implementation.

pub use filament_contract_model::CertificateMember;
pub(crate) mod plan;
pub(crate) mod fairness;
pub(crate) mod protocol_fairness;
pub(crate) mod resources;
pub(crate) mod settlement;
use ix_trace_rs::implements;
use serde::{ser::SerializeStruct, Serialize, Serializer};

use fsl_eval::simulation::StateKey;

use crate::certificate::closure::ProductStateRef;
use crate::certificate::simulation::FailedStep;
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

/// FR-338 and FR-314's finite certificate rejection rule vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CertificateRule {
    /// A hyper product member has an undefined letter or match.
    UndefinedMember,
    /// A hyper product member violates the checked form.
    ViolatingMember,
    /// A probability value fails its recomputed Bellman condition (FR-201).
    InequalityFails,
    /// The probability at the initial state misses the claim bound (FR-201).
    ThresholdMissed,
    /// An initial product state is missing.
    InitialMissing,
    /// A reached successor is missing.
    SuccessorMissing,
    /// A reached state is bad for the checked item.
    BadState,
    /// The components do not partition the reached closure.
    NotPartition,
    /// An edge goes to an earlier component.
    BackwardEdge,
    /// A component witness does not hold.
    WitnessFails,
    /// A carried query differs from the core's expected query.
    QueryMismatch,
    /// The certificate shape differs from the proof basis.
    ShapeMismatch,
    /// A checked proof step does not follow from its premises.
    ProofStepInvalid,
    /// The proof does not conclude a refutation.
    NotRefutation,
    /// A certificate's entries are unsorted, duplicated, out of range or of
    /// the wrong domain (FR-163, FR-169), found before any recomputation.
    Malformed,
    /// A claim predicate is undefined or refused at a closure state
    /// (FR-169).
    PredicateUndefined,
    /// A state that needs a rank has none (FR-169).
    RankMissing,
    /// A rank is not the distance it claims (FR-169).
    RankBroken,
    /// An edge of `H` does not go to a node earlier in the order (FR-169).
    OrderBroken,
    /// A node's path count is not the one its successors give (FR-169).
    CountBroken,
    /// A concrete initial state does not pass `check_initial` with the
    /// position the simulation certificate lists for it (FR-149).
    InitialMismatch,
    /// A position's recomputed concrete successors are not the listed
    /// edges' transitions, in canonical order (FR-149).
    SuccessorsDiffer,
    /// `check_step` does not pass a listed edge (FR-149).
    StepFails,
    /// A passing edge's post position or `Taken` differs from the listed
    /// edge's (FR-149).
    PostDiffers,
    /// A liveness certificate's non-Zeno premise is absent, unexpected or
    /// differs from the checker's recomputation (FR-245).
    NonZenoMismatch,
    /// A task-product certificate node the checker's recomputation does not
    /// reach from `initials` (FSpec FR-418).
    UnreachedNode,
    /// A task-product certificate edge the checker's recomputation does not
    /// produce (FSpec FR-418).
    ExtraEdge,
    /// A rule of a hybrid solver's certificate (FSpec FR-652 "Rule
    /// names"), written with that spelling.
    #[serde(untagged)]
    Hybrid(crate::hybrid_replay::HybridCertificateRule),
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
    HyperTransitionTuple(product::HyperTransitionTuple),
    /// The complete probabilistic product identity at which a rule failed
    /// (FR-201), transported as base64url canonical octets.
    ProbabilityProductState(crate::ProbabilityProductKey),
    /// A conditional probability certificate's complete key and failing part.
    ProbabilityProductPart {
        /// Complete probabilistic product identity.
        key: crate::ProbabilityProductKey,
        /// Independently checked conditional component.
        part: crate::ProbabilityCertificatePart,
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
                let mut written = crate::model_check::outcome::product_key_wire(state)
                    .map_err(serde::ser::Error::custom)?;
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

mod alethe;
pub(crate) mod automaton;
mod check;
pub(crate) mod closed_form;
pub(crate) mod closure;
pub(crate) mod hyper_match;
pub(crate) mod product;
mod recording;
pub(crate) mod scc;
pub(crate) mod simulation;
pub(crate) mod smt;
pub(crate) mod state_graph;
pub(crate) mod subject;
pub(crate) mod task_product;
pub(crate) mod zone;
pub(crate) mod zone_certificate;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certificate::closure::ProductStateRef;
    use crate::certificate::simulation::UndeterminedStep;
    use crate::hybrid_replay::HybridCertificateRule as Hybrid;
    use crate::refinement::Undetermined;
    use fsl_eval::automaton::AutomatonStateKey;
    use ix_trace_rs::trace;

    /// Every rule FSL can write, with a compile-time guard that a new
    /// variant is added here and so to the table below.
    fn every_rule() -> Vec<CertificateRule> {
        use CertificateRule as R;
        let rules = vec![
            R::UndefinedMember,
            R::ViolatingMember,
            R::InequalityFails,
            R::ThresholdMissed,
            R::InitialMissing,
            R::SuccessorMissing,
            R::BadState,
            R::NotPartition,
            R::BackwardEdge,
            R::WitnessFails,
            R::QueryMismatch,
            R::ShapeMismatch,
            R::ProofStepInvalid,
            R::NotRefutation,
            R::Malformed,
            R::PredicateUndefined,
            R::RankMissing,
            R::RankBroken,
            R::OrderBroken,
            R::CountBroken,
            R::InitialMismatch,
            R::SuccessorsDiffer,
            R::StepFails,
            R::PostDiffers,
            R::NonZenoMismatch,
            R::UnreachedNode,
            R::ExtraEdge,
            R::Hybrid(Hybrid::BoxShape),
            R::Hybrid(Hybrid::A),
            R::Hybrid(Hybrid::B),
            R::Hybrid(Hybrid::C),
            R::Hybrid(Hybrid::D),
            R::Hybrid(Hybrid::Initial),
            R::Hybrid(Hybrid::Picard),
            R::Hybrid(Hybrid::Successor),
            R::Hybrid(Hybrid::Jump),
            R::Hybrid(Hybrid::Coverage),
            R::Hybrid(Hybrid::Claim),
            R::Hybrid(Hybrid::WitnessStart),
            R::Hybrid(Hybrid::WitnessPicard),
            R::Hybrid(Hybrid::WitnessUnique),
            R::Hybrid(Hybrid::WitnessGuard),
            R::Hybrid(Hybrid::WitnessViolation),
            R::Hybrid(Hybrid::WorkLimit),
        ];
        for rule in &rules {
            match rule {
                R::UndefinedMember
                | R::ViolatingMember
                | R::InequalityFails
                | R::ThresholdMissed
                | R::InitialMissing
                | R::SuccessorMissing
                | R::BadState
                | R::NotPartition
                | R::BackwardEdge
                | R::WitnessFails
                | R::QueryMismatch
                | R::ShapeMismatch
                | R::ProofStepInvalid
                | R::NotRefutation
                | R::Malformed
                | R::PredicateUndefined
                | R::RankMissing
                | R::RankBroken
                | R::OrderBroken
                | R::CountBroken
                | R::InitialMismatch
                | R::SuccessorsDiffer
                | R::StepFails
                | R::PostDiffers
                | R::NonZenoMismatch
                | R::UnreachedNode
                | R::ExtraEdge => {}
                R::Hybrid(rule) => match rule {
                    Hybrid::BoxShape
                    | Hybrid::A
                    | Hybrid::B
                    | Hybrid::C
                    | Hybrid::D
                    | Hybrid::Initial
                    | Hybrid::Picard
                    | Hybrid::Successor
                    | Hybrid::Jump
                    | Hybrid::Coverage
                    | Hybrid::Claim
                    | Hybrid::WitnessStart
                    | Hybrid::WitnessPicard
                    | Hybrid::WitnessUnique
                    | Hybrid::WitnessGuard
                    | Hybrid::WitnessViolation
                    | Hybrid::WorkLimit => {}
                },
            }
        }
        rules
    }

    fn spelling(rule: &CertificateRule) -> String {
        serde_json::to_value(rule)
            .expect("a rule serializes")
            .as_str()
            .expect("a rule is a string")
            .to_owned()
    }

    /// Asserts that exactly the rules named in `listed` (by wire spelling)
    /// are listed at `locus`: the independent per-locus inventory of FSpec
    /// FR-331's Certification table.
    fn assert_listed(locus: &CertificateLocus, listed: &[&str]) {
        for rule in every_rule() {
            let name = spelling(&rule);
            assert_eq!(
                rule.listed_at(locus),
                listed.contains(&name.as_str()),
                "{name} at {locus:?}"
            );
        }
    }

    fn key(bytes: &[u8]) -> StateKey {
        StateKey::from_canonical_bytes(bytes.to_vec())
    }

    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn each_rule_is_listed_exactly_at_the_loci_the_catalog_gives_it() {
        let query = [
            "query-mismatch",
            "shape-mismatch",
            "malformed",
            "not-refutation",
        ];
        for part in [
            QueryPart::Unrolling,
            QueryPart::Base,
            QueryPart::Step { row: None },
            QueryPart::Step { row: Some(3) },
        ] {
            assert_listed(&CertificateLocus::Query { part }, &query);
            assert_listed(
                &CertificateLocus::ProofStep { part, index: 41 },
                &["proof-step-invalid", "not-refutation"],
            );
        }
        assert_listed(
            &CertificateLocus::ProductState(ProductStateRef {
                model_state: key(b"m"),
                automaton_state: AutomatonStateKey::imported(b"a".to_vec()),
            }),
            &[
                "initial-missing",
                "successor-missing",
                "bad-state",
                "not-partition",
                "backward-edge",
                "witness-fails",
                "shape-mismatch",
            ],
        );
        let hyper = [
            "initial-missing",
            "successor-missing",
            "not-partition",
            "backward-edge",
            "witness-fails",
            "malformed",
            "undefined-member",
            "violating-member",
        ];
        assert_listed(&CertificateLocus::HyperProductState(key(b"h")), &hyper);
        assert_listed(&CertificateLocus::HyperState(key(b"h")), &hyper);
        let state = [
            "initial-missing",
            "successor-missing",
            "bad-state",
            "predicate-undefined",
            "rank-missing",
            "rank-broken",
            "order-broken",
            "count-broken",
            "malformed",
        ];
        assert_listed(&CertificateLocus::ModelState(key(b"s")), &state);
        assert_listed(&CertificateLocus::ModelKey(key(b"s")), &state);
        assert_listed(&CertificateLocus::Entry { index: 9 }, &["malformed"]);
        assert_listed(
            &CertificateLocus::ProbabilityProductState(
                crate::ProbabilityProductKey::from_canonical_bytes(b"p".to_vec()),
            ),
            &[
                "inequality-fails",
                "rank-missing",
                "rank-broken",
                "threshold-missed",
            ],
        );
        for part in [
            crate::ProbabilityCertificatePart::Numerator,
            crate::ProbabilityCertificatePart::Denominator,
            crate::ProbabilityCertificatePart::Post,
            crate::ProbabilityCertificatePart::Reset,
        ] {
            assert_listed(
                &CertificateLocus::ProbabilityProductPart {
                    key: crate::ProbabilityProductKey::from_canonical_bytes(b"p".to_vec()),
                    part,
                },
                &[
                    "inequality-fails",
                    "rank-missing",
                    "rank-broken",
                    "threshold-missed",
                ],
            );
        }
        assert_listed(
            &CertificateLocus::HyperTransitionTuple(product::HyperTransitionTuple {
                transitions: Vec::new(),
            }),
            &["undefined-member", "violating-member"],
        );
        assert_listed(
            &CertificateLocus::CertificateMember(CertificateMember::Refinement),
            &["malformed"],
        );
        assert_listed(
            &CertificateLocus::NonZenoMember,
            &["malformed", "non-zeno-mismatch"],
        );
        assert_listed(
            &CertificateLocus::ZoneNode { node: 0 },
            &[
                "successor-missing",
                "bad-state",
                "witness-fails",
                "initial-mismatch",
                "unreached-node",
            ],
        );
        assert_listed(
            &CertificateLocus::ZoneEdge {
                edge: 0,
                verdict: None,
            },
            &["backward-edge", "post-differs", "extra-edge"],
        );
        assert_listed(
            &CertificateLocus::ZoneComponent { component: 0 },
            &["witness-fails"],
        );
        assert_listed(
            &CertificateLocus::CertificatePointer("/certificate/boxes/Moving".to_owned()),
            &[
                "box-shape",
                "a",
                "b",
                "c",
                "d",
                "initial",
                "picard",
                "successor",
                "jump",
                "coverage",
                "claim",
            ],
        );
    }

    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn a_hybrid_pointer_is_listed_only_under_the_certificate_root() {
        let rule = CertificateRule::Hybrid(Hybrid::Claim);
        for pointer in ["/certificate", "/certificate/flowpipe/0"] {
            assert!(rule.listed_at(&CertificateLocus::CertificatePointer(pointer.to_owned())));
        }
        for pointer in [
            "",
            "/",
            "/certificates",
            "/other/certificate",
            "certificate",
        ] {
            assert!(!rule.listed_at(&CertificateLocus::CertificatePointer(pointer.to_owned())));
        }
    }

    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn a_step_form_locus_must_agree_with_its_rule_on_edge_and_verdict() {
        let verdict = || {
            Some(Box::new(FailedStep::Undetermined(UndeterminedStep::new(
                Undetermined::UndecidedSuccessor,
            ))))
        };
        let step = |edge, verdict| CertificateLocus::SimulationStep {
            position: 0,
            edge,
            verdict,
        };
        for rule in [
            CertificateRule::InitialMismatch,
            CertificateRule::SuccessorsDiffer,
            CertificateRule::BadState,
            CertificateRule::Malformed,
        ] {
            assert!(rule.listed_at(&step(None, None)));
            assert!(!rule.listed_at(&step(Some(1), None)));
            assert!(!rule.listed_at(&step(None, verdict())));
        }
        assert!(CertificateRule::PostDiffers.listed_at(&step(Some(1), None)));
        assert!(!CertificateRule::PostDiffers.listed_at(&step(None, None)));
        assert!(!CertificateRule::PostDiffers.listed_at(&step(Some(1), verdict())));
        assert!(CertificateRule::StepFails.listed_at(&step(Some(1), verdict())));
        assert!(!CertificateRule::StepFails.listed_at(&step(Some(1), None)));
        assert!(!CertificateRule::StepFails.listed_at(&step(None, verdict())));
        for rule in every_rule() {
            if !matches!(
                rule,
                CertificateRule::InitialMismatch
                    | CertificateRule::SuccessorsDiffer
                    | CertificateRule::BadState
                    | CertificateRule::Malformed
                    | CertificateRule::PostDiffers
                    | CertificateRule::StepFails
            ) {
                assert!(!rule.listed_at(&step(None, None)), "{rule:?}");
                assert!(!rule.listed_at(&step(Some(1), verdict())), "{rule:?}");
            }
        }
        let zone_step = CertificateLocus::ZoneEdge {
            edge: 2,
            verdict: verdict(),
        };
        for rule in every_rule() {
            assert_eq!(
                rule.listed_at(&zone_step),
                rule == CertificateRule::StepFails,
                "{rule:?}"
            );
        }
    }
}
