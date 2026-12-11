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
pub(crate) mod timed_explore;
pub(crate) mod fairness;
pub(crate) mod plan;
pub(crate) mod protocol_fairness;
pub(crate) mod resources;
pub(crate) mod settlement;
pub(crate) use crate::proof_result::certificate_locus::{CertificateLocus, QueryPart};
pub use crate::proof_result::certificate_rule::CertificateRule;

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
    use crate::certificate::simulation::{FailedStep, UndeterminedStep};
    use crate::hybrid_replay::HybridCertificateRule as Hybrid;
    use crate::refinement::Undetermined;
    use fsl_eval::automaton::AutomatonStateKey;
    use fsl_eval::simulation::StateKey;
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
