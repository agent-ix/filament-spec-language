// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own exact proof documents (FR-1051 P-3): the members it
//! derives for FR-201-AC-39's cyclic MDP, compared with the values written
//! from the spec and with the checker's own reading of the same document.
use crate::cyclic_mdp_certificate::world;
use crate::long_run_support::limits;
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{claim_identity, cyclic_mdp_proof_document, probability_proof_document};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{
    read_probability_proof_document, write_probability_proof_document, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck as Check, ExactProbabilityValue,
    ProbabilityCertificateRule as Rule, ProbabilityObjective, ProbabilityProductKey,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn produce(world: &crate::prob_world::World, name: &str) -> Vec<u8> {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    let analysis_request = world.request(name, fsl_replay::ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    records[0]
        .terminal()
        .and_then(|t| t.exact_certificate_document())
        .unwrap_or_else(|| panic!("expected proof: {records:#?}"))
        .to_vec()
}

/// The keys of FR-201-AC-39's live state `s`, its target and its
/// false-terminal `fail`, read from a settled document's rows by their
/// boundary values (1 at the target, 0 at `fail`).
fn states(
    bytes: &[u8],
) -> (
    ProbabilityProductKey,
    ProbabilityProductKey,
    ProbabilityProductKey,
) {
    let document = read_probability_proof_document(bytes, limits(), &Cancel::new()).unwrap();
    let rows = &document.document().values;
    assert_eq!(rows.len(), 3, "s, the target and fail");
    let find = |value: &Rational, equal: bool| {
        rows.iter()
            .find(|row| (row.value == *value) == equal)
            .map(|row| row.state.clone())
            .unwrap()
    };
    let target = find(&ratio(1, 1), true);
    let fail = find(&ratio(0, 1), true);
    let live = rows
        .iter()
        .find(|row| row.state != target && row.state != fail)
        .map(|row| row.state.clone())
        .unwrap();
    (live, target, fail)
}

/// FR-201-AC-39: `s` has `a` with (self, target, fail) = (1/2, 1/5, 3/10)
/// and `b` with (1/2, 2/5, 1/10). The minimum 2/5 under `AtLeast` and the
/// maximum 4/5 under `AtMost` take rank(s) = 1 and boundary ranks 0, the
/// target set the one target state. The producer's document for the
/// hand-written values carries exactly these members, the checker accepts
/// it at the spec's value, and the same document with rank(s) = 0 is
/// rejected `RankBroken` by the checker.
#[trace("FR-201-AC-39")]
#[test]
fn the_producer_cyclic_mdp_document_carries_the_spec_ranks_and_targets() {
    for (op, value, optimization) in [
        (">=", ratio(2, 5), ProbabilityObjective::Minimum),
        ("<=", ratio(4, 5), ProbabilityObjective::Maximum),
    ] {
        let fixture = world(op, "x.phase = 1");
        let (live, target, fail) = states(&produce(&fixture, "Likely"));
        let mut rows = vec![
            ExactProbabilityValue {
                state: live.clone(),
                value: value.fixture_copy(),
            },
            ExactProbabilityValue {
                state: target.clone(),
                value: ratio(1, 1),
            },
            ExactProbabilityValue {
                state: fail.clone(),
                value: ratio(0, 1),
            },
        ];
        rows.sort_by(|left, right| left.state.cmp(&right.state));
        let certificate = ExactProbabilityCertificate {
            values: rows,
        };
        let mut ranks = vec![(live.clone(), 1), (target.clone(), 0), (fail.clone(), 0)];
        ranks.sort();
        let system = ModelSystem::new(
            fixture.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        let claim = fixture.claim("Likely");
        let item = claim_identity(claim).unwrap();
        let claims = fixture.package.checked().probabilistic_model().claims();
        let root = crate::route::TestRoot::new();
        let direct_exec = fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
        let direct = cyclic_mdp_proof_document(
            &system,
            claim,
            &item,
            &certificate,
            limits(),
            &direct_exec,
        )
        .unwrap();
        let ordered_exec = fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
        let ordered = probability_proof_document(
            &system,
            claim,
            &item,
            &certificate,
            limits(),
            &ordered_exec,
        )
        .unwrap();
        for proof in [direct, ordered] {
            assert!(proof.is_cyclic_mdp(), "{op}");
            let document = proof.document();
            assert!(!document.cyclic_dtmc);
            assert_eq!(document.targets, vec![target.clone()]);
            assert_eq!(document.values, certificate.values);
            assert_eq!(document.ranking, ranks);
            assert_eq!(document.optimization, optimization);
            assert_eq!(document.event, None);
            let bytes = write_probability_proof_document(&proof, limits(), &Cancel::new()).unwrap();
            let checked = fixture
                .checker()
                .check_document(claims, &item, &bytes, limits(), &Cancel::new())
                .unwrap();
            let Check::Accepted(accepted) = checked else {
                panic!("the checker accepts the producer document: {checked:?}");
            };
            assert_eq!(accepted.value(), &value);
            let mut flat = proof;
            for (state, rank) in &mut flat.document_mut().ranking {
                if *state == live {
                    *rank = 0;
                }
            }
            let bytes = write_probability_proof_document(&flat, limits(), &Cancel::new()).unwrap();
            let checked = fixture
                .checker()
                .check_document(claims, &item, &bytes, limits(), &Cancel::new())
                .unwrap();
            assert!(
                matches!(&checked, Check::Rejected(rejection) if rejection.rule == Rule::RankBroken),
                "{checked:?}"
            );
        }
    }
}

/// FR-201-AC-39's values offered off the equations (the minimum's `s` at
/// the maximum 4/5) are no producer document: the producer refuses them at
/// `values` before any document exists.
#[trace("FR-201-AC-39")]
#[test]
fn values_off_the_cyclic_mdp_equations_are_refused_by_the_producer() {
    let fixture = world(">=", "x.phase = 1");
    let (live, target, fail) = states(&produce(&fixture, "Likely"));
    let mut rows = vec![
        ExactProbabilityValue {
            state: live,
            value: ratio(4, 5),
        },
        ExactProbabilityValue {
            state: target,
            value: ratio(1, 1),
        },
        ExactProbabilityValue {
            state: fail,
            value: ratio(0, 1),
        },
    ];
    rows.sort_by(|left, right| left.state.cmp(&right.state));
    let system = ModelSystem::new(
        fixture.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let claim = fixture.claim("Likely");
    let item = claim_identity(claim).unwrap();
    let root = crate::route::TestRoot::new();
    let exec = fsl_analyze::exact_probabilistic::ItemExec::new(root.exec(), limits().state_edge_visits);
    assert!(matches!(
        cyclic_mdp_proof_document(
            &system,
            claim,
            &item,
            &ExactProbabilityCertificate { values: rows },
            limits(),
            &exec,
        ),
        Err(fsl_replay::ProbabilityDocumentError::MalformedMember(
            "values"
        ))
    ));
}
