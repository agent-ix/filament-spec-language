// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-339 (TC-526, TC-1141) and FR-126's certificate rows (TC-1085, TC-521):
//! the component certificate EN-1 returns with a liveness proof, checked by
//! the core's `check_components`.
//!
//! The certificates are produced by the engine and read back by the core's
//! checker, which recomputes the product graph itself. Every rejection below
//! alters a certificate the engine produced, so each fails only because the
//! checker evaluates the rule the vector names.
//!
//! Not covered: FR-339-AC-3's synthesized visibility SCC, which has no
//! subject that reaches it and is checked over its product graph by
//! `fsl-replay`'s own unit tests, and FR-339-AC-7's protocol vectors, which
//! QSL-1060 owns over this producer.

use crate::route::TestRoot;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_eval::model_subject::ModelLetters;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    check_closure, check_components, settle_hyper_check, settle_model_check, CertificateLocus,
    CertificateRejection, CertificateRequest, CertificateRule, Certification, ClosureCertificate,
    ClosureRefusal, Component, ComponentCertificate, ComponentWitness, Execution, HyperOutcome,
    IncompleteCause, InconclusiveCause, ModelCheckItem, ModelCheckLimit, ModelCheckLimits,
    ModelCheckOutcome, ProductClosureRequest, ProductStateRef, ProofBasis, ProofCertificate,
    ResultLabel, RunStats, SettlementBasis, SmtEncodingLimits, TemporalCertificateCheck,
    TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};

use ix_trace_rs::trace;
use serde_json::json;

use crate::certificate_rejection_support::written_cause;
use crate::counter::{UNLIMITED, ZERO};
use crate::example_units::{config, decide, reaches_two, violated, EACH, WHOLE};
use crate::hyper_world::{self, non_interference, Vault, EQUAL_INPUTS, STARTS};
use crate::liveness_support::{self, counter, is_three};
use crate::por_world::{
    field, integer, level, number, object_type, operation, type_ref, writes, Atom, Fixture, Obj,
    Temporal,
};
use crate::provider_schema_support::{assert_valid, provider_definition};
use crate::units::World;

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/component_certificate_fixtures.rs"]
mod component_certificate_fixtures;

fn output_admission() -> fsl_foundation::budget::OutputAdmission {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    crate::analyze_cli_support::output_admission_for_limits(&limits)
}

fn rejected(rule: CertificateRule, at: &ProductStateRef) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: CertificateLocus::ProductState(at.clone()),
    })
}

fn assert_check(actual: &TemporalCertificateCheck, expected: &TemporalCertificateCheck) {
    match (actual, expected) {
        (TemporalCertificateCheck::Accepted, TemporalCertificateCheck::Accepted) => {}
        (
            TemporalCertificateCheck::Rejected(actual),
            TemporalCertificateCheck::Rejected(expected),
        ) => {
            assert_eq!(actual.rule, expected.rule);
            let (CertificateLocus::ProductState(actual), CertificateLocus::ProductState(expected)) =
                (&actual.at, &expected.at)
            else {
                panic!("these component fixtures expect product-state loci");
            };
            assert_eq!(actual.model_state, expected.model_state);
            assert_eq!(actual.automaton_state, expected.automaton_state);
        }
        (
            TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop: actual }),
            TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop: expected }),
        ) => {
            assert_eq!(actual, expected);
        }
        (
            TemporalCertificateCheck::MemoryBoundReached {
                bound: actual_bound,
                states: actual_states,
            },
            TemporalCertificateCheck::MemoryBoundReached {
                bound: expected_bound,
                states: expected_states,
            },
        ) => {
            assert_eq!(actual_bound, expected_bound);
            assert_eq!(actual_states, expected_states);
        }
        (actual, expected) => {
            panic!("the typed certificate checks differ: {actual:?} / {expected:?}")
        }
    }
}

fn held(
    outcome: Result<ModelCheckOutcome, impl std::fmt::Debug>,
) -> (ComponentCertificate, RunStats) {
    match outcome {
        Ok(ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(certificate),
            stats,
        }) => (certificate, stats),
        other => panic!("expected a component certificate: {other:?}"),
    }
}

/// Check `certificate` for `request` under `limits` and `cancel`.
fn check(
    request: &CertificateRequest<'_>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> TemporalCertificateCheck {
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    check_under(request, certificate, limits, &fixture)
}

/// Check `certificate` for `request` under `limits` and `fixture`'s route.
fn check_under(
    request: &CertificateRequest<'_>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    fixture: &FixtureContext,
) -> TemporalCertificateCheck {
    let mut exec = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
    check_components(request, certificate, limits, &mut exec).expect("the request is checked")
}

/// The claim occurrence of `world`'s first clause.
fn first_claim(world: &World) -> filament_semantic_value::provenance::OccurrenceKey {
    fsl_replay::node_occurrence(&world.package.checked().temporal_clauses()[0])
}

/// The ConfigVersion example unit's request: `world`'s first clause, named
/// by `claim`, its claim occurrence; the checker reads its atoms with its
/// own letters (FR-1051 "No producer objects"), so `letters` are the run's.
fn config_request<'a>(
    world: &'a World,
    letters: &'a dyn ModelLetters,
    claim: &'a filament_semantic_value::provenance::OccurrenceKey,
) -> CertificateRequest<'a> {
    let request = fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
        |subject| {
            fsl_analyze::analyze::checked_model_subject(subject, &TestRoot::new().exec())
                .expect("the fixture proof bounds fit")
        },
        &world.subject(),
        &[],
        &ModelCheckItem::Clause {
            clause: &world.extra.clauses[0],
            letters,
        },
        Some(claim),
        SmtEncodingLimits::default(),
    )
    .expect("the certificate request names the subject's package and clause");
    crate::model_intake_support::with_model_certificate_provision(request, &world.package, &[])
}

/// The weak `each` proof of the example unit, FR-126-AC-1's claim.
fn weak_each_proof() -> (World, ComponentCertificate, RunStats) {
    let world = config(false, EACH);
    let (certificate, stats) = held(decide(&world));
    (world, certificate, stats)
}

fn accepts(world: &World, certificate: &ComponentCertificate) -> TemporalCertificateCheck {
    let letters = reaches_two(world);
    check(
        &config_request(world, &letters, &first_claim(world)),
        certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    )
}

fn shape(certificate: &ComponentCertificate) -> Vec<(usize, ComponentWitness)> {
    certificate
        .components
        .iter()
        .map(|component| (component.states.len(), component.witness.clone()))
        .collect()
}

const MISSING: ComponentWitness = ComponentWitness::MissingAcceptance { set: 0 };

fn weak(constraint: u32) -> ComponentWitness {
    ComponentWitness::UnfairWeak { constraint }
}

/// FR-339-AC-1: the weak `each` proof of FR-126-AC-1 returns a certificate
/// whose accepting components carry `UnfairWeak` naming the `each`
/// constraint of the object the binding does not update: for binding `a`
/// the constraint at 0, which edges inside the components never take, and
/// for binding `b` the constraint at 1. The 9 waiting states of each binding
/// carry `MissingAcceptance`. The checker accepts it.
#[trace("TC-526", "FR-339-AC-1", "FR-126-AC-1")]
#[test]
fn the_weak_each_proof_is_a_certificate_the_checker_accepts() {
    let (world, certificate, stats) = weak_each_proof();
    assert_eq!(stats.product_states, 30);
    assert_eq!(
        shape(&certificate),
        [
            (9, MISSING),
            (3, weak(0)),
            (3, weak(0)),
            (9, MISSING),
            (3, weak(1)),
            (3, weak(1)),
        ]
    );
    assert!(matches!(
        accepts(&world, &certificate),
        TemporalCertificateCheck::Accepted
    ));
}

/// FR-339-AC-2: the vectors that alter AC-1's certificate. Naming the other
/// object's constraint on the first accepting component is
/// `WitnessFails` at its first state, since edges inside the component take
/// it; the two accepting components listed before the waiting component
/// that reaches them is `BackwardEdge` at the source state of the backward
/// edge, a waiting state; a state in two
/// components is `NotPartition` at it; and a `Trivial` witness over the
/// terminal stutter state of the Counter, whose one state has a self-edge,
/// is `WitnessFails`.
#[trace("TC-526", "FR-339-AC-2", "FR-282-AC-6")]
#[test]
fn an_altered_certificate_is_rejected_at_the_rule_the_alteration_breaks() {
    let (world, certificate, _) = weak_each_proof();

    let mut wrong = certificate.clone();
    wrong.components[1].witness = weak(1);
    assert_check(
        &accepts(&world, &wrong),
        &rejected(
            CertificateRule::WitnessFails,
            &wrong.components[1].states[0],
        ),
    );

    let mut early = certificate.clone();
    let waiting = early.components.remove(0);
    early.components.insert(2, waiting.clone());
    let TemporalCertificateCheck::Rejected(CertificateRejection {
        rule: CertificateRule::BackwardEdge,
        at: CertificateLocus::ProductState(at),
    }) = accepts(&world, &early)
    else {
        panic!("the waiting component reaches the accepting ones");
    };
    assert!(waiting.states.contains(&at));

    let mut twice = certificate.clone();
    let shared = twice.components[1].states[0].clone();
    twice.components[2].states.push(shared.clone());
    assert_check(
        &accepts(&world, &twice),
        &rejected(CertificateRule::NotPartition, &shared),
    );

    let fixture = counter(
        crate::counter::document(false),
        "",
        "always eventually holds(c.value = 3)",
    );
    let (mut terminal, _) = fixture.certified(is_three);
    let last = terminal.components.len() - 1;
    terminal.components[last].witness = ComponentWitness::Trivial;
    let letters = fixture.letters(is_three);
    assert_check(
        &check(
            &fixture.certificate_request(&letters, UNLIMITED),
            &terminal,
            &ModelCheckLimits::default(),
            &Cancel::new(),
        ),
        &rejected(
            CertificateRule::WitnessFails,
            &terminal.components[last].states[0],
        ),
    );
}

/// FR-1051-AC-16, route R-34 (SCC components): the claim
/// `always eventually holds(c.versionNumber = 2)` over the two ConfigVersion
/// objects is true under `fair weak each attemptUpdate` and false under
/// `fair weak whole attemptUpdate`.
///
/// Hand derivation: `attemptUpdate` advances an object's version modulo 3,
/// so a run that updates only `b` keeps `a` at version 0 forever. Under
/// `weak whole` that run is fair (some update is taken again and again) and
/// `a` never reaches 2, so the claim is violated. Under `weak each` every
/// object's update is taken infinitely often unless disabled, which it never
/// is, so every object reaches 2 again and again: the claim holds. The two claims have the same product
/// (30 states), so the true claim's certificate has the same states. Its
/// components that hold the waiting loops (3 states each) carry
/// `UnfairWeak { constraint 0 }`; under the whole constraint 0 the loop that
/// updates `b` takes it, so that loop of the violated claim is fair and
/// accepting and the check denies the witness at the first such
/// component's first state. Analysis of the claim under `weak whole` never
/// settles it `proved`.
#[trace("FR-1051-AC-16")]
#[test]
fn r34_a_weak_fairness_certificate_retargeted_to_the_unfair_claim_is_rejected() {
    let (_, certificate, _) = weak_each_proof();
    let unfair = config(false, WHOLE);
    // The analysis refutes the claim: it never settles it proved.
    violated(&decide(&unfair));
    let checked = accepts(&unfair, &certificate);
    assert_check(
        &checked,
        &rejected(
            CertificateRule::WitnessFails,
            &certificate.components[1].states[0],
        ),
    );
}

/// FR-282-AC-6's claim, `always eventually q` under `fair weak inc`, over the
/// finite Counter.
fn weakly_fair_counter() -> liveness_support::Fixture {
    counter(
        crate::counter::document(false),
        "fair weak M::Counter::inc;",
        "always eventually holds(c.value = 3)",
    )
}

/// The Counter value a product state holds.
fn counter_value(state: &ProductStateRef) -> String {
    let model: serde_json::Value =
        serde_json::from_slice(state.model_state.as_bytes()).expect("a canonical state key");
    let object = &model["semantic"]["entries"][0]["value"]["entries"][0]["value"];
    object["fields"][0]["value"]["value"]
        .as_str()
        .expect("the counter's value")
        .to_owned()
}

/// `certificate`, whose last component is the one state holding the terminal
/// value 3, with that component transposed with a component holding 2 so that
/// `request`'s checker rejects it `BackwardEdge`. Only one state holding 2
/// steps to 3, so it is the source of the one edge that then runs backward.
/// Returns the altered certificate, that source and the state the rejection
/// names.
fn swap_with_terminal_predecessor(
    request: &CertificateRequest<'_>,
    certificate: &ComponentCertificate,
) -> (ComponentCertificate, ProductStateRef, ProductStateRef) {
    assert!(certificate
        .components
        .iter()
        .all(|component| component.states.len() == 1));
    let terminal = certificate.components.len() - 1;
    let value = |position: usize| counter_value(&certificate.components[position].states[0]);
    assert_eq!(value(terminal), "3");
    let mut rejected: Vec<_> = (0..terminal)
        .filter(|&position| value(position) == "2")
        .filter_map(|position| {
            let mut swapped = certificate.clone();
            swapped.components.swap(position, terminal);
            let checked = check(
                request,
                &swapped,
                &ModelCheckLimits::default(),
                &Cancel::new(),
            );
            match checked {
                TemporalCertificateCheck::Accepted => None,
                TemporalCertificateCheck::Rejected(CertificateRejection {
                    rule: CertificateRule::BackwardEdge,
                    at: CertificateLocus::ProductState(at),
                }) => {
                    let source = certificate.components[position].states[0].clone();
                    Some((swapped, source, at))
                }
                other => panic!("neither accepted nor a backward edge: {other:?}"),
            }
        })
        .collect();
    assert_eq!(rejected.len(), 1, "one state steps to the terminal value");
    rejected.remove(0)
}

/// A transposition of two components in the weakly fair finite `Counter`
/// liveness certificate creates a backward edge. The rejection names the source
/// product state of that edge.
#[trace("TC-526", "FR-282-AC-6")]
#[test]
fn swapping_counter_components_reports_the_source_of_a_backward_edge() {
    let fixture = weakly_fair_counter();
    let (certificate, _) = fixture.certified(is_three);
    let letters = fixture.letters(is_three);
    let request = fixture.certificate_request(&letters, UNLIMITED);
    let (_, source, at) = swap_with_terminal_predecessor(&request, &certificate);
    assert_eq!(
        at, source,
        "the cause names the source state of the backward edge"
    );
}

/// `value` is written as a `backward-edge` rejection at `source`, in FSpec
/// FR-331's `locus` form; the same cause at a `{source, target}` pair is not a
/// cause FR-331 admits.
fn assert_backward_edge_at(
    value: TerminalValue,
    locus: &str,
    source: serde_json::Value,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    let cause = written_cause(value, output_owner);
    assert_eq!(
        cause,
        json!({"type": "certificate-rejected", "rule": "backward-edge", "at": source})
    );
    let rejected = provider_definition("CertificateRejected");
    assert_valid(&rejected, &cause, "the backward-edge cause");
    assert_valid(
        &provider_definition(locus),
        &cause["at"],
        "the backward-edge locus",
    );
    let mut edge = cause.clone();
    edge["at"] = json!({"source": source, "target": source});
    assert!(!rejected.is_valid(&edge), "{edge}");
}

/// A backward edge in a component certificate and one in a hyper product
/// certificate are each written at the edge's source state, in the locus form
/// FSpec FR-331 pairs with `backward-edge` for that checker.
#[trace("TC-526", "FR-282-AC-6")]
#[trace("TC-646", "FR-163-AC-2")]
#[test]
fn a_backward_edge_rejection_is_written_in_the_fspec_locus_form() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let fixture = weakly_fair_counter();
    let (certificate, stats) = fixture.certified(is_three);
    let letters = fixture.letters(is_three);
    let request = fixture.certificate_request(&letters, UNLIMITED);
    let (swapped, source, _) = swap_with_terminal_predecessor(&request, &certificate);
    let record = settle_model_check(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(swapped),
            stats,
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    let mut at = serde_json::to_value(&source).expect("the source state serializes");
    at["model_state"] = json!({"key": at["model_state"].take()});
    let terminal = fsl_replay::model_terminal(
        record,
        fsl_foundation::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-1"),
    )
    .expect("the actual native rejection converts");
    assert_backward_edge_at(
        terminal.into_value(),
        "ProductStateLocus",
        at,
        &mut output_admission,
    );

    let world = hyper_world::World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let cancel = Cancel::new();
    let limits = ModelCheckLimits::default();
    let mut forged = world.run(limits, &cancel).expect("proof");
    let HyperOutcome::HoldsReduced { certificates, .. } = &mut forged else {
        panic!("a copy-swap proof: {forged:?}");
    };
    let components = certificates[0]
        .components
        .as_mut()
        .expect("a universal partition");
    // The two states of one strongly connected component, listed as two
    // components: only the edge from the second back to the first runs
    // backward, so the second is its source.
    let index = components
        .iter()
        .position(|component| component.states.len() == 2)
        .expect("a two-state component");
    let cycle = components.remove(index).states;
    for (offset, state) in cycle.iter().enumerate() {
        components.insert(
            index + offset,
            Component {
                states: vec![state.clone()],
                witness: ComponentWitness::Trivial,
            },
        );
    }
    let subjects = [world.subject()];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native checked owner")
                })
                .collect(),
            claim: (&world.extra.clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let record = settle_hyper_check(
        forged,
        &fsl_replay::HyperSettlementRequest {
            replay: {
                let mut replay = world.replay_request(&cancel);
                replay.subject = request.subject;
                replay.identity = limits.identity;
                replay.max_states = u64::try_from(limits.limits.max_states).unwrap();
                replay.max_witness_set = limits.max_witness_set;
                replay
            },
            limits: limits.clone(),
            requested: &[],
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("a settled core check");
    let mut at = serde_json::to_value(&cycle[1]).expect("the source key serializes");
    for state in at["states"].as_array_mut().expect("component keys") {
        *state = json!({"key": state.take()});
    }
    let (terminal, _record) =
        <fsl_replay::TerminalRecord as fsl_replay::settle::TerminalRecordSettlement>::of_hyper(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-1"),
            Box::new(record),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the original owner retains the actual hyper rejection");
    assert_backward_edge_at(
        terminal.into_value(),
        "HyperProductStateLocus",
        at,
        &mut output_admission,
    );
}

/// FR-126-AC-13 (TC-1085): the weak `each` claim, whose second phase finds no
/// fair accepting cycle, is `Holds` with a component certificate the
/// checker accepts, and the settlement of that outcome is `proved`,
/// exhaustive and certified: a `Holds` has no other certificate.
#[trace("TC-1085", "FR-126-AC-13")]
#[test]
fn a_liveness_proof_settles_certified_through_its_component_certificate() {
    let world = config(false, EACH);
    let outcome = decide(&world).expect("checked");
    assert!(matches!(
        outcome,
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(_),
            ..
        }
    ));
    let letters = reaches_two(&world);
    let claim = first_claim(&world);
    let request = config_request(&world, &letters, &claim);
    let mut output_admission = output_admission();
    let proved = fsl_replay::settle_model_check_with_source(
        outcome,
        fsl_replay::ModelSettlementRequest {
            limits: &ModelCheckLimits::default(),
            certificate: &request,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        proved.record().value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
    assert_eq!(
        (
            proved.record().label(),
            proved.record().basis(),
            proved.record().execution()
        ),
        (
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Execution::Completed
        )
    );

    // A rejected component certificate never settles proved.
    let ModelCheckOutcome::Holds { certificate, stats } = proved
        .into_source()
        .expect("the original holding source is retained")
    else {
        unreachable!("matched above");
    };
    let ProofCertificate::Component(mut tampered) = certificate else {
        unreachable!("the original source carried a component certificate");
    };
    tampered.components[1].witness = weak(1);
    let record = settle_model_check(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(tampered),
            stats,
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert_eq!(record.label(), ResultLabel::Inconclusive);
}

// ---------------------------------------------------------------------------
// The Ring and Fork units
// ---------------------------------------------------------------------------

/// A unit of one `v`-valued (or `phase`-valued) object whose operations step
/// the value `from -> to`, one precondition and one postcondition each.
fn stepper(
    owner: &'static str,
    population: &'static str,
    key: &'static str,
    field_name: &'static str,
    steps: &[(&str, i64, i64)],
    claim: &str,
) -> Fixture {
    let operations = steps
        .iter()
        .map(|(name, _, _)| operation(owner, name, None, &writes(owner, &[field_name])))
        .collect();
    let contracts: Vec<String> = steps
        .iter()
        .flat_map(|(name, from, to)| {
            [
                format!(
                    "pre Pre{name} using v on M::{owner}::{name} {{ self.{field_name} = {from} }}"
                ),
                format!(
                    "post Post{name} using v on M::{owner}::{name} {{ self.{field_name} = {to} }}"
                ),
            ]
        })
        .collect();
    let contracts: Vec<&str> = contracts.iter().map(String::as_str).collect();
    Fixture::new(
        vec![
            level("Level", 2),
            object_type(
                owner,
                vec![field(owner, field_name, &type_ref("Level"))],
                operations,
            ),
        ],
        &[(population, owner)],
        &contracts,
        &[Temporal {
            over: &format!("{key}: M::{owner}"),
            body: claim,
        }],
        &[Obj {
            population,
            key,
            object_type: owner,
            fields: json!({ field_name: integer(0) }),
        }],
        &[(population, &[key])],
    )
}

/// FR-339-AC-6's `Ring`: `a` from 0 to 1, `x` from 0 to 0, `b` from 1 to 2
/// and `c` from 2 to 0, under a weak constraint on `a`.
fn ring() -> Fixture {
    stepper(
        "Ring",
        "rings",
        "r",
        "v",
        &[("a", 0, 1), ("x", 0, 0), ("b", 1, 2), ("c", 2, 0)],
        "fair weak M::Ring::a; always eventually holds(r.v = 1)",
    )
}

/// FR-126-AC-18's `Fork`: `left` from phase 0 to 1, `right` from 0 to 2 and
/// `back` from 2 to 1, with no fairness constraint.
fn fork() -> Fixture {
    stepper(
        "Fork",
        "forks",
        "f",
        "phase",
        &[("left", 0, 1), ("right", 0, 2), ("back", 2, 1)],
        "always eventually holds(f.phase = 1)",
    )
}

fn phase_is_one(
    owner: &'static str,
    population: &'static str,
    field_name: &'static str,
) -> Vec<Atom> {
    let at = format!("{owner}/{field_name}");
    vec![Box::new(move |state, key| {
        number(state, population, key, &at).map(|value| value == 1)
    })]
}

fn ring_atoms() -> Vec<Atom> {
    phase_is_one("Ring", "rings", "v")
}

fn fork_atoms() -> Vec<Atom> {
    phase_is_one("Fork", "forks", "phase")
}

fn proof_of(fixture: &Fixture, atoms: Vec<Atom>) -> (ComponentCertificate, RunStats) {
    held(fixture.run(Some(0), atoms, Default::default()))
}

/// The checker's request for `fixture`'s only clause under `context`'s route.
fn unit_check(
    fixture: &Fixture,
    atoms: Vec<Atom>,
    certificate: &ComponentCertificate,
    limits: &ModelCheckLimits,
    context: &FixtureContext,
) -> TemporalCertificateCheck {
    let (letters, _) = fixture.letters(0, atoms);
    let subject = fixture.subject();
    let claim = ModelCheckRequest::clause_claim(&subject, fixture.clause(0))
        .expect("the package lists the clause");
    let request = fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
        |subject| {
            fsl_analyze::analyze::checked_model_subject(subject, &TestRoot::new().exec())
                .expect("the fixture proof bounds fit")
        },
        &subject,
        &[],
        &ModelCheckItem::Clause {
            clause: fixture.clause(0),
            letters: &letters,
        },
        Some(&claim),
        SmtEncodingLimits::default(),
    )
    .expect("the certificate request names the subject's package and clause");
    let request = crate::model_intake_support::with_model_certificate_provision(
        request,
        fixture.checked_package(),
        &[],
    );
    check_under(&request, certificate, limits, context)
}

fn limit(limit: ModelCheckLimit, value: u64) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Stopped(IncompleteCause::Stopped {
        stop: Box::new(limit.stop_record(value, None)),
    })
}

/// FR-339-AC-6, the `Ring` unit: five product states and nine edges over two
/// automaton states, and components listed `{(0,q0), (1,q0), (2,q0)}`
/// (`MissingAcceptance`), `{(2,q1)}` (`Trivial`), `{(0,q1)}` (`UnfairWeak`
/// naming `a`). Checked with `max_states` 5, `max_transitions` 9 and
/// `max_automaton_states` 2 it is accepted, so the three components add no
/// states or edges; one below the closure's count in any of the three stops the
/// closure check naming that limit. A value bound of zero stops it
/// where FR-338's check of the closure alone stops. Requested cancellation
/// and an expired deadline retain their respective stop sources.
#[trace("TC-526", "FR-339-AC-6")]
#[test]
fn component_check_respects_closure_search_bounds_and_cancellation() {
    let fixture = ring();
    let (certificate, stats) = proof_of(&fixture, ring_atoms());
    assert_eq!(
        (
            stats.product_states,
            stats.product_edges,
            stats.automaton_states
        ),
        (5, 9, 2)
    );
    assert_eq!(
        shape(&certificate),
        [(3, MISSING), (1, ComponentWitness::Trivial), (1, weak(0))]
    );
    let unit = |limits: &ModelCheckLimits, context: &FixtureContext| {
        unit_check(&fixture, ring_atoms(), &certificate, limits, context)
    };
    let live = FixtureContext::new();
    let mut exact = ModelCheckLimits::default();
    exact.limits.max_states = 5;
    exact.limits.max_transitions = 9;
    exact.max_automaton_states = 2;
    assert!(matches!(
        unit(&exact, &live),
        TemporalCertificateCheck::Accepted
    ));
    assert!(matches!(
        unit(&ModelCheckLimits::default(), &live),
        TemporalCertificateCheck::Accepted
    ));
    let mut states = exact;
    states.limits.max_states = 4;
    assert_check(&unit(&states, &live), &limit(ModelCheckLimit::MaxStates, 4));
    let mut edges = exact;
    edges.limits.max_transitions = 8;
    assert_check(
        &unit(&edges, &live),
        &limit(ModelCheckLimit::MaxTransitions, 8),
    );
    let mut automaton = exact;
    automaton.max_automaton_states = 1;
    assert_check(
        &unit(&automaton, &live),
        &limit(ModelCheckLimit::MaxAutomatonStates, 1),
    );

    // The value-bound stop is the closure check's own: a certificate with no
    // components stops at the same place, before any component rule runs.
    let defaults = ModelCheckLimits::default();
    let closure_only = ComponentCertificate {
        closure: certificate.closure.clone(),
        components: Vec::new(),
    };
    let alone = |value| {
        let context = FixtureContext::new().with_limits(value);
        unit_check(&fixture, ring_atoms(), &closure_only, &defaults, &context)
    };
    let stopped = alone(ZERO);
    assert!(
        matches!(
            &stopped,
            TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && stop.bound == Some(0)
                    && stop.setting.is_some()
        ),
        "{stopped:?}"
    );
    let zero = FixtureContext::new().with_limits(ZERO);
    assert_check(&unit(&defaults, &zero), &stopped);
    let TemporalCertificateCheck::Rejected(CertificateRejection {
        rule: CertificateRule::NotPartition,
        ..
    }) = alone(UNLIMITED)
    else {
        panic!("a closure with no components is not a partition");
    };

    let expired = FixtureContext::new().with_deadline();
    assert_check(
        &unit(&defaults, &expired),
        &TemporalCertificateCheck::Stopped(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord::interruption(
                CancelCause::Deadline,
            )),
        }),
    );
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let requested = FixtureContext::new().with_cancel(cancel);
    assert_check(
        &unit(&defaults, &requested),
        &TemporalCertificateCheck::Stopped(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord::interruption(
                CancelCause::Requested,
            )),
        }),
    );
}

/// The model-state phase, as the state key of the state it is: `Fork`'s
/// product states are told apart by their model state and automaton key.
fn state_key_of(fixture: &Fixture, phase: u8) -> fsl_eval::simulation::StateKey {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = fixture.system();
    let mut state = fixture.start();
    if phase != 0 {
        let successors = system
            .successors(&state, &mut exec)
            .expect("expands")
            .successors;
        // `left` is canonically before `right`.
        let pick = usize::from(phase == 2);
        state = successors[pick].1.clone();
    }
    {
        let (bytes, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec,
            )
            .expect("encodes");
        fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
    }
}

/// FR-126-AC-18, the `Fork` unit: the five product states are `(0,q0)`,
/// `(0,q1)`, `(1,q0)`, `(2,q0)`, `(2,q1)`; the five singleton components are
/// listed `(0,q0)`, `(0,q1)`, `(2,q0)`, `(1,q0)`, `(2,q1)`: the edge
/// `(2,q0) -> (1,q0)` lists `(2,q0)` first although `(1,q0)` has the smaller
/// vertex index, and `(2,q1)`, which no edge leaves, is last. Only
/// `(1,q0)`, the terminal stutter, carries `MissingAcceptance`; the others
/// are `Trivial`; the checker accepts it.
#[trace("TC-521", "FR-126-AC-18")]
#[test]
fn components_are_listed_by_the_least_vertex_whose_predecessors_are_listed() {
    let fixture = fork();
    let (certificate, stats) = proof_of(&fixture, fork_atoms());
    assert_eq!(stats.product_states, 5);
    assert_eq!(
        shape(&certificate),
        [
            (1, ComponentWitness::Trivial),
            (1, ComponentWitness::Trivial),
            (1, ComponentWitness::Trivial),
            (1, MISSING),
            (1, ComponentWitness::Trivial),
        ]
    );
    let listed: Vec<&ProductStateRef> = certificate
        .components
        .iter()
        .map(|component| &component.states[0])
        .collect();
    let phases = [
        state_key_of(&fixture, 0),
        state_key_of(&fixture, 0),
        state_key_of(&fixture, 2),
        state_key_of(&fixture, 1),
        state_key_of(&fixture, 2),
    ];
    assert_eq!(
        listed
            .iter()
            .map(|at| at.model_state.clone())
            .collect::<Vec<_>>(),
        phases
    );
    // `q0` reads any letter; `q1` is the accepting state.
    let q0 = &listed[0].automaton_state;
    let q1 = &listed[1].automaton_state;
    assert_ne!(q0, q1);
    assert_eq!(
        listed
            .iter()
            .map(|at| &at.automaton_state)
            .collect::<Vec<_>>(),
        [q0, q1, q0, q0, q1]
    );
    assert!(matches!(
        unit_check(
            &fixture,
            fork_atoms(),
            &certificate,
            &ModelCheckLimits::default(),
            &FixtureContext::new(),
        ),
        TemporalCertificateCheck::Accepted
    ));
    let bytes = certificate.canonical_bytes().expect("ordered bytes");
    let document: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON bytes");
    assert_eq!(document["components"].as_array().unwrap().len(), 5);
    assert_eq!(
        document["components"][0]["states"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(document["components"][0]["witness"]["kind"], "trivial");
}

/// FR-126-AC-18, the example unit: the closure's `states` ascend with no
/// duplicate, every component of binding `a` is listed before every
/// component of binding `b`, each component's states ascend, and a second
/// run gives an equal certificate.
#[trace("TC-521", "FR-126-AC-18")]
#[test]
fn a_certificate_lists_its_states_and_bindings_in_canonical_order() {
    let (world, certificate, _) = weak_each_proof();
    let states = &certificate.closure.states;
    assert!(states.windows(2).all(|pair| pair[0] < pair[1]));
    for component in &certificate.components {
        assert!(component.states.windows(2).all(|pair| pair[0] < pair[1]));
    }
    let binding_of = |component: &Component| match component.witness {
        ComponentWitness::UnfairWeak { constraint } => Some(constraint),
        _ => None,
    };
    let named: Vec<u32> = certificate
        .components
        .iter()
        .filter_map(binding_of)
        .collect();
    assert_eq!(named, [0, 0, 1, 1]);
    let again = decide(&world);
    let (again, _) = held(again);
    assert_eq!(
        again.canonical_bytes().expect("second run bytes"),
        certificate.canonical_bytes().expect("first run bytes")
    );
    let _: &ClosureCertificate = &certificate.closure;
}

// ---------------------------------------------------------------------------
// FR-339-AC-5: a guarded `on each` activation
// ---------------------------------------------------------------------------

/// The example unit with the claim `formula` under infinite-trace `on each`
/// guarded by `c.versionNumber = guard`, read through the production letters.
fn guarded_world(fairness: &str, formula: &str, guard: &str) -> World {
    use crate::example_units::{CYCLES, OVER};
    // The unit reaches versions 0 to 2; the guards name 1 and 7, so the
    // domain is narrowed to `Int[0, 7]`, the smallest that holds the 7.
    let domain = crate::units::Domain::config_version().with_versions_up_to(7);
    let clause = format!(
        "temporal C using t0 over ({OVER}) clock \"model-steps\" \
         on each (q: Config::ConfigVersion) when ({guard}) {{ {fairness} {formula} }}\n"
    );
    let text = crate::units::unit(&domain, "Config", &format!("{CYCLES}{clause}"));
    World::new(
        domain,
        &text,
        &[
            ("a", crate::units::config_object(0)),
            ("b", crate::units::config_object(0)),
        ],
    )
}

/// `world`'s first clause and its production letters.
struct Production<'p> {
    world: &'p World,
    node: &'p CheckedTemporalClauseNode,
    claim: &'p filament_semantic_value::provenance::OccurrenceKey,
    letters: &'p dyn ModelLetters,
}

impl<'p> Production<'p> {
    /// The checker's request for the clause read through `letters`.
    fn request(&self, letters: &'p dyn ModelLetters) -> CertificateRequest<'p> {
        let request = fsl_analyze::model_check::ModelCheckRequest::certificate_request_over(
            |subject| {
                fsl_analyze::analyze::checked_model_subject(subject, &TestRoot::new().exec())
                    .expect("the fixture proof bounds fit")
            },
            &self.world.unlimited(),
            &[],
            &ModelCheckItem::Clause {
                clause: self.node.clause(),
                letters,
            },
            Some(self.claim),
            SmtEncodingLimits::default(),
        )
        .expect("the certificate request names the subject's package and clause");
        crate::model_intake_support::with_model_certificate_provision(
            request,
            &self.world.package,
            &[],
        )
    }

    fn check(&self, certificate: &ComponentCertificate) -> TemporalCertificateCheck {
        check(
            &self.request(self.letters),
            certificate,
            &ModelCheckLimits::default(),
            &Cancel::new(),
        )
    }
}

fn with_production_letters<T>(world: &World, run: impl for<'p> FnOnce(&Production<'p>) -> T) -> T {
    let system = ModelSystem::new(
        world.unlimited().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &TestRoot::new().exec())
        .expect("the clause has letters");
    let claim = fsl_replay::node_occurrence(node);
    run(&Production {
        world,
        node,
        claim: &claim,
        letters: &letters,
    })
}

fn guarded_proof(world: &World) -> (ComponentCertificate, RunStats) {
    with_production_letters(world, |production| {
        held(check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: production.world.unlimited(),
                item: ModelCheckItem::Clause {
                    clause: production.node.clause(),
                    letters: production.letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        ))
    })
}

#[test]
#[trace("FR-338-AC-7", "FR-339-AC-8")]
fn reached_history_debts_are_checked_across_the_counter_product() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "eventually once[0,0] eventually holds(c.value = 3)",
    );
    let (mut certificate, _) = fixture.certified(is_three);
    assert!(
        certificate.closure.states.iter().any(|state| state
            .automaton_state
            .as_bytes()
            .windows(b"history-buchi/v1".len())
            .any(|window| window == b"history-buchi/v1")),
        "the proof includes reached mixed-history states",
    );
    certificate.closure.states.pop().expect("the proof has a reached state");
    let letters = fixture.letters(is_three);
    let result = check(
        &fixture.certificate_request(&letters, UNLIMITED),
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    );
    assert!(matches!(
        result,
        TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::InitialMissing | CertificateRule::SuccessorMissing,
            ..
        })
    ));

    let before_origin = counter(
        crate::counter::document(false),
        "",
        "eventually once[1,2] eventually[0,2] holds(c.value = 3)",
    );
    before_origin.certified(is_three);
}

#[test]
#[trace("FR-338-AC-7", "FR-339-AC-8")]
fn a_reached_remainder_can_discharge_and_reintroduce_the_same_eventuality() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "eventually always holds(c.value = 3)",
    );
    let (certificate, _) = fixture.certified(is_three);
    assert!(certificate.closure.states.iter().any(|state| {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("the reached key is canonical");
        let branch = &key[2][1];
        branch[0].as_array().is_some_and(|obligations| {
            branch[3].as_array().is_some_and(|acceptance| {
                obligations.iter().any(|debt| acceptance.contains(debt))
            })
        })
    }), "the certificate preserves discharge membership beside the carried occurrence");
}

#[test]
#[trace("FR-338-AC-7", "FR-339-AC-8")]
fn a_component_certificate_keeps_concurrent_nested_window_offsets() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "eventually always[0,2] eventually[0,2] holds(c.value = 3)",
    );
    let (certificate, _) = fixture.certified(is_three);
    assert!(certificate.closure.states.iter().any(|state| {
        let key: serde_json::Value =
            serde_json::from_slice(state.automaton_state.as_bytes()).expect("the reached key is canonical");
        key[2][2][2].as_array().is_some_and(|windows| windows.iter().any(|window| {
            window[2] == "offsets" && window[3].as_array().is_some_and(|offsets| offsets.len() > 1)
        }))
    }), "the independently checked key retains both live offsets of one occurrence");
}

/// FR-339-AC-5 (TC-1215): the example unit under infinite-trace `on each`
/// with the condition `c.versionNumber = 1` and a weak `each` constraint on
/// `attemptUpdate`. For binding `a` the component of the active states at
/// `(1,0)`, `(1,1)`, `(1,2)` carries `UnfairWeak` naming `upd(a)` and the
/// component of the waiting states `MissingAcceptance{set: 0}`, the
/// activation's acceptance set (symmetrically for `b`); the checker accepts
/// it and FR-127 settles `proved`. With the condition `c.versionNumber = 7`
/// and no fairness, every component with a cycle carries
/// `MissingAcceptance{set: 0}`. The rejected vectors: the waiting
/// component naming `upd(a)` and the active component naming
/// `MissingAcceptance{set: 0}` are `WitnessFails` at their first states; the
/// closure without binding `a`'s active state at `(1,0)` is
/// `SuccessorMissing` at it. (The checker builds its own letters from the
/// package, FR-1051 "No producer objects", so the vector that read the
/// condition undefined at version 0 through test letters has no checker leg:
/// QSL-3501 V3 class c.)
#[trace("TC-1215", "FR-339-AC-5")]
#[test]
fn a_guarded_each_activation_has_its_own_acceptance_set_in_the_certificate() {
    let world = guarded_world(
        "fair weak each Config::ConfigVersion::attemptUpdate;",
        "eventually holds(c.versionNumber = 2)",
        "c.versionNumber = 1",
    );
    let (certificate, stats) = guarded_proof(&world);
    assert_eq!(
        shape(&certificate),
        [(9, MISSING), (3, weak(0)), (9, MISSING), (3, weak(1))]
    );
    let accepted = |certificate: &ComponentCertificate| {
        with_production_letters(&world, |production| production.check(certificate))
    };
    assert!(matches!(
        accepted(&certificate),
        TemporalCertificateCheck::Accepted
    ));
    let settled = with_production_letters(&world, |production| {
        let mut output_admission = output_admission();
        fsl_replay::settle_model_check_with_source(
            ModelCheckOutcome::Holds {
                certificate: ProofCertificate::Component(certificate),
                stats,
            },
            fsl_replay::ModelSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &production.request(production.letters),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                reading: None,
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "proof-replay-not-demanded",
                    ),
                )),
            },
            &mut output_admission,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    });
    assert_eq!(settled.record().label(), ResultLabel::Proved);
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Component(certificate),
        ..
    } = settled
        .into_source()
        .expect("the original component proof source is retained")
    else {
        panic!("the original holding component proof is restored");
    };

    let mut waiting_unfair = certificate.clone();
    waiting_unfair.components[0].witness = weak(0);
    assert_check(
        &accepted(&waiting_unfair),
        &rejected(
            CertificateRule::WitnessFails,
            &waiting_unfair.components[0].states[0],
        ),
    );
    let mut active_accepting = certificate.clone();
    active_accepting.components[1].witness = MISSING;
    assert_check(
        &accepted(&active_accepting),
        &rejected(
            CertificateRule::WitnessFails,
            &active_accepting.components[1].states[0],
        ),
    );

    // Binding `a`'s active state at `(1,0)`: its model state is the
    // successor of the start that updates `a`.
    let system = ModelSystem::new(
        world.unlimited().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let start = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let updated = system
        .successors(&start, &mut exec)
        .expect("expands")
        .successors
        .into_iter()
        .find(|(_, state)| {
            world.integer(state, "a", "versionNumber") == 1
                && world.integer(state, "b", "versionNumber") == 0
        })
        .expect("a's update is a step")
        .1;
    let one_zero = {
        let (bytes, _) = system
            .state_key(
                &updated,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec,
            )
            .expect("encodes");
        fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
    };
    let removed = certificate.components[1]
        .states
        .iter()
        .find(|at| at.model_state == one_zero)
        .expect("binding a's active component holds (1,0)")
        .clone();
    let mut gap = certificate.clone();
    gap.closure.states.retain(|at| *at != removed);
    assert_check(
        &accepted(&gap),
        &rejected(CertificateRule::SuccessorMissing, &removed),
    );

    let unmet = guarded_world(
        "",
        "eventually holds(c.versionNumber = 2)",
        "c.versionNumber = 7",
    );
    let (never, _) = guarded_proof(&unmet);
    assert!(never
        .components
        .iter()
        .all(|component| component.witness == ComponentWitness::Trivial
            || component.witness == MISSING));
    assert!(never
        .components
        .iter()
        .any(|component| component.witness == MISSING));
    let accepts_never = with_production_letters(&unmet, |production| production.check(&never));
    assert!(matches!(accepts_never, TemporalCertificateCheck::Accepted));
}

// ---------------------------------------------------------------------------
// A closure is not a liveness proof
// ---------------------------------------------------------------------------

/// FR-339-AC-8: a TP-4 clause is proved only by a component certificate. The
/// `Counter`'s `always eventually holds(c.value = 3)` with letters that never
/// hold is `Violated`; a closure grown from the checker's own `InitialMissing`
/// and `SuccessorMissing` rejections of that claim covers every product
/// state, and offered as the certificate of a `Holds` it is refused by
/// `check_closure`, so it settles `failed` and never `proved`. The component
/// certificate of the claim under its own letters settles `proved`,
/// `certified`.
#[trace("TC-526", "FR-339-AC-8")]
#[test]
fn a_closure_certificate_never_proves_a_liveness_claim() {
    fn never(_: i64) -> Option<bool> {
        Some(false)
    }
    let fixture = counter(
        crate::counter::document(false),
        "",
        "always eventually holds(c.value = 3)",
    );
    let (honest, stats) = fixture.certified(is_three);
    let false_fixture = counter(
        crate::counter::document(false),
        "",
        "always eventually holds(c.value = 4)",
    );
    let violated = false_fixture.decide(never).expect("the clause is decided");
    assert!(matches!(violated, ModelCheckOutcome::Violated { .. }));

    let letters = false_fixture.letters(never);
    let request = false_fixture.certificate_request(&letters, UNLIMITED);
    let mut forged = ComponentCertificate {
        closure: ClosureCertificate { states: Vec::new() },
        components: Vec::new(),
    };
    loop {
        let verdict = check(
            &request,
            &forged,
            &ModelCheckLimits::default(),
            &Cancel::new(),
        );
        let TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::InitialMissing | CertificateRule::SuccessorMissing,
            at: CertificateLocus::ProductState(missing),
        }) = verdict
        else {
            break;
        };
        forged.closure.states.push(missing);
        forged.closure.states.sort();
    }
    assert!(forged.closure.states.len() >= 4);

    let settle = |certificate: ProofCertificate, request: &CertificateRequest<'_>| {
        let mut output_admission = output_admission();
        settle_model_check(
            ModelCheckOutcome::Holds { certificate, stats },
            fsl_replay::ModelSettlementRequest {
                certificate: request,
                limits: &ModelCheckLimits::default(),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                reading: None,
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "proof-replay-not-demanded",
                    ),
                )),
            },
            &mut output_admission,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    };
    let record = settle(ProofCertificate::Closure(forged.closure.clone()), &request);
    assert_eq!(record.label(), ResultLabel::Failed);
    assert!(matches!(
        check_closure(
            &request,
            &forged.closure,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        ),
        Err(ClosureRefusal::LivenessNeedsComponents)
    ));

    let honest_letters = fixture.letters(is_three);
    let record = settle(
        ProofCertificate::Component(honest),
        &fixture.certificate_request(&honest_letters, UNLIMITED),
    );
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
}

/// FR-339: components offered for an item that is not a TP-4 clause are
/// refused `NotLiveness`, never accepted and never rejected.
#[trace("TC-526", "FR-339-AC-8")]
#[test]
fn components_offered_for_a_safety_clause_are_refused() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "always holds(c.value <= 3)",
    );
    let letters = fixture.letters(is_three);
    let (liveness, _) = counter(
        crate::counter::document(false),
        "",
        "always eventually holds(c.value = 3)",
    )
    .certified(is_three);
    assert!(matches!(
        check_components(
            &fixture.certificate_request(&letters, UNLIMITED),
            &liveness,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        ),
        Err(ClosureRefusal::NotLiveness)
    ));
}

/// FR-339-AC-8: components offered for the deadlock-freedom item,
/// which is no TP-4 clause, over a subject with no initial state are refused
/// `NoInitialState` before `NotLiveness`, and as the certificate of a `Holds`
/// settle `inconclusive`, `NoInitialState`.
#[trace("TC-526", "FR-339-AC-8")]
#[test]
fn components_over_no_initial_state_are_refused_before_not_liveness() {
    let mut fixture = counter(
        crate::counter::document(false),
        "",
        "always holds(c.value <= 3)",
    );
    fixture.initial.clear();
    let letters = fixture.letters(is_three);
    let request = CertificateRequest {
        item: fsl_replay::CheckItem::DeadlockFreedom,
        ..fixture.certificate_request(&letters, UNLIMITED)
    };
    let empty = ComponentCertificate {
        closure: ClosureCertificate { states: Vec::new() },
        components: Vec::new(),
    };
    let checked = check_components(
        &request,
        &empty,
        &ModelCheckLimits::default(),
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(checked, Err(ClosureRefusal::NoInitialState)),
        "{checked:?}"
    );
    let mut output_admission = output_admission();
    let record = settle_model_check(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(empty),
            stats: RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut output_admission,
        &mut TestRoot::new().exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
}

/// FR-623-AC-6: the component checker does not take a producer's word that a
/// state constraint cut nothing. Under `constraint { self.value <= 0 }` the
/// Counter's `value = 1` state is constraint-false; a producer that cut
/// there and dropped its successor would hand over the liveness proof's
/// certificate without the `value = 2` product states. The checker expands
/// the unconstrained transition relation itself and refuses that certificate
/// `SuccessorMissing` at a removed `value = 2` product state.
#[trace("TC-1583", "FR-623-AC-6")]
#[test]
fn a_successor_of_a_constraint_false_state_missing_is_refused() {
    let fixture = counter(
        crate::counter::document(false),
        "",
        "eventually holds(c.value = 3)",
    );
    let (certificate, _) = fixture.certified(is_three);
    let system = fixture.system();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut frontier = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs");
    let two = loop {
        let state = frontier.pop().expect("value 2 is reachable from 0");
        if crate::counter::value(&state, "c") == 2 {
            break state;
        }
        frontier.extend(
            system
                .successors(&state, &mut exec)
                .expect("the state expands")
                .successors
                .into_iter()
                .map(|(_, next)| next),
        );
    };
    let (bytes, _) = system
        .state_key(
            &two,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &exec,
        )
        .expect("encodes");
    let two = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);

    let mut cut = certificate.clone();
    cut.closure.states.retain(|at| at.model_state != two);
    assert!(
        cut.closure.states.len() < certificate.closure.states.len(),
        "the certificate held a value = 2 product state"
    );
    let letters = fixture.letters(is_three);
    match check(
        &fixture.certificate_request(&letters, UNLIMITED),
        &cut,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    ) {
        TemporalCertificateCheck::Rejected(CertificateRejection {
            rule: CertificateRule::SuccessorMissing,
            at: CertificateLocus::ProductState(at),
        }) => assert_eq!(at.model_state, two),
        other => panic!("expected SuccessorMissing at value = 2: {other:?}"),
    }
}
