// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded mutations of genuine closure, zone and probability certificates.
//!
//! Each case first requires acceptance of its control. Only transformations
//! known to invalidate the proof require rejection; arbitrary edits may accept.
//! The model inputs use the same public producer/checker paths as the existing
//! closure_certificate, zone_certificate and probability_certificate suites.

use crate::world::{Model, Operation, World};
use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::model_check::{check_model, ModelCheckRequest};
use fsl_analyze::zone_check::{
    check_timed_model, ZoneCheckItem, ZoneCheckLimits, ZoneCheckOutcome, ZoneCheckRequest,
};
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem, TimedSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    CertificateCheckLimits, CertificateLocus, CertificateMember, CertificateRejection,
    CertificateRequest, CertificateRule, CertifiedItem, ExactProbabilityCertificateCheck,
    ExactProbabilityValue, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome,
    ProbabilityCertificateDocument, ProbabilityCheckSubject, ProbabilityDocumentLimits,
    ProbabilityObjective, ProbabilitySubjectInput, ProofCertificate, TemporalCertificateCheck,
    ZoneCertificateRequest, ZoneCertificateVerdict,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use ix_trace_rs::implements;
use std::num::NonZeroU64;

const INPUT_BYTES: usize = 64;
const DOCUMENT_BYTES: u64 = 64 * 1024;
const PACKAGE_BYTES: u64 = 1024 * 1024;

fn simulation(world: &World) -> ModelSimulationRequest<'_> {
    let mut request = world.simulation();
    request.limits.expansion.max_candidates = 64;
    request.limits.emit = fsl_package::EmitLimits::new(PACKAGE_BYTES);
    request
}

fn package_provision(world: &World) -> fsl_package_base::PackageProvision {
    let simulation = simulation(world);
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(simulation.limits.emit).analysis(),
    );
    fsl_package_base::PackageProvision::new(emission, fsl_package_base::ClosureProvision::default())
}

fn model_limits() -> ModelCheckLimits {
    ModelCheckLimits {
        limits: fsl_eval::simulation::ExplorationLimits {
            max_states: 64,
            max_transitions: 256,
        },
        max_automaton_states: 16,
        ..ModelCheckLimits::default()
    }
}

fn bounded_rational(numerator: Integer, denominator: Integer) -> Rational {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    Rational::from_parts(&numerator, &denominator, &bounds, &storage)
        .expect("fixed certificate probability is bounded")
}

/// Drive one of three independently checked certificate families.
///
/// Only the first 64 bytes are consumed. Bytes select a fixed finite seed,
/// one of five mutations and a bounded row/index/byte value. They never size
/// a graph, clock set, integer allocation or source declaration.
///
/// # Panics
/// Panics if a genuine control fails, a known-invalid mutation accepts, or a
/// production checker panics. These are fuzz failures, never caught here.
pub fn fuzz(data: &[u8]) {
    let data = &data[..data.len().min(INPUT_BYTES)];
    let byte = |index| data.get(index).copied().unwrap_or(0);
    let mutation = byte(1) % 5;
    let index = usize::from(byte(2));
    match byte(0) % 3 {
        0 => closure(mutation, index),
        1 => zone(mutation, index),
        2 => probability(mutation, index, byte(3)),
        _ => unreachable!("remainder modulo three"),
    }
}

fn closure(mutation: u8, index: usize) {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut exec = crate::route::root(&bounds);
    let parser = fsl_cst::ParserContext::new();
    let world = crate::mc::ring_safety(1, 4, &parser).expect("finite ring seed checks");
    let system = ModelSystem::new(simulation(&world), &mut exec).expect("ring subject admits");
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .first()
        .expect("ring clause");
    let letters = system
        .clause_letters(node, &mut exec)
        .expect("ring letters");
    let subject = || {
        let mut subject = world.subject();
        subject.simulation = simulation(&world);
        subject
    };
    let item = ModelCheckItem::Clause {
        clause: node.clause(),
        letters: &letters,
    };
    let outcome = check_model(
        ModelCheckRequest {
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(),
            item,
            max_depth: None,
            limits: model_limits(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut exec,
    )
    .expect("ring producer runs");
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(mut certificate),
        ..
    } = outcome
    else {
        panic!("ring producer must return a closure proof");
    };
    let claim = fsl_replay::node_occurrence(node);
    let request = CertificateRequest {
        subject: fsl_replay::checked_subject(&simulation(&world), Vec::new())
            .expect("ring subject names its checked package"),
        temporal_clock_selections: &[],
        item: fsl_replay::CheckItem::Clause { claim: &claim },
        package_provision: Ok(Some(package_provision(&world))),
        smt_encoding: Default::default(),
    };
    let mut check = |certificate: &_| {
        fsl_replay::check_closure(&request, certificate, &model_limits(), &mut exec)
    };
    assert!(matches!(
        check(&certificate),
        Ok(TemporalCertificateCheck::Accepted)
    ));
    assert_eq!(
        certificate.states.len(),
        4,
        "one carried state per ring value"
    );
    match mutation {
        0 => return,
        1 => {
            certificate.states.remove(index % certificate.states.len());
        }
        2 => certificate.states.reverse(),
        3 => certificate
            .states
            .truncate(index % certificate.states.len()),
        4 => certificate
            .states
            .push(certificate.states[index % certificate.states.len()].clone()),
        _ => unreachable!("bounded mutation"),
    }
    let verdict = check(&certificate);
    if mutation == 1 || mutation == 3 {
        assert!(
            matches!(verdict, Ok(TemporalCertificateCheck::Rejected(_))),
            "missing reached state: {verdict:?}"
        );
    }
}

fn base_model(package: &str, body: &str) -> Model {
    Model {
        package: package.to_owned(),
        object: "Call".to_owned(),
        population: "calls".to_owned(),
        symmetric: false,
        integers: vec![("Phase".to_owned(), 0, 1)],
        fields: vec![("phase".to_owned(), format!("ix://{package}/Phase"))],
        operations: Vec::new(),
        profiles: "profile inf = \"filament.temporal.infinite-trace/v1\";\n".to_owned(),
        body: body.to_owned(),
        objects: vec![("c".to_owned(), vec![("phase".to_owned(), 0)])],
        unrelated: 0,
    }
}

fn zone(mutation: u8, index: usize) {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut exec = crate::route::root(&bounds);
    let mut model = base_model("bench/certificate-zone", "dimension Time;\n\
        unit ms : Time = rational(1, 1);\n\
        time M dense unit ms;\n\
        pre Ready using v on M::Call::send { self.phase = 0 and self.x >= 1 ms }\n\
        post Sent using v on M::Call::send { self.phase = 1 and self.x = 0 ms }\n\
        time invariant Deadline when { self.phase = 0 } { self.x <= 2 ms }\n\
        temporal Safe using inf over (c: M::Call) clock \"model-steps\" on origin { always holds(c.phase <= 1) }\n");
    model
        .profiles
        .push_str("profile t = \"filament.temporal.complete/v1\";\n");
    // Clocks are symbolic: current timed fixtures omit them from snapshots.
    model
        .fields
        .push(("x".to_owned(), "ix://filament/native/Clock".to_owned()));
    model.operations.push(Operation {
        name: "send".to_owned(),
        parameters: Vec::new(),
        modifies: vec!["phase".to_owned(), "x".to_owned()],
    });
    let world = World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .expect("timed seed checks");
    let system = ModelSystem::new(simulation(&world), &mut exec).expect("timed subject admits");
    let clock_limit = NonZeroU64::new(1).expect("one clock");
    let timed = TimedSystem::with_max_clocks(&system, "M", clock_limit, &exec)
        .expect("one-clock timed reading");
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .first()
        .expect("safety clause");
    let letters = system
        .clause_letters(node, &mut exec)
        .expect("timed letters");
    let outcome = check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: "c",
                kind: ObligationKind::Authored(fsl_replay::node_occurrence(node)),
                reductions: Default::default(),
            },
            limits: ZoneCheckLimits {
                max_symbolic_states: 64,
                max_symbolic_transitions: 256,
                max_automaton_states: 16,
                max_zone_bytes: DOCUMENT_BYTES,
                max_check_work: None,
            },
            reductions: &Default::default(),
        },
        &mut exec,
    )
    .expect("zone producer runs");
    let ZoneCheckOutcome::Holds { certificate, .. } = outcome else {
        panic!("safe timed seed has a divergent quiescent state");
    };
    let mut certificate = *certificate;
    let provision = package_provision(&world);
    let mut check =
        |certificate: &fsl_replay::StoredZoneCertificate<ItemObligation<&'static str>>| {
            let certificate =
                fsl_replay::read_stored_certificate(certificate, &exec).expect("a matrix");
            fsl_replay::check_zone_certificate(
                ZoneCertificateRequest {
                    identity: system.identity_limits(),
                    subject: fsl_replay::checked_subject(&simulation(&world), Vec::new())
                        .expect("zone subject names its checked package"),
                    package_provision: Ok(Some(&provision)),
                    model: "M",
                    max_clocks: clock_limit,
                    item: CertifiedItem::Clause {
                        claim: fsl_replay::node_occurrence(node),
                    },
                },
                &certificate.obligation,
                &certificate,
                CertificateCheckLimits {
                    max_certificate_edges: 256,
                    max_certificate_bytes: DOCUMENT_BYTES,
                    max_automaton_states: 16,
                    ..Default::default()
                },
                &mut exec,
            )
        };
    assert!(matches!(
        check(&certificate),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
    assert_eq!(
        certificate.lu_bounds.upper,
        vec![Some(Integer::from(2_i64))],
        "exact upper bound from Deadline"
    );
    match mutation {
        0 => return,
        1 => certificate.lu_bounds.upper[0] = Some(Integer::one()),
        2 => certificate.edges.reverse(),
        3 => certificate.nodes.truncate(index % certificate.nodes.len()),
        4 => {
            let at = index % certificate.edges.len();
            certificate.edges[at].to = index;
        }
        _ => unreachable!("bounded mutation"),
    }
    let verdict = check(&certificate);
    if mutation == 1 {
        assert!(matches!(
            verdict,
            Ok(ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::Malformed,
                at: CertificateLocus::CertificateMember(CertificateMember::Bounds),
            }))
        ));
    }
}

fn document_limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: DOCUMENT_BYTES,
        storage_bytes: 256 * 1024,
        states: 16,
        edges: 16,
        scalar_bits: 64,
        state_edge_visits: 1_000_000,
    }
}

#[implements("FR-201-AC-9", "FR-201-AC-10")]
fn probability(mutation: u8, index: usize, byte: u8) {
    let model = base_model("bench/certificate-probability", "probabilistic Same using inf on M under every scheduler on origin { probability >= 0.5 [ eventually holds(true) ] }\n");
    let world = World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .expect("probability seed checks");
    let simulation = simulation(&world);
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let mut exec = crate::route::root(&bounds);
    let system =
        ModelSystem::new(simulation.clone(), &mut exec).expect("probability subject admits");
    let initial = system
        .try_initial(&mut exec)
        .expect("probability initial states build");
    assert_eq!(initial.len(), 1, "one terminal initial state");
    let model_key = system
        .state_key(&initial[0], Default::default(), &exec)
        .expect("complete model key")
        .0;
    let root = fsl_replay::model_state_product_key(None, &model_key).expect("complete unbound key");
    let claims = world.package.checked().probabilistic_model().claims();
    assert_eq!(claims.len(), 1);
    let claim = claims[0]
        .occurrence()
        .expect("assembled probability claim occurrence");
    let item = fsl_package::ObligationIdentity::from_claim_occurrence(claim)
        .expect("current claim identity");
    let checker = ProbabilityCheckSubject::from_checked(
        &world.package,
        ProbabilitySubjectInput {
            packages: simulation.packages,
            snapshots: simulation.snapshots,
            initial: simulation.initial,
            universes: simulation.universes,
            limits: simulation.limits,
        },
        &mut exec,
    )
    .expect("checker independently admits its subject");
    let mut document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: item.clone(),
        targets: vec![root.clone()],
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Minimum,
        timed: None,
        values: vec![ExactProbabilityValue {
            state: root.clone(),
            value: bounded_rational(Integer::one(), Integer::one()),
        }],
        ranking: vec![(root, 0)],
        policy: None,
    };
    let write = |document: &_| {
        fsl_replay::write_probability_certificate(document, document_limits(), &Cancel::new())
            .expect("shared canonical writer")
    };
    let mut bytes = write(&document);
    let check = |bytes: &[u8]| {
        checker.check_document(claims, &item, bytes, document_limits(), &Cancel::new())
    };
    let control = check(&bytes);
    assert!(
        matches!(control, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "genuine probability control must accept: {control:?}"
    );
    let decoded =
        fsl_replay::read_probability_certificate(&bytes, document_limits(), &Cancel::new())
            .expect("canonical read");
    assert_eq!(decoded, document);
    assert_eq!(write(&decoded), bytes, "closed profile roundtrip");
    match mutation {
        0 => return,
        1 => {
            document.values[0].value = bounded_rational(Integer::zero(), Integer::one());
            bytes = write(&document);
        }
        2 => bytes.reverse(),
        3 => bytes.truncate(index % bytes.len()),
        4 => {
            let at = index % bytes.len();
            bytes[at] = byte;
        }
        _ => unreachable!("bounded mutation"),
    }
    let verdict = check(&bytes);
    if mutation == 1 {
        assert!(
            matches!(verdict, Ok(ExactProbabilityCertificateCheck::Rejected(_))),
            "target value must equal one: {verdict:?}"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-282-AC-5", "FR-201-AC-9")]
    fn an_unmutated_certificate_is_accepted() {
        for route in 0..3 {
            fuzz(&[route, 0]);
        }
    }

    #[test]
    #[trace("FR-245-AC-2", "FR-245-AC-7")]
    fn a_certificate_with_one_changed_bound_is_refused() {
        fuzz(&[1, 1]);
    }

    #[test]
    #[trace("FR-282-AC-5")]
    fn every_removed_closure_state_is_rejected() {
        for index in 0..4 {
            fuzz(&[0, 1, index]);
        }
    }

    #[test]
    #[trace("FR-201-AC-10")]
    fn a_changed_target_probability_is_rejected() {
        fuzz(&[2, 1]);
    }

    #[test]
    #[trace("FR-282-AC-5", "FR-245-AC-2", "FR-201-AC-9", "FR-201-AC-10")]
    fn bounded_mutations_reach_each_checker() {
        for route in 0..3 {
            for mutation in 0..5 {
                fuzz(&[route, mutation, 255, 255]);
            }
        }
    }
}
