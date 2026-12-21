// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-163: HP-1 certificates checked independently of retained engine graphs.

use filament_checked::model::hyper::CheckedModelRelation;
use crate::route::TestRoot;
use filament_exact::Cancel;
use fsl_analyze::model_check::{
    check_model_relation, ModelRelationCheckRequest, ModelRelationOutcome,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{StateKey, TransitionSystem};
use fsl_package::CheckedPackage;
use fsl_replay::settle::TerminalRecordSettlement;
use fsl_replay::{
    check_product_closure, settle_hyper_check, CertificateLocus, CertificateRule, Certification,
    HyperOutcome, HyperSubjectClosure, IncompleteCause, ModelCheckLimit, ModelCheckLimits,
    ProductClosure, ProductClosureCertificate, ProductClosureCheck, ProductClosureRelationBytes,
    ProductClosureRequest, ProofBasis, RunStats, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};

use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef};
use ix_trace_rs::trace;

use crate::certificate_rejection_support::{state_locus, written_cause};
use crate::counter::UNLIMITED;
use crate::hyper_world::{self, Vault};
use crate::provider_schema_support::{assert_valid, provider_definition};
use crate::relation_claims_support::{
    initial_world, package_and_relation, package_and_relation_with_document,
    step_with_result_document, subjects, DETERMINISTIC,
};

mod false_claim;

struct Fixture {
    package: CheckedPackage,
    packages: ModelPackageInput,
    snapshots: DocumentProvision,
    initial: Vec<DocumentRef>,
}

impl Fixture {
    fn new(vault: Vault, text: &str) -> Self {
        Self::from_checked(package_and_relation(vault, text))
    }

    fn from_checked(
        (package, _, document): (
            CheckedPackage,
            (
                crate::relation_claims_support::PackageOwnedRelation,
                fsl_semantics::source::RelationFacts,
            ),
            Vec<u8>,
        ),
    ) -> Self {
        Self::from_parts(package, document)
    }

    /// The package's one checked model relation.
    fn relation(&self) -> &CheckedModelRelation {
        &self.package.checked().step_relations()[0]
    }

    fn from_parts(package: CheckedPackage, document: Vec<u8>) -> Self {
        let (packages, snapshots, initial) = initial_world(&document);
        Self {
            package,
            packages,
            snapshots,
            initial,
        }
    }

    fn subjects(&self) -> Vec<fsl_eval::model_subject::ModelSubject<'_>> {
        let subject = subjects(
            &self.package,
            &self.packages,
            &self.snapshots,
            &self.initial,
        )
        .remove(0);
        self.relation()
            .aliases()
            .iter()
            .map(|_| fsl_eval::model_subject::ModelSubject {
                simulation: subject.simulation.clone(),
                proof_bounds: subject.proof_bounds.iter().map(FixtureCheckedCopy::fixture_copy).collect(),
            })
            .collect()
    }

    fn proof(&self, limits: ModelCheckLimits) -> ProductClosureCertificate {
        let outcome = check_model_relation(
            ModelRelationCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                relation: self.relation(),
                package: &self.package,
                subjects: self.subjects(),
                limits,
                max_depth: None,
            },
            &mut TestRoot::with_limits(UNLIMITED, &Cancel::new()).exec(),
        )
        .expect("relation search admits");
        let ModelRelationOutcome::Holds { certificate, .. } = outcome else {
            panic!("expected holding search: {outcome:?}");
        };
        certificate
    }

    fn checked_subject(&self) -> fsl_replay::CheckedProductSubject<'_> {
        fsl_replay::CheckedProductSubject {
            subjects: self
                .subjects()
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.iter().map(FixtureCheckedCopy::fixture_copy).collect())
                        .expect("the subject retains its checked owner")
                })
                .collect(),
            claim: self.package.checked().step_relations()[0]
                .occurrence()
                .expect("the authored relation occurrence")
                .clone(),
            position_limit: u64::MAX,
        }
    }

    fn check(
        &self,
        proof: &ProductClosureCertificate,
        limits: ModelCheckLimits,
    ) -> Result<ProductClosureCheck, fsl_replay::ProductClosureRefusal> {
        check_product_closure(
            &ProductClosureRequest {
                subject: self.checked_subject(),
            },
            proof,
            &limits,
            &mut TestRoot::new().exec(),
        )
    }

    fn settle(
        &self,
        proof: ProductClosureCertificate,
        limits: ModelCheckLimits,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> fsl_replay::HyperRecord {
        let cancel = Cancel::new();
        let request = fsl_replay::HyperSettlementRequest {
            replay: fsl_replay::HyperReplayRequest {
                subject: self.checked_subject(),
                instance: Vec::new(),
                meter: UNLIMITED,
                identity: limits.identity,
                max_witness_set: limits.max_witness_set,
                max_states: u64::try_from(limits.limits.max_states)
                    .expect("fixture state bound fits u64"),
                cancel: &cancel,
            },
            limits,
            requested: &[ModelCheckLimit::MaxRelationTuples],
        };
        settle_hyper_check(
            HyperOutcome::Holds {
                certificates: vec![proof],
                stats: RunStats::default(),
            },
            &request,
            output_owner,
            &mut TestRoot::with_limits(UNLIMITED, &cancel).exec(),
        )
        .expect("certificate settles")
    }

    fn initial_keys(&self) -> Vec<StateKey> {
        let subjects = self.subjects();
        let root = TestRoot::new();
        let mut exec = root.exec();
        let system = ModelSystem::for_alias(
            subjects[0].simulation.clone(),
            &self.relation().aliases()[0],
            &mut exec,
        )
        .expect("model admits");
        let mut keys: Vec<_> = system
            .try_initial(&mut exec)
            .expect("the fixture native initial domain constructs")
            .iter()
            .map(|state| {
                system
                    .state_key(
                        state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &exec,
                    )
                    .expect("state key")
                    .1
            })
            .collect();
        keys.sort();
        keys.dedup();
        keys
    }
}

fn closure(proof: &ProductClosureCertificate) -> &[HyperSubjectClosure] {
    match &proof.closure {
        ProductClosure::Relation(subjects) => subjects,
        ProductClosure::Product(_) => panic!("expected HP-1 closure"),
    }
}

fn closure_mut(proof: &mut ProductClosureCertificate) -> &mut Vec<HyperSubjectClosure> {
    match &mut proof.closure {
        ProductClosure::Relation(subjects) => subjects,
        ProductClosure::Product(_) => panic!("expected HP-1 closure"),
    }
}

fn assert_state_rejection(
    fixture: &Fixture,
    proof: &ProductClosureCertificate,
    rule: CertificateRule,
    key: &StateKey,
) {
    let result = fixture
        .check(proof, ModelCheckLimits::default())
        .expect("state defect has a certificate verdict");
    let ProductClosureCheck::Rejected(rejection) = result else {
        panic!("expected rejected state certificate");
    };
    assert_eq!(rejection.rule, rule);
    assert!(matches!(&rejection.at, CertificateLocus::HyperState(actual) if actual == key));
    let wire = serde_json::to_value(&rejection.at).expect("state rejection serializes");
    assert_eq!(wire.as_object().expect("state locus object").len(), 1);
    assert_eq!(
        wire["states"].as_array().expect("actual state keys").len(),
        1
    );
}

#[trace("FR-163-AC-1", "FR-163-AC-10", "FR-182-AC-17")]
#[test]
fn hp1_det_certificate_is_deterministic_and_independently_certified() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    let repeated = fixture.proof(ModelCheckLimits::default());
    assert_eq!(
        proof.relation_bytes().expect("HP-1 JCS"),
        repeated.relation_bytes().expect("repeated HP-1 JCS")
    );
    let [subject] = closure(&proof) else {
        panic!("one shared alias closure");
    };
    assert_eq!(subject.alias, "V");
    assert_eq!(subject.states.len(), 4);
    assert!(subject.states.windows(2).all(|pair| pair[0] < pair[1]));
    assert_eq!(
        subject
            .executions
            .iter()
            .map(|execution| execution.execution.as_str())
            .collect::<Vec<_>>(),
        ["x", "y"]
    );
    assert_eq!(subject.executions[0].transitions.len(), 8);
    assert_eq!(subject.executions[1].transitions.len(), 8);
    let wire: serde_json::Value =
        serde_json::from_slice(&proof.relation_bytes().expect("certificate bytes"))
            .expect("JSON certificate");
    assert_eq!(
        wire["closure"]
            .as_array()
            .expect("same one-alias sequence")
            .len(),
        1
    );
    assert!(wire["closure"][0].get("automaton_state").is_none());
    // The certificate's edges keep the bare StateKey spelling of its
    // `states`; only a rejection locus writes State objects.
    let edge = &wire["closure"][0]["executions"][0]["transitions"][0];
    let expected = &subject.executions[0].transitions[0];
    assert_eq!(edge["pre_state"], state_locus(&expected.pre_state)["key"]);
    assert_eq!(edge["post_state"], state_locus(&expected.post_state)["key"]);
    assert!(matches!(
        fixture
            .check(&proof, ModelCheckLimits::default())
            .expect("independent check"),
        ProductClosureCheck::Accepted
    ));
    let record = fixture.settle(proof, ModelCheckLimits::default(), &mut output_admission);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
    assert!(record.counterexample().is_none());
    assert_eq!(record.certificates().len(), 1);
}

#[trace("FR-163-AC-10")]
#[test]
fn hp1_state_mismatches_name_the_actual_missing_or_extra_key() {
    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    let initial = fixture.initial_keys();
    let mut missing = proof.clone();
    closure_mut(&mut missing)[0]
        .states
        .retain(|key| key != &initial[0]);
    assert_state_rejection(
        &fixture,
        &missing,
        CertificateRule::InitialMissing,
        &initial[0],
    );
    let noninitial = closure(&proof)[0]
        .states
        .iter()
        .find(|key| !initial.contains(key))
        .expect("reachable noninitial state")
        .clone();
    let mut missing = proof.clone();
    closure_mut(&mut missing)[0]
        .states
        .retain(|key| key != &noninitial);
    assert_state_rejection(
        &fixture,
        &missing,
        CertificateRule::SuccessorMissing,
        &noninitial,
    );
    let extra = StateKey::from_canonical_bytes(b"null".to_vec());
    let mut added = proof.clone();
    closure_mut(&mut added)[0].states.push(extra.clone());
    closure_mut(&mut added)[0].states.sort();
    assert_state_rejection(&fixture, &added, CertificateRule::Malformed, &extra);
    for extra in [
        StateKey::from_canonical_bytes(Vec::new()),
        StateKey::from_canonical_bytes(b"zz".to_vec()),
    ] {
        let mut mixed = missing.clone();
        closure_mut(&mut mixed)[0].states.push(extra.clone());
        closure_mut(&mut mixed)[0].states.sort();
        let (rule, first) = if extra < noninitial {
            (CertificateRule::Malformed, &extra)
        } else {
            (CertificateRule::SuccessorMissing, &noninitial)
        };
        assert_state_rejection(&fixture, &mixed, rule, first);
        closure_mut(&mut mixed)[0]
            .states
            .retain(|key| key != &initial[0]);
        assert_state_rejection(
            &fixture,
            &mixed,
            CertificateRule::InitialMissing,
            &initial[0],
        );
    }
}

#[trace("FR-163-AC-10")]
#[test]
fn hp1_closed_unreachable_superset_is_rejected_at_its_least_extra_state() {
    let reachable = Fixture::new(Vault::Secure, DETERMINISTIC).proof(ModelCheckLimits::default());
    let fixture = Fixture::new(
        Vault::Custom("post Step using v on V::Vault::step { self.l = 0 }\n"),
        DETERMINISTIC,
    );
    let mut proof = fixture.proof(ModelCheckLimits::default());
    let extra = closure(&reachable)[0]
        .states
        .iter()
        .filter(|key| !closure(&proof)[0].states.contains(key))
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        extra.len(),
        2,
        "states with l=1 are valid but unreachable when every step writes l=0"
    );
    closure_mut(&mut proof)[0]
        .states
        .extend(extra.iter().cloned());
    closure_mut(&mut proof)[0].states.sort();
    assert_state_rejection(&fixture, &proof, CertificateRule::Malformed, &extra[0]);
}

#[trace("FR-163-AC-10")]
#[test]
fn hp1_unsorted_and_duplicate_states_fail_before_recomputation() {
    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    for duplicate in [false, true] {
        let mut malformed = proof.clone();
        let states = &mut closure_mut(&mut malformed)[0].states;
        if duplicate {
            states.insert(1, states[0].clone());
        } else {
            states.swap(0, 1);
        }
        let offending = states[1].clone();
        let limits = ModelCheckLimits {
            limits: fsl_eval::simulation::ExplorationLimits::default().with_max_states(0),
            ..ModelCheckLimits::default()
        };
        let ProductClosureCheck::Rejected(rejection) = fixture
            .check(&malformed, limits)
            .expect("malformed before budget")
        else {
            panic!("malformed certificate is rejected before budget");
        };
        assert_eq!(rejection.rule, CertificateRule::Malformed);
        assert!(matches!(rejection.at, CertificateLocus::HyperState(key) if key == offending));
    }
}

#[trace("FR-163-AC-13", "FR-184-AC-3", "FR-184-AC-4", "FR-182-AC-17")]
#[test]
fn hp1_checker_owns_its_tuple_allowance_and_names_first_unpaid_tuple() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let exec = root.exec();

    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let limits = ModelCheckLimits {
        max_relation_tuples: 64,
        ..ModelCheckLimits::default()
    };
    let proof = fixture.proof(limits);
    assert!(matches!(
        fixture.check(&proof, limits).expect("own 64 tuples"),
        ProductClosureCheck::Accepted
    ));
    assert!(matches!(
        fixture.check(&proof, limits).expect("fresh 64 tuples"),
        ProductClosureCheck::Accepted
    ));
    let tight = ModelCheckLimits {
        max_relation_tuples: 63,
        ..limits
    };
    let engine_stop = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: fixture.relation(),
            package: &fixture.package,
            subjects: fixture.subjects(),
            limits: tight,
            max_depth: None,
        },
        &mut TestRoot::with_limits(UNLIMITED, &Cancel::new()).exec(),
    )
    .expect("engine 63-tuple allowance");
    let ModelRelationOutcome::Stopped { count, stats, .. } = engine_stop else {
        panic!("engine must stop before tuple 64");
    };
    assert_eq!(count, Some(64));
    assert_eq!(stats.relation_tuples, 63);
    let ProductClosureCheck::Stopped {
        cause,
        tuple: Some(tuple),
    } = fixture.check(&proof, tight).expect("named tuple stop")
    else {
        panic!("expected first unpaid tuple");
    };
    assert!(matches!(
        &cause,
        IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxRelationTuples,
            value: 63,
            required: None,
        }
    ));
    assert_eq!(tuple.count, 64);
    let false_at_last = Fixture::new(Vault::Secure,
        "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { not (pre(x.self.h) = 1 and pre(x.self.l) = 1 and x.i = 1 and pre(y.self.h) = 1 and pre(y.self.l) = 1 and y.i = 1) }");
    assert!(matches!(
        false_at_last
            .check(&proof, tight)
            .expect("last tuple unpaid"),
        ProductClosureCheck::Stopped { tuple: Some(_), .. }
    ));
    let ProductClosureCheck::Rejected(last) = false_at_last
        .check(&proof, limits)
        .expect("last tuple paid")
    else {
        panic!("the 64th tuple must actually be evaluated under allowance 64");
    };
    assert_eq!(last.rule, CertificateRule::ViolatingMember);
    assert!(
        matches!(last.at, CertificateLocus::HyperTransitionTuple(actual) if actual == tuple.first_unpaid)
    );
    let executions = &closure(&proof)[0].executions;
    assert_eq!(
        tuple.first_unpaid.transitions,
        [
            executions[0].transitions[7].clone(),
            executions[1].transitions[7].clone()
        ]
    );
    let record = fixture.settle(proof.clone(), tight, &mut output_admission);
    let (
        Some(IncompleteCause::LimitReached {
            limit,
            value,
            required,
        }),
        IncompleteCause::LimitReached {
            limit: expected_limit,
            value: expected_value,
            required: expected_required,
        },
    ) = (record.value().incomplete_cause(), &cause)
    else {
        panic!("both the checker and settlement preserve their exact limit stop");
    };
    assert_eq!(limit, expected_limit);
    assert_eq!(value, expected_value);
    assert_eq!(required, expected_required);
    assert_eq!(record.count(), Some(64));
    assert!(record.counterexample().is_none());
    assert!(record.certificates().is_empty());
    let (terminal, _) = fsl_replay::TerminalRecord::of_hyper(
        fsl_foundation::RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-1"),
        Box::new(record),
        root.bounds(),
        exec.builder(),
    )
    .expect("terminal record");
    let wire = fsl_replay::outcome::OutcomeItem::wire_from_terminal_using(
        &terminal,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(root.bounds(), exec.builder()),
    )
    .expect("settled cause wire");
    let text = wire.to_string();
    assert!(text.contains("model_check.max_relation_tuples"), "{text}");
    assert!(
        !text.contains("first_unpaid"),
        "checker-only tuple must not alter the cause: {text}"
    );
    let zero = ModelCheckLimits {
        max_relation_tuples: 0,
        ..limits
    };
    let ProductClosureCheck::Stopped {
        tuple: Some(first), ..
    } = fixture.check(&proof, zero).expect("zero allowance")
    else {
        panic!("zero allowance stops");
    };
    assert_eq!(first.count, 1);
    assert_eq!(
        first.first_unpaid.transitions,
        [
            executions[0].transitions[0].clone(),
            executions[1].transitions[0].clone()
        ]
    );
}

#[trace("FR-163-AC-11")]
#[test]
fn hp1_aliases_follow_declarations_and_edge_sequences_are_exact_inputs() {
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    let document = hyper_world::document(false, false);
    let text = "relation Ordered using v over (y: N::Vault::step, x: V::Vault::step, z: V::Vault::step) { true }";
    let unit = hyper_world::unit_text(None, Vault::Secure, false, text).replace(
        "function Noop",
        &format!("model N = \"{}\";\nfunction Noop", hyper_world::PACKAGE),
    );
    let graph = hyper_world::declarations(&[&document], &unit)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("two aliases check");
    let package = CheckedPackage::link(graph);
    let fixture = Fixture::from_parts(package, document);
    assert_eq!(fixture.relation().aliases(), ["V", "N"]);
    let proof = fixture.proof(ModelCheckLimits::default());
    let entries = closure(&proof);
    assert_eq!(
        entries
            .iter()
            .map(|entry| entry.alias.as_str())
            .collect::<Vec<_>>(),
        ["V", "N"]
    );
    assert_eq!(
        entries[0]
            .executions
            .iter()
            .map(|entry| entry.execution.as_str())
            .collect::<Vec<_>>(),
        ["x", "z"]
    );
    assert_eq!(entries[1].executions[0].execution, "y");
    assert_eq!(
        entries[0].states, entries[1].states,
        "equal keys retain two separate alias entries"
    );
    assert!(matches!(
        fixture
            .check(&proof, ModelCheckLimits::default())
            .expect("two independent alias closures"),
        ProductClosureCheck::Accepted
    ));
    let mut simultaneous = proof.clone();
    let extra = StateKey::from_canonical_bytes(b"zz".to_vec());
    closure_mut(&mut simultaneous)[0].states.push(extra.clone());
    let initials = fixture.initial_keys();
    let missing = closure(&simultaneous)[1]
        .states
        .iter()
        .find(|key| !initials.contains(key))
        .expect("second alias noninitial")
        .clone();
    closure_mut(&mut simultaneous)[1]
        .states
        .retain(|key| key != &missing);
    assert_state_rejection(&fixture, &simultaneous, CertificateRule::Malformed, &extra);
    for defect in 0..11 {
        let mut altered = proof.clone();
        let entries = closure_mut(&mut altered);
        match defect {
            0 => {
                entries.pop();
            }
            1 => {
                entries[1] = entries[0].clone();
            }
            2 => {
                let mut extra = entries[0].clone();
                extra.alias = "Third".to_owned();
                entries.push(extra);
            }
            3 => entries.swap(0, 1),
            4 => {
                entries[0].executions.pop();
            }
            5 => entries[0].executions.swap(0, 1),
            6 => {
                entries[0].executions[1] = entries[0].executions[0].clone();
            }
            7 => {
                entries[0].executions[0].transitions.pop();
            }
            8 => entries[0].executions[0].transitions.swap(0, 1),
            9 => {
                let edge = entries[0].executions[0].transitions[0].clone();
                entries[0].executions[0].transitions.push(edge);
            }
            10 => entries[0].executions[0].transitions[0].post_state = StateKey::default(),
            _ => unreachable!(),
        }
        assert!(
            matches!(
                fixture.check(&altered, ModelCheckLimits::default()),
                Err(fsl_replay::ProductClosureRefusal::Input(_))
            ),
            "input defect {defect} must not produce a certificate verdict"
        );
    }
}

/// The written tuple rejection `cause` against FSpec FR-331's schema: the
/// tuple, its State objects with bare state strings refused, and each edge's
/// transition identity with its operation as written.
fn assert_tuple_conforms(cause: serde_json::Value) {
    let tuple = provider_definition("HyperTransitionTupleLocus");
    let rejected = provider_definition("CertificateRejected");
    assert_valid(&tuple, &cause["at"], "the transition tuple locus");
    assert_valid(&rejected, &cause, "the transition tuple rejection");
    for member in ["pre_state", "post_state"] {
        let mut bare = cause.clone();
        let state = &mut bare["at"]["transitions"][0][member];
        *state = state["key"].take();
        assert!(!rejected.is_valid(&bare), "{bare}");
    }
}

#[trace("FR-163-AC-6", "FR-163-AC-12")]
#[test]
fn hp1_false_and_undefined_rejections_keep_complete_first_tuples() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let exec = root.exec();
    const NONDETERMINISTIC: &str =
        "post Step using v on V::Vault::step { self.l = i or self.l = 1 - i }\n";
    let true_text = "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { true }";
    for (vault, rejected_body, rule, spelled) in [
        (
            Vault::Custom(NONDETERMINISTIC),
            DETERMINISTIC,
            CertificateRule::ViolatingMember,
            "violating-member",
        ),
        (
            Vault::Secure,
            "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { 1 mod x.i >= y.i }",
            CertificateRule::UndefinedMember,
            "undefined-member",
        ),
    ] {
        let proof = Fixture::new(vault, true_text).proof(ModelCheckLimits::default());
        let fixture = Fixture::new(vault, rejected_body);
        let ProductClosureCheck::Rejected(rejection) = fixture
            .check(&proof, ModelCheckLimits::default())
            .expect("body verdict")
        else {
            panic!("bad relation cannot certify");
        };
        assert_eq!(rejection.rule, rule);
        let CertificateLocus::HyperTransitionTuple(tuple) = &rejection.at else {
            panic!("body locus must retain edges");
        };
        let edges = &closure(&proof)[0].executions;
        let second = if rule == CertificateRule::ViolatingMember {
            1
        } else {
            0
        };
        assert_eq!(
            tuple.transitions,
            [
                edges[0].transitions[0].clone(),
                edges[1].transitions[second].clone()
            ]
        );
        if rule == CertificateRule::ViolatingMember {
            assert_eq!(
                tuple.transitions[0].pre_state,
                tuple.transitions[1].pre_state
            );
            assert_eq!(
                tuple.transitions[0].transition,
                tuple.transitions[1].transition
            );
            assert_ne!(
                tuple.transitions[0].post_state,
                tuple.transitions[1].post_state
            );
        }
        let wire = serde_json::to_value(&rejection.at).expect("complete tuple wire");
        assert_eq!(wire.as_object().expect("tuple object").len(), 1);
        let written = wire["transitions"].as_array().expect("labelled edges");
        assert_eq!(written.len(), tuple.transitions.len());
        for (edge, expected) in written.iter().zip(&tuple.transitions) {
            assert_eq!(edge.as_object().expect("edge object").len(), 4);
            assert_eq!(edge["pre_state"], state_locus(&expected.pre_state));
            assert_eq!(edge["post_state"], state_locus(&expected.post_state));
            assert_eq!(edge["transition"]["type"], "transition");
            // FSpec FR-181: a declaration identity is written as its `node` URI.
            let declared =
                serde_json::from_str::<serde_json::Value>(expected.transition.operation())
                    .ok()
                    .and_then(|identity| identity["node"].as_str().map(str::to_owned));
            assert_eq!(
                edge["transition"]["operation"],
                declared.unwrap_or_else(|| expected.transition.operation().to_owned())
            );
            assert!(edge["result"].is_null());
        }
        let record = fixture.settle(proof, ModelCheckLimits::default(), &mut output_admission);
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected { .. })
        ));
        let (terminal, _original) = fsl_replay::TerminalRecord::of_hyper(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-1"),
            Box::new(record),
            root.bounds(),
            exec.builder(),
        ).expect("the checked rejection retains its original cause for the writer");
        let cause = written_cause(terminal.into_value(), &mut output_admission);
        assert_eq!(
            cause,
            serde_json::json!({"type": "certificate-rejected", "rule": spelled, "at": wire})
        );
        assert_tuple_conforms(cause);
    }
}

#[trace("FR-163-AC-12")]
#[test]
fn hp1_coalesced_results_and_typed_null_remain_distinct() {
    let cancel = Cancel::new();
    let vault = Vault::Custom(
        "post Step using v on V::Vault::step { (result = 0 or result = 1) and self.l = 0 }\n",
    );
    let true_text = "relation Result using v over (x: V::Vault::step, y: V::Vault::step) { true }";
    let false_text = "relation Result using v over (x: V::Vault::step, y: V::Vault::step) { x.result = y.result }";
    let proof = Fixture::from_checked(package_and_relation_with_document(
        step_with_result_document(),
        vault,
        true_text,
    ))
    .proof(ModelCheckLimits::default());
    let fixture = Fixture::from_checked(package_and_relation_with_document(
        step_with_result_document(),
        vault,
        false_text,
    ));
    let checked = fixture
        .check(&proof, ModelCheckLimits::default())
        .expect("result check");
    let ProductClosureCheck::Rejected(rejection) = checked else {
        panic!("unequal results refute: {checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::ViolatingMember);
    let CertificateLocus::HyperTransitionTuple(tuple) = rejection.at else {
        panic!("complete result tuple");
    };
    let [first, second] = tuple.transitions.as_slice() else {
        panic!("two executions");
    };
    assert_eq!(first.pre_state, second.pre_state);
    assert_eq!(first.transition, second.transition);
    assert_eq!(first.post_state, second.post_state);
    assert_ne!(first.result, second.result);
    let wire = serde_json::to_value(&tuple).expect("typed result tuple");
    assert_eq!(
        wire["transitions"][0]["result"],
        serde_json::json!({"type":"integer","value":"0"})
    );
    assert_eq!(
        wire["transitions"][1]["result"],
        serde_json::json!({"type":"integer","value":"1"})
    );
    let mut absent = first.clone();
    absent.result = None;
    let mut null = absent.clone();
    null.result = Some(r#"{"type":"null"}"#.to_owned());
    assert_ne!(absent, null);
    assert_eq!(
        serde_json::to_value(absent).expect("absent result")["result"],
        serde_json::Value::Null
    );
    assert_eq!(
        serde_json::to_value(null).expect("typed null result")["result"],
        serde_json::json!({"type":"null"})
    );
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: fixture.relation(),
            package: &fixture.package,
            subjects: fixture.subjects(),
            limits: ModelCheckLimits::default(),
            max_depth: None,
        },
        &mut TestRoot::with_limits(UNLIMITED, &cancel).exec(),
    )
    .expect("result-sensitive engine run");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("all results must refute result equality");
    };
    assert_ne!(
        counterexample.traces[0].results.last(),
        counterexample.traces[1].results.last()
    );
    let replay = fsl_replay::replay_model_relation_tuple(
        &fsl_replay::HyperReplayRequest {
            subject: fixture.checked_subject(),
            instance: Vec::new(),
            meter: UNLIMITED,
            max_witness_set: fsl_replay::DEFAULT_MAX_WITNESS_SET,
            identity: Default::default(),
            max_states: u64::try_from(ModelCheckLimits::default().limits.max_states)
                .unwrap_or(u64::MAX),
            cancel: &cancel,
        },
        &counterexample,
        &mut TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("nonleast result edge replays");
    assert!(matches!(
        replay.observation(),
        fsl_replay::ModelTraceObservation::Reproduced {
            value: fsl_replay::ModelTraceValue::Truth(false),
            ..
        }
    ));
}

#[trace("FR-163-AC-12", "FR-179-AC-2")]
#[test]
fn hp1_result_expansion_keeps_all_results_and_ordinary_successors_stay_unchanged() {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let fixture = Fixture::from_checked(package_and_relation_with_document(
        step_with_result_document(),
        Vault::Custom(
            "post Step using v on V::Vault::step { (result = 0 or result = 1) and self.l = 0 }\n",
        ),
        "relation Result using v over (x: V::Vault::step, y: V::Vault::step) { true }",
    ));
    let subjects = fixture.subjects();
    let system =
        ModelSystem::for_alias(subjects[0].simulation.clone(), "V", &mut exec).expect("result-bearing system");
    let state = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let ordinary = system.successors(&state, &mut exec).expect("ordinary successors");
    let all = system
        .relation_successors(&state, &mut exec)
        .expect("all result successors");
    assert_eq!(
        ordinary.successors.len(),
        2,
        "one least satisfying result per argument in the ordinary state graph"
    );
    assert_eq!(
        all.successors.len(),
        4,
        "two satisfying results per argument are distinct HP-1 edges"
    );
    for (transition, post) in &ordinary.successors {
        let matching: Vec<_> = all
            .successors
            .iter()
            .filter(|(edge, candidate)| {
                &edge.transition == transition
                    && system
                        .state_key(
                            candidate,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec,
                        )
                        .expect("post key")
                        .1
                        == system
                            .state_key(
                                post,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &exec,
                            )
                            .expect("ordinary post key")
                            .1
            })
            .collect();
        assert_eq!(matching.len(), 2);
        assert_ne!(matching[0].0.result, matching[1].0.result);
        assert_eq!(
            post.reached_by()
                .expect("ordinary effect")
                .result
                .as_deref(),
            Some(r#"{"type":"integer","value":"0"}"#)
        );
    }
    assert_eq!(
        system
            .successors(&state, &mut exec)
            .expect("ordinary after all-results expansion")
            .successors
            .len(),
        2
    );
    let mut denied = subjects[0].simulation.clone();
    denied.limits.expansion.max_candidates = 2;
    let denied = ModelSystem::for_alias(denied, "V", &mut exec).expect("bounded result system");
    assert!(
        matches!(
            denied.relation_successors(&state, &mut exec),
            Err(fsl_eval::simulation::ExpansionStop {
                allocation_requested: None,
                limit: Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates),
                ..
            })
        ),
        "a partially enumerated result set must stop without returning success"
    );
}

#[trace("FR-163-AC-4", "FR-182-AC-17")]
#[test]
fn hp1_checker_state_transition_and_cancellation_stops_never_certify() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    for (limit, states, transitions) in [
        (ModelCheckLimit::MaxStates, 1, 100),
        (ModelCheckLimit::MaxTransitions, 100, 1),
    ] {
        let limits = ModelCheckLimits {
            limits: fsl_eval::simulation::ExplorationLimits {
                max_states: states,
                max_transitions: transitions,
            },
            ..ModelCheckLimits::default()
        };
        let ProductClosureCheck::Stopped {
            cause:
                IncompleteCause::LimitReached {
                    limit: checked_limit,
                    value,
                    required,
                },
            tuple,
        } = fixture.check(&proof, limits).expect("graph limit")
        else {
            panic!("the graph checker preserves the exact stopped row");
        };
        assert_eq!(checked_limit, limit);
        assert_eq!(value, 1);
        assert_eq!(required, None);
        assert!(tuple.is_none());
        let record = fixture.settle(proof.clone(), limits, &mut output_admission);
        let Some(IncompleteCause::LimitReached {
            limit: actual_limit,
            value,
            required,
        }) = record.value().incomplete_cause()
        else {
            panic!("the settlement retains the exact graph stop");
        };
        assert_eq!(*actual_limit, limit);
        assert_eq!(*value, 1);
        assert_eq!(*required, None);
        assert_eq!(record.count(), None);
        assert!(record.counterexample().is_none());
    }
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let cancelled_root = TestRoot::with_cancel(&cancel);
    let result = check_product_closure(
        &ProductClosureRequest {
            subject: fixture.checked_subject(),
        },
        &proof,
        &ModelCheckLimits::default(),
        &mut cancelled_root.exec(),
    )
    .expect("cancellation result");
    let ProductClosureCheck::Stopped {
        cause: IncompleteCause::Stopped { stop },
        tuple,
    } = result
    else {
        panic!("cancellation must not certify the product closure");
    };
    assert_eq!(
        stop.cause,
        fsl_foundation::stop_record::StopCause::Cancelled
    );
    assert!(tuple.is_none(), "cancellation has no partially checked tuple");
    assert_eq!(
        cancelled_root.bounds().cancel().cause(),
        Some(filament_exact::CancelCause::Requested),
        "the stop retains the caller's cancellation provenance"
    );
}

/// The source adapter and the source-free request enter the same EN-1 search.
#[trace("FR-179-AC-1")]
#[test]
fn hp1_relation_port_preserves_search_and_undefined_outcomes() {
    use fsl_analyze::model_check::{check_model_relation_input, ModelRelationInput};
    use fsl_eval::simulation::model::ModelRelationDescriptor;

    for text in [
        DETERMINISTIC,
        "relation Det using v over (x: V::Vault::step, y: V::Vault::step) { 1 mod x.i >= y.i }",
    ] {
        let fixture = Fixture::new(Vault::Secure, text);
        let relation = ModelRelationDescriptor::of_source(
            &fixture.package,
            fixture.relation(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package owns the checked relation");
        assert_eq!(relation.aliases(), fixture.relation().aliases());
        let executions: Vec<_> = fixture
            .relation()
            .executions()
            .iter()
            .map(|execution| (execution.alias().to_owned(), execution.operation().clone()))
            .collect();
        assert_eq!(relation.executions(), executions.as_slice());
        let source = check_model_relation(
            ModelRelationCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                relation: fixture.relation(),
                package: &fixture.package,
                subjects: fixture.subjects(),
                limits: ModelCheckLimits::default(),
                max_depth: None,
            },
            &mut TestRoot::with_limits(UNLIMITED, &Cancel::new()).exec(),
        )
        .expect("the original source request admits");
        let through_port = check_model_relation_input(
            ModelRelationInput {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                relation: &relation,
                evaluator: &fixture.package,
                subjects: fixture.subjects(),
                limits: ModelCheckLimits::default(),
                max_depth: None,
            },
            &mut TestRoot::with_limits(UNLIMITED, &Cancel::new()).exec(),
        )
        .expect("the descriptor request admits");
        assert_eq!(through_port, source);
        match through_port {
            ModelRelationOutcome::Holds { stats, .. } => assert_eq!(stats.relation_tuples, 64),
            ModelRelationOutcome::Refuted { counterexample, .. } => assert!(matches!(
                counterexample.kind,
                fsl_replay::HyperCounterexampleKind::Undefined(_)
            )),
            other => panic!("expected holding or undefined relation, got {other:?}"),
        }
    }
}

/// The independent checker keeps its own tuple allowance through the port.
#[trace("FR-163-AC-10", "FR-163-AC-13", "FR-184-AC-4")]
#[test]
fn hp1_relation_port_preserves_certificate_rejection_and_fresh_budget() {
    use fsl_replay::{check_model_relation_closure, ModelRelationClosureRequest};

    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    let root = TestRoot::new();
    let mut exec = root.exec();
    let request = ModelRelationClosureRequest {
        subject: fixture.checked_subject(),
    };
    for allowance in [64, 63, 64] {
        let limits = ModelCheckLimits {
            max_relation_tuples: allowance,
            ..ModelCheckLimits::default()
        };
        let check = check_model_relation_closure(&request, &proof, &limits, &mut exec)
            .expect("the independent checker reconstructs from original inputs");
        let adapted = fixture.check(&proof, limits).expect("source adapter");
        if allowance == 64 {
            assert!(matches!(check, ProductClosureCheck::Accepted));
            assert!(matches!(adapted, ProductClosureCheck::Accepted));
        } else {
            let executions = &closure(&proof)[0].executions;
            let expected = [
                executions[0].transitions[7].clone(),
                executions[1].transitions[7].clone(),
            ];
            for outcome in [check, adapted] {
                let ProductClosureCheck::Stopped {
                    cause:
                        IncompleteCause::LimitReached {
                            limit: ModelCheckLimit::MaxRelationTuples,
                            value: 63,
                            required: None,
                        },
                    tuple: Some(stop),
                } = outcome
                else {
                    panic!("expected a tuple-limit stop at 63, got {outcome:?}");
                };
                assert_eq!(stop.count, 64);
                assert_eq!(stop.first_unpaid.transitions, expected);
            }
        }
    }
    let mut tampered = proof;
    closure_mut(&mut tampered)[0].executions[0]
        .transitions
        .remove(0);
    assert!(matches!(
        check_model_relation_closure(
            &request,
            &tampered,
            &ModelCheckLimits::default(),
            &mut exec
        ),
        Err(fsl_replay::ProductClosureRefusal::Input("execution-edges"))
    ));
}

/// FR-255-AC-1, FR-259-AC-7: the HP-1 relation checker under an
/// `identity.input_bytes` bound refuses with the typed identity limit (never
/// `Recompute`) at every bound below its need, with the bound, the setting and
/// a count above the bound, and accepts at the bound equal to its largest key.
#[trace("FR-255-AC-1", "FR-259-AC-7")]
#[test]
fn hp1_check_below_the_identity_bound_refuses_with_the_typed_limit() {
    let fixture = Fixture::new(Vault::Secure, DETERMINISTIC);
    let proof = fixture.proof(ModelCheckLimits::default());
    let initial_need = fixture
        .initial_keys()
        .iter()
        .map(|key| key.as_bytes().len())
        .max()
        .expect("an initial key");
    let state_need = closure(&proof)
        .iter()
        .flat_map(|subject| subject.states.iter())
        .map(|key| key.as_bytes().len())
        .max()
        .expect("a closure state");
    let mut accepted_at = None;
    for bound in 0..=4096_u64 {
        let mut limits = ModelCheckLimits::default();
        limits.identity.input_bytes = bound;
        match fixture.check(&proof, limits) {
            Err(fsl_replay::ProductClosureRefusal::Identity(
                fsl_foundation::diagnostic::EncodingRefusal::Limit(exceeded),
            )) => {
                assert_eq!(
                    exceeded.setting(),
                    fsl_foundation::Setting::IdentityInputBytes
                );
                assert_eq!(exceeded.configured_bound(), bound);
                assert!(exceeded.actual() > u128::from(bound), "bound {bound}");
            }
            Ok(ProductClosureCheck::Accepted) => {
                accepted_at = Some(bound);
                break;
            }
            other => panic!("bound {bound}: expected the typed identity limit, got {other:?}"),
        }
    }
    let accepted_at = accepted_at.expect("the check fits under 4096 bytes");
    // The check refuses at every bound below the largest key and accepts at the
    // bound equal to it (FR-259-AC-7). This fixture's keys are all the same
    // size, so the initial, successor and transition encodings cannot be told
    // apart by the bound alone.
    assert_eq!(accepted_at as usize, state_need);
    assert!(state_need >= initial_need);
}
