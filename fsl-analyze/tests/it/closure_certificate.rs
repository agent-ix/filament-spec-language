// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338 and FR-127 over the Counter subject (`crate::counter`): EN-1's
//! safety proof carries a closure certificate, `fsl-replay`'s core checker
//! accepts or rejects it, and the settlement map settles `Certified` only on
//! the checker's acceptance.
//!
//! Every certificate offered here is built from the engine's own output or
//! from the subject's states read through `ModelSystem`; the expected
//! rejection loci are computed from the Counter arithmetic, not from the
//! checker.
//!
//! Not covered: ADR-018 §6's `ConfigVersion` subject, which has no
//! model-check fixture; the Counter subject stands in for it, so the
//! FR-338-AC-1 vectors, and the AC-2 vector over `ConfigVersion`, are not
//! verified as written. The deadlock test below tags AC-2 for its deadlock
//! vector alone; the missing-state rejections are checked over the Counter
//! and carry no AC-2 tag.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::{Cancel, CancelCause, ObjectReference, ScalarLimits};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::checked_model_subject;
use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
use fsl_eval::automaton::{
    translate, Letter, Monitor, SafetyState, SafetyStates, SafetyTranslation, StateContext,
    SubjectKind, TranslationRefusal,
};
use fsl_eval::model_subject::ModelLetters;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::CheckedPackage;
use fsl_package::EmitLimits;
use fsl_replay::{
    check_closure, settle_model_check, CertificateLocus, CertificateRejection, CertificateRequest,
    CertificateRule, Certification, CheckItem, ClauseIdentity, ClauseRootRefusal,
    ClosureCertificate, ClosureRefusal, Execution, IncompleteCause, InconclusiveCause, ItemRefusal,
    ModelCheckItem, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ProductStateRef,
    ProofBasis, ProofCertificate, ReachedLimit, ResultLabel, SettlementBasis,
    TemporalCertificateCheck, TerminalValue, Translation, UndecidedCause,
};

use ix_trace_rs::trace;

use crate::counter::{
    document, package_with_clauses, reference, subject, value, Letters, CONTRACT, UNLIMITED, ZERO,
};

mod certificate_boundary_cases;
mod false_claim;
mod forged_readings;
mod production_capture_lane_tests;
// QSL-4021 W: Codegen differential is held until QSL-4148 restores the aligned Y edge.
#[cfg(any())]
mod smt_proof_settlement;
mod smt_stop_status;
mod tp3_each;

const GUARDED: &str = "pre CanInc using v on M::Counter::inc { 6 mod (2 - self.value) >= 0 }\n\
                       post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

fn fixture_output_admission() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 10_000_000,
        output_bytes: 16_777_216,
    })
}

struct SettledModelCheckForTest(fsl_replay::SettledModelCheck);

impl SettledModelCheckForTest {
    fn record(&self) -> &fsl_replay::ModelCheckRecord {
        self.0.record()
    }

    fn into_source(self) -> Option<ModelCheckOutcome> {
        self.0.into_source()
    }
}

fn settle_without_replay(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    request: &CertificateRequest<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &Cancel,
) -> SettledModelCheckForTest {
    SettledModelCheckForTest(
        fsl_replay::settle_model_check_with_source(
            outcome,
            fsl_replay::ModelSettlementRequest {
                certificate: request,
                limits,
                cancel,
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                reading: None,
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "fixture",
                        "proof-does-not-demand-replay",
                    ),
                )),
            },
            output_owner,
        )
        .expect("the fixture native construction succeeds"),
    )
}

/// What this file holds next to the shared world.
pub(crate) struct ClosureExtra {
    body: String,
    keys: Vec<&'static str>,
    check_mode: CheckMode,
}

/// A Counter subject over the counters `keys`, from one initial snapshot.
pub(crate) type World = crate::shared_world::World<ClosureExtra>;

pub(crate) fn world(body: &str, start: &[(&'static str, i64)]) -> World {
    world_with_mode(body, start, CheckMode::Linked)
}

fn world_with_mode(body: &str, start: &[(&'static str, i64)], check_mode: CheckMode) -> World {
    let document = document(false);
    let package = crate::counter::package_with_mode(&document, body, check_mode);
    let mut documents = ModelDocuments::new(document);
    let initial = vec![documents.start("s0", start)];
    World {
        package,
        documents,
        initial,
        extra: ClosureExtra {
            body: body.to_owned(),
            keys: start.iter().map(|(key, _)| *key).collect(),
            check_mode,
        },
    }
}

/// A TP-1 clause with its letters, declared in a package of its own: the
/// clause is a declaration of that package.
pub(crate) struct Invariant {
    package: CheckedPackage,
    clause: CheckedTemporalClause,
    letters: Box<dyn ModelLetters>,
    identity: ClauseIdentity,
}

impl World {
    pub(crate) fn invariant(&self, formula: &str, atom: fn(i64) -> Option<bool>) -> Invariant {
        let declared = [("C", "", formula)];
        let (package, mut clauses) = crate::counter::package_with_clauses_mode(
            &self.documents.document,
            &self.extra.body,
            &declared,
            self.extra.check_mode,
        );
        self.declared(package, clauses.remove(0), atom)
    }

    /// `clause`, declared by `package`, with letters over this world's
    /// objects.
    fn declared(
        &self,
        package: CheckedPackage,
        clause: CheckedTemporalClause,
        atom: fn(i64) -> Option<bool>,
    ) -> Invariant {
        self.declared_with(package, clause, Box::new(Letters { atom }))
    }

    /// [`World::declared`] read through `letters`.
    fn declared_with(
        &self,
        package: CheckedPackage,
        clause: CheckedTemporalClause,
        letters: Box<dyn ModelLetters>,
    ) -> Invariant {
        let identity = ClauseIdentity::resolve(
            fsl_package::provide_package,
            &package,
            &self.documents.packages,
            &clause,
            &[],
            &Cancel::new(),
            EmitLimits::fixture(),
        )
        .expect("the package declares the clause");
        Invariant {
            package,
            clause,
            letters,
            identity,
        }
    }

    fn objects(&self) -> Vec<ObjectReference> {
        self.extra
            .keys
            .iter()
            .map(|key| reference(&self.package, &self.documents, key))
            .collect()
    }

    fn request<'w>(
        &'w self,
        item: ModelCheckItem<'w>,
        meter: ScalarLimits,
    ) -> CertificateRequest<'w> {
        self.request_in(&self.package, item, None, meter)
    }

    /// [`World::request`] over `package`, the world's with a clause declared:
    /// a derived or invariant `item`, or a clause item named by `claim`, its
    /// clause's claim occurrence (FR-1051 "No producer objects").
    fn request_in<'w>(
        &'w self,
        package: &'w CheckedPackage,
        item: ModelCheckItem<'w>,
        claim: Option<&'w filament_semantic_value::provenance::OccurrenceKey>,
        meter: ScalarLimits,
    ) -> CertificateRequest<'w> {
        let item =
            ModelCheckRequest::check_item(&item, claim).expect("a clause item names its claim");
        self.request_for(package, item, meter)
    }

    /// [`World::request_in`] for the checker's `item`.
    fn request_for<'w>(
        &'w self,
        package: &'w CheckedPackage,
        item: CheckItem<'w>,
        meter: ScalarLimits,
    ) -> CertificateRequest<'w> {
        let subject = checked_model_subject(&subject(
            package,
            &self.documents,
            self.initial.clone(),
            &self.extra.keys,
            meter,
        ))
        .expect("the subject names its package");
        // The producer's half of the check (ADR-043).
        let package_provision = fsl_package::provide_package(
            package,
            &[],
            subject.limits.emit,
            &filament_exact::Cancel::new(),
        )
        .map(Some);
        CertificateRequest {
            temporal_clock_selections: &[],
            subject,
            package_provision,
            item,
            smt_encoding: fsl_replay::SmtEncodingLimits::default(),
        }
    }

    fn system(&self) -> ModelSystem<'_> {
        ModelSystem::new(
            subject(
                &self.package,
                &self.documents,
                self.initial.clone(),
                &self.extra.keys,
                UNLIMITED,
            )
            .simulation,
        )
        .expect("the subject admits")
    }

    /// Every reachable model state, by breadth-first enumeration through
    /// `ModelSystem`, with each counter's value.
    fn reachable(&self) -> Vec<(fsl_eval::simulation::StateKey, Vec<i64>)> {
        let system = self.system();
        let mut seen: Vec<(fsl_eval::simulation::StateKey, Vec<i64>)> = Vec::new();
        let mut queue: Vec<ModelSimState> = system
            .try_initial()
            .expect("the fixture native initial domain constructs");
        while let Some(state) = queue.pop() {
            let (bytes, _) = system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .expect("encodes");
            let state_key = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
            if seen.iter().any(|(known, _)| known == &state_key) {
                continue;
            }
            seen.push((
                state_key,
                self.extra
                    .keys
                    .iter()
                    .map(|key| value(&state, key))
                    .collect(),
            ));
            let expansion = system.successors(&state).expect("expands");
            queue.extend(expansion.successors.into_iter().map(|(_, next)| next));
        }
        seen
    }

    /// The model state with these counter values.
    fn state_key(&self, values: &[i64]) -> fsl_eval::simulation::StateKey {
        self.reachable()
            .into_iter()
            .find(|(_, at)| at == values)
            .map(|(state_key, _)| state_key)
            .unwrap_or_else(|| panic!("{values:?} is reachable"))
    }

    /// The run of `item` over `package`.
    fn run_in(&self, package: &CheckedPackage, item: ModelCheckItem<'_>) -> ModelCheckOutcome {
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(
                    package,
                    &self.documents,
                    self.initial.clone(),
                    &self.extra.keys,
                    UNLIMITED,
                ),
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &Cancel::new(),
        )
        .expect("checked")
    }
}

impl Invariant {
    /// The EN-1 item `analyze` runs for this clause under `limits`
    /// (FR-281): the run and its closure checker's request. These fixtures
    /// exercise holding or cancelled outcomes, so replay is not demanded.
    pub(crate) fn model_item<'w>(
        &'w self,
        world: &'w World,
        limits: ModelCheckLimits,
    ) -> fsl_analyze::analyze::ModelItem<'w> {
        fsl_analyze::analyze::ModelItem {
            request: ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(
                    &self.package,
                    &world.documents,
                    world.initial.clone(),
                    &world.extra.keys,
                    UNLIMITED,
                ),
                item: self.item(),
                max_depth: None,
                limits,
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            stutter_closure: false,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            certificate: self.request(world, UNLIMITED),
            engines: Default::default(),
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        }
    }

    fn item(&self) -> ModelCheckItem<'_> {
        ModelCheckItem::Clause {
            clause: &self.clause,
            letters: &*self.letters,
        }
    }

    fn request<'w>(&'w self, world: &'w World, meter: ScalarLimits) -> CertificateRequest<'w> {
        world.request_for(
            &self.package,
            CheckItem::Clause {
                claim: self.identity.occurrence(),
            },
            meter,
        )
    }

    /// A request for the checker's `item` over this clause's package.
    pub(crate) fn request_with<'w>(
        &'w self,
        world: &'w World,
        item: CheckItem<'w>,
        meter: ScalarLimits,
    ) -> CertificateRequest<'w> {
        world.request_for(&self.package, item, meter)
    }

    fn run(&self, world: &World) -> ModelCheckOutcome {
        world.run_in(&self.package, self.item())
    }

    /// The TP-3 key context of the instance bound to `object`.
    fn monitor_keys(&self, object: &ObjectReference) -> SafetyStates {
        let binding = vec![fsl_eval::automaton::ContextBinding::instance(
            self.identity.over().expect("an over node"),
            object.object().as_str(),
        )];
        let evaluator_clause = &self.clause;
        let context = StateContext::clause(
            &evaluator_clause,
            self.identity.occurrence().clone(),
            binding,
        );
        SafetyStates::clause(&self.clause, &context, SubjectKind::Ordinary).expect("translates")
    }

    /// The product states of the TP-3 behaviour `0, 1, ..` whose clause atoms
    /// are read as `truths` (each atom of the letter true or false together),
    /// keyed as its bad-prefix monitor reaches them: a legitimate candidate
    /// certificate for the prefix, whatever the clause makes of its end.
    fn candidate(
        &self,
        world: &World,
        object: &ObjectReference,
        truths: &[bool],
    ) -> ClosureCertificate {
        let keys = self.monitor_keys(object);
        let evaluator_clause = &self.clause;
        let mut monitor = Monitor::bad_prefix(
            translate(
                &evaluator_clause,
                64,
                filament_exact::Meter::new(fsl_replay::spine::default_accounting(u64::MAX)),
            )
            .expect("translates"),
            64,
        )
        .expect("a safety automaton");
        let all = (1u64 << monitor.automaton().atoms().len()) - 1;
        let mut state = monitor.initial().expect("initial state");
        let mut states = Vec::new();
        for (value, truth) in truths.iter().enumerate() {
            let letter = Letter::from_bits(if *truth { all } else { 0 });
            state = monitor.step(state, letter).expect("steps");
            let configurations = monitor
                .configurations(state, keys.max_key_bytes())
                .expect("resolves");
            states.push(ProductStateRef {
                model_state: world.state_key(&[i64::try_from(value).expect("small")]),
                automaton_state: keys.key(&configurations).expect("encodes"),
            });
        }
        states.sort();
        ClosureCertificate { states }
    }

    /// The rejecting product state of the model state with `value`.
    fn rejecting(&self, world: &World, object: &ObjectReference, value: i64) -> ProductStateRef {
        ProductStateRef {
            model_state: world.state_key(&[value]),
            automaton_state: self.monitor_keys(object).key(&[]).expect("encodes"),
        }
    }

    /// The translation of the instance bound to `object`.
    fn translation(&self, object: &ObjectReference) -> SafetyTranslation {
        let binding = vec![fsl_eval::automaton::ContextBinding::instance(
            self.identity.over().expect("an over node"),
            object.object().as_str(),
        )];
        let evaluator_clause = &self.clause;
        let context = StateContext::clause(
            &evaluator_clause,
            self.identity.occurrence().clone(),
            binding,
        );
        SafetyTranslation::reachable_invariant(&evaluator_clause, &context).expect("translates")
    }
}

fn certificate(outcome: &ModelCheckOutcome) -> ClosureCertificate {
    match outcome {
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(certificate),
            ..
        } => certificate.clone(),
        other => panic!("expected Holds, got {other:?}"),
    }
}

fn closure_proof(certificate: &ProofCertificate) -> &ClosureCertificate {
    match certificate {
        ProofCertificate::Closure(closure) => closure,
        ProofCertificate::Component(_) => panic!("expected a closure certificate"),
    }
}

fn check(
    request: &CertificateRequest<'_>,
    certificate: &ClosureCertificate,
) -> TemporalCertificateCheck {
    check_closure(
        request,
        certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    )
    .expect("the request is checked")
}

fn rejected(rule: CertificateRule, at: ProductStateRef) -> TemporalCertificateCheck {
    TemporalCertificateCheck::Rejected(CertificateRejection {
        rule,
        at: CertificateLocus::ProductState(at),
    })
}

fn assert_certificate_locus(actual: &CertificateLocus, expected: &CertificateLocus) {
    match (actual, expected) {
        (CertificateLocus::ProductState(actual), CertificateLocus::ProductState(expected)) => {
            assert_eq!(actual.model_state, expected.model_state);
            assert_eq!(actual.automaton_state, expected.automaton_state);
        }
        (
            CertificateLocus::HyperProductState(actual),
            CertificateLocus::HyperProductState(expected),
        ) => {
            assert_eq!(actual, expected);
        }
        (
            CertificateLocus::CertificateMember(actual),
            CertificateLocus::CertificateMember(expected),
        ) => {
            assert_eq!(actual, expected);
        }
        _ => panic!(
            "the fixture requires the exact authored locus variant: {actual:?}, {expected:?}"
        ),
    }
}

fn assert_fixed_check_stop(actual: &IncompleteCause, expected: &IncompleteCause) {
    match (actual, expected) {
        (
            IncompleteCause::LimitReached {
                limit,
                value,
                required,
            },
            IncompleteCause::LimitReached {
                limit: expected_limit,
                value: expected_value,
                required: expected_required,
            },
        ) => {
            assert_eq!(limit, expected_limit);
            assert_eq!(value, expected_value);
            assert_eq!(required, expected_required);
        }
        (
            IncompleteCause::Cancelled { source },
            IncompleteCause::Cancelled {
                source: expected_source,
            },
        ) => {
            assert_eq!(source, expected_source);
        }
        _ => panic!("the fixture requires its exact fixed native stop: {actual:?}, {expected:?}"),
    }
}

fn assert_temporal_check_values(
    actual: TemporalCertificateCheck,
    expected: TemporalCertificateCheck,
    context: std::fmt::Arguments<'_>,
) {
    match (actual, expected) {
        (TemporalCertificateCheck::Accepted, TemporalCertificateCheck::Accepted) => {}
        (
            TemporalCertificateCheck::Rejected(actual),
            TemporalCertificateCheck::Rejected(expected),
        ) => {
            assert_eq!(actual.rule, expected.rule, "{context}");
            assert_certificate_locus(&actual.at, &expected.at);
        }
        (
            TemporalCertificateCheck::Stopped(actual),
            TemporalCertificateCheck::Stopped(expected),
        ) => {
            assert_fixed_check_stop(&actual, &expected);
        }
        _ => panic!("the checker must return the fixture's exact native variant: {context}"),
    }
}

fn assert_temporal_check(actual: &TemporalCertificateCheck, expected: &TemporalCertificateCheck) {
    match (actual, expected) {
        (TemporalCertificateCheck::Accepted, TemporalCertificateCheck::Accepted) => {}
        (
            TemporalCertificateCheck::Rejected(actual),
            TemporalCertificateCheck::Rejected(expected),
        ) => {
            assert_eq!(actual.rule, expected.rule);
            assert_certificate_locus(&actual.at, &expected.at);
        }
        (
            TemporalCertificateCheck::Stopped(actual),
            TemporalCertificateCheck::Stopped(expected),
        ) => assert_fixed_check_stop(actual, expected),
        _ => panic!(
            "the checker must return the fixture's exact native variant: {actual:?}, {expected:?}"
        ),
    }
}

macro_rules! assert_temporal_check {
    ($actual:expr, $expected:expr $(,)?) => {
        assert_temporal_check_values($actual, $expected, format_args!(""))
    };
    ($actual:expr, $expected:expr, $context:literal $(,)?) => {
        assert_temporal_check_values($actual, $expected, format_args!($context))
    };
}

fn assert_product_check(
    actual: fsl_replay::ProductClosureCheck,
    expected: fsl_replay::ProductClosureCheck,
) {
    use fsl_replay::ProductClosureCheck;
    match (actual, expected) {
        (ProductClosureCheck::Accepted, ProductClosureCheck::Accepted) => {}
        (ProductClosureCheck::Rejected(actual), ProductClosureCheck::Rejected(expected)) => {
            assert_eq!(actual.rule, expected.rule);
            assert_certificate_locus(&actual.at, &expected.at);
        }
        (
            ProductClosureCheck::Stopped { cause, tuple: None },
            ProductClosureCheck::Stopped {
                cause: expected_cause,
                tuple: None,
            },
        ) => {
            assert_fixed_check_stop(&cause, &expected_cause);
        }
        _ => panic!(
            "the product checker must return the fixture's exact native variant and tuple absence"
        ),
    }
}

/// The least of `states` by model-state key octets then key octets.
fn least(states: &[ProductStateRef]) -> ProductStateRef {
    states
        .iter()
        .min_by(|left, right| {
            (left.model_state.as_bytes(), left.automaton_state.as_bytes()).cmp(&(
                right.model_state.as_bytes(),
                right.automaton_state.as_bytes(),
            ))
        })
        .cloned()
        .expect("a state")
}

/// Every state of `states` under `translation`'s `state`.
fn closure(
    states: &[(fsl_eval::simulation::StateKey, Vec<i64>)],
    translation: &SafetyTranslation,
) -> ClosureCertificate {
    let key = translation.key(SafetyState::Carried).expect("encodes");
    ClosureCertificate {
        states: states
            .iter()
            .map(|(state_key, _)| ProductStateRef {
                model_state: state_key.clone(),
                automaton_state: key.clone(),
            })
            .collect(),
    }
}

/// FR-338's accepted vector on the two-counter Counter subject from (0, 0):
/// `always holds(c.value <= 3)` over `{a, b}` holds and its certificate
/// holds every one of the 16 reachable model states under each of the two
/// instances' carried root, and the core checker accepts it.
#[trace("TC-525")]
#[trace("TC-764", "FR-282-AC-5")]
#[test]
fn a_proved_invariant_carries_a_certificate_the_core_accepts() {
    let world = world(CONTRACT, &[("a", 0), ("b", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let certificate = certificate(&invariant.run(&world));
    let reachable = world.reachable();
    assert_eq!(reachable.len(), 16);
    let mut expected = Vec::new();
    for object in world.objects() {
        expected.extend(closure(&reachable, &invariant.translation(&object)).states);
    }
    expected.sort();
    assert_eq!(certificate.states, expected);
    assert!(matches!(
        check(&invariant.request(&world, UNLIMITED), &certificate),
        TemporalCertificateCheck::Accepted
    ));
}

/// FR-338's rejected vectors on the two-counter subject: the certificate
/// with model state (1, 0) removed for instance `a` is rejected
/// `SuccessorMissing` at that product state, and with the initial (0, 0)
/// removed, `InitialMissing` at it.
#[trace("TC-525")]
#[trace("TC-764", "FR-282-AC-5")]
#[test]
fn a_certificate_missing_a_reached_state_is_rejected_at_it() {
    let world = world(CONTRACT, &[("a", 0), ("b", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let full = certificate(&invariant.run(&world));
    let a = invariant.translation(&world.objects()[0]);
    let without = |values: &[i64]| {
        let at = ProductStateRef {
            model_state: world.state_key(values),
            automaton_state: a.key(SafetyState::Carried).expect("encodes"),
        };
        let mut certificate = full.clone();
        certificate.states.retain(|state| *state != at);
        assert_eq!(certificate.states.len(), full.states.len() - 1);
        (certificate, at)
    };
    let request = invariant.request(&world, UNLIMITED);
    let (successor, at) = without(&[1, 0]);
    assert_temporal_check!(
        check(&request, &successor),
        rejected(CertificateRule::SuccessorMissing, at)
    );
    let (initial, at) = without(&[0, 0]);
    assert_temporal_check!(
        check(&request, &initial),
        rejected(CertificateRule::InitialMissing, at)
    );
}

/// FR-338's deadlock vector over the Counter subject with no `terminal`
/// declaration: a certificate holding every reachable state (values 0 to 3)
/// under the deadlock-freedom item's carried root is rejected `BadState` at
/// value 3, the deadlock, under the rejecting state; the same states under
/// `always holds(c.value <= 3)`'s carried root are accepted, since the
/// deadlock changes no authored claim (ADR-018 DL-6).
#[trace("TC-525", "FR-338-AC-2")]
#[test]
fn a_deadlock_is_bad_for_the_deadlock_item_alone() {
    let world = world(CONTRACT, &[("c", 0)]);
    let reachable = world.reachable();
    assert_eq!(reachable.len(), 4);
    let deadlock = SafetyTranslation::deadlock_freedom().expect("translates");
    let request = world.request(ModelCheckItem::DeadlockFreedom, UNLIMITED);
    assert_temporal_check!(
        check(&request, &closure(&reachable, &deadlock),),
        rejected(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: world.state_key(&[3]),
                automaton_state: deadlock.key(SafetyState::Rejected).expect("encodes"),
            }
        )
    );

    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let translation = invariant.translation(&world.objects()[0]);
    assert!(matches!(
        check(
            &invariant.request(&world, UNLIMITED),
            &closure(&reachable, &translation)
        ),
        TemporalCertificateCheck::Accepted
    ));
}

/// FR-338-AC-3's `ContractUndetermined` vector, over the Counter subject with
/// `pre CanInc { odd_value(self.value) }`, `odd_value` a Kernel-checked
/// function: a certificate for `always holds(true)` holding values 0 to 2 is
/// rejected `BadState` at value 2, whose expansion evaluates the precondition
/// undefined. An atom that is undefined or false at a reached state is
/// `BadState` there under the rejecting state.
#[trace("TC-525", "FR-338-AC-3")]
#[test]
fn an_undetermined_contract_or_a_failing_atom_is_a_bad_state() {
    let function =
        "function odd_value using v(n: Int[0, 3]): Boolean pure { 6 mod (2 - n) >= 0 }\n";
    let guarded = format!(
        "{function}{}",
        GUARDED.replace("6 mod (2 - self.value) >= 0", "odd_value(self.value)")
    );
    let world = world_with_mode(&guarded, &[("c", 0)], CheckMode::Kernel);
    let reachable = world.reachable();
    assert_eq!(reachable.iter().map(|(_, values)| values[0]).max(), Some(2));
    let truth = world.invariant("always holds(true)", |_| Some(true));
    let translation = truth.translation(&world.objects()[0]);
    assert_temporal_check!(
        check(
            &truth.request(&world, UNLIMITED),
            &closure(&reachable, &translation)
        ),
        rejected(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: world.state_key(&[2]),
                automaton_state: translation.key(SafetyState::Carried).expect("encodes"),
            }
        )
    );

    let body = format!("{function}{CONTRACT}");
    let world = world_with_mode(&body, &[("c", 0)], CheckMode::Kernel);
    let reachable = world.reachable();
    for (formula, atom) in [
        (
            "always holds(c.value != 2)",
            (|v| Some(v != 2)) as fn(i64) -> Option<bool>,
        ),
        ("always holds(odd_value(c.value))", |v| {
            (v != 2).then(|| 6 % (2 - v) >= 0)
        }),
    ] {
        let invariant = world.invariant(formula, atom);
        let translation = invariant.translation(&world.objects()[0]);
        assert_temporal_check!(
            check(
                &invariant.request(&world, UNLIMITED),
                &closure(&reachable, &translation)
            ),
            rejected(
                CertificateRule::BadState,
                ProductStateRef {
                    model_state: world.state_key(&[2]),
                    automaton_state: translation.key(SafetyState::Rejected).expect("encodes"),
                }
            ),
            "{formula}"
        );
    }
}

/// The certificate is checked against the request's own item: the
/// deadlock-freedom item's certificate offered for a clause is rejected
/// `ShapeMismatch`, before any key is used for membership; a model state
/// state key of another domain is rejected the same way. Every key refused, the
/// locus is the least refused state.
#[trace("TC-525")]
#[test]
fn a_certificate_of_another_item_is_not_admitted() {
    let world = world(CONTRACT, &[("c", 0)]);
    let reachable = world.reachable();
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let deadlock = closure(
        &reachable,
        &SafetyTranslation::deadlock_freedom().expect("translates"),
    );
    assert_temporal_check!(
        check(&invariant.request(&world, UNLIMITED), &deadlock),
        rejected(CertificateRule::ShapeMismatch, least(&deadlock.states))
    );
}

/// FR-1051-AC-4: the producer of a subject's package provision emits a package
/// linked from a prepared source owner within its source operation.
#[trace("FR-1051-AC-4")]
#[test]
fn the_subject_producer_provides_a_source_owned_package() {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = crate::counter::owned_package(&world.documents.document, &world.extra.body);
    assert!(fsl_package::has_original_source_operation(&package));
    let subject = subject(
        &package,
        &world.documents,
        world.initial.clone(),
        &world.extra.keys,
        UNLIMITED,
    );
    let provision =
        fsl_engine_kernel::model_check::protocol_certificate::package_provision_for_subject(
            &subject,
            &[],
        );
    assert!(
        matches!(
            &provision,
            Ok(Some(provision))
                if matches!(provision.emission, fsl_package_base::AnalysisEmission::Complete(_))
        ),
        "a source-owned package gets a complete emission"
    );
}

/// TC-1079: the checker takes a clause's identity from the package alone.
/// Two structurally identical clauses `C` and `D` share one node and are two
/// `claim` occurrences of it; the identity each is checked under is the
/// node, ordinal and `over` node of its own declaration in the package, and
/// `C`'s certificate offered for `D` is rejected `ShapeMismatch`, since the
/// two key contexts differ in the occurrence.
#[trace("TC-1079")]
#[test]
fn the_checker_resolves_each_clause_s_identity_from_the_package() {
    let world = world(CONTRACT, &[("c", 0)]);
    let formula = "always holds(c.value <= 3)";
    let (package, clauses) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", formula), ("D", "", formula)],
    );
    let [c, d] = clauses.as_slice() else {
        panic!("two declared clauses");
    };
    let nodes = package.checked().temporal_clauses();
    let [node_c, node_d] = nodes else {
        panic!("two clause declarations");
    };
    assert_eq!(node_c.identity(), node_d.identity(), "one shared node");
    let at = |clause: &CheckedTemporalClause| {
        ClauseIdentity::resolve(
            fsl_package::provide_package,
            &package,
            &world.documents.packages,
            clause,
            &[],
            &Cancel::new(),
            EmitLimits::fixture(),
        )
        .expect("the package declares the clause")
    };
    for (identity, node) in [(at(c), node_c), (at(d), node_d)] {
        assert_eq!(*identity.occurrence().node(), node.identity().clone());
        assert_eq!(identity.occurrence().origin(), node.claim());
        assert_eq!(identity.occurrence().origin().role().as_str(), "claim");
        assert_eq!(identity.over(), Some(node.over().clone()));
    }
    assert_ne!(
        at(c).occurrence().origin().ordinal(),
        at(d).occurrence().origin().ordinal()
    );

    let c = world.declared(package, c.clone(), |v| Some(v <= 3));
    let (package, _) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("C", "", formula), ("D", "", formula)],
    );
    let d = world.declared(package, d.clone(), |v| Some(v <= 3));
    let own = certificate(&c.run(&world));
    let reachable = world.reachable();
    let mut expected = closure(&reachable, &c.translation(&world.objects()[0])).states;
    expected.sort();
    assert_eq!(own.states, expected);
    assert!(matches!(
        check(&c.request(&world, UNLIMITED), &own),
        TemporalCertificateCheck::Accepted
    ));
    assert_temporal_check!(
        check(&d.request(&world, UNLIMITED), &own),
        rejected(CertificateRule::ShapeMismatch, least(&own.states))
    );
}

/// TC-1080 (the unresolved-root half of FR-338-AC-8): a request whose clause
/// the request's package does not declare has no root. The core refuses it,
/// it does not reject a certificate, and the settlement is `Failed`: not
/// `Certified`, not `Inconclusive`. The engine refuses it too, before any
/// state is explored.
#[trace("TC-1080", "FR-338-AC-8")]
#[test]
fn a_request_whose_clause_root_does_not_resolve_settles_failed() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let certificate = certificate(&outcome);
    assert!(matches!(
        check(&invariant.request(&world, UNLIMITED), &certificate),
        TemporalCertificateCheck::Accepted
    ));

    // A clause the request's package does not declare.
    // The checker names the clause by its claim occurrence (FR-1051 "No
    // producer objects"), and the request's package lists none there.
    let (other_package, mut others) = package_with_clauses(
        &world.documents.document,
        &world.extra.body,
        &[("Other", "", "always holds(c.value <= 2)")],
    );
    let other = others.remove(0);
    let foreign = ModelCheckItem::Clause {
        clause: &other,
        letters: &*invariant.letters,
    };
    let foreign_occurrence =
        fsl_replay::node_occurrence(&other_package.checked().temporal_clauses()[0]);
    let foreign_claim = CheckItem::Clause {
        claim: &foreign_occurrence,
    };
    let request = world.request_for(&invariant.package, foreign_claim, UNLIMITED);
    let unresolved = ClauseRootRefusal::Undeclared {
        name: "Other".to_owned(),
    };
    match check_closure(
        &request,
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    ) {
        Err(ClosureRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Undeclared {
            ..
        }))) => {}
        other => panic!("expected the clause-root-unresolved refusal, got {other:?}"),
    }
    let refused = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject(
                &invariant.package,
                &world.documents,
                world.initial.clone(),
                &world.extra.keys,
                UNLIMITED,
            ),
            item: foreign,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &Cancel::new(),
    );
    assert!(
        matches!(&refused, Err(ModelCheckRefusal::Item(ItemRefusal::ClauseRoot(refusal))) if *refusal == unresolved),
        "{refused:?}"
    );

    assert_missing_root_settlement(outcome, &request, &foreign_occurrence);
}

/// The node exists. Neither a different role nor a different ordinal can
/// stand in for its original claim occurrence.
#[trace("TC-1080", "FR-338-AC-8")]
#[test]
fn an_unlisted_occurrence_of_the_declared_clause_settles_failed() {
    use filament_exact::{Origin, Role};
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let original = fsl_replay::node_occurrence(&invariant.package.checked().temporal_clauses()[0]);
    assert_eq!(original.origin(), &Origin::new(Role::new("claim"), 0));
    for origin in [
        Origin::new(Role::new("claim"), 1),
        Origin::new(Role::new("parameter"), 0),
    ] {
        let missing = fsl_replay::OccurrenceKey::new(original.node().clone(), origin);
        let request =
            invariant.request_with(&world, CheckItem::Clause { claim: &missing }, UNLIMITED);
        let outcome = invariant.run(&world);
        assert!(matches!(
            check_closure(
                &request,
                &certificate(&outcome),
                &ModelCheckLimits::default(),
                &Cancel::new(),
            ),
            Err(ClosureRefusal::Item(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            )))
        ));
        assert_missing_root_settlement(outcome, &request, &missing);
    }
}

fn assert_missing_root_settlement(
    outcome: ModelCheckOutcome,
    request: &CertificateRequest<'_>,
    missing: &fsl_replay::OccurrenceKey,
) {
    let record = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: request,
            limits: &ModelCheckLimits::default(),
            cancel: &Cancel::new(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut fixture_output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert_failed_root(&record);
    let terminal = fsl_replay::model_terminal(
        record,
        fsl_replay::RequestIndex::new(0),
        fsl_replay::BackendId::new("en-1"),
    )
    .expect("the failed item admits a terminal record");
    let context = terminal.transfer_context().expect("the original request");
    assert_eq!(context.claim(), missing);
    assert!(context.matches_value(terminal.value()));
}

fn assert_failed_root(record: &fsl_replay::ModelCheckRecord) {
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Failed
    ));
    assert_eq!(record.label(), ResultLabel::Failed);
    assert_eq!(record.execution(), Execution::Failed);
    assert_eq!(record.truth(), fsl_replay::Truth::Unavailable);
    assert_eq!(record.basis(), SettlementBasis::Unavailable);
    assert!(record.checker().is_none());
    assert_eq!(
        fsl_replay::OutcomeAxes::of_record(record.value(), false),
        fsl_replay::OutcomeAxes {
            activation: fsl_replay::ActivationAxis::Unavailable,
            execution: None,
            truth: None,
            settlement: Some(SettlementBasis::Unavailable),
        }
    );
}

/// A TP-3 past clause is keyed by its monitor's viable configurations: over
/// the Counter subject (values 0 to 3, then the terminal stutter), with `p`
/// true except at value 2, `always (not p implies once[1,1] p)` holds, the
/// only position it reads `once[1,1] p` at being value 2, whose previous
/// position (value 1) has `p`. The `once[1,1] p` memory is the offset of the
/// last position `p` held at (FR-338's `history`): `["1"]` after every
/// position but value 2, where `p` is false, so it is `[]` there. The
/// certificate is non-empty, keys value 2 apart from the others (values 0, 1
/// and 3, and the stutters at 3, share one key), and the core checker accepts
/// it; the proof settles `proved`, `Certified`. The certificate with the
/// value-2 product state removed is rejected `SuccessorMissing` at it, and
/// with the value-2 state's past memory replaced by the origin's,
/// `SuccessorMissing` at the value-2 state the monitor actually reaches.
#[trace("TC-525", "FR-338-AC-29")]
#[trace("TC-525", "FR-127-AC-1")]
#[test]
fn a_past_clause_proof_carries_monitor_keys_the_core_accepts() {
    let world = world(CONTRACT, &[("c", 0)]);
    // Both `holds` atoms spell the same condition, so they are one atom.
    let claim = world.invariant(
        "always (not holds(c.value != 2) implies once[1,1] holds(c.value != 2))",
        |v| Some(v != 2),
    );
    let outcome = claim.run(&world);
    let full = certificate(&outcome);
    let request = claim.request(&world, UNLIMITED);
    assert!(matches!(
        check(&request, &full),
        TemporalCertificateCheck::Accepted
    ));
    let mut output_owner = fixture_output_admission();
    let settled_full = settle_without_replay(
        outcome,
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    assert!(matches!(
        settled_full.record().value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
        }
    ));

    let entry = |value: i64| {
        let model = world.state_key(&[value]);
        let mut states = full
            .states
            .iter()
            .filter(|state| state.model_state == model);
        let state = states.next().expect("the value is certified").clone();
        assert!(states.next().is_none(), "one monitor state per value");
        state
    };
    let at_origin = entry(0);
    let at = entry(2);
    assert_ne!(
        at.automaton_state, at_origin.automaton_state,
        "the past memory is part of the key"
    );
    for value in [1, 3] {
        assert_eq!(
            entry(value).automaton_state,
            at_origin.automaton_state,
            "the memory is the same wherever p held"
        );
    }

    let mut removed = full.clone();
    removed.states.retain(|state| *state != at);
    assert_temporal_check!(
        check(&request, &removed),
        rejected(CertificateRule::SuccessorMissing, at.clone())
    );

    let mut wrong = full.clone();
    for state in &mut wrong.states {
        if *state == at {
            state.automaton_state = at_origin.automaton_state.clone();
        }
    }
    assert_temporal_check!(
        check(&request, &wrong),
        rejected(CertificateRule::SuccessorMissing, at)
    );
}

/// A TP-3 interval clause is keyed the same way: `always (not p implies
/// eventually[0,2] p)` with `p` true from value 2 holds with a certificate
/// whose pending deadline distinguishes values 0 and 1 from 2 and 3, which
/// the core checker accepts; the proof settles `Certified`. An empty
/// certificate for it is rejected `InitialMissing` at the initial product
/// state, so the proof never settles `proved`.
#[trace("TC-525", "FR-338-AC-29")]
#[trace("TC-525", "FR-127-AC-1")]
#[test]
fn an_interval_clause_proof_carries_monitor_keys_the_core_accepts() {
    let world = world(CONTRACT, &[("c", 0)]);
    let claim = world.invariant(
        "always (not holds(c.value >= 2) implies eventually[0,2] holds(c.value >= 2))",
        |v| Some(v >= 2),
    );
    let outcome = claim.run(&world);
    let full = certificate(&outcome);
    let keys = |values: &[i64]| -> std::collections::BTreeSet<_> {
        let model = world.state_key(values);
        full.states
            .iter()
            .filter(|state| state.model_state == model)
            .map(|state| state.automaton_state.clone())
            .collect()
    };
    assert_ne!(
        keys(&[1]),
        keys(&[2]),
        "a pending deadline is part of the key"
    );
    assert_eq!(keys(&[2]), keys(&[3]));
    let request = claim.request(&world, UNLIMITED);
    assert!(matches!(
        check(&request, &full),
        TemporalCertificateCheck::Accepted
    ));
    let mut output_owner = fixture_output_admission();
    let settled_full = settle_without_replay(
        outcome,
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    assert!(matches!(
        settled_full.record().value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
        }
    ));

    let ModelCheckOutcome::Holds { stats, .. } = settled_full
        .into_source()
        .expect("the original holding source is retained")
    else {
        panic!("a proof");
    };
    let at = full
        .states
        .iter()
        .find(|state| state.model_state == world.state_key(&[0]))
        .expect("the origin is certified")
        .clone();
    let emptied = ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Closure(ClosureCertificate { states: Vec::new() }),
        stats,
    };
    let record = settle_without_replay(
        emptied,
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule,
        at: actual_at,
    }) = record.record().value().native_value()
    else {
        panic!("the emptied certificate must retain the original rejection");
    };
    assert_eq!(*rule, CertificateRule::InitialMissing);
    assert_certificate_locus(actual_at.as_locus(), &CertificateLocus::ProductState(at));
}

/// FR-338 "hold no bad state" for a TP-3 clause: a certificate offered for a
/// violated clause is rejected `BadState` at the product state whose monitor
/// state is the rejecting `["safety",[]]`. Over the Counter subject (values 0
/// to 3, then the terminal stutter), with the clause's atoms read as
/// `p(v) = v <= k`:
/// - `always (p implies once[1,1] p)` with `k = 3` is violated at the origin,
///   where the history before position 0 reads every atom false (FR-338
///   "historical missing positions"), so the empty certificate is rejected
///   `BadState` at value 0;
/// - `always (p or once[1,1] p)` with `k = 1` reads true, true, false, false
///   at values 0 to 3, and is violated at value 3, where the previous
///   position's `p` was false too: the candidate holding the monitor's keys for
///   values 0 to 2 is rejected `BadState` at value 3, not `SuccessorMissing`;
/// - the package's partial function is undefined at value 2, rejecting the
///   prefix of values 0 and 1 `BadState` there under the rejecting key;
///   starting at value 2 rejects the empty certificate at the origin.
#[trace("TC-525", "FR-338-AC-29")]
#[trace("TC-525")]
#[test]
fn a_certificate_for_a_violated_tp3_clause_is_rejected_bad_state() {
    let world = world(CONTRACT, &[("c", 0)]);
    let object = world.objects().remove(0);
    let empty = ClosureCertificate { states: Vec::new() };

    let origin = world.invariant(
        "always (holds(c.value <= 3) implies once[1,1] holds(c.value <= 3))",
        |v| Some(v <= 3),
    );
    assert!(matches!(
        origin.run(&world),
        ModelCheckOutcome::Violated { .. }
    ));
    assert_temporal_check!(
        check(&origin.request(&world, UNLIMITED), &empty),
        rejected(
            CertificateRule::BadState,
            origin.rejecting(&world, &object, 0)
        )
    );

    let later = world.invariant(
        "always (holds(c.value <= 1) or once[1,1] holds(c.value <= 1))",
        |v| Some(v <= 1),
    );
    assert!(matches!(
        later.run(&world),
        ModelCheckOutcome::Violated { .. }
    ));
    let prefix = later.candidate(&world, &object, &[true, true, false]);
    assert_temporal_check!(
        check(&later.request(&world, UNLIMITED), &prefix),
        rejected(
            CertificateRule::BadState,
            later.rejecting(&world, &object, 3)
        )
    );

    // The package's partial function, rather than a producer's letter,
    // is undefined at value 2.
    let body = format!(
        "function odd_value using v(n: Int[0, 3]): Boolean pure {{ 6 mod (2 - n) >= 0 }}\n{CONTRACT}"
    );
    let partial = world_with_mode(&body, &[("c", 0)], CheckMode::Kernel);
    let object = partial.objects().remove(0);
    let later_undefined = partial.invariant(
        "always (holds(odd_value(c.value)) or once[1,1] holds(odd_value(c.value)))",
        |v| (v != 2).then_some(true),
    );
    let prefix = later_undefined.candidate(&partial, &object, &[true, true]);
    assert_temporal_check!(
        check(&later_undefined.request(&partial, UNLIMITED), &prefix),
        rejected(
            CertificateRule::BadState,
            later_undefined.rejecting(&partial, &object, 2)
        )
    );

    let at_origin = world_with_mode(&body, &[("c", 2)], CheckMode::Kernel);
    let object = at_origin.objects().remove(0);
    let undefined = at_origin.invariant(
        "always (holds(odd_value(c.value)) or once[1,1] holds(odd_value(c.value)))",
        |v| (v != 2).then_some(true),
    );
    assert_temporal_check!(
        check(&undefined.request(&at_origin, UNLIMITED), &empty),
        rejected(
            CertificateRule::BadState,
            undefined.rejecting(&at_origin, &object, 2)
        )
    );
}

/// A TP-3 clause is keyed by its monitor only where the subject kind is
/// stated: `instances_for` with `Ordinary` or with `Protocol` builds the
/// monitored translation, each under its own key algebra (FR-338-AC-31), and
/// `instances`, which states no subject kind, builds none, so no core
/// acceptance rests on the engine's own gate.
#[trace("TC-525", "FR-338-AC-29")]
#[trace("TC-525", "FR-338-AC-31")]
#[test]
fn a_tp3_clause_is_monitored_only_under_a_stated_subject_kind() {
    let world = world(CONTRACT, &[("c", 0)]);
    let claim = world.invariant(
        "always (holds(c.value <= 1) or once[1,1] holds(c.value <= 1))",
        |v| Some(v <= 1),
    );
    let model_subject = subject(
        &claim.package,
        &world.documents,
        world.initial.clone(),
        &world.extra.keys,
        UNLIMITED,
    );
    let system = world.system();
    let item = claim.item();
    let cancel = Cancel::new();
    for kind in [SubjectKind::Ordinary, SubjectKind::Protocol] {
        let instances = item
            .instances_for(
                fsl_package::provide_package,
                fsl_replay::ModelCheckInstanceContext {
                    subject: &model_subject,
                    system: &system,
                    temporal_clock_selections: &[],
                    cancel: &cancel,
                },
                kind,
                64,
            )
            .expect("a stated subject kind translates");
        assert!(
            matches!(instances[0].translation, Translation::Monitored(_)),
            "{kind:?}"
        );
    }
    let refused = item.instances(
        fsl_package::provide_package,
        &model_subject,
        &system,
        &[],
        &cancel,
    );
    assert!(
        matches!(
            refused,
            Err(ItemRefusal::Translation(TranslationRefusal::NotTranslated(
                _
            )))
        ),
        "{refused:?}"
    );
}

/// A loop-proof item is decided over a protocol subject only: the public
/// model entry refuses both kinds before it instances or explores anything,
/// rather than running them as a deadlock-freedom item that can hold.
#[trace("TC-525")]
#[test]
fn a_loop_proof_item_is_refused_over_a_model_subject() {
    let world = world(CONTRACT, &[("c", 0)]);
    for item in [
        ModelCheckItem::LoopInvariant {
            repeat: filament_checked::model::protocol::ProtocolNodeId::new(7),
        },
        ModelCheckItem::LoopTermination {
            repeat: filament_checked::model::protocol::ProtocolNodeId::new(7),
        },
    ] {
        let refused = check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(
                    &world.package,
                    &world.documents,
                    world.initial.clone(),
                    &world.extra.keys,
                    UNLIMITED,
                ),
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &Cancel::new(),
        );
        assert!(
            matches!(
                refused,
                Err(ModelCheckRefusal::Item(ItemRefusal::LoopProofOverModel))
            ),
            "{refused:?}"
        );
    }
}

/// FR-127's certificate rows: the settlement map runs the core checker on
/// a `Holds` outcome's certificate itself, over the request's own package. The engine's certificate settles
/// `proved`, `closed-scope`, `Proved{Exhaustive, Certified}`; the same
/// outcome with a state removed settles `inconclusive`, `unsettled`,
/// `CertificateRejected{SuccessorMissing, at}`, never `proved`.
#[trace("TC-525", "FR-127-AC-1")]
#[test]
fn a_proof_settles_certified_only_when_its_certificate_is_accepted() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let request = invariant.request(&world, UNLIMITED);
    let mut output_owner = fixture_output_admission();
    let proved = settle_without_replay(
        outcome,
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    assert!(matches!(
        proved.record().value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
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

    let ModelCheckOutcome::Holds { certificate, stats } = proved
        .into_source()
        .expect("the original holding certificate is retained")
    else {
        panic!("a proof");
    };
    let mut tampered = closure_proof(&certificate).clone();
    let one = world.state_key(&[1]);
    let index = tampered
        .states
        .iter()
        .position(|state| state.model_state == one)
        .expect("value 1 is certified");
    let at = tampered.states.remove(index);
    let record = settle_without_replay(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(tampered),
            stats,
        },
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule,
        at: actual_at,
    }) = record.record().value().native_value()
    else {
        panic!("the missing successor must retain the original rejection");
    };
    assert_eq!(*rule, CertificateRule::SuccessorMissing);
    assert_certificate_locus(actual_at.as_locus(), &CertificateLocus::ProductState(at));
    assert_eq!(
        (record.record().label(), record.record().basis()),
        (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
    );

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let stopped = settle_without_replay(
        ModelCheckOutcome::Holds { certificate, stats },
        &ModelCheckLimits::default(),
        &request,
        &mut output_owner,
        &cancel,
    );
    assert!(matches!(
        stopped.record().value().incomplete_cause(),
        Some(IncompleteCause::Cancelled {
            source: CancelCause::Deadline
        })
    ));
    assert_eq!(stopped.record().execution(), Execution::ResourceIncomplete);
}

/// FR-127-AC-7 end to end through the settlement map, on FR-338's two-counter
/// `{a, b}` vector. The accepted TP-1 certificate settles `proved`,
/// `closed-scope`, `Proved{Exhaustive, Certified}`; the certificate with
/// model state (1, 0) removed for instance `a` settles `inconclusive`,
/// `unsettled`, `CertificateRejected{SuccessorMissing, (1, 0)}`. A graph
/// budget of 2 states settles `Incomplete(LimitReached{max_states, 2})` whose
/// record names `model_check.max_states`; a zero `work_units` meter settles
/// `LimitReached{work_units, 0}` naming `accounting.work_units`; a requested
/// and a deadline cancellation keep their source. None of the stops settles
/// `CertificateRejected` (of any rule, `WitnessFails` included).
#[trace("TC-522", "FR-127-AC-7")]
#[test]
fn a_certificate_check_settles_accepted_rejected_or_stopped_with_the_named_setting() {
    let world = world(CONTRACT, &[("a", 0), ("b", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let defaults = ModelCheckLimits::default();
    let request = invariant.request(&world, UNLIMITED);
    let mut output_owner = fixture_output_admission();

    let accepted = settle_without_replay(
        outcome,
        &defaults,
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    assert!(matches!(
        accepted.record().value().native_value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
        }
    ));
    assert_eq!(
        (accepted.record().label(), accepted.record().basis()),
        (ResultLabel::Proved, SettlementBasis::ClosedScope)
    );

    let ModelCheckOutcome::Holds { certificate, stats } = accepted
        .into_source()
        .expect("the original holding source is retained")
    else {
        panic!("a proof");
    };
    let a = invariant.translation(&world.objects()[0]);
    let at = ProductStateRef {
        model_state: world.state_key(&[1, 0]),
        automaton_state: a.key(SafetyState::Carried).expect("encodes"),
    };
    let mut tampered = closure_proof(&certificate).clone();
    tampered.states.retain(|state| *state != at);
    assert_eq!(
        tampered.states.len(),
        closure_proof(&certificate).states.len() - 1
    );
    let rejected = settle_without_replay(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(tampered),
            stats,
        },
        &defaults,
        &request,
        &mut output_owner,
        &Cancel::new(),
    );
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule,
        at: actual_at,
    }) = rejected.record().value().native_value()
    else {
        panic!("the missing successor must retain the original rejection");
    };
    assert_eq!(*rule, CertificateRule::SuccessorMissing);
    assert_certificate_locus(actual_at.as_locus(), &CertificateLocus::ProductState(at));
    assert_eq!(
        (rejected.record().label(), rejected.record().basis()),
        (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
    );

    let mut source = ModelCheckOutcome::Holds { certificate, stats };
    let mut small = defaults;
    small.limits.max_states = 2;
    let max_states =
        settle_without_replay(source, &small, &request, &mut output_owner, &Cancel::new());
    assert!(matches!(
        max_states.record().value().incomplete_cause(),
        Some(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None
        })
    ));
    assert_eq!(
        max_states.record().limit_reached(),
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 2
        })
    );
    assert_eq!(
        max_states.record().execution(),
        Execution::ResourceIncomplete
    );
    assert!(!matches!(
        max_states.record().value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ));
    source = max_states
        .into_source()
        .expect("the original holding source is restored");

    let meter = ModelCheckLimit::EvaluationMeter {
        counter: filament_exact::LimitKind::ValueOccurrences,
    };
    let work_units = settle_without_replay(
        source,
        &defaults,
        &invariant.request(&world, ZERO),
        &mut output_owner,
        &Cancel::new(),
    );
    assert!(matches!(
        work_units.record().value().incomplete_cause(),
        Some(IncompleteCause::LimitReached { limit, value: 0, required: None }) if *limit == meter
    ));
    assert_eq!(
        work_units.record().limit_reached(),
        Some(ReachedLimit {
            limit: meter,
            value: 0
        })
    );
    assert_eq!(meter.setting(), "accounting.value_occurrences");
    assert_eq!(
        work_units.record().execution(),
        Execution::ResourceIncomplete
    );
    assert!(!matches!(
        work_units.record().value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
    ));
    source = work_units
        .into_source()
        .expect("the original holding source is restored");

    for source_cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(source_cause);
        let stopped =
            settle_without_replay(source, &defaults, &request, &mut output_owner, &cancel);
        assert!(matches!(
            stopped.record().value().incomplete_cause(),
            Some(IncompleteCause::Cancelled { source }) if *source == source_cause
        ));
        assert_eq!(stopped.record().limit_reached(), None);
        assert_eq!(stopped.record().execution(), Execution::ResourceIncomplete);
        assert!(!matches!(
            stopped.record().value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { .. })
        ));
        source = stopped
            .into_source()
            .expect("the original holding source is restored");
    }
}

/// A cancellation that arrives after the package is bound, during the
/// certificate check itself, settles `Incomplete(Cancelled{source})` with no
/// limit and never `CertificateRejected`. The handle is cancelled from its
/// observer at the last poll of the settlement, which is the certificate
/// check's own: the checker reads the package it is given and emits nothing.
#[trace("TC-522")]
#[test]
fn a_cancellation_during_the_certificate_check_settles_cancelled() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    let world = world(CONTRACT, &[("a", 0), ("b", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let request = invariant.request(&world, UNLIMITED);
    let mut holding_source = Some(outcome);
    let mut output_owner = fixture_output_admission();
    let counted = |run: &mut dyn FnMut(&Cancel)| {
        let polls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&polls);
        run(&Cancel::observing(move || {
            seen.fetch_add(1, Ordering::Relaxed);
        }));
        polls.load(Ordering::Relaxed)
    };
    let certificate = certificate(
        holding_source
            .as_ref()
            .expect("the original holding source"),
    );
    let check = counted(&mut |cancel| {
        check_closure(&request, &certificate, &ModelCheckLimits::default(), cancel)
            .expect("the request is checked");
    });
    let total = counted(&mut |cancel| {
        let settled = settle_without_replay(
            holding_source
                .take()
                .expect("the original holding source is restored"),
            &ModelCheckLimits::default(),
            &request,
            &mut output_owner,
            cancel,
        );
        holding_source = settled.into_source();
    });
    assert!(check > 0, "the certificate check polls the handle");
    assert_eq!(
        total, check,
        "every poll of the settlement is the certificate check's"
    );

    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let polls = Arc::new(AtomicU32::new(0));
        let handle: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
        let (seen, target) = (Arc::clone(&polls), Arc::clone(&handle));
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == total {
                if let Some(cancel) = target.get() {
                    cancel.cancel(source);
                }
            }
        });
        assert!(handle.set(cancel.clone()).is_ok());
        let settled = settle_without_replay(
            holding_source
                .take()
                .expect("the original holding source is restored"),
            &ModelCheckLimits::default(),
            &request,
            &mut output_owner,
            &cancel,
        );
        assert_eq!(cancel.cause(), Some(source));
        assert!(
            matches!(settled.record().value().incomplete_cause(), Some(IncompleteCause::Cancelled { source: actual_source }) if *actual_source == source)
        );
        assert_eq!(settled.record().limit_reached(), None);
        holding_source = settled.into_source();
    }
}

/// A budget or a cancellation stops the checker with the typed cause and
/// never accepts: `max_states` 2, `max_transitions` 1 and
/// `max_automaton_states` 0 name their limit and value, a zero evaluation
/// meter names the meter, and a cancelled handle names its source. The
/// map settles a stopped check `Incomplete` with the same cause and limit.
#[trace("TC-525")]
#[test]
fn a_stopped_check_names_what_stopped_it() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let certificate = certificate(&outcome);
    let request = invariant.request(&world, UNLIMITED);
    let defaults = ModelCheckLimits::default();
    let stop = |limit, value| {
        TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        })
    };
    let mut states = defaults;
    states.limits.max_states = 2;
    let mut transitions = defaults;
    transitions.limits.max_transitions = 1;
    let automaton = ModelCheckLimits {
        max_automaton_states: 0,
        ..defaults
    };
    for (limits, expected) in [
        (states, stop(ModelCheckLimit::MaxStates, 2)),
        (transitions, stop(ModelCheckLimit::MaxTransitions, 1)),
        (automaton, stop(ModelCheckLimit::MaxAutomatonStates, 0)),
    ] {
        assert_temporal_check!(
            check_closure(&request, &certificate, &limits, &Cancel::new()).expect("checked"),
            expected
        );
    }
    assert_temporal_check!(
        check_closure(
            &invariant.request(&world, ZERO),
            &certificate,
            &defaults,
            &Cancel::new()
        )
        .expect("checked"),
        stop(
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::ValueOccurrences
            },
            0
        )
    );
    for source in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(source);
        assert_temporal_check!(
            check_closure(&request, &certificate, &defaults, &cancel).expect("checked"),
            TemporalCertificateCheck::Stopped(IncompleteCause::Cancelled { source })
        );
    }

    let record = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &states,
            cancel: &Cancel::new(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut fixture_output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().incomplete_cause(),
        Some(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None
        })
    ));
    assert_eq!(
        record.limit_reached(),
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 2
        })
    );
    assert_eq!(record.execution(), Execution::ResourceIncomplete);
}

/// FR-125: a clause whose subject's universe is empty has no instance and
/// is `Undecided(NoInstance)` before any state is explored, and the checker refuses to certify it: an empty
/// certificate is never an acceptance.
#[trace("TC-525")]
#[test]
fn a_clause_with_no_instance_is_never_certified() {
    let world = world(CONTRACT, &[]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    assert!(matches!(
        invariant.run(&world),
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            stats,
        } if stats.product_states == 0
    ));
    assert!(matches!(
        check_closure(
            &invariant.request(&world, UNLIMITED),
            &ClosureCertificate { states: Vec::new() },
            &ModelCheckLimits::default(),
            &Cancel::new()
        ),
        Err(ClosureRefusal::NoInstance)
    ));
}

/// FSpec FR-361-AC-8 (FSpec TC-294) and FR-127: a clause
/// whose empty universe gives it zero instances settles `inconclusive` with
/// the wire cause `no-instance` and basis `unsettled`, never `proved` or
/// `refuted`. The zero instances come from the subject's empty universe of
/// `counters`.
#[trace("TC-520", "FSpec-FR-361-AC-8")]
#[test]
fn a_clause_with_no_instance_settles_inconclusive_never_proved_or_refuted() {
    let world = world(CONTRACT, &[]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    assert!(matches!(
        &outcome,
        ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInstance,
            stats,
        } if stats.product_states == 0
    ));
    let request = invariant.request(&world, UNLIMITED);
    let record = settle_model_check(
        outcome,
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            cancel: &Cancel::new(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut fixture_output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInstance)
    ));
    assert_eq!(InconclusiveCause::NoInstance.as_str(), "no-instance");
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert_eq!(record.execution(), Execution::Completed);
    assert!(record.counterexample().is_none());
}

/// ADR-016 EX-10: a subject with no initial state examines no behaviour, so
/// the checker refuses it and an empty certificate offered with a `Holds`
/// settles `inconclusive`, `NoInitialState`, never `Certified`.
#[trace("TC-525")]
#[test]
fn a_subject_with_no_initial_state_is_never_certified() {
    let mut world = world(CONTRACT, &[("c", 0)]);
    world.initial.clear();
    let request = world.request(ModelCheckItem::DeadlockFreedom, UNLIMITED);
    let empty = ClosureCertificate { states: Vec::new() };
    assert!(matches!(
        check_closure(
            &request,
            &empty,
            &ModelCheckLimits::default(),
            &Cancel::new()
        ),
        Err(ClosureRefusal::NoInitialState)
    ));
    let record = settle_model_check(
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(empty),
            stats: fsl_replay::RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            cancel: &Cancel::new(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Err(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "proof-replay-not-demanded",
                ),
            )),
        },
        &mut fixture_output_admission(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);
}

/// Key admission is bounded and cancellable before any state is explored:
/// a certificate padded past `max_states` entries per instance stops at
/// that limit before its padding is read, and a cancelled handle stops it
/// before a malformed first entry is examined.
#[trace("TC-525")]
#[test]
fn key_admission_is_bounded_and_cancellable() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let mut certificate = certificate(&invariant.run(&world));
    let padding = certificate.states[0].clone();
    certificate.states.extend(std::iter::repeat_n(
        ProductStateRef {
            automaton_state: fsl_eval::automaton::AutomatonStateKey::imported(b"[".to_vec()),
            ..padding
        },
        10,
    ));
    let request = invariant.request(&world, UNLIMITED);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 4;
    assert_temporal_check!(
        check_closure(&request, &certificate, &limits, &Cancel::new()).expect("checked"),
        TemporalCertificateCheck::Stopped(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 4,
            required: None,
        })
    );
    certificate.states.reverse();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    assert_temporal_check!(
        check_closure(
            &request,
            &certificate,
            &ModelCheckLimits::default(),
            &cancel
        )
        .expect("checked"),
        TemporalCertificateCheck::Stopped(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    );
}

/// FR-338's admission negatives reach the checker as imported octets: a
/// malformed key, a non-canonical decimal path and a reordered set are each
/// refused before membership, rejecting the certificate `ShapeMismatch` at
/// that entry rather than reading it as a missing or member state.
#[trace("TC-525")]
#[test]
fn a_malformed_key_in_a_certificate_is_refused_before_membership() {
    let world = world(CONTRACT, &[("c", 0)]);
    let reachable = world.reachable();
    let deadlock = SafetyTranslation::deadlock_freedom().expect("translates");
    let request = world.request(ModelCheckItem::DeadlockFreedom, UNLIMITED);
    let carried = String::from_utf8(
        deadlock
            .key(SafetyState::Carried)
            .expect("encodes")
            .as_bytes()
            .to_vec(),
    )
    .expect("UTF-8");
    for octets in [
        "[".to_owned(),
        carried.replace(r#"[[],"positive"]"#, r#"[["01"],"positive"]"#),
        carried.replace(",", ", "),
    ] {
        let mut certificate = closure(&reachable, &deadlock);
        let at = ProductStateRef {
            automaton_state: fsl_eval::automaton::AutomatonStateKey::imported(
                octets.clone().into_bytes(),
            ),
            ..certificate.states[0].clone()
        };
        certificate.states.insert(0, at.clone());
        assert_temporal_check!(
            check(&request, &certificate),
            rejected(CertificateRule::ShapeMismatch, at),
            "{octets}"
        );
    }
}

/// FR-338's refused-key outcome on the two-counter Counter subject standing
/// in for ADR-018 §6's: the engine's certificate with one state's key
/// replaced in turn by a foreign-context key, a non-canonical encoding and
/// an unsorted set is rejected `ShapeMismatch` at that state, carrying the
/// refused key and its model state, and settles `CertificateRejected`, not
/// `proved`; restored, it is accepted. With two states' keys refused, both
/// orderings of `states` report the least refused `ProductStateRef`.
#[trace("TC-1080", "FR-338-AC-8")]
#[test]
fn a_refused_key_rejects_the_certificate_at_the_least_refused_state() {
    let world = world(CONTRACT, &[("a", 0), ("b", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let outcome = invariant.run(&world);
    let full = certificate(&outcome);
    let request = invariant.request(&world, UNLIMITED);
    let imported =
        |octets: String| fsl_eval::automaton::AutomatonStateKey::imported(octets.into_bytes());
    let valid =
        String::from_utf8(full.states[5].automaton_state.as_bytes().to_vec()).expect("UTF-8");
    let carried_body = r#"["safety",[[[[[],"positive"]],[],[],[]]]]"#;
    assert!(valid.ends_with(&format!("{carried_body}]")), "{valid}");
    let deadlock = SafetyTranslation::deadlock_freedom()
        .expect("translates")
        .key(SafetyState::Carried)
        .expect("encodes");
    let mut output_owner = fixture_output_admission();
    for refused_key in [
        deadlock,
        imported(valid.replacen(",", ", ", 1)),
        imported(valid.replace(
            carried_body,
            r#"["safety",[[[],[],[],[]],[[[[],"positive"]],[],[],[]]]]"#,
        )),
    ] {
        let mut certificate = full.clone();
        certificate.states[5].automaton_state = refused_key;
        let at = certificate.states[5].clone();
        assert_temporal_check!(
            check(&request, &certificate),
            rejected(CertificateRule::ShapeMismatch, at.clone())
        );
        let record = settle_model_check(
            ModelCheckOutcome::Holds {
                certificate: ProofCertificate::Closure(certificate),
                stats: outcome.stats(),
            },
            fsl_replay::ModelSettlementRequest {
                certificate: &request,
                limits: &ModelCheckLimits::default(),
                cancel: &Cancel::new(),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                reading: None,
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "proof-replay-not-demanded",
                    ),
                )),
            },
            &mut output_owner,
        )
        .expect("the fixture native construction succeeds");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule,
            at: actual_at,
        }) = record.value().native_value()
        else {
            panic!("the refused key must retain the original shape rejection");
        };
        assert_eq!(*rule, CertificateRule::ShapeMismatch);
        assert_certificate_locus(actual_at.as_locus(), &CertificateLocus::ProductState(at));
    }
    assert!(matches!(
        check(&request, &full),
        TemporalCertificateCheck::Accepted
    ));

    let mut two = full.clone();
    for index in [3, 11] {
        two.states[index].automaton_state = imported(valid.replacen(",", ", ", 1));
    }
    let least = [two.states[3].clone(), two.states[11].clone()]
        .into_iter()
        .min_by(|left, right| {
            (left.model_state.as_bytes(), left.automaton_state.as_bytes()).cmp(&(
                right.model_state.as_bytes(),
                right.automaton_state.as_bytes(),
            ))
        })
        .expect("two refused states");
    assert_temporal_check!(
        check(&request, &two),
        rejected(CertificateRule::ShapeMismatch, least.clone())
    );
    two.states.reverse();
    assert_temporal_check!(
        check(&request, &two),
        rejected(CertificateRule::ShapeMismatch, least)
    );
}

const AT_MOST: &str =
    "invariant AtMostThree using v on M::Counter at current { self.value <= 3 }\n\
                       invariant AtMostTwo using v on M::Counter at current { self.value <= 2 }\n\
                       constraint Low using v on M::Counter at current { self.value <= 3 }\n";

/// The checked state clause `name` of `world`'s package.
fn state_clause<'w>(
    world: &'w World,
    name: &str,
) -> &'w filament_checked::model::state_clause::CheckedStateClause {
    world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == name)
        .unwrap_or_else(|| panic!("{name} is checked"))
}

/// The invariant root's translation of `clause` (FR-338).
fn invariant_translation(
    clause: &filament_checked::model::state_clause::CheckedStateClause,
) -> SafetyTranslation {
    SafetyTranslation::state_invariant(filament_semantic_value::provenance::OccurrenceKey::new(
        clause.identity().clone(),
        clause.claim().clone(),
    ))
    .expect("translates")
}

#[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-34", "FR-951-AC-1")]
#[test]
fn spill_search_parity_for_model_invariants() {
    let world = world(&format!("{CONTRACT}{AT_MOST}"), &[("c", 0)]);
    let item = ModelCheckItem::Invariant {
        clause: fsl_replay::InvariantClause::of(state_clause(&world, "AtMostThree")),
    };
    crate::model_settle_support::search::assert_clean(|fingerprint, spill_memory_ceiling_bytes| {
        check_model(
            ModelCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes,
                workers: 1,
                temporal_clock_selections: &[],
                subject: subject(
                    &world.package,
                    &world.documents,
                    world.initial.clone(),
                    &world.extra.keys,
                    UNLIMITED,
                ),
                item,
                max_depth: None,
                limits: Default::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &Cancel::new(),
        )
        .unwrap()
    });
}

/// FR-951-AC-1 and AC-3 over the one-counter subject from 0 (values 0 to
/// 3): `invariant AtMostThree`'s EN-1 proof carries a closure certificate of
/// every reachable model state under the carried root of the invariant
/// key-context root `["invariant", N, "claim", O]` with binding `[]`, and
/// FR-338's checker accepts it. The same states under `AtMostTwo`'s root
/// are rejected `BadState` at `value = 3`, where its letter is false, and a
/// certificate request whose invariant names the `constraint` clause `Low`
/// is refused as a foreign clause root.
#[trace("TC-2661", "FR-951-AC-1", "FR-951-AC-3")]
#[test]
fn an_invariant_proof_is_certified_under_the_invariant_root() {
    let body = format!("{CONTRACT}{AT_MOST}");
    let world = world(&body, &[("c", 0)]);
    let reachable = world.reachable();
    assert_eq!(reachable.len(), 4);

    let three = state_clause(&world, "AtMostThree");
    let item = ModelCheckItem::Invariant {
        clause: fsl_replay::InvariantClause::of(three),
    };
    let certificate = certificate(&world.run_in(&world.package, item));
    let translation = invariant_translation(three);
    let mut expected = closure(&reachable, &translation).states;
    expected.sort();
    let mut states = certificate.states.clone();
    states.sort();
    assert_eq!(states, expected);
    let key: serde_json::Value =
        serde_json::from_slice(certificate.states[0].automaton_state.as_bytes()).expect("JSON");
    let context = &key[1];
    assert_eq!(context[0][0], "invariant", "{key}");
    assert!(
        context[0][1].is_object(),
        "the root's node is a NodeId: {key}"
    );
    assert_eq!(context[0][2], "claim", "{key}");
    assert_eq!(context[0][3], three.claim().ordinal().to_string(), "{key}");
    assert_eq!(context[1], "filament.temporal.infinite-trace/v1", "{key}");
    assert_eq!(context[2], "infinite", "{key}");
    assert_eq!(context[3], serde_json::json!([]), "{key}");
    assert!(matches!(
        check(&world.request(item, UNLIMITED), &certificate),
        TemporalCertificateCheck::Accepted
    ));

    let two = state_clause(&world, "AtMostTwo");
    let bad = invariant_translation(two);
    assert_temporal_check!(
        check(
            &world.request(
                ModelCheckItem::Invariant {
                    clause: fsl_replay::InvariantClause::of(two),
                },
                UNLIMITED
            ),
            &closure(&reachable, &bad)
        ),
        rejected(
            CertificateRule::BadState,
            ProductStateRef {
                model_state: world.state_key(&[3]),
                automaton_state: bad.key(SafetyState::Rejected).expect("encodes"),
            }
        )
    );

    let low = state_clause(&world, "Low");
    let refused = check_closure(
        &world.request(
            ModelCheckItem::Invariant {
                clause: fsl_replay::InvariantClause::of(low),
            },
            UNLIMITED,
        ),
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            refused,
            Err(ClosureRefusal::Item(ItemRefusal::ClauseRoot(
                ClauseRootRefusal::Undeclared { .. }
            )))
        ),
        "{refused:?}"
    );
}

#[trace(
    "TC-645",
    "TC-646",
    "FR-163-AC-1",
    "FR-163-AC-2",
    "FR-163-AC-4",
    "FR-163-AC-5",
    "FR-184-AC-3",
    "FR-255-AC-43"
)]
#[test]
fn hyper_product_certificate_is_recomputed_and_rejects_tampering() {
    use crate::hyper_world::{non_interference, Vault, World, EQUAL_INPUTS, STARTS};
    use filament_exact::Cancel;
    use fsl_replay::{
        check_product_closure, CertificateLocus, CertificateMember, CertificateRule, HyperOutcome,
        ModelCheckLimits, ProductClosureRequest,
    };
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let cancel = Cancel::new();
    let outcome = world
        .run(ModelCheckLimits::default(), &cancel)
        .expect("secure product search");
    let HyperOutcome::HoldsReduced { certificates, .. } = outcome else {
        panic!("secure copy-swap proof");
    };
    let subjects = vec![world.subject()];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.clone())
                        .expect("native checked owner")
                })
                .collect(),
            claim: (&world.extra.clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
        meter: crate::counter::UNLIMITED,
    };
    let checked = |proof: &fsl_replay::ProductClosureCertificate, limits: &ModelCheckLimits| {
        check_product_closure(&request, proof, limits, &cancel).expect("core check")
    };
    let proof = certificates.first().expect("one instance certificate");
    assert_eq!(product_members(proof).len(), 6);
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        },
    );
    assert!(matches!(
        fsl_replay::check_product_closure_with_owner(
            &request,
            proof,
            &ModelCheckLimits::default(),
            &cancel,
            &mut owner,
        )
        .expect("the certificate checker returns a work stop"),
        fsl_replay::ProductClosureCheck::Stopped {
            cause: fsl_replay::IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: filament_exact::LimitKind::WorkUnits,
                },
                value: 0,
                ..
            },
            ..
        }
    ));
    let mut retained_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: 0,
        },
    );
    assert!(matches!(
        fsl_replay::check_product_closure_with_owner(
            &request,
            proof,
            &ModelCheckLimits::default(),
            &cancel,
            &mut retained_owner,
        )
        .expect("the certificate checker returns a retained-byte stop"),
        fsl_replay::ProductClosureCheck::Stopped {
            cause: fsl_replay::IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::AnalysisRetainedBytes,
                value: 0,
                ..
            },
            ..
        }
    ));
    let repeated = world
        .run(ModelCheckLimits::default(), &cancel)
        .expect("repeat search");
    assert_eq!(
        certificates,
        match repeated {
            HyperOutcome::HoldsReduced { certificates, .. } => certificates,
            other => panic!("repeat proof: {other:?}"),
        }
    );
    let limits = ModelCheckLimits::default();
    assert!(matches!(
        checked(proof, &limits),
        fsl_replay::ProductClosureCheck::Accepted
    ));
    assert!(matches!(
        checked(proof, &limits),
        fsl_replay::ProductClosureCheck::Accepted
    ));
    let mut malformed = proof.clone();
    malformed.components = None;
    assert!(
        matches!(checked(&malformed, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::Malformed
            && matches!(rejection.at, CertificateLocus::CertificateMember(CertificateMember::Components)))
    );
    let mut duplicate = proof.clone();
    let first = product_members(&duplicate)[0].clone();
    product_members_mut(&mut duplicate).insert(0, first);
    assert!(
        matches!(checked(&duplicate, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::Malformed)
    );
    let mut unsorted = proof.clone();
    product_members_mut(&mut unsorted).swap(0, 1);
    assert_product_check(
        checked(&unsorted, &limits),
        fsl_replay::ProductClosureCheck::Rejected(fsl_replay::CertificateRejection {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::HyperProductState(product_members(&unsorted)[1].0.clone()),
        }),
    );
    let components = proof.components.as_ref().expect("universal partition");
    assert!(product_members(proof)
        .windows(2)
        .all(|pair| pair[0] < pair[1]));
    assert!(components
        .iter()
        .all(|component| component.states.windows(2).all(|pair| pair[0] < pair[1])));
    let mut overlapping = proof.clone();
    overlapping.components.as_mut().expect("partition")[0]
        .states
        .push(components[0].states[0].clone());
    assert!(
        matches!(checked(&overlapping, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::NotPartition)
    );
    let mut bad_witness = proof.clone();
    for component in bad_witness.components.as_mut().expect("partition") {
        component.witness = fsl_replay::ComponentWitness::MissingAcceptance { set: u32::MAX };
    }
    assert!(
        matches!(checked(&bad_witness, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::WitnessFails)
    );
    let mut backward = proof.clone();
    // Each secure SCC contains the two public outputs. Splitting its cycle
    // into singleton components makes a backward edge unavoidable.
    backward.components = Some(
        product_members(proof)
            .iter()
            .map(|state| fsl_replay::Component {
                states: vec![state.clone()],
                witness: fsl_replay::ComponentWitness::Trivial,
            })
            .collect(),
    );
    assert!(
        matches!(checked(&backward, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::BackwardEdge)
    );
    let mut alternative_order = proof.clone();
    alternative_order
        .components
        .as_mut()
        .expect("partition")
        .reverse();
    assert!(matches!(
        checked(&alternative_order, &limits),
        fsl_replay::ProductClosureCheck::Accepted
    ));
    // Removing a reached non-initial state must fail closure before the
    // component partition is examined.
    let mut successor_missing = false;
    for index in 0..product_members(proof).len() {
        let mut missing = proof.clone();
        product_members_mut(&mut missing).remove(index);
        if matches!(checked(&missing, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
            if rejection.rule == CertificateRule::SuccessorMissing)
        {
            successor_missing = true;
        }
    }
    assert!(
        successor_missing,
        "a non-initial member must be required by closure"
    );
    let mut missing = proof.clone();
    product_members_mut(&mut missing).clear();
    assert!(
        matches!(checked(&missing, &limits), fsl_replay::ProductClosureCheck::Rejected(rejection)
        if rejection.rule == CertificateRule::InitialMissing)
    );
    let tight = ModelCheckLimits {
        limits: fsl_eval::simulation::ExplorationLimits {
            max_states: 1,
            ..limits.limits
        },
        ..limits
    };
    assert_product_check(
        checked(proof, &tight),
        fsl_replay::ProductClosureCheck::Stopped {
            cause: fsl_replay::IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::MaxStates,
                value: 1,
                required: None,
            },
            tuple: None,
        },
    );
}

/// Missing component structure has its own locus even when no state key is
/// supplied. A zero recomputation budget must not hide that malformed shape.
#[trace("TC-646", "FR-163-AC-5")]
#[test]
fn hyper_product_missing_components_precedes_recomputation_for_both_forms() {
    use crate::hyper_world::{non_interference, opaque, Vault, World, EQUAL_INPUTS, STARTS};
    use fsl_replay::{
        check_product_closure, CertificateMember, HyperOutcome, ProductClosureRequest,
    };

    for declaration in [non_interference(EQUAL_INPUTS), opaque("")] {
        let world = World::new(Vault::Secure, false, &STARTS, &declaration);
        let cancel = Cancel::new();
        let outcome = world
            .run(ModelCheckLimits::default(), &cancel)
            .expect("proof");
        let certificates = match outcome {
            HyperOutcome::Holds { certificates, .. }
            | HyperOutcome::HoldsReduced { certificates, .. } => certificates,
            other => panic!("holding world: {other:?}"),
        };
        let subjects = [world.subject()];
        let request = ProductClosureRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: subjects
                    .iter()
                    .map(|subject| {
                        fsl_replay::checked_subject(
                            &subject.simulation,
                            subject.proof_bounds.clone(),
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
            meter: UNLIMITED,
        };
        let mut proof = certificates.into_iter().next().expect("one binding");
        proof.components = None;
        let limits = ModelCheckLimits {
            limits: fsl_eval::simulation::ExplorationLimits {
                max_states: 0,
                max_transitions: 0,
            },
            ..ModelCheckLimits::default()
        };
        for empty in [false, true] {
            if empty {
                product_members_mut(&mut proof).clear();
            }
            assert_product_check(
                check_product_closure(&request, &proof, &limits, &cancel).expect("core check"),
                fsl_replay::ProductClosureCheck::Rejected(CertificateRejection {
                    rule: CertificateRule::Malformed,
                    at: CertificateLocus::CertificateMember(CertificateMember::Components),
                }),
            );
        }
    }
}

/// A forged engine proof and a checker budget stop must reach settlement as
/// inconclusive and incomplete respectively; neither may retain certification.
#[trace("TC-646", "FR-163-AC-2", "FR-163-AC-4", "FR-182-AC-1")]
#[test]
fn hyper_product_rejection_and_checker_stop_never_settle_certified() {
    use crate::hyper_world::{non_interference, Vault, World, EQUAL_INPUTS, STARTS};
    use fsl_replay::{settle_hyper_check_with_source, HyperOutcome, ProductClosureRequest};

    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let cancel = Cancel::new();
    let mut outcome = world
        .run(ModelCheckLimits::default(), &cancel)
        .expect("proof");
    let subjects = [world.subject()];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.clone())
                        .expect("native checked owner")
                })
                .collect(),
            claim: (&world.extra.clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
        meter: UNLIMITED,
    };
    let limits = ModelCheckLimits::default();
    let mut output_owner = fixture_output_admission();
    let original_members = match &mut outcome {
        HyperOutcome::HoldsReduced { certificates, .. } => certificates,
        other => panic!("copy-swap proof: {other:?}"),
    }
    .first_mut()
    .map(product_members_mut)
    .map(std::mem::take)
    .expect("one reduced product certificate");
    let settled_forged = settle_hyper_check_with_source(
        outcome,
        &fsl_replay::HyperSettlementRequest {
            replay: {
                let mut replay = world.replay_request(&cancel);
                replay.subject = request.subject.clone();
                replay.meter = request.meter;
                replay.identity = limits.identity;
                replay.max_states = u64::try_from(limits.limits.max_states).unwrap();
                replay.max_witness_set = limits.max_witness_set;
                replay
            },
            limits: limits.clone(),
            requested: &[],
        },
        &mut output_owner,
    )
    .expect("settled core check");
    let record = settled_forged.record();
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::InitialMissing,
            ..
        })
    ));
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert!(record.certificates().is_empty());
    let mut outcome = settled_forged
        .into_source()
        .expect("the rejected original holding source is retained");
    let HyperOutcome::HoldsReduced { certificates, .. } = &mut outcome else {
        panic!("the original reduced proof source is restored: {outcome:?}");
    };
    *product_members_mut(&mut certificates[0]) = original_members;
    let tight = ModelCheckLimits {
        limits: fsl_eval::simulation::ExplorationLimits {
            max_states: 1,
            ..limits.limits
        },
        ..limits
    };
    let settled_tight = settle_hyper_check_with_source(
        outcome,
        &fsl_replay::HyperSettlementRequest {
            replay: {
                let mut replay = world.replay_request(&cancel);
                replay.subject = request.subject.clone();
                replay.meter = request.meter;
                replay.identity = tight.identity;
                replay.max_states = u64::try_from(tight.limits.max_states).unwrap();
                replay.max_witness_set = tight.max_witness_set;
                replay
            },
            limits: tight.clone(),
            requested: &[],
        },
        &mut output_owner,
    )
    .expect("settled core check");
    let record = settled_tight.record();
    assert!(matches!(
        record.value().incomplete_cause(),
        Some(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 1,
            required: None
        })
    ));
    assert_eq!(record.label(), ResultLabel::Failed);
    assert_eq!(record.execution(), Execution::ResourceIncomplete);
    assert!(record.certificates().is_empty());
}

/// Closure failure precedes a rejecting monitor member, even when that
/// rejecting member is initial and is visited before the missing successor.
#[trace("TC-646", "FR-163-AC-2", "FR-282-AC-8")]
#[test]
fn hyper_product_closure_is_checked_before_a_projected_violation() {
    use crate::hyper_world::{instance, Vault, World};
    use fsl_analyze::model_check::{retain, ProductStateId};
    use fsl_eval::hyper::{
        CheckedHyperLetters, CheckedStepMatch, ProjectedInputs, ProjectedProduct,
    };
    use fsl_replay::{
        check_product_closure, product_state_key, ProductClosureCertificate, ProductClosureRequest,
    };

    let declaration = crate::hyper_projected_support::aligned(&[])
        .replace("v.l", "v.h")
        .replace("v.h @ a = v.h @ b", "v.h @ a != v.h @ b");
    let world = World::busy(
        Vault::Busy,
        &crate::hyper_projected_support::IDLE,
        &declaration,
    );
    let subject = world.subject();
    let system = ModelSystem::new(subject.simulation.clone()).expect("subject");
    let systems = vec![&system; world.extra.clause.quantifiers().len()];
    let letters = CheckedHyperLetters::new(
        &world.package,
        &world.extra.evaluator_clause,
        systems.clone(),
    )
    .expect("letters");
    let matcher = CheckedStepMatch::new(&world.package, &world.extra.evaluator_clause);
    let cancel = Cancel::new();
    let instance = instance();
    let limits = ModelCheckLimits::default();
    let mut product = ProjectedProduct::new(ProjectedInputs {
        systems,
        instance: &instance,
        body: world.extra.evaluator_clause.formula(),
        profile: world.extra.evaluator_clause.profile(),
        align_skip: world.extra.evaluator_clause.align_skip(),
        letters: &letters,
        matcher: Some(&matcher),
        max_automaton_states: limits.max_automaton_states,
        meter: UNLIMITED,
        work_admission: &fsl_eval::hyper::UNLIMITED_HYPER_WORK_ADMISSION,
        cancel: &cancel,
    })
    .expect("projected product");
    product.start().expect("initial letters");
    let explored = retain(
        &product,
        limits.limits,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        None,
        || false,
    )
    .expect("retained product");
    let mut closure = explored
        .graph
        .states()
        .iter()
        .enumerate()
        .map(|(index, _)| {
            let state = explored
                .graph
                .state_at(&product, ProductStateId::from_index(index))
                .expect("the retained product path replays");
            product_state_key(&product.key(&state), Default::default()).expect("key")
        })
        .collect::<Vec<_>>();
    closure.sort();
    let mut proof = ProductClosureCertificate {
        form: filament_checked::model::hyper::HyperForm::ProjectionAligned,
        instance: instance
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect(),
        reduction: None,
        closure: fsl_replay::ProductClosure::Product(closure),
        components: None,
    };
    let subjects = [subject];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.clone())
                        .expect("native checked owner")
                })
                .collect(),
            claim: (&world.extra.clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
        meter: UNLIMITED,
    };
    assert!(
        matches!(check_product_closure(&request, &proof, &limits, &cancel).expect("check"),
        fsl_replay::ProductClosureCheck::Rejected(rejection) if rejection.rule == CertificateRule::ViolatingMember)
    );
    let initial = product
        .initial()
        .iter()
        .map(|state| {
            product_state_key(&product.key(state), Default::default()).expect("initial key")
        })
        .collect::<std::collections::BTreeSet<_>>();
    let missing_target = product
        .initial()
        .iter()
        .flat_map(|state| {
            product
                .successors(state)
                .expect("an initial product state expands")
                .successors
        })
        .map(|(_, next)| {
            product_state_key(&product.key(&next), Default::default()).expect("a successor key")
        })
        .find(|key| !initial.contains(key))
        .expect("the fixture has a successor outside its initial set");
    assert!(
        product_members(&proof).len() > initial.len(),
        "the product has non-initial successors"
    );
    product_members_mut(&mut proof).retain(|key| initial.contains(key));
    let fsl_replay::ProductClosureCheck::Rejected(rejection) =
        check_product_closure(&request, &proof, &limits, &cancel).expect("check")
    else {
        panic!("a missing product successor is rejected");
    };
    assert_eq!(rejection.rule, CertificateRule::SuccessorMissing);
    let CertificateLocus::HyperProductState(actual_target) = &rejection.at else {
        panic!("FR-282-AC-8 names the exact absent target product key");
    };
    assert_eq!(
        actual_target, &missing_target.0,
        "FR-282-AC-8 names the exact absent target product key"
    );
    let wire = serde_json::to_value(&rejection.at).expect("the missing target locus serializes");
    // FR-331's locus spells each component's state key as a State `{key}`.
    let mut expected =
        serde_json::to_value(&missing_target).expect("the missing target key serializes");
    for state in expected["states"].as_array_mut().expect("component keys") {
        *state = serde_json::json!({"key": state.take()});
    }
    assert_eq!(wire, expected);
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("HyperProductStateLocus"),
        &wire,
        "the missing target locus",
    );
}

/// HP-3's empty universal tuple is real data, independent of whether its
/// existential witness set is populated or empty.
#[trace("TC-646", "FR-163-AC-7")]
#[test]
fn hyper_product_zero_universal_keys_preserve_their_witness_sets() {
    use crate::hyper_world::{Vault, World, STARTS};
    use fsl_eval::hyper::Property;
    use fsl_eval::simulation::StateKey;
    use fsl_replay::ProductStateKey;

    let declaration = "hyper Hidden using inf over behaviours (v: V::Vault) \
        exists trace b of V exists trace c of V \
        match { b.step.Vault::step.i = c.step.Vault::step.i } \
        { holds(v.h @ b != v.h @ c) and always holds(v.l @ b = v.l @ c) }";
    for (vault, empty) in [(Vault::Secure, false), (Vault::Leaky, true)] {
        let world = World::new(vault, false, &STARTS, declaration);
        let explored = world.explore_witness();
        let (index, member) = explored
            .graph
            .states()
            .iter()
            .enumerate()
            .find(|(index, _member)| {
                matches!(&explored.states[*index].property, Property::Witnesses(set)
                if set.members().is_empty() == empty)
            })
            .expect("the product reaches the expected witness set");
        assert!(explored.states[index].components.is_empty());
        let key = ProductStateKey(StateKey::from_canonical_bytes(
            member
                .key
                .as_ref()
                .expect("exact graph retains keys")
                .clone(),
        ));
        let bytes = serde_json::to_vec(&key).expect("serialize actual product key");
        let read: serde_json::Value = serde_json::from_slice(&bytes).expect("read key document");
        assert_eq!(read["states"], serde_json::json!([]));
        let witnesses = read["witness_set"].as_array().expect("present witness set");
        assert_eq!(witnesses.is_empty(), empty);
        assert!(read.get("automaton_state").is_none());
        for witness in witnesses {
            assert_eq!(witness["states"].as_array().map(Vec::len), Some(2));
            assert!(witness["automaton_state"]
                .as_str()
                .is_some_and(|key| !key.is_empty()));
        }
    }
}

/// A secure search's component witnesses cannot certify the leaking
/// product, even if every leaking state and successor is supplied.
#[trace("TC-646", "FR-163-AC-3")]
#[test]
fn hyper_product_leaky_closure_rejects_the_secure_partition() {
    use crate::hyper_world::{non_interference, Vault, World, EQUAL_INPUTS, STARTS};
    use fsl_eval::simulation::StateKey;
    use fsl_replay::{check_product_closure, HyperOutcome, ProductClosureRequest, ProductStateKey};

    let declaration = non_interference(EQUAL_INPUTS);
    let secure = World::new(Vault::Secure, false, &STARTS, &declaration);
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let HyperOutcome::HoldsReduced {
        mut certificates, ..
    } = secure.run(limits, &cancel).expect("secure proof")
    else {
        panic!("secure copy-swap proof");
    };
    let mut proof = certificates.pop().expect("one binding");
    let leaky = World::new(Vault::Leaky, false, &STARTS, &declaration);
    let explored = leaky.explore();
    proof.reduction = None;
    *product_members_mut(&mut proof) = explored
        .graph
        .states()
        .iter()
        .map(|member| {
            ProductStateKey(StateKey::from_canonical_bytes(
                member
                    .key
                    .as_ref()
                    .expect("exact graph retains keys")
                    .clone(),
            ))
        })
        .collect();
    product_members_mut(&mut proof).sort();
    assert!(product_members(&proof).len() > secure.explore().graph.states().len());
    let subjects = [leaky.subject()];
    let request = ProductClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(&subject.simulation, subject.proof_bounds.clone())
                        .expect("native checked owner")
                })
                .collect(),
            claim: (&leaky.extra.clause)
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
        meter: UNLIMITED,
    };
    assert!(
        matches!(check_product_closure(&request, &proof, &limits, &cancel).expect("core check"),
        fsl_replay::ProductClosureCheck::Rejected(rejection) if rejection.rule == CertificateRule::NotPartition)
    );
}

fn product_members(
    proof: &fsl_replay::ProductClosureCertificate,
) -> &[fsl_replay::ProductStateKey] {
    match &proof.closure {
        fsl_replay::ProductClosure::Product(states) => states,
        fsl_replay::ProductClosure::Relation(_) => panic!("expected a temporal product"),
    }
}

fn product_members_mut(
    proof: &mut fsl_replay::ProductClosureCertificate,
) -> &mut Vec<fsl_replay::ProductStateKey> {
    match &mut proof.closure {
        fsl_replay::ProductClosure::Product(states) => states,
        fsl_replay::ProductClosure::Relation(_) => panic!("expected a temporal product"),
    }
}

/// FR-125-AC-13: over a subject with no initial state a clause has no
/// instance either; the checker refuses `NoInitialState`, never
/// `NoInstance`.
#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn a_clause_over_no_initial_state_is_refused_before_no_instance() {
    let mut world = world(CONTRACT, &[("c", 0)]);
    world.initial.clear();
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let checked = check_closure(
        &invariant.request(&world, UNLIMITED),
        &ClosureCertificate { states: Vec::new() },
        &ModelCheckLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(checked, Err(ClosureRefusal::NoInitialState)),
        "{checked:?}"
    );
}
