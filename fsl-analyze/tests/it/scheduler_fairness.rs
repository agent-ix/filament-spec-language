// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-212 and FR-217 (TC-657, TC-662): scheduler fairness over protocol
//! threads, the `scheduling adversarial` opt-out, the classes of protocol
//! fairness targets, and the replay of a protocol lasso against them.
//!
//! `Chatter` is FR-212-AC-1's protocol over this suite's `Cell` fixture:
//! its `Done` attempt applies `inc`, which takes `k.v` from 0 to 1, where
//! FR-212's applies `set` to `flag`, so the claim reads `k.v = 1` in place
//! of `k.flag = 1` and the TP-1 claim `k.v <= 1` in place of `k.flag <= 1`.
//! Its branches, channel premises and nodes are FR-212's.

use crate::fill::CellStarts as _;
use crate::route::TestRoot;
use crate::shared_world::ModelDocuments;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_semantic_value::checking::CheckMode;
use fsl_package::EmitLimits;
use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::ProtocolCheckRequest;
use fsl_analyze::model_check::{check_protocol, ModelCheckRefusal};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ProtocolSubject};
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::{
    FairnessOrigin, MemorySelection, ProtocolClass, ProtocolFairness, ProtocolSystem,
    ProtocolTarget, ProtocolTransition, ResolvedMemory, Sc, StepKind, ThreadPath,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::AtomReading;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::SourceIdentity;
use fsl_package::{CheckedPackage, ClockConfiguration, TemporalClockSelection};
use fsl_replay::{
    ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation, ModelTraceRefusal,
    ModelTraceReplayResult, ModelTraceSubject, ProofCertificate, ProtocolTraceSubject,
    ReplayLimits, ReplayRefusal, ResultLabel, TemporalCounterexample,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage, prelude::*};

use filament_checked::model::protocol::CheckedProtocolTarget;
use fsl_semantics::check::{
    CheckCause, PackageDeclarations, ProtocolAnchorCause, SemanticCheckRefusal, TemporalCause,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::Value;

fn resolved_wire(bytes: &[u8]) -> Value {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(
        fixture.bounds(),
        fixture.storage(),
    );
    fsl_package::wire_id::resolved_package_value(
        bytes,
        &traversal,
        IdentityLimits {
            input_bytes: 8_000_000,
        },
        fixture.bounds().cancel(),
    )
    .expect("wire JSON resolves within fixture bounds")
}

use crate::fill::{
    attempt, concrete_sc_system, contracts, document, fill_unit, instance, package_over,
    package_with, package_with_name, protocol, reachable, sc_system, single_object_document,
    subject, tcb_01_event_position_selection, unit_text, universe, v,
};
use crate::model_settle_support::{envelope_at, request};

/// `Chatter`'s channel: unordered, of capacity 2, with delivery `unknown`,
/// so its queued entries are duplicated and lost.
const CHANNEL: &str = "channel ch from w to w carries Boolean \
                       ordering unordered delivery unknown capacity 2 overflow block;";

/// `eventually holds(k.v = 1)` under infinite-trace.
const EVENTUALLY: &str = "temporal Eventually using t0 over (k: M::Cell) clock \"model-steps\" \
                          on origin { eventually holds(k.v = 1) }\n";

fn finite_profile_compensation_template() -> String {
    crate::protocol_compensation::refund("Main::Paid", "dec", 1, "false", "never", "true")
        .replace("using t0 clock", "using tb clock")
}

fn compensation_fairness_profiles() -> String {
    crate::fill::PROTOCOL_PROFILE.to_owned()
}

/// The TP-1 claim `always holds(k.v <= 1)`.
const BOUNDED: &str = "temporal Bounded using t0 over (k: M::Cell) clock \"model-steps\" \
                       on origin { always holds(k.v <= 1) }\n";

/// `Chatter`'s `run`: `s` sends `Tx` then attempts `Done`, `r` receives
/// `Tx`, joined `all`.
fn chatter_run() -> String {
    format!(
        "parallel Both {{ branch s sequence Sender {{ send Tx via ch as (tx: Boolean) {{ tx }}; {} }} \
         branch r receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; }} \
         join all [s, r];",
        attempt("Done", "inc", "IncPre, IncPost", "done", "true"),
    )
}

/// The `Chatter` unit with `members` beside its channel and `terminal any`,
/// and the clause `claim`.
fn chatter_body(members: &str, claim: &str) -> String {
    contracts("self.v = 0")
        + &protocol(
            "Chatter",
            &format!("{CHANNEL} terminal any; {members}"),
            &chatter_run(),
            "d",
        )
        + claim
}

/// The one atom of a claim over `k`, as the predicate `atom` of the bound
/// cell's `v`.
struct AtV(fn(i64) -> bool);

impl ModelLetters for AtV {
    crate::units::unguarded!();

    fn reads(&self, _atom: FormulaNodeId, _ctx: &EvalContext<'_>) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, fsl_eval::model_subject::AtomStop> {
        Ok(if (self.0)(v(state, &instance.key)) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

/// `k.v = 1`.
const IS_ONE: AtV = AtV(|value| value == 1);

/// `k.v <= 1`.
const AT_MOST_ONE: AtV = AtV(|value| value <= 1);

/// A `Chatter` unit from `c.v = 0`, with its checked package.
struct Chatter {
    body: String,
    documents: ModelDocuments,
    initial: Vec<DocumentRef>,
    checked: CheckedPackage,
    letters: &'static AtV,
    clause_index: usize,
}

impl Chatter {
    /// The unit with `members` and the clause `claim`, read by `letters`.
    fn new(members: &str, claim: &str, letters: &'static AtV) -> Self {
        let body = chatter_body(members, claim);
        Self::with_body("package", body, 0, letters)
    }

    fn with_prefix(prefix: &str, members: &str, claim: &str, letters: &'static AtV) -> Self {
        let body = chatter_body(members, &format!("{prefix}{claim}"));
        Self::with_body("other-package", body, 1, letters)
    }

    fn with_body(
        package_name: &str,
        body: String,
        clause_index: usize,
        letters: &'static AtV,
    ) -> Self {
        let mut documents = crate::fill::documents();
        let initial = vec![documents.start("s0", &[("c", 0)])];
        let checked = package_with_name(package_name, crate::fill::PROTOCOL_PROFILE, &body);
        Self {
            body,
            documents,
            initial,
            checked,
            letters,
            clause_index,
        }
    }

    fn subject(&self) -> ProtocolSubject<'_> {
        subject(
            &self.checked,
            &self.documents,
            self.initial.clone(),
            "Chatter",
            "c",
        )
    }

    fn clause(&self) -> &CheckedTemporalClause {
        self.checked.checked().temporal_clauses()[self.clause_index].clause()
    }

    fn item(&self) -> ModelCheckItem<'_> {
        ModelCheckItem::Clause {
            clause: self.clause(),
            letters: self.letters,
        }
    }

    /// The clause's fairness set over the subject (FR-212).
    fn fairness(&self) -> Vec<ProtocolFairness> {
        let evaluator_clause = self.clause();
        let targets: Vec<_> = evaluator_clause.protocol_fairness().to_vec();
        sc_system(&self.subject())
            .fairness_set_with_targets(self.clause().fairness(), &targets)
            .expect("the fairness set builds")
    }

    /// EN-1 over the clause.
    fn check(&self) -> Result<ModelCheckOutcome<ProtocolTransition>, ModelCheckRefusal> {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(),
                item: self.item(),
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
    }

    /// FR-217's replay of `payload` against this unit.
    fn replay<P>(&self, payload: P) -> Result<ModelTraceReplayResult, ReplayRefusal>
    where
        P: fsl_replay::FamilyPayload
            + std::borrow::Borrow<TemporalCounterexample<ProtocolTransition>>,
    {
        let unit = unit_text(&self.body).into_bytes();
        let node = &self.checked.checked().temporal_clauses()[self.clause_index];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        let subject = self.subject();
        crate::model_intake_support::replay_protocol_trace(
            request(
                &self.checked,
                &[],
                &document(),
                self.documents.snapshots.iter(),
                &unit,
            ),
            &ProtocolTraceSubject {
                model: ModelTraceSubject {
                    timed: None,
                    initial: self.initial.clone(),
                    universes: universe(&["c"]),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    stutter_closure: false,
                },
                protocol: "Chatter".to_owned(),
                over: instance("c"),
                roles: subject.roles.clone(),
                capacities: Vec::new(),
                memory: subject.memory.clone(),
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
            },
            &envelope_at(payload, clause_node, occurrence),
            None,
            ReplayLimits::default(),
        )
    }

    /// FR-127's record of `outcome`, its counterexample replayed by FR-217.
    fn settle(
        &self,
        outcome: ModelCheckOutcome<ProtocolTransition>,
    ) -> fsl_replay::SettledModelCheck<ProtocolTransition> {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_owner =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let certificate = fsl_analyze::model_check::protocol_certificate_request(
            self.subject(),
            &crate::route::TestRoot::new().exec(),
            &[],
            self.item(),
            None,
            None,
            None,
            None,
        )
        .expect("the protocol certificate route remains bounded")
        .expect("the protocol item names its package");
        let node = &self.checked.checked().temporal_clauses()[self.clause_index];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        let replay = crate::model_settle_support::source_trace_data(
            &self.checked,
            unit_text(&self.body).as_bytes(),
            clause_node,
            occurrence,
            &[],
        );
        fsl_replay::settle_protocol_check_with_source(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &certificate,
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                replay: Ok(replay),
            },
            &mut output_owner,
            &mut TestRoot::new().exec(),
        )
        .expect("the fixture native construction succeeds")
    }
}

/// Read one authored fairness list through the strict emitted-package form.
fn package_clause_fairness(
    chatter: &Chatter,
) -> Vec<filament_checked::model::protocol::CheckedProtocolFairness> {
    use fsl_package::{AnalysisView, BarePackage, BareSupply, V2ReadLimits};

    let selections = tcb_01_event_position_selection(&chatter.checked);
    let emission = fsl_package::emit(
        &chatter.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("the authored fairness emits");
    let wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    for node in nodes {
        let target = &node["body"]["operation"]["member"]["target"];
        if target["kind"] == "parallel_branch" {
            assert!(
                nodes
                    .iter()
                    .any(|node| node["node_id"] == target["parallel"]),
                "fairness target {} must name an emitted parallel; candidates {:?}",
                target["parallel"],
                nodes
                    .iter()
                    .filter(|node| node["semantic_form"] == "parallel")
                    .map(|node| &node["node_id"])
                    .collect::<Vec<_>>()
            );
        }
    }
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &chatter.documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("the emitted package strictly admits");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("identity rows join");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("equality rows join");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("package supply joins");
    let row = bare
        .claim_name("Eventually")
        .expect("the temporal claim is admitted");
    let occurrence = OccurrenceKey::new(
        bare.node_key(&row.declaration, witness_bounds, &witness_storage)
            .expect("claim node key fits")
            .expect("claim node key"),
        fixture_origin("claim", row.occurrence.ordinal),
    );
    let form = bare
        .temporal_clause_form(&occurrence, fixture_bounds(), fixture_storage())
        .expect("package clause form retains protocol targets");
    let metered = bare
        .temporal_clause_form_for_use(&occurrence, witness_bounds, &witness_storage)
        .expect("the original caller budget admits the protocol targets");
    assert_eq!(form.protocol_fairness, metered.protocol_fairness);
    form.protocol_fairness
        .into_iter()
        .map(|(fairness, _)| fairness)
        .collect()
}

/// The three scheduler constraints of `Chatter`: over `s`, `r` and the root.
fn chatter_schedulers() -> Vec<ProtocolTarget> {
    vec![
        ProtocolTarget::branch("Both", "s"),
        ProtocolTarget::branch("Both", "r"),
        ProtocolTarget::Root,
    ]
}

/// Each step's kind and node, in order; a channel step has no node.
fn shape(steps: &[fsl_replay::ModelStep<ProtocolTransition>]) -> Vec<(StepKind, Option<String>)> {
    steps
        .iter()
        .map(|step| {
            (
                step.transition.kind(),
                step.transition
                    .node()
                    .map(|node| node.rsplit('/').next().unwrap_or(node).to_owned()),
            )
        })
        .collect()
}

/// Part of FR-212-AC-1 (TC-657): `Chatter`'s fairness set for the
/// liveness claim holds exactly three `fair weak whole` constraints with
/// origin `scheduler`, over `s`, `r` and the root, and EN-1 finds no fair
/// accepting cycle: the lasso that starves `s` at `Done` is not fair under
/// `s`'s scheduler constraint, so the run holds with a component certificate
/// after exploring the whole product.
#[trace("TC-657", "FR-212-AC-1")]
#[test]
fn chatter_carries_three_scheduler_constraints_and_no_fair_counterexample() {
    let chatter = Chatter::new("", EVENTUALLY, &IS_ONE);
    let fairness = chatter.fairness();
    assert_eq!(fairness.len(), 3, "{fairness:?}");
    let targets: BTreeSet<ProtocolTarget> = fairness
        .iter()
        .map(|member| {
            assert_eq!(
                (member.kind(), member.granularity(), member.origin()),
                (
                    FairnessKind::Weak,
                    FairnessGranularity::Whole,
                    FairnessOrigin::Scheduler
                ),
            );
            member.target().clone()
        })
        .collect();
    assert_eq!(
        targets,
        chatter_schedulers().into_iter().collect::<BTreeSet<_>>()
    );
    let outcome = chatter.check().expect("the subject checks");
    let ModelCheckOutcome::Holds {
        certificate: ProofCertificate::Component(_),
        stats,
    } = &outcome
    else {
        panic!("{outcome:?}");
    };
    assert!(stats.product_states > 0, "{stats:?}");
    let record = chatter.settle(outcome);
    assert_eq!(record.record().label(), ResultLabel::Proved, "{record:?}");
}

/// Part of FR-212-AC-2 (TC-657), and FR-217-AC-4 (TC-662): with `scheduling
/// adversarial` the fairness set is empty and the same claim is refuted by
/// the lasso whose stem is `fork(Both)`, `send(Tx)` and whose loop is
/// `duplicate(ch, Tx)`, `lose(ch, Tx)`, `s` resting at `Done` throughout;
/// the lasso replays against the adversarial package, so the claim settles
/// `refuted`. The two compiled clause identities differ, and the exact
/// `Done` attempt identity stays enabled at every loop state without
/// appearing in the loop. The same lasso with the default package's scheduler
/// constraints as its fairness set, replayed against the default package,
/// refuses `invalid_runtime_input`/`invalid-value` as unfair: `s` is enabled
/// at every loop state and takes no step, and so is `r`, whose constraint
/// comes first in the set.
#[trace("TC-657", "TC-662", "FR-212-AC-2", "FR-217-AC-4")]
#[test]
fn scheduling_adversarial_admits_the_lasso_that_starves_a_branch() {
    let adversarial = Chatter::new("scheduling adversarial;", EVENTUALLY, &IS_ONE);
    let fair = Chatter::with_prefix(BOUNDED, "", EVENTUALLY, &IS_ONE);
    let adversarial_package = adversarial
        .checked
        .checked()
        .protocol_node_keys("Chatter")
        .and_then(|keys| keys.clause().clone())
        .expect("emitted protocol clause");
    let fair_package = fair
        .checked
        .checked()
        .protocol_node_keys("Chatter")
        .and_then(|keys| keys.clause().clone())
        .expect("emitted protocol clause");
    assert_ne!(
        adversarial_package, fair_package,
        "distinct package identities"
    );
    let adversarial_node = &adversarial.checked.checked().temporal_clauses()[0];
    let fair_node = &fair.checked.checked().temporal_clauses()[1];
    assert_ne!(adversarial_node.identity(), fair_node.identity());
    assert_ne!(
        OccurrenceKey::new(
            adversarial_node.identity().clone(),
            adversarial_node.claim().clone()
        ),
        OccurrenceKey::new(fair_node.identity().clone(), fair_node.claim().clone()),
        "distinct obligation identities from different clause occurrences"
    );
    assert!(adversarial.fairness().is_empty());
    let outcome = adversarial.check().expect("the protocol subject checks");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert!(!lasso.terminal_stutter);
    assert!(counterexample.fairness.is_empty());
    let (stem, cycle) = counterexample.prefix.split_at(lasso.entry);
    assert_eq!(
        shape(stem),
        [
            (StepKind::Fork, Some("Both".to_owned())),
            (StepKind::Send, Some("Tx".to_owned())),
        ]
    );
    assert_eq!(
        shape(cycle),
        [(StepKind::Duplicate, None), (StepKind::Lose, None)]
    );
    for step in cycle {
        assert_eq!(step.transition.channel_queue(), Some(("Chatter::ch", 0)));
    }
    // `s` rests at `Done` throughout: its attempt is enabled at every loop
    // state and no loop step is its. The witness keeps concrete
    // labels (FR-205-AC-13), so it replays on the concrete system.
    let subject = adversarial.subject();
    let system = concrete_sc_system(&subject);
    let s = ThreadPath::root(0).child("Both", "s", 0);
    let mut state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    let mut loop_states = Vec::new();
    for (index, step) in counterexample.prefix.iter().enumerate() {
        if index >= lasso.entry {
            loop_states.push(state.clone());
        }
        let (_, next) = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, next)| {
                *transition == step.transition
                    && fsl_eval::simulation::SubjectSystem::state_key(
                        &system,
                        next,
                        &TestRoot::new().exec(),
                    )
                    .expect("a key")
                    .1 == step.post_state
            })
            .expect("the step replays");
        state = next;
    }
    for at in &loop_states {
        let enabled = system
            .successors(at, &mut TestRoot::new().exec())
            .expect("expands")
            .successors;
        assert!(enabled.iter().any(|(transition, _)| {
            transition.kind() == StepKind::Attempt
                && transition.thread() == Some(&s)
                && transition.node() == Some("Both/s/Sender/Done")
        }));
    }
    assert!(cycle
        .iter()
        .all(|step| step.transition.node() != Some("Both/s/Sender/Done")));

    let record = adversarial.settle(outcome);
    assert_eq!(record.record().label(), ResultLabel::Refuted, "{record:?}");
    let outcome = record
        .into_source()
        .expect("restore the same original violated outcome");
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("the original violated variant is preserved");
    };
    let replayed = adversarial
        .replay(counterexample.as_ref())
        .expect("the lasso replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );

    let mut scheduled = counterexample.as_ref().fixture_copy();
    scheduled.fairness = fair.fairness();
    let Err(ReplayRefusal::ModelTrace(refusal)) = fair.replay(scheduled) else {
        panic!("an unfair lasso refuses");
    };
    let ModelTraceRefusal::UnfairProtocolLasso { constraint } = refusal.as_ref() else {
        panic!("{refusal:?}");
    };
    // `r`, whose `receive` the queued `Tx` keeps enabled, starves too; its
    // member is the first of the set in JCS order that the loop fails.
    assert_eq!(
        **constraint,
        ProtocolFairness::scheduler(ProtocolTarget::branch("Both", "r"))
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::InvalidRuntimeInput, "invalid-value")
    );
}

/// FR-217 "Behavior": a payload whose fairness set differs from the one the
/// recompiled clause and protocol give, here the adversarial lasso with no
/// constraint replayed against the default package, refuses
/// `stale_dependency`/`content-mismatch`, naming both sets.
#[trace("TC-662")]
#[test]
fn a_protocol_payload_without_the_scheduler_constraints_refuses() {
    let adversarial = Chatter::new("scheduling adversarial;", EVENTUALLY, &IS_ONE);
    let fair = Chatter::new("", EVENTUALLY, &IS_ONE);
    let ModelCheckOutcome::Violated { counterexample, .. } =
        adversarial.check().expect("the subject checks")
    else {
        panic!("a violation");
    };
    let Err(ReplayRefusal::ModelTrace(refusal)) = fair.replay(*counterexample) else {
        panic!("a stale fairness set refuses");
    };
    assert_eq!(
        *refusal,
        ModelTraceRefusal::ProtocolFairnessSet {
            payload: Vec::new(),
            recompiled: fair.fairness(),
        }
    );
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (Code::StaleDependency, "content-mismatch")
    );
}

/// FR-212-AC-4 (TC-657): the TP-1 claim `always holds(k.v <= 1)` over
/// `Chatter` settles `proved` with and without `scheduling adversarial`,
/// over the same reachable states: the scheduler constraints change no
/// safety verdict.
#[trace("TC-657", "FR-212-AC-4")]
#[test]
fn a_safety_verdict_is_the_same_with_and_without_the_scheduler() {
    let mut explored = Vec::new();
    for members in ["", "scheduling adversarial;"] {
        let chatter = Chatter::new(members, BOUNDED, &AT_MOST_ONE);
        let outcome = chatter.check().expect("the subject checks");
        assert!(
            matches!(&outcome, ModelCheckOutcome::Holds { .. }),
            "{members}: {outcome:?}"
        );
        let record = chatter.settle(outcome);
        assert_eq!(
            record.record().label(),
            ResultLabel::Proved,
            "{members}: {record:?}"
        );
        let outcome = record
            .into_source()
            .expect("restore the same original holding outcome");
        let ModelCheckOutcome::Holds { certificate, stats } = outcome else {
            panic!("the original holding variant is preserved");
        };
        explored.push((certificate, stats));
    }
    assert_eq!(explored[0], explored[1]);
}

/// The S3 refusal of the unit `body`, which must not check.
pub(crate) fn check_refusal(body: &str) -> SemanticCheckRefusal {
    let document = document();
    let text = unit_text(body);
    let fixture = FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture.bounds(), fixture.storage())
            .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the operation clauses parse");
    let mut refusals = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "package".to_owned(),
        built,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect_err("the unit refuses");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    refusals.remove(0)
}

/// The temporal cause of `refusal`.
pub(crate) fn temporal(refusal: &SemanticCheckRefusal) -> &TemporalCause {
    match &*refusal.cause {
        CheckCause::Temporal(cause) => cause,
        other => panic!("{other:?}"),
    }
}

/// `Chatter`'s liveness clause with the fairness constraint `fairness`.
fn with_constraint(members: &str, fairness: &str) -> String {
    chatter_body(members, &eventually_with(fairness))
}

/// `EVENTUALLY` with the fairness constraint `fairness`.
fn eventually_with(fairness: &str) -> String {
    format!(
        "temporal Eventually using t0 over (k: M::Cell) clock \"model-steps\" \
         on origin {{ {fairness} eventually holds(k.v = 1) }}\n"
    )
}

/// FR-212-AC-3 (TC-657): over `Chatter`, branch and attempt targets survive
/// S3 and S4 with their checked node identities. `fair weak Missing` refuses
/// `missing_declaration`/`missing-name`, and a second `scheduling` member
/// `ambiguous_declaration`/`ambiguous-name`.
#[trace("TC-657", "FR-212-AC-3", "FR-940-AC-74")]
#[test]
fn protocol_targets_resolve_and_classes_hold_their_threads_steps() {
    let paired = |fairness: &str| {
        let body = contracts("self.v = 0")
            + &protocol(
                "Chatter",
                &format!("{CHANNEL} requires temporal Eventually; terminal any;"),
                &chatter_run(),
                "d",
            )
            + &eventually_with(fairness);
        Chatter::with_body("package", body, 0, &IS_ONE)
    };
    let branch = paired("fair weak whole Chatter::Both::s;");
    let protocol = branch
        .checked
        .checked()
        .protocol("Chatter")
        .expect("protocol");
    let parallel = protocol
        .controls()
        .controls()
        .iter()
        .find(|control| control.name() == "Both")
        .expect("Both");
    let fairness = branch.clause().protocol_fairness();
    assert_eq!(fairness.len(), 1);
    assert_eq!(
        fairness[0].target(),
        &CheckedProtocolTarget::Branch {
            parallel: parallel.node(),
            branch: "s".to_owned(),
        }
    );
    assert_eq!(
        package_clause_fairness(&branch),
        branch.clause().protocol_fairness().to_vec(),
        "strict package read retains branch target identity"
    );
    assert!(branch.fairness().iter().any(|member| matches!(
        member.target(),
        ProtocolTarget::Branch { parallel: path, branch } if path == "Both" && branch == "s"
    )));
    let branch_selections = tcb_01_event_position_selection(&branch.checked);
    let branch_emission = fsl_package::emit(
        &branch.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&branch_selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("typed branch fairness emits with its selected TCB-01 clock");
    let branch_wire = branch_emission.package().bytes();
    assert!(String::from_utf8_lossy(branch_wire).contains("parallel_branch"));

    let attempt = paired("fair weak each Chatter::Done;");
    let protocol = attempt
        .checked
        .checked()
        .protocol("Chatter")
        .expect("protocol");
    let done = protocol
        .controls()
        .controls()
        .iter()
        .find(|control| control.name() == "Done")
        .expect("Done");
    assert_eq!(
        attempt
            .clause()
            .protocol_fairness()
            .first()
            .expect("target")
            .target(),
        &CheckedProtocolTarget::AttemptNode { node: done.node() }
    );
    assert_eq!(
        package_clause_fairness(&attempt),
        attempt.clause().protocol_fairness().to_vec(),
        "strict package read retains attempt target identity"
    );
    assert!(attempt.fairness().iter().any(|member| matches!(
        member.target(),
        ProtocolTarget::AttemptNode { node } if node == "Both/s/Sender/Done"
    )));
    let attempt_selections = tcb_01_event_position_selection(&attempt.checked);
    let attempt_emission = fsl_package::emit(
        &attempt.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&attempt_selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("typed attempt fairness emits with its selected TCB-01 clock");
    let attempt_wire = attempt_emission.package().bytes();
    assert!(String::from_utf8_lossy(attempt_wire).contains("attempt_node"));

    let ordered = paired(
        "fair weak each Chatter::Done; fair weak whole Chatter::Both::s; fair strong whole Chatter;"
    );
    assert_eq!(
        package_clause_fairness(&ordered),
        ordered.clause().protocol_fairness().to_vec(),
        "package reader preserves first-occurrence order across target classes"
    );
    let missing = check_refusal(&with_constraint("", "fair weak Missing;"));
    assert!(
        matches!(temporal(&missing), TemporalCause::UnresolvedFairnessOperation { name, .. } if name == "Missing"),
        "{missing:?}"
    );
    assert_eq!(
        (missing.cause.code(), missing.cause.cause()),
        (Code::MissingDeclaration, Some("missing-name"))
    );
    let twice = check_refusal(&chatter_body(
        "scheduling adversarial; scheduling adversarial;",
        EVENTUALLY,
    ));
    assert_eq!(
        (twice.cause.code(), twice.cause.cause()),
        (Code::AmbiguousDeclaration, Some("ambiguous-name")),
        "{twice:?}"
    );
    let CheckCause::ProtocolAnchor(anchor) = &*twice.cause else {
        panic!("{twice:?}");
    };
    let ProtocolAnchorCause::Ambiguous { name, loci, span } = anchor.as_ref() else {
        panic!("{twice:?}");
    };
    let text = unit_text(&chatter_body(
        "scheduling adversarial; scheduling adversarial;",
        EVENTUALLY,
    ));
    let first = text.find("scheduling").expect("a first member");
    assert_eq!(name, "scheduling");
    assert_eq!(loci.len(), 2, "{loci:?}");
    assert_eq!(loci[0].start, first, "the first member is named");
    assert_eq!(loci[1], *span, "the refusal sits at the second");
    assert!(span.start > first);

    let fill = crate::protocol_system::Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let subject = fill.subject("Fill");
    let system = sc_system(&subject);
    let root = ProtocolFairness::scheduler(ProtocolTarget::Root);
    let left = ProtocolFairness::scheduler(ProtocolTarget::branch("Main/Both", "left"));
    let mut classes: [BTreeSet<(StepKind, String)>; 2] = Default::default();
    for state in reachable(&system) {
        for (transition, _) in &state.steps {
            for (class, member) in classes.iter_mut().zip([&root, &left]) {
                if member.class_of(transition) == Some(ProtocolClass::Whole) {
                    class.insert((
                        transition.kind(),
                        transition.node().unwrap_or_default().to_owned(),
                    ));
                }
            }
        }
    }
    let [root_class, left_class] = classes;
    assert_eq!(
        root_class,
        BTreeSet::from([
            (StepKind::Fork, "Main/Both".to_owned()),
            (StepKind::Join, "Main/Both".to_owned()),
            (StepKind::Finish, "Done".to_owned()),
        ])
    );
    assert_eq!(
        left_class,
        BTreeSet::from([(StepKind::Attempt, "Main/Both/left/A".to_owned())])
    );
}

/// operation and protocol-target fairness members lower in the
/// source order of their first occurrence when the forms are interleaved.
#[trace("TC-657")]
#[test]
fn interleaved_operation_and_protocol_fairness_preserves_source_order() {
    let chatter = Chatter::new(
        "",
        &eventually_with(
            "fair weak each Chatter::Done; fair strong each M::Cell::inc; fair weak whole Chatter::Both::s;",
        ),
        &IS_ONE,
    );
    let selections = tcb_01_event_position_selection(&chatter.checked);
    let emitted = fsl_package::emit(
        &chatter.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("mixed fairness emits with its selected TCB-01 clock");
    // The resolved form: a node's ids name graph positions, not operand slots.
    let wire = resolved_wire(emitted.package().bytes());
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic graph nodes");
    let clause = nodes
        .iter()
        .find(|node| node["semantic_form"] == "temporal_clause")
        .expect("temporal clause");
    let members = clause["body"]["arguments"][4]["members"]
        .as_array()
        .expect("fairness members");
    let targets: Vec<_> = members
        .iter()
        .map(|reference| {
            let target_id = &reference["target"];
            let node = nodes
                .iter()
                .find(|node| &node["node_id"] == target_id)
                .expect("fairness node");
            let target = &node["body"]["operation"]["member"]["target"];
            match target["kind"].as_str().expect("target kind") {
                "attempt_node" => "attempt:Done".to_owned(),
                "operation" => format!("operation:{}", target["name"].as_str().unwrap()),
                "parallel_branch" => "parallel_branch".to_owned(),
                other => panic!("unexpected target kind {other}"),
            }
        })
        .collect();
    assert_eq!(
        targets,
        ["attempt:Done", "operation:inc", "parallel_branch",]
    );
}

/// FR-508-AC-3: a compensation selecting the finite event-position profile
/// emits and classifies its compensation transitions.
#[trace("TC-1303", "FR-508-AC-3")]
#[test]
fn a_compensation_uses_its_finite_temporal_profile() {
    let template = finite_profile_compensation_template();
    let run = crate::protocol_compensation::pay_run("");
    let body = contracts("self.v = 0")
        + crate::protocol_compensation::REFUND
        + &protocol("Pay", &template, &run, "d");
    let mut documents = crate::fill::documents();
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let profiles = compensation_fairness_profiles();
    let checked = package_with(&profiles, &body);
    let pay_subject = subject(&checked, &documents, initial.clone(), "Pay", "c");
    let system = sc_system(&pay_subject);
    let mut selections = tcb_01_event_position_selection(&checked);
    let source = checked.checker_record().source();
    selections.extend(
        checked
            .checked()
            .protocols()
            .iter()
            .zip(checked.checker_record().protocol_facts())
            .flat_map(|(protocol, facts)| {
                protocol
                    .obligations()
                    .compensations()
                    .iter()
                    .enumerate()
                    .filter(|(_, template)| {
                        template.temporal_profile()
                            == Some(filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension)
                    })
                    .map(move |(index, _)| {
                        fsl_package::temporal_clock_selection(
                            source.clone(),
                            facts
                                .compensation_span(index)
                                .expect("the checker keeps the span of each template"),
                            ClockConfiguration::EventPosition {
                                sequence_authority: "compensation-events".into(),
                            },
                        )
                    })
            }),
    );
    let emission = fsl_package::emit(
        &checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("compensation emits with its selected TCB-01 clock");
    let wire = emission.package().bytes();
    let wire: Value = serde_json::from_slice(wire).expect("emitted checked-package JSON");
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("emitted semantic graph");
    assert!(nodes
        .iter()
        .any(|node| node["semantic_form"] == "compensation"));
    let reached = reachable(&system);
    assert!(reached.iter().any(|state| {
        state
            .steps
            .iter()
            .any(|(step, _)| matches!(step.kind(), StepKind::CAttempt | StepKind::CEnd))
    }));
}

/// Every object below `value` whose `kind` is `kind`.
fn objects_of_kind<'a>(value: &'a Value, kind: &str, found: &mut Vec<&'a Value>) {
    match value {
        Value::Object(members) => {
            if members.get("kind").and_then(Value::as_str) == Some(kind) {
                found.push(value);
            }
            members
                .values()
                .for_each(|member| objects_of_kind(member, kind, found));
        }
        Value::Array(items) => items
            .iter()
            .for_each(|item| objects_of_kind(item, kind, found)),
        _ => {}
    }
}

/// QSL-1705 (TC-657): an authored fairness constraint naming one
/// compensation template lowers to that template's own node. `Zeta` is
/// declared before `Alpha`, so the declaration order is the reverse of the
/// name order, and each constraint targets the node whose declaration
/// carries its name.
#[trace("TC-657", "FR-212-AC-3", "FR-940-AC-74")]
#[test]
fn an_authored_constraint_targets_its_own_compensation_templates_node() {
    // Binder names are unique across the protocol's templates.
    let template = |name: &str| {
        crate::protocol_compensation::refund("Main::Paid", "dec", 1, "false", "never", "true")
            .replace("compensate Refund", &format!("compensate {name}"))
            .replace("fwd", &format!("fwd{name}"))
            .replace("(f:", &format!("(f{name}:"))
            .replace("{ f }", &format!("{{ f{name} }}"))
            .replace("(e:", &format!("(e{name}:"))
            .replace(", l:", &format!(", l{name}:"))
            .replace("(r:", &format!("(r{name}:"))
    };
    let templates = format!("{} {}", template("Zeta"), template("Alpha"));
    let run = crate::protocol_compensation::pay_run("");
    for name in ["Zeta", "Alpha"] {
        let claim = format!(
            "temporal Live using t0 over (k: M::Cell) clock \"model-time\" \
             on origin {{ fair weak each Pay::{name}; eventually holds(k.v = 0) }}\n"
        );
        let protocol_body = contracts("self.v = 0")
            + crate::protocol_compensation::REFUND
            + &protocol("Pay", &templates, &run, "d");
        let body = protocol_body.clone() + &claim;
        let model = single_object_document();
        let fixture = FixtureContext::new();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the fixture model admits");
        let checked = package_over(
            model,
            "package",
            &(compensation_fairness_profiles() + "profile t0 = \"filament.temporal.timed/v1\";\n"),
            &body,
        );
        let emission = fsl_package::emit(
            &checked,
            &fsl_package::EmitRequest {
                temporal_selections: Some(&[]),
                ..fsl_package::EmitRequest::new(EmitLimits::fixture())
            },
        )
        .expect("the unit emits");
        let wire: Value =
            serde_json::from_slice(emission.package().bytes()).expect("emitted checked package");
        let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
        let template = nodes
            .iter()
            .find(|node| {
                node["semantic_form"] == "compensation"
                    && node["declaration"]["qualified_name"][2] == name
            })
            .unwrap_or_else(|| panic!("the template {name}"));
        let mut targets = Vec::new();
        objects_of_kind(&wire, "compensation_template", &mut targets);
        assert_eq!(targets.len(), 1, "{name}: {targets:?}");
        assert_eq!(targets[0]["node"], template["node_id"], "{name}");

        // Read the emitted bytes through strict package admission and the
        // real temporal-clause form, then compare the typed target to the
        // checked source clause.
        use fsl_package::{AnalysisView, BarePackage, BareSupply, V2ReadLimits};
        let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
        let (_, witness_storage) =
            V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
        let admitted = fsl_package::admit_checked_package(
            emission.package().bytes(),
            &packages,
            V2ReadLimits::fixture(),
        )
        .expect("the emitted package admits");
        let identities =
            fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
                .expect("identity rows join");
        let equality =
            fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
                .expect("equality rows join");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                witness_bounds,
                &witness_storage,
            )
            .expect("package supply joins");
        let row = bare.claim_name("Live").expect("the claim is admitted");
        let occurrence = OccurrenceKey::new(
            bare.node_key(&row.declaration, witness_bounds, &witness_storage)
                .expect("claim node key fits")
                .expect("claim node key"),
            fixture_origin("claim", row.occurrence.ordinal),
        );
        let package_form = bare
            .temporal_clause_form(&occurrence, fixture_bounds(), fixture_storage())
            .expect("package form retains compensation fairness");
        let source_clause = checked.checked().temporal_clauses()[0].clause();
        let expected: Vec<_> = source_clause.protocol_fairness().to_vec();
        let actual: Vec<_> = package_form
            .protocol_fairness
            .iter()
            .map(|(fairness, _)| fairness.clone())
            .collect();
        assert_eq!(actual, expected, "{name}: typed source/package targets");
        let runtime_checked = package_with(&compensation_fairness_profiles(), &protocol_body);
        let documents = crate::fill::documents();
        let evaluator = source_clause;
        crate::package_protocol_forms::with_routes(
            &runtime_checked,
            || subject(&runtime_checked, &documents, Vec::new(), "Pay", "c"),
            "Pay",
            |source, package, _| {
                let source_fairness = sc_system(source)
                    .fairness_set_with_targets(evaluator.fairness(), evaluator.protocol_fairness())
                    .expect("source compensation targets resolve");
                let package_system = ProtocolSystem::new_package(
                    ModelSystem::new(
                        package.model.simulation.clone(),
                        &mut TestRoot::new().exec(),
                    )
                    .expect("package model"),
                    package,
                    Sc,
                    &mut TestRoot::new().exec(),
                )
                .expect("package protocol");
                let package_fairness = package_system
                    .fairness_set_with_targets(evaluator.fairness(), evaluator.protocol_fairness())
                    .expect("package compensation targets resolve");
                assert_eq!(
                    package_fairness, source_fairness,
                    "{name}: runtime target classes retain the selected template"
                );
                assert!(package_fairness.iter().any(|fairness| {
                    fairness.origin() == FairnessOrigin::Authored
                        && matches!(fairness.target(), ProtocolTarget::CompensationTemplate { template }
                            if template == &format!("Pay::{name}"))
                }));
            },
        );
    }
}

/// FR-212 Outputs (TC-657): an authored operation constraint over a protocol
/// subject enters the fairness set beside the three scheduler constraints,
/// with origin `authored` and the written strength and granularity, and the
/// set stays in ascending JCS order.
#[trace("TC-657")]
#[test]
fn an_authored_operation_constraint_joins_the_scheduler_constraints() {
    let chatter = Chatter::new(
        "",
        &eventually_with("fair strong each M::Cell::inc;"),
        &IS_ONE,
    );
    let fairness = chatter.fairness();
    assert_eq!(fairness.len(), 4, "{fairness:?}");
    let [authored] = fairness
        .iter()
        .filter(|member| member.origin() == FairnessOrigin::Authored)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one authored member: {fairness:?}");
    };
    assert_eq!(
        (authored.kind(), authored.granularity()),
        (FairnessKind::Strong, FairnessGranularity::Each)
    );
    assert!(
        matches!(authored.target(), ProtocolTarget::Operation { .. }),
        "{authored:?}"
    );
    let keys: Vec<Vec<u8>> = fairness
        .iter()
        .map(|member| {
            filament_canonical::to_vec(member, filament_canonical::Limits::new(4096))
                .expect("a member encodes")
        })
        .collect();
    assert!(keys.windows(2).all(|pair| pair[0] < pair[1]), "{keys:?}");
}

/// FR-228-AC-11: a liveness clause over `Chatter` with `Chatter::Both`
/// resolved to `ra` is decided under visibility fairness, never refused as
/// unsupported. This replaces the refusal `liveness_over_an_ra_parallel_refuses`
/// asserts, which the decided behaviour retires.
#[trace("TC-2025", "FR-228-AC-11", "FSpec-TC-1524", "FSpec-FR-437-AC-16")]
#[test]
fn liveness_over_an_ra_parallel_is_decided_under_visibility_fairness() {
    let base = Chatter::new("", EVENTUALLY, &IS_ONE);
    let chatter = Chatter::with_body(
        "ra-liveness",
        base.body
            .replace("delivery unknown", "delivery exactly-once-premise"),
        0,
        &IS_ONE,
    );
    let mut subject = chatter.subject();
    let checked = chatter
        .checked
        .checked()
        .protocol("Chatter")
        .expect("the protocol");
    subject.memory = ResolvedMemory::resolve(
        checked,
        &[MemorySelection {
            parallel: "Chatter::Both".to_owned(),
            model: MemoryModelName::Ra,
        }],
    )
    .expect("the selection resolves");
    let outcome = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject,
            item: chatter.item(),
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: Some(2),
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut TestRoot::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("an ra liveness clause is decided: {refusal:?}"));
    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
        ),
        "{outcome:?}"
    );
}

/// The `Chatter` unit without a clause, and the checked protocol target the
/// clause `fair weak whole Chatter::Both::s;` of the same unit carries.
pub(crate) fn chatter_without_clause_and_its_authored_target() -> (
    String,
    filament_checked::model::protocol::CheckedProtocolFairness,
) {
    let with_target = Chatter::new(
        "",
        &eventually_with("fair weak whole Chatter::Both::s;"),
        &IS_ONE,
    );
    let target = with_target
        .clause()
        .protocol_fairness()
        .first()
        .expect("the clause carries one protocol target")
        .clone();
    (chatter_body("", ""), target)
}

/// QSL-4214: the closure checker resolves the clause's fairness set with
/// its authored protocol-node targets, as the producer does, so the honest
/// component certificate of a clause with an authored attempt or branch
/// target is accepted.
fn component_checker_accepts_proof_under(fairness: &str) {
    {
        // The package admits a protocol-targeted fairness only on a clause
        // the protocol lists in its `requirements`.
        let body = contracts("self.v = 0")
            + &eventually_with(fairness)
            + &protocol(
                "Chatter",
                &format!("{CHANNEL} requires temporal Eventually; terminal any;"),
                &chatter_run(),
                "d",
            );
        let chatter = Chatter::with_body("package", body, 0, &IS_ONE);
        assert_eq!(chatter.clause().protocol_fairness().len(), 1, "{fairness}");
        let selections = tcb_01_event_position_selection(&chatter.checked);
        let outcome = check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &selections,
                subject: chatter.subject(),
                item: chatter.item(),
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the subject checks");
        let ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(certificate),
            ..
        } = &outcome
        else {
            panic!("{fairness}: {outcome:?}");
        };
        let request = crate::model_intake_support::with_protocol_certificate_provision(
            fsl_analyze::model_check::protocol_certificate_request(
                chatter.subject(),
                &crate::route::TestRoot::new().exec(),
                &selections,
                chatter.item(),
                None,
                None,
                None,
                None,
            )
            .expect("the protocol certificate route remains bounded")
            .expect("the protocol item names its package"),
            &chatter.checked,
            &selections,
        );
        let checked = fsl_replay::check_protocol_components(
            &request,
            certificate,
            &ModelCheckLimits::default(),
            &mut TestRoot::new().exec(),
        );
        assert!(
            matches!(checked, Ok(fsl_replay::TemporalCertificateCheck::Accepted)),
            "{fairness}: {checked:?}"
        );
    }
}

/// QSL-4214: an authored branch target, `fair weak whole Chatter::Both::s`.
#[trace("FR-212-AC-3")]
#[test]
fn the_component_checker_accepts_a_proof_under_an_authored_branch_target() {
    component_checker_accepts_proof_under("fair weak whole Chatter::Both::s;");
}

/// QSL-4214: an authored attempt-node target, `fair weak each Chatter::Done`.
#[trace("FR-212-AC-3")]
#[test]
fn the_component_checker_accepts_a_proof_under_an_authored_attempt_target() {
    component_checker_accepts_proof_under("fair weak each Chatter::Done;");
}

/// FR-212-AC-3: the package route admits a protocol root target that closes
/// the required-temporal reference cycle, and keeps fork, join and finish in
/// the root fairness class.
#[trace("FR-212-AC-3", "FR-940-AC-74")]
#[test]
fn a_root_fairness_target_on_a_requiring_protocol_emits_and_owns_its_steps() {
    let body = contracts("self.v = 0")
        + &eventually_with("fair weak whole Chatter;")
        + &protocol(
            "Chatter",
            &format!("{CHANNEL} requires temporal Eventually; terminal any;"),
            &chatter_run(),
            "d",
        );
    let chatter = Chatter::with_body("package", body, 0, &IS_ONE);
    assert_eq!(
        package_clause_fairness(&chatter),
        chatter.clause().protocol_fairness().to_vec(),
        "strict package read retains the root target identity"
    );
    let selections = tcb_01_event_position_selection(&chatter.checked);
    let emitted = fsl_package::emit(
        &chatter.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("the root fairness target emits through the package route");
    let wire = resolved_wire(emitted.package().bytes());
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic graph nodes");
    let root = nodes
        .iter()
        .find(|node| node["semantic_form"] == "protocol_clause")
        .expect("protocol root clause");
    let fairness = nodes
        .iter()
        .find(|node| {
            node["semantic_form"] == "fairness"
                && node["body"]["operation"]["member"]["target"]["kind"] == "protocol_root"
        })
        .expect("root fairness node");
    assert_eq!(
        fairness["body"]["operation"]["member"]["target"]["node"], root["node_id"],
        "the authored root target resolves to the requiring protocol's clause"
    );

    let root_fairness = chatter
        .fairness()
        .into_iter()
        .find(|member| matches!(member.target(), ProtocolTarget::Root))
        .expect("checked root fairness member");
    let subject = chatter.subject();
    let system = sc_system(&subject);
    let mut class = BTreeSet::new();
    for state in reachable(&system) {
        for (transition, _) in &state.steps {
            if root_fairness.class_of(transition) == Some(ProtocolClass::Whole) {
                class.insert((
                    transition.kind(),
                    transition.node().unwrap_or_default().to_owned(),
                ));
            }
        }
    }
    assert_eq!(
        class,
        BTreeSet::from([
            (StepKind::Fork, "Both".to_owned()),
            (StepKind::Join, "Both".to_owned()),
            (StepKind::Finish, "Done".to_owned()),
        ])
    );
}

/// FR-338: the independent closure checker re-admits the package-route
/// branch fairness target and refuses a proof set missing a reached successor.
#[trace("FR-212-AC-3", "FR-338-AC-1")]
#[test]
fn package_route_closure_refuses_a_forged_set_with_an_authored_branch_target() {
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{AnalysisView, BarePackage, BareSupply, V2ReadLimits};
    use fsl_replay::{check_protocol_components, ProofCertificate, TemporalCertificateCheck};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let fairness = "fair weak whole Chatter::Both::s;";
    let body = contracts("self.v = 0")
        + &eventually_with(fairness)
        + &protocol(
            "Chatter",
            &format!("{CHANNEL} requires temporal Eventually; terminal any;"),
            &chatter_run(),
            "d",
        );
    let chatter = Chatter::with_body("package", body, 0, &IS_ONE);
    assert_eq!(chatter.clause().protocol_fairness().len(), 1);
    let selections = tcb_01_event_position_selection(&chatter.checked);
    let emitted = fsl_package::emit(
        &chatter.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("the authored protocol fairness target emits");
    let admitted = fsl_package::admit_checked_package(
        emitted.package().bytes(),
        &chatter.documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("the emitted package admits");
    let join_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, join_storage) = V2ReadLimits::fixture().execution_resources(join_bounds.cancel());
    let identities = fsl_package::identity_rows(&emitted, &admitted, join_bounds, &join_storage)
        .expect("the package identity rows join");
    let equality = fsl_package::equality_witness(&emitted, &admitted, join_bounds, &join_storage)
        .expect("the package equality witness joins");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            join_bounds,
            &join_storage,
        )
        .expect("the admitted package supply joins");
    let input = PackageModelInput::of_bounded(
        &bare,
        &chatter.documents.packages,
        ModelNormalizationLimits::default(),
        join_bounds,
        &join_storage,
    )
    .expect("the package model input is complete");
    let package_subject = || {
        let mut package = chatter.subject();
        package.model.simulation.input = input.input();
        package.memory = ResolvedMemory::resolve_package(
            &bare
                .protocol_execution_named("Chatter")
                .expect("the protocol selection reads")
                .expect("Chatter is selected"),
            &[],
        )
        .expect("the package fairness route resolves");
        package
    };
    assert!(package_subject()
        .model
        .simulation
        .source_package()
        .is_none());

    let limits = ModelCheckLimits::default();
    let outcome = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &selections,
            subject: chatter.subject(),
            item: chatter.item(),
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits,
            ignore_memory_constraints: false,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the package-route closure producer runs");
    let certificate = match outcome {
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Component(certificate),
            ..
        } => certificate,
        other => panic!("the fair eventually claim produces a closure proof: {other:?}"),
    };
    let evaluator_clause = chatter.clause();
    let fixture = FixtureContext::new();
    let claim = fsl_replay::ClauseIdentity::of_admitted(
        &bare,
        &evaluator_clause,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the package declares the authored temporal clause")
    .occurrence()
    .clone();
    let (package_evaluator, _) = input
        .temporal_clause_with_source(
            &claim,
            u64::MAX,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder(),
        )
        .unwrap_or_else(|refusal| {
            panic!("the package input resolves its emitted claim occurrence: {refusal:?}")
        });
    assert_eq!(
        package_evaluator.protocol_fairness(),
        evaluator_clause.protocol_fairness(),
        "the package reader preserves the producer's authored protocol target"
    );
    let request = fsl_analyze::model_check::protocol_certificate_request(
        package_subject(),
        &crate::route::TestRoot::new().exec(),
        &[],
        chatter.item(),
        None,
        None,
        None,
        Some(&claim),
    )
    .expect("the protocol certificate route remains bounded")
    .expect("the package route resolves the checked claim");
    assert!(
        matches!(
            check_protocol_components(&request, &certificate, &limits, &mut TestRoot::new().exec())
                .expect("the package-route checker admits"),
            TemporalCertificateCheck::Accepted
        ),
        "the checker reconstructs the authored branch fairness target from the package"
    );
    let mut forged = certificate;
    assert!(
        forged.closure.states.len() > 1,
        "the closure includes a reached successor"
    );
    forged.closure.states.pop();
    assert!(
        matches!(
            check_protocol_components(&request, &forged, &limits, &mut TestRoot::new().exec())
                .expect("the forged proof remains well-formed"),
            TemporalCertificateCheck::Rejected(_)
        ),
        "the checker refuses a set missing a reached protocol member"
    );
}

/// QSL-4214 part A, source route: `clause_constraints` resolves the clause's
/// authored protocol-node targets. `fair weak whole Chatter::Both::s` adds
/// one constraint over the reachable transitions; with `&[]` (the former
/// `fairness_set(authored)` behaviour) that constraint is missing.
#[trace("FR-212-AC-3")]
#[test]
fn clause_constraints_include_the_authored_protocol_target() {
    use fsl_eval::fairness::Identity;
    use fsl_eval::simulation::SubjectSystem;

    let chatter = Chatter::new(
        "",
        &eventually_with("fair weak whole Chatter::Both::s;"),
        &IS_ONE,
    );
    let subject = chatter.subject();
    let system = sc_system(&subject);
    let mut transitions: Vec<ProtocolTransition> = Vec::new();
    for state in reachable(&system) {
        for (transition, _) in &state.steps {
            if !transitions.contains(transition) {
                transitions.push(transition.clone());
            }
        }
    }
    let evaluator = chatter.clause();
    let targets = evaluator.protocol_fairness().to_vec();
    assert_eq!(targets.len(), 1);
    let numbering = |transition: &ProtocolTransition| {
        Ok(transitions
            .iter()
            .position(|candidate| candidate == transition)
            .map(|index| Identity::new(index as u64)))
    };
    let authored = chatter.clause().fairness();

    let with = system
        .clause_constraints(authored, &targets, &transitions, &numbering)
        .expect("the constraints resolve");
    let without = system
        .clause_constraints(authored, &[], &transitions, &numbering)
        .expect("the constraints resolve");
    let old = fsl_eval::simulation::protocol::protocol_constraints(
        &system
            .fairness_set(authored)
            .expect("the former set builds"),
        &transitions,
        |transition| {
            numbering(transition)?.ok_or(fsl_eval::simulation::ConstraintError::Unnumbered)
        },
    )
    .expect("the former constraints resolve");
    let expected = fsl_eval::simulation::protocol::protocol_constraints(
        &chatter.fairness(),
        &transitions,
        |transition| {
            numbering(transition)?.ok_or(fsl_eval::simulation::ConstraintError::Unnumbered)
        },
    )
    .expect("the producer constraints resolve");

    assert_eq!(without.len(), old.len(), "`&[]` is the former behaviour");
    assert_eq!(
        with.len(),
        without.len() + 1,
        "the authored target adds one"
    );
    assert_eq!(with.len(), expected.len(), "the producer's numbering");
}
