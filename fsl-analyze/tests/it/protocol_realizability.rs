// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-571, FR-572, FR-574, FR-575 (TC-1411, TC-1412, TC-1414, TC-1415):
//! deciding realizability over the `fsl-eval` arena (ADR-036 slice 4).

use std::collections::BTreeSet;

use filament_contract_model::{CheckedNodeId, CheckedPackageV2};
use filament_exact::Cancel;
use fsl_analyze::analyze::{analyze_items, AnalyzeLimits, AnalyzeRecord, DeadlineSupply, Engines};
use fsl_analyze::protocol_analysis::{
    self, projection_item, realizability_item, realize, realize_tampered, replay_counterexample,
    replay_strategy, ProjectionRequest, ProtocolAnalysisArtifact, RealizabilityOutcome,
    RealizabilityRefusal, RealizabilityRequest,
};
use fsl_eval::model_subject::{ProtocolSubject, RoleBinding};
use fsl_eval::simulation::protocol::StepKind;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay::protocol_analysis::{
    node_text, AnalysisOutcome, AssessedRoot, BoundsDraft, InconclusiveCause, Observed, Play,
    ProjectionBoundsDraft, RealizabilityCounterexample, RealizabilityDisagreement,
    RealizabilityWitness, RunBudget, RunLimit, StrategyAction, UnsupportedSlug,
};
use fsl_replay::spine::{read_native_run_result, NativeRunResult, ProtocolAnalysisKind};
use fsl_replay::{
    Certification, DecidingElement, Execution, IncompleteCause, InconclusiveCause as Fr331Cause,
    ModelCheckLimit, ProofBasis, ResultLabel, SeparatingWitnessRecord, SettlementBasis,
    TerminalValue, Truth, UnavailabilityCause,
};
use fsl_route::{Candidate, CandidateOutcome, Registry};
use fsl_semantics::check::Capability;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use crate::fill::{instance, model_subject, package, source_memory, Documents, PACKAGE};
use crate::protocol_projection::{admitted, admitted_source, clause, named, root as assessed_root};

fn request_output_admission(
    request: &RealizabilityRequest<'_>,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: request.subject.model.simulation.meter.work_units,
        output_bytes: request.subject.model.simulation.emit.output_bytes,
    })
}

const RECORDS: &str = "record Ack { ok: Boolean; }\nrecord PickMsg { ok: Boolean; }\n\
    record CancelMsg { ok: Boolean; }\nrecord Txt { s: String; }\n";

fn channel(name: &str, from: &str, to: &str, carries: &str, delivery: &str) -> String {
    format!(
        "channel {name} from {from} to {to} carries {carries} ordering unordered delivery \
         {delivery} capacity 4 overflow reject;\n"
    )
}

/// The members of the fixtures, with `delivery` on the `Pick` and
/// `Cancelled` channels.
fn members(delivery: &str) -> String {
    [
        "role Buyer on M::Cell;\nrole Seller on M::Cell;\nrole Warehouse on M::Cell;\n".to_owned(),
        channel("Order", "Buyer", "Seller", "Ack", "exactly-once-premise"),
        channel("Tell", "Seller", "Buyer", "Ack", "exactly-once-premise"),
        channel("Pick", "Seller", "Warehouse", "PickMsg", delivery),
        channel("Cancelled", "Seller", "Warehouse", "CancelMsg", delivery),
        channel("Words", "Buyer", "Seller", "Txt", "exactly-once-premise"),
    ]
    .concat()
}

/// One fixture: both package forms and its documents.
pub(crate) struct Fixture {
    checked: CheckedPackage,
    pub(crate) admitted: Box<CheckedPackageV2>,
    documents: Documents,
    initial: Vec<DocumentRef>,
}

impl Fixture {
    pub(crate) fn new(delivery: &str, run: &str) -> Self {
        Self::over(delivery, "", run, &[0])
    }

    /// A fixture whose protocol declares `captures` first, with one initial
    /// state per value of the cell `c` in `values`.
    fn over(delivery: &str, captures: &str, run: &str, values: &[i64]) -> Self {
        Self::activated("on origin", delivery, captures, run, values)
    }

    /// [`Self::over`] with the protocol's `activation`.
    pub(crate) fn activated(
        activation: &str,
        delivery: &str,
        captures: &str,
        run: &str,
        values: &[i64],
    ) -> Self {
        Self::built(activation, delivery, captures, "", run, values)
    }

    /// [`Self::activated`] with `channels` declared after the members.
    pub(crate) fn built(
        activation: &str,
        delivery: &str,
        captures: &str,
        channels: &str,
        run: &str,
        values: &[i64],
    ) -> Self {
        let text = format!(
            "{RECORDS}protocol Flow using pp over (k: M::Cell) {activation} {{\n{captures}{}{channels}\nrun {run}\n\
             finish Done as (zz: Boolean) {{ true }};\n}}\n",
            members(delivery)
        );
        Self::from_source("package", &text, values)
    }

    /// Compile an authored protocol against the shared model and snapshots.
    fn from_source(package_name: &str, text: &str, values: &[i64]) -> Self {
        let mut documents = Documents::new();
        let initial = values
            .iter()
            .enumerate()
            .map(|(at, value)| documents.start(&format!("s{at}"), &[("c", *value)]))
            .collect();
        let checked = crate::fill::package_with_name(package_name, "", text);
        let admitted = admitted(&checked, PACKAGE, &crate::fill::document());
        Self {
            checked,
            admitted,
            documents,
            initial,
        }
    }

    /// Compile and provision the standard's authored source and model inputs.
    pub(crate) fn from_published(
        package_name: &str,
        source: &str,
        model: &[u8],
        snapshot: &[u8],
    ) -> Self {
        let checked = crate::fill::package_source_over(
            model.to_vec(),
            package_name,
            source,
            filament_semantic_value::checking::CheckMode::Linked,
        );
        let model_document =
            fsl_model_intake::parse_document(model, fsl_foundation::IntakeLimits::default())
                .expect("the published domain package reads");
        let domain = model_document.tree()["package"]["identity"]
            .as_str()
            .expect("the domain package names itself");
        let admitted = admitted(&checked, domain, model);
        let initial = fsl_semantics::model::observation::document_reference(snapshot)
            .expect("the authored snapshot names itself");
        let documents = Documents {
            packages: fsl_model_intake::package_input([model])
                .expect("the authored model provisions"),
            snapshots: [(initial.clone(), snapshot.to_vec())].into_iter().collect(),
        };
        Self {
            checked,
            admitted,
            documents,
            initial: vec![initial],
        }
    }

    /// Bind the supplied protocol settings over this fixture's actual inputs.
    pub(crate) fn subject_with(
        &self,
        bindings: protocol_analysis::SubjectBindings,
    ) -> ProtocolSubject<'_> {
        protocol_analysis::protocol_subject(
            protocol_analysis::SubjectPackage {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.checked),
                packages: &self.documents.packages,
                snapshots: &self.documents.snapshots,
            },
            bindings,
        )
        .expect("the published protocol bindings resolve")
    }

    fn with_join_predicate(delivery: &str, function: &str, run: &str) -> Self {
        let text = format!(
            "{RECORDS}{function}\nprotocol Flow using pp over (k: M::Cell) on origin {{\n{}\nrun {run}\n\
             finish Done as (zz: Boolean) {{ true }};\n}}\n",
            members(delivery)
        );
        let mut documents = Documents::new();
        let initial = documents.start("s0", &[("c", 0)]);
        Self {
            checked: package(&text),
            admitted: admitted_source(&text),
            documents,
            initial: vec![initial],
        }
    }

    pub(crate) fn subject(&self) -> ProtocolSubject<'_> {
        ProtocolSubject {
            model: model_subject(&self.checked, &self.documents, self.initial.clone(), &["c"]),
            protocol: "Flow".to_owned(),
            over: instance("c"),
            roles: ["Buyer", "Seller", "Warehouse"]
                .iter()
                .map(|role| RoleBinding {
                    role: (*role).to_owned(),
                    model: PACKAGE.to_owned(),
                })
                .collect(),
            capacities: Vec::new(),
            memory: source_memory(&self.checked, "Flow"),
        }
    }

    fn request(&self, max_depth: u64) -> RealizabilityRequest<'_> {
        RealizabilityRequest {
            protocol: clause(&self.admitted),
            subject: self.subject(),
            definition_key: Some("ix://test/Flow".to_owned()),
            strategy_profile: Some("bounded-static".to_owned()),
            role_knowledge: Some(Some(BTreeSet::new())),
            environment: Some(Some(BTreeSet::new())),
            bounds: Some(BoundsDraft {
                max_depth: Some(max_depth),
                max_history: Some(16),
            }),
            assessed_root: Some(assessed_root()),
            budget: RunBudget::default(),
        }
    }

    fn decide(&self, request: RealizabilityRequest<'_>) -> RealizabilityOutcome {
        let mut output_admission = request_output_admission(&request);
        realize(
            &self.admitted,
            request,
            &Cancel::new(),
            &mut output_admission,
        )
        .expect("the request is admitted")
    }

    pub(crate) fn run(&self) -> RealizabilityOutcome {
        self.decide(self.request(64))
    }

    pub(crate) fn named(&self, last: &str) -> CheckedNodeId {
        named(&self.admitted, last)
    }
}

/// `Buyer` places an order; `Seller` reads it and owns `ship | cancel`.
pub(crate) fn worked(delivery: &str, ship: &str, cancel: &str) -> Fixture {
    worked_over(delivery, "", ship, cancel)
}

/// [`worked`] with the protocol declaring `captures` first.
fn worked_over(delivery: &str, captures: &str, ship: &str, cancel: &str) -> Fixture {
    Fixture::over(
        delivery,
        captures,
        &format!(
            "sequence Main {{\n\
             send Placed via Order as (placed: Ack) {{ true }};\n\
             receive Got via Order of Placed as (got: Ack) {{ true }};\n\
             choice Decide by Seller visible (got.ok) {{\n\
               case no when {{ not got.ok }} sequence Cancel {{ {cancel} }}\n\
               case yes when {{ got.ok }} sequence Ship {{ {ship} }}\n\
             }} }}"
        ),
        &[0],
    )
}

pub(crate) const PICK: &str = "send PickIt via Pick as (p: PickMsg) { true };\n\
    receive PickedUp via Pick of PickIt as (q: PickMsg) { true };";
pub(crate) const CANCELLED: &str = "send Cn via Cancelled as (c: CancelMsg) { true };\n\
    receive Cn2 via Cancelled of Cn as (d: CancelMsg) { true };";

fn witness(outcome: RealizabilityOutcome) -> RealizabilityWitness {
    match outcome.outcome {
        AnalysisOutcome::Proved(witness) => witness,
        other => panic!("expected a witness: {other:?}"),
    }
}

pub(crate) fn refuted(outcome: RealizabilityOutcome) -> RealizabilityCounterexample {
    match outcome.outcome {
        AnalysisOutcome::Refuted(counterexample) => counterexample,
        other => panic!("expected a refutation: {other:?}"),
    }
}

fn inconclusive(outcome: RealizabilityOutcome) -> InconclusiveCause {
    match outcome.outcome {
        AnalysisOutcome::Inconclusive(cause) => cause,
        other => panic!("expected an inconclusive result: {other:?}"),
    }
}

fn position(record: &SeparatingWitnessRecord) -> Option<String> {
    record
        .trace_position
        .as_ref()
        .map(|held| held.as_str().to_owned())
}

/// TC-1411 step 2: the worked example's hidden choice.
#[trace(
    "TC-1411",
    "FR-571-AC-2",
    "FR-571-AC-4",
    "FR-574-AC-3",
    "FR-574-AC-4",
    "FSpec-FR-175-AC-2",
    "FSpec-FR-175-AC-4"
)]
#[test]
fn the_hidden_choice_refutes_by_indistinguishable_histories() {
    let fixture = worked("exactly-once-premise", PICK, "");
    let RealizabilityCounterexample::IndistinguishableHistories {
        role,
        history_a,
        history_b,
        action_a,
        action_b,
        obligation,
        separating_witness,
        ..
    } = refuted(fixture.run())
    else {
        panic!("expected indistinguishable histories");
    };
    assert_eq!(role, fixture.named("Warehouse"));
    let mut actions = [action_a, action_b];
    actions.sort();
    assert_eq!(
        actions,
        [
            StrategyAction::Receive {
                peer: fixture.named("Seller")
            },
            StrategyAction::End,
        ]
    );
    assert_ne!(history_a, history_b);
    assert_eq!(obligation, fixture.named("Done"));
    assert_eq!(
        separating_witness.deciding_element,
        DecidingElement::Protocol(node_text(&obligation).expect("the node encodes"))
    );
    let longer = history_a.steps.len().max(history_b.steps.len()) - 1;
    assert_eq!(position(&separating_witness), Some(longer.to_string()));
}

/// TC-1411 steps 1 and 4: the repair by a `cancelled` message.
#[trace(
    "TC-1411",
    "FR-571-AC-1",
    "FR-571-AC-4",
    "FSpec-FR-175-AC-1",
    "FSpec-FR-175-AC-4"
)]
#[test]
fn the_repaired_example_is_realized_by_a_table_the_walk_accepts() {
    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let found = witness(fixture.run());
    assert!(found.closure.closed);
    assert!(found.closure.plays >= 2, "both branches are played");
    let warehouse = found
        .strategies
        .iter()
        .find(|strategy| strategy.role == fixture.named("Warehouse"))
        .expect("a Warehouse strategy");
    // One class, before any receive, serves both branches.
    assert_eq!(
        warehouse.table.get(&Vec::new()),
        Some(&StrategyAction::Receive {
            peer: fixture.named("Seller")
        })
    );
    let walked = replay_strategy(&fixture.admitted, fixture.request(64), &found).expect("admitted");
    assert_eq!(witness(walked), found);

    let mut edited = found.clone();
    for strategy in &mut edited.strategies {
        if strategy.role == fixture.named("Warehouse") {
            strategy.table.insert(Vec::new(), StrategyAction::End);
        }
    }
    let failed =
        replay_strategy(&fixture.admitted, fixture.request(64), &edited).expect("admitted");
    assert_eq!(
        inconclusive(failed),
        InconclusiveCause::StrategyReplayFailed
    );
}

/// FR-218: every role holds the protocol captures, bound once when its
/// instance starts, so two initial states that differ in a capture the
/// `Seller`'s guard reads are told apart by the `Warehouse` too: before any
/// message it ends under `big = false` and receives under `big = true`. The
/// end is the `big = false` state's, at the terminal state the `finish`
/// step reaches after the instance has gone, so it shows the captures are
/// held, not re-read from a state.
#[trace("TC-1411", "FR-571-AC-1")]
#[test]
fn a_capture_tells_initial_states_apart_for_every_role() {
    let fixture = Fixture::over(
        "exactly-once-premise",
        "capture big: Boolean = k.v >= 1;\n",
        &format!(
            "sequence Main {{\n\
             choice Decide by Seller visible (big = true) {{\n\
               case no when {{ not (big = true) }} sequence Cancel {{ }}\n\
               case yes when {{ big = true }} sequence Ship {{ {PICK} }}\n\
             }} }}"
        ),
        &[0, 1],
    );
    let found = witness(fixture.run());
    let warehouse = found
        .strategies
        .iter()
        .find(|strategy| strategy.role == fixture.named("Warehouse"))
        .expect("a Warehouse strategy");
    assert!(
        warehouse
            .table
            .keys()
            .all(|class| matches!(class.first(), Some(Observed::Captures { instance: 0, .. }))),
        "every class leads with the bound captures: {:?}",
        warehouse.table.keys()
    );
    let first: Vec<(&Vec<u8>, &StrategyAction)> = warehouse
        .table
        .iter()
        .filter_map(|(class, action)| match &class[..] {
            [Observed::Captures { payload, .. }] => Some((payload, action)),
            _ => None,
        })
        .collect();
    let [(small, end), (big, receive)] = match &first[..] {
        [a, b] if *a.1 == StrategyAction::End => [*a, *b],
        [a, b] => [*b, *a],
        other => panic!("two classes before any message: {other:?}"),
    };
    assert_ne!(small, big);
    assert_eq!(*end, StrategyAction::End);
    assert_eq!(
        *receive,
        StrategyAction::Receive {
            peer: fixture.named("Seller")
        }
    );
}

/// The hidden choice stays refuted when the protocol declares a capture its
/// guard does not read: the `Warehouse` holds the same captures under both
/// branches, at the terminal state too.
#[trace("TC-1411", "FR-571-AC-2", "FR-571-AC-4")]
#[test]
fn a_capture_the_guard_does_not_read_leaves_the_hidden_choice_refuted() {
    let fixture = worked_over(
        "exactly-once-premise",
        "capture big: Boolean = k.v >= 1;\n",
        PICK,
        "",
    );
    let RealizabilityCounterexample::IndistinguishableHistories { role, .. } =
        refuted(fixture.run())
    else {
        panic!("expected indistinguishable histories");
    };
    assert_eq!(role, fixture.named("Warehouse"));
}

/// TC-1411 step 3: absent premises and the horizon.
#[trace("TC-1411", "FR-571-AC-3", "FSpec-FR-175-AC-3")]
#[test]
fn an_unstated_premise_or_the_horizon_is_inconclusive() {
    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let mut request = fixture.request(64);
    request.role_knowledge = Some(None);
    assert_eq!(
        inconclusive(fixture.decide(request)),
        InconclusiveCause::PremiseNotStated {
            member: "role_knowledge"
        }
    );
    let mut request = fixture.request(64);
    request.environment = Some(None);
    assert_eq!(
        inconclusive(fixture.decide(request)),
        InconclusiveCause::PremiseNotStated {
            member: "environment"
        }
    );
    witness(fixture.run());
    assert_eq!(
        inconclusive(fixture.decide(fixture.request(3))),
        InconclusiveCause::Horizon
    );
    let mut request = fixture.request(64);
    request.budget = RunBudget {
        max_states: 1,
        ..RunBudget::default()
    };
    assert_eq!(
        fixture.decide(request).outcome,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 1
        })
    );
}

/// V1 defines no fact a role-knowledge or environment premise may hold, so
/// a non-empty set is refused rather than carried in the key and ignored.
#[trace("TC-1411")]
#[test]
fn a_premise_that_holds_a_fact_is_refused() {
    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let mut request = fixture.request(64);
    request.environment = Some(Some(BTreeSet::from(["loss".to_owned()])));
    let mut output_admission = request_output_admission(&request);
    assert!(matches!(
        realize(
            &fixture.admitted,
            request,
            &Cancel::new(),
            &mut output_admission
        ),
        Err(RealizabilityRefusal::PremiseFact("environment"))
    ));
}

/// TC-1411 steps 2 and 5: an admitted loss defeats the protocol on every
/// run of the environment's choosing, though every lossless run completes.
#[trace(
    "TC-1411",
    "FR-571-AC-2",
    "FR-571-AC-5",
    "FR-571-AC-6",
    "FR-574-AC-3",
    "FR-574-AC-4",
    "FSpec-FR-175-AC-2",
    "FSpec-FR-175-AC-5"
)]
#[test]
fn an_admitted_loss_is_an_environment_defeat() {
    let fixture = worked("at-most-once", PICK, CANCELLED);
    let RealizabilityCounterexample::EnvironmentDefeat {
        defeats_per_branch,
        obligation,
        separating_witness,
        ..
    } = refuted(fixture.run())
    else {
        panic!("expected an environment defeat");
    };
    let [defeat] = &defeats_per_branch[..] else {
        panic!("one branch: the environment fixes the choice");
    };
    assert!(defeat
        .play
        .steps
        .iter()
        .any(|step| step.transition.kind() == StepKind::Lose));
    assert_eq!(obligation, fixture.named("Done"));
    assert_eq!(
        separating_witness.deciding_element,
        DecidingElement::Protocol(node_text(&obligation).expect("the node encodes"))
    );
    assert_eq!(
        position(&separating_witness),
        Some((defeat.play.steps.len() - 1).to_string())
    );
}

/// TC-1411 step 5: an open delivery range is cut, so a passing table is
/// inconclusive.
#[trace("TC-1411", "FR-571-AC-5", "FSpec-FR-175-AC-5")]
#[test]
fn an_open_delivery_range_leaves_a_strategy_inconclusive() {
    let fixture = worked("at-least-once", PICK, CANCELLED);
    assert_eq!(inconclusive(fixture.run()), InconclusiveCause::CutCount);
}

/// TC-1412: two runs on one key return one result.
#[trace("TC-1412", "FR-572-AC-5", "FSpec-FR-175-AC-6")]
#[test]
fn two_runs_on_one_key_return_one_result() {
    for fixture in [
        worked("exactly-once-premise", PICK, CANCELLED),
        worked("exactly-once-premise", PICK, ""),
    ] {
        assert_eq!(fixture.run(), fixture.run());
    }
}

/// FR-572-AC-6 (TC-1412): all three run ceilings are outside the key. Each
/// stopped result is `Failed` and carries no witness, while changing only the
/// assessed-subject root leaves the structural key equal.
#[trace("TC-1412", "FR-572-AC-6")]
#[test]
fn realizability_limits_and_assessed_root_do_not_change_the_key() {
    let fixture = Fixture::new(
        "exactly-once-premise",
        "sequence Main { send Placed via Order as (placed: Ack) { true }; }",
    );
    let baseline = fixture.run();

    let mut states = fixture.request(64);
    states.budget.max_states = 1;
    let stopped_states = fixture.decide(states);
    assert_eq!(stopped_states.key, baseline.key);
    assert!(matches!(
        stopped_states.outcome,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 1
        })
    ));

    let mut transitions = fixture.request(64);
    transitions.budget.max_transitions = 0;
    let stopped_transitions = fixture.decide(transitions);
    assert_eq!(stopped_transitions.key, baseline.key);
    assert!(matches!(
        stopped_transitions.outcome,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxTransitions,
            value: 0
        })
    ));

    let meter_fixture = Fixture::with_join_predicate(
        "exactly-once-premise",
        "function both using v(left: Boolean, right: Boolean): Boolean pure { left and right }",
        "sequence Main { parallel Both memory sc { branch left sequence Left { event L by Buyer as (l: Ack) { true }; } branch right sequence Right { event R by Seller as (r: Ack) { true }; } } join predicate(both) [left, right] outstanding cancel; }",
    );
    let mut meter_baseline_request = meter_fixture.request(64);
    meter_baseline_request.strategy_profile = Some("bounded".to_owned());
    let meter_baseline = meter_fixture.decide(meter_baseline_request);
    let mut meter = meter_fixture.request(64);
    meter.strategy_profile = Some("bounded".to_owned());
    meter.subject.model.simulation.meter = filament_exact::ScalarLimits {
        work_units: 0,
        ..crate::counter::UNLIMITED
    };
    let stopped_meter = meter_fixture.decide(meter);
    assert_eq!(stopped_meter.key, meter_baseline.key);
    assert!(
        matches!(
            stopped_meter.outcome,
            AnalysisOutcome::Failed(RunLimit {
                limit: ModelCheckLimit::EvaluationMeter { .. },
                ..
            })
        ),
        "evaluation-meter outcome: {:?}",
        stopped_meter.outcome
    );

    let mut changed_root = fixture.request(64);
    changed_root
        .assessed_root
        .as_mut()
        .expect("the fixture has an assessed root")
        .observation
        .as_mut()
        .expect("the fixture has an observation identity")
        .identity = "protocol-claim-other".to_owned();
    assert_eq!(fixture.decide(changed_root).key, baseline.key);
}

/// TC-1415: a step binder `fsl-eval` cannot enumerate is unsupported with
/// its cause.
#[trace("TC-1415", "FR-575-AC-2")]
#[test]
fn an_unenumerable_step_binder_is_unsupported_with_the_evaluator_cause() {
    let fixture = Fixture::new(
        "exactly-once-premise",
        "sequence Main { send Said via Words as (said: Txt) { true };\n\
         receive Heard via Words of Said as (heard: Txt) { true }; }",
    );
    match fixture.run().outcome {
        AnalysisOutcome::Unsupported(cause) => {
            assert_eq!(cause.slug, UnsupportedSlug::EvaluatorUnsupported);
            assert_eq!(
                cause.detail.as_deref(),
                Some("step binder of an unenumerable record type")
            );
        }
        other => panic!("expected unsupported: {other:?}"),
    }
}

/// TC-1415: `activation on each` starts an instance per trigger, outside the
/// profile, so realizability answers `unsupported` at the clause.
#[trace("TC-1415", "FR-575-AC-1")]
#[test]
fn an_activation_on_each_is_unsupported() {
    let fixture = Fixture::activated(
        "on each (t: M::Cell)",
        "exactly-once-premise",
        "",
        &format!("sequence Main {{ {PICK} }}"),
        &[0],
    );
    match fixture.run().outcome {
        AnalysisOutcome::Unsupported(cause) => {
            assert_eq!(cause.slug, UnsupportedSlug::ActivationOnEach);
            assert_eq!(cause.node, clause(&fixture.admitted));
        }
        other => panic!("expected unsupported: {other:?}"),
    }
}

fn replay(
    fixture: &Fixture,
    counterexample: &RealizabilityCounterexample,
) -> Result<(), RealizabilityDisagreement> {
    let request = fixture.request(64);
    let mut output_admission = request_output_admission(&request);
    replay_counterexample(
        &fixture.admitted,
        request,
        counterexample,
        &mut output_admission,
    )
    .expect("admitted")
    .expect("the request reaches an arena")
}

/// PA-20 (ADR-018 SM-7): both refutation forms the engine returns replay,
/// including one found over two initial states; each edit of a play, the
/// actions, the obligation, the key or the record disagrees.
#[trace("TC-1413", "FR-573-AC-2", "FR-573-AC-3")]
#[test]
fn the_realizability_replay_arm_reproduces_both_forms_and_refuses_edits() {
    let hidden = worked("exactly-once-premise", PICK, "");
    let found = refuted(hidden.run());
    assert_eq!(replay(&hidden, &found), Ok(()));
    let edit = |change: &dyn Fn(&mut RealizabilityCounterexample)| {
        let mut edited = found.clone();
        change(&mut edited);
        replay(&hidden, &edited)
    };
    // A step whose successor index names another transition.
    assert!(matches!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories {
                history_a,
                history_b,
                ..
            } = ce
            {
                let longer = if history_a.steps.len() >= history_b.steps.len() {
                    history_a
                } else {
                    history_b
                };
                longer.steps.remove(0);
            }
        ),
        Err(RealizabilityDisagreement::StepNotSuccessor { .. })
    ));
    // An initial state the system does not have.
    assert_eq!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories {
                history_a, ..
            } = ce
            {
                history_a.initial = 7;
            }
        ),
        Err(RealizabilityDisagreement::StepNotSuccessor { at: 0 })
    );
    // Two equal actions are no incompatible pair.
    assert_eq!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories {
                action_a,
                action_b,
                ..
            } = ce
            {
                *action_b = action_a.clone();
            }
        ),
        Err(RealizabilityDisagreement::SameAction)
    );
    // The obligation is not the one a hidden choice violates.
    let other = hidden.named("Seller");
    assert_eq!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories {
                obligation,
                ..
            } = ce
            {
                *obligation = other.clone();
            }
        ),
        Err(RealizabilityDisagreement::RecordMismatch)
    );
    // A counterexample of another key or with another record.
    let foreign = hidden.decide(hidden.request(63)).key;
    assert_eq!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories { key, .. } = ce {
                *key = foreign.clone();
            }
        ),
        Err(RealizabilityDisagreement::KeyMismatch)
    );
    assert_eq!(
        edit(
            &|ce| if let RealizabilityCounterexample::IndistinguishableHistories {
                separating_witness,
                ..
            } = ce
            {
                separating_witness.trace_position = None;
            }
        ),
        Err(RealizabilityDisagreement::RecordMismatch)
    );

    let lossy = worked("at-most-once", PICK, CANCELLED);
    let defeat = refuted(lossy.run());
    assert_eq!(replay(&lossy, &defeat), Ok(()));
    let mut short = defeat.clone();
    if let RealizabilityCounterexample::EnvironmentDefeat {
        defeats_per_branch,
        separating_witness,
        obligation,
        ..
    } = &mut short
    {
        defeats_per_branch[0].play.steps.pop();
        let position = defeats_per_branch[0].play.steps.len() - 1;
        *separating_witness = AssessedRoot::new(Some(assessed_root()))
            .unwrap()
            .record(obligation, position)
            .unwrap();
    }
    assert_eq!(
        replay(&lossy, &short),
        Err(RealizabilityDisagreement::NotTheStatedViolation)
    );
    let mut none = defeat;
    if let RealizabilityCounterexample::EnvironmentDefeat {
        defeats_per_branch, ..
    } = &mut none
    {
        defeats_per_branch.clear();
    }
    assert!(replay(&lossy, &none).is_err());

    // A true refutation over two initial states names its initial state,
    // so the walk takes the right one.
    let two = Fixture::over(
        "exactly-once-premise",
        "",
        &format!(
            "sequence Main {{\n\
             send Placed via Order as (placed: Ack) {{ true }};\n\
             receive Got via Order of Placed as (got: Ack) {{ true }};\n\
             choice Decide by Seller visible (got.ok) {{\n\
               case no when {{ not got.ok }} sequence Cancel {{ }}\n\
               case yes when {{ got.ok }} sequence Ship {{ {PICK} }}\n\
             }} }}"
        ),
        &[0, 1],
    );
    let found = refuted(two.run());
    assert_eq!(replay(&two, &found), Ok(()));
}

/// FR-571-AC-6 (FSpec FR-175): a role waits until its committed action is
/// enabled. In the `no` branch the `Warehouse` can send `Bk` while its
/// receive of `PickIt2` is not enabled yet, and the `Seller` can still send
/// `PickIt2`; a table committing the receive in the empty class waits, then
/// receives. So the class need not hold two actions, and the result is not
/// `refuted`.
#[trace("TC-1411", "FR-571-AC-6")]
#[test]
fn a_role_that_can_wait_is_not_refuted() {
    let back = "channel Back from Warehouse to Seller carries Ack ordering unordered delivery \
                exactly-once-premise capacity 4 overflow reject;\n";
    let fixture = Fixture::built(
        "on origin",
        "exactly-once-premise",
        "",
        back,
        "sequence Main {\n\
         send Placed via Order as (placed: Ack) { true };\n\
         receive Got via Order of Placed as (got: Ack) { true };\n\
         choice Decide by Seller visible (got.ok) {\n\
           case yes when { got.ok } sequence Ship {\n\
             send PickIt via Pick as (p: PickMsg) { true };\n\
             receive PickedUp via Pick of Main::Decide::yes::Ship::PickIt as (q: PickMsg) { true };\n\
           }\n\
           case no when { not got.ok } sequence Hold {\n\
             parallel Par {\n\
               branch s send PickIt2 via Pick as (p2: PickMsg) { true };\n\
               branch w parallel Ware {\n\
                 branch w1 send Bk via Back as (b: Ack) { true };\n\
                 branch w2 receive PickedUp2 via Pick of Main::Decide::no::Hold::Par::s::PickIt2 \
                   as (q2: PickMsg) { true };\n\
               } join all [w1, w2];\n\
             } join all [s, w];\n\
           }\n\
         } }",
        &[0],
    );
    let outcome = fixture.run().outcome;
    assert!(
        !matches!(outcome, AnalysisOutcome::Refuted(_)),
        "a role that can wait is not refuted: {outcome:?}"
    );
}

/// PA-20: a play the engine never decides at, a state with an undecided
/// evaluation, is no history end; a forged pair ending there is refused.
#[trace("TC-1413", "FR-573-AC-3")]
#[test]
fn a_history_ending_at_a_finding_is_refused() {
    let costly = Fixture::new(
        "exactly-once-premise",
        &format!(
            "sequence Main {{ send Placed via Order as (placed: Ack) {{ {} > 0 }};\n\
             receive Got via Order of Placed as (got: Ack) {{ true }}; }}",
            vec!["1"; 200].join(" + ")
        ),
    );
    let tight = || {
        let mut request = costly.request(64);
        request.subject.model.simulation.meter = filament_exact::ScalarLimits {
            work_units: 100,
            ..crate::counter::UNLIMITED
        };
        request
    };
    let key = costly.decide(tight()).key;
    let finish = costly.named("Done");
    let at_finding = Play {
        initial: 0,
        steps: Vec::new(),
    };
    let claim = RealizabilityCounterexample::IndistinguishableHistories {
        key,
        role: costly.named("Buyer"),
        history_a: at_finding.clone(),
        history_b: at_finding,
        action_a: StrategyAction::Send {
            node: costly.named("Placed"),
        },
        action_b: StrategyAction::End,
        separating_witness: AssessedRoot::new(Some(assessed_root()))
            .unwrap()
            .record(&finish, 0)
            .unwrap(),
        obligation: finish,
    };
    let request = tight();
    let mut output_admission = request_output_admission(&request);
    assert_eq!(
        replay_counterexample(&costly.admitted, request, &claim, &mut output_admission)
            .expect("admitted")
            .expect("an arena"),
        Err(RealizabilityDisagreement::FindingOnPlay)
    );
}

/// PA-18 (i): a claimed pair of indistinguishable histories whose two
/// actions are both enabled at both ends is refused. Here both histories
/// are the play to the state where the `Buyer` may take either of two
/// parallel sends.
#[trace("TC-1413", "FR-573-AC-3")]
#[test]
fn indistinguishable_histories_without_disjoint_not_lost_sets_are_refused() {
    let fixture = Fixture::new(
        "exactly-once-premise",
        "sequence Main { parallel Par {\n\
           branch a sequence Ay { send Sa via Order as (sa: Ack) { true }; }\n\
           branch b sequence Bee { send Sb via Order as (sb: Ack) { true }; }\n\
         } join all [a, b]; }",
    );
    let key = fixture.run().key;
    let finish = fixture.named("Done");
    let (empty, send) = to_two_sends(&fixture);
    let claim = RealizabilityCounterexample::IndistinguishableHistories {
        key: key.clone(),
        role: fixture.named("Buyer"),
        history_a: empty.clone(),
        history_b: empty.clone(),
        action_a: StrategyAction::Send {
            node: fixture.named("Sa"),
        },
        action_b: StrategyAction::Send {
            node: fixture.named("Sb"),
        },
        separating_witness: AssessedRoot::new(Some(assessed_root()))
            .unwrap()
            .record(&finish, 0)
            .unwrap(),
        obligation: finish.clone(),
    };
    assert_eq!(
        replay(&fixture, &claim),
        Err(RealizabilityDisagreement::NotDisjoint)
    );
    // A history on which the `Buyer` took one of its two enabled sends: a
    // table that takes the other avoids it, so it is no forced history.
    let mut avoidable = claim.clone();
    if let RealizabilityCounterexample::IndistinguishableHistories {
        history_a,
        history_b,
        separating_witness,
        ..
    } = &mut avoidable
    {
        history_a.steps.push(send.clone());
        history_b.steps.push(send);
        *separating_witness = AssessedRoot::new(Some(assessed_root()))
            .unwrap()
            .record(&finish, history_a.steps.len() - 1)
            .unwrap();
    }
    assert_eq!(
        replay(&fixture, &avoidable),
        Err(RealizabilityDisagreement::Avoidable)
    );
}

/// PA-18 (i): at an end where another role can move, the role could wait
/// there for an action the end does not enable yet, so a pair ending there
/// is refused. Here the `Seller` may send while the `Buyer` holds two sends.
#[trace("TC-1413", "FR-573-AC-3")]
#[test]
fn a_pair_ending_where_another_role_can_move_is_refused() {
    let fixture = Fixture::new(
        "exactly-once-premise",
        "sequence Main { parallel Par {\n\
           branch a sequence Ay { send Sa via Order as (sa: Ack) { true }; }\n\
           branch b sequence Bee { send Sb via Order as (sb: Ack) { true }; }\n\
           branch c sequence Cee { send St via Tell as (st: Ack) { true }; }\n\
         } join all [a, b, c]; }",
    );
    let key = fixture.run().key;
    let finish = fixture.named("Done");
    let (at, _) = to_two_sends(&fixture);
    let position = at.steps.len().saturating_sub(1);
    let claim = RealizabilityCounterexample::IndistinguishableHistories {
        key,
        role: fixture.named("Buyer"),
        history_a: at.clone(),
        history_b: at,
        action_a: StrategyAction::Send {
            node: fixture.named("Sa"),
        },
        action_b: StrategyAction::Send {
            node: fixture.named("Sb"),
        },
        separating_witness: AssessedRoot::new(Some(assessed_root()))
            .unwrap()
            .record(&finish, position)
            .unwrap(),
        obligation: finish,
    };
    assert_eq!(
        replay(&fixture, &claim),
        Err(RealizabilityDisagreement::NotSoleMover)
    );
}

/// The play from the first initial state, by first successors, to the
/// first state where two `send` steps are enabled, and the first of those
/// two steps.
fn to_two_sends(fixture: &Fixture) -> (Play, fsl_replay::protocol_analysis::PlayStep) {
    use fsl_eval::simulation::protocol::{ProtocolSystem, Sc};
    use fsl_eval::simulation::TransitionSystem;
    let subject = fixture.subject();
    let model = fsl_eval::simulation::model::ModelSystem::new(subject.model.simulation.clone())
        .expect("the model admits");
    let system = ProtocolSystem::new(model, &subject, Sc).expect("the protocol admits");
    let mut state = system
        .try_initial()
        .expect("initial states settle")
        .remove(0);
    let mut steps = Vec::new();
    loop {
        let successors = system.successors(&state).expect("expands").successors;
        let sends = successors
            .iter()
            .filter(|(transition, _)| transition.kind() == StepKind::Send)
            .count();
        if sends >= 2 {
            let (successor, (transition, _)) = successors
                .into_iter()
                .enumerate()
                .find(|(_, (transition, _))| transition.kind() == StepKind::Send)
                .expect("a send");
            let send = fsl_replay::protocol_analysis::PlayStep {
                successor,
                transition,
            };
            return (Play { initial: 0, steps }, send);
        }
        let (transition, next) = successors.into_iter().next().expect("a successor");
        steps.push(fsl_replay::protocol_analysis::PlayStep {
            successor: 0,
            transition,
        });
        state = next;
    }
}

/// PA-20: a forced refutation settles `refuted` only through the replay
/// arm; an edited counterexample settles `inconclusive` `replay-disagreed`.
#[trace("TC-1413", "FR-573-AC-3")]
#[test]
fn the_engine_settles_an_edited_refutation_inconclusive() {
    let hidden = worked("exactly-once-premise", PICK, "");
    let request = hidden.request(64);
    let mut output_admission = request_output_admission(&request);
    let untouched =
        realize_tampered(&hidden.admitted, request, &|_| {}, &mut output_admission).unwrap();
    assert!(matches!(untouched.outcome, AnalysisOutcome::Refuted(_)));
    let request = hidden.request(64);
    let mut output_admission = request_output_admission(&request);
    let edited = realize_tampered(
        &hidden.admitted,
        request,
        &|ce| {
            if let RealizabilityCounterexample::IndistinguishableHistories {
                action_a,
                action_b,
                ..
            } = ce
            {
                *action_b = action_a.clone();
            }
        },
        &mut output_admission,
    )
    .unwrap();
    assert_eq!(inconclusive(edited), InconclusiveCause::ReplayDisagreed);
    let lossy = worked("at-most-once", PICK, CANCELLED);
    let request = lossy.request(64);
    let mut output_admission = request_output_admission(&request);
    let edited = realize_tampered(
        &lossy.admitted,
        request,
        &|ce| {
            if let RealizabilityCounterexample::EnvironmentDefeat {
                defeats_per_branch, ..
            } = ce
            {
                defeats_per_branch.clear();
            }
        },
        &mut output_admission,
    )
    .unwrap();
    assert_eq!(inconclusive(edited), InconclusiveCause::ReplayDisagreed);
}

fn projection_request(fixture: &Fixture, max_depth: u64) -> ProjectionRequest {
    ProjectionRequest {
        protocol: clause(&fixture.admitted),
        definition_key: Some("ix://test/Flow".to_owned()),
        role: fixture.named("Warehouse"),
        profile: Some("bounded-static".to_owned()),
        bounds: Some(ProjectionBoundsDraft {
            max_depth: Some(max_depth),
        }),
        assessed_root: Some(assessed_root()),
        budget: RunBudget::default(),
    }
}

/// The FR-360 axes one served item settled with, read from its terminal
/// record and its carried result.
fn axes(
    record: &AnalyzeRecord,
) -> (
    TerminalValue,
    ResultLabel,
    SettlementBasis,
    Execution,
    Truth,
) {
    let settlement = record
        .protocol_analysis
        .as_ref()
        .expect("a served item carries its result")
        .settlement();
    let value = record
        .terminal()
        .expect("a terminal record")
        .value()
        .clone();
    assert_eq!(
        value, settlement.value,
        "the record holds the settlement's value"
    );
    (
        value,
        settlement.label,
        settlement.basis,
        settlement.execution,
        settlement.truth,
    )
}

/// TC-155, ADR-036 PA-4: the linked engines advertise `local-projection`
/// and `realizability` through one manifest, so each kind has one
/// candidate, and naming it carries exactly that candidate; naming a
/// backend that lacks the kind carries an empty set.
#[trace("TC-155", "FR-057-AC-15")]
#[test]
fn the_protocol_kinds_are_served_by_the_linked_manifest() {
    let mut registry = Registry::new();
    for descriptor in Engines::fsl().expect("they register").registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let engine = BackendId::new(protocol_analysis::manifest::BACKEND_ID);
    for kind in [Capability::LocalProjection, Capability::Realizability] {
        let CandidateOutcome::Candidates(set) = registry.candidates(kind, None) else {
            panic!("{kind:?}: a candidate set");
        };
        assert_eq!(
            set.candidates(),
            [Candidate::new(engine.clone())],
            "{kind:?}"
        );
        let named = |backend: &BackendId| match registry.candidates(kind, Some(backend)) {
            CandidateOutcome::Candidates(set) => set.candidates().to_vec(),
            other => panic!("{kind:?}: a candidate set, got {other:?}"),
        };
        assert_eq!(named(&engine), [Candidate::new(engine.clone())]);
        assert_eq!(named(&BackendId::new("en-1")), []);
    }
}

/// TC-1413: one `analyze` run over the linked engines settles an item of
/// each kind under every FR-360 label that can arise for it, by the FR-573
/// map; every `proved` is `Uncertified`.
#[trace(
    "TC-1413",
    "FR-573-AC-1",
    "FR-573-AC-2",
    "FR-573-AC-4",
    "FR-573-AC-5",
    "FR-573-AC-6",
    "FR-573-AC-7",
    "FSpec-TC-255",
    "FSpec-FR-352-AC-14",
    "TC-1414",
    "FR-574-AC-8"
)]
#[test]
fn a_driver_run_settles_each_kind_under_each_label() {
    let sound = worked("exactly-once-premise", PICK, CANCELLED);
    let hidden = worked("exactly-once-premise", PICK, "");
    let lossy = worked("at-most-once", PICK, CANCELLED);
    let open = worked("at-least-once", PICK, CANCELLED);
    let each = Fixture::activated(
        "on each (t: M::Cell)",
        "exactly-once-premise",
        "",
        &format!("sequence Main {{ {PICK} }}"),
        &[0],
    );
    let limited = RunBudget {
        max_states: 1,
        ..RunBudget::default()
    };
    let (sound, hidden, lossy, open, each) = (&sound, &hidden, &lossy, &open, &each);
    let at = RequestIndex::new;
    let mut items = Vec::new();
    // Projection: proved, refuted, inconclusive (horizon), unsupported, failed.
    let short = projection_request(sound, 1);
    let mut stopped = projection_request(sound, 64);
    stopped.budget = limited;
    for (fixture, request) in [
        (sound, projection_request(sound, 64)),
        (hidden, projection_request(hidden, 64)),
        (sound, short),
        (each, projection_request(each, 64)),
        (sound, stopped),
    ] {
        items.push(projection_item(at(items.len()), &fixture.admitted, request));
    }
    // Realizability: proved, both refutations, inconclusive, unsupported, failed.
    let mut unstated = sound.request(64);
    unstated.role_knowledge = Some(None);
    let mut stopped = sound.request(64);
    stopped.budget = limited;
    for (fixture, request) in [
        (sound, sound.request(64)),
        (hidden, hidden.request(64)),
        (lossy, lossy.request(64)),
        (sound, unstated),
        (each, each.request(64)),
        (sound, stopped),
    ] {
        items.push(realizability_item(
            at(items.len()),
            &fixture.admitted,
            request,
        ));
    }
    // A projection stopped by `max_transitions` and a realizability result
    // decided on a cut count.
    let mut transitions = projection_request(sound, 64);
    transitions.budget = RunBudget {
        max_transitions: 1,
        ..RunBudget::default()
    };
    items.push(projection_item(
        at(items.len()),
        &sound.admitted,
        transitions,
    ));
    items.push(realizability_item(
        at(items.len()),
        &open.admitted,
        open.request(64),
    ));
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("they register"),
        items,
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    assert_eq!(records.len(), 13);

    let proved = (
        ResultLabel::Proved,
        SettlementBasis::ClosedScope,
        Execution::Completed,
        Truth::Satisfied,
    );
    let refuted_axes = (
        ResultLabel::Refuted,
        SettlementBasis::DecisiveCounterexample,
        Execution::Completed,
        Truth::Violated,
    );
    let pending = (
        ResultLabel::Inconclusive,
        SettlementBasis::Unsettled,
        Execution::Completed,
        Truth::Pending,
    );
    let unsupported = (
        ResultLabel::Unsupported,
        SettlementBasis::Unavailable,
        Execution::Unsupported,
        Truth::Unavailable,
    );
    let stopped = (
        ResultLabel::Failed,
        SettlementBasis::Unavailable,
        Execution::ResourceIncomplete,
        Truth::Unavailable,
    );
    let uncertified = TerminalValue::Proved {
        basis: ProofBasis::Exhaustive,
        certification: Certification::Uncertified,
    };
    let limit = TerminalValue::Incomplete(IncompleteCause::LimitReached {
        limit: ModelCheckLimit::MaxStates,
        value: 1,
        required: None,
    });
    for (at, (value, label, basis, execution, truth)) in records.iter().map(axes).enumerate() {
        let (want, axes) = match at {
            0 | 5 => (Some(uncertified.clone()), proved),
            1 | 6 | 7 => (Some(TerminalValue::Refuted), refuted_axes),
            2 => (
                Some(TerminalValue::Inconclusive(Fr331Cause::BoundReached {
                    depth: 1,
                })),
                pending,
            ),
            8 => (
                Some(TerminalValue::Inconclusive(Fr331Cause::ProtocolAnalysis(
                    InconclusiveCause::PremiseNotStated {
                        member: "role_knowledge",
                    },
                ))),
                pending,
            ),
            3 | 9 => (None, unsupported),
            4 | 10 => (Some(limit.clone()), stopped),
            11 => (
                Some(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxTransitions,
                    value: 1,
                    required: None,
                })),
                stopped,
            ),
            _ => (
                Some(TerminalValue::Inconclusive(Fr331Cause::ProtocolAnalysis(
                    InconclusiveCause::CutCount,
                ))),
                pending,
            ),
        };
        assert_eq!((label, basis, execution, truth), axes, "item {at}");
        match want {
            Some(want) => assert_eq!(value, want, "item {at}"),
            None => assert!(
                matches!(
                    &value,
                    TerminalValue::Unsupported(UnavailabilityCause::ProtocolAnalysis(cause))
                        if cause.slug == UnsupportedSlug::ActivationOnEach
                ),
                "item {at}: {value:?}"
            ),
        }
        assert!(!matches!(
            value,
            TerminalValue::Proved {
                certification: Certification::Certified | Certification::Trusted,
                ..
            }
        ));
    }
    written_records_read_back(&records);
}

/// FSpec FR-352-AC-14, FR-574-AC-8: each served result is written as a
/// `native-run-result/2` protocol-analysis record that the strict reader
/// reads back to an equal record, of the result's kind and with its
/// settlement; a refutation's record carries its counterexample's FR-351
/// record unchanged, and no other record carries one.
fn written_records_read_back(records: &[AnalyzeRecord]) {
    for (at, served) in records.iter().enumerate() {
        let artifact = served.protocol_analysis.as_ref().expect("a result");
        let record = artifact.record().expect("the result has a record");
        let bytes = record.to_bytes().expect("the record encodes");
        let NativeRunResult::ProtocolAnalysis(read) =
            read_native_run_result(&bytes).expect("the strict reader reads it")
        else {
            panic!("item {at}: a protocol-analysis record");
        };
        assert_eq!(*read, record, "item {at}");
        assert_eq!(read.to_bytes().expect("re-encodes"), bytes, "item {at}");
        let settlement = artifact.settlement();
        assert_eq!(
            (read.label(), read.basis(), read.execution(), read.truth()),
            (
                settlement.label,
                settlement.basis,
                settlement.execution,
                settlement.truth
            ),
            "item {at}"
        );
        let (kind, witness) = match &**artifact {
            ProtocolAnalysisArtifact::Projection(result) => (
                ProtocolAnalysisKind::LocalProjection,
                match &result.outcome {
                    AnalysisOutcome::Refuted(found) => Some(found.separating_witness.clone()),
                    _ => None,
                },
            ),
            ProtocolAnalysisArtifact::Realizability(result) => (
                ProtocolAnalysisKind::Realizability,
                match &result.outcome {
                    AnalysisOutcome::Refuted(found) => Some(found.separating_witness().clone()),
                    _ => None,
                },
            ),
        };
        assert_eq!(read.kind(), kind, "item {at}");
        match witness {
            Some(witness) => {
                assert!(
                    read.witness_is(&witness, &mut engine_output_admission)
                        .expect("the typed witness comparison is admitted"),
                    "item {at}"
                );
                let DecidingElement::Protocol(text) = &witness.deciding_element else {
                    panic!("item {at}: a protocol deciding element");
                };
                let deciding = read.deciding_node().expect("a deciding node");
                assert_eq!(&node_text(&deciding).unwrap(), text, "item {at}");
                assert_eq!(
                    read.trace_position().map(|at| at.to_string()),
                    position(&witness),
                    "item {at}"
                );
            }
            None => assert!(!read.has_witness(), "item {at}"),
        }
    }
}

/// FSpec FR-352-AC-14: a request refused before analysis returns no result,
/// so it has no protocol-analysis record.
#[trace("FSpec-TC-255", "FSpec-FR-352-AC-14", "TC-1414", "FR-574-AC-8")]
#[test]
fn a_declined_item_writes_no_protocol_analysis_record() {
    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let mut missing = fixture.request(64);
    missing.definition_key = None;
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("they register"),
        vec![realizability_item(
            RequestIndex::new(0),
            &fixture.admitted,
            missing,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    assert!(matches!(
        records[0].terminal().map(|record| record.value()),
        Some(TerminalValue::Declined { .. })
    ));
    assert!(records[0].protocol_analysis.is_none());
}

/// FR-891-AC-3 (TC-2524): under `bounded`, a protocol activated `on each`
/// trigger is decided over the arena of every instance, never answered
/// `activation-on-each`.
#[trace("TC-2524", "FR-891-AC-3", "FSpec-FR-735-AC-1")]
#[test]
fn realizability_settles_over_activation_on_each() {
    let fixture = Fixture::activated(
        "on each (t: M::Cell)",
        "exactly-once-premise",
        "",
        "sequence Main { send Placed via Order as (placed: Ack) { true }; \
         receive Got via Order of Placed as (got: Ack) { true }; }",
        &[0],
    );
    let mut request = fixture.request(64);
    request.strategy_profile = Some("bounded".to_owned());
    let outcome = fixture.decide(request);
    assert!(
        !matches!(outcome.outcome, AnalysisOutcome::Unsupported(_)),
        "{:?}",
        outcome.outcome
    );
}

/// FR-891-AC-1 (TC-2523): a repeat is decided under `bounded`.
#[trace("TC-2523", "FR-891-AC-1", "FR-891-AC-4")]
#[test]
fn realizability_settles_over_each_control() {
    let fixture = Fixture::new(
        "exactly-once-premise",
        "sequence Main { repeat Loop by Buyer visible () max 1 while { true } \
         sequence Body { send RS via Order as (rs: Ack) { true }; \
         receive RR via Order of RS as (rr: Ack) { true }; } exhausted sequence Spent { } }",
    );
    let mut request = fixture.request(64);
    request.strategy_profile = Some("bounded".to_owned());
    let outcome = fixture.decide(request);
    assert!(
        !matches!(outcome.outcome, AnalysisOutcome::Unsupported(_)),
        "{:?}",
        outcome.outcome
    );
}

/// FSpec FR-785 "Realizability" (TC-1911 step 6): a symbolic capacity's
/// channel premise takes its value from the subject's capacity binding, so
/// the value enters the key; with no binding the premise is recorded as not
/// stated and the key member is still present, never refused
/// `missing-member`. A binding the clause does not name refuses
/// `unknown-member`. `bounded-static` answers the construct
/// `symbolic-queue-capacity` whatever the binding (FR-575).
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-3", "FR-575-AC-1")]
#[test]
fn a_symbolic_capacity_premise_carries_the_bound_value_in_the_key() {
    use fsl_eval::model_subject::CapacityBinding;
    use fsl_eval::simulation::protocol::{CapacityRefusal, ProtocolRefusal};
    use fsl_replay::protocol_analysis::{CapacityPremise, ProtocolAnalysisKey};

    let fixture = Fixture::built(
        "on origin",
        "exactly-once-premise",
        "",
        "channel Sym from Buyer to Seller carries Ack ordering unordered delivery \
         exactly-once-premise capacity symbolic(Bound) overflow reject;\n",
        "sequence Main { send A via Sym as (a: Ack) { true }; \
         receive B via Sym of A as (b: Ack) { true }; }",
        &[0],
    );
    let admission_fixture = Fixture::built(
        "on origin",
        "exactly-once-premise",
        "",
        "channel Sym from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity symbolic(Bound) overflow reject;\n\
         channel Earlier from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity symbolic(Alpha) overflow reject;\n",
        "sequence Main {}",
        &[0],
    );
    let source_definition = fsl_eval::simulation::model::ProtocolDefinition::Source(
        admission_fixture.checked.graph().protocol("Flow").unwrap(),
    );
    let package_definition = fsl_eval::simulation::model::ProtocolDefinition::Package(Box::new(
        fsl_package::protocol_view::protocol_execution_view(
            &admission_fixture.admitted,
            &clause(&admission_fixture.admitted),
        )
        .unwrap(),
    ));
    for (values, expected_error) in [
        (&[][..], None),
        (&[("Bound", u64::MAX)][..], None),
        (&[("Other", 1)][..], Some("unknown")),
        (&[("Bound", 1), ("Bound", 2)][..], Some("duplicate")),
    ] {
        let bindings: Vec<_> = values
            .iter()
            .map(|(name, value)| CapacityBinding {
                name: (*name).to_owned(),
                value: *value,
            })
            .collect();
        let source = fsl_eval::simulation::protocol::Capacities::admit_definition(
            &source_definition,
            &bindings,
        );
        let package = fsl_eval::simulation::protocol::Capacities::admit_definition(
            &package_definition,
            &bindings,
        );
        match (source, package, expected_error) {
            (Ok(source), Ok(package), None) => {
                assert_eq!(
                    source, package,
                    "both native definitions admit the same capacity facts"
                );
                let names: Vec<_> = package
                    .unbound()
                    .iter()
                    .map(|entry| entry.name.as_str())
                    .collect();
                assert_eq!(
                    names,
                    if values.is_empty() {
                        vec!["Alpha", "Bound"]
                    } else {
                        vec!["Alpha"]
                    }
                );
                assert_eq!(package.unbound()[0].channels, ["Flow::Earlier"]);
            }
            (
                Err(ProtocolRefusal::Capacity(source)),
                Err(ProtocolRefusal::Capacity(package)),
                Some(expected),
            ) => {
                assert_eq!(source, package);
                assert!(
                    matches!((expected, package),
                    ("unknown", CapacityRefusal::UnknownName { name }) if name == "Other")
                        || matches!((expected, source),
                    ("duplicate", CapacityRefusal::Duplicate { name }) if name == "Bound")
                );
            }
            other => panic!("capacity admission disagrees: {other:?}"),
        }
    }
    let bound = |capacities: &[(&str, u64)]| {
        let mut request = fixture.request(64);
        request.subject.capacities = capacities
            .iter()
            .map(|(name, value)| CapacityBinding {
                name: (*name).to_owned(),
                value: *value,
            })
            .collect();
        request
    };
    let decided = |capacities: &[(&str, u64)]| {
        let request = bound(capacities);
        let mut output_admission = request_output_admission(&request);
        realize(
            &fixture.admitted,
            request,
            &Cancel::new(),
            &mut output_admission,
        )
    };
    let premise = |outcome: &RealizabilityOutcome| {
        let ProtocolAnalysisKey::Realizability(key) = &outcome.key else {
            panic!("a realizability key");
        };
        key.premises
            .channels
            .iter()
            .find(|channel| channel.channel == fixture.named("Sym"))
            .map(|channel| channel.capacity.clone())
            .expect("the Sym premise")
    };
    let at_two = decided(&[("Bound", 2)]).expect("admitted");
    let at_one = decided(&[("Bound", 1)]).expect("admitted");
    let unbound = decided(&[]).expect("admitted");
    assert_eq!(
        premise(&at_two),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: Some(2)
        }
    );
    assert_ne!(at_two.key, at_one.key);
    assert_eq!(
        premise(&unbound),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: None
        }
    );
    for outcome in [&at_two, &unbound] {
        assert!(
            matches!(&outcome.outcome, AnalysisOutcome::Unsupported(cause)
                if cause.slug == UnsupportedSlug::SymbolicQueueCapacity),
            "{:?}",
            outcome.outcome
        );
    }
    assert!(matches!(
        decided(&[("Other", 1)]),
        Err(RealizabilityRefusal::Protocol(ProtocolRefusal::Capacity(
            CapacityRefusal::UnknownName { .. }
        )))
    ));
    // FSpec FR-785-AC-3 on the item route: the refused binding is the
    // request's own `invalid_runtime_input`, never a broken invariant.
    for (capacities, cause) in [
        (&[("Other", 1)][..], "unknown-member"),
        (&[("Bound", 1), ("Bound", 2)][..], "duplicate-member"),
    ] {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut engine_output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &Engines::fsl().expect("they register"),
            vec![realizability_item(
                RequestIndex::new(0),
                &fixture.admitted,
                bound(capacities),
            )],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut engine_output_admission,
        )
        .expect("the declared request owner admits this fixture");
        let terminal = records[0].terminal().expect("a terminal record");
        assert!(matches!(terminal.value(), TerminalValue::Declined { .. }));
        let diagnostic = terminal.diagnostic().expect("a diagnostic");
        assert_eq!(
            (diagnostic.code(), diagnostic.cause()),
            ("invalid_runtime_input", cause)
        );
    }
}

/// FSpec FR-785-AC-6 and FR-891-AC-2 (TC-1911 step 6, TC-2523): under
/// `bounded`, a symbolic capacity is decided at the value the subject's
/// `capacities` binding gives it, with that value in the key, so another
/// value is another key. With `Bound` = 1 and two sends before any receive
/// under `overflow reject`, the result is the result of the literal capacity 1.
/// With no binding the item settles `inconclusive`, `premise-not-stated`
/// naming the member `capacities`, never `requires-bound`.
#[trace("FSpec-TC-1911", "FSpec-FR-785-AC-6", "TC-2523", "FR-891-AC-2")]
#[test]
fn a_symbolic_capacity_is_decided_at_its_bound_value_under_bounded() {
    use fsl_eval::model_subject::CapacityBinding;
    use fsl_replay::protocol_analysis::{CapacityPremise, ProtocolAnalysisKey};

    let run_text = "sequence Main { send A via Sym as (a: Ack) { true }; \
         send A2 via Sym as (a2: Ack) { true }; \
         receive B via Sym of A as (b: Ack) { true }; \
         receive B2 via Sym of A2 as (b2: Ack) { true }; }";
    let fixture = |capacity: &str| {
        Fixture::built(
            "on origin",
            "exactly-once-premise",
            "",
            &format!(
                "channel Sym from Buyer to Seller carries Ack ordering unordered delivery \
                 exactly-once-premise capacity {capacity} overflow reject;\n"
            ),
            run_text,
            &[0],
        )
    };
    let symbolic = fixture("symbolic(Bound)");
    let decided = |fixture: &Fixture, capacities: &[(&str, u64)]| {
        let mut request = fixture.request(64);
        request.strategy_profile = Some("bounded".to_owned());
        request.subject.capacities = capacities
            .iter()
            .map(|(name, value)| CapacityBinding {
                name: (*name).to_owned(),
                value: *value,
            })
            .collect();
        fixture.decide(request)
    };
    let premise = |outcome: &RealizabilityOutcome| {
        let ProtocolAnalysisKey::Realizability(key) = &outcome.key else {
            panic!("a realizability key");
        };
        key.premises
            .channels
            .iter()
            .find(|channel| channel.channel == symbolic.named("Sym"))
            .map(|channel| channel.capacity.clone())
            .expect("the Sym premise")
    };

    let at_one = decided(&symbolic, &[("Bound", 1)]);
    let at_two = decided(&symbolic, &[("Bound", 2)]);
    assert_eq!(
        premise(&at_one),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: Some(1)
        }
    );
    assert_eq!(
        premise(&at_two),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: Some(2)
        }
    );
    assert_ne!(at_one.key, at_two.key);
    for outcome in [&at_one, &at_two] {
        assert!(
            matches!(
                outcome.outcome,
                AnalysisOutcome::Proved(_) | AnalysisOutcome::Refuted(_)
            ),
            "decided: {:?}",
            outcome.outcome
        );
    }
    // Two sends at capacity 1 under `reject` lose the second message, so the
    // environment defeats the protocol; the defeat equals the literal's in
    // every member but the key, which holds the premise as written.
    let literal = decided(&fixture("1"), &[]);
    let defeat = |outcome: &RealizabilityOutcome| match &outcome.outcome {
        AnalysisOutcome::Refuted(RealizabilityCounterexample::EnvironmentDefeat {
            defeats_per_branch,
            obligation,
            ..
        }) => (defeats_per_branch.clone(), obligation.clone()),
        other => panic!("an environment defeat: {other:?}"),
    };
    assert_eq!(defeat(&at_one), defeat(&literal));

    let unbound = decided(&symbolic, &[]);
    assert_eq!(
        premise(&unbound),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: None
        }
    );
    assert_eq!(
        inconclusive(unbound),
        InconclusiveCause::PremiseNotStated {
            member: "capacities"
        }
    );
}

/// The shared outcome adapter retains complete real arena refutations and
/// their originating item association for both realizability alternatives.
#[trace(
    "FR-286-AC-33",
    "FR-286-AC-34",
    "FR-286-AC-37",
    "FR-573-AC-2",
    "FSpec-FR-331-AC-61"
)]
#[test]
fn protocol_counterexample_outcomes_keep_both_realizability_bodies() {
    use fsl_analyze::analyze::{analyze_document, split_records, Counterexample};
    use fsl_replay::protocol_analysis::ProtocolAnalysisCounterexample;

    let hidden = worked("exactly-once-premise", PICK, "");
    let loss = worked("at-most-once", PICK, CANCELLED);
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("engines register"),
        vec![
            realizability_item(RequestIndex::new(0), &hidden.admitted, hidden.request(64)),
            realizability_item(RequestIndex::new(1), &loss.admitted, loss.request(64)),
        ],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    let expected_keys: Vec<_> = records
        .iter()
        .map(|record| {
            let record = record.protocol_analysis.as_ref().unwrap().record().unwrap();
            let wire: serde_json::Value =
                serde_json::from_slice(&record.to_bytes().unwrap()).unwrap();
            assert!(
                wire.get("counterexample").is_none(),
                "FR-352 excludes the body"
            );
            (
                counterexample_key(&wire["analysis"]["key"]),
                wire["witness"].clone(),
            )
        })
        .collect();
    let (mut terminals, found) = split_records(records, &hidden.checked);
    assert_eq!(found.len(), 2);
    assert!(matches!(
        fsl_analyze::analyze::analyze_item(&mut terminals[0], &[], &mut engine_output_admission),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    assert!(matches!(
        fsl_analyze::analyze::analyze_item(
            &mut terminals[0],
            &found[1..],
            &mut engine_output_admission
        ),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    for original in &found {
        let Counterexample::ProtocolAnalysis(native) = &original.counterexample else {
            unreachable!()
        };
        let entry = |backend, native, wire| fsl_analyze::analyze::ItemCounterexample {
            request_index: original.request_index,
            backend,
            counterexample: Counterexample::ProtocolAnalysis(native),
            wire: Ok(wire),
        };
        let body = original.wire.as_ref().unwrap();
        let mut large = native.clone();
        let ProtocolAnalysisCounterexample::Realizability(large_native) = large.as_mut() else {
            unreachable!()
        };
        let large_key = match large_native.as_mut() {
            RealizabilityCounterexample::IndistinguishableHistories { key, .. }
            | RealizabilityCounterexample::EnvironmentDefeat { key, .. } => key,
        };
        let fsl_replay::protocol_analysis::ProtocolAnalysisKey::Realizability(large_key) =
            large_key
        else {
            unreachable!()
        };
        large_key.bounds.max_depth = u64::MAX;
        large_key.bounds.max_history = Some(u64::MAX);
        large_key.premises.channels[0].delivery =
            fsl_replay::protocol_analysis::DeliveryPremise::Between {
                lower: u64::MAX,
                upper: u64::MAX,
            };
        large_key.premises.channels[0].capacity =
            fsl_replay::protocol_analysis::CapacityPremise::Literal { value: u64::MAX };
        large_key.premises.channels[1].capacity =
            fsl_replay::protocol_analysis::CapacityPremise::Symbolic {
                name: "slots".to_owned(),
                value: Some(u64::MAX),
            };
        let encoded = large.to_wire().unwrap();
        for pointer in [
            "/key/bounds/max_depth",
            "/key/bounds/max_history",
            "/key/channels/0/delivery/lower",
            "/key/channels/0/delivery/upper",
            "/key/channels/0/capacity/value",
            "/key/channels/1/capacity/value",
        ] {
            assert_eq!(encoded.pointer(pointer).unwrap(), "18446744073709551615");
        }
        fsl_foundation::canonical_json::encode(&encoded)
            .expect("full u64 key quantities remain lossless in the body");
        let stored: serde_json::Value =
            serde_json::from_str(&large.key().to_json().unwrap()).unwrap();
        assert_eq!(
            stored["bounds"]["max_depth"].as_u64(),
            Some(u64::MAX),
            "FR-352 stored key encoding remains numeric"
        );
        let wrong_backend = entry(
            BackendId::new("another-backend"),
            native.clone(),
            body.clone(),
        );
        assert!(matches!(
            fsl_analyze::analyze::analyze_item(
                &mut terminals[original.request_index.get()],
                &[wrong_backend],
                &mut engine_output_admission
            ),
            Err(fsl_replay::OutcomeItemError::CounterexampleAssociation)
        ));
        let mut substituted = native.clone();
        let key = match substituted.as_mut() {
            ProtocolAnalysisCounterexample::Realizability(found) => match found.as_mut() {
                RealizabilityCounterexample::IndistinguishableHistories { key, .. }
                | RealizabilityCounterexample::EnvironmentDefeat { key, .. } => key,
            },
            ProtocolAnalysisCounterexample::Projection(_) => unreachable!(),
        };
        let fsl_replay::protocol_analysis::ProtocolAnalysisKey::Realizability(key) = key else {
            unreachable!()
        };
        key.definition_key.push_str("/another-analysis");
        let wrong_key_wire = substituted.to_wire().unwrap();
        let wrong_key = entry(original.backend.clone(), substituted, wrong_key_wire);
        assert!(matches!(
            fsl_analyze::analyze::analyze_item(
                &mut terminals[original.request_index.get()],
                &[wrong_key],
                &mut engine_output_admission
            ),
            Err(fsl_replay::OutcomeItemError::CounterexampleAssociation)
        ));
        let other = &found[1 - original.request_index.get()];
        let swapped_body = entry(
            original.backend.clone(),
            native.clone(),
            other.wire.as_ref().unwrap().clone(),
        );
        assert!(matches!(
            fsl_analyze::analyze::analyze_item(
                &mut terminals[original.request_index.get()],
                &[swapped_body],
                &mut engine_output_admission
            ),
            Err(fsl_replay::OutcomeItemError::CounterexampleBodyMismatch)
        ));
        for member in ["key", "obligation", "separating_witness"] {
            let mut changed = body.clone();
            changed.as_object_mut().unwrap().remove(member);
            let changed = entry(original.backend.clone(), native.clone(), changed);
            assert!(matches!(
                fsl_analyze::analyze::analyze_item(
                    &mut terminals[original.request_index.get()],
                    &[changed],
                    &mut engine_output_admission
                ),
                Err(fsl_replay::OutcomeItemError::CounterexampleBodyMismatch)
            ));
        }
    }
    for (at, ((key, witness), found)) in expected_keys.iter().zip(&found).enumerate() {
        assert_eq!(found.request_index, RequestIndex::new(at));
        assert_eq!(
            found.backend.as_str(),
            protocol_analysis::manifest::BACKEND_ID
        );
        let Counterexample::ProtocolAnalysis(typed) = &found.counterexample else {
            panic!("a typed protocol analysis counterexample");
        };
        let ProtocolAnalysisCounterexample::Realizability(native) = typed.as_ref() else {
            panic!("a realizability counterexample");
        };
        let body = found.wire.as_ref().unwrap();
        assert_eq!(body["type"], "protocol-analysis-counterexample");
        assert_eq!(&body["key"], key);
        assert_eq!(&body["separating_witness"], witness);
        let plays: Vec<(&Play, &serde_json::Value)> = match native.as_ref() {
            RealizabilityCounterexample::IndistinguishableHistories {
                role,
                history_a,
                history_b,
                obligation,
                ..
            } => {
                assert_eq!(body.as_object().unwrap().len(), 10);
                assert_eq!(body["kind"], "indistinguishable-histories");
                assert_eq!(body["role"], serde_json::to_value(role).unwrap());
                assert_eq!(
                    body["obligation"],
                    serde_json::to_value(obligation).unwrap()
                );
                let actions = [&body["action_a"], &body["action_b"]];
                assert!(actions.iter().any(|action| action["kind"] == "end"));
                assert!(actions.iter().any(|action| action["kind"] == "receive"
                    && action["peer"] == serde_json::to_value(hidden.named("Seller")).unwrap()));
                vec![
                    (history_a, &body["history_a"]),
                    (history_b, &body["history_b"]),
                ]
            }
            RealizabilityCounterexample::EnvironmentDefeat {
                defeats_per_branch,
                obligation,
                ..
            } => {
                assert_eq!(body.as_object().unwrap().len(), 6);
                assert_eq!(body["kind"], "environment-defeat");
                assert_eq!(
                    body["obligation"],
                    serde_json::to_value(obligation).unwrap()
                );
                let branches = body["defeats_per_branch"].as_array().unwrap();
                assert!(!branches.is_empty());
                assert_eq!(branches.len(), defeats_per_branch.len());
                defeats_per_branch
                    .iter()
                    .zip(branches)
                    .map(|(native, branch)| {
                        assert_eq!(branch.as_object().unwrap().len(), 1);
                        (&native.play, &branch["play"])
                    })
                    .collect()
            }
        };
        // This checks that each wire step is the native transition written
        // through the shared writer (routing and shape). It does not assert the
        // hex spelling itself; FR-286-AC-41's hex property is held by
        // `every_reference_of_a_protocol_analysis_step_validates_against_the_typed_value_schema`.
        let mut sends = 0;
        for (native, wire) in plays {
            assert_eq!(wire.as_object().unwrap().len(), 2);
            assert_eq!(wire["initial"], native.initial.to_string());
            let steps = wire["steps"].as_array().unwrap();
            assert_eq!(steps.len(), native.steps.len());
            for (native, wire) in native.steps.iter().zip(steps) {
                assert_eq!(wire["successor"], native.successor.to_string());
                assert_eq!(
                    wire["transition"],
                    fsl_replay::shared_wire::protocol_transition_wire(&native.transition).unwrap()
                );
                match native.transition.send_record() {
                    Some(record) => {
                        sends += 1;
                        assert_eq!(wire.as_object().unwrap().len(), 3);
                        assert_eq!(
                            wire["send_record"],
                            fsl_replay::shared_wire::protocol_send_record_wire(record).unwrap()
                        );
                    }
                    None => {
                        assert_eq!(wire.as_object().unwrap().len(), 2);
                        assert!(wire.get("send_record").is_none());
                    }
                }
            }
        }
        assert!(
            sends > 0,
            "the real histories exercise send-record encoding"
        );
    }
    let document = analyze_document(&mut terminals, &found, &mut engine_output_admission)
        .expect("refutations have their bodies");
    let wire: serde_json::Value = serde_json::from_slice(&document.to_bytes().unwrap()).unwrap();
    let items = wire["items"].as_array().unwrap();
    assert_eq!(wire["last_stage"], "S8");
    assert_eq!(items.len(), 2);
    for (at, item) in items.iter().enumerate() {
        assert_eq!(item["request_index"], at);
        assert_eq!(item["result"], "refuted");
        assert_eq!(item["counterexample"], *found[at].wire.as_ref().unwrap());
    }

    let mut other_root = hidden.request(64);
    other_root
        .assessed_root
        .as_mut()
        .unwrap()
        .observation
        .as_mut()
        .unwrap()
        .identity = "another-protocol-claim".to_owned();
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![realizability_item(
            RequestIndex::new(1),
            &hidden.admitted,
            other_root,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    let (mut other_terminals, mut other_found) = split_records(records, &hidden.checked);
    assert_eq!(other_found.len(), 1, "the second genuine analysis refutes");
    assert_eq!(
        terminals[0].protocol_analysis_key(),
        other_terminals[0].protocol_analysis_key(),
        "assessed roots are not structural-key members"
    );
    assert_ne!(
        terminals[0].protocol_analysis_root(),
        other_terminals[0].protocol_analysis_root(),
        "the requests name different assessed observation roots"
    );
    fsl_analyze::analyze::analyze_item(
        &mut other_terminals[0],
        &other_found,
        &mut engine_output_admission,
    )
    .expect("the genuine counterexample belongs to its own root");
    let mut substituted = other_found.pop().unwrap();
    let Counterexample::ProtocolAnalysis(native) = &substituted.counterexample else {
        panic!("a genuine native protocol-analysis counterexample");
    };
    assert_eq!(
        substituted.wire.as_ref().unwrap(),
        &native.to_wire().unwrap()
    );
    assert_eq!(substituted.backend, found[0].backend);
    substituted.request_index = terminals[0].request_index();
    assert!(
        matches!(
            fsl_analyze::analyze::analyze_item(&mut terminals[0], &[substituted], &mut engine_output_admission),
            Err(fsl_replay::OutcomeItemError::CounterexampleAssociation)
        ),
        "matching typed evidence and wire from a different assessed root must not attach to the original item"
    );
}

/// Expected member-specific numeric view; the native FR-352 record remains numeric.
pub(crate) fn counterexample_key(native: &serde_json::Value) -> serde_json::Value {
    let mut key = native.clone();
    for member in ["max_depth", "max_history"] {
        if let Some(value) = key["bounds"][member].as_u64() {
            key["bounds"][member] = serde_json::Value::String(value.to_string());
        }
    }
    for channel in key["channels"].as_array_mut().unwrap() {
        if let Some(value) = channel["capacity"]["value"].as_u64() {
            channel["capacity"]["value"] = serde_json::Value::String(value.to_string());
        }
        if channel["delivery"]["kind"] == "between" {
            for member in ["lower", "upper"] {
                let value = channel["delivery"][member].as_u64().unwrap();
                channel["delivery"][member] = serde_json::Value::String(value.to_string());
            }
        }
    }
    key
}

#[trace("FR-276-AC-1")]
#[test]
fn pre_cancelled_realizability_returns_cancelled_before_analysis() {
    use filament_exact::CancelCause;
    use fsl_analyze::protocol_analysis::realizability_item;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let mut request = fixture.request(64);
    request.strategy_profile = Some("unsupported-profile".to_owned());
    let (cancel, polls) = crate::protocol_projection::cancel_after_polls(usize::MAX);
    cancel.cancel(CancelCause::Requested);

    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);

    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the protocol engine registers"),
        vec![realizability_item(
            RequestIndex::new(0),
            &fixture.admitted,
            request,
        )],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");

    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert!(records[0].protocol_analysis.is_none());
    assert_eq!(
        records[0]
            .terminal()
            .expect("a terminal cancellation")
            .value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        })
    );
}

#[trace("FR-276-AC-7")]
#[test]
fn realizability_stops_at_the_cancelled_work_poll() {
    use filament_exact::CancelCause;
    use fsl_analyze::protocol_analysis::realizability_item;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let request = fixture.request(64);
    let (cancel, polls) = crate::protocol_projection::cancel_after_polls(3);

    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);

    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the protocol engine registers"),
        vec![realizability_item(
            RequestIndex::new(0),
            &fixture.admitted,
            request,
        )],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");

    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 3);
    assert_eq!(cancel.cause(), Some(CancelCause::Requested));
    assert!(records[0].protocol_analysis.is_none());
    assert_eq!(
        records[0]
            .terminal()
            .expect("a terminal cancellation")
            .value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        })
    );
}
