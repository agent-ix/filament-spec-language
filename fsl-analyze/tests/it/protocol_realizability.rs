// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-571, FR-572, FR-574, FR-575 (TC-1411, TC-1412, TC-1414, TC-1415):
//! deciding realizability over the `fsl-eval` arena (ADR-036 slice 4).

use crate::fill::CellStarts as _;
use crate::route::TestRoot;
use crate::shared_world::ModelDocuments;
use fsl_semantics::check::capability_wire;
use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use filament_contract_model::{CheckedNodeId, CheckedPackageV2};
use fsl_analyze::analyze::{analyze_items, AnalyzeLimits, AnalyzeRecord, DeadlineSupply, Engines};
use fsl_analyze::protocol_analysis::{
    self, projection_item, realizability_item, realize, realize_tampered, replay_counterexample,
    replay_strategy, ProjectionRequest, RealizabilityOutcome, RealizabilityRefusal,
    RealizabilityRequest,
};
use fsl_eval::model_subject::{ProtocolSubject, RoleBinding};
use fsl_eval::simulation::protocol::StepKind;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay::protocol_analysis::{
    AnalysisOutcome, AssessedRoot, BoundsDraft, InconclusiveCause, Observed, Play,
    ProjectionBoundsDraft, RealizabilityCounterexample, RealizabilityDisagreement,
    RealizabilityWitness, RunBudget, RunLimit, StrategyAction, UnsupportedSlug,
};
use fsl_replay::shared_wire::node_id_text::node_text;
use fsl_replay::spine::{read_native_run_result, NativeRunResult, ProtocolAnalysisKind};
use fsl_replay::{
    Certification, DecidingElement, Execution, IncompleteCause, InconclusiveCause as Fr331Cause,
    ModelCheckLimit, ProofBasis, ResultLabel, SeparatingWitnessRecord, SettlementBasis,
    TerminalValue, Truth, UnavailabilityCause,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::{Candidate, CandidateOutcome, Registry};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use crate::fill::{instance, model_subject, package, source_memory, PACKAGE};
use crate::protocol_projection::{admitted, admitted_source, clause, named, root as assessed_root};

/// The output owner of a request, with its projected-node limit.
fn request_output_admission(
    request: &RealizabilityRequest<'_>,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: request.subject.model.simulation.limits.emit.projected_nodes,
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
    documents: ModelDocuments,
    initial: Vec<DocumentRef>,
}

impl Fixture {
    pub(crate) fn native_read(&self) -> fsl_package::AdmittedPackageRead<'_> {
        fsl_package::read_evaluation_package(
            &self.checked,
            fsl_semantics::library::LibraryName::new(
                self.checked.checked().package_name().to_owned(),
            )
            .unwrap(),
            &self.documents.packages,
            fsl_package::V2ReadLimits::fixture(),
            fsl_package::EmitLimits::fixture(),
        )
        .expect("the original checked source and its own emission admit together")
    }

    pub(crate) fn bind_native<'a>(
        &'a self,
        read: &'a fsl_package::AdmittedPackageRead<'_>,
        mut request: RealizabilityRequest<'a>,
    ) -> RealizabilityRequest<'a> {
        assert!(std::ptr::eq(
            request
                .subject
                .model
                .simulation
                .input
                .reference_source_owner()
                .unwrap(),
            &self.checked
        ));
        request.subject.model.simulation.input.source_read = Some(fsl_package::SourceRead::new(
            read,
            &self.documents.packages,
            &[],
        ));
        request
    }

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
        let mut documents = crate::fill::documents();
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
        let checked = package_source_over_local(
            model.to_vec(),
            package_name,
            source,
            filament_semantic_value::checking::CheckMode::Linked,
        );
        let model_document = fsl_model_intake::parse_document(
            model,
            fsl_foundation::IntakeLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the published domain package reads");
        let domain = model_document.tree()["package"]["identity"]
            .as_str()
            .expect("the domain package names itself");
        let admitted = admitted(&checked, domain, model);
        let initial = fsl_semantics::model::observation::document_reference(snapshot)
            .expect("the authored snapshot names itself");
        let documents = ModelDocuments {
            document: model.to_vec(),
            packages: fsl_model_intake::package_input([model], fixture_bounds(), fixture_storage())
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

    /// Compile the authored protocol body through the ordinary fixture unit
    /// wrapper while selecting the published domain model. The vector owns
    /// only the protocol body; its standard language/profile/model header is
    /// supplied by the fixture wrapper.
    pub(crate) fn from_published_body(
        package_name: &str,
        body: &str,
        model: &[u8],
        snapshot: &[u8],
    ) -> Self {
        let model_document = fsl_model_intake::parse_document(
            model,
            fsl_foundation::IntakeLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the published domain package reads");
        let domain = model_document.tree()["package"]["identity"]
            .as_str()
            .expect("the domain package names itself");
        let source = crate::fill::unit_text_with("", body).replace(
            &format!("model M = \"{PACKAGE}\";"),
            &format!("model M = \"{domain}\";"),
        );
        let checked = package_source_over_local(
            model.to_vec(),
            package_name,
            &source,
            filament_semantic_value::checking::CheckMode::Linked,
        );
        let admitted = admitted(&checked, domain, model);
        let initial = fsl_semantics::model::observation::document_reference(snapshot)
            .expect("the authored snapshot names itself");
        let documents = ModelDocuments {
            document: model.to_vec(),
            packages: fsl_model_intake::package_input([model], fixture_bounds(), fixture_storage())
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
        let mut documents = crate::fill::documents();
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
            definition_key: Some(format!("ix://{}/Flow", clause(&self.admitted).package)),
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
        self.decide_needing(
            request,
            fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        )
    }

    /// [`Self::decide`] with the supplied projected-node allowance.
    fn decide_needing(
        &self,
        request: RealizabilityRequest<'_>,
        projected_nodes: u64,
    ) -> RealizabilityOutcome {
        self.decide_needing_output(request, projected_nodes)
    }

    /// [`Self::decide`] with the supplied projected-node allowance.
    fn decide_needing_output(
        &self,
        request: RealizabilityRequest<'_>,
        projected_nodes: u64,
    ) -> RealizabilityOutcome {
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits { projected_nodes },
        );
        realize(
            &self.admitted,
            request,
            &mut TestRoot::new().exec(),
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
    match outcome.1 {
        AnalysisOutcome::Proved(witness) => witness,
        other => panic!("expected a witness: {other:?}"),
    }
}

pub(crate) fn refuted(outcome: RealizabilityOutcome) -> RealizabilityCounterexample {
    match outcome.1 {
        AnalysisOutcome::Refuted(counterexample) => counterexample,
        other => panic!("expected a refutation: {other:?}"),
    }
}

fn inconclusive(outcome: RealizabilityOutcome) -> InconclusiveCause {
    match outcome.1 {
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
    let DecidingElement::Protocol(deciding_node) = &separating_witness.deciding_element else {
        panic!("the counterexample is decided by its protocol node");
    };
    assert_eq!(
        deciding_node,
        &node_text(&obligation).expect("the node encodes")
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
    let request = fixture.request(64);
    let mut output_admission = request_output_admission(&request);
    let found = witness(
        realize(
            &fixture.admitted,
            request,
            &mut TestRoot::new().exec(),
            &mut output_admission,
        )
        .expect("admitted"),
    );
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
    let walked = replay_strategy(
        &fixture.admitted,
        fixture.request(64),
        &found,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admitted");
    assert_eq!(witness(walked), found);

    let mut edited = found.clone();
    for strategy in &mut edited.strategies {
        if strategy.role == fixture.named("Warehouse") {
            strategy.table.insert(Vec::new(), StrategyAction::End);
        }
    }
    let failed = replay_strategy(
        &fixture.admitted,
        fixture.request(64),
        &edited,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admitted");
    assert_eq!(
        inconclusive(failed),
        InconclusiveCause::StrategyReplayFailed
    );
}

#[trace("FR-1097-AC-18")]
#[test]
fn equal_protocol_roots_retain_separate_plays_in_one_observation_class() {
    use fsl_eval::simulation::{SubjectSystem, TransitionSystem};

    let mut fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let single = witness(fixture.run());
    assert!(single.closure.closed);
    assert!(single.closure.plays >= 2);
    // The transition cap applies to production exploration. The independent
    // strategy walk supplies the witness play count after exploration.
    let one_root_cap = (1..=128)
        .find(|&cap| {
            let mut request = fixture.request(64);
            request.budget.max_transitions = cap;
            match fixture.decide(request).1 {
                AnalysisOutcome::Proved(_) => true,
                AnalysisOutcome::Failed(RunLimit {
                    limit: ModelCheckLimit::MaxTransitions,
                    value,
                }) if value == cap => false,
                other => panic!("unexpected one-root result at cap {cap}: {other:?}"),
            }
        })
        .expect("the one-root fixture closes within the calibration range");

    let duplicate = fixture.documents.start("duplicate", &[("c", 0)]);
    fixture.initial.push(duplicate);
    let subject = fixture.subject();
    let system = crate::fill::concrete_sc_system(&subject);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let roots = system.try_initial(&mut exec).expect("both roots settle");
    assert_eq!(roots.len(), 2);
    assert_eq!(
        system.loop_state_key(&roots[0], &exec).unwrap(),
        system.loop_state_key(&roots[1], &exec).unwrap()
    );

    let mut request = fixture.request(64);
    request.budget.max_transitions = one_root_cap;
    assert!(matches!(
        fixture.decide(request).1,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxTransitions,
            value,
        }) if value == one_root_cap
    ));

    let repeated = witness(fixture.run());
    assert!(repeated.closure.closed);
    assert_eq!(repeated.closure.plays, 2 * single.closure.plays);
    assert_eq!(repeated.strategies, single.strategies);
    let replayed = replay_strategy(
        &fixture.admitted,
        fixture.request(64),
        &repeated,
        &mut TestRoot::new().exec(),
    )
    .expect("the two-root strategy is admitted for replay");
    assert_eq!(witness(replayed), repeated);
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
    assert!(matches!(
        fixture.decide(request).1,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 1
        })
    ));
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
            &mut TestRoot::new().exec(),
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
    let DecidingElement::Protocol(deciding_node) = &separating_witness.deciding_element else {
        panic!("the counterexample is decided by its protocol node");
    };
    assert_eq!(
        deciding_node,
        &node_text(&obligation).expect("the node encodes")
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
    assert_eq!(
        inconclusive(fixture.decide_needing(fixture.request(64), 1_180_000)),
        InconclusiveCause::CutCount
    );
}

fn assert_protocol_witness_equal(
    actual: &SeparatingWitnessRecord,
    expected: &SeparatingWitnessRecord,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.quantifier, expected.quantifier);
    assert_eq!(actual.deciding_comparison, expected.deciding_comparison);
    assert!(actual.operands.is_none() && expected.operands.is_none());
    assert_eq!(actual.decision_path, expected.decision_path);
    assert_eq!(actual.index, expected.index);
    assert_eq!(actual.trace_position, expected.trace_position);
    let (DecidingElement::Protocol(a), DecidingElement::Protocol(b)) =
        (&actual.deciding_element, &expected.deciding_element)
    else {
        panic!("two authentic protocol deciding elements");
    };
    assert_eq!(a, b);
    assert!(fixture_path_equal(
        &actual.value_path,
        &expected.value_path,
        owner,
    ));
}

fn assert_realizability_equal(
    actual: &RealizabilityOutcome,
    expected: &RealizabilityOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.0, expected.0);
    match (&actual.1, &expected.1) {
        (AnalysisOutcome::Proved(a), AnalysisOutcome::Proved(b)) => assert_eq!(a, b),
        (AnalysisOutcome::Inconclusive(a), AnalysisOutcome::Inconclusive(b)) => assert_eq!(a, b),
        (AnalysisOutcome::Unsupported(a), AnalysisOutcome::Unsupported(b)) => assert_eq!(a, b),
        (AnalysisOutcome::Failed(a), AnalysisOutcome::Failed(b)) => {
            assert_eq!((&a.limit, a.value), (&b.limit, b.value))
        }
        (AnalysisOutcome::Refuted(a), AnalysisOutcome::Refuted(b)) => match (a, b) {
            (
                RealizabilityCounterexample::IndistinguishableHistories {
                    key: ak,
                    role: ar,
                    history_a: aa,
                    history_b: ab,
                    action_a: ax,
                    action_b: ay,
                    obligation: ao,
                    separating_witness: aw,
                },
                RealizabilityCounterexample::IndistinguishableHistories {
                    key: bk,
                    role: br,
                    history_a: ba,
                    history_b: bb,
                    action_a: bx,
                    action_b: by,
                    obligation: bo,
                    separating_witness: bw,
                },
            ) => {
                assert_eq!((ak, ar, aa, ab, ax, ay, ao), (bk, br, ba, bb, bx, by, bo));
                assert_protocol_witness_equal(aw, bw, owner);
            }
            (
                RealizabilityCounterexample::EnvironmentDefeat {
                    key: ak,
                    defeats_per_branch: ad,
                    obligation: ao,
                    separating_witness: aw,
                },
                RealizabilityCounterexample::EnvironmentDefeat {
                    key: bk,
                    defeats_per_branch: bd,
                    obligation: bo,
                    separating_witness: bw,
                },
            ) => {
                assert_eq!((ak, ad, ao), (bk, bd, bo));
                assert_protocol_witness_equal(aw, bw, owner);
            }
            _ => panic!("different native refutation forms: {a:?} / {b:?}"),
        },
        _ => panic!("different native realizability outcomes: {actual:?} / {expected:?}"),
    }
}

/// TC-1412: two runs on one key return one result.
#[trace("TC-1412", "FR-572-AC-5", "FSpec-FR-175-AC-6")]
#[test]
fn two_runs_on_one_key_return_one_result() {
    for fixture in [
        worked("exactly-once-premise", PICK, CANCELLED),
        worked("exactly-once-premise", PICK, ""),
    ] {
        let request = fixture.request(64);
        let mut owner = request_output_admission(&request);
        let first = realize(
            &fixture.admitted,
            request,
            &mut TestRoot::new().exec(),
            &mut owner,
        )
        .expect("the original first request admits");
        let second = fixture.run();
        assert_realizability_equal(&first, &second, &mut owner);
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
    assert_eq!(stopped_states.0, baseline.0);
    assert!(matches!(
        stopped_states.1,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 1
        })
    ));

    let mut transitions = fixture.request(64);
    transitions.budget.max_transitions = 0;
    let stopped_transitions = fixture.decide(transitions);
    assert_eq!(stopped_transitions.0, baseline.0);
    assert!(matches!(
        stopped_transitions.1,
        AnalysisOutcome::Failed(RunLimit {
            limit: ModelCheckLimit::MaxTransitions,
            value: 0
        })
    ));

    let mut changed_root = fixture.request(64);
    changed_root
        .assessed_root
        .as_mut()
        .expect("the fixture has an assessed root")
        .observation
        .as_mut()
        .expect("the fixture has an observation identity")
        .identity = "protocol-claim-other".to_owned();
    assert_eq!(fixture.decide(changed_root).0, baseline.0);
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
    match fixture.run().1 {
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
    match fixture.run().1 {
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
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admitted")
    .expect("the request reaches an arena")
}

fn edited_counterexample<R>(
    fixture: &Fixture,
    original: &mut RealizabilityCounterexample,
    edit: impl FnOnce(&mut RealizabilityCounterexample) -> R,
    restore: impl FnOnce(&mut RealizabilityCounterexample, R),
) -> Result<(), RealizabilityDisagreement> {
    let retained = edit(original);
    let result = replay(fixture, original);
    restore(original, retained);
    result
}

/// PA-20 (ADR-018 SM-7): both refutation forms the engine returns replay,
/// including one found over two initial states; each edit of a play, the
/// actions, the obligation, the key or the record disagrees.
#[trace("TC-1413", "FR-573-AC-2", "FR-573-AC-3")]
#[test]
fn the_realizability_replay_arm_reproduces_both_forms_and_refuses_edits() {
    let hidden = worked("exactly-once-premise", PICK, "");
    let mut found = refuted(hidden.run());
    assert_eq!(replay(&hidden, &found), Ok(()));
    assert!(matches!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories {
                    history_a,
                    history_b,
                    ..
                } = ce
                else {
                    panic!("the hidden choice's original histories");
                };
                let first = history_a.steps.len() >= history_b.steps.len();
                let removed = if first { history_a } else { history_b }.steps.remove(0);
                (first, removed)
            },
            |ce, (first, removed)| {
                let RealizabilityCounterexample::IndistinguishableHistories {
                    history_a,
                    history_b,
                    ..
                } = ce
                else {
                    panic!("the same original histories");
                };
                if first { history_a } else { history_b }
                    .steps
                    .insert(0, removed);
            }
        ),
        Err(RealizabilityDisagreement::StepNotSuccessor { .. })
    ));
    assert_eq!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories { history_a, .. } = ce
                else {
                    panic!("the original histories");
                };
                std::mem::replace(&mut history_a.initial, 7)
            },
            |ce, original| {
                let RealizabilityCounterexample::IndistinguishableHistories { history_a, .. } = ce
                else {
                    panic!("the same original histories");
                };
                history_a.initial = original;
            }
        ),
        Err(RealizabilityDisagreement::StepNotSuccessor { at: 0 })
    );
    assert_eq!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories {
                    action_a,
                    action_b,
                    ..
                } = ce
                else {
                    panic!("the original action pair");
                };
                std::mem::replace(action_b, action_a.clone())
            },
            |ce, original| {
                let RealizabilityCounterexample::IndistinguishableHistories { action_b, .. } = ce
                else {
                    panic!("the same original action pair");
                };
                *action_b = original;
            }
        ),
        Err(RealizabilityDisagreement::SameAction)
    );
    let other = hidden.named("Seller");
    assert_eq!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories { obligation, .. } = ce
                else {
                    panic!("the original obligation");
                };
                std::mem::replace(obligation, other)
            },
            |ce, original| {
                let RealizabilityCounterexample::IndistinguishableHistories { obligation, .. } = ce
                else {
                    panic!("the same original obligation");
                };
                *obligation = original;
            }
        ),
        Err(RealizabilityDisagreement::RecordMismatch)
    );
    let foreign = hidden.decide(hidden.request(63)).0;
    assert_eq!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories { key, .. } = ce else {
                    panic!("the original key");
                };
                std::mem::replace(key, foreign)
            },
            |ce, original| {
                let RealizabilityCounterexample::IndistinguishableHistories { key, .. } = ce else {
                    panic!("the same original key");
                };
                *key = original;
            }
        ),
        Err(RealizabilityDisagreement::KeyMismatch)
    );
    assert_eq!(
        edited_counterexample(
            &hidden,
            &mut found,
            |ce| {
                let RealizabilityCounterexample::IndistinguishableHistories {
                    separating_witness,
                    ..
                } = ce
                else {
                    panic!("the original witness");
                };
                separating_witness.trace_position.take()
            },
            |ce, original| {
                let RealizabilityCounterexample::IndistinguishableHistories {
                    separating_witness,
                    ..
                } = ce
                else {
                    panic!("the same original witness");
                };
                separating_witness.trace_position = original;
            }
        ),
        Err(RealizabilityDisagreement::RecordMismatch)
    );

    let lossy = worked("at-most-once", PICK, CANCELLED);
    let mut defeat = refuted(lossy.run());
    assert_eq!(replay(&lossy, &defeat), Ok(()));
    assert_eq!(
        edited_counterexample(
            &lossy,
            &mut defeat,
            |ce| {
                let RealizabilityCounterexample::EnvironmentDefeat {
                    defeats_per_branch,
                    separating_witness,
                    obligation,
                    ..
                } = ce
                else {
                    panic!("the original environment defeat");
                };
                let last = defeats_per_branch[0].play.steps.pop();
                let position = defeats_per_branch[0].play.steps.len() - 1;
                let replacement = AssessedRoot::new(Some(assessed_root()))
                    .unwrap()
                    .record(obligation, position)
                    .unwrap();
                (last, std::mem::replace(separating_witness, replacement))
            },
            |ce, (last, witness)| {
                let RealizabilityCounterexample::EnvironmentDefeat {
                    defeats_per_branch,
                    separating_witness,
                    ..
                } = ce
                else {
                    panic!("the same original environment defeat");
                };
                if let Some(last) = last {
                    defeats_per_branch[0].play.steps.push(last);
                }
                *separating_witness = witness;
            }
        ),
        Err(RealizabilityDisagreement::NotTheStatedViolation)
    );
    let mut none = defeat;
    if let RealizabilityCounterexample::EnvironmentDefeat {
        defeats_per_branch, ..
    } = &mut none
    {
        defeats_per_branch.clear();
    }
    assert_eq!(
        replay(&lossy, &none),
        Err(RealizabilityDisagreement::NotTheStatedViolation)
    );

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
    let outcome = fixture.run().1;
    assert!(
        !matches!(outcome, AnalysisOutcome::Refuted(_)),
        "a role that can wait is not refuted: {outcome:?}"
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
    let key = fixture.run().0;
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
    let mut avoidable = claim;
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
    let key = fixture.run().0;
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
    let root = TestRoot::new();
    let mut exec = root.exec();
    let model =
        fsl_eval::simulation::model::ModelSystem::new(subject.model.simulation.clone(), &mut exec)
            .expect("the model admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut exec).expect("the protocol admits");
    let mut state = system
        .try_initial(&mut exec)
        .expect("initial states settle")
        .remove(0);
    let mut steps = Vec::new();
    loop {
        let successors = system
            .successors(&state, &mut exec)
            .expect("expands")
            .successors;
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
    let untouched = realize_tampered(
        &hidden.admitted,
        request,
        &|_| {},
        &mut output_admission,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert!(matches!(untouched.1, AnalysisOutcome::Refuted(_)));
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
        &mut crate::route::TestRoot::new().exec(),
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
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert_eq!(inconclusive(edited), InconclusiveCause::ReplayDisagreed);
}

fn projection_request(fixture: &Fixture, max_depth: u64) -> ProjectionRequest {
    ProjectionRequest {
        protocol: clause(&fixture.admitted),
        definition_key: Some(format!("ix://{}/Flow", clause(&fixture.admitted).package)),
        role: fixture.named("Warehouse"),
        profile: Some("bounded-static".to_owned()),
        bounds: Some(ProjectionBoundsDraft {
            max_depth: Some(max_depth),
        }),
        assessed_root: Some(assessed_root()),
        budget: RunBudget::default(),
    }
}

fn assert_protocol_terminal(actual: &TerminalValue, expected: &TerminalValue) {
    if let Some(expected) = expected.incomplete_cause() {
        let actual = actual
            .incomplete_cause()
            .expect("the original incomplete cause");
        match (actual, expected) {
            (IncompleteCause::Stopped { stop: a }, IncompleteCause::Stopped { stop: b }) => {
                assert_eq!(a.setting, b.setting);
                assert_eq!(a.bound, b.bound);
                assert_eq!(a.needed, b.needed);
            }
            (IncompleteCause::Stopped { stop: a }, IncompleteCause::Stopped { stop: b }) => {
                assert_eq!(a, b)
            }
            _ => panic!("unexpected protocol incomplete shapes: {actual:?} / {expected:?}"),
        }
        return;
    }
    match (actual.native_value(), expected.native_value()) {
        (
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: a,
            },
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: b,
            },
        ) => assert_eq!(a, b),
        (TerminalValue::Refuted, TerminalValue::Refuted) => {}
        (
            TerminalValue::Inconclusive(Fr331Cause::ProtocolAnalysis(a)),
            TerminalValue::Inconclusive(Fr331Cause::ProtocolAnalysis(b)),
        ) => assert_eq!(a, b),
        (
            TerminalValue::Inconclusive(Fr331Cause::BoundReached { depth: a }),
            TerminalValue::Inconclusive(Fr331Cause::BoundReached { depth: b }),
        ) => assert_eq!(a, b),
        (
            TerminalValue::Unsupported(UnavailabilityCause::ProtocolAnalysis(a)),
            TerminalValue::Unsupported(UnavailabilityCause::ProtocolAnalysis(b)),
        ) => assert_eq!(a, b),
        _ => panic!("unexpected protocol terminal shapes: {actual:?} / {expected:?}"),
    }
}

/// The FR-360 axes one served item settled with, read from its terminal
/// record and its carried result.
fn axes(
    record: &AnalyzeRecord,
) -> (
    &TerminalValue,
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
    let value = record.terminal().expect("a terminal record").value();
    assert_protocol_terminal(value, &settlement.value);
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
    let sound_read = sound.native_read();
    let hidden_read = hidden.native_read();
    let lossy_read = lossy.native_read();
    let open_read = open.native_read();
    let each_read = each.native_read();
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
        items.push(projection_item(
            at(items.len()),
            &fixture.admitted,
            request,
            fsl_foundation::default_value_limits(),
        ));
    }
    // Realizability: proved, both refutations, inconclusive, unsupported, failed.
    let mut unstated = sound.request(64);
    unstated.role_knowledge = Some(None);
    let mut stopped = sound.request(64);
    stopped.budget = limited;
    for (fixture, read, request) in [
        (sound, &sound_read, sound.request(64)),
        (hidden, &hidden_read, hidden.request(64)),
        (lossy, &lossy_read, lossy.request(64)),
        (sound, &sound_read, unstated),
        (each, &each_read, each.request(64)),
        (sound, &sound_read, stopped),
    ] {
        items.push(realizability_item(
            at(items.len()),
            read.admitted(),
            fixture.bind_native(read, request),
            fsl_foundation::default_value_limits(),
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
        fsl_foundation::default_value_limits(),
    ));
    items.push(realizability_item(
        at(items.len()),
        open_read.admitted(),
        open.bind_native(&open_read, open.request(64)),
        fsl_foundation::default_value_limits(),
    ));
    // One original owner covers all 13 actual searches and their retained
    // request/publication data; this positive fixture does not assert a minimum.
    let mut engine_output_admission = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    let root = TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("they register"),
        items,
        root.bounds().cancel(),
        &root.exec(),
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
    let uncertified = || TerminalValue::Proved {
        basis: ProofBasis::Exhaustive,
        certification: Certification::Uncertified,
    };
    let limit = || {
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::MaxStates.stop_record(1, None)),
        })
    };
    for (at, (value, label, basis, execution, truth)) in records.iter().map(axes).enumerate() {
        let (want, axes) = match at {
            0 | 5 => (Some(uncertified()), proved),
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
            4 | 10 => (Some(limit()), stopped),
            11 => (
                Some(TerminalValue::Incomplete(IncompleteCause::Stopped {
                    stop: Box::new(ModelCheckLimit::MaxTransitions.stop_record(1, None)),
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
            Some(want) => assert_protocol_terminal(value, &want),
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
    written_records_read_back(&records, &mut engine_output_admission);
}

/// FSpec FR-352-AC-14, FR-574-AC-8: each served result is written as a
/// `native-run-result/2` protocol-analysis record that the strict reader
/// reads back to an equal record, of the result's kind and with its
/// settlement; a refutation's record carries its counterexample's FR-351
/// record unchanged, and no other record carries one.
fn written_records_read_back(
    records: &[AnalyzeRecord],
    engine_output_admission: &mut fsl_foundation::budget::OutputAdmission,
) {
    let fixture = FixtureContext::new();
    for (at, served) in records.iter().enumerate() {
        let artifact = served.protocol_analysis.as_ref().expect("a result");
        let record = artifact
            .record(fixture.bounds(), fixture.storage())
            .expect("the result has a record");
        let bytes = record.to_bytes().expect("the record encodes");
        let NativeRunResult::ProtocolAnalysis(read) =
            read_native_run_result(&bytes).expect("the strict reader reads it")
        else {
            panic!("item {at}: a protocol-analysis record");
        };
        assert_eq!(read.key(), record.key(), "item {at}");
        assert_eq!(read.label(), record.label(), "item {at}");
        assert_eq!(read.execution(), record.execution(), "item {at}");
        assert_eq!(read.truth(), record.truth(), "item {at}");
        assert_eq!(read.settlement(), record.settlement(), "item {at}");
        assert_eq!(read.basis(), record.basis(), "item {at}");
        assert_eq!(read.has_witness(), record.has_witness(), "item {at}");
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
        let kind = match artifact.key() {
            fsl_replay::protocol_analysis::ProtocolAnalysisKey::Projection(_) => {
                ProtocolAnalysisKind::LocalProjection
            }
            fsl_replay::protocol_analysis::ProtocolAnalysisKey::Realizability(_) => {
                ProtocolAnalysisKind::Realizability
            }
        };
        let witness = artifact.separating_witness();
        assert_eq!(read.kind(), kind, "item {at}");
        match witness {
            Some(witness) => {
                assert!(record
                    .witness_is(
                        witness,
                        engine_output_admission,
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .expect("the native record preserves its complete witness"));
                assert!(
                    read.witness_is(
                        witness,
                        engine_output_admission,
                        fixture.bounds(),
                        fixture.storage(),
                    )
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
    let native_read = fixture.native_read();
    let mut missing = fixture.request(64);
    missing.definition_key = None;
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("they register"),
        vec![realizability_item(
            RequestIndex::new(0),
            native_read.admitted(),
            fixture.bind_native(&native_read, missing),
            fsl_foundation::default_value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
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
    // A generous finite projected-node allowance keeps this activation fixture focused
    // on the arena result.
    let outcome = fixture.decide_needing_output(request, 59_000_000);
    assert!(
        !matches!(outcome.1, AnalysisOutcome::Unsupported(_)),
        "{:?}",
        outcome.1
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
        !matches!(outcome.1, AnalysisOutcome::Unsupported(_)),
        "{:?}",
        outcome.1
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
        admission_fixture
            .checked
            .checked()
            .protocol("Flow")
            .unwrap(),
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
            &mut TestRoot::new().exec(),
            &mut output_admission,
        )
    };
    let premise = |outcome: &RealizabilityOutcome| {
        let ProtocolAnalysisKey::Realizability(key) = &outcome.0 else {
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
    assert_ne!(at_two.0, at_one.0);
    assert_eq!(
        premise(&unbound),
        CapacityPremise::Symbolic {
            name: "Bound".to_owned(),
            value: None
        }
    );
    for outcome in [&at_two, &unbound] {
        assert!(
            matches!(&outcome.1, AnalysisOutcome::Unsupported(cause)
                if cause.slug == UnsupportedSlug::SymbolicQueueCapacity),
            "{:?}",
            outcome.1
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
    let native_read = fixture.native_read();
    for (capacities, cause) in [
        (&[("Other", 1)][..], "unknown-member"),
        (&[("Bound", 1), ("Bound", 2)][..], "duplicate-member"),
    ] {
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let mut engine_output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        let records = analyze_items(
            &Engines::fsl().expect("they register"),
            vec![realizability_item(
                RequestIndex::new(0),
                native_read.admitted(),
                fixture.bind_native(&native_read, bound(capacities)),
                fsl_foundation::default_value_limits(),
            )],
            root.bounds().cancel(),
            &root.exec(),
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
        let ProtocolAnalysisKey::Realizability(key) = &outcome.0 else {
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
    assert_ne!(at_one.0, at_two.0);
    for outcome in [&at_one, &at_two] {
        assert!(
            matches!(
                outcome.1,
                AnalysisOutcome::Proved(_) | AnalysisOutcome::Refuted(_)
            ),
            "decided: {:?}",
            outcome.1
        );
    }
    // Two sends at capacity 1 under `reject` lose the second message, so the
    // environment defeats the protocol; the defeat equals the literal's in
    // every member but the key, which holds the premise as written.
    let literal = decided(&fixture("1"), &[]);
    let defeat = |outcome: &RealizabilityOutcome| match &outcome.1 {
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

fn counterexample_realizability_key_mut(
    counterexample: &mut fsl_analyze::analyze::Counterexample,
) -> &mut fsl_replay::protocol_analysis::RealizabilityKey {
    let fsl_analyze::analyze::Counterexample::ProtocolAnalysis(native) = counterexample else {
        panic!("the original protocol source");
    };
    let fsl_replay::protocol_analysis::ProtocolAnalysisCounterexample::Realizability(native) =
        native.as_mut()
    else {
        panic!("the original realizability source");
    };
    let key = match native.as_mut() {
        RealizabilityCounterexample::IndistinguishableHistories { key, .. }
        | RealizabilityCounterexample::EnvironmentDefeat { key, .. } => key,
    };
    let fsl_replay::protocol_analysis::ProtocolAnalysisKey::Realizability(key) = key else {
        panic!("the original realizability key");
    };
    key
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
    let hidden_read = hidden.native_read();
    let loss_read = loss.native_read();
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("engines register"),
        vec![
            realizability_item(
                RequestIndex::new(0),
                hidden_read.admitted(),
                hidden.bind_native(&hidden_read, hidden.request(64)),
                fsl_foundation::default_value_limits(),
            ),
            realizability_item(
                RequestIndex::new(1),
                loss_read.admitted(),
                loss.bind_native(&loss_read, loss.request(64)),
                fsl_foundation::default_value_limits(),
            ),
        ],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    let expected_keys: Vec<_> = records
        .iter()
        .map(|record| {
            let fixture = FixtureContext::new();
            let record = record
                .protocol_analysis
                .as_ref()
                .unwrap()
                .record(fixture.bounds(), fixture.storage())
                .unwrap();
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
    let (mut terminals, mut found) =
        split_records(records, &hidden.checked, &TestRoot::new().exec());
    assert_eq!(found.len(), 2);
    assert!(matches!(
        fsl_analyze::analyze::analyze_item(
            &mut terminals[0],
            &[],
            &TestRoot::new().exec(),
            &mut engine_output_admission
        ),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    assert!(matches!(
        fsl_analyze::analyze::analyze_item(
            &mut terminals[0],
            &found[1..],
            &TestRoot::new().exec(),
            &mut engine_output_admission
        ),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    for at in 0..found.len() {
        let other_body = found[1 - at].wire.as_ref().unwrap().clone();
        let original = &mut found[at];
        let body = original.wire.as_ref().unwrap().clone();
        let Counterexample::ProtocolAnalysis(native) = &original.counterexample else {
            panic!("the original protocol source");
        };
        let source_ptr = native.as_ref() as *const ProtocolAnalysisCounterexample;
        let large_key = counterexample_realizability_key_mut(&mut original.counterexample);
        let old_depth = std::mem::replace(&mut large_key.bounds.max_depth, u64::MAX);
        let old_history = std::mem::replace(&mut large_key.bounds.max_history, Some(u64::MAX));
        let old_delivery = std::mem::replace(
            &mut large_key.premises.channels[0].delivery,
            fsl_replay::protocol_analysis::DeliveryPremise::Between {
                lower: u64::MAX,
                upper: u64::MAX,
            },
        );
        let old_capacity0 = std::mem::replace(
            &mut large_key.premises.channels[0].capacity,
            fsl_replay::protocol_analysis::CapacityPremise::Literal { value: u64::MAX },
        );
        let old_capacity1 = std::mem::replace(
            &mut large_key.premises.channels[1].capacity,
            fsl_replay::protocol_analysis::CapacityPremise::Symbolic {
                name: "slots".to_owned(),
                value: Some(u64::MAX),
            },
        );
        let Counterexample::ProtocolAnalysis(large) = &original.counterexample else {
            panic!("the same original source");
        };
        let encoded = large
            .to_wire(&crate::route::TestRoot::new().exec())
            .unwrap();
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
        let key = counterexample_realizability_key_mut(&mut original.counterexample);
        key.bounds.max_depth = old_depth;
        key.bounds.max_history = old_history;
        key.premises.channels[0].delivery = old_delivery;
        key.premises.channels[0].capacity = old_capacity0;
        key.premises.channels[1].capacity = old_capacity1;

        let backend = std::mem::replace(&mut original.backend, BackendId::new("another-backend"));
        let result = fsl_analyze::analyze::analyze_item(
            &mut terminals[at],
            std::slice::from_ref(original),
            &TestRoot::new().exec(),
            &mut engine_output_admission,
        );
        original.backend = backend;
        assert!(matches!(
            result,
            Err(fsl_replay::OutcomeItemError::CounterexampleAssociation)
        ));

        let key = counterexample_realizability_key_mut(&mut original.counterexample);
        let replacement = format!("{}/another-analysis", key.definition_key);
        let definition = std::mem::replace(&mut key.definition_key, replacement);
        let Counterexample::ProtocolAnalysis(native) = &original.counterexample else {
            panic!("the same source");
        };
        let substituted_wire = native
            .to_wire(&crate::route::TestRoot::new().exec())
            .unwrap();
        let wire = std::mem::replace(&mut original.wire, Ok(substituted_wire));
        let result = fsl_analyze::analyze::analyze_item(
            &mut terminals[at],
            std::slice::from_ref(original),
            &TestRoot::new().exec(),
            &mut engine_output_admission,
        );
        counterexample_realizability_key_mut(&mut original.counterexample).definition_key =
            definition;
        original.wire = wire;
        assert!(matches!(
            result,
            Err(fsl_replay::OutcomeItemError::CounterexampleAssociation)
        ));

        let wire = std::mem::replace(&mut original.wire, Ok(other_body));
        let result = fsl_analyze::analyze::analyze_item(
            &mut terminals[at],
            std::slice::from_ref(original),
            &TestRoot::new().exec(),
            &mut engine_output_admission,
        );
        original.wire = wire;
        assert!(matches!(
            result,
            Err(fsl_replay::OutcomeItemError::CounterexampleBodyMismatch)
        ));
        for member in ["key", "obligation", "separating_witness"] {
            let mut changed = body.clone();
            changed.as_object_mut().unwrap().remove(member);
            let wire = std::mem::replace(&mut original.wire, Ok(changed));
            let result = fsl_analyze::analyze::analyze_item(
                &mut terminals[at],
                std::slice::from_ref(original),
                &TestRoot::new().exec(),
                &mut engine_output_admission,
            );
            original.wire = wire;
            assert!(matches!(
                result,
                Err(fsl_replay::OutcomeItemError::CounterexampleBodyMismatch)
            ));
        }
        let Counterexample::ProtocolAnalysis(native) = &original.counterexample else {
            panic!("the same original source");
        };
        assert!(std::ptr::eq(native.as_ref(), source_ptr));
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
    let document = analyze_document(
        &mut terminals,
        &found,
        &TestRoot::new().exec(),
        &mut engine_output_admission,
    )
    .expect("refutations have their bodies");
    let wire: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
    )
    .unwrap();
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
    let root = TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![realizability_item(
            RequestIndex::new(1),
            hidden_read.admitted(),
            hidden.bind_native(&hidden_read, other_root),
            fsl_foundation::default_value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");
    let (mut other_terminals, mut other_found) =
        split_records(records, &hidden.checked, &TestRoot::new().exec());
    assert_eq!(other_found.len(), 1, "the second genuine analysis refutes");
    assert_eq!(
        terminals[0].protocol_analysis_key(),
        other_terminals[0].protocol_analysis_key(),
        "assessed roots are not structural-key members"
    );
    assert!(
        !fixture_path_equal(
            terminals[0]
                .protocol_analysis_root()
                .expect("the original assessed root"),
            other_terminals[0]
                .protocol_analysis_root()
                .expect("the other assessed root"),
            &mut engine_output_admission,
        ),
        "the requests name different assessed observation roots"
    );
    fsl_analyze::analyze::analyze_item(
        &mut other_terminals[0],
        &other_found,
        &TestRoot::new().exec(),
        &mut engine_output_admission,
    )
    .expect("the genuine counterexample belongs to its own root");
    let mut substituted = other_found.pop().unwrap();
    let Counterexample::ProtocolAnalysis(native) = &substituted.counterexample else {
        panic!("a genuine native protocol-analysis counterexample");
    };
    assert_eq!(
        substituted.wire.as_ref().unwrap(),
        &native
            .to_wire(&crate::route::TestRoot::new().exec())
            .unwrap()
    );
    assert_eq!(substituted.backend, found[0].backend);
    substituted.request_index = terminals[0].request_index();
    assert!(
        matches!(
            fsl_analyze::analyze::analyze_item(&mut terminals[0], &[substituted], &TestRoot::new().exec(), &mut engine_output_admission),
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
    use fsl_replay::IncompleteCause;

    let fixture = worked("exactly-once-premise", PICK, CANCELLED);
    let mut request = fixture.request(64);
    request.strategy_profile = Some("unsupported-profile".to_owned());
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let context = FixtureContext::new().with_cancel(cancel);

    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);

    let mut engine_output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the protocol engine registers"),
        vec![realizability_item(
            RequestIndex::new(0),
            &fixture.admitted,
            request,
            fsl_foundation::default_value_limits(),
        )],
        context.bounds().cancel(),
        &fsl_replay_spine::route::route_ctx(context.bounds(), crate::route::storage()),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut engine_output_admission,
    )
    .expect("the declared request owner admits this fixture");

    assert!(records[0].protocol_analysis.is_none());
    assert!(matches!(
        records[0]
            .terminal()
            .expect("a terminal cancellation")
            .value()
            .incomplete_cause(),
        Some(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// Compile a published vector's exact source without routing it through the
/// shared-world declaration fixture. The vector keys pin checked expression
/// identities from this local source pipeline.
fn package_source_over_local(
    document: Vec<u8>,
    package_name: &str,
    text: &str,
    mode: filament_semantic_value::checking::CheckMode,
) -> CheckedPackage {
    use filament_semantic_value::checking::CheckingLimits;
    use fsl_foundation::SourceIdentity;
    use fsl_replay_base::test_support::FixtureContext;
    use fsl_semantics::check::PackageDeclarations;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_unit;
    let fixture = FixtureContext::new();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], fixture.bounds(), fixture.storage())
            .expect("the model package admits");
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        SourceIdentity::new("agent-ix", "counter"),
        "counter.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(
        parsed.is_admissible(),
        "S1: {text}: {:?}",
        parsed.diagnostics()
    );
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|clause| {
        fsl_forms::parse_clause_form(
            &context,
            clause,
            fsl_cst::SyntaxLimits::default(),
            fixture.bounds().cancel(),
        )
    })
    .expect("the operation clauses parse");
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        package_name.to_owned(),
        built,
        models,
        Vec::new(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the unit assembles")
    .check(
        mode,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    CheckedPackage::link(graph)
}
