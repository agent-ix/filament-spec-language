// SPDX-License-Identifier: AGPL-3.0-or-later
//! The unchanged campaign and example inputs exercise the ordinary producer.
//! Files in fixtures/ are from agent-ix/filament-examples at
//! a88fa27c050a69e27dda12e359ed1c0dd6556755, under the included MIT license.
//! The three examples are claims, engines and robot-routes respectively.

mod constraint;
mod partial;

use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::simulation::model::{
    BorrowedRelation, ExpansionLimits, ModelCheckInput, ModelFinding, ModelSimulationRequest,
    ModelSystem, NativeExecutionProbe, PopulationUniverse, SubjectRunLimits,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, ExpansionEvent, ExpansionScratch, SuccessorSink,
};
use fsl_eval::simulation::{ExpansionFailure, NativeParentOrdinal, TransitionSystem};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::observation::{document_reference, DocumentProvision};
use ix_trace_rs::trace;

use crate::route::TestRoot;
use crate::shared_world::{declarations, OperationClauses, UnitSource};

#[derive(Debug, Default)]
struct Probe {
    labels: AtomicUsize,
    unpacks: AtomicUsize,
    compiled_predicates: AtomicUsize,
}

impl NativeExecutionProbe for Probe {
    fn preparing(&self) {
        panic!("the general relation must not install a compiler");
    }

    fn prepared(&self, _: &str, _: u64, _: u64) {
        panic!("unexpected compiled preparation");
    }

    fn expanded(&self, _: u64, _: usize) {
        panic!("unexpected compiled expansion");
    }

    fn transition_serialized(&self) {
        self.labels.fetch_add(1, Ordering::Relaxed);
    }

    fn row_unpacked(&self) {
        self.unpacks.fetch_add(1, Ordering::Relaxed);
    }

    fn borrowed_predicate(&self, compiled: bool) {
        if compiled {
            self.compiled_predicates.fetch_add(1, Ordering::Relaxed);
        }
    }
}

impl Probe {
    fn counts(&self) -> (usize, usize) {
        (
            self.labels.load(Ordering::Relaxed),
            self.unpacks.load(Ordering::Relaxed),
        )
    }
}

struct Edge {
    occurrence: ActionOccurrence,
    transition_key: Arc<[u8]>,
    post_key: Vec<u8>,
    findings: Vec<ModelFinding>,
}

struct Capture<'a, 's, 'm> {
    relation: &'a BorrowedRelation<'s, 'm>,
    parent: NativeParentOrdinal,
    edges: Vec<Edge>,
    parent_findings: Vec<ModelFinding>,
}

impl SuccessorSink for Capture<'_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        match event {
            ExpansionEvent::Disabled { .. }
            | ExpansionEvent::Undefined { .. }
            | ExpansionEvent::Refused { .. } => {}
            ExpansionEvent::Finding { finding, .. } => self.parent_findings.push(finding.clone()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                assert!(
                    step.result().is_none(),
                    "this fixture has no operation result"
                );
                let mut findings = Vec::new();
                self.relation
                    .visit_step_findings(self.parent, step, eval, |finding| {
                        findings.push(finding);
                        Ok(())
                    })?;
                self.edges.push(Edge {
                    occurrence: step.occurrence(),
                    transition_key: step.encode_transition(eval).unwrap(),
                    post_key: self
                        .relation
                        .canonical_key_bytes(step.post_state(), eval)
                        .unwrap(),
                    findings,
                });
            }
        }
        Ok(())
    }
}

// Count distinct states, enabled edges, and invariant violations across
// distinct states. The per-edge comparison also checks their exact order.
fn compare(
    mut request: ModelSimulationRequest<'_>,
    property: &str,
    expected: (usize, usize, usize),
) {
    let probe = Arc::new(Probe::default());
    request.input = request.input.with_native_probe(probe.clone());
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let [start] = system.initial_states(&ctx).unwrap() else {
        panic!("expected exactly one initial state")
    };
    let relation = system
        .borrowed_relation(start, property, &mut ctx)
        .unwrap()
        .unwrap_or_else(|| {
            let export = system
                .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
                .map(|ir| ir.is_some());
            panic!("{property} declined the borrowed relation, native export {export:?}")
        });
    let mut seen = BTreeSet::new();
    let mut seen_labels = BTreeSet::new();
    let mut queue = VecDeque::from([start.clone()]);
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut total = 0;
    let mut violations = 0;
    while let Some(state) = queue.pop_front() {
        let packed = system.pack_state(&state, &ctx).unwrap().unwrap();
        if !seen.insert(
            system
                .state_key_bytes_with_budget(&state, system.identity_limits(), &ctx)
                .unwrap(),
        ) {
            continue;
        }
        assert!(seen.len() <= expected.0);
        let parent = NativeParentOrdinal(seen.len() as u128);
        let mut capture = Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
            parent_findings: Vec::new(),
        };
        let before = probe.counts();
        let holds = packed
            .with_row_view(|row| {
                let context = relation.context(parent, row).unwrap();
                let mut choices = Vec::new();
                relation
                    .visit_choices(&context, &mut ctx, |_, choice| {
                        choices.push(choice.occurrence());
                        Ok(())
                    })
                    .unwrap();
                let summary = relation
                    .expand(row, &context, &mut ctx, &mut scratch, &mut capture)
                    .unwrap();
                assert_eq!(summary.enabled, !choices.is_empty());
                let mut emitted: Vec<_> =
                    capture.edges.iter().map(|edge| edge.occurrence).collect();
                choices.sort_unstable_by_key(|occurrence| occurrence.ordinal());
                emitted.sort_unstable_by_key(|occurrence| occurrence.ordinal());
                assert_eq!(emitted, choices);
                relation.holds(row, &mut ctx).unwrap()
            })
            .unwrap();
        assert!(capture.edges.windows(2).all(|pair| {
            let left = &pair[0];
            let right = &pair[1];
            (
                &left.transition_key,
                &left.post_key,
                left.occurrence.ordinal(),
            ) < (
                &right.transition_key,
                &right.post_key,
                right.occurrence.ordinal(),
            )
        }));
        let (encoded, unpacks) = probe.counts();
        let mut new_labels = capture
            .edges
            .iter()
            .filter(|edge| seen_labels.insert(edge.transition_key.clone()))
            .count();
        for finding in &capture.parent_findings {
            if let ModelFinding::ContractUndetermined { transition, .. } = finding {
                let key = system.shared_transition_key(transition).unwrap();
                new_labels += usize::from(seen_labels.insert(key));
            }
        }
        assert_eq!(
            probe.counts().0,
            encoded,
            "finding labels must already be cached"
        );
        assert!(
            encoded - before.0 <= new_labels,
            "only new successor and finding labels need serialization"
        );
        assert_eq!(unpacks, before.1, "expansion stays on borrowed rows");
        let oracle = system.successors(&state, &mut ctx).unwrap();
        let contract_findings: Vec<_> = oracle
            .findings
            .iter()
            .filter(|finding| matches!(finding, ModelFinding::ContractUndetermined { .. }))
            .cloned()
            .collect();
        assert!(
            system
                .findings_equal(
                    &capture.parent_findings,
                    &contract_findings,
                    ctx.bounds(),
                    ctx.builder()
                )
                .unwrap(),
            "parent contract findings must match in order"
        );
        violations += oracle
            .findings
            .iter()
            .filter(|finding| matches!(finding, ModelFinding::InvariantViolated { .. }))
            .count();
        assert_eq!(
            holds,
            !oracle.findings.iter().any(|finding| matches!(finding,
            ModelFinding::InvariantViolated { clause, .. } if clause == property))
        );
        assert_eq!(capture.edges.len(), oracle.successors.len());
        total += capture.edges.len();
        let mut successors: Vec<_> = oracle
            .successors
            .into_iter()
            .map(|(transition, child)| {
                let label = system.shared_transition_key(&transition).unwrap();
                let post = system
                    .state_key_bytes_with_budget(&child, system.identity_limits(), &ctx)
                    .unwrap();
                (label, post, child)
            })
            .collect();
        successors.sort_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
        for (edge, (transition_key, post_key, child)) in capture.edges.into_iter().zip(successors) {
            assert_eq!(
                edge.transition_key, transition_key,
                "borrowed transition order must match the ordinary relation"
            );
            assert!(child
                .reached_by()
                .is_some_and(|effect| effect.result.is_none()));
            assert_eq!(
                edge.post_key, post_key,
                "borrowed successor keys must match in order",
            );
            let reference = system.successors(&child, &mut ctx).unwrap();
            assert!(system
                .findings_equal(
                    &edge.findings,
                    &reference.findings,
                    ctx.bounds(),
                    ctx.builder()
                )
                .unwrap());
            queue.push_back(child);
        }
    }
    assert_eq!((seen.len(), total, violations), expected);
    // Positive controls for the two probes used around expansion.
    let (serializations, unpacks) = probe.counts();
    assert!(
        serializations > 0,
        "the transition serialization probe never fired"
    );
    let layout = system.packed_layout(&ctx).unwrap().unwrap();
    layout
        .unpack(relation.root(), ctx.bounds(), ctx.builder())
        .unwrap()
        .unwrap();
    assert_eq!(probe.counts().1, unpacks + 1);
}

struct Example {
    package: &'static str,
    population: &'static str,
    keys: &'static [&'static str],
    rules: &'static str,
    model: &'static [u8],
    snapshot: &'static [u8],
}

impl Example {
    fn with_request(self, run: impl FnOnce(ModelSimulationRequest<'_>)) {
        let packages =
            fsl_model_intake::package_input([self.model], fixture_bounds(), fixture_storage())
                .unwrap();
        let graph = declarations(
            self.rules,
            &UnitSource {
                authority: "example",
                identity: self.package,
                path: "rules.fsl",
            },
            "package",
            &packages,
            OperationClauses::Parsed,
            Vec::new(),
        )
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
        let package = fsl_package::CheckedPackage::link(graph);
        let initial = document_reference(self.snapshot).unwrap();
        let snapshots = DocumentProvision::from([(initial.clone(), self.snapshot.to_vec())]);
        run(ModelSimulationRequest {
            input: ModelCheckInput::source(&package),
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![initial],
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: self.package.into(),
                    node: format!("ix://{}/{}", self.package, self.population),
                },
                keys: self.keys.iter().map(|s| (*s).into()).collect(),
            }],
            limits: SubjectRunLimits {
                normalization: Default::default(),
                observation: Default::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        });
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn guided_mutex() {
    let world = fsl_bench::guided_suites::mutex_world(&fsl_cst::ParserContext::new()).unwrap();
    let graph = fsl_bench::guided_suites::mutex_graph();
    assert_eq!((graph.states.len(), graph.edges.len()), (20, 67));
    compare(world.simulation(), "MutualExclusion", (20, 67, 0));
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn dial() {
    Example {
        package: "example/dial",
        population: "dials",
        keys: &["d"],
        rules: include_str!("fixtures/dial.fsl"),
        model: include_bytes!("fixtures/dial.semantic-ir.json"),
        snapshot: include_bytes!("fixtures/start-0.json"),
    }
    .with_request(|request| compare(request, "AtMostThree", (4, 10, 1)));
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn tank() {
    Example {
        package: "example/tank",
        population: "tanks",
        keys: &["t"],
        rules: include_str!("fixtures/tank-simulate.fsl"),
        model: include_bytes!("fixtures/tank.semantic-ir.json"),
        snapshot: include_bytes!("fixtures/tank-0.json"),
    }
    .with_request(|request| compare(request, "AtMostTwo", (4, 6, 1)));
}

fn fleet(rules: &'static str) -> Example {
    Example {
        package: "example/robot-routes",
        population: "robots",
        keys: &["ada", "bert"],
        rules,
        model: include_bytes!("fixtures/fleet.semantic-ir.json"),
        snapshot: include_bytes!("fixtures/initial.json"),
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn fleet_enum_guard_argument_and_write() {
    // Isolate enum binding on the fleet data. This reduced rule set allows
    // collisions and all moves except remaining in the current cell.
    let rules = r#"
        language "ix:native" edition "1-draft";
        profile v = "filament.model.complete/v1";
        model Fleet = "example/robot-routes";
        pre ChangeCell using v on Fleet::Robot::move { destination != self.cell }
        post MoveOneCell using v on Fleet::Robot::move { self.cell = destination }
        invariant ValidCell using v on Fleet::Robot at current { self.cell = self.cell }
    "#;
    // Four cells per robot, three destinations each at every state.
    fleet(rules).with_request(|request| compare(request, "ValidCell", (16, 96, 0)));
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn robot_routes() {
    // The unmodified example permits moves along the three spokes of the
    // junction, subject to occupancy by the other robot.
    fleet(include_str!("fixtures/routes.fsl"))
        .with_request(|request| compare(request, "NoSharedCell", (12, 24, 0)));
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn fleet_collision_reports_both_receivers_in_order() {
    let rules = r#"
        language "ix:native" edition "1-draft";
        profile v = "filament.model.complete/v1";
        model Fleet = "example/robot-routes";
        pre ChangeCell using v on Fleet::Robot::move { destination != self.cell }
        post MoveOneCell using v on Fleet::Robot::move { self.cell = destination }
        invariant NoSharedCell using v on Fleet::Robot at current {
            forall(r in Fleet::robots : r = self or r.cell != self.cell)
        }
    "#;
    // Four collisions each violate the invariant for both robots.
    fleet(rules).with_request(|request| compare(request, "NoSharedCell", (16, 96, 8)));
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn fleet_exists_binds_arguments_in_nested_call_scopes() {
    let rules = r#"
        language "ix:native" edition "1-draft";
        profile v = "filament.model.complete/v1";
        model Fleet = "example/robot-routes";
        function different using v(a: Fleet::Cell, b: Fleet::Cell): Boolean pure { a != b }
        function same using v(a: Fleet::Cell, b: Fleet::Cell): Boolean pure {
            not different(b, a)
        }
        pre FreeCell using v on Fleet::Robot::move {
            not exists(r in Fleet::robots : same(r.cell, destination))
        }
        post MoveOneCell using v on Fleet::Robot::move { self.cell = destination }
        invariant NoSharedCell using v on Fleet::Robot at current {
            forall(r in Fleet::robots : r = self or r.cell != self.cell)
        }
    "#;
    // Either robot may move to either of the two unoccupied cells.
    fleet(rules).with_request(|request| compare(request, "NoSharedCell", (12, 48, 0)));
}
