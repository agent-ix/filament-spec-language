// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-181 (TC-606, TC-615, TC-616): EN-1 checks a single-existential
//! hyperproperty (HP-5) through the possible family, on ADR-023 section 8's
//! vault (`crate::hyper_world`).
//!
//! Every expected outcome below is derived by hand from the vault's
//! transition relation (secure `l = i`, leaky `l = i xor h`; `h` never
//! changes) and from FR-181's rules. Each witness lasso is also read back by
//! an oracle written here that re-executes it through the vault's
//! `ModelSystem`, checks that its loop closes, that its loop is fair and that
//! the clause evaluator reads the body true on it; a brute-force oracle
//! enumerates every lasso of at most three steps and decides the claim without
//! the product.
//!
//! The settlement half of FR-181-AC-1 to AC-6 (product-closure certificate,
//! lasso and trap replay, `proved` / `refuted` / `inconclusive` / `incomplete`
//! records) is in the `settlement_ac_*` tests at the end of this file.

use filament_checked::model::hyper::HyperForm;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, Undefined};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_analyze::model_check::{
    FingerprintBits, FingerprintOptions, FingerprintSeed, HyperRefusal, ModelCheckRefusal,
};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{BodySense, HyperInputs, HyperLetters, HyperProduct, Property};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{StopReason, TransitionSystem};
use fsl_eval::temporal::{
    evaluate_tuple, AtomReading, ComponentPosition, ComponentTrace, LetterStop, TemporalOutcome,
    TemporalPosition, TupleLetters, UndefinedCause,
};
use fsl_foundation::diagnostic::Code;
use fsl_replay::{
    Certification, ExistentialInstanceOutcome, ExistentialOutcome, IncompleteCause,
    InconclusiveCause, LassoWitness, ModelCheckLimit, ModelCheckLimits, ModelLasso, ModelPath,
    OpenCause, ProductClosure, ProductClosureRequest, ProofBasis, ResultLabel, RunEnd,
    SettlementBasis, StateGraphMethod, TerminalValue, WitnessSource,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::hyper_world::{
    high, input_of, instance, low, non_interference, Seams, Vault, World, STARTS,
};
use crate::route::TestRoot;

mod cancellation;

fn copy_path(path: &ModelPath) -> ModelPath {
    path.copy_within(fixture_bounds(), fixture_storage())
        .expect("the fixture path copies within limits")
}

fn fixture_output_admission() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: 10_000_000,
    })
}

/// Settle one checked HP-5 instance through FR-169, including its independent
/// product closure check and lasso replay.
fn settle_instance(
    world: &World,
    instance: ExistentialInstanceOutcome,
    limits: ModelCheckLimits,
) -> fsl_replay::ExistentialRecord {
    settle_at_depth(world, instance, limits, None)
}

/// [`settle_instance`] with the method's search horizon `max_depth`.
fn settle_at_depth(
    world: &World,
    instance: ExistentialInstanceOutcome,
    limits: ModelCheckLimits,
    max_depth: Option<u64>,
) -> fsl_replay::ExistentialRecord {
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
            claim: world
                .extra
                .clause
                .occurrence()
                .expect("authored claim occurrence")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 10_000_000,
        },
    );
    fsl_replay::settle_existential(
        &request,
        instance,
        &StateGraphMethod {
            limits,
            max_depth,
            seed: 0,
            state_constraint: false,
        },
        &mut output_owner,
        &mut TestRoot::new().exec(),
    )
    .expect("the HP-5 instance settles")
}

/// A start whose first vault has output 1 already.
const MIXED: [(i64, i64); 2] = [(0, 1), (1, 0)];

#[trace("FR-1051-AC-38", "FR-173-AC-6")]
#[test]
fn closed_existential_paths_cover_each_initial_once_before_recomputation() {
    let world = World::new(
        Vault::Secure,
        false,
        &MIXED,
        "hyper Possible using ep over behaviours (v: V::Vault) exists trace b of V \
         { eventually [0, 2] holds(v.h @ b = 1) }",
    );
    let honest = world
        .run_single(ModelCheckLimits::default(), None, &Cancel::new())
        .expect("false claim runs")
        .instances
        .remove(0);
    assert!(matches!(honest.outcome, ExistentialOutcome::Trapped { .. }));
    let binding = honest.instance.clone();
    assert_eq!(
        settle_instance(&world, honest, ModelCheckLimits::default())
            .record
            .label(),
        ResultLabel::Refuted
    );

    let true_world = World::new(
        Vault::Secure,
        false,
        &MIXED,
        "hyper Possible using ep over behaviours (v: V::Vault) exists trace b of V \
         { eventually [0, 2] holds(v.h @ b = v.h @ b) }",
    );
    let witness = true_world
        .run_single(ModelCheckLimits::default(), None, &Cancel::new())
        .expect("true claim runs")
        .instances
        .remove(0);
    let ExistentialOutcome::ClosedWitnessed { paths } = &witness.outcome else {
        panic!("true claim has closed witnesses");
    };
    let paths: Vec<_> = paths.iter().map(copy_path).collect();
    assert_eq!(paths.len(), 2);
    assert_eq!(
        settle_instance(&true_world, witness, ModelCheckLimits::default())
            .record
            .label(),
        ResultLabel::Proved
    );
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
            claim: world
                .extra
                .clause
                .occurrence()
                .expect("authored claim")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let mut malformed = vec![vec![], vec![copy_path(&paths[0])]];
    let mut outside: Vec<_> = paths.iter().map(copy_path).collect();
    outside[1].initial = u32::MAX;
    malformed.push(outside);
    let duplicates = paths
        .iter()
        .map(|path| vec![copy_path(path), copy_path(path)]);
    for paths in duplicates.chain(malformed) {
        let forged = ExistentialInstanceOutcome {
            certificate: None,
            instance: binding.clone(),
            outcome: ExistentialOutcome::ClosedWitnessed { paths },
            sampled: vec![],
            walks_stopped: 0,
            stats: Default::default(),
        };
        let result = fsl_replay::settle_existential(
            &request,
            forged,
            &StateGraphMethod {
                limits: ModelCheckLimits::default(),
                max_depth: None,
                seed: 0,
                state_constraint: false,
            },
            &mut fixture_output_admission(),
            &mut TestRoot::new().exec(),
        );
        match result {
            Err(fsl_replay::ExistentialSettlementRefusal::Product(
                fsl_replay::ProductClosureRefusal::Input("HP-5-witness-initials"),
            )) => {}
            Err(other) => panic!("unexpected witness refusal: {other}"),
            Ok(record) => assert_ne!(
                record.record.label(),
                ResultLabel::Proved,
                "duplicate or malformed witnesses proved a false claim"
            ),
        }
    }
}

#[trace("FR-1051-AC-38")]
#[test]
fn closed_existential_reversed_honest_witnesses_are_refused() {
    let world = World::new(
        Vault::Secure,
        false,
        &MIXED,
        "hyper Possible using ep over behaviours (v: V::Vault) exists trace b of V \
         { eventually [0, 2] holds(v.h @ b = v.h @ b) }",
    );
    let honest = world
        .run_single(ModelCheckLimits::default(), None, &Cancel::new())
        .expect("true claim runs")
        .instances
        .remove(0);
    let binding = honest.instance.clone();
    let ExistentialOutcome::ClosedWitnessed { paths } = &honest.outcome else {
        panic!("true claim has closed witnesses");
    };
    let mut paths: Vec<_> = paths.iter().map(copy_path).collect();
    assert_eq!(paths.len(), 2);
    assert_eq!(
        settle_instance(&world, honest, ModelCheckLimits::default())
            .record
            .label(),
        ResultLabel::Proved
    );
    paths.reverse();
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
            claim: world
                .extra
                .clause
                .occurrence()
                .expect("authored claim")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let result = fsl_replay::settle_existential(
        &request,
        ExistentialInstanceOutcome {
            certificate: None,
            instance: binding,
            outcome: ExistentialOutcome::ClosedWitnessed { paths },
            sampled: vec![],
            walks_stopped: 0,
            stats: Default::default(),
        },
        &StateGraphMethod {
            limits: ModelCheckLimits::default(),
            max_depth: None,
            seed: 0,
            state_constraint: false,
        },
        &mut fixture_output_admission(),
        &mut TestRoot::new().exec(),
    );
    match result {
        Err(fsl_replay::ExistentialSettlementRefusal::Product(
            fsl_replay::ProductClosureRefusal::Input("HP-5-witness-initials"),
        )) => {}
        Err(other) => panic!("unexpected reversed-witness refusal: {other}"),
        Ok(record) => panic!(
            "reversed honest witnesses settled {:?}",
            record.record.value()
        ),
    }
}

/// No path was judged when the subject has no initial state.
#[trace("FR-1051-AC-38")]
#[test]
fn closed_existential_without_initials_has_no_certified_witness() {
    let world = World::new(
        Vault::Secure,
        false,
        &[],
        "hyper Possible using ep over behaviours () exists trace b of V { true }",
    );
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
            claim: world
                .extra
                .clause
                .occurrence()
                .expect("authored claim")
                .clone(),
            position_limit: u64::MAX,
        },
    };
    let result = fsl_replay::settle_existential(
        &request,
        ExistentialInstanceOutcome {
            certificate: None,
            instance: vec![],
            outcome: ExistentialOutcome::ClosedWitnessed { paths: vec![] },
            sampled: vec![],
            walks_stopped: 0,
            stats: Default::default(),
        },
        &StateGraphMethod {
            limits: ModelCheckLimits::default(),
            max_depth: None,
            seed: 0,
            state_constraint: false,
        },
        &mut fixture_output_admission(),
        &mut TestRoot::new().exec(),
    );
    match result {
        Err(fsl_replay::ExistentialSettlementRefusal::Product(
            fsl_replay::ProductClosureRefusal::Input("HP-5-witness-initials"),
        )) => {}
        Err(other) => panic!("unexpected empty-scope refusal: {other}"),
        Ok(record) => assert_ne!(record.record.label(), ResultLabel::Proved),
    }
}

/// A trap outside the admitted scope cannot refute the body `true`.
#[trace("FR-1051-AC-40")]
#[test]
fn closed_existential_traps_are_bound_to_an_admitted_initial() {
    for starts in [&MIXED[..], &[]] {
        let world = World::new(
            Vault::Secure,
            false,
            starts,
            "hyper Possible using ep over behaviours () exists trace b of V { true }",
        );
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
                claim: world
                    .extra
                    .clause
                    .occurrence()
                    .expect("authored claim")
                    .clone(),
                position_limit: u64::MAX,
            },
        };
        for initial in [
            u32::try_from(starts.len()).expect("small fixture"),
            u32::MAX,
        ] {
            let result = fsl_replay::settle_existential(
                &request,
                ExistentialInstanceOutcome {
                    certificate: None,
                    instance: vec![],
                    outcome: ExistentialOutcome::Trapped {
                        stem: ModelPath {
                            initial,
                            steps: vec![],
                        },
                    },
                    sampled: vec![],
                    walks_stopped: 0,
                    stats: Default::default(),
                },
                &StateGraphMethod {
                    limits: ModelCheckLimits::default(),
                    max_depth: None,
                    seed: 0,
                    state_constraint: false,
                },
                &mut fixture_output_admission(),
                &mut TestRoot::new().exec(),
            );
            match result {
                Err(fsl_replay::ExistentialSettlementRefusal::Product(
                    fsl_replay::ProductClosureRefusal::Input("HP-5-trap-initial"),
                )) => {}
                Err(other) => panic!("unexpected trap refusal: {other}"),
                Ok(record) => panic!("forged trap settled {:?}", record.record.value()),
            }
        }
    }
}

/// The clause of one `exists` with the fairness text `fair` over `body`.
fn clause(fair: &str, body: &str) -> String {
    format!(
        "hyper Possible using inf over behaviours (v: V::Vault) \
         exists trace b of V {fair} {{ {body} }}"
    )
}

const SETTLES: &str = "eventually always holds(v.l @ b = 1)";

const KERNEL_REMAINDER: &str = "function remainder using v(x: Integer): Integer pure { 1 mod x }\n";
const KERNEL_QUOTIENT: &str = "function quotient using v(x: Integer): Integer pure { 1 div x }\n";

fn weak() -> &'static str {
    "fair weak V::Vault::reset;"
}

/// The limits with phase 0 off.
fn unsampled() -> ModelCheckLimits {
    ModelCheckLimits {
        witness_samples: 0,
        ..ModelCheckLimits::default()
    }
}

/// The one instance of the run of `world` under `limits`.
fn single(world: &World, limits: ModelCheckLimits) -> ExistentialInstanceOutcome {
    let mut run = world
        .run_single(limits, None, &Cancel::new())
        .expect("the run is not refused");
    assert_eq!(run.instances.len(), 1, "one vault, one instance");
    run.instances.remove(0)
}

fn witnessed(outcome: &ExistentialOutcome) -> &[LassoWitness] {
    match outcome {
        ExistentialOutcome::Witnessed { lassos } => lassos,
        other => panic!("expected Witnessed, got {other:?}"),
    }
}

/// The body's atoms on the states of a lasso, through the world's seam.
struct Letters<'a, 'w> {
    seams: &'a Seams<'w>,
    states: Vec<ModelSimState>,
}

impl TupleLetters for Letters<'_, '_> {
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        _joint: TemporalPosition,
        components: &[ComponentPosition],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        let index = usize::try_from(components[0].position.index()).expect("a small position");
        let state = self
            .states
            .get(index)
            .ok_or(LetterStop::Fault(InternalFault::new("oracle", "position")))?;
        self.seams
            .atom(atom, &instance(), &[state], ctx)
            .map_err(LetterStop::from)
    }
}

/// How the oracle reads the vault's fairness set on the one operation
/// `reset`.
#[derive(Clone, Copy)]
enum Fairness {
    None,
    Weak,
    Strong,
}

impl Fairness {
    fn text(self) -> &'static str {
        match self {
            Self::None => "",
            Self::Weak => "fair weak V::Vault::reset;",
            Self::Strong => "fair strong V::Vault::reset;",
        }
    }
}

fn is_reset(operation: &str) -> bool {
    operation.contains("/Vault/reset\"")
}

/// A state with its state key, which is slow to compute.
struct Node {
    state: ModelSimState,
    key: StateKey,
}

/// The steps out of a state and the states they reach.
type Edges = Rc<Vec<(ModelTransition, Rc<Node>)>>;

/// The expansions of one vault system: each state's successors with their
/// keys, computed once. They do not depend on the clause, so every oracle
/// over the same vault, reset and starts shares them.
struct Expansions<'w> {
    system: ModelSystem<'w>,
    successors: RefCell<HashMap<StateKey, Edges>>,
    /// Whether `reset` is enabled at the state with the state key.
    enables_reset: RefCell<HashMap<StateKey, bool>>,
}

impl<'w> Expansions<'w> {
    fn new(world: &'w World) -> Rc<Self> {
        Rc::new(Self {
            system: ModelSystem::new(
                world.subject().simulation,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("the subject admits"),
            successors: RefCell::new(HashMap::new()),
            enables_reset: RefCell::new(HashMap::new()),
        })
    }

    fn node(&self, state: ModelSimState) -> Rc<Node> {
        let (bytes, _) = self
            .system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("a key");
        let key = fsl_eval::simulation::StateKey::from_canonical_bytes(bytes);
        Rc::new(Node { state, key })
    }

    fn initial(&self, index: usize) -> Rc<Node> {
        self.node(
            self.system
                .try_initial(&mut TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")
                .into_iter()
                .nth(index)
                .expect("a fixture initial state"),
        )
    }

    fn successors(&self, node: &Node) -> Edges {
        if let Some(found) = self.successors.borrow().get(&node.key) {
            return Rc::clone(found);
        }
        let expanded: Vec<_> = self
            .system
            .successors(&node.state, &mut crate::route::TestRoot::new().exec())
            .expect("the vault expands")
            .successors
            .into_iter()
            .map(|(transition, state)| (transition, self.node(state)))
            .collect();
        let expanded = Rc::new(expanded);
        self.successors
            .borrow_mut()
            .insert(node.key.clone(), Rc::clone(&expanded));
        expanded
    }

    fn enables_reset(&self, node: &Node) -> bool {
        if let Some(found) = self.enables_reset.borrow().get(&node.key) {
            return *found;
        }
        let enabled = self
            .successors(node)
            .iter()
            .any(|(transition, _)| is_reset(transition.operation()));
        self.enables_reset
            .borrow_mut()
            .insert(node.key.clone(), enabled);
        enabled
    }
}

/// The vault's own system, which the oracle re-executes lassos through, and
/// the clause evaluator it reads them with.
struct Oracle<'w> {
    world: &'w World,
    /// The world's seams, built once: building them admits the subject.
    seams: Seams<'w>,
    expansions: Rc<Expansions<'w>>,
}

impl<'w> Oracle<'w> {
    fn new(world: &'w World) -> Self {
        Self::sharing(world, Expansions::new(world))
    }

    /// An oracle for `world` that reuses the expansions of another world over
    /// the same vault, reset and starts.
    fn sharing(world: &'w World, expansions: Rc<Expansions<'w>>) -> Self {
        Self {
            world,
            seams: world.seams(),
            expansions,
        }
    }

    /// The states of `lasso` by re-executing its steps: one for the initial
    /// state and one for each step.
    fn replayed(&self, lasso: &ModelLasso) -> Vec<Rc<Node>> {
        let mut nodes = vec![self.expansions.initial(lasso.path.initial as usize)];
        for step in &lasso.path.steps {
            let last = Rc::clone(nodes.last().expect("a state"));
            let next = self
                .expansions
                .successors(&last)
                .iter()
                .find(|(transition, next)| {
                    *transition == step.transition && next.key == step.post_state
                })
                .unwrap_or_else(|| panic!("{step:?} is not a step of the vault"))
                .1
                .clone();
            nodes.push(next);
        }
        nodes
    }

    /// Whether `lasso` is a lasso of the vault whose loop closes, is fair under
    /// `fairness` and satisfies the body: the oracle's reading of a witness.
    fn is_witness(&self, lasso: &ModelLasso, fairness: Fairness) -> bool {
        let nodes = self.replayed(lasso);
        let steps = lasso.path.steps.len();
        let entry = lasso.loop_entry as usize;
        let terminal = entry == steps;
        if terminal {
            let last = nodes.last().expect("a state");
            assert!(
                self.expansions.successors(last).is_empty(),
                "a stutter loop is at a terminal state"
            );
        } else {
            assert!(entry < steps, "a loop has a step");
            assert_eq!(
                nodes[steps].key, nodes[entry].key,
                "the loop closes at its entry"
            );
        }
        self.satisfies(&nodes, &lasso.path.steps, entry, terminal, fairness)
    }

    /// Whether the lasso through `nodes` (one more than `steps`) that
    /// re-enters at `entry` is fair under `fairness` and satisfies the body.
    fn satisfies(
        &self,
        nodes: &[Rc<Node>],
        steps: &[fsl_replay::ModelStep],
        entry: usize,
        terminal: bool,
        fairness: Fairness,
    ) -> bool {
        let (component, positions, loop_nodes, loop_steps) = if terminal {
            (
                ComponentTrace::Terminal {
                    len: (steps.len() + 1) as u64,
                },
                nodes,
                &nodes[nodes.len() - 1..],
                &steps[steps.len()..],
            )
        } else {
            (
                ComponentTrace::Lasso {
                    prefix: entry as u64,
                    loop_len: (steps.len() - entry) as u64,
                },
                &nodes[..steps.len()],
                &nodes[entry..steps.len()],
                &steps[entry..],
            )
        };
        let taken = loop_steps
            .iter()
            .any(|step| is_reset(step.transition.operation()));
        let enabled = |node: &Rc<Node>| self.expansions.enables_reset(node);
        let fair = match fairness {
            Fairness::None => true,
            Fairness::Weak => taken || !loop_nodes.iter().all(enabled),
            Fairness::Strong => taken || !loop_nodes.iter().any(enabled),
        };
        if !fair {
            return false;
        }
        let mut letters = Letters {
            seams: &self.seams,
            states: positions.iter().map(|node| node.state.clone()).collect(),
        };
        let evaluator_clause = &self.world.extra.clause;
        let outcome = evaluate_tuple(
            evaluator_clause,
            &[component],
            &mut letters,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the evaluator reads the lasso");
        matches!(outcome, TemporalOutcome::Holds)
    }

    /// Whether some lasso of at most `depth` steps from initial state
    /// `initial` is a witness: the brute-force search.
    fn exists(&self, initial: usize, fairness: Fairness, depth: usize) -> bool {
        let start = self.expansions.initial(initial);
        // Each prefix: the steps taken and the nodes reached.
        let mut stack = vec![(Vec::new(), vec![start])];
        while let Some((steps, nodes)) = stack.pop() {
            let last = nodes.last().expect("a state");
            let successors = self.expansions.successors(last);
            let mut lassos = Vec::new();
            if successors.is_empty() {
                lassos.push((steps.len(), true));
            }
            for (entry, node) in nodes.iter().enumerate().take(nodes.len() - 1) {
                if node.key == last.key {
                    lassos.push((entry, false));
                }
            }
            for (entry, terminal) in lassos {
                if self.satisfies(&nodes, &steps, entry, terminal, fairness) {
                    return true;
                }
            }
            if steps.len() < depth {
                for (transition, post) in successors.iter() {
                    let mut next_steps: Vec<_> = steps
                        .iter()
                        .map(|step| {
                            step.copy_within(fixture_bounds(), fixture_storage())
                                .expect("the fixture step copies within limits")
                        })
                        .collect();
                    next_steps.push(fsl_replay::ModelStep {
                        transition: transition.clone(),
                        post_state: post.key.clone(),
                        delay: None,
                    });
                    let mut next_nodes = nodes.clone();
                    next_nodes.push(Rc::clone(post));
                    stack.push((next_steps, next_nodes));
                }
            }
        }
        false
    }
}

/// Whether `lasso` is a witness for the world's clause under `fairness`.
fn is_witness(world: &World, lasso: &ModelLasso, fairness: Fairness) -> bool {
    Oracle::new(world).is_witness(lasso, fairness)
}

/// The input of the model step `step`, which must be a `step(i)`.
fn input(step: &fsl_replay::ModelStep) -> i64 {
    input_of(&fsl_eval::hyper::StepLabel::Operation(&step.transition))
        .expect("the step is a `step`")
}

/// The `(h, l)` of each position of the lasso's path.
fn positions(world: &World, lasso: &ModelLasso) -> Vec<(i64, i64)> {
    Oracle::new(world)
        .replayed(lasso)
        .iter()
        .map(|node| (high(&node.state), low(&node.state)))
        .collect()
}

/// The secure vault's lasso for `eventually always holds(v.l @ b = 1)` from
/// initial state `initial` with secret `secret`: the stem `step(1)` and the
/// loop `step(1)`.
fn settles(world: &World, witness: &LassoWitness, initial: usize, secret: i64) {
    let lasso = &witness.lasso;
    assert_eq!(lasso.path.initial as usize, initial);
    assert_eq!(lasso.loop_entry, 1);
    let inputs: Vec<i64> = lasso.path.steps.iter().map(input).collect();
    assert_eq!(inputs, [1, 1]);
    assert_eq!(
        positions(world, lasso),
        [(secret, 0), (secret, 1), (secret, 1)]
    );
    assert!(is_witness(world, lasso, Fairness::None));
}

/// Over the secure vault, `exists trace b of V { eventually
/// always holds(v.l @ b = 1) }` with `witness_samples` 0 is `Witnessed` with
/// one lasso per initial state, in initial-state order, each the stem
/// `step(1)` and the loop `step(1)` that the oracle reads back, source
/// `Explored`; the product exploration completed with no open node.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-1")]
#[test]
fn the_secure_vault_is_witnessed_by_a_step_1_loop_per_initial_state() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let result = single(&world, unsampled());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 2);
    for (initial, witness) in lassos.iter().enumerate() {
        settles(&world, witness, initial, initial as i64);
        assert_eq!(witness.source, WitnessSource::Explored);
    }
    assert_eq!(result.instance, [("v".to_owned(), "v".to_owned())]);
    assert!(result.sampled.is_empty());
    assert_eq!(result.walks_stopped, 0);
    // Per initial state, the automaton of `eventually always p` waits (`q0`)
    // or has committed to `always p` (`q1`), or is dead: `(h, 0)` with `q0`,
    // `(h, 1)` with `q1` and with `q0`, and the dead pair at `(h, 0)` and at
    // `(h, 1)`, which keep reading letters; five, so ten in all.
    assert_eq!(result.stats.product_states, 10);
}

/// With the default `witness_samples`, the same claim is `Witnessed` too, from
/// sampled lassos that name their walk: the seed 0 and a trace index in the
/// initial state's block of 64, and the record's sampled lassos are the
/// outcome's.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-1")]
#[test]
fn sampled_witnesses_name_their_walk_by_seed_and_trace_index() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let result = single(&world, ModelCheckLimits::default());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 2);
    for (initial, witness) in lassos.iter().enumerate() {
        let WitnessSource::Sampled(provenance) = &witness.source else {
            panic!("expected a sampled witness, got {:?}", witness.source);
        };
        assert_eq!(provenance.seed, 0);
        assert!(
            (initial as u64 * 64..initial as u64 * 64 + 64).contains(&provenance.trace),
            "trace {} is not of initial state {initial}",
            provenance.trace
        );
        assert_eq!(provenance.stopped, StopReason::Reached);
        // A sampled walk ends at its first revisit; the oracle reads it back.
        assert!(is_witness(&world, &witness.lasso, Fairness::None));
        assert_eq!(result.sampled[initial].as_ref(), Some(witness));
    }
}

/// FR-169-AC-13 (TC-1198): `settle_existential` independently checks the
/// product-closure certificate and replays each lasso before proving HP-5.
#[trace("TC-1198", "FR-169-AC-13", "FR-126-AC-33")]
#[test]
fn hp5_witnesses_settle_through_the_product_certificate_and_replay() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let limits = unsampled();
    let mut run = world
        .run_single(limits, None, &Cancel::new())
        .expect("the run is not refused");
    assert_eq!(run.instances.len(), 1);
    let instance = run.instances.pop().expect("one instance");
    let sources = match &instance.outcome {
        ExistentialOutcome::Witnessed { lassos } => {
            assert_eq!(lassos.len(), 2);
            assert_eq!(lassos[0].lasso.path.initial, 0);
            assert_eq!(
                positions(&world, &lassos[0].lasso),
                [(0, 0), (0, 1), (0, 1)]
            );
            assert_eq!(lassos[1].lasso.path.initial, 1);
            assert_eq!(
                positions(&world, &lassos[1].lasso),
                [(1, 0), (1, 1), (1, 1)]
            );
            lassos
                .iter()
                .map(|witness| witness.source.clone())
                .collect::<Vec<_>>()
        }
        other => panic!("witnessed: {other:?}"),
    };
    assert_eq!(sources, [WitnessSource::Explored, WitnessSource::Explored]);
    let product_states = instance.stats.product_states;
    let settled = settle_instance(&world, instance, limits);
    assert_eq!(settled.record.label(), ResultLabel::Proved);
    assert_eq!(settled.record.basis(), SettlementBasis::DecisiveWitness);
    let TerminalValue::Proved {
        basis: ProofBasis::Witness {
            sources: actual_sources,
        },
        certification,
    } = settled.record.value()
    else {
        panic!("the replayed witness settles as a proof")
    };
    assert_eq!(actual_sources, &sources);
    assert_eq!(*certification, Certification::Certified);
    assert!(settled.evidence.is_some());

    let seed = FingerprintSeed::from_hex(&"22".repeat(32)).expect("valid seed");
    let fingerprinted = world
        .run_single_fingerprinted(
            limits,
            FingerprintOptions {
                bits: FingerprintBits::Bits64,
                seed,
            },
            None,
        )
        .expect("the fingerprint run is not refused");
    let mut fingerprinted = fingerprinted;
    let fingerprinted_instance = fingerprinted.instances.pop().expect("one instance");
    assert_eq!(fingerprinted_instance.stats.product_states, product_states);
    let fingerprinted_settled = settle_instance(&world, fingerprinted_instance, limits);
    assert_eq!(fingerprinted_settled.record.label(), settled.record.label());
    assert_eq!(fingerprinted_settled.record.basis(), settled.record.basis());
    assert!(matches!(
        (fingerprinted_settled.record.value(), settled.record.value()),
        (
            TerminalValue::Proved {
                basis: ProofBasis::Witness { sources: actual_sources },
                certification: actual_certification,
            },
            TerminalValue::Proved {
                basis: ProofBasis::Witness { sources: expected_sources },
                certification: expected_certification,
            }
        ) if actual_sources == expected_sources && actual_certification == expected_certification
    ));
    assert!(fingerprinted_settled.evidence.is_some());

    let mut missing_successor = world
        .run_single(limits, None, &Cancel::new())
        .expect("the mutation source run is not refused")
        .instances
        .pop()
        .expect("one instance");
    let certificate = missing_successor.certificate.as_mut().expect("certificate");
    let ProductClosure::Product(members) = &mut certificate.closure else {
        panic!("an HP-5 product closure");
    };
    members.pop().expect("remove one closure member");
    let rejected = settle_instance(&world, missing_successor, limits);
    assert_eq!(rejected.record.label(), ResultLabel::Inconclusive);
    assert!(matches!(
        rejected.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: fsl_replay::CertificateRule::SuccessorMissing,
            at,
        })
            if matches!(at.as_locus(), fsl_replay::CertificateLocus::HyperProductState(_))
    ));
    assert!(rejected.evidence.is_none());

    let mut budget = limits;
    budget.limits.max_states = 1;
    let stopped = settle_instance(
        &world,
        world
            .run_single(budget, None, &Cancel::new())
            .expect("the budget run is not refused")
            .instances
            .pop()
            .expect("one instance"),
        budget,
    );
    assert_eq!(stopped.record.basis(), SettlementBasis::Unavailable);
    assert!(matches!(
        stopped.record.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
    ));

    let mut loop_removed = world
        .run_single(limits, None, &Cancel::new())
        .expect("the loop mutation source run is not refused")
        .instances
        .pop()
        .expect("one instance");
    let ExistentialOutcome::Witnessed { lassos } = &mut loop_removed.outcome else {
        unreachable!("the engine outcome was witnessed")
    };
    lassos[0].lasso.path.steps.pop().expect("one loop step");
    let refused = settle_instance(&world, loop_removed, limits);
    assert!(matches!(
        refused.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
    ));

    let trap_world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "eventually holds(v.l @ b != v.l @ b)"),
    );
    let trap_run = trap_world
        .run_single(limits, None, &Cancel::new())
        .expect("the trap run is not refused");
    let trapped = settle_instance(
        &trap_world,
        trap_run.instances.into_iter().next().expect("one instance"),
        limits,
    );
    assert!(matches!(trapped.record.value(), TerminalValue::Refuted));
    assert_eq!(trapped.record.basis(), SettlementBasis::ClosedScope);
    assert!(trapped.evidence.is_some());
}

/// The request's seed names phase 0's walks: another seed draws other walks,
/// and the run is a function of the seed.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-1")]
#[test]
fn the_seed_names_the_walks_and_the_run_is_reproducible() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let run = |seed| {
        world
            .run_single(ModelCheckLimits::default(), seed, &Cancel::new())
            .expect("the run is not refused")
    };
    assert_eq!(run(None).seed, 0);
    assert_eq!(run(Some(7)).seed, 7);
    let trace_of = |run: &fsl_analyze::model_check::SingleExistentialRun| {
        witnessed(&run.instances[0].outcome)
            .iter()
            .map(|witness| match &witness.source {
                WitnessSource::Sampled(provenance) => (provenance.seed, provenance.trace),
                WitnessSource::Explored => panic!("expected a sampled witness"),
                WitnessSource::Unrolled { .. } => panic!("expected a sampled witness"),
            })
            .collect::<Vec<_>>()
    };
    let repeated = run(Some(7));
    let repeated_again = run(Some(7));
    assert_eq!(repeated.seed, repeated_again.seed);
    assert_eq!(trace_of(&repeated), trace_of(&repeated_again));
    assert!(trace_of(&run(Some(7))).iter().all(|(seed, _)| *seed == 7));
    assert_ne!(
        trace_of(&run(Some(7))),
        trace_of(&run(Some(8))),
        "the seeds draw different walks"
    );
}

/// The claim `exists trace b of V { eventually holds(v.l @ b != v.l @ b) }`, which
/// the output's type never allows, is `Trapped` at initial state 0 with an
/// empty stem: each initial state's part of the product is closed and holds no
/// fair accepting cycle, and the first in subject order is named.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-2")]
#[test]
fn an_unreachable_output_traps_the_first_initial_state() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "eventually holds(v.l @ b != v.l @ b)"),
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let result = single(&world, limits);
        assert!(
            matches!(result.outcome, ExistentialOutcome::Trapped { stem: ModelPath { initial: 0, steps } } if steps.is_empty())
        );
    }
}

/// FR-126-AC-33: an HP-5 clean no-witness search is inconclusive under
/// fingerprint identity and reports its collision-bound inputs.
#[trace("TC-3244", "FR-126-AC-33")]
#[test]
fn a_clean_fingerprinted_hp5_no_witness_run_is_inconclusive() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "eventually holds(v.l @ b != v.l @ b)"),
    );
    let seed = FingerprintSeed::from_hex(&"22".repeat(32)).expect("valid seed");
    let mut result = world
        .run_single_fingerprinted(
            unsampled(),
            FingerprintOptions {
                bits: FingerprintBits::Bits64,
                seed,
            },
            None,
        )
        .expect("the fingerprint run completes");
    let instance = result.instances.pop().expect("one object binding");
    let ExistentialOutcome::FingerprintComplete {
        fingerprint_bits,
        fingerprint_seed,
        fingerprint_key_inputs,
    } = &instance.outcome
    else {
        panic!(
            "expected a complete fingerprint run: {:?}",
            instance.outcome
        )
    };
    assert_eq!(*fingerprint_bits, 64);
    assert_eq!(*fingerprint_seed, [0x22; 32]);
    assert!(*fingerprint_key_inputs > 0);
    let expected_key_inputs = *fingerprint_key_inputs;
    let settled = settle_instance(&world, instance, unsampled());
    assert_eq!(settled.record.label(), ResultLabel::Inconclusive);
    assert_eq!(settled.record.basis(), SettlementBasis::Unsettled);
    assert!(
        matches!(settled.record.value(), TerminalValue::Inconclusive(InconclusiveCause::FingerprintCollisionBound { fingerprint_bits: 64, fingerprint_seed, fingerprint_key_inputs }) if *fingerprint_seed == [0x22; 32] && *fingerprint_key_inputs == expected_key_inputs)
    );
    assert!(settled.evidence.is_none());
}

/// The trap names the first initial state in subject order whose part is
/// closed with no fair accepting cycle, not the first initial state: a start
/// at `l = 1` has `always holds(v.l @ b = 0)` false at its position 0, and
/// the start before it settles.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-2")]
#[test]
fn the_trap_is_the_first_initial_state_with_no_witness() {
    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0), (0, 1)],
        &clause("", "always holds(v.l @ b = 0)"),
    );
    let result = single(&world, unsampled());
    assert!(
        matches!(result.outcome, ExistentialOutcome::Trapped { stem: ModelPath { initial: 1, steps } } if steps.is_empty())
    );
    // The same start order with the claim true of both: both settle.
    let both = World::new(
        Vault::Secure,
        false,
        &[(0, 0), (1, 0)],
        &clause("", "always holds(v.l @ b = 0)"),
    );
    let result = single(&both, unsampled());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 2);
    for witness in lassos {
        assert_eq!(witness.lasso.loop_entry, 0);
        assert_eq!(witness.lasso.path.steps.len(), 1);
        assert_eq!(input(&witness.lasso.path.steps[0]), 0);
    }
}

/// Over the secure vault with `reset`, the claim under
/// `fair weak V::Vault::reset;` is `Trapped` at initial state 0, since a loop
/// of `step(1)` leaves `reset` enabled and untaken, and a loop that takes
/// `reset` has `l = 0`; the same clause with no fairness set is `Witnessed`.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-3")]
#[test]
fn a_fairness_set_on_the_existential_variable_changes_the_verdict() {
    let fair = World::new(Vault::Secure, true, &STARTS, &clause(weak(), SETTLES));
    assert!(
        matches!(single(&fair, unsampled()).outcome, ExistentialOutcome::Trapped { stem: ModelPath { initial: 0, steps } } if steps.is_empty())
    );
    // Sampling finds the unfair loop `step(1)` and rejects it.
    let sampled = single(&fair, ModelCheckLimits::default());
    assert_eq!(sampled.sampled, vec![None, None]);
    assert!(matches!(
        sampled.outcome,
        ExistentialOutcome::Trapped { .. }
    ));
    let free = World::new(Vault::Secure, true, &STARTS, &clause("", SETTLES));
    let result = single(&free, unsampled());
    for (initial, witness) in witnessed(&result.outcome).iter().enumerate() {
        assert_eq!(witness.lasso.path.initial as usize, initial);
        assert!(is_witness(&free, &witness.lasso, Fairness::None));
    }
}

/// A loop that takes the fair operation is fair: with `reset` the claim
/// `eventually always holds(v.l @ b = 0)` holds under `fair weak reset` by the
/// loop `reset`, and a fairness set on an operation the loop does not need
/// does not hide a witness.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-3")]
#[test]
fn a_loop_that_takes_the_fair_operation_is_a_witness() {
    let world = World::new(
        Vault::Secure,
        true,
        &STARTS,
        &clause(weak(), "eventually always holds(v.l @ b = 0)"),
    );
    let result = single(&world, unsampled());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 2);
    for witness in lassos {
        assert!(is_witness(&world, &witness.lasso, Fairness::Weak));
    }
}

/// The claim of the first test with `max_depth` 1 and `witness_samples` 0
/// is `NoDecision`: the run completed through depth 0 and the states at the
/// horizon are open with cause `MaxDepth`, which the possible family's map
/// settles `BoundReached{depth: 1}`.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-4")]
#[test]
fn a_horizon_of_one_leaves_the_states_at_depth_one_open() {
    let mut world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    world.extra.max_depth = Some(1);
    let result = single(&world, unsampled());
    assert!(
        matches!(result.outcome, ExistentialOutcome::NoDecision { end: RunEnd::Completed, open } if open == [OpenCause::MaxDepth].into())
    );
    // The horizon is a method parameter: it counts no limit.
    assert_eq!(result.stats.depth, 1);
    // Depth 2 reaches the loop `step(1)` of the stem `step(1)` at depth 1.
    world.extra.max_depth = Some(2);
    let result = single(&world, unsampled());
    assert_eq!(
        witnessed_or_unchecked(&result.outcome).len(),
        2,
        "{:?}",
        result.outcome
    );
}

fn witnessed_or_unchecked(outcome: &ExistentialOutcome) -> &[LassoWitness] {
    match outcome {
        ExistentialOutcome::WitnessedUnchecked { lassos, .. } => lassos,
        other => panic!("expected WitnessedUnchecked, got {other:?}"),
    }
}

/// Over the secure vault, `eventually always holds(1 mod (1 - v.l @
/// b) = 0 and v.l @ b = 0)`, whose division has no value at `l = 1`, is
/// `Undefined` at the first product state with `l = 1`, in both runs: the
/// path is the one step `step(1)` from initial state 0, `where` names position
/// 1, the atom and the division's cause. With sampling on, phase 0 found a
/// witness lasso per initial state looping `step(0)` at `(h, 0)`, which does
/// not settle the item.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-615", "FR-181-AC-5")]
#[test]
fn an_undefined_letter_refutes_although_every_initial_state_has_a_witness() {
    let body = "eventually always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", body),
        KERNEL_REMAINDER,
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let result = single(&world, limits);
        let ExistentialOutcome::Undefined { stem, undefined } = &result.outcome else {
            panic!("expected Undefined, got {:?}", result.outcome);
        };
        assert_eq!(stem.initial, 0);
        assert_eq!(stem.steps.len(), 1);
        assert_eq!(input(&stem.steps[0]), 1);
        assert_eq!(undefined.site.position, 1);
        assert_eq!(undefined.site.state_key, stem.steps[0].post_state);
        assert_eq!(undefined.site.transition, None);
        let fsl_replay::UndefinedLocus::Atom(atom) = undefined.site.locus else {
            panic!("expected an atom, got {:?}", undefined.site.locus);
        };
        assert_eq!(
            world.atom_text(atom),
            "holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)"
        );
        assert_eq!(
            undefined.cause,
            UndefinedCause::Kernel(Undefined::DivisionByZero)
        );
    }
    let sampled = single(&world, ModelCheckLimits::default());
    assert_eq!(sampled.sampled.len(), 2);
    for (initial, witness) in sampled.sampled.iter().enumerate() {
        let witness = witness.as_ref().expect("phase 0 found a witness");
        let lasso = &witness.lasso;
        assert_eq!(lasso.path.initial as usize, initial);
        assert_eq!(lasso.loop_entry, 0);
        assert_eq!(lasso.path.steps.len(), 1);
        assert_eq!(input(&lasso.path.steps[0]), 0);
        assert_eq!(positions(&world, lasso), [(initial as i64, 0); 2]);
        assert!(matches!(witness.source, WitnessSource::Sampled(_)));
    }
}

/// An undefined letter at an initial position ends the instance at path length
/// 0 although the start's part is also closed with no fair accepting cycle:
/// the letter is read before the automaton steps, so it comes first.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-615", "FR-181-AC-5")]
#[test]
fn an_undefined_letter_at_a_trapped_start_is_undefined_not_trapped() {
    let body = "always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &[(0, 0), (0, 1)],
        &clause("", body),
        KERNEL_REMAINDER,
    );
    let result = single(&world, unsampled());
    let ExistentialOutcome::Undefined { stem, undefined } = &result.outcome else {
        panic!("expected Undefined, got {:?}", result.outcome);
    };
    assert_eq!(stem.initial, 1);
    assert!(stem.steps.is_empty());
    assert_eq!(undefined.site.position, 0);
}

/// A trap comes before an undefined letter later in canonical breadth-first
/// order: `holds(l = 1)` is false at the starts, so no fair accepting cycle
/// is left, and the division is undefined only after `step(1)`.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-615", "FR-181-AC-5")]
#[test]
fn a_trap_comes_before_a_later_undefined_letter() {
    let body = "holds(v.l @ b = 1) and always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", body),
        KERNEL_REMAINDER,
    );
    let result = single(&world, unsampled());
    assert!(
        matches!(result.outcome, ExistentialOutcome::Trapped { stem: ModelPath { initial: 0, steps } } if steps.is_empty())
    );
}

/// The claim of the first test with the default
/// `witness_samples` is `Witnessed` only from a product exploration that
/// completed with no open node; the same run under `max_depth` 2 has open
/// states at the horizon and is not.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-615", "FR-181-AC-5")]
#[test]
fn a_witnessed_outcome_needs_a_completed_run_with_no_open_node() {
    let mut world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let result = single(&world, ModelCheckLimits::default());
    assert!(matches!(
        result.outcome,
        ExistentialOutcome::Witnessed { .. }
    ));
    world.extra.max_depth = Some(2);
    let result = single(&world, ModelCheckLimits::default());
    let ExistentialOutcome::WitnessedUnchecked { lassos, end, open } = &result.outcome else {
        panic!("expected WitnessedUnchecked, got {:?}", result.outcome);
    };
    assert_eq!(lassos.len(), 2);
    assert!(matches!(end, RunEnd::Completed));
    assert_eq!(*open, [OpenCause::MaxDepth].into());
}

fn assert_shared_limit(end: &RunEnd, expected: ModelCheckLimit, value: u64) {
    let RunEnd::StoppedShared { stop } = end else {
        panic!("expected the shared run stop, got {end:?}");
    };
    let stop = stop.as_ref().as_ref();
    assert_eq!(stop.setting, Some(expected.setting()));
    assert_eq!(stop.bound, Some(value));
}

/// The claim of the first test with the default `witness_samples` and
/// `max_states` 2 gets a sampled witness lasso per initial state, the
/// exploration stops at `max_states`, and the instance is `WitnessedUnchecked`
/// with the run's end and open causes; with `witness_samples` 0 the same run
/// is `NoDecision` with the same end.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-616", "FR-181-AC-6")]
#[test]
fn a_stopped_exploration_with_sampled_witnesses_is_witnessed_unchecked() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2;
    let result = single(&world, limits);
    let ExistentialOutcome::WitnessedUnchecked { lassos, end, open } = &result.outcome else {
        panic!("expected WitnessedUnchecked, got {:?}", result.outcome);
    };
    assert_shared_limit(end, ModelCheckLimit::MaxStates, 2);
    assert_eq!(*open, [OpenCause::NotExpanded].into());
    assert_eq!(lassos.len(), 2);
    for (initial, witness) in lassos.iter().enumerate() {
        assert!(matches!(witness.source, WitnessSource::Sampled(_)));
        assert!(is_witness(&world, &witness.lasso, Fairness::None));
        assert_eq!(witness.lasso.path.initial as usize, initial);
    }
    assert_eq!(result.stats.product_states, 2);

    let mut limits = unsampled();
    limits.limits.max_states = 2;
    let result = single(&world, limits);
    let ExistentialOutcome::NoDecision { end, open } = &result.outcome else {
        panic!("expected NoDecision, got {:?}", result.outcome);
    };
    assert_shared_limit(end, ModelCheckLimit::MaxStates, 2);
    assert_eq!(*open, [OpenCause::NotExpanded].into());
}

/// A part the run did not finish is not a trap: `max_transitions` 1 stops the
/// exploration inside initial state 0's part, and the second initial state's
/// part is never discovered, so neither is closed.
#[trace("TC-606")]
#[test]
fn an_unfinished_part_is_not_a_trap() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "eventually holds(v.l @ b != v.l @ b)"),
    );
    for (states, transitions) in [(2, usize::MAX), (usize::MAX, 1), (1, usize::MAX)] {
        let mut limits = unsampled();
        limits.limits.max_states = states;
        limits.limits.max_transitions = transitions;
        let result = single(&world, limits);
        let ExistentialOutcome::NoDecision { end, .. } = &result.outcome else {
            panic!(
                "{states} states, {transitions} transitions: {:?}",
                result.outcome
            );
        };
        if transitions == 1 {
            assert_shared_limit(end, ModelCheckLimit::MaxTransitions, 1);
        } else {
            assert_shared_limit(end, ModelCheckLimit::MaxStates, states as u64);
        }
    }
}

/// A cycle through a state the run only partly expanded is not counted: what
/// the state enables is not known, so a weak constraint cannot be shown
/// disabled there. With `fair weak V::Vault::step;` the loop `reset` at `(0, 0)`
/// is unfair, since `step` is enabled and untaken; `max_transitions` 1 stops the
/// expansion of `(0, 0)` after its `reset` edge, which a cycle that ignored the
/// missing enabledness would take for fair. The run with no limit finds the
/// fair loop `step(0)`.
#[trace("TC-606")]
#[test]
fn a_cycle_through_a_partly_expanded_state_is_not_a_witness() {
    let world = World::new(
        Vault::Secure,
        true,
        &[(0, 0)],
        &clause("fair weak V::Vault::step;", "always holds(v.l @ b = 0)"),
    );
    let mut limits = unsampled();
    limits.limits.max_transitions = 1;
    let result = single(&world, limits);
    let ExistentialOutcome::NoDecision { end, open } = &result.outcome else {
        panic!("expected NoDecision, got {:?}", result.outcome);
    };
    assert_shared_limit(end, ModelCheckLimit::MaxTransitions, 1);
    assert_eq!(*open, [OpenCause::NotExpanded].into());
    let result = single(&world, unsampled());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 1);
    assert_eq!(lassos[0].lasso.path.steps.len(), 1);
    assert_eq!(input(&lassos[0].lasso.path.steps[0]), 0);
}

/// The run's `max_states` is shared by its instances: two vaults in one start
/// are two instances, each with a product of its own, and the budget the first
/// uses is not the second's.
#[trace("TC-606", "FR-181-AC-7")]
#[test]
fn instances_share_the_runs_limits() {
    let objects = [("v", (0, 0)), ("w", (0, 1))];
    let world = World::with_vaults(
        Vault::Secure,
        &objects,
        &clause("", "always holds(v.l @ b = 0)"),
    );
    let run = world
        .run_single(unsampled(), None, &Cancel::new())
        .expect("not refused");
    // `v` starts at `l = 0` and stays there; `w` starts at `l = 1`.
    let keys: Vec<_> = run
        .instances
        .iter()
        .map(|instance| instance.instance.clone())
        .collect();
    assert_eq!(
        keys,
        [
            vec![("v".to_owned(), "v".to_owned())],
            vec![("v".to_owned(), "w".to_owned())]
        ]
    );
    assert!(matches!(
        &run.instances[0].outcome,
        ExistentialOutcome::Witnessed { .. }
    ));
    assert!(
        matches!(&run.instances[1].outcome, ExistentialOutcome::Trapped { stem: ModelPath { initial: 0, steps } } if steps.is_empty())
    );
    // The budget the first instance's product spends is not the second's.
    let used = run.instances[0].stats.product_states;
    assert!(used >= 1);
    let mut limits = unsampled();
    limits.limits.max_states = usize::try_from(used).expect("small");
    let tight = world
        .run_single(limits, None, &Cancel::new())
        .expect("not refused");
    assert!(matches!(
        tight.instances[0].outcome,
        ExistentialOutcome::Witnessed { .. }
    ));
    let ExistentialOutcome::NoDecision { end, .. } = &tight.instances[1].outcome else {
        panic!("expected NoDecision, got {:?}", tight.instances[1].outcome);
    };
    assert_shared_limit(end, ModelCheckLimit::MaxStates, used);
}

/// A start with no vault gives the clause no instance. A subject with no
/// initial state admits no key either, so it has no instance to decide, and its
/// item settles `NoInitialState` (FR-181, FR-125 "Instancing").
#[trace("TC-606", "FR-181-AC-7")]
#[test]
fn no_instance_and_no_initial_state_decide_nothing() {
    let none = World::with_vaults(Vault::Secure, &[], &clause("", SETTLES));
    let run = none
        .run_single(unsampled(), None, &Cancel::new())
        .expect("not refused");
    assert!(run.instances.is_empty());
    let empty = World::new(Vault::Secure, false, &[], &clause("", SETTLES));
    let run = empty
        .run_single(ModelCheckLimits::default(), None, &Cancel::new())
        .expect("not refused");
    assert!(run.instances.is_empty());
}

/// The clause must be HP-5: a universal clause is refused, naming its form.
#[trace("TC-606")]
#[test]
fn a_clause_that_is_not_single_existential_is_refused() {
    let world = World::new(Vault::Secure, false, &STARTS, &non_interference(""));
    let refusal = world
        .run_single(unsampled(), None, &Cancel::new())
        .expect_err("a universal clause is refused");
    assert!(
        matches!(
            refusal,
            ModelCheckRefusal::Hyper(HyperRefusal::NotSingleExistential {
                form: Some(HyperForm::Universal)
            })
        ),
        "{refusal:?}"
    );
}

/// The leaky `step`, with a precondition that has no value in the state
/// `(0, 1)`.
const GUARDED: Vault = Vault::Custom(
    "pre Guard using v on V::Vault::step { quotient(1 - self.l + self.h) >= 0 }\n\
     post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n",
);

/// A contract conjunction with no value at a reachable state refutes the
/// instance as an undefined evaluation (ADR-018 UE-6): `(0, 1)` is reached
/// by `step(1)` from `(0, 0)`, where `1 div (1 - 1 + 0)` has no value, so the
/// item is `Undefined` there although the stutter loop at `(0, 1)` would
/// satisfy the claim. The stem is the one step, `where` names position 1,
/// the guard's clause and the transition it guards.
#[trace("TC-616", "FR-181-AC-15")]
#[test]
fn a_contract_with_no_value_refutes_its_state() {
    let world = World::new_with_kernel_function(
        GUARDED,
        false,
        &[(0, 0)],
        &clause("", "eventually holds(v.l @ b = 1)"),
        KERNEL_QUOTIENT,
    );
    let result = single(&world, unsampled());
    let ExistentialOutcome::Undefined { stem, undefined } = &result.outcome else {
        panic!("expected Undefined, got {:?}", result.outcome);
    };
    assert_eq!(stem.initial, 0);
    assert_eq!(stem.steps.len(), 1);
    assert_eq!(input(&stem.steps[0]), 1);
    assert_eq!(undefined.site.position, 1);
    assert_eq!(undefined.site.state_key, stem.steps[0].post_state);
    assert_eq!(
        undefined.site.locus,
        fsl_replay::UndefinedLocus::Contract("Guard".to_owned())
    );
    assert_eq!(
        undefined
            .site
            .transition
            .as_ref()
            .map(|guarded| guarded.operation().contains("Vault/step")),
        Some(true)
    );
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// ADR-018 UE-6: an initial state whose guard has no value ends the instance
/// at path length 0 with `where` at position 0.
#[trace("TC-616", "FR-181-AC-15")]
#[test]
fn ue6_an_undefined_guard_refutes_the_hyper_instance_as_undefined() {
    let world = World::new_with_kernel_function(
        GUARDED,
        false,
        &[(0, 1)],
        &clause("", "eventually holds(v.l @ b = 1)"),
        KERNEL_QUOTIENT,
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let result = single(&world, limits);
        let ExistentialOutcome::Undefined { stem, undefined } = &result.outcome else {
            panic!("expected Undefined, got {:?}", result.outcome);
        };
        assert_eq!(stem.initial, 0);
        assert!(stem.steps.is_empty());
        assert_eq!(undefined.site.position, 0);
        assert_eq!(
            undefined.site.locus,
            fsl_replay::UndefinedLocus::Contract("Guard".to_owned())
        );
    }
}

/// The run's limits and cancellation stop it: a witness-sample count whose
/// trace indices overflow stops before the first walk naming
/// `witness_samples`, a cancelled run is stopped as `Cancelled`, and
/// `max_automaton_states` 1 stops the exploration naming that limit.
#[trace("TC-616", "FR-181-AC-16")]
#[test]
fn the_limits_and_cancellation_stop_the_run() {
    fn limit(end: &RunEnd, expected: ModelCheckLimit, value: u64) {
        assert_shared_limit(end, expected, value);
    }

    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let limits = ModelCheckLimits {
        witness_samples: u64::MAX,
        ..ModelCheckLimits::default()
    };
    let result = single(&world, limits);
    let ExistentialOutcome::NoDecision { end, open } = &result.outcome else {
        panic!("expected NoDecision, got {:?}", result.outcome);
    };
    limit(end, ModelCheckLimit::WitnessSamples, u64::MAX);
    assert!(open.is_empty());

    let mut limits = unsampled();
    limits.max_automaton_states = 1;
    let result = single(&world, limits);
    let ExistentialOutcome::NoDecision { end, .. } = &result.outcome else {
        panic!("expected NoDecision, got {:?}", result.outcome);
    };
    limit(end, ModelCheckLimit::MaxAutomatonStates, 1);

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let run = world
        .run_single(unsampled(), None, fixture.bounds().cancel())
        .expect("not refused");
    assert!(run.instances.is_empty());
    let Some(RunEnd::StoppedShared { stop }) = &run.run_end else {
        panic!("expected a run-level shared cancellation, got {run:?}");
    };
    assert_eq!(
        stop.as_ref().as_ref().cause,
        fsl_foundation::stop_record::StopCause::Cancelled
    );
}

/// The walks `max_walk_steps` stopped are counted (FR-166): with one step per
/// walk, a walk that does not step back onto its state ends at the ceiling,
/// and each initial state draws walks until one revisits, so the count is the
/// walks before each success: the trace index less the initial state's base.
#[trace("TC-616")]
#[test]
fn walks_the_step_ceiling_stopped_are_counted() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "always holds(v.l @ b = 0)"),
    );
    let limits = ModelCheckLimits {
        max_walk_steps: 1,
        ..ModelCheckLimits::default()
    };
    let result = single(&world, limits);
    let mut expected = 0;
    for (initial, witness) in result.sampled.iter().enumerate() {
        let witness = witness.as_ref().expect("a walk steps back onto its state");
        let WitnessSource::Sampled(provenance) = &witness.source else {
            panic!("expected a sampled witness");
        };
        assert_eq!(witness.lasso.loop_entry, 0);
        assert_eq!(witness.lasso.path.steps.len(), 1);
        expected += provenance.trace - initial as u64 * 64;
    }
    assert_eq!(result.walks_stopped, expected);
}

/// A terminal state is a lasso whose loop is the stutter step (ADR-018 SM-4):
/// `step` is enabled only while `l = 0`, so `step(1)` ends in a terminal state
/// and the witness is the path to it with the loop
/// entry at its end. A walk reaching the terminal state revisits nothing, so
/// it is explored.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-1")]
#[test]
fn a_terminal_state_is_a_stutter_lasso() {
    let world = World::new(Vault::Terminal, false, &STARTS, &clause("", SETTLES));
    let result = single(&world, ModelCheckLimits::default());
    let lassos = witnessed(&result.outcome);
    assert_eq!(lassos.len(), 2);
    for (initial, witness) in lassos.iter().enumerate() {
        assert_eq!(witness.source, WitnessSource::Explored);
        let lasso = &witness.lasso;
        assert_eq!(lasso.path.initial as usize, initial);
        assert_eq!(lasso.loop_entry, 1);
        assert_eq!(lasso.path.steps.len(), 1);
        assert_eq!(input(&lasso.path.steps[0]), 1);
        assert_eq!(
            positions(&world, lasso),
            [(initial as i64, 0), (initial as i64, 1)]
        );
        assert!(is_witness(&world, lasso, Fairness::None));
    }
    assert_eq!(result.sampled, vec![None, None]);
    // A walk that ends at the terminal state is not stopped by the ceiling.
    assert_eq!(result.walks_stopped, 0);
}

/// The brute-force oracle: over the secure, leaky and terminal vaults, with and
/// without `reset`, under no, weak and strong fairness on `reset`, for bodies
/// of each temporal shape, the engine finds a witness for an initial state
/// exactly when some lasso of at most three steps is a witness, and every
/// lasso it returns is one the oracle reads back. Where an initial state has
/// none, the trap names the first such, in subject order.
///
/// Engine half of the criterion: the outcome shape. The settlement half is the `settlement_ac_*` tests below (QSL-964).
#[trace("TC-606", "FR-181-AC-1", "FR-181-AC-2", "FR-181-AC-3")]
#[test]
fn the_engine_agrees_with_a_brute_force_search_of_lassos() {
    let bodies = [
        "eventually always holds(v.l @ b = 1)",
        "eventually always holds(v.l @ b = 0)",
        "always holds(v.l @ b = 0)",
        "eventually holds(v.l @ b = 1)",
        "always eventually holds(v.l @ b = 1)",
        "holds(v.l @ b = 0) and eventually always holds(v.l @ b = 1)",
        "holds(v.l @ b = 1) or always holds(v.l @ b = 0)",
        "holds(v.l @ b = 1) or eventually holds(v.l @ b = 0)",
        "(not holds(v.l @ b = 1)) or ((holds(v.l @ b = 1) until holds(v.l @ b = 1)) \
         or (holds(v.l @ b = 1) or holds(v.l @ b = 1)))",
    ];
    let mut witnesses = 0;
    let mut traps = 0;
    for vault in [Vault::Secure, Vault::Leaky, Vault::Terminal] {
        for reset in [false, true] {
            let fairness: &[Fairness] = if reset {
                &[Fairness::None, Fairness::Weak, Fairness::Strong]
            } else {
                &[Fairness::None]
            };
            for starts in [&STARTS, &MIXED] {
                // The vault's expansions do not depend on the clause or its
                // fairness: expand each state once for all of them.
                let base = World::new(vault, reset, starts, &clause("", bodies[0]));
                let expansions = Expansions::new(&base);
                for fairness in fairness.iter().copied() {
                    for body in bodies {
                        let world =
                            World::new(vault, reset, starts, &clause(fairness.text(), body));
                        let oracle = Oracle::sharing(&world, Rc::clone(&expansions));
                        let expected: Vec<bool> = (0..starts.len())
                            .map(|initial| oracle.exists(initial, fairness, 3))
                            .collect();
                        for limits in [unsampled(), ModelCheckLimits::default()] {
                            let result = single(&world, limits);
                            let context = format!(
                                "{} reset {reset} {starts:?} {body}: {expected:?} {:?}",
                                fairness.text(),
                                result.outcome
                            );
                            match &result.outcome {
                                ExistentialOutcome::Witnessed { lassos } => {
                                    assert!(expected.iter().all(|found| *found), "{context}");
                                    assert_eq!(lassos.len(), starts.len(), "{context}");
                                    for (initial, witness) in lassos.iter().enumerate() {
                                        assert_eq!(
                                            witness.lasso.path.initial as usize, initial,
                                            "{context}"
                                        );
                                        assert!(
                                            oracle.is_witness(&witness.lasso, fairness),
                                            "{context}"
                                        );
                                    }
                                    witnesses += 1;
                                }
                                ExistentialOutcome::Trapped { stem } => {
                                    let first = expected.iter().position(|found| !found);
                                    assert_eq!(first, Some(stem.initial as usize), "{context}");
                                    assert!(stem.steps.is_empty(), "{context}");
                                    traps += 1;
                                }
                                other => panic!("{context}: undecided {other:?}"),
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(
        witnesses > 40 && traps > 40,
        "{witnesses} witnessed, {traps} trapped"
    );
}

/// The leaky-free `step` whose precondition has no value at `(h, l) = (0, 1)`,
/// with a `reset` that keeps `l` at 1, so `(0, 1)` has a model loop whose
/// state also enables a `step` the contracts cannot decide.
const GUARDED_RESET: Vault = Vault::Custom(
    "pre Guard using v on V::Vault::step { quotient(1 - self.l + self.h) >= 0 }\n\
     post Step using v on V::Vault::step { self.l = i }\n\
     post Reset using v on V::Vault::reset { self.l = 1 }\n",
);

/// A loop through a state whose guard has no value is no witness, and the
/// state refutes the instance (ADR-018 UE-6): whether `step` is enabled at
/// `(0, 1)` is undefined, so the `reset` loop there under `fair weak step`
/// settles `Undefined` at position 0 in the explored product and in the
/// sampled run alike, and phase 0 keeps no candidate through the state.
#[trace("TC-606", "FR-181-AC-15")]
#[test]
fn a_loop_through_an_undefined_state_is_refuted_not_witnessed() {
    let world = World::new_with_kernel_function(
        GUARDED_RESET,
        true,
        &[(0, 1)],
        &clause("fair weak V::Vault::step;", "always holds(v.l @ b = 1)"),
        KERNEL_QUOTIENT,
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let result = single(&world, limits);
        let ExistentialOutcome::Undefined { stem, undefined } = &result.outcome else {
            panic!("expected Undefined, got {:?}", result.outcome);
        };
        assert!(stem.steps.is_empty());
        assert_eq!(undefined.site.position, 0);
        assert_eq!(
            undefined.site.locus,
            fsl_replay::UndefinedLocus::Contract("Guard".to_owned())
        );
        assert!(result.sampled.iter().all(Option::is_none));
    }
}

/// A run that stops before it has a product graph, here `max_automaton_states`
/// 0, still returns the sampled witnesses it has: `WitnessedUnchecked`, with
/// the stop and no open node.
#[trace("TC-616")]
#[test]
fn a_run_with_no_graph_keeps_its_sampled_witnesses() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let limits = ModelCheckLimits {
        max_automaton_states: 0,
        ..ModelCheckLimits::default()
    };
    let result = single(&world, limits);
    let ExistentialOutcome::WitnessedUnchecked { lassos, end, open } = &result.outcome else {
        panic!("expected WitnessedUnchecked, got {:?}", result.outcome);
    };
    assert_shared_limit(end, ModelCheckLimit::MaxAutomatonStates, 0);
    assert!(open.is_empty(), "{:?}", result.outcome);
    assert_eq!(lassos.len(), 2);
    for witness in lassos {
        assert!(matches!(witness.source, WitnessSource::Sampled(_)));
    }
}

/// The canonical lasso of FR-126 (CX-5), asserted where it matters. A part
/// with two fair accepting components, `eventually always l = 1` and
/// `eventually always l = 0`, gets the lasso of the one discovered first; and
/// a loop of two vault states, which must visit both `l = 0` and `l = 1`,
/// re-enters at the first state of its component.
#[trace("TC-606")]
#[test]
fn the_explored_lasso_is_the_canonical_one() {
    let two = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        &clause(
            "",
            "(eventually always holds(v.l @ b = 1)) or (eventually always holds(v.l @ b = 0))",
        ),
    );
    let result = single(&two, unsampled());
    let lassos = witnessed(&result.outcome);
    let lasso = &lassos[0].lasso;
    let repeated = single(&two, unsampled());
    assert_eq!(lassos[0].lasso, witnessed(&repeated.outcome)[0].lasso);
    assert_eq!(
        (
            lasso.loop_entry,
            lasso.path.steps.iter().map(input).collect::<Vec<_>>()
        ),
        (0, vec![0]),
        "{lasso:?}"
    );

    let both = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        &clause(
            "",
            "(always eventually holds(v.l @ b = 1)) and (always eventually holds(v.l @ b = 0))",
        ),
    );
    let result = single(&both, unsampled());
    let lassos = witnessed(&result.outcome);
    let lasso = &lassos[0].lasso;
    let repeated = single(&both, unsampled());
    assert_eq!(lassos[0].lasso, witnessed(&repeated.outcome)[0].lasso);
    assert_eq!(
        (
            lasso.loop_entry,
            lasso.path.steps.iter().map(input).collect::<Vec<_>>()
        ),
        (0, vec![1, 0]),
        "{lasso:?}"
    );
    assert!(is_witness(&both, lasso, Fairness::None));
}

/// Phase 0 with several instances: each walk is drawn once and tested against
/// every instance that has no witness yet, so each instance keeps its own first
/// sampled witness (or none) and its own stopped count. The first instance
/// (`w`, starting at `l = 1`) never has a witness, so every walk is tested
/// against the later ones.
#[trace("TC-606", "FR-181-AC-7")]
#[test]
fn sampling_gives_each_instance_its_own_first_witness() {
    let objects = [("v", (0, 0)), ("w", (0, 1)), ("x", (1, 0))];
    let world = World::with_vaults(Vault::Secure, &objects, &clause("", SETTLES));
    let run = world
        .run_single(ModelCheckLimits::default(), None, &Cancel::new())
        .expect("not refused");
    assert_eq!(run.instances.len(), 3);
    // The first walk (trace 0) is a witness for `w`, which starts at `l = 1`;
    // `x` and `v` need a walk that steps to `l = 1`, the third and the fourth.
    let traces: Vec<_> = run
        .instances
        .iter()
        .map(|instance| {
            let witness = instance.sampled[0].as_ref().expect("a sampled witness");
            let WitnessSource::Sampled(provenance) = &witness.source else {
                panic!("expected a sampled witness");
            };
            (instance.instance[0].1.clone(), provenance.trace)
        })
        .collect();
    assert_eq!(
        traces,
        [
            ("v".to_owned(), 3),
            ("w".to_owned(), 0),
            ("x".to_owned(), 2)
        ]
    );
    for instance in &run.instances {
        assert_eq!(instance.walks_stopped, 0);
    }
}

/// FR-181-AC-5's `Undefined` outcome settles `refuted`,
/// `decisive-counterexample`, for the cause the division found.
#[trace("TC-615", "FR-181-AC-5")]
#[trace("TC-3219", "FR-181-AC-5")]
#[test]
fn an_undefined_hp5_finding_settles_refuted() {
    let body = "eventually always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", body),
        KERNEL_REMAINDER,
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let result = single(&world, limits);
        assert!(matches!(
            result.outcome,
            ExistentialOutcome::Undefined { .. }
        ));
        let record = settle_instance(&world, result, limits).record;
        assert_eq!(record.label(), ResultLabel::Refuted);
        assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
        assert!(matches!(record.value(), TerminalValue::Refuted));
    }
}

/// FR-181-AC-12: a clause with two object parameters is checked once per
/// instance pair, and settlement takes each pair, under both profiles. The
/// first vault starts with `l = 0` and the second with `l = 1`, so the outputs
/// agree only where a vault is paired with itself.
#[trace("TC-3219", "FR-181-AC-12")]
#[test]
fn a_two_parameter_clause_settles_each_instance_pair() {
    let objects = [("v", (0, 0)), ("w", (0, 1))];
    for (profile, body) in [
        ("inf", "always holds(x.l @ b = y.l @ b)"),
        ("ep", "always [0, 0] holds(x.l @ b = y.l @ b)"),
    ] {
        let declaration = format!(
            "hyper Possible using {profile} over behaviours (x: V::Vault, y: V::Vault) \
             exists trace b of V {{ {body} }}"
        );
        let world = World::with_vaults(Vault::Secure, &objects, &declaration);
        let run = world
            .run_single(unsampled(), None, &Cancel::new())
            .expect("not refused");
        let settled: Vec<_> = run
            .instances
            .into_iter()
            .map(|instance| {
                let keys: Vec<_> = instance.instance.iter().map(|(_, k)| k.clone()).collect();
                let record = settle_instance(&world, instance, unsampled()).record;
                (keys.join(","), record.label())
            })
            .collect();
        assert_eq!(
            settled,
            [
                ("v,v".to_owned(), ResultLabel::Proved),
                ("v,w".to_owned(), ResultLabel::Refuted),
                ("w,v".to_owned(), ResultLabel::Refuted),
                ("w,w".to_owned(), ResultLabel::Proved),
            ],
            "{profile}"
        );
        // An outcome that binds one parameter, or both out of order, is not
        // an instance of the clause.
        let pair = ["v".to_owned(), "w".to_owned()];
        for instance in [
            vec![("x".to_owned(), pair[0].clone())],
            vec![
                ("y".to_owned(), pair[1].clone()),
                ("x".to_owned(), pair[0].clone()),
            ],
        ] {
            let mut outcome = world
                .run_single(unsampled(), None, &Cancel::new())
                .expect("not refused")
                .instances
                .into_iter()
                .nth(1)
                .expect("second binding");
            outcome.instance = instance.clone();
            let binding = outcome.instance.as_ptr();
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
                    claim: world
                        .extra
                        .clause
                        .occurrence()
                        .expect("authored claim occurrence")
                        .clone(),
                    position_limit: u64::MAX,
                },
            };
            let method = StateGraphMethod {
                limits: unsampled(),
                max_depth: None,
                seed: 0,
                state_constraint: false,
            };
            let Err(refusal) = fsl_replay::settle_existential(
                &request,
                outcome,
                &method,
                &mut fixture_output_admission(),
                &mut TestRoot::new().exec(),
            ) else {
                panic!("accepted the malformed binding {instance:?}");
            };
            assert!(refusal.to_string().ends_with(": HP-5-instance"));
            let fsl_replay::ExistentialSettlementRefusal::InvalidInstance { instance: rejected } =
                refusal
            else {
                panic!("expected the rejected instance, got {refusal}");
            };
            assert_eq!(rejected.instance, instance);
            assert_eq!(rejected.instance.as_ptr(), binding);
        }
    }
}

/// The record of the trapped instance of `world` under `limits`.
fn settled_trap(world: &World, limits: ModelCheckLimits) -> (ResultLabel, SettlementBasis) {
    let result = single(world, limits);
    assert!(
        matches!(&result.outcome, ExistentialOutcome::Trapped { .. }),
        "{:?}",
        result.outcome
    );
    let record = settle_instance(world, result, limits).record;
    (record.label(), record.basis())
}

/// FR-181-AC-13: a product state the body automaton has no run from, whose
/// expansion a limit cut, leaves its part closed on both sides.
#[trace("TC-3219", "FR-181-AC-13")]
#[test]
fn a_trap_with_an_unexpanded_rejected_state_replays() {
    let refuted = (ResultLabel::Refuted, SettlementBasis::ClosedScope);
    // The body is false at the start `l = 0`, and `max_states` 1 cuts the
    // start's expansion.
    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        &clause("", "holds(v.l @ b = 1)"),
    );
    let mut limits = unsampled();
    limits.limits.max_states = 1;
    assert_eq!(settled_trap(&world, limits), refuted);
    // The same start's two `step`s with `max_transitions` 1.
    let mut limits = unsampled();
    limits.limits.max_transitions = 1;
    assert_eq!(settled_trap(&world, limits), refuted);
}

/// FR-181-AC-13: a state whose `step` precondition has no value is not read
/// as disabled, so no trap rests on it: the engine does not return `Trapped`,
/// and a `Trapped` outcome for it does not replay.
#[trace("TC-3219", "FR-181-AC-13")]
#[test]
fn a_state_with_an_undefined_guard_is_not_a_trap() {
    let world = World::new_with_kernel_function(
        GUARDED,
        false,
        &[(0, 1)],
        &clause("", "holds(v.l @ b = 0)"),
        KERNEL_QUOTIENT,
    );
    let mut cut = unsampled();
    cut.limits.max_states = 1;
    for limits in [unsampled(), cut] {
        let mut result = single(&world, limits);
        assert!(
            !matches!(&result.outcome, ExistentialOutcome::Trapped { .. }),
            "{:?}",
            result.outcome
        );
        result.outcome = ExistentialOutcome::Trapped {
            stem: ModelPath {
                initial: 0,
                steps: Vec::new(),
            },
        };
        let record = settle_instance(&world, result, unsampled()).record;
        assert_eq!(
            record.label(),
            ResultLabel::Inconclusive,
            "{:?}",
            record.value()
        );
    }
}

/// FR-181-AC-13: a trap that ranks before an undefined letter of its part
/// replays, from a start the body rejects and from one it does not.
#[trace("TC-3219", "FR-181-AC-13")]
#[test]
fn a_trap_before_a_later_undefined_letter_replays() {
    let body = "holds(v.l @ b = 1) and always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &[(0, 0)],
        &clause("", body),
        KERNEL_REMAINDER,
    );
    assert_eq!(
        settled_trap(&world, unsampled()),
        (ResultLabel::Refuted, SettlementBasis::ClosedScope)
    );
}

/// FR-181-AC-13: the product reads a no-run state's contract conjunctions when
/// it creates the state, so asking whether its part is closed expands nothing:
/// the answer is there on an initial state and on a successor that no
/// expansion has visited.
#[trace("TC-3219", "FR-181-AC-13")]
#[test]
fn a_no_run_state_carries_its_contract_reading() {
    let guarded = |start, body: &str| {
        World::new_with_kernel_function(
            GUARDED,
            false,
            &[start],
            &clause("", body),
            KERNEL_QUOTIENT,
        )
    };
    let secure = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        &clause("", "holds(v.l @ b = 1)"),
    );
    // `(h, l) = (0, 1)`: the body `l = 0` is false there and the guard
    // `1 div 0` has no value.
    assert_eq!(
        initial_readings(&guarded((0, 1), "holds(v.l @ b = 0)")),
        [(true, true)]
    );
    // The body `l = 1` is false at `(0, 0)`; the secure `step` has no guard.
    assert_eq!(initial_readings(&secure), [(true, false)]);
    // The body `l = 1` is true at `(0, 1)`: the state has a run.
    assert_eq!(
        initial_readings(&guarded((0, 1), "holds(v.l @ b = 1)")),
        [(false, false)]
    );
    // From `(0, 0)`, `step(0)` keeps `l = 0` and `step(1)` gives `l = 1`,
    // where `always l = 0` has no run and the guard has no value.
    let world = guarded((0, 0), "always holds(v.l @ b = 0)");
    with_product(&world, |product, exec| {
        let initial = product
            .try_initial(exec)
            .expect("the fixture initial domain constructs");
        let expansion = product
            .successors(&initial[0], exec)
            .expect("the start expands");
        let mut read: Vec<_> = expansion
            .successors
            .iter()
            .map(|(_, state)| (low(&state.components[0]), state.has_unknown_successors()))
            .collect();
        read.sort_unstable();
        assert_eq!(read, [(0, false), (1, true)]);
    });
}

/// For each initial product state of `world`'s clause, whether the body
/// automaton has no run from it and whether its successors are unknown.
fn initial_readings(world: &World) -> Vec<(bool, bool)> {
    with_product(world, |product, exec| {
        product
            .try_initial(exec)
            .expect("the fixture initial domain constructs")
            .into_iter()
            .map(|state| {
                (
                    state.property == Property::Dead,
                    state.has_unknown_successors(),
                )
            })
            .collect()
    })
}

/// `read` of the product of `world`'s clause body, its initial states read and
/// none expanded.
fn with_product<T>(
    world: &World,
    read: impl FnOnce(&HyperProduct<'_, '_>, &mut EvalContext<'_>) -> T,
) -> T {
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let seams = world.seams();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let instance = instance();
    let evaluator_clause = &world.extra.clause;
    let mut product = HyperProduct::new(
        HyperInputs {
            systems: vec![&system],
            instance: &instance,
            body: evaluator_clause.formula(),
            profile: evaluator_clause.profile(),
            sense: BodySense::Itself,
            letters: &seams,
            matcher: None,
            max_automaton_states: u64::MAX,
            copy_swap: None,
            key_generators: Vec::new(),
            constraint: None,
        },
        &exec,
    )
    .expect("the body translates");
    product.start(&mut exec).expect("the initial states read");
    read(&product, &mut exec)
}

// ---------------------------------------------------------------------------
// FR-181-AC-1 to AC-6, settlement half (QSL-964): each test runs the engine,
// then `settle_existential`, which checks the FR-163 product-closure
// certificate before `proved` and replays the lasso or the product trap.
// ---------------------------------------------------------------------------

fn lasso_evidence_len(settled: &fsl_replay::ExistentialRecord) -> usize {
    match &settled.evidence {
        Some(fsl_replay::GraphEvidence::Witness { paths, .. }) => paths.len(),
        other => panic!("expected witness evidence, got {other:?}"),
    }
}

/// AC-1: witness_samples 0 settles `proved`, `decisive-witness`, from explored
/// lassos whose replay reproduced; the default samples settle `proved` too and
/// the record names each witness's source.
#[trace("TC-606", "FR-181-AC-1")]
#[test]
fn settlement_ac_1_witnessed_settles_proved_decisive_witness() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let limits = unsampled();
    let run = single(&world, limits);
    let settled = settle_instance(&world, run, limits);
    assert_eq!(settled.record.label(), ResultLabel::Proved);
    assert_eq!(settled.record.basis(), SettlementBasis::DecisiveWitness);
    assert!(
        matches!(settled.record.value(), TerminalValue::Proved { basis: ProofBasis::Witness { sources }, certification: Certification::Certified } if sources == &[WitnessSource::Explored, WitnessSource::Explored])
    );
    assert_eq!(lasso_evidence_len(&settled), 2);

    let limits = ModelCheckLimits::default();
    let run = single(&world, limits);
    let sources: Vec<_> = witnessed(&run.outcome)
        .iter()
        .map(|witness| witness.source.clone())
        .collect();
    assert!(sources
        .iter()
        .all(|source| matches!(source, WitnessSource::Sampled(_))));
    let settled = settle_instance(&world, run, limits);
    assert_eq!(settled.record.label(), ResultLabel::Proved);
    assert!(
        matches!(settled.record.value(), TerminalValue::Proved { basis: ProofBasis::Witness { sources: actual }, certification: Certification::Certified } if actual == &sources)
    );
    assert_eq!(lasso_evidence_len(&settled), 2);
}

/// AC-2: the trap replays through the product and settles `refuted`,
/// `closed-scope`.
#[trace("TC-606", "FR-181-AC-2")]
#[test]
fn settlement_ac_2_trapped_settles_refuted_closed_scope() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", "eventually holds(v.l @ b != v.l @ b)"),
    );
    let limits = unsampled();
    let run = single(&world, limits);
    assert!(matches!(run.outcome, ExistentialOutcome::Trapped { .. }));
    let settled = settle_instance(&world, run, limits);
    assert_eq!(settled.record.label(), ResultLabel::Refuted);
    assert_eq!(settled.record.basis(), SettlementBasis::ClosedScope);
    assert!(matches!(settled.record.value(), TerminalValue::Refuted));
    assert!(matches!(
        settled.evidence,
        Some(fsl_replay::GraphEvidence::Trap {
            closure: fsl_replay::TrapClosure::Product,
            ..
        })
    ));
}

/// AC-3: under `fair weak reset` the claim settles `refuted`, `closed-scope`;
/// with no fairness set it settles `proved`.
#[trace("TC-606", "FR-181-AC-3")]
#[test]
fn settlement_ac_3_fairness_changes_refuted_to_proved() {
    let limits = unsampled();
    let fair = World::new(Vault::Secure, true, &STARTS, &clause(weak(), SETTLES));
    let settled = settle_instance(&fair, single(&fair, limits), limits);
    assert_eq!(settled.record.label(), ResultLabel::Refuted);
    assert_eq!(settled.record.basis(), SettlementBasis::ClosedScope);
    assert!(settled.evidence.is_some());

    let free = World::new(Vault::Secure, true, &STARTS, &clause("", SETTLES));
    let settled = settle_instance(&free, single(&free, limits), limits);
    assert_eq!(settled.record.label(), ResultLabel::Proved);
    assert_eq!(settled.record.basis(), SettlementBasis::DecisiveWitness);
}

/// AC-4: `max_depth` 1 settles `inconclusive`, `BoundReached{depth: 1}`, and
/// a witness whose loop's last step is removed is refused by replay.
#[trace("TC-606", "FR-181-AC-4")]
#[test]
fn settlement_ac_4_horizon_is_bound_reached_and_open_loop_is_refused() {
    let limits = unsampled();
    let mut world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    world.extra.max_depth = Some(1);
    let run = single(&world, limits);
    assert!(matches!(run.outcome, ExistentialOutcome::NoDecision { .. }));
    let settled = settle_at_depth(&world, run, limits, Some(1));
    assert_eq!(settled.record.label(), ResultLabel::Inconclusive);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 1 })
    ));
    assert!(settled.evidence.is_none());

    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let mut run = single(&world, limits);
    let ExistentialOutcome::Witnessed { lassos } = &mut run.outcome else {
        panic!("witnessed")
    };
    lassos[0].lasso.path.steps.pop().expect("the loop's step");
    // The cause (as `LoopOpen { entry: 1, steps: 1 }`): with
    // the loop's one step removed the lasso is a terminal stutter, but its
    // state still enables a transition.
    let shortened = &lassos[0].lasso;
    let steps = shortened.path.steps.len();
    assert_eq!((shortened.loop_entry as usize, steps), (1, 1));
    let oracle = Oracle::new(&world);
    let nodes = oracle.replayed(shortened);
    let last = nodes.last().expect("a state");
    assert!(
        !oracle.expansions.successors(last).is_empty(),
        "the stutter state is not terminal, so the loop is open"
    );
    let settled = settle_instance(&world, run, limits);
    assert_eq!(settled.record.label(), ResultLabel::Inconclusive);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::InvalidRuntimeInput))
    ));
    assert!(settled.evidence.is_none());
}

/// AC-5: an undefined letter settles `refuted`, `decisive-counterexample`,
/// naming the undefined evaluation; a witnessed claim settles `proved` only
/// from a completed product with no open node.
#[trace("TC-615", "FR-181-AC-5")]
#[test]
fn settlement_ac_5_undefined_refutes_and_proved_needs_a_complete_product() {
    let body = "eventually always holds(remainder(1 - v.l @ b) = 0 and v.l @ b = 0)";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &clause("", body),
        KERNEL_REMAINDER,
    );
    for limits in [unsampled(), ModelCheckLimits::default()] {
        let run = single(&world, limits);
        let settled = settle_instance(&world, run, limits);
        assert_eq!(
            settled.record.label(),
            ResultLabel::Refuted,
            "{:?}",
            settled.record
        );
        assert_eq!(
            settled.record.basis(),
            SettlementBasis::DecisiveCounterexample
        );
        let undefined = settled
            .record
            .undefined()
            .expect("the undefined evaluation");
        assert_eq!(
            undefined.cause,
            UndefinedCause::Kernel(Undefined::DivisionByZero)
        );
        assert!(matches!(
            settled.evidence,
            Some(fsl_replay::GraphEvidence::Undefined { .. })
        ));
    }

    // Proved only after a complete product: the horizon leaves open nodes, so
    // the sampled witnesses are unchecked and the item is not proved.
    let mut world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let limits = ModelCheckLimits::default();
    let run = single(&world, limits);
    assert_eq!(
        settle_instance(&world, run, limits).record.label(),
        ResultLabel::Proved
    );
    world.extra.max_depth = Some(2);
    let run = single(&world, limits);
    let settled = settle_at_depth(&world, run, limits, Some(2));
    assert_ne!(settled.record.label(), ResultLabel::Proved);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::WellDefinednessUnchecked { .. })
    ));
}

/// AC-6: a stopped exploration with sampled witnesses settles `inconclusive`,
/// `WellDefinednessUnchecked`; with `witness_samples` 0 it settles
/// `incomplete`, `LimitReached` naming `max_states`.
#[trace("TC-616", "FR-181-AC-6")]
#[test]
fn settlement_ac_6_stopped_run_is_unchecked_or_incomplete() {
    let world = World::new(Vault::Secure, false, &STARTS, &clause("", SETTLES));
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2;
    let run = single(&world, limits);
    let settled = settle_instance(&world, run, limits);
    assert_eq!(settled.record.label(), ResultLabel::Inconclusive);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::WellDefinednessUnchecked { .. })
    ));

    let mut limits = unsampled();
    limits.limits.max_states = 2;
    let run = single(&world, limits);
    let settled = settle_instance(&world, run, limits);
    assert!(matches!(
        settled.record.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
    ));
}
