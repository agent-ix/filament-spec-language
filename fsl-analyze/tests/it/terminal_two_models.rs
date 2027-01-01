// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-411, FR-940, FR-124: a unit that selects two models, each with its own
//! `terminal` declaration, classifies terminal states and replays an
//! undefined `terminal when` as one declaration on the source route and on
//! the package route, which agree.

use crate::route::TestRoot;
use filament_exact::Cancel;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze_items, deadlock_model_item, AnalyzeLimits, DeadlineSupply, Engines,
    PackageDeadlockSubject, PackageStateGraphSubject, RunInput, SourceProvision, SubjectBinding,
    TemporalItem,
};
use fsl_analyze::model_check::{check_state_graph, StateGraphItem, StateGraphRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput,
    PopulationUniverse, TerminalClass,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::RequestIndex;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_replay::ModelCheckLimits;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_route::request::ItemKind;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;

use crate::hyper_world::{
    declarations, document, key, other_document, other_key, snapshot, unit_text_with_functions,
    Vault,
};
use crate::model_settle_support::{handoff_package, Handoff};

/// Each vault steps once to `l = i` while `l = 0`, so it is terminal at `l = 1`.
const CONTRACTS: &str = "pre Fresh using v on V::Vault::step { self.l = 0 }\n\
     post Step using v on V::Vault::step { self.l = i }\n\
     pre FreshN using v on N::Vault::step { self.l = 0 }\n\
     post StepN using v on N::Vault::step { self.l = i }\n";

/// `q` divides 6 by its argument, so it is undefined at zero (Kernel).
const FUNCTIONS: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n\
     function b using v(x: Integer): Int[0, 3] pure { x + 3 }\n";

/// The declaration on `test/vault` (alias `V`) that is undefined at the
/// terminal state `l = 1`.
const UNDEFINED_WHEN: &str = "terminal Done using v on V when { q(1 - self.l) = 0 };\n";
/// The declaration on `test/vault-other` (alias `N`).
const OTHER_ANY: &str = "terminal Halt using v on N any;\n";
/// The declaration on `test/vault` that intends every terminal state.
const ANY: &str = "terminal Halt using v on V any;\n";
/// The declaration on `test/vault-other` that never intends a state.
const OTHER_FALSE: &str = "terminal Stop using v on N when { false };\n";
/// The declaration on `test/vault-other` that is undefined at `l = 1`.
const OTHER_UNDEFINED_WHEN: &str = "terminal Done using v on N when { q(1 - self.l) = 0 };\n";

const ONE_IDENTITY_CONTRACTS: &str = "pre Fresh using v on M::Vault::step { self.l = 0 }\n\
     post Step using v on M::Vault::step { self.l = i }\n";
const ONE_IDENTITY_DISABLED_STEP: &str = "pre Disabled using v on M::Vault::step { false }\n";

/// A two-model unit, its package and its initial snapshot: each vault at
/// `(h, l) = (0, 0)`; a `step` sets `l`, and a vault is terminal once `l` is 1.
struct Two {
    text: String,
    source: SourceProvision,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: DocumentProvision,
    initial: Vec<DocumentRef>,
    /// Whether the subject's universes also cover `test/vault-other`.
    reads_other: bool,
}

fn two_models(terminals: &str) -> Two {
    let first = document(false, false);
    let second = other_document(&first);
    let documents: [&[u8]; 2] = [&first, &second];
    let text = unit_text_with_functions(
        Some(&second),
        Vault::Custom(CONTRACTS),
        false,
        FUNCTIONS,
        terminals,
    );
    let graph = declarations(&documents, &text)
        .check(
            CheckMode::Kernel,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    let source = SourceProvision::single(graph.source(), text.as_bytes());
    let mut snapshots = DocumentProvision::new();
    let start = snapshot(
        &mut snapshots,
        "s0",
        &[("v", (0, 0))],
        None,
        Some(&[("v", (0, 0))]),
    );
    Two {
        text,
        source,
        package: CheckedPackage::link(graph),
        packages: fsl_model_intake::package_input(
            documents.iter().copied(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap(),
        snapshots,
        initial: vec![start],
        reads_other: true,
    }
}

impl Two {
    /// The same unit read by a subject whose universes cover `test/vault`
    /// alone.
    fn reading_vault_only(mut self) -> Self {
        self.reads_other = false;
        self.snapshots = DocumentProvision::new();
        let start = snapshot(&mut self.snapshots, "s0", &[("v", (0, 0))], None, None);
        self.initial = vec![start];
        self
    }

    fn universes(&self) -> Vec<PopulationUniverse> {
        let other = self.reads_other.then(|| other_key("vaults"));
        std::iter::once(key("vaults"))
            .chain(other)
            .map(|population| PopulationUniverse {
                population,
                keys: vec!["v".to_owned()],
            })
            .collect()
    }

    fn binding(&self) -> SubjectBinding<'_> {
        SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.initial.clone(),
            universes: self.universes(),
        }
    }

    fn simulation<'a>(
        &'a self,
        input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    ) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input,
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.initial.clone(),
            universes: self.universes(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: EmitLimits::fixture(),
            },
        }
    }
}

/// One selected vault identity under two aliases, used by FR-124-AC-11.
struct OneIdentity {
    text: String,
    source: SourceProvision,
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    snapshots: DocumentProvision,
    initial: Vec<DocumentRef>,
    vault_keys: Vec<String>,
}

fn one_identity(terminals: &str) -> OneIdentity {
    one_identity_with(terminals, ONE_IDENTITY_CONTRACTS, &[("v", (0, 0))], "")
}

fn one_identity_with(
    terminals: &str,
    contracts: &'static str,
    vaults: &[(&str, (i64, i64))],
    bounds: &str,
) -> OneIdentity {
    let document = document(false, false);
    let text = unit_text_with_functions(
        None,
        Vault::Custom(contracts),
        false,
        FUNCTIONS,
        &format!("{bounds}{terminals}"),
    )
    .replace(
        "model V = \"test/vault\";",
        "model M = \"test/vault\";\nmodel N = \"test/vault\";",
    );
    let documents: [&[u8]; 1] = [&document];
    let graph = declarations(&documents, &text)
        .check(
            CheckMode::Kernel,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{text}: the unit checks: {refusals:?}"));
    let source = SourceProvision::single(graph.source(), text.as_bytes());
    let mut snapshots = DocumentProvision::new();
    let start = snapshot(&mut snapshots, "one-identity-start", vaults, None, None);
    OneIdentity {
        text,
        source,
        package: CheckedPackage::link(graph),
        packages: fsl_model_intake::package_input(
            documents.iter().copied(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap(),
        snapshots,
        initial: vec![start],
        vault_keys: vaults.iter().map(|(key, _)| (*key).to_owned()).collect(),
    }
}

impl OneIdentity {
    fn binding(&self) -> SubjectBinding<'_> {
        SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: key("vaults"),
                keys: self.vault_keys.clone(),
            }],
        }
    }

    fn simulation<'a>(
        &'a self,
        input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    ) -> ModelSimulationRequest<'a> {
        ModelSimulationRequest {
            input,
            packages: &self.packages,
            snapshots: &self.snapshots,
            initial: self.initial.clone(),
            universes: vec![PopulationUniverse {
                population: key("vaults"),
                keys: self.vault_keys.clone(),
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: EmitLimits::fixture(),
            },
        }
    }
}

fn handoff(world: &Two) -> Handoff {
    handoff_package(&world.package, &world.packages)
}

/// The class of every state `system` reaches, breadth first.
fn classes(system: &ModelSystem<'_>) -> Vec<(Vec<u8>, TerminalClass)> {
    let mut queue: std::collections::VecDeque<_> = system
        .try_initial(&mut TestRoot::new().exec())
        .unwrap_or_else(|stop| std::panic::panic_any(stop))
        .into_iter()
        .collect();
    let mut seen: Vec<Vec<u8>> = Vec::new();
    let mut classes = Vec::new();
    while let Some(state) = queue.pop_front() {
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .0;
        if seen.contains(&key) {
            continue;
        }
        seen.push(key.clone());
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        let class = system
            .terminal_class(
                &state,
                !expansion.successors.is_empty(),
                &mut TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        classes.push((key, class));
        queue.extend(expansion.successors.into_iter().map(|(_, next)| next));
    }
    classes
}

/// Check one state-graph claim through the strict package route. The subject
/// rebuilds its claim from the admitted package, preserving the exact
/// declaration occurrence instead of combining package tables with a source
/// graph claim.
fn package_state_graph_value(
    world: &Two,
    handoff: &Handoff,
    claim: &str,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> (
    fsl_replay::TerminalValue,
    fsl_analyze::model_check::StateGraphRun,
    fsl_replay::StateGraphRecord,
) {
    let selections = world.package.checked().model_selections();
    assert_eq!(selections.len(), 2, "two selected model identities");
    assert_ne!(selections[0].identity, selections[1].identity);
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        &world.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the strict package read reconstructs model and claim inputs");
    let checked = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|checked| checked.name() == claim)
        .expect("source claim is checked");
    let occurrence = checked.occurrence().expect("claim occurrence");
    let package_claim = input
        .state_graph_claim(
            occurrence,
            CheckingLimits::default().nodes(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("package claim reconstructs from the checked occurrence");
    assert_eq!(package_claim.occurrence(), checked.occurrence());
    assert_eq!(input.input().model_selections.len(), 2);
    assert_ne!(
        input.input().model_selections[0].identity,
        input.input().model_selections[1].identity
    );
    let package_run = check_state_graph(
        StateGraphRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: ModelSubject {
                simulation: world.simulation(input.input()),
                proof_bounds: Vec::new(),
            },
            temporal_clock_selections: Vec::new(),
            items: vec![StateGraphItem::new(&package_claim)],
            reductions: Default::default(),
            deadlock_freedom: false,
            max_depth: None,
            limits: ModelCheckLimits {
                witness_samples: 0,
                ..ModelCheckLimits::default()
            },
            workers: 1,
            seed: None,
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .unwrap_or_else(|error| panic!("direct package state-graph check failed: {error:?}"));
    let item = PackageStateGraphSubject::new(
        &input,
        &handoff.bytes,
        handoff.supply(),
        world.binding(),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        occurrence,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route rebuilds this claim")
    .configured(TemporalItem {
        witness_samples: Some(0),
        ..TemporalItem::default()
    })
    .item(RequestIndex::new(0));
    let analysis_root = TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines admit"),
        vec![item],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        output_owner,
    )
    .expect("the package analysis completes")
    .into_iter()
    .next()
    .expect("one package-route record");
    let state_graph_record = record
        .state_graph
        .expect("the package analysis retains its state-graph record")
        .record;
    let value = match record.settlement {
        fsl_analyze::analyze::AnalysisSettlement::Terminal(terminal) => terminal.into_value(),
        other => panic!("the package claim has a terminal outcome: {other:?}"),
    };
    (value, package_run, state_graph_record)
}

fn reset_start(world: &mut Two, vault_l: i64, other_l: i64) {
    world.snapshots = DocumentProvision::new();
    world.initial = vec![snapshot(
        &mut world.snapshots,
        "state-graph-terminal-start",
        &[("v", (0, vault_l))],
        None,
        Some(&[("v", (0, other_l))]),
    )];
}

/// FR-391's source oracle over the exact same checked occurrence that the
/// strict package route rebuilds.
fn source_state_graph_run(
    world: &Two,
    claim_name: &str,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> fsl_analyze::model_check::StateGraphRun {
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == claim_name)
        .expect("source claim is checked");
    let request = StateGraphRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject: ModelSubject {
            simulation: world.simulation(ModelCheckInput::source(&world.package)),
            proof_bounds: Vec::new(),
        },
        temporal_clock_selections: Vec::new(),
        items: vec![StateGraphItem::new(claim)],
        reductions: Default::default(),
        deadlock_freedom: false,
        max_depth: None,
        limits: ModelCheckLimits {
            witness_samples: 0,
            ..ModelCheckLimits::default()
        },
        workers: 1,
        seed: None,
        retained: None,
    };
    check_state_graph(request, &mut TestRoot::new().exec()).expect("the source state graph runs")
}

/// The one unknown terminal is discovered by the fixture's one transition;
/// it is the only open node, at depth one, reached from the sole initial node.
fn assert_terminal_node_is_the_only_open_successor(
    world: &Two,
    run: &fsl_analyze::model_check::StateGraphRun,
) {
    let system = ModelSystem::new(
        world.simulation(ModelCheckInput::source(&world.package)),
        &mut TestRoot::new().exec(),
    )
    .expect("the source model system admits");
    let unknown_terminal = classes(&system)
        .into_iter()
        .filter(|(_, class)| matches!(class, TerminalClass::Undecided { .. }))
        .collect::<Vec<_>>();
    assert_eq!(unknown_terminal.len(), 1, "one unknown terminal state");
    assert_eq!(run.graph.initial().len(), 1);
    assert_eq!(run.graph.initial()[0].index(), 0);
    assert_eq!(run.graph.open.len(), 1);
    assert_eq!(run.graph.edges.len(), 2);
    let (open_node, cause) = run.graph.open.first_key_value().expect("one open node");
    assert_eq!(*cause, fsl_replay::OpenCause::UndecidedSuccessor);
    assert_eq!(run.graph.nodes[open_node.index()].depth, 1);
    assert_eq!(
        run.graph.nodes[open_node.index()]
            .key
            .as_ref()
            .expect("exact mode retains full state keys")
            .as_bytes(),
        unknown_terminal[0].0.as_slice(),
        "the open node is the terminal state whose predicate refuses"
    );
    assert!(run
        .graph
        .edges
        .iter()
        .any(|edge| { edge.source.index() == 0 && edge.target == *open_node }));
}

/// FSpec FR-391-AC-13/15/16/17: source hand outcomes and strict package-read
/// outcomes agree for each terminal class, with two distinct selected model
/// identities and package claims rebuilt from their exact occurrences.
#[trace(
    "FSpec-FR-391-AC-13",
    "FSpec-FR-391-AC-15",
    "FSpec-FR-391-AC-16",
    "FSpec-FR-391-AC-17",
    "FR-940-AC-49",
    "FR-940-AC-50",
    "FR-940-AC-51",
    "FR-940-AC-52"
)]
#[test]
fn terminal_state_graph_settlements_match_strict_package_claim_route() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let rows = [
        (
            "unknown-witness",
            "terminal Done using v on V when { b(self.l) = 0 };\n",
            "possible AlwaysTrue using v over (v: V::Vault) { true }\n",
            "AlwaysTrue",
        ),
        (
            "unknown-no-witness",
            "terminal Done using v on V when { b(self.l) = 0 };\n",
            "possible Never using v over (v: V::Vault) { false }\n",
            "Never",
        ),
        (
            "intended-v-terminal",
            "terminal Done using v on V when { q(1 - self.l) = 0 };\n\
             terminal Stop using v on N when { true };\n",
            "possible AlwaysTrue using v over (v: V::Vault) { true }\n",
            "AlwaysTrue",
        ),
        (
            "intended-n-terminal",
            "terminal Done using v on N when { q(1 - self.l) = 0 };\n\
             terminal Stop using v on V when { true };\n",
            "possible AlwaysTrue using v over (v: N::Vault) { true }\n",
            "AlwaysTrue",
        ),
        (
            "all-undefined",
            "terminal Done using v on V when { q(1 - self.l) = 0 };\n\
             terminal Stop using v on N when { q(1 - self.l) = 0 };\n",
            "possible Never using v over (v: V::Vault) { false }\n",
            "Never",
        ),
    ];

    for (name, terminals, claim, claim_name) in rows {
        let mut world = two_models(&format!("{terminals}{claim}"));
        let terminal_at_start = matches!(
            name,
            "all-undefined" | "intended-v-terminal" | "intended-n-terminal"
        );
        reset_start(&mut world, if terminal_at_start { 1 } else { 0 }, 1);
        let source_run = source_state_graph_run(&world, claim_name, &mut graph_output_owner);
        let source = &source_run.items[0][0].outcome;
        let (package, package_run, package_record) = package_state_graph_value(
            &world,
            &handoff(&world),
            claim_name,
            &mut graph_output_owner,
        );
        match name {
            "unknown-witness" => {
                assert!(
                    matches!(
                        source,
                        fsl_replay::StateGraphOutcome::WitnessedUnchecked { .. }
                    ),
                    "source: {source:?}"
                );
                crate::state_graph::assert_terminal_fields(
                    &(package),
                    &(fsl_replay::TerminalValue::Inconclusive(
                        fsl_replay::InconclusiveCause::WellDefinednessUnchecked {
                            sources: vec![fsl_replay::WitnessSource::Explored],
                        },
                    )),
                    &mut graph_output_owner,
                );
                crate::state_graph::assert_terminal_fields(
                    package_record.value(),
                    &(fsl_replay::TerminalValue::Inconclusive(
                        fsl_replay::InconclusiveCause::WellDefinednessUnchecked {
                            sources: vec![fsl_replay::WitnessSource::Explored],
                        },
                    )),
                    &mut graph_output_owner,
                );
                assert_eq!(package_record.method(), "explicit-state");
                crate::state_graph::assert_end_fields(
                    package_record
                        .end()
                        .expect("the completed native run has an end"),
                    &fsl_replay::RunEnd::Completed,
                    &mut graph_output_owner,
                );
                assert_eq!(
                    package_record.limits(),
                    &[
                        (fsl_replay::ModelCheckLimit::MaxStates, 10_000_000),
                        (fsl_replay::ModelCheckLimit::MaxTransitions, 100_000_000),
                        (fsl_replay::ModelCheckLimit::MaxAutomatonStates, 1_048_576),
                    ]
                );
                assert_eq!(package_record.max_depth(), None);
                assert_eq!(package_record.seed(), 0);
                assert_eq!(package_record.witness_samples(), 0);
                assert_eq!(package_record.walks_stopped(), 0);
                let fsl_replay::StateGraphOutcome::WitnessedUnchecked { paths, end, open } =
                    &source
                else {
                    unreachable!("the exact source outcome was checked above")
                };
                assert_eq!(paths.len(), 1, "one path for the one initial state");
                assert_eq!(paths[0].path.initial, 0);
                assert!(
                    paths[0].path.steps.is_empty(),
                    "true holds at the initial state"
                );
                assert_eq!(paths[0].source, fsl_replay::WitnessSource::Explored);
                crate::state_graph::assert_end_fields(
                    &(*end),
                    &(fsl_replay::RunEnd::Completed),
                    &mut graph_output_owner,
                );
                assert_eq!(
                    *open,
                    std::collections::BTreeSet::from([fsl_replay::OpenCause::UndecidedSuccessor])
                );
                assert_terminal_node_is_the_only_open_successor(&world, &source_run);

                let fsl_replay::StateGraphOutcome::WitnessedUnchecked {
                    paths: package_paths,
                    end: package_end,
                    open: package_open,
                } = &package_run.items[0][0].outcome
                else {
                    panic!(
                        "package graph outcome: {:?}",
                        package_run.items[0][0].outcome
                    )
                };
                assert_eq!(
                    package_paths, paths,
                    "package retains the exact witness path"
                );
                crate::state_graph::assert_end_fields(
                    &(*package_end),
                    &(fsl_replay::RunEnd::Completed),
                    &mut graph_output_owner,
                );
                assert_eq!(*package_open, *open);
                assert_terminal_node_is_the_only_open_successor(&world, &package_run);
            }
            "unknown-no-witness" => {
                crate::state_graph::assert_outcome_fields(
                    &(source),
                    &(fsl_replay::StateGraphOutcome::NoDecision {
                        end: fsl_replay::RunEnd::Completed,
                        open: std::collections::BTreeSet::from([
                            fsl_replay::OpenCause::UndecidedSuccessor,
                        ]),
                    }),
                    &mut graph_output_owner,
                );
                crate::state_graph::assert_terminal_fields(
                    &(package),
                    &(fsl_replay::TerminalValue::Inconclusive(
                        fsl_replay::InconclusiveCause::UndecidedSuccessor,
                    )),
                    &mut graph_output_owner,
                );
            }
            "intended-v-terminal" | "intended-n-terminal" => {
                assert!(
                    matches!(source, fsl_replay::StateGraphOutcome::Witnessed { .. }),
                    "{name}: {source:?}"
                );
                assert!(matches!(
                    package.native_value(),
                    fsl_replay::TerminalValue::Proved { .. }
                ));
            }
            "all-undefined" => {
                assert!(
                    matches!(source, fsl_replay::StateGraphOutcome::Undefined { .. }),
                    "source: {source:?}"
                );
                assert!(matches!(
                    (package).native_value(),
                    fsl_replay::TerminalValue::Refuted
                ));
            }
            other => panic!("unknown fixture {other}"),
        }
    }
}

/// FR-411, FR-940-AC-6: over a unit that selects two model identities, the
/// source route and the package route classify every state alike, and their
/// terminal declarations join by selection identity. FR-124 reads one model's
/// declarations for a subject and FSpec FR-368-AC-22 gives a package with
/// several model roots no derived deadlock-freedom item, so what a joint
/// state classifies as is not asserted here, only that both routes agree.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn two_models_read_their_terminals_in_selection_identity_order_on_both_routes() {
    for terminals in [
        String::new(),
        "terminal Done using v on V when { self.l = 1 };\n\
         terminal Fin using v on N when { self.l = 1 };\n"
            .to_owned(),
        format!("{ANY}{OTHER_UNDEFINED_WHEN}"),
        format!("{UNDEFINED_WHEN}{OTHER_ANY}"),
        format!("{UNDEFINED_WHEN}terminal Fin using v on N when {{ self.l = 1 }};\n"),
        format!("terminal Done using v on V when {{ b(self.l) = 0 }};\n{OTHER_UNDEFINED_WHEN}"),
        UNDEFINED_WHEN.to_owned(),
        format!("{ANY}terminal Done using v on N when {{ b(self.l) = 0 }};\n"),
        format!("terminal Done using v on V when {{ b(self.l) = 0 }};\n{OTHER_ANY}"),
    ] {
        let world = two_models(&terminals);
        let handoff = handoff(&world);
        let bare = handoff.bare();
        let input = PackageModelInput::of_bounded(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package route reads both terminals");
        let over_source = ModelSystem::new(
            world.simulation(fsl_eval::simulation::model::ModelCheckInput::source(
                &world.package,
            )),
            &mut TestRoot::new().exec(),
        )
        .expect("the source admits");
        let over_bytes =
            ModelSystem::new(world.simulation(input.input()), &mut TestRoot::new().exec())
                .expect("the package admits");
        let (from_source, from_bytes) = (classes(&over_source), classes(&over_bytes));
        assert_eq!(from_bytes, from_source, "{terminals}");
        assert!(
            from_source
                .iter()
                .any(|(_, class)| *class != TerminalClass::NotTerminal),
            "{terminals}: a terminal state is reached"
        );
        assert_eq!(
            world_keys(&world),
            input.input().terminal_keys(),
            "{terminals}: the declarations join by selection identity"
        );
    }
}

fn world_keys(world: &Two) -> filament_checked::model::terminal::TerminalKeys {
    fsl_eval::simulation::model::ModelCheckInput::source(&world.package).terminal_keys()
}

/// FR-411, FR-940, FR-128-AC-6, FR-071-AC-34: the deadlock-freedom item over the
/// two-model unit, read through the first model alone (a model-root item
/// replays only when the effective selection names its model), whose first
/// declaration is an undefined `when` is refuted at the
/// terminal predicate, and the package route's run and its replay from the
/// package bytes give the source route's outcome and settlement.
#[trace("TC-2958", "FR-940-AC-6")]
#[trace("TC-539", "FR-128-AC-6")]
#[test]
fn an_undefined_terminal_of_two_models_runs_and_replays_as_on_the_source_route() {
    let graph_output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = two_models(&format!("{UNDEFINED_WHEN}{OTHER_FALSE}")).reading_vault_only();
    let selection = world
        .package
        .checked()
        .model_selections()
        .first()
        .expect("a selection")
        .clone();
    let claim = OccurrenceKey::generated(
        fsl_semantics::check::model_root_key(&selection, fixture_bounds(), fixture_storage())
            .expect("the model root"),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded derived claim origin");
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let run = RunInput::source(&world.package);
    let source_item = || {
        deadlock_model_item(
            &run,
            &world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &world.source,
            &claim,
            &form,
            EvidenceMode::Checked,
            &TestRoot::new().exec(),
        )
        .expect("bounded deadlock selection")
        .expect("the derived target is formed")
    };
    let handoff = handoff(&world);
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        &world.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads both terminals");
    let package_item = || {
        PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &claim,
            &form,
            &TestRoot::new().exec(),
        )
        .expect("bounded package deadlock selection")
        .model_item()
    };
    let check = |item: fsl_analyze::analyze::ModelItem<'_>| {
        let root = TestRoot::with_limits(item.value, &Cancel::new());
        fsl_analyze::model_check::check_model(item.request, &mut root.exec())
    };
    let from_source = check(source_item()).expect("the source checks");
    let from_package = check(package_item()).expect("the package checks");
    crate::state_graph::assert_model_outcome_fields(
        &from_package,
        &from_source,
        &mut graph_output_owner,
    );
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = from_source else {
        panic!("the undefined terminal refutes the item: {from_source:?}");
    };
    assert!(
        matches!(
            counterexample.kind,
            fsl_replay::CounterexampleKind::UndefinedEvaluation(_)
        ),
        "{counterexample:?}"
    );
    let replay_cancel = filament_exact::Cancel::new();
    let mut replay = |item: fsl_analyze::analyze::ModelItem<'_>| {
        item.replay
            .expect("the original acquisition data")
            .expect("the original acquisition data is replayable")
            .model(
                fsl_replay::ModelTraceReplaySelection {
                    selected: item
                        .certificate
                        .as_ref()
                        .expect("the original acquisition includes the certificate request"),
                    identity: item.request.limits.identity,
                    clocks: &item.clocks,
                    reading: None,
                },
                &counterexample,
                item.stutter_closure,
                &mut graph_output_owner,
                &mut crate::route::TestRoot::with_cancel(&replay_cancel).exec(),
            )
    };
    let source_replay = replay(source_item()).expect("the source replays");
    let package_replay = replay(package_item()).expect("the bytes replay");
    let (
        fsl_replay::ModelTraceObservation::Reproduced {
            value: source_value,
            trace_position: source_position,
        },
        fsl_replay::ModelTraceObservation::Reproduced {
            value: package_value,
            trace_position: package_position,
        },
    ) = (source_replay.settlement(), package_replay.settlement())
    else {
        panic!("both original model replays must reproduce their native result");
    };
    assert_eq!(source_value, package_value);
    assert_eq!(source_position, package_position);
    assert_eq!(
        source_replay
            .terminals()
            .mismatch(package_replay.terminals()),
        None
    );
    assert!(world.text.contains("model N"));
}

/// The Counter unit selecting `test/counter` as `M` and as `N`, with `body`.
fn two_aliases(
    body: &str,
) -> (
    CheckedPackage,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    use crate::counter::{document, unit_text_in, PACKAGE};
    let doc = document(false);
    let text = unit_text_in(PACKAGE, body).replace(
        "model M = \"test/counter\";",
        "model M = \"test/counter\";\nmodel N = \"test/counter\";",
    );
    let documents: [&[u8]; 1] = [&doc];
    let mut owner = fsl_package::UseEmissionBudget::new(EmitLimits::fixture(), &Cancel::new());
    let graph = owner
        .check_source(
            declarations(&documents, &text),
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
            false,
        )
        .unwrap_or_else(|refusal| panic!("{text}: the unit checks: {refusal:?}"));
    (
        fsl_package::link_prepared(graph, owner).expect("the original source owner links"),
        fsl_model_intake::package_input(
            documents.iter().copied(),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap(),
    )
}

fn bare_terminal_keys(
    package: &CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> filament_checked::model::terminal::TerminalKeys {
    let emission = fsl_package::original_source_operation(package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
        })
        .expect("emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        packages,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the package");
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let identities = fsl_package::identity_rows(&emission, &admitted, &bounds, &storage)
        .expect("the identity rows");
    let equality = fsl_package::equality_witness(&emission, &admitted, &bounds, &storage)
        .expect("the equality rows");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("the package witnesses join");
    filament_checked::model::terminal::TerminalKeys::of(
        bare.terminal_declarations(TestRoot::new().bounds(), TestRoot::new().exec().builder())
            .expect("the bare terminal rows read")
            .into_iter()
            .map(|terminal| ((terminal.model, terminal.ordinal), terminal.node)),
    )
}

/// FR-411 "Deadlock-freedom verdict join", FR-124: two aliases that select one
/// package identity each declare a terminal. Both routes key the declarations
/// by (identity, ordinal in terminal node key order), so neither replaces the
/// other when source placement changes.
#[trace("TC-1142", "FR-411-AC-5")]
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn two_aliases_of_one_identity_keep_their_terminals_apart() {
    let when = "terminal Done using v on M when { self.value = 3 };\n";
    let any = "terminal Halt using v on N any;\n";
    let (both, packages) = two_aliases(&format!("{when}{any}"));
    let (only_first, _) = two_aliases(when);
    let (only_second, _) = two_aliases(any);

    let keys = both.checked().terminal_keys();
    let first = only_first.checked().terminal_keys();
    let second = only_second.checked().terminal_keys();
    assert_ne!(keys, first, "the second alias's declaration is not dropped");
    assert_ne!(keys, second, "the first alias's declaration is not dropped");
    let resolved = fsl_package::resolve_terminals(&both).expect("the source nodes resolve");
    let mut by_node: Vec<_> = resolved.iter().collect();
    by_node.sort_by(|left, right| left.node.cmp(&right.node));
    for (ordinal, terminal) in by_node.into_iter().enumerate() {
        assert_eq!(
            terminal.ordinal, ordinal,
            "{} takes its ordinal in terminal node key order",
            terminal.name
        );
    }
    // The one declaration each single-declaration unit keeps sits at ordinal
    // 0, so the mismatch names the first ordinal whose node differs: 0 when
    // the kept node sorts second, 1 (the node that is missing) when first.
    let by_name = |name: &str| {
        resolved
            .iter()
            .find(|terminal| terminal.name == name)
            .expect("the terminal resolves")
    };
    let sorted: Vec<_> = {
        let mut sorted: Vec<_> = resolved.iter().map(|terminal| &terminal.node).collect();
        sorted.sort();
        sorted
    };
    for (kept, alone) in [("Done", &first), ("Halt", &second)] {
        let kept = by_name(kept);
        let mismatch = keys.mismatch(alone).expect("the dropped declaration shows");
        if kept.node == *sorted[0] {
            assert_eq!(mismatch.model, "test/counter#1");
            assert_eq!(mismatch.requested, Some(sorted[1].clone()));
            assert_eq!(mismatch.recompiled, None);
        } else {
            assert_eq!(mismatch.model, "test/counter");
            assert_eq!(mismatch.requested, Some(sorted[0].clone()));
            assert_eq!(mismatch.recompiled, Some(kept.node.clone()));
        }
    }
    assert_eq!(
        fsl_eval::simulation::model::ModelCheckInput::source(&both).terminal_keys(),
        keys,
        "the run's input keys its declarations as the graph does"
    );

    let emission = fsl_package::original_source_operation(&both)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(EmitLimits::fixture()))
        })
        .expect("emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &packages,
        V2ReadLimits::fixture(),
    );
    let admitted = admitted.expect("a package carries two terminal nodes on one model node");
    let rows = fsl_package::read_terminals(
        &admitted,
        TestRoot::new().bounds(),
        TestRoot::new().exec().builder(),
    )
    .expect("the terminal rows are returned")
    .expect("the terminal rows read");
    let [first_row, second_row] = &rows[..] else {
        panic!("two terminal rows: {rows:?}");
    };
    assert_eq!(first_row.model, second_row.model);
    assert_eq!((first_row.ordinal, second_row.ordinal), (0, 1));
    assert!(first_row.node < second_row.node);
    assert_ne!(first_row.node, second_row.node);
    assert_eq!(
        fsl_package::read_terminal(
            &admitted,
            &second_row.model,
            1,
            TestRoot::new().bounds(),
            TestRoot::new().exec().builder()
        ),
        Ok(Ok(second_row.declaration.clone()))
    );
    assert_ne!(first_row.declaration, second_row.declaration);
}

/// FR-124-AC-11: swapping the source placement of two aliases leaves the
/// source route, package resolver and bare package reader on the same
/// (identity, terminal node key order) ordinal assignment.
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn terminal_ordinals_are_stable_when_source_placements_swap() {
    let when = "terminal Done using v on M when { self.value = 3 };\n";
    let any = "terminal Halt using v on N any;\n";
    let (first, packages) = two_aliases(&format!("{when}{any}"));
    let (swapped, swapped_packages) = two_aliases(&format!("{any}{when}"));

    let keys = |package: &CheckedPackage,
                packages: &fsl_semantics::model::intake::ModelPackageInput| {
        let source = package.checked().terminal_keys();
        let resolved = fsl_package::resolve_terminals(package)
            .expect("the source terminal nodes resolve")
            .into_iter()
            .map(|terminal| {
                (
                    (terminal.package.to_owned(), terminal.ordinal),
                    terminal.node,
                )
            });
        assert_eq!(
            source,
            filament_checked::model::terminal::TerminalKeys::of(resolved)
        );
        assert_eq!(source, bare_terminal_keys(package, packages));
        source
    };

    assert_eq!(keys(&first, &packages), keys(&swapped, &swapped_packages));
}

/// FR-124-AC-11: the same identity selected by two aliases keeps the
/// undefined declaration's identity+ordinal key while the source label
/// follows the alias that owns `Done`; a false sibling does not make it
/// intended.
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn one_identity_undefined_terminal_keeps_key_and_source_label_across_routes() {
    for (done_alias, stop_alias) in [("M", "N"), ("N", "M")] {
        let terminals = format!(
            "terminal Done using v on {done_alias} when {{ q(1 - self.l) = 0 }};\n\
             terminal Stop using v on {stop_alias} when {{ false }};\n"
        );
        let world = one_identity(&terminals);
        let selection = world
            .package
            .checked()
            .model_selections()
            .first()
            .expect("the shared model identity is selected")
            .clone();
        let claim = OccurrenceKey::generated(
            fsl_semantics::check::model_root_key(&selection, fixture_bounds(), fixture_storage())
                .expect("the model root"),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("bounded derived claim origin");
        let form = TemporalItem {
            item_kind: ItemKind::DeadlockFreedom,
            ..TemporalItem::default()
        };
        let run = RunInput::source(&world.package);
        let source_item = || {
            deadlock_model_item(
                &run,
                &world.binding(),
                AnalyzeLimits::published(DeadlineSupply::Unbounded),
                &world.source,
                &claim,
                &form,
                EvidenceMode::Checked,
                &TestRoot::new().exec(),
            )
            .expect("bounded deadlock selection")
            .expect("the derived target is formed")
        };
        let handoff = handoff_package(&world.package, &world.packages);
        let bare = handoff.bare();
        let input = PackageModelInput::of_bounded(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package route reads both terminal nodes");
        let package_item = || {
            PackageDeadlockSubject::new(
                &input,
                &handoff.bytes,
                handoff.supply(),
                world.binding(),
                AnalyzeLimits::published(DeadlineSupply::Unbounded),
                &claim,
                &form,
                &TestRoot::new().exec(),
            )
            .expect("bounded package deadlock selection")
            .model_item()
        };
        let check = |item: fsl_analyze::analyze::ModelItem<'_>| {
            let root = TestRoot::with_limits(item.value, &Cancel::new());
            fsl_analyze::model_check::check_model(item.request, &mut root.exec())
        };
        let from_source = check(source_item()).expect("the source checks");
        let from_package = check(package_item()).expect("the package checks");
        assert_eq!(format!("{from_package:?}"), format!("{from_source:?}"));
        let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = from_source else {
            panic!("the undefined terminal refutes the item: {from_source:?}");
        };
        let fsl_replay::CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind
        else {
            panic!("the counterexample names undefined evaluation: {counterexample:?}");
        };
        let fsl_replay::UndefinedLocus::Terminal(model) = &evaluation.site.locus else {
            panic!("the undefined site names a terminal declaration: {evaluation:?}");
        };
        let done = fsl_package::resolve_terminals(&world.package)
            .expect("the source terminal nodes resolve")
            .into_iter()
            .find(|terminal| terminal.name == "Done")
            .expect("Done resolves");
        assert_eq!(model.identity(), "test/vault");
        assert_eq!(model.ordinal(), done.ordinal);
        assert_eq!(model.label(), done_alias);
        assert!(world.text.contains(&format!("model {done_alias}")));
    }
}

/// FR-124-AC-11: a refused `Done` predicate paired with false `Stop` is
/// undecided, retaining Done's identity, ordinal and source alias in the
/// source model class, and settles inconclusive on both routes.
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn one_identity_refused_terminal_is_inconclusive_and_names_done() {
    let world = one_identity_with(
        "terminal Done using v on M when { exists(p in M::vaults : true) };\n\
         terminal Stop using v on N when { false };\n",
        ONE_IDENTITY_DISABLED_STEP,
        &[("a", (0, 0)), ("b", (0, 0))],
        "bound OnePerSet on M::vaults [1]\n",
    );
    let selection = world
        .package
        .checked()
        .model_selections()
        .first()
        .expect("the shared model identity is selected")
        .clone();
    let claim = OccurrenceKey::generated(
        fsl_semantics::check::model_root_key(&selection, fixture_bounds(), fixture_storage())
            .expect("the model root"),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded derived claim origin");
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let run = RunInput::source(&world.package);
    let source_item = || {
        deadlock_model_item(
            &run,
            &world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &world.source,
            &claim,
            &form,
            EvidenceMode::Checked,
            &TestRoot::new().exec(),
        )
        .expect("bounded deadlock selection")
        .expect("the derived target is formed")
    };
    let handoff = handoff_package(&world.package, &world.packages);
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        &world.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads both terminal nodes");
    let package_item = || {
        PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &claim,
            &form,
            &TestRoot::new().exec(),
        )
        .expect("bounded package deadlock selection")
        .model_item()
    };
    let check = |item: fsl_analyze::analyze::ModelItem<'_>| {
        let root = TestRoot::with_limits(item.value, &Cancel::new());
        fsl_analyze::model_check::check_model(item.request, &mut root.exec())
    };
    let from_source = check(source_item()).expect("the source check completes");
    let from_package = check(package_item()).expect("the package check completes");
    assert_eq!(format!("{from_package:?}"), format!("{from_source:?}"));
    assert!(matches!(
        from_source,
        fsl_replay::ModelCheckOutcome::Undecided {
            cause: fsl_replay::UndecidedCause::UndecidedSuccessor,
            ..
        }
    ));

    let source_system = ModelSystem::new(
        world.simulation(fsl_eval::simulation::model::ModelCheckInput::source(
            &world.package,
        )),
        &mut TestRoot::new().exec(),
    )
    .expect("the source admits");
    let package_system =
        ModelSystem::new(world.simulation(input.input()), &mut TestRoot::new().exec())
            .expect("the package admits");
    let classify = |system: &ModelSystem<'_>| {
        let state = system
            .try_initial(&mut TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
            .into_iter()
            .next()
            .expect("initial state");
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .unwrap_or_else(|stop| std::panic::panic_any(stop));
        system
            .terminal_class(
                &state,
                !expansion.successors.is_empty(),
                &mut TestRoot::new().exec(),
            )
            .unwrap_or_else(|stop| std::panic::panic_any(stop))
    };
    let fsl_eval::simulation::model::TerminalClass::Undecided {
        model: source_model,
    } = classify(&source_system)
    else {
        panic!("the source class is undecided");
    };
    let fsl_eval::simulation::model::TerminalClass::Undecided {
        model: package_model,
    } = classify(&package_system)
    else {
        panic!("the package class is undecided");
    };
    let done = fsl_package::resolve_terminals(&world.package)
        .expect("the source terminal nodes resolve")
        .into_iter()
        .find(|terminal| terminal.name == "Done")
        .expect("Done resolves");
    assert_eq!(source_model.identity(), "test/vault");
    assert_eq!(source_model.ordinal(), done.ordinal);
    assert_eq!(source_model.label(), "M");
    assert_eq!(package_model.identity(), source_model.identity());
    assert_eq!(package_model.ordinal(), source_model.ordinal());
    assert_eq!(source_model, package_model);
}

/// The deadlock-freedom item of the model with selection identity `identity`
/// settled on the source route and on the package route, which agree.
fn deadlock_outcome<'w>(
    package: &CheckedPackage,
    source: &SourceProvision,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    binding: &dyn Fn() -> SubjectBinding<'w>,
    identity: &str,
) -> fsl_replay::ModelCheckOutcome {
    let selection = package
        .checked()
        .model_selections()
        .iter()
        .find(|selection| selection.identity == identity)
        .expect("the identity is selected")
        .clone();
    let claim = OccurrenceKey::generated(
        fsl_semantics::check::model_root_key(&selection, fixture_bounds(), fixture_storage())
            .expect("the model root"),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded derived claim origin");
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let run = RunInput::source(package);
    let source_item = deadlock_model_item(
        &run,
        &binding(),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        source,
        &claim,
        &form,
        EvidenceMode::Checked,
        &TestRoot::new().exec(),
    )
    .expect("bounded deadlock selection")
    .expect("the derived target is formed");
    let handoff = handoff_package(package, packages);
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads the terminal nodes");
    let package_item = PackageDeadlockSubject::new(
        &input,
        &handoff.bytes,
        handoff.supply(),
        binding(),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &claim,
        &form,
        &TestRoot::new().exec(),
    )
    .expect("bounded package deadlock selection")
    .model_item();
    let check = |item: fsl_analyze::analyze::ModelItem<'_>| {
        let root = TestRoot::with_limits(item.value, &Cancel::new());
        fsl_analyze::model_check::check_model(item.request, &mut root.exec())
            .expect("the item completes")
    };
    let from_source = check(source_item);
    let from_package = check(package_item);
    assert_eq!(format!("{from_package:?}"), format!("{from_source:?}"));
    from_source
}

/// The terminal key and label an `UndefinedEvaluation` refutation names.
fn undefined_terminal(outcome: &fsl_replay::ModelCheckOutcome) -> (String, usize, String) {
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the item is refuted: {outcome:?}");
    };
    let fsl_replay::CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind
    else {
        panic!("the counterexample names undefined evaluation: {counterexample:?}");
    };
    let fsl_replay::UndefinedLocus::Terminal(model) = &evaluation.site.locus else {
        panic!("the undefined site names a terminal declaration: {evaluation:?}");
    };
    (
        model.identity().to_owned(),
        model.ordinal(),
        model.label().to_owned(),
    )
}

/// The class of the one terminal state of `world` read by a subject whose
/// universes are `world`'s, over the source route.
fn terminal_class_of(world: &Two) -> TerminalClass {
    let system = ModelSystem::new(
        world.simulation(fsl_eval::simulation::model::ModelCheckInput::source(
            &world.package,
        )),
        &mut TestRoot::new().exec(),
    )
    .expect("the source admits");
    classes(&system)
        .into_iter()
        .map(|(_, class)| class)
        .find(|class| *class != TerminalClass::NotTerminal)
        .expect("a terminal state is reached")
}

/// FR-124-AC-12: a subject that reads `test/vault` only consults that
/// identity's declarations. A declaration of `test/vault-other`, its
/// `terminal any` included, never intends the subject's terminal state, and
/// an undefined `when` of it is never read.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_subject_reads_only_the_terminals_of_its_own_identities() {
    for terminals in [
        format!("terminal Stop using v on V when {{ false }};\n{OTHER_ANY}"),
        OTHER_ANY.to_owned(),
        format!("terminal Stop using v on V when {{ false }};\n{OTHER_UNDEFINED_WHEN}"),
    ] {
        let world = two_models(&terminals).reading_vault_only();
        assert_eq!(
            terminal_class_of(&world),
            TerminalClass::Deadlocked,
            "{terminals}"
        );
        let outcome = deadlock_outcome(
            &world.package,
            &world.source,
            &world.packages,
            &|| world.binding(),
            "test/vault",
        );
        assert!(is_deadlock(&outcome), "{terminals}: {outcome:?}");
        let reading =
            fsl_route::deadlock::SubjectReading::read(world.package.checker_record(), |identity| {
                identity == "test/vault"
            });
        assert!(!reading.opted_out(), "{terminals}");
        assert!(
            reading
                .anchor(fixture_bounds(), fixture_storage())
                .expect("the selected identity anchor is bounded")
                .is_ok(),
            "{terminals}"
        );
    }
}

/// FR-124-AC-12: the subject's own `terminal any` still intends its terminal
/// state, whichever alias of the identity writes it.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_subjects_own_terminal_any_intends_its_terminal_state() {
    let world = two_models(&format!("{ANY}{OTHER_FALSE}")).reading_vault_only();
    assert_eq!(terminal_class_of(&world), TerminalClass::Intended);
}

/// FR-124-AC-12: a subject that reads both identities reads both identities'
/// declarations, so `Done` on `V` is read beside `Stop` on `N`.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_subject_reading_both_identities_reads_both_declarations() {
    let world = two_models(&format!("{UNDEFINED_WHEN}{OTHER_FALSE}"));
    let outcome = deadlock_outcome(
        &world.package,
        &world.source,
        &world.packages,
        &|| world.binding(),
        "test/vault",
    );
    assert_eq!(
        undefined_terminal(&outcome),
        ("test/vault".to_owned(), 0, "V".to_owned())
    );
}

/// FR-124-AC-11: one identity under two aliases, `Stop` written `when
/// { true }`, settles `proved` with `Done` on either alias, and a `terminal
/// any` on the other alias leaves no deadlocked state.
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn one_identity_with_a_true_sibling_or_any_is_never_deadlocked() {
    for terminals in [
        "terminal Done using v on M when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on N when { true };\n",
        "terminal Done using v on N when { q(1 - self.l) = 0 };\n\
         terminal Stop using v on M when { true };\n",
        "terminal Done using v on M when { q(1 - self.l) = 0 };\n\
         terminal Halt using v on N any;\n",
    ] {
        let world = one_identity(terminals);
        let outcome = deadlock_outcome(
            &world.package,
            &world.source,
            &world.packages,
            &|| world.binding(),
            "test/vault",
        );
        assert!(
            matches!(outcome, fsl_replay::ModelCheckOutcome::Holds { .. }),
            "{terminals}: {outcome:?}"
        );
    }
}

/// FR-124-AC-11: swapping the two declarations leaves the terminal keys and the report equal.
#[trace("TC-519", "FR-124-AC-11")]
#[test]
fn swapping_declarations_leaves_the_report_equal() {
    let done = "terminal Done using v on M when { q(1 - self.l) = 0 };\n";
    let stop = "terminal Stop using v on N when { false };\n";
    let render = |terminals: String| {
        let world = one_identity(&terminals);
        let outcome = deadlock_outcome(
            &world.package,
            &world.source,
            &world.packages,
            &|| world.binding(),
            "test/vault",
        );
        (
            world.package.checked().terminal_keys(),
            undefined_terminal(&outcome),
        )
    };
    let first = render(format!("{done}{stop}"));
    assert_eq!(first, render(format!("{stop}{done}")));
    let world = one_identity(&format!("{done}{stop}"));
    let ordinal = fsl_package::resolve_terminals(&world.package)
        .expect("the source terminal nodes resolve")
        .into_iter()
        .find(|terminal| terminal.name == "Done")
        .expect("Done resolves")
        .ordinal;
    assert_eq!(first.1, ("test/vault".to_owned(), ordinal, "M".to_owned()));
}

/// Whether `outcome` is the deadlock refutation of FR-124.
fn is_deadlock(outcome: &fsl_replay::ModelCheckOutcome) -> bool {
    matches!(
        outcome,
        fsl_replay::ModelCheckOutcome::Violated { counterexample, .. }
            if matches!(counterexample.kind, fsl_replay::CounterexampleKind::Deadlock)
    )
}

/// FR-124-AC-12: a `terminal any` on the subject's own identity opts the
/// subject out of the deadlock-freedom item; one on another identity does
/// not, and a subject that reads both identities has no anchor for the item.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn the_deadlock_item_is_written_for_the_subjects_own_identities() {
    let vault = |identity: &str| identity == "test/vault";
    let own = two_models(ANY);
    let reading = fsl_route::deadlock::SubjectReading::read(own.package.checker_record(), vault);
    assert!(reading.opted_out(), "Halt any on V writes no item");
    let other = two_models(&format!("{UNDEFINED_WHEN}{OTHER_ANY}"));
    let reading = fsl_route::deadlock::SubjectReading::read(other.package.checker_record(), vault);
    assert!(!reading.opted_out(), "Halt any on N still writes the item");
    assert!(reading
        .anchor(fixture_bounds(), fixture_storage())
        .expect("the selected identity anchor is bounded")
        .is_ok());
    let both = fsl_route::deadlock::SubjectReading::read(other.package.checker_record(), |_| true);
    assert!(
        matches!(
            both.anchor(fixture_bounds(), fixture_storage()),
            Ok(Err(fsl_route::deadlock::NoAnchor::SeveralSelections {
                rows: 2
            }))
        ),
        "a subject reading both identities has no item"
    );
}

/// The derived deadlock-freedom item of the model with selection identity
/// `test/vault`, written over its subject and settled through the whole
/// request: its run, certificate check and counterexample replay
/// (`derived_model_item` and `analyze_items`), on the source route and on the
/// package route.
fn settled_records(
    world: &Two,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> [fsl_analyze::analyze::AnalyzeRecord; 2] {
    use crate::derived_request_support::derived_model_item;
    use fsl_analyze::analyze::{analyze_items, Engines};
    use fsl_route::deadlock::ModelStateGraphItem;

    let selection = world
        .package
        .checked()
        .model_selections()
        .iter()
        .find(|selection| selection.identity == "test/vault")
        .expect("the identity is selected")
        .clone();
    let claim = OccurrenceKey::generated(
        fsl_semantics::check::model_root_key(&selection, fixture_bounds(), fixture_storage())
            .expect("the model root"),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded derived claim origin");
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let handoff = handoff_package(&world.package, &world.packages);
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        &world.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads the terminal nodes");
    let items = [
        deadlock_model_item(
            &RunInput::source(&world.package),
            &world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &world.source,
            &claim,
            &form,
            EvidenceMode::Checked,
            &TestRoot::new().exec(),
        )
        .expect("bounded deadlock selection")
        .expect("the derived target is formed"),
        PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &claim,
            &form,
            &TestRoot::new().exec(),
        )
        .expect("bounded package deadlock selection")
        .model_item(),
    ];
    items.map(|item| {
        let identity = fsl_replay::SubjectIdentity::of(
            &item.request.subject,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("bounded subject identity");
        let derived = crate::derived_request_support::derived_items_borrowed(
            &[],
            &[],
            &[ModelStateGraphItem {
                subject: &identity,
                package: world.package.checker_record(),
            }],
            &["test/vault"],
        );
        let (request, obligation) = derived
            .iter()
            .find(|(request, _)| request.item_kind() == Some(ItemKind::DeadlockFreedom))
            .expect("a subject that reads one identity has its deadlock item");
        let obligation =
            crate::derived_request_support::model_obligation(obligation, &item.request.subject);
        let run = derived_model_item(request, &obligation, item).expect("the deadlock-freedom run");
        let analysis_root = TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the layer-A manifests register"),
            vec![run],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            output_owner,
        )
        .expect("the derived request completes")
        .remove(0)
    })
}

/// FR-124-AC-12: the derived deadlock item of a subject that reads
/// `test/vault` alone settles `refuted` through the whole request, its
/// counterexample replayed, one step from `l = 0` to the terminal state
/// `l = 1`, on the source and on the package route, whatever the other
/// identity's declarations say.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_vault_only_deadlock_item_settles_refuted_and_replays_on_both_routes() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let terminals = format!("terminal Stop using v on V when {{ false }};\n{OTHER_ANY}");
    let world = two_models(&terminals).reading_vault_only();
    for record in settled_records(&world, &mut output_owner) {
        let (_, value) = crate::derived_request_support::settled(&record);
        assert!(matches!(
            (value).native_value(),
            fsl_replay::TerminalValue::Refuted
        ));
        let found = record.model_check.expect("EN-1's record");
        let counterexample = found
            .counterexample()
            .expect("the refutation's counterexample");
        assert!(
            matches!(
                counterexample.kind,
                fsl_replay::CounterexampleKind::Deadlock
            ),
            "{:?}",
            counterexample.kind
        );
        assert_eq!(counterexample.prefix.len(), 1, "l = 0 steps to l = 1");
    }
}

/// FR-124-AC-12: the vault-only deadlock item `proved` with its certificate
/// admitted, on both routes.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_vault_only_deadlock_item_proves_with_an_admitted_certificate_on_both_routes() {
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let terminals = format!("terminal Done using v on V when {{ self.l = 1 }};\n{OTHER_FALSE}");
    let world = two_models(&terminals).reading_vault_only();
    for record in settled_records(&world, &mut output_owner) {
        let (_, value) = crate::derived_request_support::settled(&record);
        assert!(
            matches!(
                value,
                fsl_replay::TerminalValue::Proved {
                    certification: fsl_replay::Certification::Certified,
                    ..
                }
            ),
            "{value:?}"
        );
    }
}

/// FR-124-AC-12 reads only the derived deadlock item over the identities a
/// subject covers. Every other system is built over every selection, so over
/// a unit whose universes cover `test/vault` alone, an authored invariant of
/// `test/vault-other` is refused for want of a bound exactly as the unit's
/// own subject covering both would be, never settled `proved` over an empty
/// context; and a snapshot that lists the uncovered identity's population is
/// admitted.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn an_uncovered_identitys_invariant_is_refused_and_its_snapshot_admitted() {
    use fsl_analyze::model_check::{check_model, ModelCheckRefusal, ModelCheckRequest};
    use fsl_eval::model_subject::ModelSubject;
    use fsl_replay::{InvariantClause, ModelCheckItem, ModelCheckLimits};

    let terminals = "invariant OtherSmall using v on N::Vault at current { self.l <= 0 }\n";
    // The snapshot lists both populations; the universes cover the vault.
    let world = two_models(terminals);
    let mut covered = world.simulation(fsl_eval::simulation::model::ModelCheckInput::source(
        &world.package,
    ));
    covered.universes = vec![PopulationUniverse {
        population: key("vaults"),
        keys: vec!["v".to_owned()],
    }];
    assert!(
        ModelSystem::new(covered.clone(), &mut TestRoot::new().exec()).is_ok(),
        "a snapshot listing the uncovered identity's population is admitted"
    );
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "OtherSmall")
        .expect("the invariant is checked");
    let outcome = check_model(
        ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: ModelSubject {
                simulation: covered,
                proof_bounds: Vec::new(),
            },
            item: ModelCheckItem::Invariant {
                clause: InvariantClause::of(clause),
            },
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    );
    assert!(
        matches!(outcome, Err(ModelCheckRefusal::RequiresBound(_))),
        "{outcome:?}"
    );
}

/// The items the document entry settles for `world` over the request's
/// `items`, or over FR-620's default items when there are none.
fn settled_items(
    world: &Two,
    items: Option<Vec<fsl_analyze::analyze::document::ItemSelection>>,
) -> Vec<serde_json::Value> {
    use fsl_analyze::analyze::document::{resolve_items, settle_run, AnalyzeRun, SubjectSelection};
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a registered backend");
    }
    let selections = items;
    let binding = world.binding();
    let units = [world.package.checker_record().source().clone()];
    let resolved = resolve_items(
        &world.package,
        &SubjectSelection::default(),
        selections.as_deref(),
        &registry,
        &units,
        &binding,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &mut TestRoot::new().exec(),
    );
    crate::analyze_cli_support::settle_run_for_test(
        AnalyzeRun {
            source_observation: None,
            selections: &[],
            package: &world.package,
            binding,
            provision: SourceProvision::single(
                world.package.checker_record().source(),
                world.text.as_bytes(),
            ),
            items: resolved,
            engines: &engines,
            limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
        },
        &mut crate::analyze_cli_support::Fr290,
        &Cancel::new(),
    )
    .map(|settled| settled.items)
    .expect("a settled run")
}

/// The request item that names the deadlock-freedom item of the model `V`.
fn deadlock_of_vault() -> Vec<fsl_analyze::analyze::document::ItemSelection> {
    vec![fsl_analyze::analyze::document::ItemSelection {
        claim: Some("V".to_owned()),
        temporal: Some(fsl_analyze::analyze::document::TemporalSelection {
            item_kind: Some(fsl_analyze::analyze::document::ItemKindSelection::DeadlockFreedom),
            ..Default::default()
        }),
        ..Default::default()
    }]
}

fn deadlock_items(items: &[serde_json::Value]) -> Vec<&serde_json::Value> {
    items
        .iter()
        .filter(|item| item["request"]["temporal"]["item_kind"] == "deadlock-freedom")
        .collect()
}

/// FR-124-AC-12, TC-519 step 11: a request whose subject reads one identity
/// of a unit that selects two models derives the deadlock-freedom item for
/// that identity, so the item settles `refuted` with the one-step deadlock,
/// by the item the request names and by FR-620's default items alike.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn a_subject_reading_one_identity_derives_the_deadlock_item_of_that_identity() {
    let world = two_models("").reading_vault_only();
    for items in [Some(deadlock_of_vault()), None] {
        let settled = settled_items(&world, items.clone());
        let derived = deadlock_items(&settled);
        let [item] = derived.as_slice() else {
            panic!("{items:?}: one derived item: {settled:?}");
        };
        assert_eq!(item["record"]["result"], "refuted", "{item}");
        assert_eq!(item["replay"]["reproduced"], true, "{item}");
        assert_eq!(
            item["counterexample"]["prefix"].as_array().map(Vec::len),
            Some(1),
            "the vault deadlocks after one step: {item}"
        );
    }
}

/// FR-124-AC-12: another selection's `terminal any` is no opt-out of the
/// item of the identity the subject reads, so the item is still written and
/// still refuted.
#[trace("TC-519", "FR-124-AC-12")]
#[test]
fn another_identitys_terminal_any_does_not_opt_the_read_identity_out() {
    let world = two_models(OTHER_ANY).reading_vault_only();
    for items in [Some(deadlock_of_vault()), None] {
        let settled = settled_items(&world, items.clone());
        let derived = deadlock_items(&settled);
        let [item] = derived.as_slice() else {
            panic!("{items:?}: one derived item: {settled:?}");
        };
        assert_eq!(item["record"]["result"], "refuted", "{item}");
        assert_eq!(item["replay"]["reproduced"], true, "{item}");
        assert_eq!(
            item["counterexample"]["prefix"].as_array().map(Vec::len),
            Some(1),
            "the vault deadlocks after one step: {item}"
        );
    }
}

/// FSpec FR-368-AC-22: a subject that reads both identities has no anchor for
/// a derived item, so the item the request names settles `unsupported` and
/// FR-620's default items write no derived deadlock item.
#[trace("FSpec-FR-368-AC-22")]
#[test]
fn a_subject_reading_both_identities_has_no_derived_item() {
    let world = two_models("");
    let settled = settled_items(&world, Some(deadlock_of_vault()));
    let [item] = settled.as_slice() else {
        panic!("one item: {settled:?}");
    };
    assert_eq!(item["record"]["result"], "unsupported", "{item}");
    assert!(
        deadlock_items(&settled_items(&world, None)).is_empty(),
        "the default items write no derived deadlock item"
    );
}
