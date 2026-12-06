// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169's settlement map over state-graph certificates
//! (`fsl_replay::settle_state_graph`): an outcome whose certificate the core
//! accepts settles `proved`, `Certified`, and one whose certificate it
//! rejects or a limit stops never settles `proved`, whatever its evidence's
//! replay gives.
//!
//! The replay of an outcome's evidence (FR-170) is supplied to the map by
//! the caller. Unless a test says otherwise, these tests supply a reproduced
//! result against the world's own package, so every certificate rejection
//! below is the certificate's own.

use fsl_package::EmitLimits;
use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::{
    analyze_items, AlterEvidence, AnalyzeLimits, DeadlineSupply, Engines, PackageStateGraphSubject,
};
use fsl_analyze::model_check::{
    check_and_settle_state_graph, check_state_graph, StateGraphItem, StateGraphRequest,
};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    combine_instance_records, settle_state_graph, AppliedReduction, CertificateLocus,
    CertificateRule, Certification, ClauseIdentity, ClauseRootRefusal, DisagreementCause,
    Execution, GraphEvidence, GraphReplayResult, GraphReplaySettlement, GraphWitness,
    HyperIdentity, IncompleteCause, InconclusiveCause, ModelCheckLimit, ModelCheckLimits,
    ModelPath, OpenCause, ProofBasis, ReachedLimit, ResultLabel, RunEnd, SettlementBasis,
    StateGraphCertificate, StateGraphIdentity, StateGraphInstanceOutcome, StateGraphMethod,
    StateGraphOutcome, StateGraphPropertyForm, StateGraphRecord, TerminalValue, Truth, Verdict,
    WitnessPath, WitnessSource, DEFAULT_WITNESS_SEED, EXPLICIT_STATE,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

use crate::certificate_rejection_support::state_locus;
use crate::component_certificate::assert_written_rejection;
use crate::counter::UNLIMITED;
use crate::graph_world::{
    config_kernel_world, config_kernel_world_over, config_version, config_world, config_world_over,
    game_world, job_world, World, CAN_STILL_WIN, CONFIG_CONTRACT, DIVIDES, REACHES_THREE,
    REACHES_TWO,
};
use crate::state_graph::{no_samples, reachable, run, AB};
use crate::state_graph_certificate::{config, ranks_of, state_where, with_ranks, GUARDED};
use crate::terminal_two_models::handoff_package;

/// The method of a run under `limits` with no horizon and the default seed.
fn method(limits: ModelCheckLimits) -> StateGraphMethod {
    StateGraphMethod {
        limits,
        max_depth: None,
        seed: DEFAULT_WITNESS_SEED,
        state_constraint: false,
    }
}

/// How a test settles: the run's method, the cancellation
/// handle, and the replay result the caller hands the map.
struct Settling {
    method: StateGraphMethod,
    cancel: Cancel,
    replay: GraphReplaySettlement,
}

impl Settling {
    /// A run under `limits`, whose evidence
    /// replays as reproduced against that package.
    fn of(limits: ModelCheckLimits) -> Self {
        Self {
            method: method(limits),
            cancel: Cancel::new(),
            replay: GraphReplaySettlement::Reproduced,
        }
    }
}

/// Settle `instance` of `claim` over `world` with universe `keys` as
/// `settling` states; `replays` counts the replays the map asked for.
fn settle_with(
    world: &World,
    keys: &[&str],
    claim: &str,
    instance: &StateGraphInstanceOutcome,
    settling: &Settling,
    replays: &mut u32,
) -> StateGraphRecord {
    let subject = world.subject(keys, UNLIMITED);
    settle_state_graph(
        instance,
        &settling.method,
        &subject,
        world.claim(claim),
        &crate::fill::tcb_01_event_position_selection(&world.package),
        &settling.cancel,
        |_| {
            *replays += 1;
            Ok(GraphReplayResult {
                settlement: settling.replay.clone(),
                evaluated_predicates: Vec::new(),
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            })
        },
    )
    .expect("the fixture native construction succeeds")
}

/// Settle `instance` of `claim` over `world` with universe `keys` under
/// `limits`, against the world's own package, replaying its evidence as
/// reproduced; `replays` counts the replays the map asked for.
fn settle(
    world: &World,
    keys: &[&str],
    claim: &str,
    instance: &StateGraphInstanceOutcome,
    limits: ModelCheckLimits,
    replays: &mut u32,
) -> StateGraphRecord {
    settle_with(world, keys, claim, instance, &Settling::of(limits), replays)
}

/// One stand-in witness per initial state, for a hand-built outcome whose
/// certificate is rejected before any witness is read.
fn stand_ins(initial: u32) -> Vec<GraphWitness> {
    (0..initial)
        .map(|index| GraphWitness {
            path: ModelPath {
                initial: index,
                steps: Vec::new(),
            },
            source: WitnessSource::Explored,
        })
        .collect()
}

/// The instance's outcome with its certificate replaced by `certificate`.
fn with_certificate(
    instance: &StateGraphInstanceOutcome,
    certificate: StateGraphCertificate,
) -> StateGraphInstanceOutcome {
    let outcome = match &instance.outcome {
        StateGraphOutcome::Witnessed { paths, .. } => StateGraphOutcome::Witnessed {
            paths: paths.clone(),
            certificate,
        },
        StateGraphOutcome::Holds { .. } => StateGraphOutcome::Holds { certificate },
        other => panic!("no certificate: {other:?}"),
    };
    StateGraphInstanceOutcome {
        outcome,
        ..instance.clone()
    }
}

/// Assert `record` settles `inconclusive`, `unsettled`,
/// `CertificateRejected{rule, at}`, never `proved`.
fn assert_rejected(record: &StateGraphRecord, rule: CertificateRule, at: StateKey) {
    assert_eq!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule,
            at: CertificateLocus::ModelKey(at),
        })
    );
    assert_eq!(
        (record.label, record.basis, record.execution, record.truth),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!(record.value.category(), Category::Inconclusive);
}

/// FR-390/FR-391: the public state-graph pipeline runs the checker, sends its
/// evidence through the settlement map, and returns the corresponding
/// terminal record for each claim instance.
#[trace("FR-390-AC-3", "FR-391-AC-9")]
#[test]
fn the_state_graph_pipeline_runs_and_settles_each_instance() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let request = StateGraphRequest {
        subject: world.subject(AB, UNLIMITED),
        temporal_clock_selections: Vec::new(),
        items: vec![StateGraphItem::new(world.claim("ReachesTwo"))],
        reductions: Default::default(),
        deadlock_freedom: false,
        max_depth: None,
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        limits: no_samples(),
        workers: 1,
        seed: None,
        retained: None,
    };
    let settled =
        check_and_settle_state_graph(request, &mut graph_output_owner, &Cancel::new(), |_| {
            Ok(GraphReplayResult {
                settlement: GraphReplaySettlement::Reproduced,
                evaluated_predicates: Vec::new(),
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            })
        })
        .expect("the state-graph engine and settlement map both complete");

    assert_eq!(settled.records.len(), 1);
    assert_eq!(settled.records[0].len(), AB.len());
    assert!(settled.records[0].iter().all(|record| matches!(
        record.value,
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    )));
    assert!(settled.records[0]
        .iter()
        .all(|record| record.method == EXPLICIT_STATE));
}

/// FR-621-AC-25(k): the request's state constraint is carried into its proof
/// records, and the selector chooses q's constrained record over p's.
#[trace("TC-3219", "FR-621-AC-25")]
#[test]
fn the_state_graph_request_constraint_reaches_instance_record_selection() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let claims = "constraint AllStates using v on Config::ConfigVersion at current { self.versionNumber >= 0 }\n\
         always possible AlwaysReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n";
    let world = config_world(claims, &[(0, 0)]);
    let mut settle = |state_constraint: bool| {
        let mut request = world.request(AB, vec![world.item("AlwaysReachesTwo")], no_samples());
        if state_constraint {
            request.reductions.constraint = Some("AllStates".to_owned());
        }
        check_and_settle_state_graph(request, &mut graph_output_owner, &Cancel::new(), |_| {
            Ok(GraphReplayResult {
                settlement: GraphReplaySettlement::Reproduced,
                evaluated_predicates: Vec::new(),
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            })
        })
        .expect("the requested state-graph run settles")
        .records
        .into_iter()
        .next()
        .expect("one clause")
        .into_iter()
        .next()
        .expect("one bound record")
    };
    let p = settle(false);
    let q = settle(true);

    assert_eq!(
        p.value,
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    );
    assert_eq!(
        q.value,
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        }
    );
    assert!(!p.state_constraint, "p's request has no state constraint");
    assert!(q.state_constraint, "q's request selects AllStates");
    assert_eq!(
        combine_instance_records(&[p, q]),
        1,
        "FR-621-AC-25(k) selects q's state-constrained record"
    );
}

/// FR-167-AC-8: worker count preserves results, including the state-limit
/// frontier where only the first two successors fit.
#[trace("TC-592", "FR-167-AC-8")]
#[test]
fn state_graph_worker_counts_preserve_ordered_results() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let keys = ["a", "b", "c", "d"];
    let world = config_world_over("", REACHES_TWO, &keys, &[vec![0, 0, 0, 0]]);
    let request = || StateGraphRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject: world.subject(&keys, UNLIMITED),
        temporal_clock_selections: Vec::new(),
        items: vec![StateGraphItem::new(world.claim("ReachesTwo"))],
        reductions: Default::default(),
        deadlock_freedom: false,
        max_depth: None,
        limits: no_samples(),
        workers: 1,
        seed: None,
        retained: None,
    };
    let sequential = check_state_graph(request(), &mut graph_output_owner, &Cancel::new())
        .expect("one worker runs");
    for workers in [2, 4, 64] {
        let mut parallel = request();
        parallel.workers = workers;
        let parallel = check_state_graph(parallel, &mut graph_output_owner, &Cancel::new())
            .expect("workers run");
        assert_eq!(parallel, sequential, "{workers} workers");
    }
    let limited_request = |workers| {
        let mut limits = no_samples();
        limits.limits.max_states = 3;
        let mut request = request();
        request.limits = limits;
        request.workers = workers;
        request
    };
    let limited = check_state_graph(limited_request(1), &mut graph_output_owner, &Cancel::new())
        .expect("the one-worker state budget stops normally");
    assert_eq!(limited.graph.nodes.len(), 3);
    assert_eq!(limited.graph.edges.len(), 2);
    assert_eq!(
        limited.graph.end,
        RunEnd::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(ReachedLimit {
                limit: ModelCheckLimit::MaxStates,
                value: 3,
            }),
        }
    );
    let not_expanded: Vec<_> = limited
        .graph
        .open
        .iter()
        .filter(|(_, cause)| **cause == OpenCause::NotExpanded)
        .map(|(node, _)| node.index())
        .collect();
    assert_eq!(not_expanded, vec![0, 1, 2]);
    for workers in [2, 4, 64] {
        let parallel = check_state_graph(
            limited_request(workers),
            &mut graph_output_owner,
            &Cancel::new(),
        )
        .expect("the parallel state budget stops normally");
        assert_eq!(
            parallel, limited,
            "{workers} workers preserve the stop frontier"
        );
    }
    let mut zero = request();
    zero.workers = 0;
    assert!(matches!(
        check_state_graph(zero, &mut graph_output_owner, &Cancel::new()),
        Err(fsl_analyze::model_check::ModelCheckRefusal::Workers)
    ));
}

#[test]
#[trace("FR-1046-AC-7")]
fn a_state_graph_replay_allocation_stops_before_the_next_real_instance() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let request = || StateGraphRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        subject: world.subject(AB, UNLIMITED),
        temporal_clock_selections: Vec::new(),
        items: vec![StateGraphItem::new(world.claim("ReachesTwo"))],
        reductions: Default::default(),
        deadlock_freedom: false,
        max_depth: None,
        limits: no_samples(),
        workers: 1,
        seed: None,
        retained: None,
    };
    let baseline = run(request());
    assert_eq!(baseline.items[0].len(), 2, "two actual native instances");
    let calls = std::cell::Cell::new(0);
    let error = check_and_settle_state_graph(
        request(),
        &mut graph_output_owner,
        &Cancel::new(),
        |instance| {
            assert!(instance.over.is_some(), "a real population instance");
            calls.set(calls.get() + 1);
            Err(crate::model_settle_support::allocation_refusal(7333))
        },
    )
    .unwrap_err();
    assert_eq!(
        calls.get(),
        1,
        "no settlement or replay of the second instance after allocation failure"
    );
    let fsl_analyze::model_check::StateGraphPipelineRefusal::Engine(
        fsl_analyze::model_check::ModelCheckRefusal::Admission(failure),
    ) = error
    else {
        panic!("preserved resource admission")
    };
    let fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) = *failure else {
        panic!("allocation incomplete")
    };
    assert_eq!(
        record.catalog,
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    assert_eq!(
        record.fields,
        BTreeMap::from([("requested", "7333".to_owned())])
    );
}

/// FR-621's retained graph resolves an independent claim's identity. A
/// configured hyper clause still needs its own clock rows, as strict
/// package emission does (FR-337).
#[trace("FR-621-AC-31", "FR-337-AC-20")]
#[test]
fn identity_lookup_preserves_ids_without_admitting_missing_clock_selections() {
    let world = crate::graph_world::temporal_config_world();
    let claim = world.claim("ReachesTwo");
    let mut selections = crate::fill::tcb_01_event_position_selection(&world.package);
    let hyper = &world.package.graph().hyper_clauses()[0];
    // FR-640: a hyper clause is configured per quantified trace, so its
    // selection names the trace it serves.
    for quantifier in hyper.quantifiers() {
        let mut selection = fsl_package::TemporalClockSelection::new(
            world.package.graph().source().clone(),
            hyper.span(),
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "test-hyper-events".into(),
            },
        );
        selection.trace = Some(quantifier.variable.as_str().into());
        selections.push(selection);
    }

    assert!(matches!(
        fsl_package::emit_checked_with_temporal_selections(
            &world.package,
            &[],
            EmitLimits::fixture(),
        ),
        Err(fsl_package::EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    let without_selection = StateGraphIdentity::resolve(
        &world.package,
        world.packages(),
        claim,
        &[],
        &Cancel::new(),
        EmitLimits::fixture(),
    )
    .expect("the retained graph supplies identity without clock admission");

    let selected_readback = StateGraphIdentity::resolve(
        &world.package,
        world.packages(),
        claim,
        &selections,
        &Cancel::new(),
        EmitLimits::fixture(),
    )
    .expect("explicit selections permit complete identity read-back");
    assert_eq!(without_selection, selected_readback);

    let without_selection = HyperIdentity::resolve(
        &world.package,
        world.packages(),
        hyper,
        &[],
        &Cancel::new(),
        EmitLimits::fixture(),
    )
    .expect_err("the configured hyper clause still needs its own clock rows");
    assert!(
        format!("{without_selection}").contains("no selected clock configuration"),
        "unexpected refusal: {without_selection:?}"
    );
    HyperIdentity::resolve(
        &world.package,
        world.packages(),
        hyper,
        &selections,
        &Cancel::new(),
        EmitLimits::fixture(),
    )
    .expect("explicit selections permit complete hyper identity read-back");
    // Identity lookup has not supplied the absent clock rows to strict emission.
    assert!(matches!(
        fsl_package::emit_checked_with_temporal_selections(
            &world.package,
            &[],
            EmitLimits::fixture(),
        ),
        Err(fsl_package::EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    fsl_package::emit_checked_with_temporal_selections(
        &world.package,
        &selections,
        EmitLimits::fixture(),
    )
    .expect("the explicit temporal and hyper trace rows permit strict emission");
}

/// The identity a lookup finds on a held strict read of the package's own
/// emission is the one the lookup finds on its own read-back, for a temporal
/// clause, a state-graph claim and a hyper clause. Tagged for the temporal
/// clause's resolution only: it does not assert the triples FR-410-AC-3 and
/// FR-488-AC-14 state. A run lends its read only
/// for the same package, clock selections and limits: otherwise the lookup
/// reads back and a caller `i2.*` bound still refuses, and a cancelled handle
/// stops either path.
#[trace("TC-1079", "FR-337-AC-5")]
#[test]
fn a_held_strict_read_resolves_the_same_identities_as_a_read_back() {
    let world = crate::graph_world::temporal_config_world();
    let claim = world.claim("ReachesTwo");
    let package = &world.package;
    let temporal = package.graph().temporal_clauses()[0].clause();
    let hyper = &package.graph().hyper_clauses()[0];
    let mut selections = crate::fill::tcb_01_event_position_selection(package);
    for quantifier in hyper.quantifiers() {
        let mut selection = fsl_package::TemporalClockSelection::new(
            package.graph().source().clone(),
            hyper.span(),
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "test-hyper-events".into(),
            },
        );
        selection.trace = Some(quantifier.variable.as_str().into());
        selections.push(selection);
    }
    let emit = EmitLimits::fixture();
    let emission = fsl_package::emit_checked_with_temporal_selections(package, &selections, emit)
        .expect("the package emits");
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        fsl_semantics::library::LibraryName::new(package.graph().package_name())
            .expect("the package name is a library name"),
        world.packages(),
        emit.read_limits(),
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the emission reads back");
    let cancel = Cancel::new();

    let clause_read_back = ClauseIdentity::resolve(
        package,
        world.packages(),
        temporal,
        &selections,
        &cancel,
        emit,
    )
    .expect("the temporal clause resolves");
    assert_eq!(
        ClauseIdentity::resolve_in(package, &read, temporal),
        Ok(clause_read_back.clone())
    );
    assert_eq!(
        StateGraphIdentity::resolve_in(&read, claim),
        StateGraphIdentity::resolve(package, world.packages(), claim, &selections, &cancel, emit,)
    );
    assert_eq!(
        HyperIdentity::resolve_in(package, &read, hyper),
        HyperIdentity::resolve(package, world.packages(), hyper, &selections, &cancel, emit,)
    );

    let packages = world.packages();
    let held = fsl_package::SourceRead::new(&read, packages, &selections);
    assert!(held
        .admitted_for(package, packages, &selections, emit)
        .is_some());
    assert!(held.admitted_for(package, packages, &[], emit).is_none());
    let size = emission.package().bytes().len();
    let under = EmitLimits::fixture().with_read(fsl_package::V2ReadLimits {
        artifact_bytes: size - 1,
        ..emit.read_limits()
    });
    assert!(held
        .admitted_for(package, packages, &selections, under)
        .is_none());

    let mut subject = world.subject(&["a"], UNLIMITED);
    subject.simulation.input.source_read = Some(held);
    let resolve = |simulation: &_, cancel: &Cancel| {
        ClauseIdentity::resolve_for_run(simulation, package, temporal, &selections, cancel)
    };
    subject.simulation.emit = emit;
    let reads = fsl_package::test_support::strict_read_count();
    assert_eq!(resolve(&subject.simulation, &cancel), Ok(clause_read_back));
    assert_eq!(fsl_package::test_support::strict_read_count(), reads);
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    assert!(matches!(
        resolve(&subject.simulation, &cancelled),
        Err(ClauseRootRefusal::Cancelled(_))
    ));
    subject.simulation.emit = under;
    assert!(matches!(
        resolve(&subject.simulation, &cancel),
        Err(ClauseRootRefusal::Limit(limit))
            if limit.setting() == fsl_foundation::Setting::I2InputBytes
    ));
}

/// FR-169-AC-17 (TC-594 step 7): the state-graph engine's reduced outcomes
/// flow through settlement. Symmetry's `always possible` result carries no
/// witness and needs no replay; POR's `possible` result carries concrete
/// paths, each of which is replayed before the reduced proof settles.
#[trace("TC-594", "FR-169-AC-17")]
#[test]
fn engine_reduced_outcomes_settle_and_replay_their_evidence() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let symmetric = crate::graph_world::symmetric_config_world_over(
        "",
        "always possible AlwaysReachesTwo using v over (c: Config::ConfigVersion) { c.versionNumber = 2 }\n",
        &["a", "b", "c"],
        &[vec![0, 0, 0]],
    );
    let mut symmetric_request = symmetric.request(
        &["a", "b", "c"],
        vec![symmetric.item("AlwaysReachesTwo")],
        no_samples(),
    );
    symmetric_request
        .reductions
        .symmetry
        .push(fsl_route::reductions::SymmetryDeclaration {
            population: filament_checked::key::DeclarationKey {
                package: "test/config".to_owned(),
                node: "ix://test/config/config_history".to_owned(),
            },
            classes: vec![vec!["a".to_owned(), "b".to_owned(), "c".to_owned()]],
        });

    let symmetric_result = check_and_settle_state_graph(
        symmetric_request,
        &mut graph_output_owner,
        &Cancel::new(),
        |_| panic!("a reduced symmetry proof has no evidence to replay"),
    )
    .expect("symmetry engine and settlement complete");
    let symmetric_instance = &symmetric_result.run.items[0][0];
    let StateGraphOutcome::HoldsReduced {
        reductions,
        witnesses: None,
    } = &symmetric_instance.outcome
    else {
        panic!("the engine emits the expected reduced symmetry result")
    };
    let [AppliedReduction::Symmetry {
        groups,
        orbit,
        stabiliser,
    }] = reductions.as_slice()
    else {
        panic!("symmetry is the applied reduction: {reductions:?}")
    };
    assert_eq!(groups[0].keys, ["a", "b", "c"]);
    assert_eq!(
        orbit.iter().map(String::as_str).collect::<Vec<_>>(),
        ["a", "b", "c"]
    );
    assert_eq!(
        stabiliser
            .iter()
            .map(|class| class.keys.iter().map(String::as_str).collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        [vec!["a"], vec!["b", "c"]]
    );
    assert_eq!(
        symmetric_result.records[0][0].value,
        TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            certification: Certification::Uncertified,
        }
    );
    assert_eq!(
        symmetric_result.records[0][0].basis,
        SettlementBasis::ClosedScope
    );

    let exhaustive_request = symmetric.request(
        &["a", "b", "c"],
        vec![symmetric.item("AlwaysReachesTwo")],
        no_samples(),
    );
    let exhaustive = check_and_settle_state_graph(
        exhaustive_request,
        &mut graph_output_owner,
        &Cancel::new(),
        |_| panic!("an exhaustive Holds proof carries no replay evidence"),
    )
    .expect("unreduced engine and certificate settlement complete");
    assert!(matches!(
        exhaustive.run.items[0][0].outcome,
        StateGraphOutcome::Holds { .. }
    ));
    assert_eq!(
        exhaustive.records[0][0].value,
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    );

    let por = crate::graph_world::por_reachestwo_world();
    let binding = ModelInstance {
        population: filament_checked::key::DeclarationKey {
            package: "test/por".to_owned(),
            node: "ix://test/por/counters".to_owned(),
        },
        key: "a".to_owned(),
    };
    let mut por_request = por.request(
        &["a", "b", "c"],
        vec![StateGraphItem::for_binding(
            por.claim("ReachesTwo"),
            binding.clone(),
        )],
        no_samples(),
    );
    por_request.reductions.partial_order = true;
    let mut replayed_paths = Vec::new();
    let por_result = check_and_settle_state_graph(
        por_request,
        &mut graph_output_owner,
        &Cancel::new(),
        |instance| {
            let StateGraphOutcome::HoldsReduced {
                witnesses: Some(paths),
                ..
            } = &instance.outcome
            else {
                panic!("the engine emits a reduced POR witness")
            };
            for witness in paths {
                let replay = por.replay_witness(
                    por.claim("ReachesTwo"),
                    Some(binding.clone()),
                    witness.path.clone(),
                    witness.source.clone(),
                    &["a", "b", "c"],
                );
                assert_eq!(
                    replay.settlement,
                    GraphReplaySettlement::Reproduced,
                    "every concrete POR path replays against the unreduced subject"
                );
                assert_eq!(
                    replay.evaluated_predicates,
                    [(fsl_semantics::check::PredicateRole::Target, true)]
                );
                replayed_paths.push(witness.path.clone());
            }
            Ok(GraphReplayResult {
                settlement: GraphReplaySettlement::Reproduced,
                evaluated_predicates: vec![(fsl_semantics::check::PredicateRole::Target, true)],
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            })
        },
    )
    .expect("POR engine, replay, and settlement complete");
    let por_instance = &por_result.run.items[0][0];
    let StateGraphOutcome::HoldsReduced {
        reductions,
        witnesses: Some(paths),
    } = &por_instance.outcome
    else {
        panic!("the engine emits the expected POR result with witnesses")
    };
    assert_eq!(paths.len(), 1);
    assert_eq!(
        replayed_paths,
        paths.iter().map(|w| w.path.clone()).collect::<Vec<_>>()
    );
    assert_eq!(
        reductions,
        &[AppliedReduction::PartialOrder {
            proviso: fsl_replay::Proviso::BreadthFirstRevisit,
        }]
    );
    assert_eq!(
        por_result.records[0][0].value,
        TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            certification: Certification::Uncertified,
        }
    );
    assert_eq!(por_result.records[0][0].basis, SettlementBasis::ClosedScope);
}

/// FR-167-AC-4 and FR-169-AC-9: the public check-and-settle pipeline returns
/// a selected non-preserving reduction without expanding or invoking replay.
#[trace("TC-592", "FR-167-AC-4", "FR-169-AC-9")]
#[test]
fn the_pipeline_settles_non_preserving_reduction_before_expansion() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = job_world(false, false);
    let mut request = world.request(&["j"], vec![world.item("InOneWay")], no_samples());
    request.reductions.partial_order = true;

    let settled =
        check_and_settle_state_graph(request, &mut graph_output_owner, &Cancel::new(), |_| {
            panic!("a refusal before exploration has no evidence to replay")
        })
        .expect("the request is settled");
    assert!(settled.run.graph.nodes.is_empty());
    assert!(matches!(
        settled.records[0][0].value,
        TerminalValue::Inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::PartialOrder,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        })
    ));
}

/// FR-169-AC-9 (settlement half): `ReachesTwo` for `c = a` under default
/// limits returns `Witnessed`; once `check_state_graph` accepts its
/// certificate and its witness replays, it settles `proved`,
/// `decisive-witness`, `Proved{Witness{sources}, Certified}`, success, each
/// source the sampled walk of its initial state, written `witnessed` with
/// each walk's seed and trace index, and its record names exploration,
/// the seed and the walks drawn. §7.2's `CanStillWin` `from (x.phase !=
/// Lost)` and §7.3's sequenced `InOneWay` settle `proved`, `closed-scope`,
/// `Proved{Exhaustive, Certified}` with nothing replayed.
#[trace("TC-643", "FR-169-AC-9")]
#[test]
fn accepted_certificates_settle_proved_certified() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let limits = ModelCheckLimits::default();
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], limits));
    let instance = &result.items[0][0];
    let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let sampled: Vec<WitnessSource> = instance
        .sampled
        .iter()
        .map(|witness| witness.as_ref().expect("a sampled witness").source.clone())
        .collect();
    assert_eq!(sampled.len(), 1);
    assert_eq!(
        paths
            .iter()
            .map(|witness| witness.source.clone())
            .collect::<Vec<_>>(),
        sampled
    );
    let mut replays = 0;
    let record = settle(&world, AB, "ReachesTwo", instance, limits, &mut replays);
    assert_eq!(replays, 1, "the witness is replayed once");
    assert_eq!(
        record.value,
        TerminalValue::Proved {
            basis: ProofBasis::Witness {
                sources: sampled.clone(),
            },
            certification: Certification::Certified,
        }
    );
    assert_eq!(
        (record.label, record.basis, record.execution, record.truth),
        (
            ResultLabel::Proved,
            SettlementBasis::DecisiveWitness,
            Execution::Completed,
            Truth::Satisfied
        )
    );
    assert_eq!(record.value.category(), Category::Success);
    let WitnessSource::Sampled(provenance) = &sampled[0] else {
        panic!("sampled: {sampled:?}");
    };
    let TerminalValue::Proved { basis, .. } = &record.value else {
        panic!("proved");
    };
    assert_eq!(
        serde_json::to_value(basis).expect("serializes"),
        serde_json::json!({
            "type": "witnessed",
            "sources": [{
                "type": "sampled",
                "seed": provenance.seed.to_string(),
                "trace_index": provenance.trace.to_string(),
            }],
        })
    );
    assert_eq!(record.method, EXPLICIT_STATE);
    assert_eq!(
        (record.seed, record.witness_samples, record.max_depth),
        (DEFAULT_WITNESS_SEED, limits.witness_samples, None)
    );
    assert_eq!(record.limits, limits.used());

    let exhaustive = TerminalValue::Proved {
        basis: ProofBasis::Exhaustive,
        certification: Certification::Certified,
    };
    let game = game_world(false, false, GUARDED);
    let result = run(game.request(&["g"], vec![game.item("Guarded")], no_samples()));
    let mut replays = 0;
    let record = settle(
        &game,
        &["g"],
        "Guarded",
        &result.items[0][0],
        no_samples(),
        &mut replays,
    );
    assert_eq!(record.value, exhaustive);
    assert_eq!(
        (record.label, record.basis),
        (ResultLabel::Proved, SettlementBasis::ClosedScope)
    );

    let job = job_world(true, false);
    let result = run(job.request(&["j"], vec![job.item("InOneWay")], no_samples()));
    let record = settle(
        &job,
        &["j"],
        "InOneWay",
        &result.items[0][0],
        no_samples(),
        &mut replays,
    );
    assert_eq!(record.value, exhaustive);
    assert_eq!(record.basis, SettlementBasis::ClosedScope);
    assert_eq!(replays, 0, "a `Holds` outcome carries no evidence");
}

/// FR-169-AC-9: a reduced state-graph proof keeps its reduction provenance
/// and is never reported as a certified exhaustive proof.
#[trace("FR-169-AC-6", "FR-169-AC-9", "FR-621-AC-37")]
#[test]
fn a_reduced_holds_outcome_settles_uncertified_with_its_reductions() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    assert!(matches!(
        instance.outcome,
        StateGraphOutcome::Witnessed { .. }
    ));
    let reductions = vec![AppliedReduction::PartialOrder {
        proviso: fsl_replay::Proviso::BreadthFirstRevisit,
    }];
    let reduced = StateGraphInstanceOutcome {
        outcome: StateGraphOutcome::HoldsReduced {
            reductions: reductions.clone(),
            witnesses: None,
        },
        ..instance.clone()
    };

    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &reduced,
        no_samples(),
        &mut replays,
    );

    assert_eq!(
        record.value,
        TerminalValue::Proved {
            basis: ProofBasis::Reduced { reductions },
            certification: Certification::Uncertified,
        }
    );
    assert_eq!(record.basis, SettlementBasis::ClosedScope);
    assert_eq!(replays, 0, "a reduced proof carries no replayed witness");

    let wire = serde_json::to_value(fsl_replay::OutcomeItem::from_state_graph(
        fsl_foundation::RequestIndex::new(3),
        &record,
    ))
    .expect("the state-graph terminal record writes");
    assert_eq!(wire["request_index"], 3);
    let accounting = &wire["accounting"];
    assert_eq!(accounting["method"], "exploration");
    assert!(accounting.get("max_depth").is_none());
    assert_eq!(accounting["seed"], record.seed.to_string());
    assert_eq!(accounting["witness_samples"], record.witness_samples);
    for (limit, value) in record.limits {
        assert_eq!(accounting["limits"][limit.as_str()], value);
    }
}

/// FR-169-AC-9: a state-graph reduction rejected by its preservation table
/// settles with the state-graph form and reduction named on the cause.
#[trace("FR-169-AC-9")]
#[test]
fn a_non_preserving_state_graph_reduction_settles_with_its_form() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    let rejected = StateGraphInstanceOutcome {
        outcome: StateGraphOutcome::ReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::Symmetry,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        },
        ..instance.clone()
    };

    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &rejected,
        no_samples(),
        &mut replays,
    );

    assert_eq!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::Symmetry,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        })
    );
    assert_eq!(replays, 0, "a refused reduction has no evidence to replay");
}

/// FR-169-AC-10 (settlement half): AC-9's `ReachesTwo` outcome with its
/// certificate altered settles `inconclusive`, `CertificateRejected{rule,
/// at}`, never `proved`, and its witness is never replayed: `(2, 2)`
/// removed (`SuccessorMissing` at the first of `(1, 2)` and `(2, 1)`), the
/// rank of `(1, 0)` changed to 2 (`RankBroken` at `(0, 0)`), `(0, 0)`
/// unranked (`RankMissing` at `(0, 0)`); with `max_states` 2 it settles
/// `failed`, `resource-incomplete`, `Incomplete(LimitReached)`, naming
/// `max_states` and 2.
#[trace("TC-644", "FR-169-AC-10")]
#[test]
fn altered_rank_certificates_never_settle_proved() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    let StateGraphOutcome::Witnessed { certificate, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let ranks = ranks_of(certificate);
    let mut replays = 0;
    let mut settled = |certificate: StateGraphCertificate, limits| {
        settle(
            &world,
            AB,
            "ReachesTwo",
            &with_certificate(instance, certificate),
            limits,
            &mut replays,
        )
    };

    let removed = config(&world, 2, 2);
    let closure = certificate
        .closure
        .iter()
        .filter(|&state| *state != removed)
        .cloned()
        .collect();
    assert_rejected(
        &settled(with_ranks(closure, &ranks), no_samples()),
        CertificateRule::SuccessorMissing,
        config(&world, 1, 2).min(config(&world, 2, 1)),
    );

    let mut changed = ranks.clone();
    changed.insert(config(&world, 1, 0), 2);
    assert_rejected(
        &settled(
            with_ranks(certificate.closure.clone(), &changed),
            no_samples(),
        ),
        CertificateRule::RankBroken,
        config(&world, 0, 0),
    );

    let mut unranked = ranks.clone();
    unranked.remove(&config(&world, 0, 0));
    assert_rejected(
        &settled(
            with_ranks(certificate.closure.clone(), &unranked),
            no_samples(),
        ),
        CertificateRule::RankMissing,
        config(&world, 0, 0),
    );

    let mut limits = no_samples();
    limits.limits.max_states = 2;
    let stopped = settled(certificate.clone(), limits);
    assert_eq!(
        stopped.value,
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None,
        })
    );
    assert_eq!(
        (
            stopped.label,
            stopped.basis,
            stopped.execution,
            stopped.truth
        ),
        (
            ResultLabel::Failed,
            SettlementBasis::Unavailable,
            Execution::ResourceIncomplete,
            Truth::Unavailable
        )
    );
    assert_eq!(stopped.value.category(), Category::Incomplete);
    let reached = stopped.limit_reached.expect("the record names its limit");
    assert_eq!(
        (reached.limit.setting(), reached.value),
        ("model_check.max_states", 2)
    );
    assert_eq!(replays, 0, "no witness of a rejected certificate replays");
}

/// FR-169-AC-10 (settlement half): a hand-built `Witnessed` outcome for
/// FR-168-AC-5's `Divides` whose certificate lists all 9 states settles
/// `CertificateRejected{PredicateUndefined, at}` at the first, in
/// certificate order, of the states where `va = 2`; §7.3's `InOneWay`
/// over the unsequenced job with every count 1 settles
/// `CertificateRejected{CountBroken, at}` at `000`, and the sequenced
/// certificate with its order reversed `CertificateRejected{OrderBroken,
/// at}` at the first node other than `to`. None settles `proved`.
#[trace("TC-644", "FR-169-AC-10")]
#[test]
fn undefined_and_altered_count_certificates_never_settle_proved() {
    let world = config_kernel_world(DIVIDES, &[(0, 0)]);
    let states = reachable(&world, AB).0;
    let va = |state: &ModelSimState| world.value(state, "a", "versionNumber");
    let ranks: BTreeMap<StateKey, u32> = states
        .iter()
        .map(|(state_key, state)| {
            (
                state_key.clone(),
                [1, 0, 2][usize::try_from(va(state)).expect("fits")],
            )
        })
        .collect();
    let first_undefined = states
        .iter()
        .find(|(_, state)| va(state) == 2)
        .map(|(state_key, _)| state_key.clone())
        .expect("a state with va = 2");
    let hand_built = StateGraphInstanceOutcome {
        over: Some(world.reference("a")),
        outcome: StateGraphOutcome::Witnessed {
            paths: stand_ins(1),
            certificate: with_ranks(states.keys().cloned().collect(), &ranks),
        },
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    };
    let mut replays = 0;
    assert_rejected(
        &settle(
            &world,
            AB,
            "Divides",
            &hand_built,
            no_samples(),
            &mut replays,
        ),
        CertificateRule::PredicateUndefined,
        first_undefined,
    );

    let unsequenced = job_world(false, false);
    let flags = |state: &ModelSimState| {
        (
            unsequenced.value(state, "j", "a"),
            unsequenced.value(state, "j", "b"),
            unsequenced.value(state, "j", "done"),
        )
    };
    let states = reachable(&unsequenced, &["j"]).0;
    let order = |state: &ModelSimState| match flags(state) {
        (1, 1, 1) => 0,
        (1, 1, 0) => 1,
        (1, 0, 0) => 2,
        (0, 1, 0) => 3,
        (0, 0, 0) => 4,
        other => panic!("unreachable {other:?}"),
    };
    let all_one = StateGraphInstanceOutcome {
        over: Some(unsequenced.reference("j")),
        outcome: StateGraphOutcome::Holds {
            certificate: StateGraphCertificate {
                closure: states.keys().cloned().collect(),
                ranks: Vec::new(),
                counts: states
                    .values()
                    .enumerate()
                    .map(|(index, state)| (u64::try_from(index).expect("fits"), 1, order(state)))
                    .collect(),
            },
        },
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    };
    assert_rejected(
        &settle(
            &unsequenced,
            &["j"],
            "InOneWay",
            &all_one,
            no_samples(),
            &mut replays,
        ),
        CertificateRule::CountBroken,
        state_where(&unsequenced, &["j"], |state| flags(state) == (0, 0, 0)),
    );

    let sequenced = job_world(true, false);
    let result = run(sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()));
    let instance = &result.items[0][0];
    let StateGraphOutcome::Holds { certificate } = &instance.outcome else {
        panic!("holds: {:?}", instance.outcome);
    };
    let last = certificate
        .counts
        .iter()
        .map(|(_, _, order)| *order)
        .max()
        .expect("counts");
    let mut reversed = certificate.clone();
    for entry in &mut reversed.counts {
        entry.2 = last - entry.2;
    }
    let first_not_to = reachable(&sequenced, &["j"])
        .0
        .into_iter()
        .find(|(_, state)| sequenced.value(state, "j", "done") == 0)
        .map(|(state_key, _)| state_key)
        .expect("a node other than `to`");
    assert_rejected(
        &settle(
            &sequenced,
            &["j"],
            "InOneWay",
            &with_certificate(instance, reversed),
            no_samples(),
            &mut replays,
        ),
        CertificateRule::OrderBroken,
        first_not_to,
    );
    assert_eq!(replays, 0);
}

/// FR-169-AC-11 (settlement half): §7.1's subject with universe `{a}`,
/// initial `va = 0` and TC-592's guard, with a hand-built `Witnessed`
/// certificate of its 3 states ranked 2, 1 and 0 for `ReachesTwo`, settles
/// `inconclusive`, `CertificateRejected{BadState, at}` at `va = 2`, never
/// `proved`.
#[trace("TC-644", "FR-169-AC-11")]
#[test]
fn a_bad_state_certificate_settles_certificate_rejected() {
    let world = config_kernel_world_over(
        "pre Guard using v on Config::ConfigVersion::attemptUpdate { \
         quotient(2 - self.versionNumber) >= 1 }\n",
        REACHES_TWO,
        &["a"],
        &[vec![0]],
    );
    let states = reachable(&world, &["a"]).0;
    let va = |value| {
        state_where(&world, &["a"], |state| {
            world.value(state, "a", "versionNumber") == value
        })
    };
    let ranks = BTreeMap::from([(va(0), 2), (va(1), 1), (va(2), 0)]);
    let instance = StateGraphInstanceOutcome {
        over: Some(world.reference("a")),
        outcome: StateGraphOutcome::Witnessed {
            paths: stand_ins(1),
            certificate: with_ranks(states.keys().cloned().collect(), &ranks),
        },
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    };
    let mut replays = 0;
    assert_rejected(
        &settle(
            &world,
            &["a"],
            "ReachesTwo",
            &instance,
            no_samples(),
            &mut replays,
        ),
        CertificateRule::BadState,
        va(2),
    );
    assert_eq!(replays, 0);
}

/// FR-169-AC-8: FR-168-AC-8's `WitnessedUnchecked` outcome (`ReachesTwo`,
/// default `witness_samples`, `max_states` 2) settles `inconclusive`,
/// `unsettled`, `Inconclusive(WellDefinednessUnchecked{sources})` with its
/// `Sampled` sources once they replay, naming `max_states` and 2 and the
/// run's end, never `proved`; its `NoDecision` variant with
/// `witness_samples` 0 settles `failed`, `resource-incomplete`,
/// `Incomplete(LimitReached{MaxStates, 2})`, replaying nothing.
#[trace("TC-614", "FR-169-AC-8")]
#[test]
fn a_stopped_run_with_witnesses_settles_well_definedness_unchecked() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let reached = ReachedLimit {
        limit: ModelCheckLimit::MaxStates,
        value: 2,
    };
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2;
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], limits));
    let instance = &result.items[0][0];
    let StateGraphOutcome::WitnessedUnchecked { paths, end, .. } = &instance.outcome else {
        panic!("unchecked: {:?}", instance.outcome);
    };
    let sources: Vec<WitnessSource> = paths.iter().map(|path| path.source.clone()).collect();
    assert!(matches!(sources[..], [WitnessSource::Sampled(_)]));
    let mut replays = 0;
    let record = settle(&world, AB, "ReachesTwo", instance, limits, &mut replays);
    assert_eq!(replays, 1);
    assert_eq!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::WellDefinednessUnchecked { sources })
    );
    assert_eq!(
        (record.label, record.basis, record.execution, record.truth),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!(record.limit_reached, Some(reached));
    assert_eq!(record.end.as_ref(), Some(end));

    limits.witness_samples = 0;
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], limits));
    let instance = &result.items[0][0];
    assert!(
        matches!(instance.outcome, StateGraphOutcome::NoDecision { .. }),
        "{:?}",
        instance.outcome
    );
    let record = settle(&world, AB, "ReachesTwo", instance, limits, &mut replays);
    assert_eq!(replays, 1, "`NoDecision` carries no evidence");
    assert_eq!(
        record.value,
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None,
        })
    );
    assert_eq!(
        (record.label, record.execution),
        (ResultLabel::Failed, Execution::ResourceIncomplete)
    );
    assert_eq!(record.limit_reached, Some(reached));
}

/// Assert `record` settles `refuted` on `basis`, category violation.
fn assert_refuted(record: &StateGraphRecord, basis: SettlementBasis) {
    assert_eq!(record.value, TerminalValue::Refuted);
    assert_eq!(
        (record.label, record.basis, record.execution, record.truth),
        (
            ResultLabel::Refuted,
            basis,
            Execution::Completed,
            Truth::Violated
        )
    );
    assert_eq!(record.value.category(), Category::Violation);
}

/// FR-169-AC-1, AC-2: `ReachesTwo` with `witness_samples` 0 settles
/// `proved`, `decisive-witness`, `Proved{Witness{[Explored]}, Certified}`,
/// success, its record naming 0 walks; `ReachesThree` returns `Trapped` and
/// settles `refuted`, `closed-scope`, violation (V-10), only after its trap
/// replays.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-2")]
#[test]
fn an_explored_witness_proves_and_a_replayed_trap_refutes() {
    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &result.items[0][0],
        no_samples(),
        &mut replays,
    );
    assert_eq!(
        record.value,
        TerminalValue::Proved {
            basis: ProofBasis::Witness {
                sources: vec![WitnessSource::Explored],
            },
            certification: Certification::Certified,
        }
    );
    assert_eq!(record.basis, SettlementBasis::DecisiveWitness);
    assert_eq!(record.value.category(), Category::Success);
    assert_eq!((record.witness_samples, record.walks_stopped), (0, 0));

    let result = run(world.request(AB, vec![world.item("ReachesThree")], no_samples()));
    let trapped = &result.items[0][0];
    assert!(matches!(trapped.outcome, StateGraphOutcome::Trapped { .. }));
    let record = settle(
        &world,
        AB,
        "ReachesThree",
        trapped,
        no_samples(),
        &mut replays,
    );
    assert_refuted(&record, SettlementBasis::ClosedScope);
    assert_eq!(replays, 2, "the witness and the trap each replay once");
}

/// FR-169-AC-1, AC-3: §7.2's `CanStillWin` returns `Trapped` at `Lost` and
/// settles `refuted`, `closed-scope` (V-10); §7.3's `InOneWay` over the
/// unsequenced job returns `PathPair` and settles `refuted`,
/// `decisive-counterexample` (V-4), each after its evidence replays.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-3")]
#[test]
fn a_replayed_trap_and_path_pair_refute() {
    let game = game_world(false, false, CAN_STILL_WIN);
    let result = run(game.request(&["g"], vec![game.item("CanStillWin")], no_samples()));
    let trapped = &result.items[0][0];
    assert!(matches!(trapped.outcome, StateGraphOutcome::Trapped { .. }));
    let mut replays = 0;
    assert_refuted(
        &settle(
            &game,
            &["g"],
            "CanStillWin",
            trapped,
            no_samples(),
            &mut replays,
        ),
        SettlementBasis::ClosedScope,
    );

    let job = job_world(false, false);
    let result = run(job.request(&["j"], vec![job.item("InOneWay")], no_samples()));
    let pair = &result.items[0][0];
    assert!(matches!(pair.outcome, StateGraphOutcome::PathPair { .. }));
    assert_refuted(
        &settle(&job, &["j"], "InOneWay", pair, no_samples(), &mut replays),
        SettlementBasis::DecisiveCounterexample,
    );
    assert_eq!(replays, 2);
}

/// FR-169-AC-1, AC-4: FR-168-AC-4's game under horizon 3: the trap at
/// `Lost` settles `refuted` (V-10), and `Fifty`'s `NoDecision` settles
/// `inconclusive`, `BoundReached{depth: 3}`, execution `completed`, truth
/// `pending`, the record stating horizon 3 as a method parameter and no
/// limit reached. A run `max_states` stopped settles `incomplete`,
/// `LimitReached`, naming `max_states`; an undecided node with no decisive
/// evidence settles `inconclusive`, `UndecidedSuccessor`; a subject with no
/// initial state settles `inconclusive`, `NoInitialState`.
///
/// The undecided node is a refused guard: §7.1's `Advance` steps
/// `versionNumber` through 0, 1 and 2, and `Guard` calls `narrow`, whose
/// result type `Int[0, 2]` refuses `narrow(3)`. At `versionNumber = 2` the
/// guard is refused, no conjunction is false and none has no value, so that
/// node's successor stays unknown (FR-187-AC-8, ADR-018 V-6): `ReachesThree`
/// has no witness and no trap, and the run ends `NoDecision` with
/// `UndecidedSuccessor`. A guard with no value
/// instead refutes the item (FR-187-AC-7, ADR-018 UE-6), which `ue6_routes`
/// asserts.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-4")]
#[test]
fn horizon_limit_undecided_and_empty_runs_settle_their_rows() {
    let body = format!(
        "{CAN_STILL_WIN}possible Fifty using v over (x: G::Game) {{ x.phase = 3 and x.n = 50 }}\n"
    );
    let game = game_world(true, false, &body);
    let mut request = game.request(
        &["g"],
        vec![game.item("CanStillWin"), game.item("Fifty")],
        no_samples(),
    );
    request.max_depth = Some(3);
    let result = run(request);
    let horizon = Settling {
        method: StateGraphMethod {
            max_depth: Some(3),
            state_constraint: false,
            ..method(no_samples())
        },
        ..Settling::of(no_samples())
    };
    let mut replays = 0;
    let trap = settle_with(
        &game,
        &["g"],
        "CanStillWin",
        &result.items[0][0],
        &horizon,
        &mut replays,
    );
    assert_refuted(&trap, SettlementBasis::ClosedScope);
    let bound = settle_with(
        &game,
        &["g"],
        "Fifty",
        &result.items[1][0],
        &horizon,
        &mut replays,
    );
    assert_eq!(
        bound.value,
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 3 })
    );
    assert_eq!(
        (bound.label, bound.basis, bound.execution, bound.truth),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!((bound.max_depth, bound.limit_reached), (Some(3), None));
    assert_eq!(bound.limits, no_samples().used());

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut limits = no_samples();
    limits.limits.max_states = 2;
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], limits));
    let stopped = settle(
        &world,
        AB,
        "ReachesTwo",
        &result.items[0][0],
        limits,
        &mut replays,
    );
    assert_eq!(
        stopped.value,
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 2,
            required: None,
        })
    );
    assert_eq!(
        stopped.limit_reached.map(|reached| reached.limit.setting()),
        Some("model_check.max_states")
    );

    let guarded = config_kernel_world_over(
        "function narrow using v(n: Integer): Int[0, 2] pure { n }\n\
         pre Guard using v on Config::ConfigVersion::attemptUpdate { \
         narrow(self.versionNumber + 1) >= 0 }\n",
        REACHES_THREE,
        &["a"],
        &[vec![0]],
    );
    let result = run(guarded.request(&["a"], vec![guarded.item("ReachesThree")], no_samples()));
    let undecided = &result.items[0][0];
    assert!(
        matches!(&undecided.outcome, StateGraphOutcome::NoDecision { end: RunEnd::Completed, open }
            if open.contains(&OpenCause::UndecidedSuccessor)),
        "{:?}",
        undecided.outcome
    );
    assert_eq!(
        settle(
            &guarded,
            &["a"],
            "ReachesThree",
            undecided,
            no_samples(),
            &mut replays
        )
        .value,
        TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)
    );

    let empty = World::new(
        config_version(),
        &format!("{CONFIG_CONTRACT}{REACHES_TWO}"),
        &[],
    );
    let result = run(empty.request(AB, vec![empty.item("ReachesTwo")], no_samples()));
    let none = &result.items[0][0];
    assert_eq!(none.outcome, StateGraphOutcome::NoInitialState);
    assert_eq!(
        settle(&empty, AB, "ReachesTwo", none, no_samples(), &mut replays).value,
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    );
    assert_eq!(replays, 1, "only the trap carries evidence");
}

/// FR-169-AC-19: a completed `NoDecision` with a `ConstraintBoundary` open
/// cause settles `inconclusive`, `ConstraintReached` with the run's boundary
/// states, ahead of a search horizon, and `UndecidedSuccessor` comes before
/// it; no evidence is replayed.
#[trace("TC-594", "FR-169-AC-19")]
#[test]
fn a_boundary_open_cause_settles_constraint_reached_after_an_undecided_one() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let reached = InconclusiveCause::ConstraintReached { boundary_states: 2 };
    let mut replays = 0;
    for (open, cause) in [
        (vec![OpenCause::ConstraintBoundary], reached.clone()),
        (
            vec![OpenCause::MaxDepth, OpenCause::ConstraintBoundary],
            reached,
        ),
        (
            vec![OpenCause::ConstraintBoundary, OpenCause::UndecidedSuccessor],
            InconclusiveCause::UndecidedSuccessor,
        ),
    ] {
        let instance = StateGraphInstanceOutcome {
            outcome: StateGraphOutcome::NoDecision {
                end: RunEnd::Completed,
                open: open.iter().copied().collect(),
            },
            boundary_states: 2,
            ..result.items[0][0].clone()
        };
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &instance,
            no_samples(),
            &mut replays,
        );
        assert_eq!(record.value, TerminalValue::Inconclusive(cause), "{open:?}");
        assert_eq!(
            (record.label, record.basis),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
    }
    assert_eq!(replays, 0);
}

/// FR-255-AC-44: a one-byte retention allowance stops a state-graph run
/// before it stores the first successor its expansion returns.
#[trace("FR-255-AC-44")]
#[test]
fn a_one_byte_retention_allowance_stops_a_state_graph_before_its_first_successor() {
    use fsl_foundation::Setting;
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let run_with = |bound: Option<u64>| {
        let mut engines = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(engines.set(Setting::AnalysisRetainedBytes, bound));
        }
        let retained = engines.item_budget(UNLIMITED, &Cancel::new());
        let mut request = world.request(AB, vec![world.item("ReachesTwo")], no_samples());
        request.retained = Some(&retained);
        (run(request), retained)
    };
    let (stopped, retained) = run_with(Some(1));
    assert_eq!(retained.consumed(Setting::AnalysisRetainedBytes), 0);
    assert_eq!(
        stopped.graph.end,
        RunEnd::Stopped {
            cause: IncompleteCause::ResourceExhausted,
            limit: Some(ReachedLimit {
                limit: ModelCheckLimit::AnalysisRetainedBytes,
                value: 1,
            }),
        }
    );
    assert_eq!(stopped.graph.nodes.len(), 1, "only the one initial state");
    assert!(stopped.graph.edges.is_empty());
    let (again, _) = run_with(Some(1));
    assert_eq!(stopped.graph.end, again.graph.end);
    let (published, _) = run_with(None);
    assert_eq!(published.graph.end, RunEnd::Completed);
}

/// FR-169-AC-1, AC-5: a `Witnessed` outcome whose replay settles
/// `inconclusive` settles `inconclusive`, `ReplayParity`, never `proved`; a
/// `Trapped` outcome whose replay a limit stops settles `incomplete`,
/// `LimitReached`, naming the limit and its value.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-5")]
#[test]
fn a_disagreeing_or_stopped_replay_never_settles_decisively() {
    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let disagrees = DisagreementCause::Verdicts {
        proved: Verdict::from_category(Category::Success),
        replayed: Verdict::from_category(Category::Violation),
    };
    let mut replays = 0;
    let record = settle_with(
        &world,
        AB,
        "ReachesTwo",
        &result.items[0][0],
        &Settling {
            replay: GraphReplaySettlement::Inconclusive(disagrees.clone()),
            ..Settling::of(no_samples())
        },
        &mut replays,
    );
    assert_eq!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(disagrees))
    );
    assert_eq!(record.label, ResultLabel::Inconclusive);

    let reached = ReachedLimit {
        limit: ModelCheckLimit::MaxStates,
        value: 4,
    };
    let result = run(world.request(AB, vec![world.item("ReachesThree")], no_samples()));
    let record = settle_with(
        &world,
        AB,
        "ReachesThree",
        &result.items[0][0],
        &Settling {
            replay: GraphReplaySettlement::Stopped(reached),
            ..Settling::of(no_samples())
        },
        &mut replays,
    );
    assert_eq!(
        record.value,
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::MaxStates,
            value: 4,
            required: None,
        })
    );
    assert_eq!(
        (record.label, record.execution, record.limit_reached),
        (
            ResultLabel::Failed,
            Execution::ResourceIncomplete,
            Some(reached)
        )
    );
    assert_eq!(replays, 2);
}

/// FR-169-AC-16 (TC-594): a claim with no FR-125 instances gets one
/// item-level NoInstance marker and terminal record before any graph state
/// is explored; it does not invoke evidence replay.
#[trace("TC-594", "FR-169-AC-16")]
#[test]
fn a_claim_with_no_instances_settles_no_instance_without_exploration() {
    let world = config_world_over("", REACHES_TWO, &[], &[vec![]]);
    let result = run(world.request(&[], vec![world.item("ReachesTwo")], no_samples()));
    assert!(result.graph.nodes.is_empty());
    let [marker] = result.items[0].as_slice() else {
        panic!(
            "expected one item-level NoInstance marker: {:?}",
            result.items[0]
        );
    };
    assert_eq!(marker.outcome, StateGraphOutcome::NoInstance);

    let mut replays = 0;
    let record = settle(
        &world,
        &[],
        "ReachesTwo",
        marker,
        no_samples(),
        &mut replays,
    );
    assert_eq!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::NoInstance)
    );
    assert_eq!(record.label, ResultLabel::Inconclusive);
    assert_eq!(record.truth, Truth::Pending);
    assert_eq!(record.basis, SettlementBasis::Unsettled);
    assert_eq!(record.execution, Execution::Completed);
    assert_eq!(record.limit_reached, None);
    assert_eq!(record.value.category(), Category::Inconclusive);
    assert_eq!(record.method, EXPLICIT_STATE);
    assert_eq!(record.seed, DEFAULT_WITNESS_SEED);
    assert_eq!(record.walks_stopped, 0);
    assert_eq!(replays, 0, "NoInstance carries no evidence to replay");
}

/// FR-169-AC-14 (TC-1197): a malformed closure certificate settles
/// inconclusive before any witness replay is requested.
#[trace("TC-1197", "FR-169-AC-14")]
#[test]
fn a_malformed_state_graph_certificate_settles_inconclusive() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let mut malformed = result.items[0][0].clone();
    let StateGraphOutcome::Witnessed { certificate, .. } = &mut malformed.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            malformed.outcome
        );
    };
    let duplicate_state = certificate.closure[0].clone();
    certificate.closure[1] = duplicate_state.clone();

    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &malformed,
        no_samples(),
        &mut replays,
    );
    assert_eq!(replays, 0);
    assert_eq!(record.label, ResultLabel::Inconclusive);
    assert_eq!(record.basis, SettlementBasis::Unsettled);
    assert!(matches!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::ModelKey(ref state),
        }) if state == &duplicate_state
    ));
}

/// FR-169-AC-15 (TC-644): the wrong-form `counts` list settles as a
/// malformed certificate rejection at closure state 0, never as a proof.
#[trace("TC-644", "FR-169-AC-15")]
#[test]
fn a_certificate_with_the_other_forms_list_settles_inconclusive() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let mut malformed = result.items[0][0].clone();
    let StateGraphOutcome::Witnessed { certificate, .. } = &mut malformed.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            malformed.outcome
        );
    };
    let closure_state_zero = certificate.closure[0].clone();
    certificate.counts.push((0, 1, 0));

    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &malformed,
        no_samples(),
        &mut replays,
    );
    assert_eq!(replays, 0);
    assert_eq!(record.label, ResultLabel::Inconclusive);
    assert_eq!(record.basis, SettlementBasis::Unsettled);
    assert!(matches!(
        record.value,
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::Malformed,
            at: CertificateLocus::ModelKey(ref state),
        }) if state == &closure_state_zero
    ));
}

/// FR-169-AC-14 (TC-1197): every named malformed closure/rank/count variant
/// is rejected by settlement at the same typed locus as certificate checking.
#[trace("TC-1197", "FR-169-AC-14")]
#[test]
fn each_malformed_certificate_variant_settles_before_replay() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let original = &result.items[0][0];
    let StateGraphOutcome::Witnessed { certificate, .. } = &original.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            original.outcome
        );
    };
    let mut variants = Vec::new();

    let mut swapped = certificate.clone();
    swapped.closure.swap(0, 1);
    variants.push((
        swapped,
        CertificateLocus::ModelKey(certificate.closure[0].clone()),
    ));

    let mut invalid_key = certificate.clone();
    invalid_key.closure[0] = StateKey::from_canonical_bytes(b"not-a-state-key".to_vec());
    variants.push((
        invalid_key.clone(),
        CertificateLocus::ModelKey(invalid_key.closure[0].clone()),
    ));

    let mut out_of_range = certificate.clone();
    let rank_index = u64::try_from(out_of_range.closure.len()).expect("closure length");
    out_of_range.ranks.push((rank_index, 0));
    variants.push((out_of_range, CertificateLocus::Entry { index: rank_index }));

    let mut descending = certificate.clone();
    descending.ranks.reverse();
    let offending = usize::try_from(descending.ranks[1].0).expect("rank index");
    variants.push((
        descending,
        CertificateLocus::ModelKey(certificate.closure[offending].clone()),
    ));

    for (candidate, locus) in variants {
        let instance = with_certificate(original, candidate);
        let mut replays = 0;
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &instance,
            no_samples(),
            &mut replays,
        );
        assert_eq!(replays, 0);
        let (form, written) = written_locus(&locus);
        assert_eq!(
            record.value,
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::Malformed,
                at: locus,
            })
        );
        assert_eq!(
            (record.label, record.basis),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
        assert_written_rejection(record.value, "malformed", form, &written);
    }

    let sequenced = job_world(true, false);
    let result = run(sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()));
    let original = &result.items[0][0];
    let StateGraphOutcome::Holds { certificate } = &original.outcome else {
        panic!("the sequenced count claim holds: {:?}", original.outcome);
    };
    let count_index = usize::try_from(certificate.counts[0].0).expect("count index");
    let mut bad_count = certificate.clone();
    bad_count.counts[0].1 = 3;
    let instance = with_certificate(original, bad_count);
    let mut replays = 0;
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        &instance,
        no_samples(),
        &mut replays,
    );
    assert_eq!(replays, 0);
    assert_rejected(
        &record,
        CertificateRule::Malformed,
        certificate.closure[count_index].clone(),
    );
    assert_written_rejection(
        record.value,
        "malformed",
        "StateLocus",
        &state_locus(&certificate.closure[count_index]),
    );
}

/// The FSpec FR-331 form of a state-graph rejection locus and its spelling.
fn written_locus(locus: &CertificateLocus) -> (&'static str, serde_json::Value) {
    match locus {
        CertificateLocus::ModelKey(key) => ("StateLocus", state_locus(key)),
        CertificateLocus::Entry { index } => (
            "EntryLocus",
            serde_json::json!({"entry": index.to_string()}),
        ),
        other => panic!("not a state-graph locus: {other:?}"),
    }
}

/// FR-169-AC-15 (TC-644): each wrong-form list shape settles as malformed;
/// the engine's valid certificates with empty other-form lists remain proved.
#[trace("TC-644", "FR-169-AC-15")]
#[test]
fn wrong_form_list_variants_settle_rejected_and_empty_lists_settle_proved() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let original = &result.items[0][0];
    let StateGraphOutcome::Witnessed { certificate, .. } = &original.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            original.outcome
        );
    };
    let mut wrong_form = certificate.clone();
    wrong_form.counts.push((0, 1, 0));
    let mut out_of_range = certificate.clone();
    out_of_range.counts.push((9, 1, 0));
    for (candidate, locus) in [
        (
            wrong_form,
            CertificateLocus::ModelKey(certificate.closure[0].clone()),
        ),
        (out_of_range, CertificateLocus::Entry { index: 9 }),
    ] {
        let instance = with_certificate(original, candidate);
        let mut replays = 0;
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &instance,
            no_samples(),
            &mut replays,
        );
        assert_eq!(replays, 0);
        assert_eq!(
            record.value,
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::Malformed,
                at: locus,
            })
        );
        assert_eq!(
            (record.label, record.basis),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
    }
    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        original,
        no_samples(),
        &mut replays,
    );
    assert_eq!(record.label, ResultLabel::Proved);
    assert!(matches!(
        record.value,
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));

    let sequenced = job_world(true, false);
    let result = run(sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()));
    let original = &result.items[0][0];
    let StateGraphOutcome::Holds { certificate } = &original.outcome else {
        panic!("the sequenced count claim holds: {:?}", original.outcome);
    };
    let mut wrong_form = certificate.clone();
    wrong_form.ranks.push((0, 0));
    let instance = with_certificate(original, wrong_form);
    let mut replays = 0;
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        &instance,
        no_samples(),
        &mut replays,
    );
    assert_eq!(replays, 0);
    assert_rejected(
        &record,
        CertificateRule::Malformed,
        certificate.closure[0].clone(),
    );

    let mut replays = 0;
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        original,
        no_samples(),
        &mut replays,
    );
    assert_eq!(record.label, ResultLabel::Proved);
    assert!(matches!(
        record.value,
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));
}

/// FR-169-AC-6: FR-168-AC-5's `Undefined` outcome settles `refuted`,
/// `decisive-counterexample`, violation, after its replay reproduces it,
/// with cause `UndefinedEvaluation` naming the node `(2, 0)` and division
/// by zero.
#[trace("TC-612", "FR-169-AC-6")]
#[test]
fn an_undefined_target_settles_refuted_with_its_site() {
    let world = config_kernel_world(DIVIDES, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("Divides")], no_samples()));
    let mut replays = 0;
    let record = settle(
        &world,
        AB,
        "Divides",
        &result.items[0][0],
        no_samples(),
        &mut replays,
    );
    assert_eq!(replays, 1);
    assert_refuted(&record, SettlementBasis::DecisiveCounterexample);
    let undefined = record.undefined.expect("the record names the site");
    assert_eq!(undefined.state_key.clone(), config(&world, 2, 0));
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    );
}

/// FR-169-AC-7: FR-168-AC-7's `Undefined` outcome, found although a sampled
/// witness existed, settles `refuted`, `decisive-counterexample`, with its
/// `UndefinedEvaluation`; `ReachesTwo` under the same default limits
/// settles `proved`, `decisive-witness`, with `Sampled` sources, and its
/// record names the explicit-state method of a completed exploration.
#[trace("TC-613", "FR-169-AC-7")]
#[test]
fn a_sampled_witness_never_hides_an_undefined_refutation() {
    let world = config_kernel_world(&format!("{REACHES_TWO}{DIVIDES}"), &[(0, 0)]);
    let limits = ModelCheckLimits::default();
    let result = run(world.request(AB, vec![world.item("Divides")], limits));
    let undefined = &result.items[0][0];
    assert!(matches!(undefined.sampled.as_slice(), [Some(_)]));
    let mut replays = 0;
    let record = settle(&world, AB, "Divides", undefined, limits, &mut replays);
    assert_refuted(&record, SettlementBasis::DecisiveCounterexample);
    assert!(record.undefined.is_some());

    let result = run(world.request(AB, vec![world.item("ReachesTwo")], limits));
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &result.items[0][0],
        limits,
        &mut replays,
    );
    let TerminalValue::Proved {
        basis: ProofBasis::Witness { sources },
        certification: Certification::Certified,
    } = &record.value
    else {
        panic!("proved: {:?}", record.value);
    };
    assert!(matches!(sources[..], [WitnessSource::Sampled(_)]));
    assert_eq!(record.basis, SettlementBasis::DecisiveWitness);
    assert_eq!((record.method, record.end), (EXPLICIT_STATE, None));
}

/// FR-168's one witness per initial state, guarded by the map: a
/// `Witnessed` outcome with no witness for its initial state never settles
/// `proved`, even with an accepted certificate; it settles `failed`,
/// replaying nothing.
#[trace("TC-643")]
#[test]
fn a_witnessed_outcome_missing_a_witness_never_settles_proved() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    let StateGraphOutcome::Witnessed { certificate, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let empty = StateGraphInstanceOutcome {
        outcome: StateGraphOutcome::Witnessed {
            paths: Vec::new(),
            certificate: certificate.clone(),
        },
        ..instance.clone()
    };
    let mut replays = 0;
    let record = settle(&world, AB, "ReachesTwo", &empty, no_samples(), &mut replays);
    assert_eq!(record.value, TerminalValue::Failed);
    assert_eq!(replays, 0);
}

/// FR-410-AC-3 (settlement half): a request whose claim triple does not
/// resolve in the request's recompiled package settles `Failed`; no
/// certificate is checked and no evidence replayed. `ReachesTwo`'s triple
/// names a node the package of `ReachesThree` does not hold.
#[trace("TC-1140", "FR-410-AC-3")]
#[test]
fn a_claim_the_request_package_does_not_hold_settles_failed() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let foreign = config_world(REACHES_THREE, &[(0, 0)]);
    let result = run(world.request(
        AB,
        vec![world.item("ReachesTwo")],
        ModelCheckLimits::default(),
    ));
    let instance = &result.items[0][0];
    let mut replays = 0;
    let foreign_subject = foreign.subject(AB, UNLIMITED);
    let record = settle_state_graph(
        instance,
        &method(ModelCheckLimits::default()),
        &foreign_subject,
        world.claim("ReachesTwo"),
        &[],
        &Cancel::new(),
        |_| {
            replays += 1;
            Ok(GraphReplayResult {
                settlement: GraphReplaySettlement::Reproduced,
                evaluated_predicates: Vec::new(),
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            })
        },
    )
    .expect("the fixture native construction succeeds");
    assert_eq!(record.value, TerminalValue::Failed);
    assert_eq!(replays, 0);
}

/// QSL-1108 (SR-17236 FND-002): a request whose handle is cancelled before
/// `settle_state_graph` stops at the claim-root resolution, which settles
/// `Incomplete(Cancelled)` (not `Failed`) for a witnessed outcome that would
/// otherwise prove; nothing is checked or replayed.
#[trace("TC-1140")]
#[test]
fn a_cancelled_request_settles_incomplete_before_any_replay() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(
        AB,
        vec![world.item("ReachesTwo")],
        ModelCheckLimits::default(),
    ));
    let instance = &result.items[0][0];
    let mut replays = 0;
    let live = Settling::of(no_samples());
    let proved = settle_with(&world, AB, "ReachesTwo", instance, &live, &mut replays);
    assert!(
        matches!(proved.value, TerminalValue::Proved { .. }),
        "the same request proves when it is not cancelled: {:?}",
        proved.value
    );
    assert_eq!(replays, 1);

    let cancelled = Settling::of(no_samples());
    cancelled.cancel.cancel(CancelCause::Requested);
    let mut replays = 0;
    let record = settle_with(&world, AB, "ReachesTwo", instance, &cancelled, &mut replays);
    assert_eq!(
        record.value,
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        })
    );
    assert_eq!(record.execution, Execution::ResourceIncomplete);
    assert_eq!(replays, 0);
}

/// Replace the evidence of the instance at `key` with a witness whose path
/// takes no step: it ends at the start, where `versionNumber` is not 2, so
/// its replay disagrees with the record it was to support.
fn alter(evidence: &mut GraphEvidence, key: &str) {
    if evidence.over().iter().any(|instance| instance.key == key) {
        *evidence = GraphEvidence::Witness {
            paths: vec![(
                WitnessPath::Path(ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                }),
                WitnessSource::Explored,
            )],
            over: evidence.over().to_vec(),
        };
    }
}

fn alter_a(evidence: &mut GraphEvidence) {
    alter(evidence, "a");
}

fn alter_b(evidence: &mut GraphEvidence) {
    alter(evidence, "b");
}

/// FR-621-AC-24: `attemptUpdate` takes `versionNumber` from 0 to 1 to 2 and
/// back, and is disabled at 3, so `ReachesTwo` is proved of an instance that
/// starts at 0 and refuted of one that starts at 3. With one instance's
/// evidence altered, a refutation of the other decides the item in either
/// order, and beside a proof the disagreeing replay does.
#[trace("TC-3219", "FR-621-AC-24", "FR-628-AC-4")]
#[test]
fn a_confirmed_refutation_decides_over_a_disagreeing_replay_in_either_order() {
    let item = |starts: (i64, i64), altered: AlterEvidence| {
        let world = config_world(REACHES_TWO, &[starts]);
        let handoff = handoff_package(&world.package, world.packages());
        let bare = handoff.bare();
        let input =
            PackageModelInput::of(&bare, world.packages(), ModelNormalizationLimits::default())
                .expect("the package read");
        let occurrence = world
            .claim("ReachesTwo")
            .occurrence()
            .expect("claim occurrence");
        let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let item = PackageStateGraphSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(AB),
            output_limits,
            occurrence,
        )
        .expect("the package route rebuilds the claim")
        .altering_evidence(altered)
        .item(RequestIndex::new(0));
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &Engines::fsl().expect("the linked engines admit"),
            vec![item],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .into_iter()
        .next()
        .expect("one record");
        let report = record.state_graph.as_ref().expect("a state-graph record");
        let decided = report.counterexample.as_ref().map(|counterexample| {
            // The item-level binding is the evidence's, typed key and all.
            assert_eq!(
                serde_json::to_value(&report.instance).expect("serializes"),
                counterexample["instance"]
            );
            counterexample["instance"]["key"]["identity"]
                .as_str()
                .expect("a key")
                .to_owned()
        });
        (report.record.value.clone(), decided)
    };
    for (altered, other) in [(alter_a as AlterEvidence, "62"), (alter_b, "61")] {
        assert_eq!(
            item((3, 3), altered),
            (TerminalValue::Refuted, Some(other.to_owned()))
        );
    }
    for (starts, altered) in [((3, 0), alter_a as AlterEvidence), ((0, 3), alter_b)] {
        let (value, decided) = item(starts, altered);
        assert!(
            matches!(
                value,
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                    DisagreementCause::Verdicts { .. }
                ))
            ),
            "{starts:?}: {value:?}"
        );
        assert_eq!(decided, None);
    }
}

/// FR-255-AC-1: the claim-root read of a state-graph settlement takes the
/// subject's `i2.input_bytes`. One byte under the emitted package, it settles
/// `Incomplete(LimitReached)` naming `i2.input_bytes` and that bound, not
/// `failed`.
#[trace("TC-3242", "FR-255-AC-1")]
#[test]
fn a_state_graph_claim_root_read_one_under_i2_input_bytes_names_the_setting() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    let size = fsl_package::emit_checked_with_temporal_selections(
        &world.package,
        &crate::fill::tcb_01_event_position_selection(&world.package),
        EmitLimits::fixture(),
    )
    .expect("the package emits")
    .package()
    .bytes()
    .len();
    let settle_under = |bound: usize| {
        let mut subject = world.subject(AB, UNLIMITED);
        subject.simulation.emit = EmitLimits::fixture().with_read(fsl_package::V2ReadLimits {
            artifact_bytes: bound,
            ..fsl_package::V2ReadLimits::bounded(0)
        });
        settle_state_graph(
            instance,
            &method(no_samples()),
            &subject,
            world.claim("ReachesTwo"),
            &crate::fill::tcb_01_event_position_selection(&world.package),
            &Cancel::new(),
            |_| {
                Ok(GraphReplayResult {
                    settlement: GraphReplaySettlement::Reproduced,
                    evaluated_predicates: Vec::new(),
                    closure_nodes: None,
                    first_target: None,
                    unique_path: false,
                })
            },
        )
        .expect("the fixture native construction succeeds")
    };
    assert_ne!(
        settle_under(size).value,
        TerminalValue::Failed,
        "a bound at the size reads"
    );
    let record = settle_under(size - 1);
    assert_eq!(
        record.value,
        TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: ModelCheckLimit::I2InputBytes,
            value: (size - 1) as u64,
            required: None,
        })
    );
    assert_eq!(
        record.limit_reached,
        Some(ReachedLimit {
            limit: ModelCheckLimit::I2InputBytes,
            value: (size - 1) as u64,
        })
    );
    assert_eq!(ModelCheckLimit::I2InputBytes.setting(), "i2.input_bytes");
}

/// FSpec FR-393 and FR-181: the evidence of a bound instance, over a path
/// with transitions, is one `ItemEvidence` entry of the pinned schema. Every
/// object reference in it, the instance key and each receiver, spells its
/// identity as the lowercase hex of its UTF-8 bytes, and the item-level
/// binding writes the same value.
#[trace("TC-3219", "FR-628-AC-4", "FR-621-AC-24")]
#[test]
fn graph_evidence_over_an_object_reference_validates() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let result = run(world.request(AB, vec![world.item("ReachesTwo")], no_samples()));
    let instance = &result.items[0][0];
    let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let bound = instance.over.as_ref().expect("an object parameter");
    let evidence = GraphEvidence::Witness {
        paths: paths
            .iter()
            .map(|found| (WitnessPath::Path(found.path.clone()), found.source.clone()))
            .collect(),
        over: Vec::new(),
    };
    let claim = world.claim("ReachesTwo").occurrence();
    let one = fsl_replay::graph_evidence_wire(
        &evidence,
        StateGraphPropertyForm::Possible,
        Some("c"),
        Some(bound),
        claim,
    )
    .expect("the evidence spells");
    let two = fsl_replay::graph_evidence_wire_for_parameters(
        &evidence,
        StateGraphPropertyForm::Possible,
        &[("c", bound), ("d", bound)],
        claim,
    )
    .expect("the evidence spells");
    assert_eq!(one["instance"]["key"]["identity"], "61", "{one}");
    assert_eq!(
        one["paths"][0]["path"]["steps"][0]["transition"]["receiver"]["identity"], "61",
        "{one}"
    );
    assert_eq!(two["instance"][1]["key"], one["instance"]["key"], "{two}");
    let item = fsl_replay::StateGraphInstance::new(Some("c"), Some(bound)).expect("the key spells");
    assert_eq!(
        serde_json::to_value(item).expect("serializes"),
        one["instance"]
    );
    let compiled = crate::provider_schema_support::provider_definition("ItemEvidence");
    for evidence in [one, two] {
        crate::provider_schema_support::assert_valid(
            &compiled,
            &serde_json::json!([evidence]),
            "the evidence",
        );
    }
}
