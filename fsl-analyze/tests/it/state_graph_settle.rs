// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169's settlement map over state-graph certificates
//! (`fsl_replay::settle_state_graph`): an outcome whose certificate the core
//! accepts settles `proved`, `Certified`, and one whose certificate it
//! rejects or a limit stops never settles `proved`, whatever its evidence's
//! replay gives.
//!
//! Replay receives raw evidence and the original checked request. The
//! independent checker determines whether that evidence reproduces.

use fsl_package::EmitLimits;
use fsl_replay::settle::TerminalRecordSettlement;
use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::{
    analyze_items, AlterEvidence, AnalyzeLimits, DeadlineSupply, Engines, PackageStateGraphSubject,
};
use fsl_analyze::model_check::{check_state_graph, StateGraphItem, StateGraphRequest};
use fsl_engine_kernel::instance_records::combine_instance_records;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::ModelSimState;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_eval::simulation::StateKey;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    settle_state_graph, AppliedReduction, CertificateLocus, CertificateRule, Certification,
    ClauseHyperIdentity, ClauseIdentity, ClauseRootRefusal, DisagreementCause, Execution,
    GraphEvidence, GraphReplayResult, GraphReplaySettlement, GraphWitness, IncompleteCause,
    InconclusiveCause, ModelCheckLimit, ModelCheckLimits, ModelPath, OpenCause, ProofBasis,
    ReplayResultVerdict, ResultLabel, RunEnd, SettlementBasis, StateGraphCertificate,
    StateGraphIdentity, StateGraphInstanceOutcome, StateGraphMethod, StateGraphOutcome,
    StateGraphPropertyForm, StateGraphRecord, StateGraphSettlementContext, TerminalValue, Truth,
    WitnessPath, WitnessSource, DEFAULT_WITNESS_SEED, EXPLICIT_STATE,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

use crate::certificate_rejection_support::state_locus;
use crate::component_certificate::assert_written_rejection;
use crate::graph_world::{
    config_kernel_world, config_kernel_world_over, config_replayable_kernel_world, config_version,
    config_world, config_world_over, game_world, job_world, World, CAN_STILL_WIN, CONFIG_CONTRACT,
    DIVIDES, REACHES_THREE, REACHES_TWO,
};
use crate::model_settle_support::handoff_package;
use crate::state_graph::{no_samples, reachable, run, AB};
use crate::state_graph_certificate::{config, ranks_of, state_where, with_ranks, GUARDED};

/// Transactional custody of an authored instance or its original run slot.
/// The provider always returns the same native source before a record is read.
pub(crate) struct OwnedInstance<'a> {
    storage: InstanceStorage<'a>,
}

enum InstanceStorage<'a> {
    Owned(Option<Box<StateGraphInstanceOutcome>>),
    Slot {
        values: &'a mut Vec<StateGraphInstanceOutcome>,
        index: usize,
    },
}

impl<'a> OwnedInstance<'a> {
    fn new(instance: StateGraphInstanceOutcome) -> Self {
        Self {
            storage: InstanceStorage::Owned(Some(Box::new(instance))),
        }
    }

    pub(crate) fn in_slot(values: &'a mut Vec<StateGraphInstanceOutcome>, index: usize) -> Self {
        assert!(index < values.len());
        Self {
            storage: InstanceStorage::Slot { values, index },
        }
    }
}

impl std::ops::Deref for OwnedInstance<'_> {
    type Target = StateGraphInstanceOutcome;
    fn deref(&self) -> &Self::Target {
        match &self.storage {
            InstanceStorage::Owned(source) => source.as_ref().expect("source is restored"),
            InstanceStorage::Slot { values, index } => &values[*index],
        }
    }
}

impl std::ops::DerefMut for OwnedInstance<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match &mut self.storage {
            InstanceStorage::Owned(source) => source.as_mut().expect("source is restored"),
            InstanceStorage::Slot { values, index } => &mut values[*index],
        }
    }
}

pub(crate) trait InstanceTransaction:
    std::ops::Deref<Target = StateGraphInstanceOutcome>
{
    fn take_source(&mut self) -> StateGraphInstanceOutcome;
    fn restore_source(&mut self, source: StateGraphInstanceOutcome);
}

impl InstanceTransaction for OwnedInstance<'_> {
    fn take_source(&mut self) -> StateGraphInstanceOutcome {
        match &mut self.storage {
            InstanceStorage::Owned(source) => {
                *source.take().expect("the original source is present")
            }
            InstanceStorage::Slot { values, index } => values.remove(*index),
        }
    }
    fn restore_source(&mut self, original: StateGraphInstanceOutcome) {
        match &mut self.storage {
            InstanceStorage::Owned(source) => {
                assert!(source.is_none());
                *source = Some(Box::new(original));
            }
            InstanceStorage::Slot { values, index } => values.insert(*index, original),
        }
    }
}

/// One forged certificate borrows the original source; dropping the control
/// restores its authentic certificate rather than cloning the instance.
struct CertificateOverride<'a, 's> {
    source: &'a mut OwnedInstance<'s>,
    original: Option<StateGraphCertificate>,
}

fn certificate_slot(instance: &mut StateGraphInstanceOutcome) -> &mut StateGraphCertificate {
    match &mut instance.outcome {
        StateGraphOutcome::Witnessed { certificate, .. }
        | StateGraphOutcome::Holds { certificate } => certificate,
        other => panic!("no certificate: {other:?}"),
    }
}

impl std::ops::Deref for CertificateOverride<'_, '_> {
    type Target = StateGraphInstanceOutcome;
    fn deref(&self) -> &Self::Target {
        self.source
    }
}

impl InstanceTransaction for CertificateOverride<'_, '_> {
    fn take_source(&mut self) -> StateGraphInstanceOutcome {
        self.source.take_source()
    }
    fn restore_source(&mut self, original: StateGraphInstanceOutcome) {
        self.source.restore_source(original);
    }
}

impl Drop for CertificateOverride<'_, '_> {
    fn drop(&mut self) {
        *certificate_slot(self.source) = self
            .original
            .take()
            .expect("the authentic certificate is retained");
    }
}

impl std::ops::DerefMut for CertificateOverride<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.source
    }
}

struct OutcomeOverride<'a, 's> {
    source: &'a mut OwnedInstance<'s>,
    original: Option<StateGraphOutcome>,
    original_boundary_states: u64,
}

fn with_outcome<'a, 's>(
    source: &'a mut OwnedInstance<'s>,
    outcome: StateGraphOutcome,
) -> OutcomeOverride<'a, 's> {
    let original = std::mem::replace(&mut source.outcome, outcome);
    let boundary_states = source.boundary_states;
    OutcomeOverride {
        source,
        original: Some(original),
        original_boundary_states: boundary_states,
    }
}

impl std::ops::Deref for OutcomeOverride<'_, '_> {
    type Target = StateGraphInstanceOutcome;
    fn deref(&self) -> &Self::Target {
        self.source
    }
}
impl std::ops::DerefMut for OutcomeOverride<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.source
    }
}
impl InstanceTransaction for OutcomeOverride<'_, '_> {
    fn take_source(&mut self) -> StateGraphInstanceOutcome {
        self.source.take_source()
    }
    fn restore_source(&mut self, original: StateGraphInstanceOutcome) {
        self.source.restore_source(original);
    }
}
impl Drop for OutcomeOverride<'_, '_> {
    fn drop(&mut self) {
        self.source.outcome = self
            .original
            .take()
            .expect("the authentic outcome is retained");
        self.source.boundary_states = self.original_boundary_states;
    }
}

pub(crate) fn transact<I: InstanceTransaction>(
    source: &mut I,
    operation: impl FnOnce(
        StateGraphInstanceOutcome,
    ) -> Result<
        (StateGraphRecord, StateGraphInstanceOutcome),
        (
            StateGraphInstanceOutcome,
            fsl_replay::ModelCheckSettlementError,
        ),
    >,
) -> Result<StateGraphRecord, fsl_replay::ModelCheckSettlementError> {
    let original = source.take_source();
    match operation(original) {
        Ok((record, original)) => {
            source.restore_source(original);
            Ok(record)
        }
        Err((original, error)) => {
            source.restore_source(original);
            Err(error)
        }
    }
}

/// The method of a run under `limits` with no horizon and the default seed.
fn method(limits: ModelCheckLimits) -> StateGraphMethod {
    StateGraphMethod {
        limits,
        max_depth: None,
        seed: DEFAULT_WITNESS_SEED,
        state_constraint: false,
    }
}

/// The run's original method and cancellation handle.
struct Settling {
    method: StateGraphMethod,
    cancel: Cancel,
}

impl Settling {
    /// A run under `limits`, whose evidence
    /// replays as reproduced against that package.
    fn of(limits: ModelCheckLimits) -> Self {
        Self {
            method: method(limits),
            cancel: Cancel::new(),
        }
    }
}

/// Settle `instance` of `claim` over `world` with universe `keys` as
/// `settling` states, with raw evidence bound to this original instance.
fn settle_with<I: InstanceTransaction>(
    world: &World,
    keys: &[&str],
    claim: &str,
    instance: &mut I,
    settling: &mut Settling,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> StateGraphRecord {
    let subject = world.subject(keys);
    let checked = fsl_replay::checked_subject(
        &subject.simulation,
        subject
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect(),
    )
    .expect("the original checked owner and ordered scope");
    let source = instance.take_source();
    let over = source
        .over
        .as_ref()
        .map(|reference| ModelInstance {
            population: subject.simulation.universes[0].population.clone(),
            key: reference.object().as_str().to_owned(),
        })
        .into_iter()
        .collect::<Vec<_>>();
    let evidence = match &source.outcome {
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. }
        | StateGraphOutcome::HoldsReduced {
            witnesses: Some(paths),
            ..
        } => Some(GraphEvidence::Witness {
            paths: paths
                .iter()
                .map(|path| {
                    (
                        WitnessPath::Path(
                            path.path
                                .copy_within(fixture_bounds(), fixture_storage())
                                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                        ),
                        path.source.clone(),
                    )
                })
                .collect(),
            over,
        }),
        StateGraphOutcome::Trapped { stem } => Some(GraphEvidence::Trap {
            stem: stem
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            closure: fsl_replay::TrapClosure::StateGraph,
            over,
        }),
        StateGraphOutcome::PathPair {
            stem,
            first,
            second,
        } => Some(GraphEvidence::PathPair {
            stem: stem
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            first: first
                .iter()
                .map(|step| {
                    step.copy_within(fixture_bounds(), fixture_storage())
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
                })
                .collect(),
            second: second
                .iter()
                .map(|step| {
                    step.copy_within(fixture_bounds(), fixture_storage())
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
                })
                .collect(),
            over,
        }),
        StateGraphOutcome::Undefined { stem, undefined } => Some(GraphEvidence::Undefined {
            stem: stem
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            undefined: undefined.clone(),
            over,
        }),
        _ => None,
    };
    let replay = match evidence {
        Some(evidence) => world.replay_data(
            world.claim(claim),
            &evidence,
            keys,
            fsl_replay::ReplayLimits::default(),
        ),
        None => Err(fsl_replay::ReplayRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new("test", "no-graph-evidence"),
        )),
    };
    let settled = settle_state_graph(
        source,
        fsl_replay::GraphSettlementRequest {
            context: StateGraphSettlementContext::new(
                &settling.method,
                &checked,
                world.claim(claim),
                &crate::fill::tcb_01_event_position_selection(&world.package),
            ),
            replay,
        },
        output_owner,
        &mut crate::route::TestRoot::with_cancel(&settling.cancel).exec(),
    );
    match settled {
        Ok((record, original)) => {
            instance.restore_source(original);
            record
        }
        Err((original, error)) => {
            instance.restore_source(original);
            panic!("the fixture native construction succeeds: {error:?}");
        }
    }
}

/// Settle `instance` of `claim` over `world` with universe `keys` under
/// `limits`, against the world's own package, replaying its evidence as
/// reproduced by the independent checker.
fn settle<I: InstanceTransaction>(
    world: &World,
    keys: &[&str],
    claim: &str,
    instance: &mut I,
    limits: ModelCheckLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> StateGraphRecord {
    settle_with(
        world,
        keys,
        claim,
        instance,
        &mut Settling::of(limits),
        output_owner,
    )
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
fn with_certificate<'a, 's>(
    source: &'a mut OwnedInstance<'s>,
    certificate: StateGraphCertificate,
) -> CertificateOverride<'a, 's> {
    let original = std::mem::replace(certificate_slot(source), certificate);
    CertificateOverride {
        source,
        original: Some(original),
    }
}

/// Assert `record` settles `inconclusive`, `unsettled`,
/// `CertificateRejected{rule, at}`, never `proved`.
fn assert_rejected(record: &StateGraphRecord, rule: CertificateRule, at: StateKey) {
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
        rule: actual_rule,
        at: actual_locus,
    }) = record.value().native_value()
    else {
        panic!("the native settlement must retain its certificate rejection");
    };
    assert_eq!(*actual_rule, rule);
    crate::state_graph::assert_graph_locus_fields(
        actual_locus.as_locus(),
        &CertificateLocus::ModelKey(at),
    );
    assert_eq!(
        (
            record.label(),
            record.basis(),
            record.execution(),
            record.truth()
        ),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!(record.value().category(), Category::Inconclusive);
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
        subject: world.subject(AB),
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
    let settled = world
        .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
        .expect("the state-graph engine and settlement map both complete");

    assert_eq!(settled.records.len(), 1);
    assert_eq!(settled.records[0].len(), AB.len());
    assert!(settled.records[0].iter().all(|record| matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    )));
    assert!(settled.records[0]
        .iter()
        .all(|record| record.method() == EXPLICIT_STATE));
}

#[test]
#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FR-169-AC-4")]
fn graph_settlement_binds_each_row_and_keeps_nondefault_native_limits() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let cancel = Cancel::new();
    let mut limits = no_samples();
    limits.limits.max_states = 17;
    limits.limits.max_transitions = 29;
    limits.max_automaton_states = 31;
    for route in ["genuine", "foreign-row", "conflicting-limits"] {
        let native = world.subject(AB);
        let checked = fsl_replay::checked_subject(
            &native.simulation,
            native
                .proof_bounds
                .iter()
                .map(FixtureCheckedCopy::fixture_copy)
                .collect(),
        )
        .unwrap();
        let run = check_state_graph(
            world.request(AB, vec![world.item("ReachesTwo")], limits),
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("the original nondefault native run completes");
        assert_eq!(run.items[0].len(), 2);
        let mut data = Vec::new();
        for instance in &run.items[0] {
            let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
                panic!("the ordinary native run produces genuine witnesses");
            };
            let evidence = GraphEvidence::Witness {
                paths: paths
                    .iter()
                    .map(|path| {
                        (
                            WitnessPath::Path(
                                path.path
                                    .copy_within(fixture_bounds(), fixture_storage())
                                    .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                            ),
                            path.source.clone(),
                        )
                    })
                    .collect(),
                over: vec![ModelInstance {
                    population: native.simulation.universes[0].population.clone(),
                    key: instance.over.as_ref().unwrap().object().as_str().to_owned(),
                }],
            };
            data.push(world.replay_data(
                world.claim("ReachesTwo"),
                &evidence,
                AB,
                fsl_replay::ReplayLimits::default(),
            ));
        }
        match route {
            "foreign-row" => data.swap(0, 1),
            "conflicting-limits" => {
                data[0]
                    .as_mut()
                    .unwrap()
                    .stage_limits
                    .insert("model_check.max_states".into(), 19);
            }
            _ => {}
        }
        let settled = fsl_analyze::model_check::settle_state_graph_run(
            run,
            fsl_analyze::model_check::GraphRunSettlementRequest {
                method: method(limits),
                subject: checked,
                claims: vec![world.claim("ReachesTwo")],
                clocks: Vec::new(),
                replay: vec![data],
            },
            &mut owner,
            &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
            None,
        )
        .expect("native denials settle without a competing authority");
        for (index, record) in settled.records[0].iter().enumerate() {
            assert_eq!(record.limits(), &limits.used());
            let genuine = route == "genuine" || (route == "conflicting-limits" && index == 1);
            if genuine {
                assert!(
                    matches!(record.value().native_value(), TerminalValue::Proved { .. }),
                    "{route}/{index}: {:?}",
                    record.value()
                );
            } else {
                assert!(
                    matches!(
                        record.value().native_value(),
                        TerminalValue::Inconclusive(_)
                    ),
                    "{route}/{index}: {:?}",
                    record.value()
                );
                assert_eq!(record.basis(), SettlementBasis::Unsettled);
                assert!(record.undefined().is_none());
            }
        }
    }
}

#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FR-170-AC-1")]
#[test]
fn graph_reconstruction_keeps_subject_limits_on_source_and_package_routes() {
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let handoff = handoff_package(&world.package, world.packages());
    let bare = handoff.bare();
    let cancel = Cancel::new();
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut native = world.subject(AB);
    let n = &mut native.simulation.limits.normalization;
    n.declaration_records = 1_000_003;
    n.derivation_facts = 1_000_019;
    n.effective_declarations = 1_000_033;
    n.dispatch_candidates = 1_000_037;
    n.ancestor_steps = 1_000_039;
    n.family_steps = 1_000_081;
    n.intake.input_bytes = 8_000_009;
    n.intake.sequence_maximum = 100_003;
    native.simulation.limits.observation.document_bytes = 8_000_011;
    native.simulation.limits.observation.objects_per_document = 100_019;
    native.simulation.limits.observation.values_per_document = 1_000_099;
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let input_ctx = root.exec();
    let input = PackageModelInput::of_bounded(
        &bare,
        world.packages(),
        native.simulation.limits.normalization,
        input_ctx.bounds(),
        input_ctx.builder(),
    )
    .unwrap();
    let mut request = world.request(AB, vec![world.item("ReachesTwo")], no_samples());
    request.subject = fsl_eval::model_subject::ModelSubject {
        simulation: native.simulation.clone(),
        proof_bounds: native
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect(),
    };
    let run = check_state_graph(
        request,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .unwrap();
    let instance = &run.items[0][0];
    let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
        panic!("the original native subject yields its genuine witness");
    };
    let evidence = GraphEvidence::Witness {
        paths: paths
            .iter()
            .map(|path| {
                (
                    WitnessPath::Path(
                        path.path
                            .copy_within(fixture_bounds(), fixture_storage())
                            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                    ),
                    path.source.clone(),
                )
            })
            .collect(),
        over: vec![ModelInstance {
            population: native.simulation.universes[0].population.clone(),
            key: instance.over.as_ref().unwrap().object().as_str().to_owned(),
        }],
    };
    for packaged in [false, true] {
        for case in [
            "genuine",
            "competing-observation",
            "original-observation-denial",
            "zero-reader-denial",
            "envelope-byte-denial",
            "package-reader-denial",
        ] {
            let mut subject = fsl_eval::model_subject::ModelSubject {
                simulation: native.simulation.clone(),
                proof_bounds: native
                    .proof_bounds
                    .iter()
                    .map(FixtureCheckedCopy::fixture_copy)
                    .collect(),
            };
            if packaged {
                subject.simulation.input = input.input();
            }
            if case == "original-observation-denial" {
                subject.simulation.limits.observation.document_bytes = 0;
            }
            let selected = fsl_replay::checked_subject(&subject.simulation, Vec::new()).unwrap();
            let original = world
                .replay_data(
                    world.claim("ReachesTwo"),
                    &evidence,
                    AB,
                    fsl_replay::ReplayLimits::default(),
                )
                .unwrap();
            let package_bytes = if packaged {
                handoff.bytes.len()
            } else {
                let fsl_replay::TraceReplayRoute::Source {
                    emission_selections: Ok(selections),
                    ..
                } = &original.route
                else {
                    panic!("the genuine source route retains its emission selection");
                };
                let provision = fsl_package::provide_package(
                    &world.package,
                    selections,
                    selected.limits.emit,
                    &cancel,
                )
                .expect("the original source selection emits its native package");
                let fsl_package_base::AnalysisEmission::Complete(emission) = &provision.emission
                else {
                    panic!("the genuine source route has a complete native package");
                };
                emission.package().bytes().len()
            };
            let package_bytes = u64::try_from(package_bytes).expect("fixture bytes fit u64");
            let reader_bound = package_bytes / 2;
            assert!(reader_bound > 0);
            let mut data = fsl_replay::GraphReplayData {
                expected_over: original.expected_over,
                envelope: original.envelope,
                route: if packaged {
                    fsl_replay::TraceReplayRoute::Package {
                        bytes: &handoff.bytes,
                        supply: handoff.supply(),
                    }
                } else {
                    original.route
                },
                limits: original.limits,
                stage_limits: original.stage_limits,
            };
            if case == "competing-observation" {
                data.stage_limits.insert(
                    fsl_foundation::Setting::ObservationInputBytes
                        .name()
                        .to_owned(),
                    8_000_013,
                );
            }
            match case {
                "zero-reader-denial" => data.limits.input_bytes = 0,
                "envelope-byte-denial" => data.limits.input_bytes = package_bytes,
                "package-reader-denial" => data.limits.input_bytes = reader_bound,
                _ => {}
            }
            let result = data.check(
                fsl_replay::GraphReplaySelection {
                    selected: &selected,
                    instance: Some(instance),
                    claim: world.claim("ReachesTwo").occurrence().unwrap(),
                    reading: None,
                },
                no_samples(),
                &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                &mut owner,
            );
            let result = crate::state_graph::preserve_replay_stop(result);
            match case {
                "genuine" => assert!(matches!(result.unwrap_or_else(|error| panic!("package={packaged}: {error:?}")).settlement, GraphReplaySettlement::Reproduced), "package={packaged}"),
                "competing-observation" => assert!(matches!(result, Err(fsl_replay::ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::AdmissionMismatch))), "package={packaged}: {result:?}"),
                "package-reader-denial" | "zero-reader-denial" => {
                    let error = result.expect_err("the original graph replay reader ceiling stops retention");
                    assert_eq!(error.code(), fsl_foundation::Code::StageLimitExceeded);
                    assert_eq!(error.cause(), Some("input-bytes-exceeded"));
                    assert!(matches!(error, fsl_replay::ReplayRefusal::PackageWireRead(
                        filament_canonical::ReadError::Limit(native)
                    ) if native.kind == filament_canonical::LimitKind::InputBytes
                        && native.bound == if case == "zero-reader-denial" { 0 } else { reader_bound }
                        && native.required == package_bytes), "package={packaged}");
                }
                "envelope-byte-denial" => {
                    let error = result.expect_err("the complete package fits before the larger request envelope refuses");
                    assert!(matches!(error, fsl_replay::ReplayRefusal::Request(
                        fsl_replay::ReplayRequestRefusal::BoundExceeded(native)
                    ) if native.bound == package_bytes && native.actual > u128::from(package_bytes)), "package={packaged}: {error:?}");
                }
                _ => assert!(matches!(result, Err(fsl_replay::ReplayRefusal::Admission(_))), "the original observation denial precedes witness comparison, package={packaged}: {result:?}"),
            }
        }
    }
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
        world
            .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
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

    crate::state_graph::assert_terminal_fields(
        p.value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        q.value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Uncertified,
        }),
        &mut graph_output_owner,
    );
    assert!(!p.state_constraint(), "p's request has no state constraint");
    assert!(q.state_constraint(), "q's request selects AllStates");
    assert_eq!(
        combine_instance_records(&[p, q], fixture_bounds(), fixture_storage())
            .expect("instance records combine within fixture bounds"),
        1,
        "FR-621-AC-25(k) selects q's state-constrained record"
    );
}

#[test]
#[trace("FR-621-AC-25")]
fn read_proof_cap_shared_selects_the_trusted_premise() {
    use fsl_foundation::BackendId;
    use fsl_replay::TerminalRecord;

    let certified = TerminalValue::Proved {
        basis: ProofBasis::Reduced {
            reductions: vec![AppliedReduction::CopySwap {
                classes: vec![vec!["original-a".to_owned(), "original-b".to_owned()]],
            }],
        },
        certification: Certification::Certified,
    };
    let (native, sibling) = certified
        .try_split_for_retention(fixture_bounds(), fixture_storage())
        .unwrap();
    let record = |index, value| {
        TerminalRecord::from_nonrefuting_value(
            RequestIndex::new(index),
            BackendId::new("cap-fixture"),
            value,
        )
        .expect("a proof needs no counterexample")
    };
    let capped = record(7, native).cap_certification_from_bytes();
    let TerminalValue::ProofView(view) = capped.value() else {
        panic!("the selector receives the actual capped proof view");
    };
    assert_eq!(view.certification(), Certification::Uncertified);
    assert_eq!(
        view.original_value().certification(),
        Some(Certification::Certified)
    );
    assert!(std::ptr::eq(view.original_value(), sibling.native_value()));
    let capped = capped.cap_certification_from_bytes();
    let original_record = record(8, sibling);
    let trusted = record(
        9,
        TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: vec![AppliedReduction::CopySwap {
                    classes: vec![vec!["original-a".to_owned(), "original-b".to_owned()]],
                }],
            },
            certification: Certification::Trusted,
        },
    );
    assert_eq!(
        combine_instance_records(
            &[capped, original_record, trusted],
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("instance records combine within fixture bounds"),
        2,
        "a capped proof is still a proof and the trusted premise is the weakest"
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
        subject: world.subject(&keys),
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
    let sequential = check_state_graph(request(), &mut crate::route::TestRoot::new().exec())
        .expect("one worker runs");
    for workers in [2, 4, 64] {
        let mut parallel = request();
        parallel.workers = workers;
        let parallel = check_state_graph(parallel, &mut crate::route::TestRoot::new().exec())
            .expect("workers run");
        crate::state_graph::assert_run_fields(&(parallel), &(sequential), &mut graph_output_owner);
    }
    let limited_request = |workers| {
        let mut limits = no_samples();
        limits.limits.max_states = 3;
        let mut request = request();
        request.limits = limits;
        request.workers = workers;
        request
    };
    let limited = check_state_graph(
        limited_request(1),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the one-worker state budget stops normally");
    assert_eq!(limited.graph.nodes.len(), 3);
    assert_eq!(limited.graph.edges.len(), 2);
    crate::state_graph::assert_end_fields(
        &(limited.graph.end),
        &(RunEnd::Stopped(ModelCheckLimit::MaxStates.stop_record(3, None))),
        &mut graph_output_owner,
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
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the parallel state budget stops normally");
        crate::state_graph::assert_run_fields(&(parallel), &(limited), &mut graph_output_owner);
    }
    let mut zero = request();
    zero.workers = 0;
    assert!(matches!(
        check_state_graph(zero, &mut crate::route::TestRoot::new().exec(),),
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
        subject: world.subject(AB),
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
    let original = run(request(), &mut graph_output_owner);
    assert_eq!(original.items[0].len(), 2, "two actual native instances");
    let native = request();
    let checked = fsl_replay::checked_subject(
        &native.subject.simulation,
        native
            .subject
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect(),
    )
    .expect("the original checked source");
    let error = fsl_analyze::model_check::settle_state_graph_run(
        original,
        fsl_analyze::model_check::GraphRunSettlementRequest {
            method: method(no_samples()),
            subject: checked,
            claims: vec![world.claim("ReachesTwo")],
            clocks: native.temporal_clock_selections,
            replay: vec![vec![
                Err(crate::model_settle_support::allocation_refusal(7333)),
                Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "later-instance-must-not-settle",
                    ),
                )),
            ]],
        },
        &mut graph_output_owner,
        &mut crate::route::TestRoot::new().exec(),
        None,
    )
    .unwrap_err();
    let fsl_analyze::model_check::StateGraphPipelineRefusal::ReplayAllocation { original, record } =
        error
    else {
        panic!("preserved resource admission")
    };
    assert_eq!(
        original
            .over
            .as_ref()
            .expect("first native instance")
            .object()
            .as_str(),
        "a"
    );
    assert_eq!(
        record.catalog,
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    assert_eq!(
        record.fields,
        BTreeMap::from([("requested", "7333".to_owned())]).into()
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
    let hyper = &world.package.checked().hyper_clauses()[0];
    // FR-640: a hyper clause is configured per quantified trace, so its
    // selection names the trace it serves.
    for quantifier in hyper.quantifiers() {
        let mut selection = fsl_package::temporal_clock_selection(
            world.package.checker_record().source().clone(),
            world.package.checker_record().hyper_clause_facts()[0].span(),
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "test-hyper-events".into(),
            },
        );
        selection.trace = Some(quantifier.variable().into());
        selections.push(selection);
    }

    assert!(matches!(
        fsl_package::original_source_operation(&world.package).and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&[]),
                ..fsl_package::EmitRequest::new(EmitLimits::fixture())
            })
        }),
        Err(fsl_package::EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    let without_selection = StateGraphIdentity::resolve(
        fsl_package::provide_package,
        &world.package,
        world.packages(),
        claim,
        &[],
        (fixture_bounds(), fixture_storage()),
        EmitLimits::fixture(),
    )
    .expect("the retained graph supplies identity without clock admission");

    let selected_readback = StateGraphIdentity::resolve(
        fsl_package::provide_package,
        &world.package,
        world.packages(),
        claim,
        &selections,
        (fixture_bounds(), fixture_storage()),
        EmitLimits::fixture(),
    )
    .expect("explicit selections permit complete identity read-back");
    assert_eq!(without_selection, selected_readback);

    let without_selection = ClauseHyperIdentity::resolve(
        fsl_package::provide_package,
        &world.package,
        world.packages(),
        hyper,
        &[],
        (fixture_bounds(), fixture_storage()),
        EmitLimits::fixture(),
    )
    .expect_err("the configured hyper clause still needs its own clock rows");
    assert!(
        format!("{without_selection}").contains("no selected clock configuration"),
        "unexpected refusal: {without_selection:?}"
    );
    ClauseHyperIdentity::resolve(
        fsl_package::provide_package,
        &world.package,
        world.packages(),
        hyper,
        &selections,
        (fixture_bounds(), fixture_storage()),
        EmitLimits::fixture(),
    )
    .expect("explicit selections permit complete hyper identity read-back");
    // Identity lookup has not supplied the absent clock rows to strict emission.
    assert!(matches!(
        fsl_package::original_source_operation(&world.package).and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&[]),
                ..fsl_package::EmitRequest::new(EmitLimits::fixture())
            })
        }),
        Err(fsl_package::EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&selections),
                ..fsl_package::EmitRequest::new(EmitLimits::fixture())
            })
        })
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
    let temporal = package.checked().temporal_clauses()[0].clause();
    let hyper = &package.checked().hyper_clauses()[0];
    let mut selections = crate::fill::tcb_01_event_position_selection(package);
    for quantifier in hyper.quantifiers() {
        let mut selection = fsl_package::temporal_clock_selection(
            package.checker_record().source().clone(),
            world.package.checker_record().hyper_clause_facts()[0].span(),
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "test-hyper-events".into(),
            },
        );
        selection.trace = Some(quantifier.variable().into());
        selections.push(selection);
    }
    let emit = EmitLimits::fixture();
    let emission = fsl_package::original_source_operation(package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&selections),
                ..fsl_package::EmitRequest::new(emit)
            })
        })
        .expect("the package emits");
    let read = fsl_package::read_evaluation_emission(
        package,
        &emission,
        fsl_semantics::library::LibraryName::new(package.checked().package_name())
            .expect("the package name is a library name"),
        world.packages(),
        emit.read_limits(),
        emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("the emission reads back");
    let cancel = Cancel::new();

    let clause_read_back = ClauseIdentity::resolve(
        fsl_package::provide_package,
        package,
        world.packages(),
        temporal,
        &selections,
        (fixture_bounds(), fixture_storage()),
        emit,
    )
    .expect("the temporal clause resolves");
    assert_eq!(
        ClauseIdentity::resolve_in(
            package,
            &read,
            temporal,
            fixture_bounds(),
            fixture_storage()
        ),
        Ok(clause_read_back.clone())
    );
    assert_eq!(
        StateGraphIdentity::resolve_in(&read, claim, fixture_bounds(), fixture_storage()),
        StateGraphIdentity::resolve(
            fsl_package::provide_package,
            package,
            world.packages(),
            claim,
            &selections,
            (fixture_bounds(), fixture_storage()),
            emit,
        )
    );
    assert_eq!(
        ClauseHyperIdentity::resolve_in(package, &read, hyper, fixture_bounds(), fixture_storage()),
        ClauseHyperIdentity::resolve(
            fsl_package::provide_package,
            package,
            world.packages(),
            hyper,
            &selections,
            (fixture_bounds(), fixture_storage()),
            emit,
        )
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

    let mut subject = world.subject(&["a"]);
    subject.simulation.input.source_read = Some(held);
    let resolve = |simulation: &_, bounds: &filament_exact::Bounds| {
        ClauseIdentity::resolve_for_run(
            fsl_package::provide_package,
            simulation,
            package,
            temporal,
            &selections,
            bounds,
            fixture_storage(),
        )
    };
    subject.simulation.limits.emit = emit;
    let reads = fsl_package::test_support::strict_read_count();
    let bounds = fixture_bounds();
    assert_eq!(resolve(&subject.simulation, &bounds), Ok(clause_read_back));
    assert_eq!(fsl_package::test_support::strict_read_count(), reads);
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let cancelled_bounds = filament_exact::Bounds::new(*bounds.limits(), cancelled.clone());
    assert!(matches!(
        resolve(&subject.simulation, &cancelled_bounds),
        Err(ClauseRootRefusal::Stopped(
            filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested
            }
        ))
    ));
    subject.simulation.limits.emit = under;
    assert!(matches!(
        resolve(&subject.simulation, &bounds),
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

    let symmetric_result: fsl_analyze::model_check::SettledStateGraphRun = symmetric
        .settle_requested_graph(symmetric_request, &mut graph_output_owner, &Cancel::new())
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
    crate::state_graph::assert_terminal_fields(
        symmetric_result.records[0][0].value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            certification: Certification::Uncertified,
        }),
        &mut graph_output_owner,
    );
    assert_eq!(
        symmetric_result.records[0][0].basis(),
        SettlementBasis::ClosedScope
    );

    let exhaustive_request = symmetric.request(
        &["a", "b", "c"],
        vec![symmetric.item("AlwaysReachesTwo")],
        no_samples(),
    );
    let exhaustive = symmetric
        .settle_requested_graph(exhaustive_request, &mut graph_output_owner, &Cancel::new())
        .expect("unreduced engine and certificate settlement complete");
    assert!(matches!(
        exhaustive.run.items[0][0].outcome,
        StateGraphOutcome::Holds { .. }
    ));
    crate::state_graph::assert_terminal_fields(
        exhaustive.records[0][0].value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }),
        &mut graph_output_owner,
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
    let por_result = por
        .settle_requested_graph(por_request, &mut graph_output_owner, &Cancel::new())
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
    for witness in paths {
        let replay = por.replay_witness(
            por.claim("ReachesTwo"),
            Some(binding.clone()),
            witness
                .path
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            witness.source.clone(),
            &["a", "b", "c"],
        );
        assert!(matches!(
            replay.settlement,
            GraphReplaySettlement::Reproduced
        ));
        assert_eq!(
            replay.evaluated_predicates,
            [(
                filament_checked::model::state_graph::PredicateRole::Target,
                true,
            )]
        );
    }
    assert_eq!(
        reductions,
        &[AppliedReduction::PartialOrder {
            proviso: fsl_replay::Proviso::BreadthFirstRevisit,
        }]
    );
    crate::state_graph::assert_terminal_fields(
        por_result.records[0][0].value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            certification: Certification::Uncertified,
        }),
        &mut graph_output_owner,
    );
    assert_eq!(
        por_result.records[0][0].basis(),
        SettlementBasis::ClosedScope
    );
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

    let settled = world
        .settle_requested_graph(request, &mut graph_output_owner, &Cancel::new())
        .expect("the request is settled");
    assert!(settled.run.graph.nodes.is_empty());
    assert!(matches!(
        settled.records[0][0].value().native_value(),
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let limits = ModelCheckLimits::default();
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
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
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        limits,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Witness {
                sources: sampled.clone(),
            },
            certification: Certification::Certified,
        }),
        &mut graph_output_owner,
    );
    assert_eq!(
        (
            record.label(),
            record.basis(),
            record.execution(),
            record.truth()
        ),
        (
            ResultLabel::Proved,
            SettlementBasis::DecisiveWitness,
            Execution::Completed,
            Truth::Satisfied
        )
    );
    assert_eq!(record.value().category(), Category::Success);
    let WitnessSource::Sampled(provenance) = &sampled[0] else {
        panic!("sampled: {sampled:?}");
    };
    let TerminalValue::Proved { basis, .. } = record.value().native_value() else {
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
    assert_eq!(record.method(), EXPLICIT_STATE);
    assert_eq!(
        (record.seed(), record.witness_samples(), record.max_depth()),
        (DEFAULT_WITNESS_SEED, limits.witness_samples, None)
    );
    assert_eq!(record.limits(), &limits.used());

    let exhaustive = TerminalValue::Proved {
        basis: ProofBasis::Exhaustive,
        certification: Certification::Certified,
    };
    let game = game_world(false, false, GUARDED);
    let mut result = run(
        game.request(&["g"], vec![game.item("Guarded")], no_samples()),
        &mut graph_output_owner,
    );
    let record = settle(
        &game,
        &["g"],
        "Guarded",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        no_samples(),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(exhaustive),
        &mut graph_output_owner,
    );
    assert_eq!(
        (record.label(), record.basis()),
        (ResultLabel::Proved, SettlementBasis::ClosedScope)
    );

    let job = job_world(true, false);
    let mut result = run(
        job.request(&["j"], vec![job.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let record = settle(
        &job,
        &["j"],
        "InOneWay",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        no_samples(),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(exhaustive),
        &mut graph_output_owner,
    );
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
}

/// FR-169-AC-9: a reduced state-graph proof keeps its reduction provenance
/// and is never reported as a certified exhaustive proof.
#[trace(
    "FR-169-AC-6",
    "FR-169-AC-9",
    "FR-621-AC-37",
    "FR-289-AC-3",
    "FR-1051-AC-43",
    "TC-773"
)]
#[test]
fn a_reduced_holds_outcome_settles_uncertified_with_its_reductions() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(matches!(
        instance.outcome,
        StateGraphOutcome::Witnessed { .. }
    ));
    let witnessed = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        no_samples(),
        &mut graph_output_owner,
    );
    let (witnessed_terminal, _) = fsl_replay::TerminalRecord::of_state_graph(
        fsl_foundation::RequestIndex::new(2),
        fsl_foundation::BackendId::new(fsl_analyze::model_check::manifest::BACKEND_ID),
        witnessed,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the original owning certificate and witness replay retain their context");
    assert!(witnessed_terminal
        .transfer_context()
        .is_some_and(|context| context.matches_value(witnessed_terminal.value())));
    let reductions = vec![AppliedReduction::PartialOrder {
        proviso: fsl_replay::Proviso::BreadthFirstRevisit,
    }];
    let reduced_outcome = StateGraphOutcome::HoldsReduced {
        reductions: reductions.clone(),
        witnesses: None,
    };
    let mut reduced = with_outcome(&mut instance, reduced_outcome);

    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut reduced,
        no_samples(),
        &mut graph_output_owner,
    );

    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Reduced { reductions },
            certification: Certification::Uncertified,
        }),
        &mut graph_output_owner,
    );
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);

    let (mut terminal, record) = fsl_replay::TerminalRecord::of_state_graph(
        fsl_foundation::RequestIndex::new(3),
        fsl_foundation::BackendId::new(fsl_analyze::model_check::manifest::BACKEND_ID),
        record,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the same request retains the original native row");
    assert!(
        terminal.transfer_context().is_none(),
        "a supplied witness-free reduced result keeps its label without native checked custody"
    );
    let item = fsl_replay::OutcomeItem::from_state_graph_using(
        &mut terminal,
        &record,
        &mut graph_output_owner,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
    .expect("the same request admits its native accounting projection");
    let wire = serde_json::to_value(item).expect("the state-graph terminal record writes");
    assert_eq!(wire["request_index"], 3);
    let accounting = &wire["accounting"];
    assert_eq!(accounting["method"], "exploration");
    assert!(accounting.get("max_depth").is_none());
    assert_eq!(accounting["seed"], record.seed().to_string());
    assert_eq!(accounting["witness_samples"], record.witness_samples());
    for &(limit, value) in record.limits() {
        assert_eq!(accounting["limits"][limit.as_str()], value);
    }
}

/// FR-169-AC-9: a state-graph reduction rejected by its preservation table
/// settles with the state-graph form and reduction named on the cause.
#[trace("FR-169-AC-9")]
#[test]
fn a_non_preserving_state_graph_reduction_settles_with_its_form() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let rejected_outcome = StateGraphOutcome::ReductionNotPreserving {
        reduction: fsl_foundation::ReductionKind::Symmetry,
        form: fsl_replay::StateGraphPropertyForm::UniquePath,
    };
    let mut rejected = with_outcome(&mut instance, rejected_outcome);

    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut rejected,
        no_samples(),
        &mut graph_output_owner,
    );

    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
            reduction: fsl_foundation::ReductionKind::Symmetry,
            form: fsl_replay::StateGraphPropertyForm::UniquePath,
        })),
        &mut graph_output_owner,
    );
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Witnessed { certificate, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let ranks = ranks_of(certificate);

    let removed = config(&world, 2, 2);
    let closure = certificate
        .closure
        .iter()
        .filter(|&state| *state != removed)
        .cloned()
        .collect();
    let removed_candidate = with_ranks(closure, &ranks);
    let mut changed = ranks.clone();
    changed.insert(config(&world, 1, 0), 2);
    let changed_candidate = with_ranks(certificate.closure.clone(), &changed);
    let mut unranked = ranks.clone();
    unranked.remove(&config(&world, 0, 0));
    let unranked_candidate = with_ranks(certificate.closure.clone(), &unranked);
    let stopped_candidate = certificate.clone();
    let mut settled = |certificate: StateGraphCertificate, limits| {
        settle(
            &world,
            AB,
            "ReachesTwo",
            &mut with_certificate(&mut instance, certificate),
            limits,
            &mut graph_output_owner,
        )
    };
    assert_rejected(
        &settled(removed_candidate, no_samples()),
        CertificateRule::SuccessorMissing,
        config(&world, 1, 2).min(config(&world, 2, 1)),
    );

    assert_rejected(
        &settled(changed_candidate, no_samples()),
        CertificateRule::RankBroken,
        config(&world, 0, 0),
    );

    assert_rejected(
        &settled(unranked_candidate, no_samples()),
        CertificateRule::RankMissing,
        config(&world, 0, 0),
    );

    let mut limits = no_samples();
    limits.limits.max_states = 2;
    let stopped = settled(stopped_candidate, limits);
    crate::state_graph::assert_terminal_fields(
        stopped.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::MaxStates.stop_record(2, None)),
        })),
        &mut graph_output_owner,
    );
    assert_eq!(
        (
            stopped.label(),
            stopped.basis(),
            stopped.execution(),
            stopped.truth()
        ),
        (
            ResultLabel::Failed,
            SettlementBasis::Unavailable,
            Execution::ResourceIncomplete,
            Truth::Unavailable
        )
    );
    assert_eq!(stopped.value().category(), Category::Incomplete);
    let reached = stopped.stop().expect("the record names its stop");
    assert_eq!(
        (reached.setting, reached.bound),
        (Some("model_check.max_states"), Some(2))
    );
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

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
    let mut hand_built = OwnedInstance::new(StateGraphInstanceOutcome {
        over: Some(world.reference("a")),
        outcome: StateGraphOutcome::Witnessed {
            paths: stand_ins(1),
            certificate: with_ranks(states.keys().cloned().collect(), &ranks),
        },
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    });
    assert_rejected(
        &settle(
            &world,
            AB,
            "Divides",
            &mut hand_built,
            no_samples(),
            &mut graph_output_owner,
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
    let mut all_one = OwnedInstance::new(StateGraphInstanceOutcome {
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
    });
    assert_rejected(
        &settle(
            &unsequenced,
            &["j"],
            "InOneWay",
            &mut all_one,
            no_samples(),
            &mut graph_output_owner,
        ),
        CertificateRule::CountBroken,
        state_where(&unsequenced, &["j"], |state| flags(state) == (0, 0, 0)),
    );

    let sequenced = job_world(true, false);
    let mut result = run(
        sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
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
            &mut with_certificate(&mut instance, reversed),
            no_samples(),
            &mut graph_output_owner,
        ),
        CertificateRule::OrderBroken,
        first_not_to,
    );
}

/// FR-169-AC-11 (settlement half): §7.1's subject with universe `{a}`,
/// initial `va = 0` and TC-592's guard, with a hand-built `Witnessed`
/// certificate of its 3 states ranked 2, 1 and 0 for `ReachesTwo`, settles
/// `inconclusive`, `CertificateRejected{BadState, at}` at `va = 2`, never
/// `proved`.
#[trace("TC-644", "FR-169-AC-11")]
#[test]
fn a_bad_state_certificate_settles_certificate_rejected() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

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
    let mut instance = OwnedInstance::new(StateGraphInstanceOutcome {
        over: Some(world.reference("a")),
        outcome: StateGraphOutcome::Witnessed {
            paths: stand_ins(1),
            certificate: with_ranks(states.keys().cloned().collect(), &ranks),
        },
        sampled: Vec::new(),
        walks_stopped: 0,
        boundary_states: 0,
    });
    assert_rejected(
        &settle(
            &world,
            &["a"],
            "ReachesTwo",
            &mut instance,
            no_samples(),
            &mut graph_output_owner,
        ),
        CertificateRule::BadState,
        va(2),
    );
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let reached = ModelCheckLimit::MaxStates.stop_record(2, None);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 2;
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::WitnessedUnchecked { paths, .. } = &instance.outcome else {
        panic!("unchecked: {:?}", instance.outcome);
    };
    let sources: Vec<WitnessSource> = paths.iter().map(|path| path.source.clone()).collect();
    assert!(matches!(sources[..], [WitnessSource::Sampled(_)]));
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        limits,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::WellDefinednessUnchecked { sources })),
        &mut graph_output_owner,
    );
    assert_eq!(
        (
            record.label(),
            record.basis(),
            record.execution(),
            record.truth()
        ),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!(record.stop().and_then(|stop| stop.setting), reached.setting);
    match record.end() {
        Some(actual) => crate::state_graph::assert_end_fields(
            actual,
            &RunEnd::Stopped(reached.clone()),
            &mut graph_output_owner,
        ),
        None => panic!("the sampled witnesses retain their stopped end"),
    }

    limits.witness_samples = 0;
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(
        matches!(instance.outcome, StateGraphOutcome::NoDecision { .. }),
        "{:?}",
        instance.outcome
    );
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        limits,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(reached.clone()),
        })),
        &mut graph_output_owner,
    );
    assert_eq!(
        (record.label(), record.execution()),
        (ResultLabel::Failed, Execution::ResourceIncomplete)
    );
    assert_eq!(record.stop().and_then(|stop| stop.setting), reached.setting);
}

/// Assert `record` settles `refuted` on `basis`, category violation.
fn assert_refuted(record: &StateGraphRecord, basis: SettlementBasis) {
    assert!(
        matches!(record.value().native_value(), TerminalValue::Refuted),
        "{:?}",
        record.value()
    );
    assert_eq!(
        (
            record.label(),
            record.basis(),
            record.execution(),
            record.truth()
        ),
        (
            ResultLabel::Refuted,
            basis,
            Execution::Completed,
            Truth::Violated
        )
    );
    assert_eq!(record.value().category(), Category::Violation);
}

/// FR-169-AC-1, AC-2: `ReachesTwo` with `witness_samples` 0 settles
/// `proved`, `decisive-witness`, `Proved{Witness{[Explored]}, Certified}`,
/// success, its record naming 0 walks; `ReachesThree` returns `Trapped` and
/// settles `refuted`, `closed-scope`, violation (V-10), only after its trap
/// replays.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-2")]
#[test]
fn an_explored_witness_proves_and_a_replayed_trap_refutes() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(&format!("{REACHES_TWO}{REACHES_THREE}"), &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        no_samples(),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Proved {
            basis: ProofBasis::Witness {
                sources: vec![WitnessSource::Explored],
            },
            certification: Certification::Certified,
        }),
        &mut graph_output_owner,
    );
    assert_eq!(record.basis(), SettlementBasis::DecisiveWitness);
    assert_eq!(record.value().category(), Category::Success);
    assert_eq!((record.witness_samples(), record.walks_stopped()), (0, 0));

    let mut result = run(
        world.request(AB, vec![world.item("ReachesThree")], no_samples()),
        &mut graph_output_owner,
    );
    let mut trapped = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(matches!(trapped.outcome, StateGraphOutcome::Trapped { .. }));
    let record = settle(
        &world,
        AB,
        "ReachesThree",
        &mut trapped,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_refuted(&record, SettlementBasis::ClosedScope);
}

/// FR-169-AC-1, AC-3: §7.2's `CanStillWin` returns `Trapped` at `Lost` and
/// settles `refuted`, `closed-scope` (V-10); §7.3's `InOneWay` over the
/// unsequenced job returns `PathPair` and settles `refuted`,
/// `decisive-counterexample` (V-4), each after its evidence replays.
#[trace("TC-594", "FR-169-AC-1", "FR-169-AC-3")]
#[test]
fn a_replayed_trap_and_path_pair_refute() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let game = game_world(false, false, CAN_STILL_WIN);
    let mut result = run(
        game.request(&["g"], vec![game.item("CanStillWin")], no_samples()),
        &mut graph_output_owner,
    );
    let mut trapped = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(matches!(trapped.outcome, StateGraphOutcome::Trapped { .. }));
    assert_refuted(
        &settle(
            &game,
            &["g"],
            "CanStillWin",
            &mut trapped,
            no_samples(),
            &mut graph_output_owner,
        ),
        SettlementBasis::ClosedScope,
    );

    let job = job_world(false, false);
    let mut result = run(
        job.request(&["j"], vec![job.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let mut pair = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(matches!(pair.outcome, StateGraphOutcome::PathPair { .. }));
    assert_refuted(
        &settle(
            &job,
            &["j"],
            "InOneWay",
            &mut pair,
            no_samples(),
            &mut graph_output_owner,
        ),
        SettlementBasis::DecisiveCounterexample,
    );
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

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
    let mut result = run(request, &mut graph_output_owner);
    let mut horizon = Settling {
        method: StateGraphMethod {
            max_depth: Some(3),
            state_constraint: false,
            ..method(no_samples())
        },
        ..Settling::of(no_samples())
    };
    let trap = settle_with(
        &game,
        &["g"],
        "CanStillWin",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        &mut horizon,
        &mut graph_output_owner,
    );
    assert_refuted(&trap, SettlementBasis::ClosedScope);
    let bound = settle_with(
        &game,
        &["g"],
        "Fifty",
        &mut OwnedInstance::in_slot(&mut result.items[1], 0),
        &mut horizon,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        bound.value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 3 })),
        &mut graph_output_owner,
    );
    assert_eq!(
        (
            bound.label(),
            bound.basis(),
            bound.execution(),
            bound.truth()
        ),
        (
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending
        )
    );
    assert_eq!(
        (bound.max_depth(), bound.stop().map(|stop| stop.setting)),
        (Some(3), None)
    );
    assert_eq!(bound.limits(), &no_samples().used());

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut limits = no_samples();
    limits.limits.max_states = 2;
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let stopped = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        limits,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        stopped.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::MaxStates.stop_record(2, None)),
        })),
        &mut graph_output_owner,
    );
    assert_eq!(
        stopped.stop().and_then(|stop| stop.setting),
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
    let mut result = run(
        guarded.request(&["a"], vec![guarded.item("ReachesThree")], no_samples()),
        &mut graph_output_owner,
    );
    let mut undecided = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(
        matches!(&undecided.outcome, StateGraphOutcome::NoDecision { end: RunEnd::Completed, open }
            if open.contains(&OpenCause::UndecidedSuccessor)),
        "{:?}",
        undecided.outcome
    );
    crate::state_graph::assert_terminal_fields(
        settle(
            &guarded,
            &["a"],
            "ReachesThree",
            &mut undecided,
            no_samples(),
            &mut graph_output_owner,
        )
        .value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)),
        &mut graph_output_owner,
    );

    let empty = World::new(
        config_version(),
        &format!("{CONFIG_CONTRACT}{REACHES_TWO}"),
        &[],
    );
    let mut result = run(
        empty.request(AB, vec![empty.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut none = OwnedInstance::in_slot(&mut result.items[0], 0);
    crate::state_graph::assert_outcome_fields(
        &(none.outcome),
        &(StateGraphOutcome::NoInitialState),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        settle(
            &empty,
            AB,
            "ReachesTwo",
            &mut none,
            no_samples(),
            &mut graph_output_owner,
        )
        .value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)),
        &mut graph_output_owner,
    );
}

/// FR-169-AC-19: a completed `NoDecision` with a `ConstraintBoundary` open
/// cause settles `inconclusive`, `ConstraintReached` with the run's boundary
/// states, ahead of a search horizon, and `UndecidedSuccessor` comes before
/// it; no evidence is replayed.
#[trace("TC-594", "FR-169-AC-19")]
#[test]
fn a_boundary_open_cause_settles_constraint_reached_after_an_undecided_one() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    for (open, expected_boundary_states) in [
        (vec![OpenCause::ConstraintBoundary], Some(2)),
        (
            vec![OpenCause::MaxDepth, OpenCause::ConstraintBoundary],
            Some(2),
        ),
        (
            vec![OpenCause::ConstraintBoundary, OpenCause::UndecidedSuccessor],
            None,
        ),
    ] {
        let mut original_instance = OwnedInstance::in_slot(&mut result.items[0], 0);
        let instance_outcome = StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open: open.iter().copied().collect(),
        };
        let mut instance = with_outcome(&mut original_instance, instance_outcome);
        instance.boundary_states = 2;
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &mut instance,
            no_samples(),
            &mut graph_output_owner,
        );
        match (expected_boundary_states, record.value().native_value()) {
            (
                Some(expected),
                TerminalValue::Inconclusive(InconclusiveCause::ConstraintReached {
                    boundary_states,
                }),
            ) => assert_eq!(*boundary_states, expected, "{open:?}"),
            (None, TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor)) => {}
            _ => panic!("the original boundary/undecided precedence must be retained: {open:?}"),
        }
        assert_eq!(
            (record.label(), record.basis()),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
    }
}

/// FR-255-AC-44: a one-byte retention allowance stops a state-graph run
/// before it stores the first successor its expansion returns.
#[trace("FR-255-AC-44")]
#[test]
fn a_one_byte_retention_allowance_stops_a_state_graph_before_its_first_successor() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    use fsl_foundation::Setting;
    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let run_with = |bound: Option<u64>,
                    output_owner: &mut fsl_foundation::budget::OutputAdmission| {
        let mut engines = fsl_analyze::analyze::EngineBounds::default();
        if let Some(bound) = bound {
            assert!(engines.set(Setting::AnalysisRetainedBytes, bound));
        }
        let retained = engines.item_budget(&Cancel::new());
        let mut request = world.request(AB, vec![world.item("ReachesTwo")], no_samples());
        request.retained = Some(&retained);
        check_state_graph(request, &mut crate::route::TestRoot::new().exec())
            .expect("the subject is checked")
    };
    let stopped = run_with(Some(1), &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(stopped.graph.end),
        &(RunEnd::Stopped(ModelCheckLimit::AnalysisRetainedBytes.stop_record(1, None))),
        &mut graph_output_owner,
    );
    assert_eq!(stopped.graph.nodes.len(), 1, "only the one initial state");
    assert!(stopped.graph.edges.is_empty());
    let again = run_with(Some(1), &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(stopped.graph.end),
        &(again.graph.end),
        &mut graph_output_owner,
    );
    let published = run_with(None, &mut graph_output_owner);
    crate::state_graph::assert_end_fields(
        &(published.graph.end),
        &(RunEnd::Completed),
        &mut graph_output_owner,
    );
}

/// A real path ending at zero cannot witness the claim that its endpoint is two.
#[trace("TC-594", "FR-169-AC-1")]
#[test]
fn a_candidate_with_the_wrong_witness_target_never_settles_decisively() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let reaches_zero =
        "possible ReachesZero using v over (c: Config::ConfigVersion) { c.versionNumber = 0 }\n";
    let world = config_world(&format!("{REACHES_TWO}{reaches_zero}"), &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let other = run(
        world.request(AB, vec![world.item("ReachesZero")], no_samples()),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Witnessed { paths: to_zero, .. } = &other.items[0][0].outcome else {
        panic!("the native path to zero is a witness for its own claim");
    };
    let StateGraphOutcome::Witnessed { paths, .. } = &mut result.items[0][0].outcome else {
        panic!("the native claim has its intact certificate");
    };
    *paths = to_zero
        .iter()
        .map(|witness| GraphWitness {
            path: witness
                .path
                .copy_within(fixture_bounds(), fixture_storage())
                .unwrap_or_else(|stop| std::panic::panic_any(stop)),
            source: witness.source.clone(),
        })
        .collect();
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        no_samples(),
        &mut graph_output_owner,
    );
    let TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(DisagreementCause::Verdicts {
        proved,
        replayed,
    })) = record.value().native_value()
    else {
        panic!("the original replay verdict disagreement must remain typed");
    };
    assert_eq!(
        *proved,
        ReplayResultVerdict::from_category(Category::Success)
    );
    assert_eq!(
        *replayed,
        ReplayResultVerdict::from_category(Category::Violation)
    );
    assert_eq!(record.label(), ResultLabel::Inconclusive);
}

/// FR-169-AC-16 (TC-594): a claim with no FR-125 instances gets one
/// item-level NoInstance marker and terminal record before any graph state
/// is explored; it does not invoke evidence replay.
#[trace("TC-594", "FR-169-AC-16")]
#[test]
fn a_claim_with_no_instances_settles_no_instance_without_exploration() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world_over("", REACHES_TWO, &[], &[vec![]]);
    let mut result = run(
        world.request(&[], vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    assert!(result.graph.nodes.is_empty());
    if result.items[0].len() != 1 {
        panic!(
            "expected one item-level NoInstance marker: {:?}",
            result.items[0]
        );
    }
    let mut marker = OwnedInstance::in_slot(&mut result.items[0], 0);
    crate::state_graph::assert_outcome_fields(
        &(marker.outcome),
        &(StateGraphOutcome::NoInstance),
        &mut graph_output_owner,
    );

    let record = settle(
        &world,
        &[],
        "ReachesTwo",
        &mut marker,
        no_samples(),
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Inconclusive(InconclusiveCause::NoInstance)),
        &mut graph_output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.truth(), Truth::Pending);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert_eq!(record.execution(), Execution::Completed);
    assert_eq!(record.stop(), None);
    assert_eq!(record.value().category(), Category::Inconclusive);
    assert_eq!(record.method(), EXPLICIT_STATE);
    assert_eq!(record.seed(), DEFAULT_WITNESS_SEED);
    assert_eq!(record.walks_stopped(), 0);
}

/// FR-169-AC-14 (TC-1197): a malformed closure certificate settles
/// inconclusive before any witness replay is requested.
#[trace("TC-1197", "FR-169-AC-14")]
#[test]
fn a_malformed_state_graph_certificate_settles_inconclusive() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
    let candidate = certificate_slot(&mut original).clone();
    let mut malformed = with_certificate(&mut original, candidate);
    let StateGraphOutcome::Witnessed { certificate, .. } = &mut malformed.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            malformed.outcome
        );
    };
    let duplicate_state = certificate.closure[0].clone();
    certificate.closure[1] = duplicate_state.clone();

    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut malformed,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert!(matches!(record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::Malformed,
            at,
        }) if matches!(at.as_locus(), CertificateLocus::ModelKey(state) if state == &duplicate_state)
    ));
}

/// FR-169-AC-15 (TC-644): the wrong-form `counts` list settles as a
/// malformed certificate rejection at closure state 0, never as a proof.
#[trace("TC-644", "FR-169-AC-15")]
#[test]
fn a_certificate_with_the_other_forms_list_settles_inconclusive() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
    let candidate = certificate_slot(&mut original).clone();
    let mut malformed = with_certificate(&mut original, candidate);
    let StateGraphOutcome::Witnessed { certificate, .. } = &mut malformed.outcome else {
        panic!(
            "the run returns a witnessed certificate: {:?}",
            malformed.outcome
        );
    };
    let closure_state_zero = certificate.closure[0].clone();
    certificate.counts.push((0, 1, 0));

    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut malformed,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Inconclusive);
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
    assert!(matches!(record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
            rule: CertificateRule::Malformed,
            at,
        }) if matches!(at.as_locus(), CertificateLocus::ModelKey(state) if state == &closure_state_zero)
    ));
}

/// FR-169-AC-14 (TC-1197): every named malformed closure/rank/count variant
/// is rejected by settlement at the same typed locus as certificate checking.
#[trace("TC-1197", "FR-169-AC-14")]
#[test]
fn each_malformed_certificate_variant_settles_before_replay() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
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
        let mut instance = with_certificate(&mut original, candidate);
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &mut instance,
            no_samples(),
            &mut graph_output_owner,
        );
        let (form, written) = written_locus(&locus);
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            record.value().native_value()
        else {
            panic!("the original rejection must retain its typed rule and locus");
        };
        assert_eq!(*rule, CertificateRule::Malformed);
        crate::state_graph::assert_graph_locus_fields(at.as_locus(), &locus);
        assert_eq!(
            (record.label(), record.basis()),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
        assert_written_rejection(
            record
                .retain_terminal(
                    RequestIndex::new(0),
                    fsl_foundation::BackendId::new("en-1"),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("the original owner retains the actual rejection")
                .0
                .into_value(),
            "malformed",
            form,
            &written,
            &mut graph_output_owner,
        );
    }

    let sequenced = job_world(true, false);
    let mut result = run(
        sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Holds { certificate } = &original.outcome else {
        panic!("the sequenced count claim holds: {:?}", original.outcome);
    };
    let count_index = usize::try_from(certificate.counts[0].0).expect("count index");
    let mut bad_count = certificate.clone();
    bad_count.counts[0].1 = 3;
    let expected_count_locus = certificate.closure[count_index].clone();
    let expected_count_wire = state_locus(&certificate.closure[count_index]);
    let mut instance = with_certificate(&mut original, bad_count);
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        &mut instance,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_rejected(&record, CertificateRule::Malformed, expected_count_locus);
    assert_written_rejection(
        record
            .retain_terminal(
                RequestIndex::new(0),
                fsl_foundation::BackendId::new("en-1"),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the original owner retains the actual rejection")
            .0
            .into_value(),
        "malformed",
        "StateLocus",
        &expected_count_wire,
        &mut graph_output_owner,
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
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
        let mut instance = with_certificate(&mut original, candidate);
        let record = settle(
            &world,
            AB,
            "ReachesTwo",
            &mut instance,
            no_samples(),
            &mut graph_output_owner,
        );
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            record.value().native_value()
        else {
            panic!("the original rejection must retain its typed rule and locus");
        };
        assert_eq!(*rule, CertificateRule::Malformed);
        crate::state_graph::assert_graph_locus_fields(at.as_locus(), &locus);
        assert_eq!(
            (record.label(), record.basis()),
            (ResultLabel::Inconclusive, SettlementBasis::Unsettled)
        );
    }
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut original,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Proved);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));

    let sequenced = job_world(true, false);
    let mut result = run(
        sequenced.request(&["j"], vec![sequenced.item("InOneWay")], no_samples()),
        &mut graph_output_owner,
    );
    let mut original = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Holds { certificate } = &original.outcome else {
        panic!("the sequenced count claim holds: {:?}", original.outcome);
    };
    let mut wrong_form = certificate.clone();
    wrong_form.ranks.push((0, 0));
    let expected_form_locus = certificate.closure[0].clone();
    let mut instance = with_certificate(&mut original, wrong_form);
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        &mut instance,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_rejected(&record, CertificateRule::Malformed, expected_form_locus);

    drop(instance);
    let record = settle(
        &sequenced,
        &["j"],
        "InOneWay",
        &mut original,
        no_samples(),
        &mut graph_output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Proved);
    assert!(matches!(
        record.value().native_value(),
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_replayable_kernel_world("", DIVIDES, AB, &[vec![0, 0]]);
    let mut result = run(
        world.request(AB, vec![world.item("Divides")], no_samples()),
        &mut graph_output_owner,
    );
    let record = settle(
        &world,
        AB,
        "Divides",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        no_samples(),
        &mut graph_output_owner,
    );
    assert_refuted(&record, SettlementBasis::DecisiveCounterexample);
    let undefined = record.undefined().expect("the record names the site");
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
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world =
        config_replayable_kernel_world("", &format!("{REACHES_TWO}{DIVIDES}"), AB, &[vec![0, 0]]);
    let limits = ModelCheckLimits::default();
    let mut result = run(
        world.request(AB, vec![world.item("Divides")], limits),
        &mut graph_output_owner,
    );
    let mut undefined = OwnedInstance::in_slot(&mut result.items[0], 0);
    assert!(matches!(undefined.sampled.as_slice(), [Some(_)]));
    let record = settle(
        &world,
        AB,
        "Divides",
        &mut undefined,
        limits,
        &mut graph_output_owner,
    );
    assert_refuted(&record, SettlementBasis::DecisiveCounterexample);
    assert!(record.undefined().is_some());

    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], limits),
        &mut graph_output_owner,
    );
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut OwnedInstance::in_slot(&mut result.items[0], 0),
        limits,
        &mut graph_output_owner,
    );
    let TerminalValue::Proved {
        basis: ProofBasis::Witness { sources },
        certification: Certification::Certified,
    } = record.value().native_value()
    else {
        panic!("proved: {:?}", record.value());
    };
    assert!(matches!(sources[..], [WitnessSource::Sampled(_)]));
    assert_eq!(record.basis(), SettlementBasis::DecisiveWitness);
    assert_eq!(record.method(), EXPLICIT_STATE);
    assert!(record.end().is_none());
}

/// FR-168's one witness per initial state, guarded by the map: a
/// `Witnessed` outcome with no witness for its initial state never settles
/// `proved`, even with an accepted certificate; it settles `failed`,
/// replaying nothing.
#[trace("TC-643")]
#[test]
fn a_witnessed_outcome_missing_a_witness_never_settles_proved() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Witnessed { certificate, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let empty_outcome = StateGraphOutcome::Witnessed {
        paths: Vec::new(),
        certificate: certificate.clone(),
    };
    let mut empty = with_outcome(&mut instance, empty_outcome);
    let record = settle(
        &world,
        AB,
        "ReachesTwo",
        &mut empty,
        no_samples(),
        &mut graph_output_owner,
    );
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Failed
    ));
}

/// FR-410-AC-3 (settlement half): a request whose claim triple does not
/// resolve in the request's recompiled package settles `Failed`; no
/// certificate is checked and no evidence replayed. `ReachesTwo`'s triple
/// names a node the package of `ReachesThree` does not hold.
#[trace("TC-1140", "FR-410-AC-3")]
#[test]
fn a_claim_the_request_package_does_not_hold_settles_failed() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let foreign = config_world(REACHES_THREE, &[(0, 0)]);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        ),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let foreign_subject = foreign.subject(AB);
    let checked = fsl_replay::checked_subject(
        &foreign_subject.simulation,
        foreign_subject
            .proof_bounds
            .iter()
            .map(FixtureCheckedCopy::fixture_copy)
            .collect(),
    )
    .expect("the selected foreign owner");
    let record = transact(&mut instance, |native| {
        settle_state_graph(
            native,
            fsl_replay::GraphSettlementRequest {
                context: StateGraphSettlementContext::new(
                    &method(ModelCheckLimits::default()),
                    &checked,
                    world.claim("ReachesTwo"),
                    &[],
                ),
                replay: Err(fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "test",
                        "unresolved-claim-has-no-replay",
                    ),
                )),
            },
            &mut graph_output_owner,
            &mut crate::route::TestRoot::new().exec(),
        )
    })
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Failed
    ));
}

/// QSL-1108 (SR-17236 FND-002): a request whose handle is cancelled before
/// `settle_state_graph` stops at the claim-root resolution, which settles
/// `Incomplete(Cancelled)` (not `Failed`) for a witnessed outcome that would
/// otherwise prove; nothing is checked or replayed.
#[trace("TC-1140")]
#[test]
fn a_cancelled_request_settles_incomplete_before_any_replay() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(
            AB,
            vec![world.item("ReachesTwo")],
            ModelCheckLimits::default(),
        ),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let mut live = Settling::of(no_samples());
    let proved = settle_with(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        &mut live,
        &mut graph_output_owner,
    );
    assert!(
        matches!(proved.value().native_value(), TerminalValue::Proved { .. }),
        "the same request proves when it is not cancelled: {:?}",
        proved.value()
    );

    let mut cancelled = Settling::of(no_samples());
    cancelled.cancel.cancel(CancelCause::Requested);
    let record = settle_with(
        &world,
        AB,
        "ReachesTwo",
        &mut instance,
        &mut cancelled,
        &mut graph_output_owner,
    );
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(fsl_foundation::stop_record::StopRecord::interruption(
                CancelCause::Requested,
            )),
        })),
        &mut graph_output_owner,
    );
    assert_eq!(record.execution(), Execution::ResourceIncomplete);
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
        let input = PackageModelInput::of_bounded(
            &bare,
            world.packages(),
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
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
            fixture_bounds(),
            fixture_storage(),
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
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .into_iter()
        .next()
        .expect("one record");
        let report = *record.state_graph.expect("a state-graph record");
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
        (report.record, decided)
    };
    for (altered, other) in [(alter_a as AlterEvidence, "62"), (alter_b, "61")] {
        let (value, decided) = item((3, 3), altered);
        assert!(
            matches!(value.value().native_value(), TerminalValue::Refuted),
            "{value:?}"
        );
        assert_eq!(decided, Some(other.to_owned()));
    }
    for (starts, altered) in [((3, 0), alter_a as AlterEvidence), ((0, 3), alter_b)] {
        let (value, decided) = item(starts, altered);
        assert!(
            matches!(
                value.value().native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
                    Code::StaleDependency
                ))
            ),
            "{starts:?}: {value:?}"
        );
        assert_eq!(decided, None);
    }
}

/// FR-255-AC-1: the claim-root read and emission observe their own caller
/// bounds. Each denial keeps the stage's setting and configured bound.
#[trace("TC-3242", "FR-255-AC-1")]
#[test]
fn a_state_graph_claim_root_read_one_under_i2_input_bytes_names_the_setting() {
    use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
    use fsl_foundation::Setting;
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let size = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest {
                temporal_selections: Some(&crate::fill::tcb_01_event_position_selection(
                    &world.package,
                )),
                ..fsl_package::EmitRequest::new(EmitLimits::fixture())
            })
        })
        .expect("the package emits")
        .package()
        .bytes()
        .len();
    let read_limit = |bound| {
        EmitLimits::fixture().with_read(fsl_package::V2ReadLimits {
            artifact_bytes: bound,
            ..fsl_package::V2ReadLimits::bounded(0)
        })
    };
    let mut settle_under = |limits| {
        let mut subject = world.subject(AB);
        subject.simulation.limits.emit = limits;
        let checked = fsl_replay::checked_subject(
            &subject.simulation,
            subject
                .proof_bounds
                .iter()
                .map(FixtureCheckedCopy::fixture_copy)
                .collect(),
        )
        .expect("the original owner with its configured reader ceiling");
        transact(&mut instance, |native| {
            let StateGraphOutcome::Witnessed { paths, .. } = &native.outcome else {
                panic!("the native possible claim has its genuine witness");
            };
            let evidence = GraphEvidence::Witness {
                paths: paths
                    .iter()
                    .map(|path| {
                        (
                            WitnessPath::Path(
                                path.path
                                    .copy_within(fixture_bounds(), fixture_storage())
                                    .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                            ),
                            path.source.clone(),
                        )
                    })
                    .collect(),
                over: native
                    .over
                    .as_ref()
                    .map(|reference| ModelInstance {
                        population: subject.simulation.universes[0].population.clone(),
                        key: reference.object().as_str().to_owned(),
                    })
                    .into_iter()
                    .collect(),
            };
            let replay = world.replay_data(
                world.claim("ReachesTwo"),
                &evidence,
                AB,
                fsl_replay::ReplayLimits::default(),
            );
            settle_state_graph(
                native,
                fsl_replay::GraphSettlementRequest {
                    context: StateGraphSettlementContext::new(
                        &method(no_samples()),
                        &checked,
                        world.claim("ReachesTwo"),
                        &crate::fill::tcb_01_event_position_selection(&world.package),
                    ),
                    replay,
                },
                &mut graph_output_owner,
                &mut crate::route::TestRoot::new().exec(),
            )
        })
        .expect("the fixture native construction succeeds")
    };
    assert!(!matches!(
        settle_under(read_limit(size)).value().native_value(),
        TerminalValue::Failed
    ));
    let record = settle_under(read_limit(size - 1));
    let emit_record = settle_under(EmitLimits::fixture().with_output_bytes(1));
    crate::state_graph::assert_terminal_fields(
        record.value(),
        &(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::I2InputBytes.stop_record((size - 1) as u64, None)),
        })),
        &mut graph_output_owner,
    );
    assert_eq!(
        record.stop().map(|stop| (stop.setting, stop.bound)),
        Some((
            Some(ModelCheckLimit::I2InputBytes.setting()),
            Some((size - 1) as u64)
        ))
    );
    assert_eq!(ModelCheckLimit::I2InputBytes.setting(), "i2.input_bytes");

    let emit_stop = StopRecord::limit(
        StopCause::InputLimit,
        Setting::EmitOutputBytes.name(),
        1,
        StopNeeded {
            amount: filament_exact::Needed::Exact(2),
            unit: StopUnit::Bytes,
        },
    )
    .expect("an E4 byte bound is an input-byte kind");
    assert_eq!(emit_record.stop(), Some(&emit_stop));
    crate::state_graph::assert_terminal_fields(
        emit_record.value(),
        &TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(emit_stop),
        }),
        &mut graph_output_owner,
    );
}

/// FSpec FR-393 and FR-181: the evidence of a bound instance, over a path
/// with transitions, is one `ItemEvidence` entry of the pinned schema. Every
/// object reference in it, the instance key and each receiver, spells its
/// identity as the lowercase hex of its UTF-8 bytes, and the item-level
/// binding writes the same value.
#[trace("TC-3219", "FR-628-AC-4", "FR-621-AC-24")]
#[test]
fn graph_evidence_over_an_object_reference_validates() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let world = config_world(REACHES_TWO, &[(0, 0)]);
    let mut result = run(
        world.request(AB, vec![world.item("ReachesTwo")], no_samples()),
        &mut graph_output_owner,
    );
    let mut instance = OwnedInstance::in_slot(&mut result.items[0], 0);
    let StateGraphOutcome::Witnessed { paths, .. } = &instance.outcome else {
        panic!("witnessed: {:?}", instance.outcome);
    };
    let bound = instance.over.as_ref().expect("an object parameter");
    let evidence = GraphEvidence::Witness {
        paths: paths
            .iter()
            .map(|found| {
                (
                    WitnessPath::Path(
                        found
                            .path
                            .copy_within(fixture_bounds(), fixture_storage())
                            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
                    ),
                    found.source.clone(),
                )
            })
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
