// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, LimitKind, Stop, Undefined, ValueLimits};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_hyper, HyperCheckRequest};
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{CheckedStepMatch, HyperLetters, ParameterBinding};
use fsl_eval::model_subject::{AtomStop, ModelSubject};
use fsl_eval::simulation::model::{
    CheckedHyperLetters, ModelSimState, ModelSimulationRequest, ModelSystem, PackageModelInput,
};
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_package::{AnalysisView, BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
use fsl_replay::{
    replay_hyper_trace_tuple, HyperCounterexample, HyperCounterexampleKind, HyperLocus,
    HyperOutcome, IncompleteCause, ModelCheckLimits, ModelTraceObservation, ModelTraceValue,
    ReplayRefusal,
};
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::test_support::{fixture_origin, FixtureContext};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{
    package_selection_named_with_mode, request_over, Workspace, HANDOFF,
};
use crate::counter::UNLIMITED;
use crate::hyper_world::{request_files_over_starts, Vault, World};
use crate::route::TestRoot;

const DECLARATION: &str = "hyper Within using ep over behaviours (v: V::Vault) \
    forall trace a of V { always[0,1] holds(quotient(v.l @ a) >= 0) }";

struct WatchedAtom<'a> {
    inner: &'a dyn HyperLetters,
    cancel: &'a Cancel,
    cancel_at: CancelAt,
    visits: Cell<usize>,
}

#[derive(Clone, Copy)]
enum CancelAt {
    Never,
    Atom,
}

impl HyperLetters for WatchedAtom<'_> {
    fn package_atom_components(&self, atom: FormulaNodeId) -> Option<&[usize]> {
        self.inner.package_atom_components(atom)
    }

    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &[ParameterBinding],
        states: &[&ModelSimState],
        ctx: &mut EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        self.visits.set(self.visits.get() + 1);
        if matches!(self.cancel_at, CancelAt::Atom) {
            self.cancel.cancel(CancelCause::Deadline);
        }
        self.inner.atom(atom, instance, states, ctx)
    }
}

/// A value limit that stops before the interval atom can reach its undefined division.
fn tight() -> ValueLimits {
    ValueLimits {
        value_occurrences: 0,
        ..UNLIMITED
    }
}

struct IntervalRoute<'a> {
    simulation: ModelSimulationRequest<'a>,
    clause: &'a CheckedHyperClause,
}

impl IntervalRoute<'_> {
    fn produce(
        &self,
        value: ValueLimits,
        cancel: &Cancel,
        cancel_at: CancelAt,
    ) -> (HyperOutcome, usize) {
        let root = TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let system =
            ModelSystem::new(self.simulation.clone(), &mut exec).expect("admitted model");
        let evaluator = self.simulation.input.evaluator;
        let letters =
            CheckedHyperLetters::for_evaluator(evaluator, self.clause, vec![&system], &exec)
                .expect("checked letters");
        let watched = WatchedAtom {
            inner: &letters,
            cancel,
            cancel_at,
            visits: Cell::new(0),
        };
        let matcher = CheckedStepMatch::for_evaluator(evaluator, self.clause);
        let run_root = TestRoot::with_limits(value, cancel);
        let outcome = check_hyper(
            HyperCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                clause: self.clause,
                evaluator_clause: self.clause,
                subjects: vec![ModelSubject {
                    simulation: self.simulation.clone(),
                    proof_bounds: vec![],
                }],
                letters: &watched,
                matcher: &matcher,
                limits: ModelCheckLimits::default(),
                max_depth: None,
                reductions: fsl_route::reductions::Reductions::default(),
                retained: None,
            },
            &mut run_root.exec(),
        )
        .expect("the run settles rather than faulting");
        (outcome, watched.visits.get())
    }

    fn replay<'r>(
        &self,
        value: ValueLimits,
        cancel: &'r Cancel,
    ) -> fsl_replay::HyperReplayRequest<'_, 'r> {
        let limits = ModelCheckLimits::default();
        fsl_replay::HyperReplayRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: vec![
                    fsl_replay::checked_subject(&self.simulation, vec![]).expect("checked owner")
                ],
                claim: self.clause.occurrence().expect("claim occurrence").clone(),
                position_limit: u64::MAX,
            },
            instance: vec![("v".to_owned(), "v".to_owned())],
            meter: value,
            max_witness_set: limits.max_witness_set,
            identity: limits.identity,
            max_states: u64::try_from(limits.limits.max_states).unwrap(),
            cancel,
        }
    }
}

fn undefined(outcome: HyperOutcome) -> Box<HyperCounterexample> {
    let HyperOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the first interval atom is undefined: {outcome:?}");
    };
    let HyperCounterexampleKind::Undefined(found) = &counterexample.kind else {
        panic!("the trace retains its undefined atom: {counterexample:?}");
    };
    assert_eq!(
        found.locus,
        HyperLocus::Atom(FormulaNodeId::from_arena_index(1))
    );
    assert_eq!(found.position, 0);
    assert_eq!(found.variables, vec![("a".to_owned(), "V".to_owned())]);
    assert_eq!(
        found.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    counterexample
}

fn check_interval_stops(route: IntervalRoute<'_>) {
    let (ample, visits) = route.produce(UNLIMITED, &Cancel::new(), CancelAt::Never);
    let candidate = undefined(ample);
    assert_eq!(visits, 1, "the undefined atom is read only once");

    let cancel = Cancel::new();
    let (stopped, _) = route.produce(tight(), &cancel, CancelAt::Never);
    assert_eq!(cancel.cause(), None);
    let HyperOutcome::Stopped {
        cause: IncompleteCause::Stopped { stop },
        ..
    } = stopped
    else {
        panic!("{stopped:?}");
    };
    assert_eq!(stop.cause, StopCause::ValueLimit);
    assert_eq!(stop.setting, Some("value.value_occurrences"));
    assert_eq!(stop.bound, Some(0));

    let cancel = Cancel::new();
    let (stopped, visits) = route.produce(UNLIMITED, &cancel, CancelAt::Atom);
    assert_eq!(visits, 1, "cancellation trips within the bounded atom");
    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    assert!(
        matches!(
            stopped,
            HyperOutcome::Stopped {
                cause: IncompleteCause::Cancelled {
                    source: CancelCause::Deadline
                },
                limit: None,
                ..
            }
        ),
        "{stopped:?}"
    );

    let live = Cancel::new();
    let root = TestRoot::with_limits(UNLIMITED, &live);
    let accepted =
        replay_hyper_trace_tuple(&route.replay(UNLIMITED, &live), &candidate, &mut root.exec())
            .expect("the independent replay accepts ample limits");
    assert!(
        matches!(accepted.observation(), ModelTraceObservation::Reproduced {
        value: ModelTraceValue::HyperUndefined(found), trace_position: Some(0),
    } if candidate.kind == HyperCounterexampleKind::Undefined(found.clone())),
        "{accepted:?}"
    );
    let calm = Cancel::new();
    let root = TestRoot::with_limits(tight(), &calm);
    let denied_replay =
        replay_hyper_trace_tuple(&route.replay(tight(), &calm), &candidate, &mut root.exec());
    match denied_replay {
        Err(ReplayRefusal::Stopped(stop)) => {
            assert_eq!(stop.cause, StopCause::ValueLimit);
            assert_eq!(stop.setting, Some("value.value_occurrences"));
            assert_eq!(stop.bound, Some(0));
        }
        Err(ReplayRefusal::Admission(AdmissionFailure::Stopped(Stop::ValueLimit {
            limit: LimitKind::ValueOccurrences,
            bound: 0,
            ..
        }))) => {}
        other => panic!("the original caller value limit stops replay: {other:?}"),
    }

    let fixture = FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    let root = TestRoot::with_limits(UNLIMITED, cancel);
    let cancelled =
        replay_hyper_trace_tuple(&route.replay(UNLIMITED, cancel), &candidate, &mut root.exec());
    match cancelled {
        Err(ReplayRefusal::Stopped(stop)) => assert_eq!(stop.cause, StopCause::Deadline),
        Err(ReplayRefusal::Admission(AdmissionFailure::Stopped(Stop::Cancelled {
            cause: CancelCause::Deadline,
        }))) => {}
        other => panic!("the original caller deadline stops replay: {other:?}"),
    }
}

#[trace("FR-173-AC-7", "FR-183-AC-1", "FR-255-AC-1", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_keeps_the_original_undefined_atom_and_caller_stops() {
    let starts = [(0, 0)];
    let vault = Vault::Secure;
    // The ample route reaches this undefined division; the zero-occurrence
    // route must stop before any scalar value reaches it.
    let divisor = std::iter::repeat_n("x", 24).collect::<Vec<_>>().join(" + ");
    let world = World::new_with_kernel_function(
        vault,
        false,
        &starts,
        DECLARATION,
        &format!("function quotient using v(x: Integer): Integer pure {{ 1 div ({divisor}) }}\n"),
    );
    let mut simulation = world.subject().simulation;
    check_interval_stops(IntervalRoute {
        simulation: simulation.clone(),
        clause: &world.extra.clause,
    });

    let ws = Workspace::new("package-hyper-interval-stops");
    let (_, model, snapshots) = request_files_over_starts(vault, false, &starts, DECLARATION);
    // The source fixture supplies this law directly. The handoff's public
    // compiler selects the same law from the authored header.
    let unit = world.extra.text.replacen(
        "profile ep =",
        "profile d = \"filament.value.integer-division.truncating/v1\";\nprofile ep =",
        1,
    );
    let path = request_over(
        &ws,
        &unit,
        &model,
        &snapshots,
        json!({"items":[{"claim":"Within"}]}),
    );
    let request: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let (_, bytes) = package_selection_named_with_mode(
        &ws,
        &request["request"],
        "analyze-unit",
        CheckMode::Kernel,
    );
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, simulation.packages, limits).unwrap();
    let root = TestRoot::new();
    let exec = root.exec();
    let witness_bounds = filament_exact::Bounds::new(limits.value_limits(), filament_exact::Cancel::new());
    let witness_storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, limits.storage);
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).unwrap(),
        &admitted,
        &witness_bounds,
        &witness_storage,
    )
    .unwrap();
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, root.bounds(), exec.builder()).unwrap()
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            &witness_bounds,
            &witness_storage,
        )
        .unwrap();
    let row = bare.claim_name("Within").unwrap();
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&row.declaration, root.bounds(), exec.builder())
            .unwrap()
            .unwrap(),
        fixture_origin("claim", row.occurrence.ordinal),
    );
    let input = PackageModelInput::of_bounded(
        &bare,
        simulation.packages,
        ModelNormalizationLimits::default(),
        root.bounds(),
        exec.builder(),
    )
    .unwrap();
    let (clause, _) = input
        .hyper_clause_with_source(&claim, u64::MAX, root.bounds(), exec.builder())
        .expect("bounded package clause");
    simulation.input = input.input();
    check_interval_stops(IntervalRoute {
        simulation,
        clause: &clause,
    });
}
