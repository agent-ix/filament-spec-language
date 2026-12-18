// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, CancelCause, LimitKind, Meter, ScalarLimits, Undefined};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_hyper, HyperCheckRequest};
use fsl_eval::hyper::{CheckedStepMatch, HyperLetters, ParameterBinding};
use fsl_eval::model_subject::{AtomStop, ModelSubject};
use fsl_eval::simulation::model::{
    CheckedHyperLetters, ModelSimState, ModelSimulationRequest, ModelSystem, PackageModelInput,
};
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_package::{AnalysisView, BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
use fsl_replay::{
    replay_hyper_trace_tuple, HyperCounterexample, HyperCounterexampleKind, HyperLocus,
    HyperOutcome, IncompleteCause, ModelCheckLimit, ModelCheckLimits, ModelTraceObservation,
    ModelTraceValue, ReachedLimit, ReplayRefusal,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{
    package_selection_named_with_mode, request_over, Workspace, HANDOFF,
};
use crate::counter::UNLIMITED;
use crate::hyper_world::{request_files_over_starts, Vault, World};

const DECLARATION: &str = "hyper Within using ep over behaviours (v: V::Vault) \
    forall trace a of V { always[0,1] holds(quotient(v.l @ a) >= 0) }";

struct WatchedAtom<'a> {
    inner: &'a dyn HyperLetters,
    cancel: &'a Cancel,
    cancel_at: CancelAt,
    visits: Cell<usize>,
    work: Cell<u64>,
}

#[derive(Clone, Copy)]
enum CancelAt {
    Never,
    Atom,
    AfterDenial,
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
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        self.visits.set(self.visits.get() + 1);
        if matches!(self.cancel_at, CancelAt::Atom) {
            self.cancel.cancel(CancelCause::Deadline);
        }
        let reading = self.inner.atom(atom, instance, states, meter);
        self.work.set(meter.consumed(LimitKind::WorkUnits));
        if matches!(self.cancel_at, CancelAt::AfterDenial)
            && matches!(&reading, Err(AtomStop::Incomplete(_)))
        {
            // Another poll on the caller's shared handle observes the
            // cancellation after the body meter has returned its denial.
            self.cancel.cancel(CancelCause::Deadline);
            assert!(self.cancel.poll());
        }
        reading
    }
}

fn cancellation_at(poll: usize) -> (Cancel, Arc<AtomicUsize>) {
    let armed = Arc::new(Mutex::new(None::<Cancel>));
    let visits = Arc::new(AtomicUsize::new(0));
    let cancel = Cancel::observing({
        let armed = Arc::clone(&armed);
        let visits = Arc::clone(&visits);
        move || {
            if visits.fetch_add(1, Ordering::Relaxed) + 1 == poll {
                armed
                    .lock()
                    .unwrap()
                    .take()
                    .expect("armed for this body meter")
                    .cancel(CancelCause::Deadline);
            }
        }
    });
    *armed.lock().unwrap() = Some(cancel.clone());
    (cancel, visits)
}

struct IntervalRoute<'a> {
    simulation: ModelSimulationRequest<'a>,
    clause: &'a CheckedHyperClause,
}

impl IntervalRoute<'_> {
    fn produce(
        &self,
        meter: ScalarLimits,
        cancel: &Cancel,
        cancel_at: CancelAt,
    ) -> (HyperOutcome, usize, u64) {
        let system = ModelSystem::new(self.simulation.clone()).expect("admitted model");
        let evaluator = self.simulation.input.evaluator;
        let letters = CheckedHyperLetters::for_evaluator(evaluator, self.clause, vec![&system])
            .expect("checked letters");
        let watched = WatchedAtom {
            inner: &letters,
            cancel,
            cancel_at,
            visits: Cell::new(0),
            work: Cell::new(0),
        };
        let matcher = CheckedStepMatch::for_evaluator(evaluator, self.clause);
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
                meter,
                reductions: fsl_route::reductions::Reductions::default(),
                retained: None,
            },
            cancel,
        )
        .expect("the run settles rather than faulting");
        (outcome, watched.visits.get(), watched.work.get())
    }

    fn replay<'r>(
        &self,
        meter: ScalarLimits,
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
            meter,
            max_witness_set: limits.max_witness_set,
            identity: limits.identity,
            max_states: u64::try_from(limits.limits.max_states).unwrap(),
            cancel,
            retained: None,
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

fn check_interval_stops(route: IntervalRoute<'_>) -> u64 {
    let (ample, visits, work) = route.produce(UNLIMITED, &Cancel::new(), CancelAt::Never);
    let candidate = undefined(ample);
    assert_eq!(visits, 1, "the undefined atom is read only once");
    let exact = ScalarLimits {
        work_units: work,
        ..UNLIMITED
    };
    let (outcome, visits, consumed) = route.produce(exact, &Cancel::new(), CancelAt::Never);
    assert_eq!(undefined(outcome), candidate);
    assert_eq!((visits, consumed), (1, work));

    let denied = ScalarLimits {
        work_units: work - 1,
        ..UNLIMITED
    };
    let reached = ReachedLimit {
        limit: ModelCheckLimit::EvaluationMeter {
            counter: LimitKind::WorkUnits,
        },
        value: denied.work_units,
    };
    for when in [CancelAt::Never, CancelAt::AfterDenial] {
        let cancel = Cancel::new();
        let (stopped, visits, _) = route.produce(denied, &cancel, when);
        assert_eq!(visits, 1, "denied while evaluating the actual atom");
        let expected = matches!(when, CancelAt::AfterDenial).then_some(CancelCause::Deadline);
        assert_eq!(cancel.tripped(), expected);
        assert!(
            matches!(stopped, HyperOutcome::Stopped { cause: IncompleteCause::ResourceExhausted, limit: Some(actual), .. } if actual == reached),
            "{stopped:?}"
        );
    }
    let cancel = Cancel::new();
    let (stopped, visits, _) = route.produce(UNLIMITED, &cancel, CancelAt::Atom);
    assert_eq!(visits, 1, "cancellation trips within the bounded atom");
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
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
    let _count = live.count_charges();
    let accepted = replay_hyper_trace_tuple(&route.replay(exact, &live), &candidate)
        .expect("the independent replay accepts an exact allowance");
    assert!(
        matches!(accepted.observation(), ModelTraceObservation::Reproduced {
        value: ModelTraceValue::HyperUndefined(found), trace_position: Some(0),
    } if candidate.kind == HyperCounterexampleKind::Undefined(found.clone())),
        "{accepted:?}"
    );
    let denied_replay = replay_hyper_trace_tuple(&route.replay(denied, &Cancel::new()), &candidate)
        .expect("a denied replay retains the original caller limit as an observation");
    assert!(
        matches!(denied_replay.observation(), ModelTraceObservation::Stopped { reached: actual, count: None } if *actual == reached),
        "{denied_replay:?}"
    );

    // Ordinary trace reconstruction does not poll this handle, and this
    // clause has no match block. The final charge of the successful replay
    // is within the closed evaluator reading the undefined body.
    let poll = usize::try_from(live.charges()).unwrap();
    assert!(poll > 1);
    let (cancel, visits) = cancellation_at(poll);
    let cancelled = replay_hyper_trace_tuple(&route.replay(exact, &cancel), &candidate);
    assert!(
        matches!(
            cancelled,
            Err(ReplayRefusal::Cancelled(CancelCause::Deadline))
        ),
        "{cancelled:?}"
    );
    assert_eq!(cancel.tripped(), Some(CancelCause::Deadline));
    assert_eq!(visits.load(Ordering::Relaxed), poll);
    work
}

#[trace("FR-173-AC-7", "FR-183-AC-1", "FR-255-AC-1", "FR-940-AC-17")]
#[test]
fn package_hyper_interval_keeps_the_original_undefined_atom_and_caller_stops() {
    let starts = [(0, 0)];
    let vault = Vault::Secure;
    // Let the scalar body cost more than the finite graph traversal so that
    // the exact/short grants reach the atom on both producer routes.
    let divisor = std::iter::repeat_n("x", 24).collect::<Vec<_>>().join(" + ");
    let world = World::new_with_kernel_function(
        vault,
        false,
        &starts,
        DECLARATION,
        &format!("function quotient using v(x: Integer): Integer pure {{ 1 div ({divisor}) }}\n"),
    );
    let mut simulation = world.subject().simulation;
    let source_work = check_interval_stops(IntervalRoute {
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
    let mut budget = limits.native_join_limits().budget();
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).unwrap(),
        &admitted,
        &mut budget,
    )
    .unwrap();
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| ReadEqualityRows::read(&bytes, &admitted).unwrap());
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            &mut budget,
        )
        .unwrap();
    let row = bare.claim_name("Within").unwrap();
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&row.declaration).unwrap(),
        filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence.ordinal),
    );
    let input = PackageModelInput::of(
        &bare,
        simulation.packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap();
    let (clause, _) = input
        .hyper_clause_with_source(&claim, u64::MAX)
        .expect("bounded package clause");
    simulation.input = input.input();
    let package_work = check_interval_stops(IntervalRoute {
        simulation,
        clause: &clause,
    });
    assert_eq!(
        package_work, source_work,
        "both routes use the same exact grant"
    );
}
