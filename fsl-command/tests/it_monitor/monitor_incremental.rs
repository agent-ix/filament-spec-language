// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-643 (TC-1666, TC-1667): the stepping monitor over a record trace
//! subject. Each test feeds observations one at a time and compares the
//! session with FR-283's batch `monitor`, or with the batch trace run.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use filament_exact::Cancel;
use fsl_analyze::monitor::{
    MonitorClause, MonitorLimits, MonitorRefusal, MonitorVerdict, DEFAULT_RETAINED_POSITIONS,
};
use fsl_analyze::monitor_session::{
    MonitorObservation, MonitorOpen, MonitorPosition, MonitorSession as MonitorSessionApi,
    MonitorStamp, MonitorState, MonitorTraceKind,
};
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_foundation::diagnostic::StageFailure;
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::progress::{
    ContradictedDimension, ProgressAssertion, ProgressClosure, ProgressCompleteness,
};
use fsl_foundation::{Source, SourceIdentity};
use fsl_package::{ClockConfiguration, TemporalClockSelection};
use fsl_replay::spine::{
    self, DependencyInput, PackageAuthentication, ParseRequest,
    ProgressLowerBoundary, SpineLimits, StateClauseExecutionPoints, TimestampedObservation,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_clause::spine::clause::PackageTemporalRequest;
use fsl_replay_spine::spine::{TimestampedWindow, TraceInput};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, ObservationLimits};
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;

/// Supplies fixture-bounded contexts to each session route in this test tree.
pub(crate) struct MonitorSession<'a>(MonitorSessionApi<'a>);

pub(crate) trait AssertionArgument {
    fn value(self) -> ProgressAssertion;
}

impl AssertionArgument for ProgressAssertion {
    fn value(self) -> ProgressAssertion {
        self
    }
}

impl AssertionArgument for &ProgressAssertion {
    fn value(self) -> ProgressAssertion {
        *self
    }
}

impl<'a> MonitorSession<'a> {
    pub(crate) fn open(
        package: &'a fsl_package::CheckedPackage,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
    ) -> Result<Self, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            MonitorSessionApi::open(package, request, limits, cancel, context).map(Self)
        })
    }

    pub(crate) fn resume(
        package: &'a fsl_package::CheckedPackage,
        state: &MonitorState,
        request: MonitorOpen<'a>,
        limits: &MonitorLimits,
        cancel: &Cancel,
    ) -> Result<Self, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            MonitorSessionApi::resume(package, state, request, limits, cancel, context).map(Self)
        })
    }

    pub(crate) fn observations_seen(&self) -> u64 {
        self.0.observations_seen()
    }

    pub(crate) fn checkpoint(&self) -> Result<MonitorState, StageFailure<MonitorRefusal>> {
        let cancel = Cancel::new();
        crate::with_eval_context(fsl_foundation::default_value_limits(), &cancel, |context| {
            self.0.checkpoint(context)
        })
    }

    pub(crate) fn step(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.step(observation, cancel, context)
        })
    }

    pub(crate) fn step_with_checkpoint(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        checkpoint: &dyn Fn(),
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.step_with_checkpoint(observation, cancel, context, checkpoint)
        })
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn step_with_slot_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        failed_slot: usize,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.step_with_test_slot_allocation_failure(
                observation,
                cancel,
                context,
                failed_slot,
            )
        })
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn step_with_test_later_slot_tape_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        failed_slot: usize,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.step_with_test_later_slot_tape_allocation_failure(
                observation,
                cancel,
                context,
                failed_slot,
            )
        })
    }

    #[cfg(feature = "test-support")]
    pub(crate) fn step_with_test_timestamped_progress_allocation_failure(
        &mut self,
        observation: MonitorObservation<'_>,
        cancel: &Cancel,
        failed_slot: usize,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.step_with_test_timestamped_progress_allocation_failure(
                observation,
                cancel,
                context,
                failed_slot,
            )
        })
    }

    pub(crate) fn assert_progress(
        &mut self,
        progress: impl AssertionArgument,
        cancel: &Cancel,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.assert_progress(progress.value(), cancel, context)
        })
    }

    pub(crate) fn assert_progress_with_checkpoint(
        &mut self,
        progress: impl AssertionArgument,
        cancel: &Cancel,
        checkpoint: &dyn Fn(),
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0
                .assert_progress_with_checkpoint(progress.value(), cancel, context, checkpoint)
        })
    }

    pub(crate) fn assert_through(
        &mut self,
        through: fsl_package::number::ExactRational,
        cancel: &Cancel,
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.assert_through(through, cancel, context)
        })
    }

    pub(crate) fn assert_through_with_checkpoint(
        &mut self,
        through: fsl_package::number::ExactRational,
        cancel: &Cancel,
        checkpoint: &dyn Fn(),
    ) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0
                .assert_through_with_checkpoint(through, cancel, context, checkpoint)
        })
    }

    pub(crate) fn finish(
        self,
        cancel: &Cancel,
    ) -> Result<fsl_analyze::monitor::MonitorOutcome, StageFailure<MonitorRefusal>> {
        self.0.finish(cancel)
    }

    fn finish_with_breaches(
        self,
        cancel: &Cancel,
    ) -> Result<
        (fsl_analyze::monitor::MonitorOutcome, Option<filament_exact::CancelCause>,
            fsl_analyze::monitor_session::MonitorStep),
        StageFailure<MonitorRefusal>,
    > {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.finish_with_breaches(cancel, context, &|| {})
        })
    }

    pub(crate) fn finish_or_cancelled_with_checkpoint(
        self,
        cancel: &Cancel,
        checkpoint: &dyn Fn(),
    ) -> Result<
        (fsl_analyze::monitor::MonitorOutcome, Option<filament_exact::CancelCause>),
        StageFailure<MonitorRefusal>,
    > {
        self.0.finish_or_cancelled_with_checkpoint(cancel, checkpoint)
    }

    pub(crate) fn cancelled(
        self,
        cause: filament_exact::CancelCause,
    ) -> Result<fsl_analyze::monitor::MonitorOutcome, StageFailure<MonitorRefusal>> {
        self.0.cancelled(cause)
    }
}

use crate::run_package_temporal;
use crate::run_package_temporal_with_cancel;
use filament_semantic_value::checking::CheckMode;

mod limit_views;
mod long_session;
mod timed;

#[test]
#[trace("FR-643-AC-21", "FR-820-AC-10", "FSpec-FR-114-AC-8", "FSpec-FR-364-AC-30")]
fn finite_captured_activations_resume_and_publish_only_their_own_breaches() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedEach using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) when (q.level > 0) {{\n\
             capture level: Int[0,9] = q.level;\n\
             eventually[0,2] holds(r.level > level)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 2,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let request = || MonitorOpen {
        clauses: clauses(&["CapturedEach"]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let mut breaches = Vec::new();
    let mut first = None;
    for (at, level) in [0, 0, 0, 5, 3, 4, 0, 0, 3, 0, 0, 7].into_iter().enumerate() {
        let step = session.step(sample(&text(level)), &cancel)
            .unwrap_or_else(|failure| panic!("observation {at}: {failure:?}"));
        for (name, status) in &step.statuses {
            if !step.changed.contains(name) || !status.is_settled() {
                continue;
            }
            let report = status.record().report();
            assert_eq!(report.disposition.exit_code(), 10, "{report:?}");
            let reading = status.settlement().unwrap().reading.as_ref().unwrap();
            let bytes = fsl_replay::spine::write_clause_run_result(report).unwrap();
            let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            let disposition = &wire["disposition"];
            let evidence = &disposition["temporal"]["counterexample"];
            let position = reading.position.unwrap();
            if first.is_none() {
                first = Some(disposition.clone());
            }
            breaches.push((at, position, evidence["omitted_prefix"].as_str().unwrap().to_owned()));
        }
        if at == 6 {
            let saved = session.checkpoint().unwrap();
            session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
            assert!(session.checkpoint().unwrap().as_bytes() == saved.as_bytes());
        }
    }
    assert_eq!(breaches, [(5, 3, "4".into()), (7, 5, "1".into()), (10, 8, "1".into())]);
    let (outcome, stopped, finish) = crate::with_eval_context(
        fsl_foundation::default_value_limits(), &cancel,
        |context| session.0.finish_with_breaches(&cancel, context, &|| {}),
    ).unwrap();
    assert!(stopped.is_none());
    assert_eq!(finish.statuses.len(), 1);
    let (_, status) = &finish.statuses[0];
    assert_eq!(status.settlement().unwrap().trigger, fsl_analyze::monitor::SettleTrigger::Finish);
    assert!(matches!(
        status.record().report().disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at: 11 })
    ));
    let bytes = fsl_replay::spine::write_clause_run_result(outcome.records[0].report()).unwrap();
    let wire: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(Some(wire["disposition"].clone()), first);
}

#[test]
#[trace("FR-643-AC-21", "FR-820-AC-10")]
fn captured_origin_reuses_its_original_binding_for_later_operands() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedOrigin using i over (r: Reading) clock \"steps\" on origin {{\n\
             capture start: Int[0,9] = r.level;\n\
             always holds(r.level >= start)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let mut session = world
        .open(&["CapturedOrigin"], MonitorTraceKind::Finite, None, DEFAULT_RETAINED_POSITIONS)
        .unwrap();
    let mut found = Vec::new();
    for level in [3, 3, 3, 2, 4, 1, 5] {
        let step = session.step(sample(&text(level)), &cancel).unwrap();
        for (name, status) in step.statuses {
            if step.changed.contains(&name) && status.record().category.exit_code() == 10 {
                found.push(status.settlement().unwrap().reading.as_ref().unwrap().position.unwrap());
            }
        }
    }
    assert_eq!(found, [3, 5]);
}

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-10")]
fn bounded_future_captures_release_completed_activations_before_the_value_limit() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedFuture using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) when (q.level = 3) {{\n\
             capture start: Int[0,9] = q.level;\n\
             eventually[0,2] holds(r.level > start)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(2)
    };
    let request = || MonitorOpen {
        clauses: clauses(&["CapturedFuture"]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    for _ in 0..80 {
        for level in [3, 4, 0] {
            let step = session.step(sample(&text(level)), &cancel).unwrap();
            assert!(step.statuses.iter().all(|(_, status)| !status.is_settled()));
        }
    }
    let saved = session.checkpoint().unwrap();
    let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let carried: serde_json::Value =
        serde_json::from_str(wire["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(carried["positions"].as_array().unwrap().len(), 4);
    assert!(carried["texts"].as_array().unwrap().is_empty());
    session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());

    for (at, level) in [(240, 3), (241, 0), (242, 0), (243, 3), (244, 0), (245, 0)] {
        let step = session.step(sample(&text(level)), &cancel)
            .unwrap_or_else(|failure| panic!("observation {at}: {failure:?}"));
        if [242, 245].contains(&at) {
            let (_, status) = &step.statuses[0];
            assert_eq!(status.settlement().unwrap().reading.as_ref().unwrap().position, Some(at - 2));
            assert_eq!(status.record().category.exit_code(), 10);
        }
    }
    let result = session.finish(&cancel).unwrap();
    assert!(matches!(result.records[0].report().disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at: 240 })));
}

#[test]
#[trace("FR-643-AC-5", "FR-820-AC-10")]
fn a_future_captured_activation_can_need_an_older_observation_for_its_past_window() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedPast using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) when (q.level = 9) {{\n\
             capture start: Int[0,9] = q.level;\n\
             once[0,8] holds(r.level < start)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let mut bounded = world
        .open(&["CapturedPast"], MonitorTraceKind::Finite, None, 2)
        .unwrap();
    for level in [8, 9, 0] {
        let _ = bounded.step(sample(&text(level)), &cancel).unwrap();
    }
    let result = bounded.finish(&cancel).unwrap();
    assert_eq!(result.records[0].category.exit_code(), 22);
    assert!(format!("{:?}", result.records[0].report().disposition).contains("monitor.retained_positions"));

    let mut roomy = world
        .open(&["CapturedPast"], MonitorTraceKind::Finite, None, 8)
        .unwrap();
    for level in [8, 9, 0] {
        let _ = roomy.step(sample(&text(level)), &cancel).unwrap();
    }
    let result = roomy.finish(&cancel).unwrap();
    assert_eq!(result.records[0].category.exit_code(), 0);
}

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-10")]
fn progress_captures_keep_the_active_suffix_across_checkpoint() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedEvent using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) when (q.level = 3) {{\n\
             capture start: Int[0,9] = q.level;\n\
             eventually[0,2] holds(r.level > start)\n\
         }}\n\
         temporal CapturedTime using w over (r: Reading) clock \"plant-ms\"\n\
         on each (q: Reading) when (q.level = 3) {{\n\
             capture start: Int[0,9] = q.level;\n\
             eventually[0,2] holds(r.level > start)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(8) };
    for (clause, kind, binding) in [
        ("CapturedEvent", MonitorTraceKind::Progressed, events_binding()),
        ("CapturedTime", MonitorTraceKind::Timestamped, stamped_binding()),
    ] {
        let request = || MonitorOpen {
            clauses: clauses(&[clause]),
            kind,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(binding.clone()),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        };
        let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        let observe = |session: &mut MonitorSession<'_>, at, level| {
            let text = text(level);
            let observation = if kind == MonitorTraceKind::Timestamped {
                stamped(&text, at)
            } else {
                sample(&text)
            };
            let step = session.step(observation, &cancel)
                .unwrap_or_else(|failure| panic!("{clause} observation {at}: {failure:?}"));
            let progress = session.assert_progress(progress(at), &cancel)
                .unwrap_or_else(|failure| panic!("{clause} assertion {at}: {failure:?}"));
            [step, progress]
        };
        for at in 0..60 {
            let level = [3, 4, 0][usize::try_from(at % 3).unwrap()];
            for step in observe(&mut session, at, level) {
                assert!(step.statuses.iter().all(|(_, status)| !status.is_settled()), "{clause} at {at}");
            }
        }
        let state = session.checkpoint().unwrap();
        let wire: serde_json::Value = serde_json::from_slice(state.as_bytes()).unwrap();
        let active: serde_json::Value =
            serde_json::from_str(wire["clauses"][0]["state"].as_str().unwrap()).unwrap();
        assert!(active["positions"].as_array().unwrap().len() <= 6, "{clause}");
        assert!(active["identity_window"]["base"].as_u64().unwrap() >= 54, "{clause}");
        session = MonitorSession::resume(world.unit.package(), &state, request(), &limits, &cancel).unwrap();
        assert_eq!(session.checkpoint().unwrap().as_bytes(), state.as_bytes());
        let mut breaches = Vec::new();
        for (at, level) in [(60, 3), (61, 0), (62, 0), (63, 0)] {
            for step in observe(&mut session, at, level) {
                for (name, status) in step.statuses {
                    if step.changed.contains(&name) && status.record().category.exit_code() == 10 {
                        breaches.push(status.settlement().unwrap().reading.as_ref().unwrap().position);
                    }
                }
            }
        }
        assert_eq!(breaches, [Some(60)], "{clause}");
    }
}

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-2")]
fn progressed_aggregate_keeps_only_the_window_members_after_many_anchors() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal EventAggregate using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) {{ count where holds(r.level = 2) over past[0,2] min_count 0 <= 1 }}\n\
         temporal TimeAggregate using w over (r: Reading) clock \"plant-ms\"\n\
         on each (q: Reading) {{ count where holds(r.level = 2) over past[0 ms,2 ms] min_count 0 <= 1 }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(8) };
    for (name, kind, binding) in [
        ("EventAggregate", MonitorTraceKind::Progressed, events_binding()),
        ("TimeAggregate", MonitorTraceKind::Timestamped, stamped_binding()),
    ] {
        let request = || MonitorOpen {
            clauses: clauses(&[name]),
            kind,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(binding.clone()),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        };
        let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        let step = |session: &mut MonitorSession<'_>, at, level| {
            let record = text(level);
            let observation = if kind == MonitorTraceKind::Timestamped {
                stamped(&record, at)
            } else {
                sample(&record)
            };
            let observed = session.step(observation, &cancel)
                .unwrap_or_else(|failure| panic!("{name} observation {at}: {failure:?}"));
            let covered = session.assert_progress(progress(at), &cancel)
                .unwrap_or_else(|failure| panic!("{name} assertion {at}: {failure:?}"));
            [observed, covered]
        };
        for at in 0..60 {
            for result in step(&mut session, at, 0) {
                assert!(result.statuses.iter().all(|(_, status)| !status.is_settled()), "{name} at {at}");
            }
        }
        let saved = session.checkpoint().unwrap();
        let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
        let active: serde_json::Value =
            serde_json::from_str(wire["clauses"][0]["state"].as_str().unwrap()).unwrap();
        assert!(active["positions"].as_array().unwrap().len() <= 6, "{name}");
        assert!(active["texts"].as_array().unwrap().len() <= 4, "{name}");
        session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
        assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
        step(&mut session, 60, 2);
        assert!(step(&mut session, 61, 2).iter().any(|result| result.statuses.iter().any(|(_, status)| {
            status.record().category.exit_code() == 10
                && status.settlement().unwrap().reading.as_ref().unwrap().position == Some(61)
        })), "{name}");
    }
}

#[test]
#[trace("FR-643-AC-11", "FSpec-FR-364-AC-30")]
fn finite_event_and_fixed_samples_keep_breaches_after_quiet_eviction_and_resume() {
    let source = format!(
        "{UNIT}\n\
        temporal FiniteEvent using e over (r: Reading) clock \"events\" on each (q: Reading) {{ holds(r.level < 2) }}\n\
        temporal FiniteFixed using f over (r: Reading) clock \"samples\" on each (q: Reading) {{ holds(r.level < 2) }}"
    );
    let world = world_source(&source);
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let request = |name| MonitorOpen {
        clauses: clauses(&[name]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    for name in ["FiniteEvent", "FiniteFixed"] {
        let mut session = MonitorSession::open(world.unit.package(), request(name), &limits, &cancel).unwrap();
        let mut breaches = Vec::new();
        for at in 0..12 {
            let reading = text(if [8, 10].contains(&at) { 2 } else { 0 });
            let step = session.step(sample(&reading), &cancel)
                .unwrap_or_else(|failure| panic!("{name} step {at}: {failure:?}"));
            for (_, status) in &step.statuses {
                assert_ne!(status.record().category.exit_code(), 22, "{name} at {at}");
                if status.record().category.exit_code() == 10
                    && step.changed.iter().any(|changed| changed == name)
                {
                    let settled = status.settlement().unwrap();
                    let position = settled.reading.as_ref().unwrap().position.unwrap();
                    breaches.push(position);
                }
            }
            if at == 7 || at == 9 {
                let saved = session.checkpoint().unwrap();
                let state: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
                let live: serde_json::Value =
                    serde_json::from_str(state["clauses"][0]["state"].as_str().unwrap()).unwrap();
                assert!(live["identity_window"]["base"].as_u64().unwrap() > 0, "{name}: {live}");
                session = MonitorSession::resume(world.unit.package(), &saved, request(name), &limits, &cancel)
                    .unwrap_or_else(|failure| panic!("{name} resume {at}: {failure:?}"));
                assert!(session.checkpoint().unwrap().as_bytes() == saved.as_bytes(), "{name} at {at}");
            }
        }
        assert_eq!(breaches, [8, 10], "{name}");
    }
}

#[test]
#[trace("FR-643-AC-22", "FSpec-FR-114-AC-9")]
fn progressing_retention_checkpoints_a_quiet_primary_beyond_the_window() {
    use filament_semantic_value::catalog::Category;
    let source = format!(
        "{UNIT}\n\
        temporal QuietEvent using e over (r: Reading) clock \"events\" on each (q: Reading) {{ holds(r.level < 2) }}\n\
        temporal QuietFixed using f over (r: Reading) clock \"samples\" on each (q: Reading) {{ holds(r.level < 2) }}\n\
        temporal QuietTime using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}"
    );
    let world = world_source(&source);
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    for (name, kind, binding) in [
        ("QuietEvent", MonitorTraceKind::Progressed, events_binding()),
        ("QuietFixed", MonitorTraceKind::Progressed, samples_binding()),
        ("QuietTime", MonitorTraceKind::Timestamped, stamped_binding()),
    ] {
        let request = || MonitorOpen {
            clauses: clauses(&[name]),
            kind,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(binding.clone()),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        };
        let mut session =
            MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        let mut breaches = Vec::new();
        for at in 0..12 {
            let value = text(if [8, 10].contains(&at) { 2 } else { 0 });
            let input = if kind == MonitorTraceKind::Timestamped { stamped(&value, at) } else { sample(&value) };
            let observed = session.step(input, &cancel).unwrap_or_else(|failure| panic!("{name} observation {at}: {failure:?}"));
            let asserted = session.assert_progress(progress(at), &cancel).unwrap_or_else(|failure| panic!("{name} progress {at}: {failure:?}"));
            for step in [observed, asserted] {
                for (clause, status) in step.statuses {
                    if step.changed.contains(&clause) && status.record().category == Category::Violation {
                        let reading = status.settlement().unwrap().reading.as_ref().unwrap();
                        breaches.push(reading.position.unwrap());
                    }
                }
            }
            if at == 7 || at == 9 {
                let saved = session.checkpoint().unwrap();
                let state: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
                let live: serde_json::Value =
                    serde_json::from_str(state["clauses"][0]["state"].as_str().unwrap()).unwrap();
                assert!(live["identity_window"]["base"].as_u64().unwrap() > 0, "{name}: {live}");
                if at == 7 {
                    assert!(live["progress_checkpoint"].is_array(), "{name}: {live}");
                    assert!(breaches.is_empty());
                    let mut reader = MonitorSession::resume(
                        world.unit.package(), &saved, request(), &limits, &cancel,
                    )
                    .unwrap();
                    let wide_limits = MonitorLimits {
                        retained_identities: 64,
                        ..limits.clone()
                    };
                    let mut full = MonitorSession::open(
                        world.unit.package(), request(), &wide_limits, &cancel,
                    )
                    .unwrap();
                    let healthy = text(0);
                    for stamp in 0..=at {
                        let observation = if kind == MonitorTraceKind::Timestamped {
                            stamped(&healthy, stamp)
                        } else {
                            sample(&healthy)
                        };
                        full.step(observation, &cancel).unwrap();
                        full.assert_progress(progress(stamp), &cancel).unwrap();
                    }
                    let closed = ProgressAssertion {
                        scope: ProgressClosure::Closed,
                        execution: ProgressClosure::Closed,
                        ..progress(at)
                    };
                    reader.assert_progress(closed, &cancel).unwrap();
                    full.assert_progress(closed, &cancel).unwrap();
                    let expected = full.finish(&cancel).unwrap();
                    let actual = reader.finish(&cancel).unwrap();
                    let observed = actual.records[0].report();
                    let uninterrupted = expected.records[0].report();
                    assert_eq!(observed.category(), Category::Success, "{name}");
                    assert_eq!(
                        observed.finite_window.as_ref().unwrap().identity(),
                        uninterrupted.finite_window.as_ref().unwrap().identity(),
                        "{name}"
                    );
                    use fsl_replay::spine::FiniteWindowReportView::Owned;
                    let (Some(Owned(observed)), Some(Owned(uninterrupted))) =
                        (&observed.finite_window, &uninterrupted.finite_window)
                    else {
                        panic!("an ordinary Holds report for {name}");
                    };
                    assert_eq!(observed.support.len(), 8, "{name}");
                    assert_eq!(observed.support, uninterrupted.support, "{name}");
                }
                session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel)
                    .unwrap_or_else(|failure| panic!("{name} resume {at}: {failure:?}"));
                assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes(), "{name} at {at}");
            }
        }
        assert_eq!(breaches, [8, 10], "{name}");
    }
}

#[test]
#[trace("FR-643-AC-22", "FSpec-FR-114-AC-9", "FSpec-FR-364-AC-30")]
fn window_monitor_retention_continues_past_a_quiet_prefix() {
    let source = format!("{UNIT}\n\
         temporal EvictedEvent using e over (r: Reading) clock \"events\" on origin {{ always[0,19] holds(r.level < 2) }}\n\
         temporal EvictedSample using f over (r: Reading) clock \"samples\" on origin {{ always[0,19] holds(r.level < 2) }}\n\
         temporal EvictedTime using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}");
    let world = world_source(&source);
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(DEFAULT_RETAINED_POSITIONS) };
    for (name, kind, binding) in [
        ("EvictedEvent", MonitorTraceKind::Progressed, events_binding()),
        ("EvictedSample", MonitorTraceKind::Progressed, samples_binding()),
        ("EvictedTime", MonitorTraceKind::Timestamped, stamped_binding()),
    ] {
        let request = || MonitorOpen {
            clauses: clauses(&[name]), kind, lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(binding.clone()), cover: None, ledger: None, packages: &world.packages,
            sources: &world.sources, temporal_selections: &world.selections,
        };
        let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        let mut found = Vec::new();
        for position in 0..14 {
            let level = if [6, 9, 13].contains(&position) { 2 } else { 0 };
            let value = text(level);
            let observation = if kind == MonitorTraceKind::Timestamped { stamped(&value, position) } else { sample(&value) };
            let step = session.step(observation, &cancel).unwrap_or_else(|failure| panic!("{name} step {position}: {failure:?}"));
            let progress = session.assert_progress(progress(position), &cancel).unwrap_or_else(|failure| panic!("{name} progress {position}: {failure:?}"));
            for step in [step, progress] {
                for (clause, status) in step.statuses {
                    if step.changed.contains(&clause) && status.record().category.exit_code() == 10 {
                        if let Some(settlement) = status.settlement() {
                            found.push(settlement.reading.as_ref().unwrap().position.unwrap());
                        }
                    }
                }
            }
            if position == 11 {
                let saved = session.checkpoint().unwrap();
                let document: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
                let live: serde_json::Value = serde_json::from_str(document["clauses"][0]["state"].as_str().unwrap()).unwrap();
                let first = live["identity_window"]["base"].as_u64().unwrap();
                assert!((7..=8).contains(&first), "{name}: {live}");
                session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel)
                    .unwrap_or_else(|failure| panic!("{name} resume: {failure:?}"));
                assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes(), "{name}");
            }
        }
        assert_eq!(found, [6, 9, 13], "{name}");
        assert_eq!(session.finish(&cancel).unwrap().records[0].category.exit_code(), 10, "{name}");
    }
}

#[test]
#[trace("FR-643-AC-13", "FR-643-AC-27", "FR-194-AC-17")]
fn timestamped_missing_valuation_uses_the_absolute_position_after_eviction() {
    let world = world_source(&format!(
        "{UNIT}\ntemporal Windowed using w over (r: Reading) clock \"plant-ms\" \
         on each (q: Reading) {{ holds(r.level < 2) }}"
    ));
    let cancel = Cancel::new();
    let request = || MonitorOpen {
        clauses: clauses(&["Windowed"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let bounded = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let ample = limits(DEFAULT_RETAINED_POSITIONS);
    let package = world.unit.package();
    let mut short = MonitorSession::open(package, request(), &bounded, &cancel).unwrap();
    let mut full = MonitorSession::open(package, request(), &ample, &cancel).unwrap();
    let text = text(0);
    for position in 0..8 {
        for session in [&mut short, &mut full] {
            session.step(stamped(&text, position), &cancel).unwrap();
            session.assert_progress(progress(position), &cancel).unwrap();
        }
    }
    let saved = short.checkpoint().unwrap();
    let checkpoint: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let state: serde_json::Value =
        serde_json::from_str(checkpoint["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(state["identity_window"]["base"], serde_json::json!(4));
    let mut short = MonitorSession::resume(package, &saved, request(), &bounded, &cancel).unwrap();
    let missing = [spine::TimestampedMissingValuation {
        position: 8,
        atom: 0,
    }];
    let observation = MonitorObservation {
        missing: &missing,
        ..stamped(&text, 8)
    };
    let observed = short.step(observation.clone(), &cancel).unwrap();
    let expected = full.step(observation, &cancel).unwrap();
    assert_eq!(
        observed.statuses[0].1.record().category,
        expected.statuses[0].1.record().category
    );
    let observed = short.assert_progress(progress(8), &cancel).unwrap();
    let expected = full.assert_progress(progress(8), &cancel).unwrap();
    assert_eq!(
        observed.statuses[0].1.record().category,
        expected.statuses[0].1.record().category
    );
}

#[test]
#[trace("FR-502-AC-13", "FSpec-FR-094-AC-14")]
fn timestamped_monitor_coverage_retains_only_recent_entries_after_resume() {
    let world = world();
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let request = || MonitorOpen {
        clauses: clauses(&["T"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session =
        MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let observation = text(0);
    for position in 0..=4 {
        session
            .step(stamped(&observation, position), &cancel)
            .unwrap();
        session
            .assert_progress(progress(position), &cancel)
            .unwrap();
    }
    let saved = session.checkpoint().unwrap();
    let held: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    assert_eq!(
        held["ledger_window"][0]["order"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    assert_eq!(held["ledger_window"][0]["boundary"]["first_position"], 1);
    let mut resumed =
        MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    for monitor in [&mut session, &mut resumed] {
        let Err(StageFailure::Refused(MonitorRefusal::Contradiction(refusal))) =
            monitor.step(stamped(&observation, 0), &cancel)
        else {
            panic!("an evicted observation must refuse")
        };
        assert_eq!(
            refusal.contradiction.dimension,
            ContradictedDimension::Completeness
        );
        assert!(matches!(
            refusal.contradiction.retained,
            fsl_foundation::progress::ProgressValue::MonitorBoundary {
                first_position: 1,
                ..
            }
        ));
        assert_eq!(monitor.checkpoint().unwrap().as_bytes(), saved.as_bytes());
        monitor.step(stamped(&observation, 5), &cancel).unwrap();
        monitor.assert_progress(progress(5), &cancel).unwrap();
    }
    let updated = session.checkpoint().unwrap();
    assert_eq!(updated.as_bytes(), resumed.checkpoint().unwrap().as_bytes());
    let updated: serde_json::Value = serde_json::from_slice(updated.as_bytes()).unwrap();
    assert_eq!(updated["ledger_window"][0]["boundary"]["first_position"], 2);
}

#[test]
#[trace("FR-501-AC-20", "FR-643-AC-29")]
fn timestamped_eviction_rebases_pending_order_before_the_next_append() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal PendingWindow using w over (r: Reading) clock \"plant-ms\" on each (e: Reading) when (true) {{ holds(r.level < 2) }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let request = || MonitorOpen {
        clauses: clauses(&["PendingWindow"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut original =
        MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let sample = text(0);
    for stamp in [0_u64, 2, 1, 4, 3] {
        original.step(stamped(&sample, stamp), &cancel).unwrap();
    }
    original.assert_progress(progress(4), &cancel).unwrap();
    let before = original.checkpoint().unwrap();
    let state: serde_json::Value = serde_json::from_slice(before.as_bytes()).unwrap();
    let clause: serde_json::Value =
        serde_json::from_str(state["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(state["ledger_window"][0]["boundary"]["first_position"], 1);
    assert_eq!(state["ledger_window"][0]["order"].as_array().unwrap().len(), 4);
    assert_eq!(clause["identity_base"], 1, "the retained slice is rebased");
    assert!(
        clause["positions"].as_array().is_some_and(|positions| !positions.is_empty()),
        "the pending clause keeps later timestamped positions after ledger eviction"
    );

    let mut resumed =
        MonitorSession::resume(world.unit.package(), &before, request(), &limits, &cancel).unwrap();
    let mut latest = None;
    for stamp in [5, 6] {
        let appended = text(0);
        let original_step = original.step(stamped(&appended, stamp), &cancel).unwrap();
        let resumed_step = resumed.step(stamped(&appended, stamp), &cancel).unwrap();
        assert_eq!(
            original_step.statuses[0].1.record().category,
            resumed_step.statuses[0].1.record().category
        );
        let usage = original_step.statuses[0]
            .1
            .record()
            .usage()
            .expect("the retained suffix reports step usage");
        let restored_usage = resumed_step.statuses[0]
            .1
            .record()
            .usage()
            .expect("the restored retained suffix reports step usage");
        assert_eq!(usage.step.temporal_visits, restored_usage.step.temporal_visits);
        assert_eq!(usage.step.trace_positions, restored_usage.step.trace_positions);
        latest = Some((usage.step.temporal_visits, usage.step.trace_positions));
    }
    let (temporal_visits, trace_positions) = latest.unwrap();
    assert!(temporal_visits <= 2 && trace_positions <= 2);
    original.assert_progress(progress(5), &cancel).unwrap();
    resumed.assert_progress(progress(5), &cancel).unwrap();
    assert_eq!(
        original.checkpoint().unwrap().as_bytes(),
        resumed.checkpoint().unwrap().as_bytes()
    );
}

#[test]
#[trace("FR-501-AC-20", "FR-643-AC-29")]
fn false_activation_masks_refusal_and_later_monotone_append_matches_batch() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile w = \"{STAMPED}\";\n\
         record Reading {{ level: Int[0, 9]; }}\n\
         type Zero = Int[0, 0];\n\
         function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] pure {{ xs }}\n\
         function refusingCount using v(n: Integer): Zero pure {{ count<Zero>(m in ints(sequence[n]): m > 0) }}\n\
         temporal RefusalProbe using w over (r: Reading) clock \"plant-ms\" on each (e: Reading) when (true) {{ holds(r.level >= 2 and refusingCount(r.level) = 0) }}"
    );
    let world = world_source_mode(&source, Some(CheckMode::Kernel));
    let cancel = Cancel::new();
    let request = || MonitorOpen {
        clauses: clauses(&["RefusalProbe"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(
        world.unit.package(),
        request(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .unwrap();
    let masked = session.step(stamped(&text(0), 1), &cancel).unwrap();
    assert_eq!(masked.statuses[0].1.record().verdict, MonitorVerdict::Violated);
    let changed = session.step(stamped(&text(2), 2), &cancel).unwrap();
    let record = changed.statuses[0].1.record();
    assert_eq!(record.verdict, MonitorVerdict::Violated);
    let final_step = session.step(stamped(&text(0), 3), &cancel).unwrap();
    let record = final_step.statuses[0].1.record();
    assert_eq!(record.verdict, MonitorVerdict::Violated);
    assert!(
        record
            .usage()
            .is_some_and(|usage| usage.step.temporal_visits >= 2),
        "the third append re-reads the previously masked refusing activation"
    );

    let observations = [(0, 1), (2, 2), (0, 3)]
        .into_iter()
        .map(|(value, stamp)| TimestampedObservation {
            document: spine::sample_position(&text(value)),
            stamp,
            order_key: None,
        })
        .collect();
    let batch_trace = TraceInput::Timestamped {
        observations,
        progress: ProgressAssertion {
            watermark: 3,
            completeness: ProgressCompleteness::Complete { through: 3 },
            scope: ProgressClosure::Closed,
            execution: ProgressClosure::Closed,
        },
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: Default::default(),
        }),
    };
    let batch = batch_over(&world, "RefusalProbe", &batch_trace);
    assert_eq!(record.verdict, MonitorVerdict::Violated);
    assert!(matches!(
        &record.report().disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { .. })
    ));
    assert!(matches!(
        &batch.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { .. })
    ));
}

/// FR-501's repeated adjacent late arrivals preserve the carried work bound:
/// each newly covered position is read once, while order lookup stays on the
/// incremental pending index instead of rebuilding a tape permutation.
#[test]
#[trace("FR-501-AC-20", "FR-501-AC-21", "FR-643-AC-29")]
fn timestamped_adjacent_inversions_keep_carried_work_flat() {
    let world = world();
    let mut session = world
        .open(
            &["T"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let cancel = Cancel::new();
    let mut work = Vec::new();
    for index in 0_u64..200 {
        let stamp = match index {
            0 => 0,
            value if value % 2 == 1 => value.saturating_add(1),
            value => value.saturating_sub(1),
        };
        let observed = text(0);
        let step = session
            .step(stamped(&observed, stamp), &cancel)
            .expect("an adjacent inversion is admitted");
        let usage = &step.statuses[0]
            .1
            .record()
            .usage()
            .expect("an open clause has step usage")
            .step;
        work.push(usage.temporal_visits.saturating_add(usage.trace_positions));
    }
    let early = work[1..11].iter().max().copied().unwrap_or(0);
    let late = work[work.len() - 10..].iter().max().copied().unwrap_or(0);
    assert!(late <= early.max(1) * 2, "per-step work grows: {work:?}");
}

/// FR-643-AC-29: exercise and measure a timestamped native-monitor request
/// through its borrowed observation view.
#[test]
#[trace("FR-643-AC-29")]
fn timestamped_native_monitor_reports_work_and_request_time() {
    let world = world();
    let mut session = world
        .open(
            &["T"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let cancel = Cancel::new();
    let mut work = 0_u64;
    let started = std::time::Instant::now();
    for (stamp, level) in [(0_u64, 0), (1, 0), (2, 1), (3, 0), (4, 0), (5, 0)] {
        let sample = text(level);
        let step = session
            .step(stamped(&sample, stamp), &cancel)
            .expect("the timestamped native-monitor step succeeds");
        work = work.saturating_add(
            step.statuses
                .iter()
                .filter_map(|(_, status)| status.record().usage())
                .map(|usage| usage.step.temporal_visits.saturating_add(usage.step.trace_positions))
                .sum::<u64>(),
        );
    }
    let result = session.finish(&cancel).expect("the request finishes");
    let request_wall = started.elapsed();
    assert_eq!(result.records.len(), 1);
    assert_eq!(result.records[0].category.exit_code(), 0);
    eprintln!(
        "timestamped native monitor: work={work} result={} request_wall_us={}",
        result.records[0].category.as_str(),
        request_wall.as_micros()
    );
}

#[test]
#[trace("FR-643-AC-29")]
fn timestamped_native_monitor_command_reports_result_and_request_time() {
    use std::io::BufRead;

    use fsl_analyze::provider::ProviderOptions;
    use fsl_command::command::{self, MonitorProviders, RunLimits};
    use serde_json::{json, Value};

    let directory = tempfile::tempdir().expect("a private request directory");
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
        record Reading { level: Int[0, 9]; }\n\
        dimension Time;\n\
        unit s: Time = rational(1, 1);\n\
        unit ms: Time = rational(1, 1000) * s;\n\
        temporal T using w over (r: Reading) clock \"plant-ms\" on origin { eventually[0,5] holds(r.level > 0) }\n";
    std::fs::write(directory.path().join("unit.fsl"), &source).expect("the source is written");
    let request = json!({
        "format": "native-monitor/1",
        "request": {
            "models": [],
            "program": {"source": {
                "file": "unit.fsl",
                "authority": "test",
                "identity": "qsl-5079-timing",
                "document": "Qsl5079Timing",
                "formal_revision": 1
            }},
            "clocks": {"plant-ms": {
                "kind": "timestamped_event",
                "timestamp_unit": "ms"
            }},
            "clauses": [{"name": "T"}],
            "trace": {
                "kind": "timestamped",
                "lower_boundary": "authoritative-origin",
                "binding": {
                    "profile": STAMPED,
                    "clock": "plant-ms",
                    "parameters": {
                        "kind": "timestamped_event",
                        "timestamp_unit": "ms"
                    }
                }
            }
        }
    });
    let path = directory.path().join("monitor.json");
    std::fs::write(&path, request.to_string()).expect("the request is written");
    let mut lines = Vec::new();
    for (stamp, level) in [(0_u64, 0), (1, 0), (2, 1), (3, 0), (4, 0), (5, 0)] {
        let sample: Value = serde_json::from_str(&text(level)).expect("sample JSON");
        lines.push(json!({"observation": {"sample": sample}, "stamp": stamp}).to_string());
    }
    lines.push(json!({"end": true}).to_string());
    let input = lines.join("\n") + "\n";
    let caller = command::CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    let mut events = Vec::new();
    let started = std::time::Instant::now();
    let result = command::monitor(
        &path,
        std::io::Cursor::new(input).split(b'\n'),
        &mut |event| events.push(event.as_value().clone()),
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        &Cancel::new(),
    )
    .expect("the native monitor request succeeds");
    let request_wall = started.elapsed();
    assert_eq!(result.exit_code, 0, "{}", result.as_value());
    assert_eq!(result.as_value()["records"], 7);
    assert_eq!(result.as_value()["refused"], 0);
    assert_eq!(result.as_value()["checked"], 6);
    assert_eq!(result.as_value()["clauses"].as_array().map(Vec::len), Some(1));
    eprintln!(
        "command::monitor timestamped native request: observations=6 events={} result={} request_wall_us={}",
        events.len(),
        result.exit_code,
        request_wall.as_micros()
    );
}

#[test]
#[trace("FSpec-FR-094-AC-14", "FR-643-AC-22")]
fn timestamped_monitor_refuses_expired_identity_even_with_a_retained_stamp_tie() {
    let world = world();
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 1, ..limits(DEFAULT_RETAINED_POSITIONS) };
    let request = || MonitorOpen {
        clauses: clauses(&["T"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let sample = text(0);
    let tied = |value, key| MonitorObservation {
        order_key: Some(spine::TimestampedOrderKey { authority: "fixture".into(), key }),
        ..stamped(value, 0)
    };
    session.step(tied(&sample, 0), &cancel).unwrap();
    session.step(tied(&sample, 1), &cancel).unwrap();
    session.assert_progress(progress(0), &cancel).unwrap();
    let saved = session.checkpoint().unwrap();
    let mut resumed = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    for monitor in [&mut session, &mut resumed] {
        let conflict = |monitor: &mut MonitorSession<'_>, observation| {
            let Err(StageFailure::Refused(MonitorRefusal::Contradiction(refusal))) =
                monitor.step(observation, &cancel)
            else {
                panic!("covered observation must be refused")
            };
            assert_eq!(monitor.checkpoint().unwrap().as_bytes(), saved.as_bytes());
            refusal.contradiction
        };
        let expired = conflict(monitor, tied(&sample, 0));
        assert_eq!(expired.dimension, ContradictedDimension::Completeness);
        assert!(matches!(expired.retained,
            fsl_foundation::progress::ProgressValue::MonitorBoundary { first_position: 1, .. }
        ));
        let held = conflict(monitor, tied(&sample, 1));
        assert_eq!(held.dimension, ContradictedDimension::Watermark);
    }
}

#[test]
#[trace("FR-643-AC-11", "FSpec-FR-364-AC-30")]
fn sliding_monitor_identities_keep_absolute_breaches_with_zero_or_four_positions() {
    let source = format!(
        "{UNIT}\n temporal Reply using i over (r: Reading) clock \"steps\" on origin {{\n\
            always (holds(r.level = 2) implies eventually[0,5] holds(r.level = 9))\n}}"
    );
    let world = world_source(&source);
    let cancel = Cancel::new();
    for retained_identities in [0, 4, 64] {
        let limits = MonitorLimits {
            retained_identities,
            ..limits(DEFAULT_RETAINED_POSITIONS)
        };
        let request = || MonitorOpen {
            clauses: clauses(&["Reply"]),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        };
        let mut session =
            MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        let mut found = Vec::new();
        for at in 0..11 {
            let value = text(if at == 0 || at == 5 { 2 } else { 0 });
            let step = session.step(sample(&value), &cancel).unwrap();
            for (name, status) in &step.statuses {
                if !step.changed.contains(name) || status.record().category.exit_code() != 10 {
                    continue;
                }
                let position = status
                    .settlement()
                    .unwrap()
                    .reading
                    .as_ref()
                    .unwrap()
                    .position
                    .unwrap();
                let document = published_document(status.record().report());
                let evidence = &document["disposition"]["temporal"]["counterexample"];
                assert_eq!(evidence["trace_position"], position, "{document}");
                let base = (at + 1_u64).saturating_sub(retained_identities);
                let omitted = base.saturating_sub(position);
                assert_eq!(
                    evidence.get("omitted_prefix"),
                    (omitted > 0)
                        .then(|| serde_json::json!(omitted.to_string()))
                        .as_ref()
                );
                let samples: Vec<_> = evidence["prefix"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|sample| sample["sample"].as_str().unwrap().parse::<u64>().unwrap())
                    .collect();
                assert_eq!(samples, (position.max(base)..=at).collect::<Vec<_>>());
                let encoded = serde_json::to_vec(&document).unwrap();
                if omitted > 0 {
                    let Err(refusal) = spine::read_native_run_result(&encoded) else {
                        panic!("the batch reader admitted monitor-only evidence");
                    };
                    assert!(refusal.to_string().contains("omitted_prefix"), "{refusal}");
                }
                found.push((at, position));
            }
            if at == 7 {
                let saved = session.checkpoint().unwrap();
                if retained_identities == 4 {
                    let smaller = MonitorLimits {
                        retained_identities: 0,
                        ..limits.clone()
                    };
                    let mut resumed = MonitorSession::resume(
                        world.unit.package(),
                        &saved,
                        request(),
                        &smaller,
                        &cancel,
                    )
                    .unwrap();
                    let mut last = None;
                    for _ in 8..11 {
                        last = Some(resumed.step(sample(&text(0)), &cancel).unwrap());
                    }
                    let step = last.unwrap();
                    let report = published_document(step.statuses[0].1.record().report());
                    let evidence = &report["disposition"]["temporal"]["counterexample"];
                    assert_eq!(evidence["trace_position"], 5);
                    assert_eq!(evidence["omitted_prefix"], "6");
                    assert_eq!(evidence["prefix"], serde_json::json!([]));
                }
                session = MonitorSession::resume(
                    world.unit.package(),
                    &saved,
                    request(),
                    &limits,
                    &cancel,
                )
                .unwrap();
                assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
            }
        }
        assert_eq!(found, [(5, 0), (10, 5)], "window of {retained_identities}");
        assert_eq!(
            session.finish(&cancel).unwrap().records[0]
                .category
                .exit_code(),
            10
        );
    }
}

#[test]
#[trace("FR-643-AC-21", "FSpec-FR-114-AC-6", "FSpec-FR-114-AC-9")]
fn window_monitor_breaches_are_reported_once_across_progress_and_resume() {
    let source = format!(
        "{UNIT}\n\
         temporal EventBreach using e over (r: Reading) clock \"events\" on origin {{ always[0,9] holds(r.level < 2) }}\n\
         temporal SampleBreach using f over (r: Reading) clock \"samples\" on origin {{ always[0,9] holds(r.level < 2) }}\n\
         temporal TimedBreach using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}"
    );
    let world = world_source(&source);
    for (name, kind, binding) in [
        (
            "EventBreach",
            MonitorTraceKind::Progressed,
            events_binding(),
        ),
        (
            "SampleBreach",
            MonitorTraceKind::Progressed,
            samples_binding(),
        ),
        (
            "TimedBreach",
            MonitorTraceKind::Timestamped,
            stamped_binding(),
        ),
    ] {
        let cancel = Cancel::new();
        let mut session = world
            .open(
                &[name],
                kind,
                Some(binding.clone()),
                DEFAULT_RETAINED_POSITIONS,
            )
            .unwrap();
        let mut breaches = Vec::new();
        let mut collect = |step: fsl_analyze::monitor_session::MonitorStep| {
            for (clause, status) in step.statuses {
                if step.changed.contains(&clause) && status.record().category.exit_code() == 10 {
                    if let Some(settlement) = status.settlement() {
                        breaches.push(settlement.reading.as_ref().unwrap().position.unwrap());
                    }
                }
            }
        };
        for position in 0..7 {
            let level = if [2, 5, 6].contains(&position) { 2 } else { 0 };
            let text = text(level);
            let observation = if kind == MonitorTraceKind::Timestamped {
                stamped(&text, position)
            } else {
                sample(&text)
            };
            collect(session.step(observation, &cancel).unwrap());
            collect(
                session
                    .assert_progress(progress(position), &cancel)
                    .unwrap(),
            );
            if position == 3 {
                let checkpoint = session.checkpoint().unwrap();
                assert!(session.assert_progress(progress(2), &cancel).is_err());
                let interrupted = Cancel::new();
                let refused =
                    session.assert_progress_with_checkpoint(progress(4), &interrupted, &|| {
                        interrupted.cancel(filament_exact::CancelCause::Deadline);
                    });
                assert!(matches!(
                    refused,
                    Err(StageFailure::Cancelled(
                        filament_exact::CancelCause::Deadline
                    ))
                ));
                assert_eq!(
                    session.checkpoint().unwrap().as_bytes(),
                    checkpoint.as_bytes()
                );
                session = MonitorSession::resume(
                    world.unit.package(),
                    &checkpoint,
                    MonitorOpen {
                        clauses: clauses(&[name]),
                        kind,
                        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                        binding: Some(binding.clone()),
                        cover: None,
                        ledger: None,
                        packages: &world.packages,
                        sources: &world.sources,
                        temporal_selections: &world.selections,
                    },
                    &limits(DEFAULT_RETAINED_POSITIONS),
                    &cancel,
                )
                .unwrap_or_else(|failure| panic!("{name} resume: {failure:?}"));
                assert_eq!(
                    session.checkpoint().unwrap().as_bytes(),
                    checkpoint.as_bytes()
                );
            }
        }
        assert_eq!(breaches, [2, 5, 6], "{name}");
        assert_eq!(
            session.finish(&cancel).unwrap().records[0]
                .category
                .exit_code(),
            10,
            "{name}"
        );
    }
}

#[test]
#[trace("FR-643-AC-21", "FSpec-FR-114-AC-7")]
fn finite_monitor_breach_at_finish_and_cancelled_publication() {
    let source = format!("{UNIT}\n temporal End using e over (r: Reading) clock \"events\" on each (q: Reading) {{ eventually[0,2] holds(r.level = 9) }}");
    let world = world_source(&source);
    for cancel_finish in [false, true] {
        let cancel = Cancel::new();
        let mut session = world
            .open(
                &["End"],
                MonitorTraceKind::Finite,
                None,
                DEFAULT_RETAINED_POSITIONS,
            )
            .unwrap();
        for text in [
            r#"{"level":{"integer":"0"}}"#,
            r#"{"level":{"integer":"1"}}"#,
        ] {
            let step = session
                .step(
                    MonitorObservation {
                        position: MonitorPosition::Sample(text),
                        stamp: None,
                        order_key: None,
                        missing: &[],
                    },
                    &cancel,
                )
                .unwrap();
            assert!(step.statuses.iter().all(|(_, status)| !status.is_settled()));
        }
        let (_, stopped, step) =
            crate::with_eval_context(fsl_foundation::default_value_limits(), &cancel, |context| {
                session.0.finish_with_breaches(&cancel, context, &|| {
                    if cancel_finish {
                        cancel.cancel(filament_exact::CancelCause::Deadline);
                    }
                })
            })
            .unwrap();
        if cancel_finish {
            assert_eq!(stopped, Some(filament_exact::CancelCause::Deadline));
            assert!(step.statuses.is_empty());
            continue;
        }
        assert_eq!(stopped, None);
        let positions: Vec<_> = step
            .statuses
            .iter()
            .map(|(_, status)| {
                assert_eq!(status.settlement().unwrap().trigger.as_str(), "finish");
                let spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at }) =
                    status.record().report().disposition
                else {
                    panic!("expected a finish breach")
                };
                at
            })
            .collect();
        assert_eq!(positions, [0, 1]);
    }
}

const PATH: &str = "monitor-incremental.native";
const STAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";
const EVENTS: &str = "filament.temporal.event-position.false-extension/v1";
const SAMPLES: &str = "filament.temporal.fixed-sample.false-extension/v1";

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile e = \"filament.temporal.event-position.false-extension/v1\";\n\
    profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
    profile i = \"filament.temporal.infinite-trace/v1\";\n\
    profile f = \"filament.temporal.fixed-sample.false-extension/v1\";\n\
    record Reading { level: Int[0, 9]; }\n\
    record Run { level: Int[0, 9]; stopped: Boolean; }\n\
    dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    unit ms : Time = rational(1, 1000) * s;\n\
    temporal Counted using w over (r: Reading) clock \"plant-ms\" on origin { always[0,5] (count over past[0 ms, 3 ms] min_count 0 <= 9) }\n\
    temporal Twos using w over (r: Reading) clock \"plant-ms\" on origin { always[0,5] (count where holds(r.level = 2) over past[0 ms, 3 ms] min_count 0 <= 1) }\n\
    temporal TwosMin using w over (r: Reading) clock \"plant-ms\" on origin { always[2,5] (sum of r.level where holds(r.level = 2) over past[0 ms, 3 ms] min_count 2 <= 100) }\n\
    temporal Median using w over (r: Reading) clock \"plant-ms\" on origin { always[0,5] (quantile 0.5 of r.level over past[0 ms, 3 ms] <= 1) }\n\
    temporal E using e over (r: Reading) clock \"events\" on origin { eventually[0,2] holds(r.level = 2) }\n\
    temporal T using w over (r: Reading) clock \"plant-ms\" on origin { eventually[0,5] holds(r.level > 0) }\n\
    temporal Reaches using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 2) }\n\
    temporal Never using i over (r: Reading) clock \"steps\" on origin { always holds(r.level < 2) }\n    temporal Below using i over (r: Reading) clock \"steps\" on origin { always holds(r.level < 9) }\n    temporal Recent using e over (r: Reading) clock \"events\" on origin { always[0,9] (count where holds(r.level = 2) over past[0, 3] min_count 0 <= 1) }\n\
    temporal Bounded using e over (r: Reading) clock \"events\" on origin { eventually[0,1] holds(r.level = 2) }\n\
    temporal AtMostOne using i over (r: Reading) clock \"steps\" on origin { always holds(r.level <= 1) }\n\
    temporal Nine using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 9) }\n\
    temporal Sampled using f over (r: Reading) clock \"samples\" on origin { eventually[0,3] holds(r.level = 9) }\n\
    temporal Past using e over (r: Reading) clock \"events\" on each (q: Reading) { once[0,2] holds(r.level = 9) }\n\
    temporal Window using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) { eventually[0,4] holds(r.level = 2) }\n\
    temporal Fast using e over (r: Run) clock \"events\" on origin { capture startFast: Boolean = r.level > 3; eventually[0,3] holds(r.stopped or not startFast) }\n";

struct World {
    unit: spine::CheckedUnit,
    sources: Vec<Source>,
    selections: Vec<TemporalClockSelection>,
    packages: ModelPackageInput,
}

fn selections(parsed: &fsl_cst::ParsedSource) -> Vec<TemporalClockSelection> {
    use fsl_forms::DeclarationForm;
    let unit = fsl_forms::build_unit(parsed).expect("the unit forms");
    let profiles = &unit.selections().profiles;
    unit.forms()
        .iter()
        .filter_map(|form| {
            let DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            let selected = profiles
                .iter()
                .find(|profile| profile.selection.alias == clause.profile.alias)
                .expect("the temporal profile is selected");
            let clock = match selected.selection.identity.as_str() {
                EVENTS => ClockConfiguration::EventPosition {
                    sequence_authority: "events".into(),
                },
                STAMPED => ClockConfiguration::TimestampedEvent {
                    timestamp_unit: "ms".into(),
                },
                SAMPLES => ClockConfiguration::FixedSample {
                    epoch: fsl_package::ClockExactNumber::Integer {
                        decimal: "0".into(),
                    },
                    period: fsl_package::ClockExactNumber::Integer {
                        decimal: "1".into(),
                    },
                    unit: "sample".into(),
                },
                "filament.temporal.timed/v1" => ClockConfiguration::Timed { unit: "ms".into() },
                _ => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                clock,
            ))
        })
        .collect()
}

fn world() -> World {
    world_source(UNIT)
}

fn world_source(source: &str) -> World {
    world_source_mode(source, None)
}

/// [`world_source`] checked in `check_mode`.
fn world_source_mode(source: &str, check_mode: Option<CheckMode>) -> World {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let identity = SourceIdentity::new("agent-ix", "monitor-incremental");
    let packages =
        crate::fixture_package_input(std::iter::empty::<&[u8]>()).expect("no domain package");
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: PATH,
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the unit parses")
    .into_value();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("selects")
    .into_value();
    let cst = fsl_cst::parse(
        &qsl3309_parser_context,
        identity,
        PATH,
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the unit parses");
    let selections = selections(&cst);
    let unit = spine::check(
        fsl_replay::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&StateClauseExecutionPoints::new()),
        },
        fsl_replay::spine::UnitCheckOptions {
            check_mode,
            temporal_selections: &selections,
            ..fsl_replay::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                fixture.bounds(),
                fixture.storage(),
            )
        },
    )
    .expect("the unit checks")
    .into_value();
    let mut sources = vec![unit.source().clone()];
    sources.extend(unit.libraries().iter().cloned());
    World {
        unit,
        sources,
        selections,
        packages,
    }
}

fn limits(retained_positions: u64) -> MonitorLimits {
    MonitorLimits {
        clause: fsl_replay::spine::CarriedClauseLimits {
            observation: ObservationLimits::default(),
            model: ModelNormalizationLimits::default(),
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
        retained_positions,
        retained_identities: fsl_analyze::monitor::DEFAULT_RETAINED_IDENTITIES,
        spine: fsl_replay::spine::SpineLimits::default(),
    }
}

fn clauses(names: &[&str]) -> Vec<MonitorClause> {
    names
        .iter()
        .map(|name| MonitorClause {
            name: (*name).to_owned(),
            over: None,
        })
        .collect()
}

fn text(level: i64) -> String {
    format!(r#"{{"level":{{"integer":"{level}"}}}}"#)
}

fn stamped_binding() -> TraceBinding {
    TraceBinding {
        profile: STAMPED.into(),
        clock_name: "plant-ms".into(),
        parameters: ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    }
}

fn events_binding() -> TraceBinding {
    TraceBinding {
        profile: EVENTS.into(),
        clock_name: "events".into(),
        parameters: ClockConfiguration::EventPosition {
            sequence_authority: "events".into(),
        },
    }
}

impl World {
    fn open<'a>(
        &'a self,
        names: &[&str],
        kind: MonitorTraceKind,
        binding: Option<TraceBinding>,
        retained: u64,
    ) -> Result<MonitorSession<'a>, StageFailure<MonitorRefusal>> {
        MonitorSession::open(
            self.unit.package(),
            MonitorOpen {
                clauses: clauses(names),
                kind,
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding,
                cover: None,
                ledger: None,
                packages: &self.packages,
                sources: &self.sources,
                temporal_selections: &self.selections,
            },
            &limits(retained),
            &Cancel::new(),
        )
    }

    fn batch_report(
        &self,
        name: &str,
        levels: &[i64],
    ) -> fsl_replay_clause::spine::clause::ClauseRunReport {
        let trace = TraceInput::Finite(
            levels
                .iter()
                .map(|level| spine::sample_position(&text(*level)))
                .collect(),
        );
        run_package_temporal(&PackageTemporalRequest {
            bounds: Default::default(),
            package: self.unit.package(),
            packages: &self.packages,
            model_limits: ModelNormalizationLimits::default(),
            snapshots: &DocumentProvision::new(),
            observation_limits: ObservationLimits::default(),
            name,
            trace: &trace,
            over: None,
            ledger: None,
            sources: &self.sources,
            authentication: None,
        })
    }

    /// The batch trace run over the samples `levels`, as a `finite` trace: each
    /// clause's disposition.
    fn batch(&self, names: &[&str], levels: &[i64]) -> Vec<String> {
        let trace = TraceInput::Finite(
            levels
                .iter()
                .map(|level| spine::sample_position(&text(*level)))
                .collect(),
        );
        names
            .iter()
            .map(|name| {
                let report = run_package_temporal(&PackageTemporalRequest {
                    bounds: Default::default(),
                    package: self.unit.package(),
                    packages: &self.packages,
                    model_limits: ModelNormalizationLimits::default(),
                    snapshots: &DocumentProvision::new(),
                    observation_limits: ObservationLimits::default(),
                    name,
                    trace: &trace,
                    over: None,
                    ledger: None,
                    sources: &self.sources,
                    authentication: None,
                });
                format!("{:?}", report.disposition)
            })
            .collect()
    }
}

fn sample<'a>(text: &'a str) -> MonitorObservation<'a> {
    MonitorObservation {
        position: MonitorPosition::Sample(text),
        stamp: None,
        order_key: None,
        missing: &[],
    }
}

fn stamped<'a>(text: &'a str, stamp: u64) -> MonitorObservation<'a> {
    MonitorObservation {
        position: MonitorPosition::Sample(text),
        stamp: Some(MonitorStamp::Tick(stamp)),
        order_key: None,
        missing: &[],
    }
}

fn progress(watermark: u64) -> ProgressAssertion {
    ProgressAssertion {
        watermark,
        completeness: ProgressCompleteness::Complete { through: watermark },
        scope: ProgressClosure::Open,
        execution: ProgressClosure::Open,
    }
}

fn observed_root_world() -> World {
    world_source(&format!(
        "language \"ix:native\" edition \"1-draft\";
         profile v = \"filament.value.complete/v1\";
         profile e = \"{EVENTS}\";
         record Reading {{ level: Int[0, 9]; }}
         temporal RecordLimit using e over (r: Reading) clock \"events\" on origin {{
            always holds(r.level <= 2)
        }}\n temporal WindowLimit using e over (r: Reading) clock \"events\" on origin {{
            always[0,3] holds(r.level <= 2)
        }}"
    ))
}

#[test]
#[trace("FR-326-AC-8")]
fn observed_event_position_monitor_requires_its_actual_clock_selection() {
    let world = observed_root_world();
    assert_eq!(world.selections.len(), 2);
    let cancel = Cancel::new();
    let request = MonitorOpen {
        clauses: clauses(&["RecordLimit"]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections[1..],
    };
    assert!(matches!(
        MonitorSession::open(world.unit.package(), request, &limits(1), &cancel),
        Err(StageFailure::Refused(_))
    ));
}

#[test]
#[trace("FR-504-AC-10", "FR-643-AC-25")]
fn observed_event_position_compact_carry_preserves_origin_support() {
    use fsl_replay::spine::FiniteWindowReportView::Owned;

    let world = observed_root_world();
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 1, ..limits(1) };
    let request = || MonitorOpen {
        clauses: clauses(&["RecordLimit"]),
        kind: MonitorTraceKind::Progressed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(events_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel)
        .unwrap();
    for level in [0, 1, 2, 1, 0] {
        assert!(session.step(sample(&text(level)), &cancel).unwrap().statuses.iter()
            .all(|(_, status)| status.settlement().is_none()));
    }
    let saved = session.checkpoint().unwrap();
    let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let carried: serde_json::Value = serde_json::from_str(
        wire["clauses"][0]["state"].as_str().unwrap(),
    ).unwrap();
    assert_eq!(carried["identity_window"]["base"], 4);
    assert_eq!(carried["positions"].as_array().unwrap().len(), 1);
    assert!(wire["ledger"].is_null(), "observing a record does not assert progress");
    let resumed = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel)
        .unwrap();
    assert_eq!(saved.as_bytes(), resumed.checkpoint().unwrap().as_bytes());
    let assertion = ProgressAssertion { scope: ProgressClosure::Closed, ..progress(4) };
    let trace = TraceInput::Progressed {
        trace: [0, 1, 2, 1, 0].iter().map(|level| spine::sample_position(&text(*level))).collect(),
        progress: assertion,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: events_binding(),
    };
    let authentication = observed_root_authentication(&world);
    let batch = observed_root_report(&world, Some(&authentication), &trace);
    let Some(Owned(expected)) = &batch.finite_window else {
        panic!("complete batch carries its decision support");
    };
    for mut monitor in [session, resumed] {
        monitor.assert_progress(assertion, &cancel).unwrap();
        let (outcome, stopped, finish) = monitor.finish_with_breaches(&cancel).unwrap();
        assert!(stopped.is_none() && finish.statuses.is_empty());
        let result = outcome.records[0].report();
        assert_eq!(result.category(), filament_semantic_value::catalog::Category::Success);
        let Some(Owned(actual)) = &result.finite_window else {
            panic!("complete carried root carries its decision support");
        };
        assert_eq!(actual.identity, expected.identity);
        assert_eq!(actual.support, expected.support);
    }
}

#[test]
#[trace("FR-643-AC-25")]
fn observed_event_position_resume_enforces_the_requested_progress_capacity() {
    let world = observed_root_world();
    let cancel = Cancel::new();
    let limits_at = |covered_positions| {
        let base = limits(1);
        MonitorLimits {
            retained_identities: 1,
            clause: fsl_replay::spine::CarriedClauseLimits {
                covered_positions,
                ..base.clause
            },
            ..base
        }
    };
    let request = || MonitorOpen {
        clauses: clauses(&["RecordLimit"]),
        kind: MonitorTraceKind::Progressed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(events_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(
        world.unit.package(), request(), &limits_at(3), &cancel,
    ).unwrap();
    for level in [0, 1, 2] {
        session.step(sample(&text(level)), &cancel).unwrap();
    }
    let saved = session.checkpoint().unwrap();
    let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let tracker: serde_json::Value = serde_json::from_str(
        wire["clauses"][0]["progress_state"].as_str().unwrap(),
    ).unwrap();
    assert_eq!(tracker["positions"].as_array().unwrap().len(), 3);
    let carried: serde_json::Value = serde_json::from_str(
        wire["clauses"][0]["state"].as_str().unwrap(),
    ).unwrap();
    assert_eq!(carried["positions"].as_array().unwrap().len(), 1);
    let resumed = MonitorSession::resume(
        world.unit.package(), &saved, request(), &limits_at(3), &cancel,
    ).unwrap();
    assert_eq!(resumed.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    assert!(matches!(
        MonitorSession::resume(world.unit.package(), &saved, request(), &limits_at(2), &cancel),
        Err(StageFailure::Refused(MonitorRefusal::State { .. }))
    ));
}

fn observed_root_authentication(world: &World) -> PackageAuthentication {
    spine::authenticate_emission(
        world.unit.package(), &world.selections, &world.packages,
        &SpineLimits::default(), &Cancel::new(),
    ).expect("the observed root emits and the strict package reader admits it")
}

fn observed_root_report(
    world: &World,
    authentication: Option<&PackageAuthentication>,
    trace: &TraceInput,
) -> ClauseRunReport {
    run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name: "RecordLimit",
        trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: authentication.map(PackageAuthentication::temporal),
    })
}

#[test]
#[trace("FR-326-AC-8", "FR-327-AC-16")]
fn observed_event_position_root_and_explicit_window_close_differently() {
    use fsl_replay::spine::{ClauseDisposition, TemporalVerdict};

    let world = observed_root_world();
    let authentication = observed_root_authentication(&world);
    let finite = |levels: &[i64]| TraceInput::Finite(
        levels.iter().map(|level| spine::sample_position(&text(*level))).collect(),
    );
    let root = observed_root_report(&world, Some(&authentication), &finite(&[0, 1, 2]));
    assert!(matches!(root.disposition, ClauseDisposition::Temporal(TemporalVerdict::Holds)));
    let window = world.batch_report("WindowLimit", &[0, 1, 2]);
    assert!(matches!(window.disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })));
    let violated = observed_root_report(&world, Some(&authentication), &finite(&[0, 3, 4]));
    assert!(matches!(violated.disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })));
    assert_eq!(violated.decisive.as_ref().and_then(|decisive| decisive.position), Some(1));
    let missing = observed_root_report(&world, None, &finite(&[0, 1, 2]));
    assert_eq!(missing.category(), filament_semantic_value::catalog::Category::Refusal);
}

#[test]
#[trace("FR-504-AC-10")]
fn observed_event_position_progress_closes_only_the_actual_observations() {
    use fsl_replay::spine::{ClauseDisposition, TemporalVerdict};

    let world = observed_root_world();
    let authentication = observed_root_authentication(&world);
    let progressed = |levels: &[i64], assertion, lower_boundary, binding| {
        TraceInput::Progressed {
            trace: levels.iter().map(|level| spine::sample_position(&text(*level))).collect(),
            progress: assertion,
            lower_boundary,
            binding,
        }
    };
    let report = |levels: &[i64], assertion| {
        let trace = progressed(levels, assertion,
            ProgressLowerBoundary::AuthoritativeOrigin, events_binding());
        observed_root_report(&world, Some(&authentication), &trace)
    };
    let opened = report(&[0, 1], progress(9));
    assert!(matches!(opened.disposition, ClauseDisposition::Temporal(TemporalVerdict::PendingNextEvent { .. })));
    let closed = ProgressAssertion { scope: ProgressClosure::Closed, ..progress(9) };
    let empty_open = report(&[], progress(0));
    assert!(matches!(empty_open.disposition,
        ClauseDisposition::Temporal(TemporalVerdict::PendingNextEvent { .. })));
    assert!(empty_open.finite_window.is_some());
    let empty_closed = report(&[], closed);
    assert_eq!(empty_closed.category(), filament_semantic_value::catalog::Category::Refusal);
    let completed = report(&[0, 1], closed);
    assert!(matches!(completed.disposition, ClauseDisposition::Temporal(TemporalVerdict::Holds)));
    let window = completed.finite_window.unwrap();
    let fsl_replay::spine::FiniteWindowReportView::Owned(window) = window else {
        panic!("batch progress uses an owned report");
    };
    assert_eq!(window.support.iter().map(|entry| entry.position).collect::<Vec<_>>(), [0, 1]);
    let incomplete = report(&[0, 1], ProgressAssertion {
        completeness: ProgressCompleteness::Incomplete, ..closed
    });
    assert!(matches!(incomplete.disposition, ClauseDisposition::Temporal(TemporalVerdict::Indeterminate { .. })));
    let violated = report(&[0, 3], progress(9));
    assert!(matches!(violated.disposition,
        ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })));
    assert_eq!(violated.decisive.as_ref().and_then(|decisive| decisive.position), Some(1));
    let cutoff = progressed(&[0, 1], closed, ProgressLowerBoundary::HistoryCutoff, events_binding());
    let cutoff = observed_root_report(&world, Some(&authentication), &cutoff);
    assert!(matches!(cutoff.disposition, ClauseDisposition::Temporal(
        TemporalVerdict::Indeterminate { reason: fsl_replay::spine::TemporalIndeterminateReason::MissingHistory, .. }
    )));
    let wrong_kind = TraceBinding { parameters: samples_binding().parameters, ..events_binding() };
    let wrong_kind = progressed(&[0, 1], closed, ProgressLowerBoundary::AuthoritativeOrigin, wrong_kind);
    let wrong_kind = observed_root_report(&world, Some(&authentication), &wrong_kind);
    assert_eq!(wrong_kind.category(), filament_semantic_value::catalog::Category::Refusal);
}

#[test]
#[trace("FR-643-AC-25")]
fn observed_event_position_monitor_resumes_at_the_next_real_observation() {
    let world = observed_root_world();
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 1, ..limits(1) };
    for kind in [MonitorTraceKind::Finite, MonitorTraceKind::Progressed] {
        let progressed = kind == MonitorTraceKind::Progressed;
        let request = || MonitorOpen {
            clauses: clauses(&["RecordLimit"]),
            kind,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: progressed.then(events_binding),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        };
        let positions = |step: fsl_analyze::monitor_session::MonitorStep| {
            let changed = step.changed;
            step.statuses.into_iter().filter_map(|(name, status)| {
                (changed.contains(&name) && status.record().category.exit_code() == 10)
                    .then(|| status.settlement()?.reading.as_ref()?.position)
                    .flatten()
            }).collect::<Vec<_>>()
        };
        let mut session =
            MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
        assert!(positions(session.step(sample(&text(1)), &cancel).unwrap()).is_empty());
        assert_eq!(positions(session.step(sample(&text(3)), &cancel).unwrap()), [1]);
        assert_eq!(positions(session.step(sample(&text(4)), &cancel).unwrap()), [2]);
        assert!(positions(session.step(sample(&text(0)), &cancel).unwrap()).is_empty());
        let saved = session.checkpoint().unwrap();
        let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
        let live: serde_json::Value = serde_json::from_str(
            wire["clauses"][0]["state"].as_str().unwrap(),
        ).unwrap();
        assert_eq!(live["identity_window"]["base"], 3);
        assert_eq!(live["positions"].as_array().unwrap().len(), 1);
        let mut resumed =
            MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel)
                .unwrap_or_else(|failure| panic!("{kind:?} resume after breach: {failure:?}"));
        for monitor in [&mut session, &mut resumed] {
            assert_eq!(positions(monitor.step(sample(&text(4)), &cancel).unwrap()), [4]);
            let before = monitor.checkpoint().unwrap();
            assert!(monitor.step(sample(&text(10)), &cancel).is_err());
            assert_eq!(monitor.checkpoint().unwrap().as_bytes(), before.as_bytes());
            assert_eq!(positions(monitor.step(sample(&text(5)), &cancel).unwrap()), [5]);
            if progressed {
                assert!(positions(monitor.assert_progress(progress(5), &cancel).unwrap()).is_empty());
                let before = monitor.checkpoint().unwrap();
                assert!(matches!(monitor.assert_progress(progress(4), &cancel),
                    Err(StageFailure::Refused(MonitorRefusal::Contradiction(_)))));
                assert_eq!(monitor.checkpoint().unwrap().as_bytes(), before.as_bytes());
                let closed = ProgressAssertion { scope: ProgressClosure::Closed, ..progress(5) };
                assert!(positions(monitor.assert_progress(closed, &cancel).unwrap()).is_empty());
            }
        }
        assert_eq!(
            session.checkpoint().unwrap().as_bytes(),
            resumed.checkpoint().unwrap().as_bytes(),
        );
        for monitor in [session, resumed] {
            let (outcome, stopped, finish) = monitor.finish_with_breaches(&cancel).unwrap();
            assert!(stopped.is_none());
            assert!(positions(finish).is_empty());
            assert_eq!(outcome.records[0].category.exit_code(), 10);
            assert_eq!(outcome.settlements[0].reading.as_ref().and_then(|reading| reading.position), Some(1));
            assert_eq!(outcome.records[0].report().decisive.as_ref().and_then(|decisive| decisive.position), Some(1));
        }
    }
    let mut all_true = world
        .open(&["RecordLimit"], MonitorTraceKind::Finite, None, DEFAULT_RETAINED_POSITIONS)
        .unwrap();
    all_true.step(sample(&text(2)), &cancel).unwrap();
    let (outcome, stopped, finish) = all_true.finish_with_breaches(&cancel).unwrap();
    assert!(stopped.is_none());
    assert!(finish.statuses.is_empty());
    assert_eq!(outcome.records[0].category.exit_code(), 0);
}

#[test]
#[trace("FR-643-AC-15", "FR-644-AC-37")]
fn a_deadline_at_the_monitor_commit_retains_the_previous_checkpoint() {
    use filament_exact::CancelCause::Deadline;
    let world = world();
    let mut session = world
        .open(
            &["Reaches"],
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    let before = session.checkpoint().unwrap();
    let observation = text(2);
    let cancel = Cancel::new();
    let result =
        session.step_with_checkpoint(sample(&observation), &cancel, &|| cancel.cancel(Deadline));
    assert!(matches!(result, Err(StageFailure::Cancelled(Deadline))));
    assert_eq!(session.checkpoint().unwrap().as_bytes(), before.as_bytes());

    let completed = session.step(sample(&observation), &Cancel::new()).unwrap();
    let settled = completed.statuses[0].1.record().verdict.clone();
    let cancel = Cancel::new();
    let (summary, cause) = session
        .finish_or_cancelled_with_checkpoint(&cancel, &|| cancel.cancel(Deadline))
        .unwrap();
    assert_eq!(cause, Some(Deadline));
    assert_eq!(summary.records[0].verdict, settled);
}

#[test]
#[trace("FR-643-AC-15", "FR-643-AC-29")]
fn a_deadline_during_open_resume_or_progress_preserves_monitor_state() {
    use filament_exact::CancelCause::Deadline;
    let world = world();
    let open = || MonitorOpen {
            clauses: clauses(&["T", "Counted"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let bound = limits(DEFAULT_RETAINED_POSITIONS);
    let cancelled_open = FixtureContext::new().with_deadline();
    assert!(matches!(
        MonitorSession::open(
            world.unit.package(),
            open(),
            &bound,
            cancelled_open.bounds().cancel()
        ),
        Err(StageFailure::Cancelled(Deadline))
    ));
    let mut session =
        MonitorSession::open(world.unit.package(), open(), &bound, &Cancel::new()).unwrap();
    session.step(stamped(&text(1), 5), &Cancel::new()).unwrap();
    let saved = session.checkpoint().unwrap();
    let cancelled_resume = FixtureContext::new().with_deadline();
    assert!(matches!(
        MonitorSession::resume(
            world.unit.package(),
            &saved,
            open(),
            &bound,
            cancelled_resume.bounds().cancel()
        ),
        Err(StageFailure::Cancelled(Deadline))
    ));
    let cancel = Cancel::new();
    assert!(matches!(
        session.assert_progress_with_checkpoint(progress(5), &cancel, &|| cancel.cancel(Deadline)),
        Err(StageFailure::Cancelled(Deadline))
    ));
    assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    let completed = session
        .assert_progress(progress(5), &Cancel::new())
        .unwrap();
    let mut restored =
        MonitorSession::resume(world.unit.package(), &saved, open(), &bound, &Cancel::new())
            .unwrap();
    let restored_progress = restored
        .assert_progress(progress(5), &Cancel::new())
        .unwrap();
    assert_eq!(
        completed.statuses[0].1.record().verdict,
        restored_progress.statuses[0].1.record().verdict
    );
}

#[test]
#[trace("FR-643-AC-29")]
fn later_clause_progress_limit_rolls_back_an_earlier_settlement() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal First using e over (r: Reading) clock \"events\" on origin {{ eventually[0,2] holds(r.level = 2) }}\n\
         temporal Second using e over (r: Reading) clock \"events\" on origin {{ eventually[0,2] holds(r.level = 1) }}"
    ));
    let names = ["First", "Second"];
    let cancel = Cancel::new();
    let base = limits(DEFAULT_RETAINED_POSITIONS);
    let bounded = MonitorLimits {
        retained_identities: 2,
        clause: fsl_replay::spine::CarriedClauseLimits {
            covered_positions: 2,
            ..base.clause
        },
        ..base
    };
    let open = || {
        MonitorSession::open(
            world.unit.package(),
            MonitorOpen {
                clauses: clauses(&names),
                kind: MonitorTraceKind::Progressed,
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding: Some(events_binding()),
                cover: None,
                ledger: None,
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &bounded,
            &cancel,
        )
        .expect("opens")
    };
    let mut failed = open();
    let mut uninterrupted = open();
    let first = failed.step(sample(&text(1)), &cancel).unwrap();
    assert!(!first.statuses[0].1.is_settled());
    assert!(first.statuses[1].1.is_settled());
    let first = uninterrupted.step(sample(&text(1)), &cancel).unwrap();
    assert!(!first.statuses[0].1.is_settled());
    assert!(first.statuses[1].1.is_settled());
    for session in [&mut failed, &mut uninterrupted] {
        let step = session.step(sample(&text(0)), &cancel).unwrap();
        assert!(!step.statuses[0].1.is_settled());
        assert!(step.statuses[1].1.is_settled());
    }
    let before = failed.checkpoint().unwrap();
    assert_eq!(before.as_bytes(), uninterrupted.checkpoint().unwrap().as_bytes());

    let Err(StageFailure::Limit(limit)) = failed.step(sample(&text(2)), &cancel) else {
        panic!("the later settled clause reaches its progress-retention cap");
    };
    assert_eq!(limit.setting(), fsl_foundation::Setting::ProgressCoveredPositions);
    assert_eq!(limit.configured_bound(), 2);
    assert_eq!(limit.actual(), 3);
    assert_eq!(failed.checkpoint().unwrap().as_bytes(), before.as_bytes());

    failed.assert_progress(progress(1), &cancel).unwrap();
    uninterrupted.assert_progress(progress(1), &cancel).unwrap();
    let after_refusal = failed.step(sample(&text(2)), &cancel).unwrap();
    let uninterrupted_step = uninterrupted.step(sample(&text(2)), &cancel).unwrap();
    assert!(after_refusal.statuses[0].1.is_settled());
    assert_eq!(
        after_refusal.statuses[0].1.record().verdict,
        uninterrupted_step.statuses[0].1.record().verdict
    );
    assert_eq!(
        failed.checkpoint().unwrap().as_bytes(),
        uninterrupted.checkpoint().unwrap().as_bytes()
    );
}

#[test]
#[trace("FR-643-AC-29")]
fn timestamped_progress_cancellation_rolls_back_sorted_and_drained_prefix() {
    use filament_exact::CancelCause::Deadline;

    fn assert_same_step(
        resumed: fsl_analyze::monitor_session::MonitorStep,
        uninterrupted: fsl_analyze::monitor_session::MonitorStep,
    ) {
        assert_eq!(resumed.changed, uninterrupted.changed);
        assert_eq!(resumed.statuses.len(), uninterrupted.statuses.len());
        for ((resumed_name, resumed_status), (control_name, control_status)) in
            resumed.statuses.iter().zip(&uninterrupted.statuses)
        {
            assert_eq!(resumed_name, control_name);
            assert_eq!(
                resumed_status.record().category.exit_code(),
                control_status.record().category.exit_code()
            );
            assert_eq!(
                qsl_2750_report_fields(resumed_status.record().report()),
                qsl_2750_report_fields(control_status.record().report())
            );
            assert_eq!(resumed_status.settlement(), control_status.settlement());
        }
    }

    fn at(sample: &str, stamp: u64, key: i64) -> MonitorObservation<'_> {
        MonitorObservation {
            order_key: Some(spine::TimestampedOrderKey {
                authority: "fixture".into(),
                key,
            }),
            ..stamped(sample, stamp)
        }
    }

    let world = world_source(&format!(
        "{UNIT}\n\
         temporal First using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ holds(r.level < 2) }}\n\
         temporal Second using w over (r: Reading) clock \"plant-ms\" on origin {{ eventually[0,5] holds(r.level = 9) }}"
    ));
    let names = ["First", "Second"];
    let cancel = Cancel::new();
    let base = limits(DEFAULT_RETAINED_POSITIONS);
    let request = || MonitorOpen {
        clauses: clauses(&names),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let open = || {
        MonitorSession::open(world.unit.package(), request(), &base, &cancel).expect("opens")
    };
    let zero = text(0);
    let two = text(2);
    let three = text(3);
    let four = text(4);
    let five = text(5);
    let mut failed = open();
    let mut uninterrupted = open();
    for session in [&mut failed, &mut uninterrupted] {
        let first = session.step(at(&zero, 0, 0), &cancel).unwrap();
        assert!(first.statuses.iter().all(|(_, status)| !status.is_settled()));
        let breach = session.step(at(&two, 2, 0), &cancel).unwrap();
        assert!(!breach.statuses[1].1.is_settled());
        session.step(at(&three, 3, 0), &cancel).unwrap();
        session.assert_progress(progress(0), &cancel).unwrap();
        let settled = session.assert_progress(progress(2), &cancel).unwrap();
        assert!(settled.statuses[0].1.is_settled());
        assert!(!settled.statuses[1].1.is_settled());
        session.step(at(&four, 4, 9), &cancel).unwrap();
        session.step(at(&five, 3, 1), &cancel).unwrap();
        session.step(at(&three, 4, 0), &cancel).unwrap();
        session.step(at(&five, 5, 0), &cancel).unwrap();
    }
    let before = failed.checkpoint().unwrap();
    assert_eq!(before.as_bytes(), uninterrupted.checkpoint().unwrap().as_bytes());
    let before_state: serde_json::Value = serde_json::from_slice(before.as_bytes()).unwrap();
    let progress_before: serde_json::Value = serde_json::from_str(
        before_state["clauses"][0]["progress_state"]
            .as_str()
            .expect("settled timestamped clause retains progress metadata"),
    )
    .unwrap();
    assert_eq!(progress_before["fixed"], 0);
    let pending_before = progress_before["positions"].as_array().unwrap();
    assert_eq!(
        pending_before
            .iter()
            .map(|position| (
                position["stamp"].as_u64().unwrap(),
                position["order"]["key"].as_i64().unwrap()
            ))
            .collect::<Vec<_>>(),
        [
            (3_u64, 0_i64),
            (4_u64, 9_i64),
            (3_u64, 1_i64),
            (4_u64, 0_i64),
            (5_u64, 0_i64),
        ]
    );

    // The progress checkpoint callback runs after canonical timestamp order
    // and sample-reference replacement have been applied. Cancellation here
    // therefore checks rollback of the reference-only undo journal too.
    assert!(matches!(
        failed.assert_progress_with_checkpoint(progress(3), &cancel, &|| {
            cancel.cancel(Deadline)
        }),
        Err(StageFailure::Cancelled(Deadline))
    ));
    assert_eq!(failed.checkpoint().unwrap().as_bytes(), before.as_bytes());

    // Progress through the newest stamp so canonicalization replaces sample
    // references before cancellation. The failed call must restore both the
    // row order and the reference identity byte-for-byte.
    let canonical_cancel = Cancel::new();
    assert!(matches!(
        failed.assert_progress_with_checkpoint(progress(5), &canonical_cancel, &|| {
            canonical_cancel.cancel(Deadline)
        }),
        Err(StageFailure::Cancelled(Deadline))
    ));
    assert_eq!(failed.checkpoint().unwrap().as_bytes(), before.as_bytes());
    let canonical_retry_cancel = Cancel::new();
    let mut canonical_control_session = MonitorSession::resume(
        world.unit.package(),
        &before,
        request(),
        &base,
        &canonical_retry_cancel,
    )
    .unwrap_or_else(|failure| panic!("resume canonicalization control: {failure:?}"));
    let canonical_recovered = failed
        .assert_progress(progress(5), &canonical_retry_cancel)
        .unwrap();
    let canonical_control = canonical_control_session
        .assert_progress(progress(5), &canonical_retry_cancel)
        .unwrap();
    assert_same_step(canonical_recovered, canonical_control);
    assert_eq!(
        failed.checkpoint().unwrap().as_bytes(),
        canonical_control_session.checkpoint().unwrap().as_bytes()
    );

    let retry_cancel = Cancel::new();
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &before,
        request(),
        &base,
        &retry_cancel,
    )
    .unwrap_or_else(|failure| panic!("resume after cancelled sorted drain: {failure:?}"));
    assert_eq!(resumed.checkpoint().unwrap().as_bytes(), before.as_bytes());
    let recovered = resumed.assert_progress(progress(3), &retry_cancel).unwrap();
    let control = uninterrupted.assert_progress(progress(3), &retry_cancel).unwrap();
    assert_same_step(recovered, control);
    let checkpoint = resumed.checkpoint().unwrap();
    assert_eq!(checkpoint.as_bytes(), uninterrupted.checkpoint().unwrap().as_bytes());
    let state: serde_json::Value = serde_json::from_slice(checkpoint.as_bytes()).unwrap();
    let progress_state: serde_json::Value = serde_json::from_str(
        state["clauses"][0]["progress_state"]
            .as_str()
            .expect("settled timestamped clause retains progress metadata"),
    )
    .unwrap();
    let retained = progress_state["positions"].as_array().unwrap();
    assert_eq!(retained.len(), 3);
    assert_eq!(retained[0]["stamp"], 4);
    assert_eq!(retained[0]["order"]["key"], 0);
    assert_eq!(retained[1]["stamp"], 4);
    assert_eq!(retained[1]["order"]["key"], 9);
    assert_eq!(retained[2]["stamp"], 5);

    let next_failed = resumed.step(at(&zero, 6, 0), &retry_cancel).unwrap();
    let next_control = uninterrupted.step(at(&zero, 6, 0), &retry_cancel).unwrap();
    assert_same_step(next_failed, next_control);
    assert_eq!(
        resumed.checkpoint().unwrap().as_bytes(),
        uninterrupted.checkpoint().unwrap().as_bytes()
    );
    let failed_outcome = resumed.finish(&retry_cancel).unwrap();
    let control_outcome = uninterrupted.finish(&retry_cancel).unwrap();
    assert_eq!(failed_outcome.records.len(), control_outcome.records.len());
    for (resumed_record, control_record) in
        failed_outcome.records.iter().zip(&control_outcome.records)
    {
        assert_eq!(resumed_record.clause, control_record.clause);
        assert_eq!(resumed_record.verdict, control_record.verdict);
        assert_eq!(
            qsl_2750_report_fields(resumed_record.report()),
            qsl_2750_report_fields(control_record.report())
        );
    }
    assert_eq!(failed_outcome.settlements, control_outcome.settlements);
    assert_eq!(failed_outcome.ledger, control_outcome.ledger);
}

/// Under the same incomplete assertion, exact point windows at strictly
/// later stamps need only their own activations. A late reading still reopens
/// the canonical suffix, and the next ordered append can reuse it again.
#[test]
#[trace("FR-820-AC-1")]
fn timestamped_unconfirmed_point_window_reuses_the_unchanged_listing() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal Local using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ always[0,0] holds(r.level < 2) }}"
    ));
    let mut session = world
        .open(
            &["Local"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    let cancel = Cancel::new();
    let mut work = Vec::new();
    let mut history = Vec::new();
    let provisional = ProgressAssertion {
        watermark: 0,
        completeness: ProgressCompleteness::Incomplete,
        scope: ProgressClosure::Open,
        execution: ProgressClosure::Open,
    };
    for stamp in (1..=48).map(|n| n * 2).chain([9, 98]) {
        let reading = text(0);
        history.push(TimestampedObservation {
            document: spine::sample_position(&reading),
            stamp,
            order_key: None,
        });
        let batch = qsl_2750_batch_over(
            &world,
            "Local",
            &qsl_2750_trace(history.clone(), Vec::new(), provisional),
        );
        let step = session.step(stamped(&reading, stamp), &cancel).unwrap();
        let status = &step.statuses[0].1;
        assert!(!status.is_settled());
        qsl_2750_assert_status(status, &batch, &mut None);
        let usage = &status.record().usage().expect("pending step").step;
        work.push(usage.temporal_visits);
    }
    assert!(work[1] > 0);
    assert!(work[1..48].iter().all(|work_at| *work_at <= work[1]), "{work:?}");
    assert!(work[49] <= work[1], "{work:?}");
}

/// Reorder an open suffix after a rejected insertion and restoration, then
/// append a conflicting keyed peer at the newest stamp. Match batch throughout.
#[cfg(feature = "test-support")]
#[test]
#[trace("FR-643-AC-4", "FR-643-AC-15", "FR-643-AC-29", "FR-820-AC-1")]
fn timestamped_unconfirmed_each_reorders_after_rollback_and_resume() {
    use filament_exact::CancelCause::Deadline;

    fn key(key: i64) -> spine::TimestampedOrderKey {
        spine::TimestampedOrderKey {
            authority: "fixture".into(),
            key,
        }
    }

    fn at(value: &str, stamp: u64, index: i64) -> MonitorObservation<'_> {
        MonitorObservation {
            order_key: Some(key(index)),
            ..stamped(value, stamp)
        }
    }

    let world = world_source(&format!(
        "{UNIT}\n\
         temporal Cool using w over (r: Reading) clock \"plant-ms\" on each (q: Reading) {{ always[0,0] holds(r.level < 2) }}"
    ));
    let cancel = Cancel::new();
    let base = limits(DEFAULT_RETAINED_POSITIONS);
    let request = || MonitorOpen {
        clauses: clauses(&["Cool"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut live = MonitorSession::open(world.unit.package(), request(), &base, &cancel).unwrap();
    let initial = ProgressAssertion {
        watermark: 0,
        completeness: ProgressCompleteness::Incomplete,
        scope: ProgressClosure::Open,
        execution: ProgressClosure::Open,
    };
    let mut observed = Vec::new();
    let mut restored = None;
    let mut frozen = None;
    // Stamp 3 changes canonical ranks, stamp 5 inserts before a peer,
    // and the final 6 appends in order but reopens the earlier 6's scan.
    for (stamp, index, level) in [
        (1, 0, 0),
        (5, 2, 0),
        (6, 0, 1),
        (3, 0, 1),
        (5, 1, 0),
        (6, 1, 2),
    ] {
        if stamp == 3 {
            let before = live.checkpoint().unwrap();
            let rejected = text(9);
            assert!(matches!(
                live.step_with_test_timestamped_progress_allocation_failure(
                    at(&rejected, stamp, index),
                    &cancel,
                    0,
                ),
                Err(StageFailure::Refused(MonitorRefusal::NativeConstruction(
                    spine::NativeConstructionFailure::Allocation { .. }
                )))
            ));
            assert_eq!(live.checkpoint().unwrap().as_bytes(), before.as_bytes());
            let interrupted = Cancel::new();
            assert!(matches!(
                live.step_with_checkpoint(at(&rejected, stamp, index), &interrupted, &|| {
                    interrupted.cancel(Deadline)
                }),
                Err(StageFailure::Cancelled(Deadline))
            ));
            assert_eq!(live.checkpoint().unwrap().as_bytes(), before.as_bytes());
            restored = Some(
                MonitorSession::resume(world.unit.package(), &before, request(), &base, &cancel)
                    .unwrap(),
            );
        }
        let reading = text(level);
        observed.push(TimestampedObservation {
            document: spine::sample_position(&reading),
            stamp,
            order_key: Some(key(index)),
        });
        let batch = qsl_2750_batch_over(
            &world,
            "Cool",
            &qsl_2750_trace(observed.clone(), Vec::new(), initial),
        );
        for session in std::iter::once(&mut live).chain(restored.as_mut()) {
            let step = session.step(at(&reading, stamp, index), &cancel).unwrap();
            let status = &step.statuses[0].1;
            qsl_2750_assert_status(status, &batch, &mut frozen);
        }
    }
    let close = ProgressAssertion {
        scope: ProgressClosure::Closed,
        execution: ProgressClosure::Closed,
        ..progress(6)
    };
    let batch = qsl_2750_batch_over(&world, "Cool", &qsl_2750_trace(observed, Vec::new(), close));
    assert!(matches!(
        &batch.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Indeterminate {
            at: 4,
            reason: spine::TemporalIndeterminateReason::ConflictingValuation { position: 4, .. },
        })
    ));
    for mut session in [live, restored.unwrap()] {
        let step = session.assert_progress(close, &cancel).unwrap();
        let status = &step.statuses[0].1;
        qsl_2750_assert_status(status, &batch, &mut frozen);
        let outcome = session.finish(&cancel).unwrap();
        qsl_2750_assert_finished(&outcome.records[0], &batch, &frozen);
    }
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-643-AC-29")]
fn timestamped_progress_allocation_refusal_rolls_back_session() {
    let world = world_source(&format!(
        "{UNIT}\n\
         temporal First using w over (r: Reading) clock \"plant-ms\" on origin {{ eventually[0,5] holds(r.level > 0) }}"
    ));
    let names = ["First"];
    let cancel = Cancel::new();
    let open = || {
        MonitorSession::open(
            world.unit.package(),
            MonitorOpen {
                clauses: clauses(&names),
                kind: MonitorTraceKind::Timestamped,
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding: Some(stamped_binding()),
                cover: None,
                ledger: None,
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &limits(DEFAULT_RETAINED_POSITIONS),
            &cancel,
        )
        .expect("opens")
    };
    let response = text(0);
    let mut failed = open();
    let mut control = open();
    // Keep the clause live so the next carried step must reserve progress for
    // the borrowed timestamped view.
    failed.step(stamped(&response, 0), &cancel).unwrap();
    control.step(stamped(&response, 0), &cancel).unwrap();
    let before = failed.checkpoint().unwrap();
    let Err(StageFailure::Refused(MonitorRefusal::NativeConstruction(
        fsl_replay::spine::NativeConstructionFailure::Allocation {
            requested,
            location,
        },
    ))) = failed.step_with_test_timestamped_progress_allocation_failure(
        stamped(&response, 1),
        &cancel,
        0,
    )
    else {
        panic!("the borrowed progress reservation reports a native allocation refusal");
    };
    assert_eq!(
        requested,
        std::mem::size_of::<fsl_replay_spine::spine::progress::ObservedPosition>()
    );
    assert!(location.is_none());
    assert_eq!(failed.checkpoint().unwrap().as_bytes(), before.as_bytes());

    let retried = failed.step(stamped(&response, 1), &cancel).unwrap();
    let uninterrupted = control.step(stamped(&response, 1), &cancel).unwrap();
    assert_eq!(retried.statuses.len(), uninterrupted.statuses.len());
    assert_eq!(
        qsl_2750_report_fields(retried.statuses[0].1.record().report()),
        qsl_2750_report_fields(uninterrupted.statuses[0].1.record().report())
    );
    assert_eq!(failed.checkpoint().unwrap().as_bytes(), control.checkpoint().unwrap().as_bytes());
}

fn refusal(failure: StageFailure<MonitorRefusal>) -> MonitorRefusal {
    match failure {
        StageFailure::Refused(refusal) => refusal,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

/// FR-643-AC-1 (TC-1666), T-063: observations fed one at a time give, after
/// each, the verdicts the batch monitor gives over the prefix, and `finish`
/// the batch verdicts over the whole trace.
#[test]
#[trace("TC-1666", "FR-643-AC-1")]
fn feeding_one_at_a_time_equals_the_batch_over_each_prefix() {
    let world = world();
    let names = ["Reaches", "Never"];
    let levels = [0, 1, 2, 1, 0];
    let mut session = world
        .open(
            &names,
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        let step = session
            .step(sample(&observed), &Cancel::new())
            .expect("a step");
        let batch = world.batch(&names, &levels[..=index]);
        let stepped: Vec<String> = step
            .statuses
            .iter()
            .map(|(_, status)| format!("{:?}", status.record().report().disposition))
            .collect();
        assert_eq!(stepped, batch, "after observation {index}");
    }
    let outcome = session.finish(&Cancel::new()).expect("ends");
    let finished: Vec<String> = outcome
        .records
        .iter()
        .map(|record| format!("{:?}", record.report().disposition))
        .collect();
    assert_eq!(finished, world.batch(&names, &levels));
    let verdicts: Vec<MonitorVerdict> = outcome
        .records
        .iter()
        .map(|record| record.verdict)
        .collect();
    assert_eq!(
        verdicts,
        vec![MonitorVerdict::Tested, MonitorVerdict::Violated]
    );
}

/// FR-643-AC-3 (TC-1666): a violation settles at the deciding step, later
/// steps report the same result, and each step names the clauses that
/// changed.
#[test]
#[trace("TC-1666", "FR-643-AC-3")]
fn a_settled_clause_never_changes_and_each_step_names_what_changed() {
    let world = world();
    let mut session = world
        .open(
            &["Never"],
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let mut changes = Vec::new();
    for level in [0, 1, 2, 1, 0] {
        let observed = text(level);
        let step = session
            .step(sample(&observed), &Cancel::new())
            .expect("a step");
        changes.push((step.changed.len(), step.statuses[0].1.is_settled()));
    }
    // The first step names the clause (its first status), the deciding third
    // step names it again, and the others name none.
    assert_eq!(
        changes,
        vec![(1, false), (0, false), (1, true), (0, true), (0, true)]
    );
}

/// FR-643-AC-5 (TC-1667): a stamp at or below the retained watermark is
/// refused with a `Watermark` contradiction and leaves the session unchanged;
/// a correct observation is then taken, and the ledger equals the batch
/// run's.
#[test]
#[trace("TC-1667", "FR-643-AC-5", "TC-1666", "FR-643-AC-2")]
fn a_regressing_stamp_is_refused_and_the_ledger_equals_the_batch_run() {
    let world = world();
    let mut session = world
        .open(
            &["T"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let cancel = Cancel::new();
    let mut last = None;
    let mut pending_checkpoint: Option<MonitorState> = None;
    let mut prior_partial_ledger = None;
    let open = || MonitorOpen {
        clauses: clauses(&["T"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    for (stamp, level, watermark) in [(0, 0, 0), (2, 0, 2), (5, 1, 5), (7, 0, 5), (6, 0, 7)] {
        let observed = text(level);
        session
            .step(stamped(&observed, stamp), &cancel)
            .expect("an observation");
        if stamp == 5 {
            // The decisive observation has settled T, before G5 is asserted.
            // Its metadata-only ledger continuation survives a checkpoint.
            let checkpoint = session.checkpoint().expect("checkpoints after settlement");
            for mutation in 0..5 {
                let mut altered: serde_json::Value =
                    serde_json::from_slice(checkpoint.as_bytes()).unwrap();
                match mutation {
                    0 => altered["clauses"][0]["progress_state"] = serde_json::Value::Null,
                    1 => {
                        altered["clauses"][0]
                            .as_object_mut()
                            .unwrap()
                            .remove("progress_state");
                    }
                    2 | 3 => {
                        let mut tracker: serde_json::Value = serde_json::from_str(
                            altered["clauses"][0]["progress_state"].as_str().unwrap(),
                        )
                        .unwrap();
                        if mutation == 2 {
                            tracker["first"] = altered["seen"].clone();
                            tracker["positions"] = serde_json::json!([]);
                            tracker["fixed"] = serde_json::json!(0);
                        } else {
                            tracker["fixed"] =
                                serde_json::json!(tracker["positions"].as_array().unwrap().len());
                        }
                        altered["clauses"][0]["progress_state"] =
                            serde_json::json!(serde_json::to_string(&tracker).unwrap());
                    }
                    4 => {
                        let tracker = altered["clauses"][0]["progress_state"].as_str().unwrap();
                        let mut tracker: serde_json::Value = serde_json::from_str(tracker).unwrap();
                        tracker["positions"].as_array_mut().unwrap().pop();
                        altered = serde_json::from_slice(
                            pending_checkpoint
                                .as_ref()
                                .expect("the pending checkpoint")
                                .as_bytes(),
                        )
                        .unwrap();
                        altered["clauses"][0]["progress_state"] =
                            serde_json::json!(serde_json::to_string(&tracker).unwrap());
                    }
                    _ => unreachable!(),
                }
                let altered = MonitorState::from_bytes(serde_json::to_vec(&altered).unwrap());
                let refused = MonitorSession::resume(
                    world.unit.package(),
                    &altered,
                    open(),
                    &limits(DEFAULT_RETAINED_POSITIONS),
                    &cancel,
                );
                assert!(
                    matches!(
                        refused,
                        Err(StageFailure::Refused(MonitorRefusal::State { .. }))
                    ),
                    "checkpoint mutation {mutation} must not lose pending progress facts"
                );
            }
            session = MonitorSession::resume(
                world.unit.package(),
                &checkpoint,
                open(),
                &limits(DEFAULT_RETAINED_POSITIONS),
                &cancel,
            )
            .expect("resumes after settlement");
        }
        last = Some(
            session
                .assert_progress(progress(watermark), &cancel)
                .expect("progress"),
        );
        if stamp == 7 || stamp == 6 {
            let checkpoint = session
                .checkpoint()
                .expect("checkpoints the partial-history ledger");
            let resumed = MonitorSession::resume(
                world.unit.package(),
                &checkpoint,
                open(),
                &limits(DEFAULT_RETAINED_POSITIONS),
                &cancel,
            )
            .expect("resumes the partial-history ledger");
            if stamp == 7 {
                prior_partial_ledger = resumed
                    .finish(&cancel)
                    .expect("reads the actual G5 ledger")
                    .ledger;
            } else {
                session = resumed;
            }
        }
        if stamp == 2 {
            pending_checkpoint = Some(session.checkpoint().expect("checkpoints while pending"));
            let late = text(1);
            let refused = session
                .step(stamped(&late, 2), &cancel)
                .expect_err("the stamp is at the watermark");
            let MonitorRefusal::Contradiction(contradiction) = refusal(refused) else {
                panic!("a contradiction");
            };
            assert_eq!(
                contradiction.contradiction.dimension,
                ContradictedDimension::Watermark
            );
        }
    }
    let record = last.expect("a step").statuses[0].1.record().clone();
    let outcome = session.finish(&cancel).expect("ends");
    assert_eq!(outcome.records[0].verdict, record.verdict);

    // FR-643 "Batch equality": a settled clause "SHALL report exactly B(s)".
    // The step at 5 settles under G2; later real assertions advance the
    // session ledger, independently of that frozen report.
    // FR-643 "Settling": finite-window settles on "a verdict FR-501 reports
    // with a decisive basis", so the witness settles before G5 is asserted.
    let authentication = spine::authenticate_emission(
        world.unit.package(),
        &world.selections,
        &world.packages,
        &SpineLimits::default(),
        &cancel,
    )
    .expect("emits");
    let observations: Vec<TimestampedObservation> = [(0, 0), (2, 0), (5, 1)]
        .into_iter()
        .map(|(stamp, level)| TimestampedObservation {
            document: spine::sample_position(&text(level)),
            stamp,
            order_key: None,
        })
        .collect();
    let trace = TraceInput::Timestamped {
        observations,
        progress: progress(2),
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: Default::default(),
        }),
    };
    let request = PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name: "T",
        trace: &trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: Some(PackageAuthentication::temporal(&authentication)),
    };
    let batch = run_package_temporal_with_cancel(&request, &cancel);
    let from_session = outcome.records[0].report();
    assert_eq!(
        qsl_2750_report_fields(from_session),
        qsl_2750_report_fields(&batch)
    );
    assert!(batch.ledger.is_some());
    let TraceInput::Timestamped {
        observations: prior_observations,
        progress: prior_assertion,
        window,
    } = &trace
    else {
        panic!("the timestamped trace");
    };
    let mut observations = prior_observations.clone();
    observations.push(TimestampedObservation {
        document: spine::sample_position(&text(0)),
        stamp: 7,
        order_key: None,
    });
    observations.push(TimestampedObservation {
        document: spine::sample_position(&text(0)),
        stamp: 6,
        order_key: None,
    });
    let assertion = progress(7);
    let latest = TraceInput::Timestamped {
        observations,
        progress: assertion,
        window: window.clone(),
    };
    // FR-502 requires equality for the same request sequence, retaining
    // facts from the earlier G5 request that already listed stamp 7.
    let prior_partial_ledger = prior_partial_ledger.expect("the actual prior G5 ledger");
    let latest_batch = run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        trace: &latest,
        ledger: Some(&prior_partial_ledger),
        ..request
    });
    assert_eq!(outcome.ledger, latest_batch.ledger);
    let ledger = outcome.ledger.expect("the session's latest ledger");
    let (_, entry) = ledger
        .entries()
        .next()
        .expect("the clause's ledger binding");
    assert_eq!(
        entry.covered().count(),
        5,
        "all historical facts remain across five observations: the position re-delivered at stamp 6 is the identity covered at stamp 7, held once (FR-502: membership uses the identity only)"
    );
}

/// FR-643 Order (TC-1667): a progress assertion that regresses the retained
/// watermark is refused and the session keeps its state.
#[test]
#[trace("TC-1667", "FR-643-AC-5")]
fn a_regressing_progress_assertion_is_refused() {
    let world = world();
    let mut session = world
        .open(
            &["T"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let cancel = Cancel::new();
    let first = text(0);
    session.step(stamped(&first, 3), &cancel).expect("steps");
    session
        .assert_progress(progress(3), &cancel)
        .expect("progress");
    let refused = session
        .assert_progress(progress(1), &cancel)
        .expect_err("the watermark regresses");
    assert!(matches!(refusal(refused), MonitorRefusal::Contradiction(_)));
    let next = text(1);
    session
        .step(stamped(&next, 4), &cancel)
        .expect("still steps");
}

/// FR-643-AC-2 (TC-1666): a progressed trace is monitored with progress
/// asserted after each observation.
#[test]
#[trace("TC-1666", "FR-643-AC-2")]
fn a_progressed_trace_is_monitored() {
    let world = world();
    let mut session = world
        .open(
            &["E"],
            MonitorTraceKind::Progressed,
            Some(events_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let cancel = Cancel::new();
    let mut verdicts = Vec::new();
    for (index, level) in [0, 1, 2].into_iter().enumerate() {
        let observed = text(level);
        session.step(sample(&observed), &cancel).expect("steps");
        let step = session
            .assert_progress(progress(u64::try_from(index).expect("index")), &cancel)
            .expect("progress");
        verdicts.push(step.statuses[0].1.record().verdict);
    }
    assert_eq!(
        verdicts.last(),
        Some(&MonitorVerdict::Tested),
        "{verdicts:?}"
    );
}

/// An incomplete progress assertion leaves later sample ticks readable.
#[test]
#[trace("FR-643-AC-20", "FR-504-AC-7")]
fn fixed_sample_reads_observations_after_incomplete_progress() {
    let world = world();
    let cancel = Cancel::new();
    let open = || MonitorOpen {
        clauses: clauses(&["Sampled"]),
        kind: MonitorTraceKind::Progressed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(samples_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let batch = |assertion| {
        batch_over(&world, "Sampled", &TraceInput::Progressed {
            trace: [0, 9].map(|level| spine::sample_position(&text(level))).to_vec(),
            progress: assertion,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: samples_binding(),
        })
    };
    let limits = limits(DEFAULT_RETAINED_POSITIONS);
    for completeness in [ProgressCompleteness::Incomplete, ProgressCompleteness::Complete { through: 0 }] {
        let mut session = MonitorSession::open(world.unit.package(), open(), &limits, &cancel)
            .expect("opens");
        session.step(sample(&text(0)), &cancel).expect("first sample");
        let retained = ProgressAssertion { completeness, ..progress(0) };
        session.assert_progress(retained, &cancel).expect("progress");
        let before = session.checkpoint().expect("checkpoints progress");
        let latest = session.step(sample(&text(9)), &cancel).expect("later sample");
        let status = &latest.statuses[0].1;
        assert!(status.is_settled(), "{:?}", status.record().report().disposition);
        let reading = status.settlement().and_then(|settlement| settlement.reading.as_ref())
            .expect("the sample establishes a reading");
        assert_eq!(reading.horizon, MonitorStamp::Tick(1));
        let after = session.checkpoint().expect("checkpoints the verdict");
        let decode = |state: &MonitorState| -> serde_json::Value {
            serde_json::from_slice(state.as_bytes()).expect("valid checkpoint JSON")
        };
        for member in ["assertion", "ledger"] {
            assert_eq!(decode(&before)[member], decode(&after)[member]);
        }
        let resumed = MonitorSession::resume(world.unit.package(), &after, open(), &limits, &cancel)
            .expect("resumes");
        let finished = session.finish(&cancel).expect("finishes");
        let again = resumed.finish(&cancel).expect("finishes after resume");
        assert_eq!(finished.settlements, again.settlements);
        assert_eq!(published_members(finished.records[0].report()), published_members(again.records[0].report()));
        assert!(matches!(batch(retained).disposition, spine::ClauseDisposition::Admit(_)));
        let expected = batch(ProgressAssertion {
            watermark: 1,
            completeness: ProgressCompleteness::Incomplete,
            ..retained
        });
        assert!(matches!(expected.disposition, spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Holds)));
        assert!(matches!(finished.records[0].report().disposition, spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Holds)));
    }
}

#[test]
#[trace("FR-194-AC-2", "FR-820-AC-1", "FR-820-AC-3")]
fn progressed_aggregate_letters_match_batch_and_resume_for_every_kind() {
    let atoms = [
        "count over past[0,2] = 3",
        "sum of r.level over past[0,2] = 7",
        "min of r.level over past[0,2] = 1",
        "max of r.level over past[0,2] = 4",
        "fraction holds(r.level > 1) over past[0,2] = 2/3",
        "quantile 0.5 of r.level over past[0,2] = 2",
        "quantile 0.95 of r.level over past[0,2] <= 2",
    ];
    let cancel = Cancel::new();
    let levels = [1, 4, 2];
    for (kind, atom) in atoms.iter().enumerate() {
        let source = format!("{UNIT}\ntemporal Aggregate using e over (r: Reading) clock \"events\" on origin {{ always[2,2] ({atom}) }}\n");
        let world = world_source(&source);
        let open = clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(events_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let mut state = open_clause_state(
            world.unit.package(),
            clause_node(&world, "Aggregate"),
            &open,
        )
        .unwrap();
        for (index, level) in levels.iter().enumerate() {
            state
                .advance(
                    admitted(&world, "Aggregate", &text(*level), index as u64),
                    &cancel,
                )
                .unwrap();
            let assertion = ProgressAssertion {
                completeness: ProgressCompleteness::Incomplete,
                ..progress(index as u64)
            };
            let advance = state.assert_progress(&assertion, &cancel).unwrap();
            let batch = batch_over(
                &world,
                "Aggregate",
                &progressed_under(&levels[..=index], assertion),
            );
            assert_eq!(
                members(&advance.report),
                members(&batch),
                "{atom} at {index}"
            );
            if index == 1 {
                let bytes = state.to_bytes().unwrap();
                state = ClauseState::from_bytes(
                    world.unit.package(),
                    clause_node(&world, "Aggregate"),
                    &open,
                    &bytes,
                    &cancel,
                )
                .unwrap();
            }
        }
        let finite = world.batch_report("Aggregate", &levels);
        assert_eq!(state.report().category(), finite.category(), "{atom}");
        assert_eq!(
            state.report().category(),
            if kind == atoms.len() - 1 {
                filament_semantic_value::catalog::Category::Violation
            } else {
                filament_semantic_value::catalog::Category::Success
            },
            "{atom}"
        );
    }
}

#[test]
#[trace("FR-194-AC-2", "FR-820-AC-2", "FR-643-AC-8", "FR-504-AC-2")]
fn a_progressed_aggregate_session_holds_only_its_position_window() {
    let source = UNIT.replace(
        "always[0,9] (count where holds(r.level = 2)",
        "always[0,99] (count where holds(r.level = 2)",
    );
    let world = world_source(&source);
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &["Recent"],
            MonitorTraceKind::Progressed,
            Some(events_binding()),
            4,
        )
        .unwrap();
    let levels: Vec<i64> = (0..60).map(|index| index % 9).collect();
    for (index, level) in levels.iter().enumerate() {
        session.step(sample(&text(*level)), &cancel).unwrap();
        let step = session
            .assert_progress(progress(index as u64), &cancel)
            .unwrap();
        assert!(
            !step.statuses[0].1.is_settled(),
            "position {index}: {:?}",
            step.statuses[0].1.record()
        );
    }
    let outcome = session.finish(&cancel).unwrap();
    let batch = batch_over(&world, "Recent", &progressed_levels(&levels, 59));
    assert_eq!(
        format!("{:?}", outcome.records[0].report().disposition),
        format!("{:?}", batch.disposition)
    );
    assert!(
        matches!(
            batch.disposition,
            spine::ClauseDisposition::Temporal(spine::TemporalVerdict::PendingNextEvent { at: 0 })
        ),
        "{:?}",
        batch.disposition
    );
}

#[test]
#[trace("FR-194-AC-3", "FR-820-AC-1", "FR-820-AC-3")]
fn batch_and_carried_aggregates_preserve_the_callers_window_limit() {
    use fsl_analyze::monitor::{monitor, MonitorRequest, MonitorTrace};
    let source = format!("{UNIT}\ntemporal Limited using e over (r: Reading) clock \"events\" on origin {{ always[2,2] (count over past[0,2] <= 3) }}\ntemporal LimitedStamped using w over (r: Reading) clock \"plant-ms\" on origin {{ always[2,2] (count over past[0 ms,2 ms] <= 3) }}\n");
    let world = world_source(&source);
    let cancel = Cancel::new();
    let levels = [1, 4, 2];
    for (name, kind, binding) in [
        ("Limited", ClauseTraceKind::Progressed, events_binding()),
        (
            "LimitedStamped",
            ClauseTraceKind::Timestamped,
            stamped_binding(),
        ),
    ] {
        let mut open = clause_open(
            &world,
            kind,
            Some(binding),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        open.limits.max_window_values = 2;
        let mut state =
            open_clause_state(world.unit.package(), clause_node(&world, name), &open).unwrap();
        for (index, level) in levels.iter().enumerate() {
            state
                .advance(admitted(&world, name, &text(*level), index as u64), &cancel)
                .unwrap();
            state
                .assert_progress(&progress(index as u64), &cancel)
                .unwrap();
            // Index 2 reaches the window limit, so the last read-back is of
            // the ended state.
            if index >= 1 {
                state = ClauseState::from_bytes(
                    world.unit.package(),
                    clause_node(&world, name),
                    &open,
                    &state.to_bytes().unwrap(),
                    &cancel,
                )
                .unwrap();
            }
        }
        let trace = if kind == ClauseTraceKind::Progressed {
            progressed_levels(&levels, 2)
        } else {
            stamped_levels(&levels, progress(2))
        };
        let mut budget = limits(100);
        budget.clause.max_window_values = 2;
        let outcome = crate::monitor(
            world.unit.package(),
            &MonitorRequest {
                clauses: clauses(&[name]),
                trace: MonitorTrace::Typed(&trace),
                snapshots: &DocumentProvision::new(),
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &budget,
            &cancel,
        )
        .unwrap()
        .into_value();
        let carried = state.report();
        for report in [carried.as_ref(), outcome.records[0].report()] {
            assert!(
                matches!(
                    report.disposition,
                    spine::ClauseDisposition::Temporal(
                        spine::TemporalVerdict::WindowLimitReached {
                            limit: "max_window_values",
                            value: 2,
                            setting: "monitor.max_window_values"
                        }
                    )
                ),
                "{name}: {:?}",
                report.disposition
            );
            let fixture = FixtureContext::new();
            let wire = fsl_foundation::identity_text::WireLimits::new(
                fixture.bounds(),
                fixture.storage(),
            );
            let mut output = fsl_foundation::budget::OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                },
            );
            let bytes = spine::write_clause_run_result_for_with_admission(
                report,
                None,
                None,
                &mut output,
                &wire,
            )
            .unwrap();
            let spine::NativeRunResult::Clause(decoded) =
                spine::read_native_run_result(bytes.as_ref()).unwrap()
            else {
                panic!("a clause window-limit result")
            };
            assert_eq!(decoded.category(), "incomplete");
        }
        budget.clause.max_window_values = 3;
        let outcome = crate::monitor(
            world.unit.package(),
            &MonitorRequest {
                clauses: clauses(&[name]),
                trace: MonitorTrace::Typed(&trace),
                snapshots: &DocumentProvision::new(),
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &budget,
            &cancel,
        )
        .unwrap()
        .into_value();
        assert_eq!(outcome.records[0].verdict, MonitorVerdict::Tested, "{name}");
    }
}

#[test]
#[trace("FR-194-AC-2", "FR-820-AC-1", "FR-820-AC-3", "FR-860-AC-6")]
fn progressed_aggregate_captures_keep_their_values_across_a_checkpoint() {
    for (threshold, expected) in [
        (2, filament_semantic_value::catalog::Category::Success),
        (1, filament_semantic_value::catalog::Category::Violation),
    ] {
        let source = format!("{UNIT}\ntemporal Captured using e over (r: Reading) clock \"events\" on origin {{ capture start: Int[0,9] = r.level; always[2,2] (count where holds(r.level > start) over past[0,2] min_count 0 = {threshold}) }}\n");
        let world = world_source(&source);
        let cancel = Cancel::new();
        let open = clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(events_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let mut state =
            open_clause_state(world.unit.package(), clause_node(&world, "Captured"), &open)
                .unwrap();
        let levels = [1, 4, 2];
        for (index, level) in levels.iter().enumerate() {
            state
                .advance(
                    admitted(&world, "Captured", &text(*level), index as u64),
                    &cancel,
                )
                .unwrap();
            let advance = state
                .assert_progress(&progress(index as u64), &cancel)
                .unwrap();
            assert_eq!(
                members(&advance.report),
                members(&batch_over(
                    &world,
                    "Captured",
                    &progressed_levels(&levels[..=index], index as u64)
                ))
            );
            assert_eq!(
                state.retained(),
                index as u64 + 1,
                "capture-dependent letters stay held"
            );
            if index == 1 {
                state = ClauseState::from_bytes(
                    world.unit.package(),
                    clause_node(&world, "Captured"),
                    &open,
                    &state.to_bytes().unwrap(),
                    &cancel,
                )
                .unwrap();
            }
        }
        assert_eq!(state.report().category(), expected);
    }
}

/// FR-643-AC-4 (TC-1667): a checkpoint after step 2, resumed, gives the
/// reports of the uninterrupted session; another clause list refuses.
#[test]
#[trace("TC-1667", "FR-643-AC-4")]
fn a_resumed_checkpoint_continues_as_the_original_does() {
    let world = world();
    let names = ["Reaches", "Never"];
    let cancel = Cancel::new();
    let levels = [0, 1, 2, 1, 0];
    let mut whole = world
        .open(
            &names,
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let mut head = world
        .open(
            &names,
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    for level in &levels[..2] {
        let observed = text(*level);
        whole.step(sample(&observed), &cancel).expect("steps");
        head.step(sample(&observed), &cancel).expect("steps");
    }
    let state = head.checkpoint().expect("checkpoints");
    let request = |names: &[&str]| MonitorOpen {
        clauses: clauses(names),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &state,
        request(&names),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("resumes");
    for level in &levels[2..] {
        let observed = text(*level);
        let original = whole.step(sample(&observed), &cancel).expect("steps");
        let again = resumed.step(sample(&observed), &cancel).expect("steps");
        let verdicts = |step: &fsl_analyze::monitor_session::MonitorStep| {
            step.statuses
                .iter()
                .map(|(_, status)| {
                    let report = status.record().report();
                    (
                        status.record().verdict,
                        status.is_settled(),
                        format!("{:?}", report.disposition),
                        format!("{:?}", report.basis),
                        format!("{:?}", report.finite_window),
                        format!("{:?}", report.ledger),
                        status.settlement().cloned(),
                    )
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(verdicts(&original), verdicts(&again));
    }
    let other = MonitorSession::resume(
        world.unit.package(),
        &state,
        request(&["Never"]),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    );
    assert!(matches!(
        other.err().map(refusal),
        Some(MonitorRefusal::State { .. })
    ));
    let garbled = fsl_analyze::monitor_session::MonitorState::from_bytes(b"{}".to_vec());
    assert!(matches!(
        MonitorSession::resume(
            world.unit.package(),
            &garbled,
            request(&names),
            &limits(DEFAULT_RETAINED_POSITIONS),
            &cancel,
        )
        .err()
        .map(refusal),
        Some(MonitorRefusal::State { .. })
    ));
}

#[test]
#[trace("FR-643-AC-4")]
fn checkpoint_refuses_inconsistent_counts_and_unknown_clause_member() {
    let world = world();
    let cancel = Cancel::new();
    let limits = limits(DEFAULT_RETAINED_POSITIONS);
    let request = || MonitorOpen {
        clauses: clauses(&["Never"]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let state = session.checkpoint().unwrap();
    let good: serde_json::Value = serde_json::from_slice(state.as_bytes()).unwrap();
    let refuses = |document: serde_json::Value| {
        let state = MonitorState::from_bytes(serde_json::to_vec(&document).unwrap());
        assert!(matches!(
            MonitorSession::resume(world.unit.package(), &state, request(), &limits, &cancel)
                .err().map(refusal),
            Some(MonitorRefusal::State { .. })
        ), "{document}");
    };
    let mut calls = good.clone();
    calls["calls"] = serde_json::json!(u64::MAX);
    refuses(calls);
    let mut member = good.clone();
    member["clauses"][0]["ignored"] = serde_json::json!(true);
    refuses(member);
    let mut counts = good;
    counts["clauses"][0]["counts"]["breaches"] = serde_json::json!(1);
    refuses(counts);
}

/// FR-643-AC-4 (TC-1667): a clause whose window bound is `u64::MAX` still
/// checkpoints, and its resumed session gives the uninterrupted reports.
#[test]
#[trace("TC-1667", "FR-643-AC-4")]
fn a_checkpoint_holding_a_u64_max_window_bound_resumes() {
    let source = format!(
        "{UNIT}    temporal Huge using i over (r: Reading) clock \"steps\" on origin \
         {{ eventually[0,18446744073709551615] holds(r.level = 2) }}\n"
    );
    let world = world_source(&source);
    let names = ["Huge"];
    let cancel = Cancel::new();
    let open = || {
        world
            .open(
                &names,
                MonitorTraceKind::Finite,
                None,
                DEFAULT_RETAINED_POSITIONS,
            )
            .expect("opens")
    };
    let (mut whole, mut head) = (open(), open());
    for level in [0, 1] {
        let observed = text(level);
        whole.step(sample(&observed), &cancel).expect("steps");
        head.step(sample(&observed), &cancel).expect("steps");
    }
    let state = head.checkpoint().expect("a u64::MAX bound checkpoints");
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &state,
        MonitorOpen {
            clauses: clauses(&names),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("resumes");
    let observed = text(2);
    let original = whole.step(sample(&observed), &cancel).expect("steps");
    let again = resumed.step(sample(&observed), &cancel).expect("steps");
    let verdicts = |step: &fsl_analyze::monitor_session::MonitorStep| {
        step.statuses
            .iter()
            .map(|(_, status)| (status.record().verdict, status.is_settled()))
            .collect::<Vec<_>>()
    };
    assert_eq!(verdicts(&original), verdicts(&again));
}

/// FR-645-AC-3 (TC-1671): a kind the clause's profile does not read refuses at
/// open, before any observation, with `trace-kind-mismatch`.
#[test]
#[trace("TC-1671", "FR-645-AC-3")]
fn a_kind_the_profile_does_not_read_refuses_at_open() {
    let world = world();
    let refused = world
        .open(
            &["T"],
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .err()
        .map(refusal);
    let Some(refused) = refused else {
        panic!("the open should refuse");
    };
    assert!(matches!(refused, MonitorRefusal::ClauseRefused { .. }));
    let document = serde_json::from_slice::<serde_json::Value>(
        &fsl_command::outcome_format::outcome_document_bytes(&refused.document())
            .expect("a document"),
    )
    .expect("a document is JSON");
    assert!(
        document["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| message.contains("reason=trace-kind-mismatch")),
        "{document}"
    );
}

fn category(
    step: &fsl_analyze::monitor_session::MonitorStep,
    index: usize,
) -> filament_semantic_value::catalog::Category {
    step.statuses[index].1.record().category
}

/// FR-643-AC-6 (TC-2321): `Never` settles `violation` at step 3 and then
/// reports `B(3)`. `Reaches` reports `B(k)` while pending and settles
/// `success` at step 3, its good prefix (FR-328-AC-7, FR-643's amended
/// infinite-trace rule), then reports `B(3)`.
#[test]
#[trace("TC-2321", "FR-643-AC-6")]
fn never_settles_at_the_bad_prefix_and_reaches_at_its_good_prefix() {
    let world = world();
    let names = ["Reaches", "Never"];
    let levels = [0, 1, 2, 1];
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &names,
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let mut at_three = None;
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        let step = session.step(sample(&observed), &cancel).expect("steps");
        assert_eq!(
            step.statuses[0].1.is_settled(),
            index >= 2,
            "Reaches at {index}"
        );
        assert_eq!(
            format!("{:?}", step.statuses[0].1.record().report().disposition),
            world.batch(&names, &levels[..=index.min(2)])[0]
        );
        let never = &step.statuses[1].1;
        assert_eq!(never.is_settled(), index >= 2, "Never at {index}");
        match index {
            2 => at_three = Some(format!("{:?}", never.record().report().disposition)),
            3 => {
                assert_eq!(
                    Some(format!("{:?}", never.record().report().disposition)),
                    at_three,
                    "the settled report is B(3)"
                );
                assert_ne!(
                    format!("{:?}", never.record().report().counterexample),
                    format!("{:?}", world.batch_report("Never", &levels).counterexample),
                    "B(4) lists four samples, the settled report three"
                );
                assert_eq!(
                    category(&step, 1),
                    filament_semantic_value::catalog::Category::Violation
                );
            }
            _ => {}
        }
    }
    let outcome = session.finish(&cancel).expect("ends");
    assert_eq!(
        format!("{:?}", outcome.records[0].report().disposition),
        world.batch(&["Reaches"], &levels[..3])[0]
    );
    assert_eq!(settled_before_end(&outcome), vec![true, true]);
}

/// FR-643-AC-7 (TC-2321): the event-position `E` stays `Pending` over levels
/// 0, 1 while the closed reading is `violation`; it settles at step 3 with
/// exactly `B(3)` (no open-scope `finite_window`, no ledger) and a
/// settlement naming the reading that decided it. A `finish` over 0, 1
/// settles it at the end.
#[test]
#[trace("TC-2321", "FR-643-AC-7", "FR-644-AC-7")]
fn a_closed_trace_clause_settles_on_b_s_and_records_its_deciding_reading() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    for (levels, category_at_three, basis, position) in [
        (
            [0, 1, 2],
            Category::Success,
            fsl_replay::SettlementBasis::DecisiveWitness,
            2,
        ),
        (
            [0, 1, 1],
            Category::Violation,
            fsl_replay::SettlementBasis::DecisiveCounterexample,
            0,
        ),
    ] {
        let mut session = world
            .open(
                &["E"],
                MonitorTraceKind::Finite,
                None,
                DEFAULT_RETAINED_POSITIONS,
            )
            .expect("opens");
        for (index, level) in levels.iter().enumerate() {
            let observed = text(*level);
            let step = session.step(sample(&observed), &cancel).expect("steps");
            let status = &step.statuses[0].1;
            assert_eq!(
                step.changed,
                vec!["E".to_owned()],
                "each public B(k) prefix or settlement changes"
            );
            if index < 2 {
                let bytes =
                    fsl_replay::write_clause_run_result(step.statuses[0].1.record().report())
                        .expect("public B(k) disposition");
                let public: serde_json::Value =
                    serde_json::from_slice(&bytes).expect("clause result JSON");
                assert_eq!(
                    public["disposition"]["temporal"]["counterexample"]["prefix"]
                        .as_array()
                        .map(Vec::len),
                    Some(index + 1)
                );
            }
            if index < 2 {
                assert!(!status.is_settled(), "pending at step {}", index + 1);
                assert_eq!(
                    status.record().category,
                    Category::Violation,
                    "closed reading"
                );
            } else {
                assert!(status.is_settled(), "{levels:?} step 3");
                assert_eq!(status.record().category, category_at_three);
                let report = status.record().report();
                let batch = world.batch_report("E", &levels);
                assert_eq!(
                    format!("{:?}", report.disposition),
                    format!("{:?}", batch.disposition),
                    "the settled report is B(3)"
                );
                assert_eq!(report.basis, batch.basis);
                assert_eq!(report.basis, fsl_replay::SettlementBasis::ClosedScope);
                assert!(report.finite_window.is_none(), "no open-scope window");
                assert!(report.ledger.is_none(), "no ledger on a Finite trace");
                assert_eq!(
                    status.settlement(),
                    Some(&fsl_analyze::monitor::MonitorSettlement {
                        step: 3,
                        trigger: fsl_analyze::monitor::SettleTrigger::Decided,
                        reading: Some(fsl_analyze::monitor::DecidingReading {
                            basis,
                            horizon: MonitorStamp::Tick(2),
                            position: Some(position),
                            through: None,
                        }),
                    })
                );
            }
        }
    }
    let mut session = world
        .open(
            &["E"],
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    for level in [0, 1] {
        session.step(sample(&text(level)), &cancel).expect("steps");
    }
    let outcome = session.finish(&cancel).expect("ends");
    assert_eq!(
        outcome.settlements,
        vec![fsl_analyze::monitor::MonitorSettlement {
            step: 2,
            trigger: fsl_analyze::monitor::SettleTrigger::Finish,
            reading: None,
        }]
    );
    assert_eq!(
        format!("{:?}", outcome.records[0].report().disposition),
        format!("{:?}", world.batch_report("E", &[0, 1]).disposition)
    );
    assert!(outcome.ledger.is_none());
}

/// FR-283-AC-17 (TC-2323), FR-820: a `Finite` session over an event-position
/// clause needs no binding or clock selection; with empty
/// `temporal_selections` it opens and reports what the batch `Finite` run
/// reports at every prefix.
#[test]
#[trace("TC-2323", "FR-283-AC-17")]
fn a_finite_session_needs_no_selection_for_a_closed_trace_clause() {
    let world = world();
    let cancel = Cancel::new();
    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["E"]),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &[],
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens without a selection");
    let levels = [0, 1, 2];
    for (index, level) in levels.iter().enumerate() {
        let step = session.step(sample(&text(*level)), &cancel).expect("steps");
        assert_eq!(
            format!("{:?}", step.statuses[0].1.record().report().disposition),
            world.batch(&["E"], &levels[..=index])[0],
            "prefix {index}"
        );
    }
    let outcome = session.finish(&cancel).expect("ends");
    assert_eq!(
        format!("{:?}", outcome.records[0].report().disposition),
        world.batch(&["E"], &levels)[0]
    );
}

/// FR-643 Order: an opening ledger that holds watermark 5 refuses an
/// observation stamped 3, and an assertion that regresses it, even when the
/// run is skipped.
#[test]
#[trace("TC-1667", "FR-643-AC-5")]
fn the_opening_ledger_orders_stamps_and_assertions() {
    let world = world();
    let cancel = Cancel::new();
    let open = |ledger| {
        MonitorSession::open(
            world.unit.package(),
            MonitorOpen {
                clauses: clauses(&["T"]),
                kind: MonitorTraceKind::Timestamped,
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding: Some(stamped_binding()),
                cover: None,
                ledger,
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &limits(DEFAULT_RETAINED_POSITIONS),
            &cancel,
        )
        .expect("opens")
    };
    // A ledger holding watermark 5 comes from a session that asserted it.
    let mut earlier = open(None);
    earlier.step(stamped(&text(1), 5), &cancel).expect("steps");
    let held = earlier
        .assert_progress(progress(5), &cancel)
        .expect("asserts");
    let ledger = earlier
        .finish(&cancel)
        .expect("ends")
        .ledger
        .expect("a ledger");
    drop(held);
    let mut session = open(Some(ledger.clone()));
    let refused = session
        .step(stamped(&text(1), 3), &cancel)
        .expect_err("a stamp at or below the ledger's watermark");
    assert!(matches!(refusal(refused), MonitorRefusal::Contradiction(_)));
    let mut session = open(Some(ledger));
    session.step(stamped(&text(1), 10), &cancel).expect("steps");
    let refused = session
        .assert_progress(progress(2), &cancel)
        .expect_err("a regressing assertion");
    assert!(matches!(refusal(refused), MonitorRefusal::Contradiction(_)));
}

/// FR-643 Checkpoint: after a step at a stamp above the watermark the clause
/// keeps its earlier pending-window report, and a resumed session reports the
/// same.
#[test]
#[trace("TC-1667", "FR-643-AC-4")]
fn a_resumed_timestamped_session_keeps_the_pending_window_report() {
    use fsl_replay::spine::{ClauseDisposition, TemporalVerdict};
    let world = world();
    let cancel = Cancel::new();
    let request = || MonitorOpen {
        clauses: clauses(&["T"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut original = MonitorSession::open(
        world.unit.package(),
        request(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens");
    original.step(stamped(&text(0), 0), &cancel).expect("step");
    original
        .assert_progress(progress(2), &cancel)
        .expect("asserts");
    let step = original.step(stamped(&text(0), 3), &cancel).expect("step");
    let expected = |step: &fsl_analyze::monitor_session::MonitorStep| {
        matches!(
            step.statuses[0].1.record().report().disposition,
            ClauseDisposition::Temporal(TemporalVerdict::PendingWindow { at: 0, deadline: 5 })
        )
    };
    assert!(expected(&step), "the original keeps PendingWindow");
    let state = original.checkpoint().expect("checkpoints");
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &state,
        request(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("resumes");
    let after = resumed.step(stamped(&text(0), 4), &cancel).expect("step");
    let reference = original.step(stamped(&text(0), 4), &cancel).expect("step");
    assert_eq!(
        format!("{:?}", after.statuses[0].1.record().report().disposition),
        format!(
            "{:?}",
            reference.statuses[0].1.record().report().disposition
        )
    );
    let held = MonitorSession::resume(
        world.unit.package(),
        &state,
        request(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("resumes")
    .finish(&cancel)
    .expect("ends");
    assert!(matches!(
        held.records[0].report().disposition,
        ClauseDisposition::Temporal(TemporalVerdict::PendingWindow { at: 0, deadline: 5 })
    ));
}

/// FR-643-AC-11 (TC-2324): the identity window slides, and a settled
/// clause keeps its deciding report.
#[test]
#[trace("TC-2324", "FR-643-AC-11")]
fn retained_identities_slide_past_a_pending_clause() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["Never", "Below"]),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &MonitorLimits {
            retained_identities: 3,
            ..limits(DEFAULT_RETAINED_POSITIONS)
        },
        &cancel,
    )
    .expect("opens");
    let mut steps = Vec::new();
    for level in [0, 0, 2, 0, 1] {
        let observed = text(level);
        steps.push(session.step(sample(&observed), &cancel).expect("steps"));
    }
    let at_four = &steps[3];
    let step = &steps[4];
    assert_eq!(category(step, 0), Category::Violation);
    assert_eq!(category(step, 1), Category::Pending);
    assert!(step.statuses[0].1.is_settled());
    assert!(!step.statuses[1].1.is_settled());
    // `Never` keeps B(3), whose counterexample lists three positions.
    let never = step.statuses[0].1.record().report();
    assert_eq!(
        format!("{:?}", never.disposition),
        format!("{:?}", world.batch_report("Never", &[0, 0, 2]).disposition)
    );
    assert_eq!(
        never
            .counterexample
            .as_ref()
            .map(|c| super::monitor::observed_counterexample(c).prefix.len()),
        world
            .batch_report("Never", &[0, 0, 2])
            .counterexample
            .as_ref()
            .map(|c| super::monitor::observed_counterexample(c).prefix.len())
    );
    // The pending clause reads both observations after the window fills.
    let below = at_four.statuses[1].1.record().report();
    assert_eq!(below.category(), Category::Pending);
    assert_eq!(
        format!("{:?}", below.disposition),
        format!("{:?}", step.statuses[1].1.record().report().disposition)
    );
    assert!(!steps[4].changed.iter().any(|name| name == "Below"));
}

/// FR-643-AC-5 (TC-1667): with `retained_positions` 2 over levels 0, 1, 0 the
/// event-position `Recent` reports `incomplete` while `Reaches` and `Never`
/// stay `Pending`. It waits on FR-820's value pruning.
#[test]
#[trace("TC-1667", "FR-643-AC-5")]
fn recent_reports_incomplete_at_the_retained_positions_limit() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &["Recent", "Reaches", "Never"],
            MonitorTraceKind::Finite,
            None,
            2,
        )
        .expect("opens");
    let mut last = None;
    for level in [0, 1, 0] {
        let observed = text(level);
        last = Some(session.step(sample(&observed), &cancel).expect("steps"));
    }
    let step = last.expect("a step");
    assert_eq!(category(&step, 0), Category::Incomplete);
    assert_eq!(
        step.statuses[0].1.settlement(),
        Some(&fsl_analyze::monitor::MonitorSettlement {
            step: 3,
            trigger: fsl_analyze::monitor::SettleTrigger::Limit,
            reading: None,
        })
    );
    assert_eq!(category(&step, 1), Category::Pending);
    assert_eq!(category(&step, 2), Category::Pending);
    let counts = session.0.counts();
    assert_eq!(counts.checked, 3);
    assert_eq!(counts.violations(), 0);
    assert!(!counts.clauses[0].breaches_complete);
    assert!(counts.clauses[1..].iter().all(|counts| counts.breaches_complete));
}

#[test]
#[trace("FR-643-AC-28")]
fn checkpoint_preserves_the_original_retained_position_limit() {
    use filament_semantic_value::catalog::Category;
    use serde_json::{json, Value};

    let world = world_source(&format!(
        "{UNIT}\n\
         temporal CapturedLate using e over (r: Reading) clock \"events\"\n\
         on each (q: Reading) when (q.level = 7) {{\n\
             capture saved: Int[0,9] = q.level;\n\
             eventually[1,9] holds(r.level = saved)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let names = ["Recent", "CapturedLate"];
    let request = || MonitorOpen {
        clauses: clauses(&names),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = world
        .open(&names, MonitorTraceKind::Finite, None, 2)
        .unwrap();
    for level in [0, 1] {
        session.step(sample(&text(level)), &cancel).unwrap();
    }
    let original = session.step(sample(&text(0)), &cancel).unwrap();
    let settlement = original.statuses[0].1.settlement().expect("Recent settled");
    assert_eq!(settlement.step, 3);
    assert_eq!(
        settlement.trigger,
        fsl_analyze::monitor::SettleTrigger::Limit
    );
    assert!(original.statuses[1].1.settlement().is_none());
    let saved = session.checkpoint().unwrap();
    let checkpoint: Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    assert_eq!(checkpoint["format"], "filament.monitor-state/5");
    let limit = json!({"limit":"node count", "setting":"monitor.retained_positions", "value":2});
    assert_eq!(checkpoint["clauses"][0]["incomplete"], limit);

    for cap in [2, 32] {
        let mut resumed = MonitorSession::resume(
            world.unit.package(),
            &saved,
            request(),
            &limits(cap),
            &cancel,
        )
        .expect("the checkpoint resumes");
        for level in [7, 0, 0] {
            resumed.step(sample(&text(level)), &cancel).unwrap();
        }
        let step = resumed.step(sample(&text(0)), &cancel).unwrap();
        assert_eq!(resumed.observations_seen(), 7);
        assert_eq!(step.statuses[0].1.settlement(), Some(settlement));
        assert_eq!(category(&step, 0), Category::Incomplete);
        if cap == 2 {
            assert_eq!(category(&step, 1), Category::Incomplete);
            let settled = step.statuses[1]
                .1
                .settlement()
                .expect("CapturedLate settled");
            assert_eq!(settled.trigger, fsl_analyze::monitor::SettleTrigger::Limit);
            let spine::ClauseDisposition::Temporal(spine::TemporalVerdict::ProgressLimitReached(
                limit,
            )) = &step.statuses[1].1.record().report().disposition
            else {
                panic!("CapturedLate reaches the old retained-position cap");
            };
            assert_eq!(
                (limit.setting, limit.value),
                ("monitor.retained_positions", 2)
            );
        } else {
            assert_ne!(category(&step, 1), Category::Incomplete);
            assert!(step.statuses[1].1.settlement().is_none());
        }
        assert!(!resumed.0.counts().clauses[0].breaches_complete);
        let finished = resumed.finish(&cancel).unwrap();
        assert_eq!(&finished.settlements[0], settlement);
        let spine::ClauseDisposition::Temporal(spine::TemporalVerdict::ProgressLimitReached(
            reached,
        )) = &finished.records[0].report().disposition
        else {
            panic!("the original local limit report is retained");
        };
        assert_eq!(
            (reached.limit, reached.setting, reached.value),
            ("node count", "monitor.retained_positions", 2)
        );
    }

    let refuses = |checkpoint: Value| {
        let state = MonitorState::from_bytes(serde_json::to_vec(&checkpoint).unwrap());
        let Err(error) = MonitorSession::resume(
            world.unit.package(),
            &state,
            request(),
            &limits(32),
            &cancel,
        ) else {
            panic!("a checkpoint without its valid retained-position cap was admitted");
        };
        let MonitorRefusal::State { failure } = refusal(error) else {
            panic!("a checkpoint mismatch is reported");
        };
        let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = *failure else {
            panic!("the checkpoint is refused at admission");
        };
        assert_eq!(record.fields["reason"], "monitor-state-mismatch");
    };
    let mut legacy = checkpoint.clone();
    legacy["format"] = json!("filament.monitor-state/4");
    legacy["clauses"][0]["incomplete"] = Value::Null;
    refuses(legacy);
    for invalid in [
        Value::Null,
        json!({"limit":"node count", "setting":"progress.covered_positions", "value":2}),
        json!({"limit":"node count", "setting":"monitor.retained_positions"}),
        json!({"limit":"node count", "setting":"monitor.retained_positions", "value":"2"}),
        json!({"limit":"node count", "setting":"monitor.retained_positions", "value":2, "extra":true}),
    ] {
        let mut damaged = checkpoint.clone();
        damaged["clauses"][0]["incomplete"] = invalid;
        refuses(damaged);
    }
    for counts in [
        json!({"breaches":0, "breaches_complete":true}),
        json!({"breaches":1, "breaches_complete":false}),
    ] {
        let mut damaged = checkpoint.clone();
        damaged["clauses"][0]["counts"] = counts;
        refuses(damaged);
    }
}

#[test]
#[trace("FR-643-AC-28")]
fn version_four_checkpoint_restores_pending_decided_and_stop_reports() {
    use filament_semantic_value::catalog::Category;
    use serde_json::{json, Value};

    let world = world();
    let names = ["Below", "Never", "Recent"];
    let cancel = Cancel::new();
    let mut session = world
        .open(&names, MonitorTraceKind::Finite, None, 4)
        .unwrap();
    session.step(sample(&text(0)), &cancel).unwrap();
    let step = session.step(sample(&text(2)), &cancel).unwrap();
    assert_eq!(category(&step, 0), Category::Pending);
    assert_eq!(category(&step, 1), Category::Violation);
    let saved = session.checkpoint().unwrap();
    let mut checkpoint: Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    checkpoint["format"] = json!("filament.monitor-state/4");
    // The established /4 representation for a terminal evaluator stop.
    let setting = fsl_foundation::Setting::StorageSessionBytes.name();
    let cause = filament_exact::StopCause::StorageLimit.as_str();
    let unit = filament_exact::StopUnit::Bytes.as_str();
    checkpoint["clauses"][2] = json!({
        "state":null, "decided_state":null, "progress_state":null,
        "settled_step":2, "trigger":"limit", "reading":null, "limited":"stop",
        "incomplete":{"cause":cause, "setting":setting, "bound":64,
                      "needed":{"kind":"exact", "amount":65, "unit":unit}},
        "announced":true, "counts":{"breaches":0, "breaches_complete":false},
    });
    let legacy = MonitorState::from_bytes(serde_json::to_vec(&checkpoint).unwrap());
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &legacy,
        MonitorOpen {
            clauses: clauses(&names),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits(32),
        &cancel,
    )
    .expect("the recoverable /4 checkpoint resumes");
    let after = resumed.step(sample(&text(0)), &cancel).unwrap();
    assert_eq!(category(&after, 0), Category::Pending);
    assert_eq!(category(&after, 1), Category::Violation);
    assert_eq!(
        after.statuses[1].1.settlement(),
        step.statuses[1].1.settlement()
    );
    assert_eq!(category(&after, 2), Category::Incomplete);
    assert!(!resumed.0.counts().clauses[2].breaches_complete);

    let saved = resumed.checkpoint().unwrap();
    let current: Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    assert_eq!(current["format"], "filament.monitor-state/5");
    assert_eq!(current["clauses"][2], checkpoint["clauses"][2]);
}

/// FR-643-AC-5 (TC-1667): once progress with scope `closed` is retained, a
/// further observation is refused on `Closure` and the session is unchanged.
#[test]
#[trace("TC-1667", "FR-643-AC-5")]
fn an_observation_after_a_closed_scope_is_refused() {
    let world = world();
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &["T"],
            MonitorTraceKind::Timestamped,
            Some(stamped_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let first = text(1);
    session.step(stamped(&first, 0), &cancel).expect("steps");
    session
        .assert_progress(
            ProgressAssertion {
                scope: ProgressClosure::Closed,
                ..progress(10)
            },
            &cancel,
        )
        .expect("progress");
    let next = text(0);
    let MonitorRefusal::Contradiction(contradiction) = refusal(
        session
            .step(stamped(&next, 11), &cancel)
            .expect_err("the scope is closed"),
    ) else {
        panic!("a contradiction");
    };
    assert_eq!(
        contradiction.contradiction.dimension,
        ContradictedDimension::Closure
    );
}

/// FR-643-AC-4 (TC-1667): a finite-window clause settled under an earlier
/// progress assertion resumes, from a checkpoint taken after a later one, to
/// the same settled report and the same later reports.
#[test]
#[trace("TC-1667", "FR-643-AC-4")]
fn a_clause_settled_under_an_earlier_assertion_resumes_to_the_same_report() {
    let world = world();
    let cancel = Cancel::new();
    let open = || MonitorOpen {
        clauses: clauses(&["T"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut original = MonitorSession::open(
        world.unit.package(),
        open(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens");
    let first = text(1);
    original.step(stamped(&first, 0), &cancel).expect("steps");
    let settled = original
        .assert_progress(
            ProgressAssertion {
                scope: ProgressClosure::Closed,
                ..progress(5)
            },
            &cancel,
        )
        .expect("progress");
    assert!(
        settled.statuses[0].1.is_settled(),
        "settles under the closed scope"
    );
    let at_settle = format!(
        "{:?}",
        settled.statuses[0].1.record().report().finite_window
    );
    original
        .assert_progress(
            ProgressAssertion {
                scope: ProgressClosure::Closed,
                ..progress(8)
            },
            &cancel,
        )
        .expect("a later assertion");
    let state = original.checkpoint().expect("checkpoints");
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &state,
        open(),
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("resumes");
    for session in [&mut original, &mut resumed] {
        let step = session
            .assert_progress(
                ProgressAssertion {
                    scope: ProgressClosure::Closed,
                    ..progress(9)
                },
                &cancel,
            )
            .expect("a further assertion");
        let status = &step.statuses[0].1;
        assert!(status.is_settled());
        assert_eq!(
            format!("{:?}", status.record().report().finite_window),
            at_settle,
            "the settled report is the one of the deciding assertion"
        );
    }
    let kept = original.finish(&cancel).expect("ends");
    let again = resumed.finish(&cancel).expect("ends");
    assert_eq!(
        format!("{:?}", kept.records[0].report().disposition),
        format!("{:?}", again.records[0].report().disposition)
    );
}

/// FR-643-AC-8 (TC-2322): a `Progressed` session whose latest assertion has
/// scope `open` and execution `closed` finishes with `B(n)` under it for the
/// unsettled clause.
#[test]
#[trace("TC-2322", "FR-643-AC-8")]
fn a_progressed_finish_returns_the_batch_report_under_the_latest_assertion() {
    let world = world();
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &["E"],
            MonitorTraceKind::Progressed,
            Some(events_binding()),
            DEFAULT_RETAINED_POSITIONS,
        )
        .expect("opens");
    let levels = [0, 1];
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        session.step(sample(&observed), &cancel).expect("steps");
        session
            .assert_progress(progress(u64::try_from(index).expect("index")), &cancel)
            .expect("progress");
    }
    let latest = ProgressAssertion {
        execution: ProgressClosure::Closed,
        ..progress(1)
    };
    let step = session.assert_progress(latest, &cancel).expect("progress");
    assert!(!step.statuses[0].1.is_settled());
    let outcome = session.finish(&cancel).expect("ends");

    let authentication = spine::authenticate_emission(
        world.unit.package(),
        &world.selections,
        &world.packages,
        &SpineLimits::default(),
        &cancel,
    )
    .expect("emits");
    let trace = TraceInput::Progressed {
        trace: levels
            .iter()
            .map(|level| spine::sample_position(&text(*level)))
            .collect(),
        progress: latest,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: events_binding(),
    };
    let batch = run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name: "E",
        trace: &trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: Some(PackageAuthentication::temporal(&authentication)),
    });
    assert_eq!(
        format!("{:?}", outcome.records[0].report().disposition),
        format!("{:?}", batch.disposition)
    );
    assert_eq!(settled_before_end(&outcome), vec![false]);
}

/// For each clause, whether it settled before the end of the trace.
fn settled_before_end(outcome: &fsl_analyze::monitor::MonitorOutcome) -> Vec<bool> {
    outcome
        .settlements
        .iter()
        .map(|settlement| settlement.trigger != fsl_analyze::monitor::SettleTrigger::Finish)
        .collect()
}

/// FR-643-AC-1 (TC-1666) over snapshots: `Bounded` (event-position), `Reaches`
/// and `always holds(c.value <= 1)` fed `c.value` 0, 1, 2, 1, 0 one at a time
/// in a `Finite` session report `B(k)` while pending and `B(s)` once settled
/// (`Bounded` at step 2, the `always` clause at step 3, and `Reaches` at step 3,
/// its good prefix). Later violating snapshots emit their own positions.
#[test]
#[trace("TC-1666", "FR-643-AC-1", "FR-643-AC-21", "FSpec-FR-114-AC-6")]
fn snapshots_fed_one_at_a_time_equal_the_batch_with_settled_clauses_frozen() {
    use crate::counter::{document, mixed_package_with_clauses};
    use fsl_replay::spine::OverObject;
    let document = document(false);
    let (package, source) = mixed_package_with_clauses(
        &document,
        &[("Bounded", "", "eventually[0,1] holds(c.value = 2)")],
        &[
            ("Reaches", "", "eventually holds(c.value = 2)"),
            ("Small", "", "always holds(c.value <= 1)"),
        ],
    );
    let mut documents = ModelDocuments::new(document);
    let values = [0, 1, 2, 1, 0, 3, 2];
    let refs: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(index, value)| documents.start(&format!("s-{index}"), &[("c1", *value)]))
        .collect();
    let bytes: Vec<Vec<u8>> = refs
        .iter()
        .map(|reference| {
            documents
                .snapshot_bytes()
                .find(|(held, _)| held.identity == reference.identity)
                .map(|(_, bytes)| bytes.clone())
                .expect("a provisioned snapshot")
        })
        .collect();
    let names = ["Bounded", "Reaches", "Small"];
    let over = || OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            "ix://test/counter/counters".to_owned(),
        ),
        key: "c1".to_owned(),
    };
    let cancel = Cancel::new();
    let mut session = MonitorSession::open(
        &package,
        MonitorOpen {
            clauses: names
                .iter()
                .map(|name| MonitorClause {
                    name: (*name).to_owned(),
                    over: Some(over()),
                })
                .collect(),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &documents.packages,
            sources: std::slice::from_ref(&source),
            temporal_selections: &[],
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens");
    let batch = |name: &str, upto: usize| {
        let trace = TraceInput::Finite(refs[..upto].to_vec());
        let snapshots: DocumentProvision = documents
            .snapshot_bytes()
            .map(|(reference, bytes)| (reference.clone(), bytes.clone()))
            .collect();
        let over = over();
        run_package_temporal(&PackageTemporalRequest {
            bounds: Default::default(),
            package: &package,
            packages: &documents.packages,
            model_limits: ModelNormalizationLimits::default(),
            snapshots: &snapshots,
            observation_limits: ObservationLimits::default(),
            name,
            trace: &trace,
            over: Some(&over),
            ledger: None,
            sources: std::slice::from_ref(&source),
            authentication: None,
        })
    };
    let settles = [Some(2), Some(3), Some(3)];
    let mut breached = Vec::new();
    for (index, snapshot) in bytes.iter().enumerate() {
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Snapshot(snapshot),
                    stamp: None,
                    order_key: None,
                    missing: &[],
                },
                &cancel,
            )
            .expect("steps");
        for (name, status) in &step.statuses {
            if name == "Small" && step.changed.contains(name) {
                if let Some(settlement) = status.settlement() {
                    breached.push(settlement.reading.as_ref().unwrap().position.unwrap());
                }
            }
        }
        if index >= 5 {
            continue;
        }
        for (clause, name) in names.iter().enumerate() {
            let at = match settles[clause] {
                Some(settled) if settled <= index + 1 => settled,
                _ => index + 1,
            };
            let status = &step.statuses[clause].1;
            assert_eq!(
                status.is_settled(),
                settles[clause].is_some_and(|settled| settled <= index + 1),
                "{name} after step {}",
                index + 1
            );
            assert_eq!(
                format!("{:?}", status.record().report().disposition),
                format!("{:?}", batch(name, at).disposition),
                "{name} after step {}",
                index + 1
            );
        }
    }
    let outcome = session.finish(&cancel).expect("ends");
    assert_eq!(settled_before_end(&outcome), vec![true, true, true]);
    assert_eq!(breached, [2, 5, 6]);
    assert_eq!(
        members(outcome.records[2].report()),
        members(&batch("Small", 3))
    );
}

/// FR-283-AC-17 (TC-2323): a `Finite` session ignores the selection list
/// whatever it holds: a list that does not select `E`'s clock still opens and
/// reports what the batch `Finite` run reports.
#[test]
#[trace("TC-2323", "FR-283-AC-17")]
fn a_finite_session_ignores_a_non_matching_selection_list() {
    let world = world();
    let cancel = Cancel::new();
    let others = &world.selections[1..];
    assert!(others.len() < world.selections.len());
    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["E"]),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: others,
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens whatever the selections are");
    let levels = [0, 1, 2];
    for (index, level) in levels.iter().enumerate() {
        let step = session.step(sample(&text(*level)), &cancel).expect("steps");
        assert_eq!(
            format!("{:?}", step.statuses[0].1.record().report().disposition),
            world.batch(&["E"], &levels[..=index])[0],
            "prefix {index}"
        );
    }
}

// FR-820 (TC-2320, TC-2441): FR-643's sessions are built on the carried
// clause state, so its own properties are tested here, over the unit above.

use fsl_replay::spine::{AdmittedPosition, AdmittedValue, CarriedClauseLimits, ClauseTraceKind};
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_clause::spine::clause::{ClauseOpen, ClauseState as ClauseStateApi};

/// Keep the carried-state tests concise while each operation gets a fresh
/// fixture-owned execution context. This wrapper exists only in this test file.
struct ClauseState<'a>(ClauseStateApi<'a>);

impl<'a> ClauseState<'a> {
    fn open(
        package: &'a fsl_package::CheckedPackage,
        clause: &'a filament_checked::model::temporal::CheckedTemporalClauseNode,
        request: &ClauseOpen<'a>,
    ) -> Result<Self, spine::ClauseRefusal> {
        let cancel = Cancel::new();
        crate::with_eval_context(fsl_foundation::default_value_limits(), &cancel, |context| {
            ClauseStateApi::open(package, clause, request, context).map(Self)
        })
    }

    fn from_bytes(
        package: &'a fsl_package::CheckedPackage,
        clause: &'a filament_checked::model::temporal::CheckedTemporalClauseNode,
        request: &ClauseOpen<'a>,
        bytes: &[u8],
        cancel: &Cancel,
    ) -> Result<Self, spine::ClauseRefusal> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            ClauseStateApi::from_bytes(package, clause, request, bytes, context).map(Self)
        })
    }

    fn advance(
        &mut self,
        position: AdmittedPosition<'_>,
        cancel: &Cancel,
    ) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.advance(position, context)
        })
    }

    fn advance_timed(
        &mut self,
        position: AdmittedPosition<'_>,
        stamp: fsl_package::number::ExactRational,
        cancel: &Cancel,
    ) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.advance_timed(position, stamp, context)
        })
    }

    fn assert_progress(
        &mut self,
        progress: &ProgressAssertion,
        cancel: &Cancel,
    ) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.assert_progress(progress, context)
        })
    }

    fn assert_through(
        &mut self,
        through: fsl_package::number::ExactRational,
        cancel: &Cancel,
    ) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
        crate::with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
            self.0.assert_through(through, context)
        })
    }

    fn mark(&self) -> Result<spine::ClauseMark, spine::ClauseRefusal> {
        let cancel = Cancel::new();
        crate::with_eval_context(fsl_foundation::default_value_limits(), &cancel, |context| {
            self.0.mark(context)
        })
    }

    fn restore(&mut self, mark: spine::ClauseMark) {
        self.0.restore(mark);
    }

    fn to_bytes(&self) -> Result<Vec<u8>, spine::ClauseRefusal> {
        let cancel = Cancel::new();
        crate::with_eval_context(fsl_foundation::default_value_limits(), &cancel, |context| {
            self.0.to_bytes(context)
        })
    }

    fn report(&self) -> std::sync::Arc<ClauseRunReport> { self.0.report() }
    fn retained(&self) -> u64 { self.0.retained() }
}

fn clause_node<'a>(
    world: &'a World,
    name: &str,
) -> &'a filament_checked::model::temporal::CheckedTemporalClauseNode {
    world
        .unit
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .expect("the clause is declared")
}

fn clause_open<'a>(
    world: &'a World,
    kind: ClauseTraceKind,
    binding: Option<TraceBinding>,
    lower_boundary: ProgressLowerBoundary,
) -> ClauseOpen<'a> {
    ClauseOpen {
        kind,
        lower_boundary,
        binding,
        cover: None,
        ledger: None,
        sources: &world.sources,
        authentication: None,
        packages: &world.packages,
        over: None,
        limits: CarriedClauseLimits {
            model: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
    }
}

fn open_clause_state<'a>(
    package: &'a fsl_package::CheckedPackage,
    clause: &'a filament_checked::model::temporal::CheckedTemporalClauseNode,
    request: &ClauseOpen<'a>,
) -> Result<ClauseState<'a>, spine::ClauseRefusal> {
    ClauseState::open(package, clause, request)
}

fn read_clause_state<'a>(
    package: &'a fsl_package::CheckedPackage,
    clause: &'a filament_checked::model::temporal::CheckedTemporalClauseNode,
    request: &ClauseOpen<'a>,
    bytes: &[u8],
    cancel: &Cancel,
) -> Result<ClauseState<'a>, spine::ClauseRefusal> {
    ClauseState::from_bytes(package, clause, request, bytes, cancel)
}

fn mark_state(
    state: &mut ClauseState<'_>,
    cancel: &Cancel,
) -> Result<spine::ClauseMark, spine::ClauseRefusal> {
    state.mark()
}

fn advance_state(
    state: &mut ClauseState<'_>,
    position: AdmittedPosition<'_>,
    cancel: &Cancel,
) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
    state.advance(position, cancel)
}

fn progress_state(
    state: &mut ClauseState<'_>,
    progress: &ProgressAssertion,
    cancel: &Cancel,
) -> Result<fsl_replay::spine::Advance, spine::ClauseRefusal> {
    state.assert_progress(progress, cancel)
}

fn state_bytes(
    state: &ClauseState<'_>,
    cancel: &Cancel,
) -> Result<Vec<u8>, spine::ClauseRefusal> {
    state.to_bytes()
}

fn finite_state<'a>(world: &'a World, name: &str) -> ClauseState<'a> {
    open_clause_state(
        world.unit.package(),
        clause_node(world, name),
        &clause_open(
            world,
            ClauseTraceKind::Finite,
            None,
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens")
}

/// The record sample `text` of the clause `name`'s subject at `index`.
fn admitted(world: &World, name: &str, text: &str, index: u64) -> AdmittedPosition<'static> {
    let filament_exact::ValueType::Composite(record) = &clause_node(world, name).clause().over().1
    else {
        panic!("a record subject");
    };
    let fixture = FixtureContext::new();
    let value = fsl_semantics::model::observation::admit_record_sample(
        world.unit.package().checked().scope().types(),
        record,
        text.as_bytes(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the sample admits");
    AdmittedPosition {
        reference: spine::sample_position(text),
        stamp: index,
        order_key: None,
        value: AdmittedValue::Sample(value),
        absent: Vec::new(),
    }
}

/// Every member of a report but its usage, which counts the work the run
/// itself did.
fn members(report: &ClauseRunReport) -> String {
    format!(
        "{:?} | {:?} | {:?} | {:?} | {:?} | {:?} | {:?} | {:?} | {:?}",
        report.disposition,
        report.basis,
        report.counterexample,
        report.decisive,
        report.finite_window,
        report.refused_at,
        report.ledger,
        report.witness.is_some(),
        report.consequent_source_events,
    )
}

/// Compare the canonical published report while omitting run-specific usage.
/// Owned and carried reports share the same wire meaning even when their
/// in-memory `FiniteWindowReportView` variants differ.
fn published_members(report: &ClauseRunReport) -> serde_json::Value {
    let mut document = published_document(report);
    document
        .as_object_mut()
        .expect("the clause result is an object")
        .remove("usage");
    document
}

fn published_document(report: &ClauseRunReport) -> serde_json::Value {
    let fixture = FixtureContext::new();
    let wire = fsl_foundation::identity_text::WireLimits::new(fixture.bounds(), fixture.storage());
    let mut output = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let bytes =
        spine::write_clause_run_result_for_with_admission(report, None, None, &mut output, &wire)
            .expect("the report has an admitted wire representation");
    serde_json::from_slice(bytes.as_ref()).expect("the clause result is canonical JSON")
}

/// FR-820-AC-1 (TC-2320): `Bounded`, `Reaches` and `always holds(level <= 1)`
/// over levels 0, 1, 2, 1, 0: the report after each `advance` is FR-330's
/// over the prefix of that length, member for member.
#[test]
#[trace("TC-2320", "FR-820-AC-1")]
fn each_advance_reports_the_batch_report_over_the_prefix() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [0, 1, 2, 1, 0];
    for name in ["Bounded", "Reaches", "AtMostOne"] {
        let mut state = finite_state(&world, name);
        for (index, level) in levels.iter().enumerate() {
            let observed = text(*level);
            let advance = state
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            let batch = world.batch_report(name, &levels[..=index]);
            assert_eq!(
                members(&advance.report),
                members(&batch),
                "{name} after position {index}"
            );
        }
    }
    // The violations carry their counterexamples, built from the identities.
    let mut never = finite_state(&world, "AtMostOne");
    let mut last = None;
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        last = Some(
            never
                .advance(
                    admitted(&world, "AtMostOne", &observed, index as u64),
                    &cancel,
                )
                .expect("advances"),
        );
    }
    let report = last.expect("a report").report;
    assert_eq!(
        report
            .counterexample
            .as_ref()
            .map(|c| super::monitor::observed_counterexample(c).prefix.len()),
        Some(5)
    );
}

/// FR-820-AC-2 (TC-2320): over 1,000 samples cycling 0 to 8 the
/// infinite-trace clauses hold no value, the window clause holds the
/// `min(k, 4)` values of its window, and every report is FR-330's; over 2,
/// 0, 2 the window clause reports `violation` at position 2.
#[test]
#[trace("TC-2320", "FR-820-AC-2")]
fn a_state_holds_only_the_values_its_clause_reads() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let levels: Vec<i64> = (0..1000).map(|k| k % 9).collect();
    let mut below = finite_state(&world, "Below");
    let mut nine = finite_state(&world, "Nine");
    let mut recent = finite_state(&world, "Recent");
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        let k = index as u64 + 1;
        for (name, state) in [("Below", &mut below), ("Nine", &mut nine)] {
            let advance = state
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            assert_eq!(state.retained(), 0, "{name} after position {k}");
            if index % 97 == 0 || index == levels.len() - 1 {
                assert_eq!(
                    members(&advance.report),
                    members(&world.batch_report(name, &levels[..=index])),
                    "{name} after position {k}"
                );
            }
        }
        // `Recent`'s activation `always[0,9]` is open through position 9.
        if index < 10 {
            let advance = recent
                .advance(admitted(&world, "Recent", &observed, index as u64), &cancel)
                .expect("advances");
            assert_eq!(recent.retained(), k.min(4), "Recent after position {k}");
            assert_eq!(
                members(&advance.report),
                members(&world.batch_report("Recent", &levels[..=index])),
                "Recent after position {k}"
            );
        }
    }
    assert_eq!(
        world.batch_report("Recent", &levels[..10]).category(),
        Category::Success
    );
    let mut window = finite_state(&world, "Recent");
    let mut last = None;
    for (index, level) in [2, 0, 2].iter().enumerate() {
        let observed = text(*level);
        last = Some(
            window
                .advance(admitted(&world, "Recent", &observed, index as u64), &cancel)
                .expect("advances"),
        );
    }
    let report = last.expect("a report").report;
    assert_eq!(report.category(), Category::Violation);
    assert_eq!(
        members(&report),
        members(&world.batch_report("Recent", &[2, 0, 2]))
    );
}

/// FR-820-AC-3 (TC-2320): a state written after position 2 and read back
/// reports, for positions 3 and 4, what the uninterrupted state reports; a
/// cancelled `advance` leaves the bytes unchanged.
#[test]
#[trace("TC-2320", "FR-820-AC-3")]
fn a_state_read_back_from_its_bytes_continues_as_the_original() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [0, 1, 2, 1, 0];
    for name in ["Bounded", "Reaches", "AtMostOne", "Recent"] {
        let mut original = finite_state(&world, name);
        for (index, level) in levels[..3].iter().enumerate() {
            let observed = text(*level);
            original
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
        }
        let bytes = original.to_bytes().expect("writes");
        let stopped = Cancel::new();
        stopped.cancel(filament_exact::CancelCause::Requested);
        let observed = text(levels[3]);
        assert!(original
            .advance(admitted(&world, name, &observed, 3), &stopped)
            .is_err());
        assert_eq!(original.to_bytes().expect("writes"), bytes, "{name}");
        let mut resumed = ClauseState::from_bytes(
            world.unit.package(),
            clause_node(&world, name),
            &clause_open(
                &world,
                ClauseTraceKind::Finite,
                None,
                ProgressLowerBoundary::AuthoritativeOrigin,
            ),
            &bytes,
            &cancel,
        )
        .expect("reads back");
        assert_eq!(
            members(&resumed.report()),
            members(&original.report()),
            "{name}"
        );
        for (index, level) in levels.iter().enumerate().take(5).skip(3) {
            let observed = text(*level);
            let a = original
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            let b = resumed
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            assert_eq!(members(&a.report), members(&b.report), "{name} at {index}");
            assert_eq!(resumed.retained(), original.retained(), "{name} at {index}");
        }
    }
}

fn samples_binding() -> TraceBinding {
    TraceBinding {
        profile: SAMPLES.into(),
        clock_name: "samples".into(),
        parameters: ClockConfiguration::FixedSample {
            epoch: fsl_package::ClockExactNumber::Integer {
                decimal: "0".into(),
            },
            period: fsl_package::ClockExactNumber::Integer {
                decimal: "1".into(),
            },
            unit: "sample".into(),
        },
    }
}

/// FR-820-AC-4 (TC-2320): `E` over a `Finite` trace reports the closed
/// reading with no `decided` until level 2 decides it; a fixed-sample
/// `Progressed` state is decided by a watermark alone; a `HistoryCutoff`
/// boundary reports `MissingHistory`.
#[test]
#[trace("TC-2320", "FR-820-AC-4")]
fn the_open_scope_reading_and_the_lower_boundary_reach_the_state() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let mut e = finite_state(&world, "E");
    for (index, level) in [0, 1].iter().enumerate() {
        let observed = text(*level);
        let advance = e
            .advance(admitted(&world, "E", &observed, index as u64), &cancel)
            .expect("advances");
        assert_eq!(advance.report.category(), Category::Violation);
        assert!(advance.decided.is_none(), "not decided at {index}");
    }
    let observed = text(2);
    let advance = e
        .advance(admitted(&world, "E", &observed, 2), &cancel)
        .expect("advances");
    let decided = advance.decided.expect("decided");
    assert_eq!(decided.category(), Category::Success);
    assert_eq!(
        decided.finite_window.as_ref().map(|window| window.basis()),
        Some(fsl_replay::SettlementBasis::DecisiveWitness)
    );

    // FR-504-AC-1: one position with `p` false, then watermark 3 alone.
    let mut sampled = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Sampled"),
        &clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(samples_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    let observed = text(0);
    sampled
        .advance(admitted(&world, "Sampled", &observed, 0), &cancel)
        .expect("advances");
    sampled
        .assert_progress(&progress(0), &cancel)
        .expect("watermark 0");
    let advance = sampled
        .assert_progress(&progress(3), &cancel)
        .expect("watermark 3");
    assert!(
        matches!(
            advance.report.disposition,
            spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at: 0 })
        ),
        "{:?}",
        advance.report.disposition
    );
    assert_eq!(
        advance
            .report
            .finite_window
            .as_ref()
            .map(|window| window.basis()),
        Some(fsl_replay::SettlementBasis::DecisiveCounterexample)
    );
    assert_eq!(
        advance.report.basis,
        fsl_replay::SettlementBasis::ClosedScope
    );
    assert!(advance.decided.is_some(), "a watermark alone decides it");

    // FR-504-AC-6: `once[0,2]` `on each`, two positions, `p` false.
    let mut past = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Past"),
        &clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(events_binding()),
            ProgressLowerBoundary::HistoryCutoff,
        ),
    )
    .expect("opens");
    for index in 0..2 {
        let observed = text(0);
        past.advance(admitted(&world, "Past", &observed, index), &cancel)
            .expect("advances");
    }
    let advance = past
        .assert_progress(&progress(1), &cancel)
        .expect("progress");
    assert!(
        format!("{:?}", advance.report.disposition).contains("MissingHistory"),
        "{:?}",
        advance.report.disposition
    );
}

fn run_text(level: i64, stopped: bool) -> String {
    format!(r#"{{"level":{{"integer":"{level}"}},"stopped":{{"boolean":{stopped}}}}}"#)
}

/// FR-860-AC-6 (TC-2441): `Fast`'s state written after position 1 and read
/// back reports, after positions 2 and 3, what the uninterrupted state
/// reports, `violation` at position 0, with the capture carried in its bytes
/// and not counted in `retained()`.
#[test]
#[trace("TC-2441", "FR-860-AC-6")]
fn a_capture_is_kept_in_the_state_bytes() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [5, 1, 1, 1];
    let mut original = finite_state(&world, "Fast");
    for (index, level) in levels[..2].iter().enumerate() {
        let observed = run_text(*level, false);
        original
            .advance(admitted(&world, "Fast", &observed, index as u64), &cancel)
            .expect("advances");
        assert_eq!(original.retained(), 0, "the capture is not a held value");
    }
    let bytes = original.to_bytes().expect("writes");
    let written: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
    assert_eq!(
        written["captures"],
        serde_json::json!([r#"{"kind":"boolean","value":true}"#])
    );
    let mut resumed = ClauseState::from_bytes(
        world.unit.package(),
        clause_node(&world, "Fast"),
        &clause_open(
            &world,
            ClauseTraceKind::Finite,
            None,
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
        &bytes,
        &cancel,
    )
    .expect("reads back");
    let mut last = None;
    for (index, level) in levels.iter().enumerate().skip(2) {
        let observed = run_text(*level, false);
        let a = original
            .advance(admitted(&world, "Fast", &observed, index as u64), &cancel)
            .expect("advances");
        let b = resumed
            .advance(admitted(&world, "Fast", &observed, index as u64), &cancel)
            .expect("advances");
        assert_eq!(members(&a.report), members(&b.report), "at {index}");
        assert_eq!(resumed.retained(), 0);
        last = Some(b.report);
    }
    assert!(
        matches!(
            last.expect("a report").disposition,
            spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at: 0 })
        ),
        "the capture keeps the value it took at position 0"
    );
}

/// FR-643-AC-9 (TC-2322): over 1,000 samples cycling 0 to 8 with
/// `retained_positions` 4, `Below` and `Nine` stay `Pending` to the end with
/// no `incomplete`, `Recent` settles `success` at step 10, and the checkpoint
/// after the last sample holds no admitted value; over 2, 0, 2 `Recent`
/// settles `violation` at step 3.
#[test]
#[trace("TC-2322", "FR-643-AC-9")]
fn a_long_stream_keeps_only_the_values_its_clauses_read() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let mut session = world
        .open(
            &["Below", "Nine", "Recent"],
            MonitorTraceKind::Finite,
            None,
            4,
        )
        .expect("opens");
    let mut last = None;
    for k in 0..1000 {
        let observed = text(k % 9);
        let step = session.step(sample(&observed), &cancel).expect("steps");
        assert!(!step.statuses[0].1.is_settled(), "Below at step {}", k + 1);
        assert!(!step.statuses[1].1.is_settled(), "Nine at step {}", k + 1);
        if k == 9 {
            assert_eq!(category(&step, 2), Category::Success);
            assert_eq!(
                step.statuses[2].1.settlement().map(|s| (s.step, s.trigger)),
                Some((10, fsl_analyze::monitor::SettleTrigger::Decided))
            );
        }
        if k < 9 {
            assert!(!step.statuses[2].1.is_settled(), "Recent at step {}", k + 1);
            // FR-643-AC-9: `Recent`'s state holds `min(k, 4)` values after
            // step `k`, the window of its newest position.
            let state: serde_json::Value =
                serde_json::from_slice(session.checkpoint().expect("checkpoints").as_bytes())
                    .expect("JSON");
            let recent: serde_json::Value = serde_json::from_str(
                state["clauses"][2]["state"]
                    .as_str()
                    .expect("Recent's unsettled state"),
            )
            .expect("a clause state");
            assert_eq!(recent["clause"], "Recent");
            assert_eq!(
                recent["values"].as_array().map(Vec::len),
                usize::try_from((k + 1).min(4)).ok(),
                "Recent at step {}",
                k + 1
            );
        }
        last = Some(step);
    }
    let step = last.expect("a step");
    assert_eq!(category(&step, 0), Category::Pending);
    assert_eq!(category(&step, 1), Category::Pending);
    let state: serde_json::Value =
        serde_json::from_slice(session.checkpoint().expect("checkpoints").as_bytes())
            .expect("JSON");
    for clause in state["clauses"].as_array().expect("clauses") {
        let Some(text) = clause["state"].as_str() else {
            continue;
        };
        let carried: serde_json::Value = serde_json::from_str(text).expect("a clause state");
        assert_eq!(carried["values"], serde_json::json!([]));
        assert_eq!(carried["texts"], serde_json::json!([]), "no sample is held");
        // A position identity names the sample's index, never its value; a
        // `Finite` trace carries no ledger, so no fingerprint (FR-993).
        for (index, position) in carried["positions"]
            .as_array()
            .expect("positions")
            .iter()
            .enumerate()
        {
            assert_eq!(position["identity"], index.to_string(), "{position}");
            assert!(position["fingerprint"].is_null(), "{position}");
            assert!(position["document"].is_null(), "{position}");
        }
        assert!(carried["stop"].is_null(), "no position stopped its reading");
        // A streamed clause carries its residuals, no letter per position; a
        // taped one holds a letter for each.
        let streamed = carried["reading"] == "streamed";
        assert!(carried["positions"]
            .as_array()
            .expect("positions")
            .iter()
            .all(|position| streamed || !position["letter"].is_null()));
        assert!(!streamed || carried["stream"].is_object());
    }

    let mut session = world
        .open(&["Recent"], MonitorTraceKind::Finite, None, 4)
        .expect("opens");
    let mut last = None;
    for level in [2, 0, 2] {
        let observed = text(level);
        last = Some(session.step(sample(&observed), &cancel).expect("steps"));
    }
    let step = last.expect("a step");
    assert_eq!(category(&step, 0), Category::Violation);
    assert_eq!(step.statuses[0].1.settlement().map(|s| s.step), Some(3));
}

/// Leave two aggregate samples held until the progress-only call reads and
/// summarizes them. Both profiles use the real carried-state entry point.
fn aggregate_cache_state<'a>(
    world: &'a World,
    name: &str,
) -> ClauseState<'a> {
    let stamped = name == "Counted";
    let mut open = clause_open(
        world,
        if stamped {
            ClauseTraceKind::Timestamped
        } else {
            ClauseTraceKind::Progressed
        },
        Some(if stamped {
            stamped_binding()
        } else {
            events_binding()
        }),
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    let mut state =
        open_clause_state(world.unit.package(), clause_node(world, name), &open).unwrap();
    for (index, level) in [0, 1].iter().enumerate() {
        state
            .advance(
                admitted(world, name, &text(*level), u64::try_from(index).unwrap()),
                &Cancel::new(),
            )
            .unwrap();
    }
    state
}

#[test]
#[trace("FR-820-AC-3")]
fn pre_cancelled_aggregate_progress_preserves_the_checkpoint() {
    use filament_exact::CancelCause;

    let world = world();
    for name in ["Recent", "Counted"] {
        let mut state = aggregate_cache_state(&world, name);
        let before = state.to_bytes().unwrap();
        let kind = if name == "Counted" {
            ClauseTraceKind::Timestamped
        } else {
            ClauseTraceKind::Progressed
        };
        let request = clause_open(
            &world,
            kind,
            Some(if name == "Counted" { stamped_binding() } else { events_binding() }),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let mut probe = read_clause_state(
            world.unit.package(),
            clause_node(&world, name),
            &request,
            &before,
            &Cancel::new(),
        )
        .expect("reads an independent carried state");
        let advance = probe
            .assert_progress(&progress(20), &Cancel::new())
            .unwrap();
        let cancelled = FixtureContext::new().with_cancel({
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Requested);
            cancel
        });
        assert!(
            matches!(
                state.assert_progress(&progress(20), cancelled.bounds().cancel()),
                Err(spine::ClauseRefusal::Cancelled(CancelCause::Requested))
            ),
            "{name}"
        );
        assert_eq!(
            state.to_bytes().unwrap(),
            before,
            "{name}: no partial cache or admission mutation"
        );
        let retried = state
            .assert_progress(&progress(20), &Cancel::new())
            .unwrap();
        assert_eq!(members(&retried.report), members(&advance.report), "{name}");
        assert_eq!(
            state.to_bytes().unwrap(),
            probe.to_bytes().unwrap(),
            "{name}"
        );
    }
}

#[test]
#[trace("FR-194-AC-3", "FR-194-AC-9", "FR-501-AC-16")]
fn aggregate_cache_preserves_an_already_undefined_reading() {
    for (profile, clock, ages, kind, binding) in [
        (
            "e",
            "events",
            "1,2",
            ClauseTraceKind::Progressed,
            events_binding(),
        ),
        (
            "w",
            "plant-ms",
            "1 ms,2 ms",
            ClauseTraceKind::Timestamped,
            stamped_binding(),
        ),
    ] {
        let source = format!("{UNIT}\ntemporal Short using {profile} over (r: Reading) clock \"{clock}\" on origin {{ always[0,2] (sum of r.level over past[{ages}] >= 0) }}\n");
        let world = world_source(&source);
        let open = clause_open(
            &world,
            kind,
            Some(binding),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let run = |open: &ClauseOpen<'_>| {
            let mut state =
                open_clause_state(world.unit.package(), clause_node(&world, "Short"), open)
                    .unwrap();
            for (index, level) in [0, 1].iter().enumerate() {
                state
                    .advance(
                        admitted(
                            &world,
                            "Short",
                            &text(*level),
                            u64::try_from(index).unwrap(),
                        ),
                        &Cancel::new(),
                    )
                    .unwrap();
            }
            state
                .assert_progress(&progress(20), &Cancel::new())
                .unwrap()
        };
        let full = run(&open);
        assert!(
            matches!(
                full.report.disposition,
                spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Undefined {
                    at: 0,
                    cause: spine::TemporalUndefinedCause::InsufficientData {
                        count: 0,
                        min_count: 1,
                        ..
                    }
                })
            ),
            "{clock}: {:?}",
            full.report.disposition
        );
        let repeated = run(&open);
        assert_eq!(
            format!("{:?}", repeated.report.disposition),
            format!("{:?}", full.report.disposition),
            "{clock}: the undefined cause remains stable"
        );
        let trace = if kind == ClauseTraceKind::Timestamped {
            stamped_levels(&[0, 1], progress(20))
        } else {
            progressed_under(&[0, 1], progress(20))
        };
        let expected = run_package_temporal(&PackageTemporalRequest {
            bounds: Default::default(),
            package: world.unit.package(),
            packages: &world.packages,
            model_limits: open.limits.model,
            snapshots: &DocumentProvision::new(),
            observation_limits: open.limits.observation,
            name: "Short",
            trace: &trace,
            over: None,
            ledger: None,
            sources: &world.sources,
            authentication: None,
        });
        assert_eq!(
            published_members(&repeated.report),
            published_members(&expected),
            "{clock}: the complete limited report equals batch under the same ceiling"
        );
    }
}

/// FR-643-AC-12 (TC-2628): over `always holds(level <= 1)` and levels 0, 1, 1,
/// every incremental report equals the batch report for the same prefix.
#[test]
#[trace("TC-2628", "FR-643-AC-12")]
fn each_call_preserves_batch_report_and_session_order() {
    use filament_semantic_value::catalog::Category;
    let world = world();
    let cancel = Cancel::new();
    let levels = [0, 1, 1];
    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["AtMostOne"]),
            kind: MonitorTraceKind::Finite,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits(DEFAULT_RETAINED_POSITIONS),
        &cancel,
    )
    .expect("opens");
    for (index, level) in levels.iter().enumerate() {
        let observed = text(*level);
        let step = session.step(sample(&observed), &cancel).expect("steps");
        let record = step.statuses[0].1.record();
        assert_eq!(
            members(record.report()),
            members(&world.batch_report("AtMostOne", &levels[..=index])),
            "after call {}",
            index + 1
        );
        if index + 1 == levels.len() {
            assert_eq!(category(&step, 0), Category::Pending);
        }
    }
    let outcome = session.finish(&cancel).expect("the finite session closes");
    assert_eq!(outcome.records[0].verdict, MonitorVerdict::Pending);
}

/// FR-820: a state call propagates its integer-bit stop instead of storing it
/// as an incomplete report.
#[test]
#[trace("TC-2320", "FR-820-AC-3")]
fn a_value_limited_state_propagates_its_stop() {
    let world = world();
    for name in ["AtMostOne", "Bounded"] {
        let mut open = clause_open(
            &world,
            ClauseTraceKind::Finite,
            None,
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let value_limits = filament_exact::ValueLimits {
            integer_bits: 0,
            ..UNLIMITED
        };
        let fixture = FixtureContext::new().with_limits(value_limits);
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "test.builder_bytes",
                pending: "test.pending_bytes",
            },
        );
        let node = clause_node(&world, name);
        let mut state = ClauseStateApi::open(world.unit.package(), node, &open, &mut context)
            .expect("opens");
        let observed = text(0);
        let before = members(&state.report());
        let refusal = state
            .advance(admitted(&world, name, &observed, 0), &mut context)
            .expect_err("the integer-bit stop propagates from the call");
        assert!(matches!(
            &refusal,
            fsl_replay_clause::spine::clause::ClauseRefusal::Stopped(record)
                if record.setting == Some("value.integer_bits")
        ), "{name}: {refusal:?}");
        assert_eq!(members(&state.report()), before, "{name}: stop leaves state unchanged");
    }
}

/// FR-820 "No partial state": `restore` puts back the state a `mark` was
/// taken of, so a session can undo one clause's call without copying it, and
/// the state then continues as one that never made the call.
#[test]
#[trace("TC-2320", "FR-820-AC-3")]
fn a_restored_mark_undoes_one_call() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [0, 1, 2, 1, 0];
    for name in ["Bounded", "Reaches", "AtMostOne", "Recent"] {
        let mut state = finite_state(&world, name);
        let mut uninterrupted = finite_state(&world, name);
        for (index, level) in levels[..2].iter().enumerate() {
            let observed = text(*level);
            for target in [&mut state, &mut uninterrupted] {
                target
                    .advance(admitted(&world, name, &observed, index as u64), &cancel)
                    .expect("advances");
            }
        }
        let bytes = state.to_bytes().expect("writes");
        let mark = state.mark().expect("marks");
        let observed = text(levels[2]);
        state
            .advance(admitted(&world, name, &observed, 2), &cancel)
            .expect("advances");
        state.restore(mark);
        assert_eq!(state.to_bytes().expect("writes"), bytes, "{name}");
        for (index, level) in levels.iter().enumerate().skip(2) {
            let observed = text(*level);
            let a = state
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            let b = uninterrupted
                .advance(admitted(&world, name, &observed, index as u64), &cancel)
                .expect("advances");
            assert_eq!(members(&a.report), members(&b.report), "{name} at {index}");
            assert_eq!(state.retained(), uninterrupted.retained(), "{name}");
        }
    }
}

/// The batch report of `name` over `trace`, read unauthenticated as a carried
/// state reads it.
fn batch_over(world: &World, name: &str, trace: &TraceInput) -> ClauseRunReport {
    run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name,
        trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: None,
    })
}

/// FR-504-AC-9 (TC-1299): fixed-sample silence does not create an `on each`
/// activation. The only real position passes at index zero; adding a second
/// real position that fails settles at that position instead.
#[test]
#[trace("TC-1299", "FR-504-AC-9")]
fn fixed_sample_silence_does_not_create_a_false_activation() {
    let source = UNIT.replace(
        "temporal Sampled using f over (r: Reading) clock \"samples\" on origin { eventually[0,3] holds(r.level = 9) }",
        "temporal Sampled using f over (r: Reading) clock \"samples\" on each (q: Reading) { eventually[0,0] holds(r.level = 9) }",
    );
    let world = world_source(&source);
    let closed_progress = || ProgressAssertion {
        watermark: 3,
        completeness: ProgressCompleteness::Complete { through: 3 },
        scope: ProgressClosure::Closed,
        execution: ProgressClosure::Closed,
    };
    let progressed = |levels: &[i64]| TraceInput::Progressed {
        trace: levels
            .iter()
            .map(|level| spine::sample_position(&text(*level)))
            .collect(),
        progress: closed_progress(),
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: samples_binding(),
    };

    let only_real_true = batch_over(&world, "Sampled", &progressed(&[9]));
    assert!(matches!(
        only_real_true.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Holds)
    ));

    let real_false_at_one = batch_over(&world, "Sampled", &progressed(&[9, 0]));
    assert!(matches!(
        real_false_at_one.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { at: 1 })
    ));
}

/// FR-820 "Summarized positions" (TC-2320): a `Timestamped` and a
/// `Progressed` state carry finite-window evaluation between steps. Each
/// report equals FR-330's over the prefix and no sample is held by value.
/// FR-504's open-scope reading (`decided`) is carried the same way.
#[test]
#[trace("TC-2320", "FR-820-AC-1", "FR-820-AC-2")]
fn a_carried_window_reads_only_the_open_activations() {
    let world = world();
    let cancel = Cancel::new();
    let count: u64 = 120;
    let level = |index: u64| i64::try_from(index % 7).expect("a level");

    // Timestamped: two observations share every fifth stamp and arrive out
    // of canonical order; progress covers each stamp after its observations.
    let mut state = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Window"),
        &clause_open(
            &world,
            ClauseTraceKind::Timestamped,
            Some(stamped_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    let mut observations: Vec<TimestampedObservation> = Vec::new();
    for index in 0..count {
        let stamp = index - index / 5;
        let observed = text(level(index));
        let mut position = admitted(&world, "Window", &observed, stamp);
        position.stamp = stamp;
        state.advance(position, &cancel).expect("advances");
        observations.push(TimestampedObservation {
            document: spine::sample_position(&observed),
            stamp,
            order_key: None,
        });
        if index % 5 == 4 {
            continue;
        }
        let advance = state
            .assert_progress(&progress(stamp), &cancel)
            .expect("progress");
        let trace = TraceInput::Timestamped {
            observations: observations.clone(),
            progress: progress(stamp),
            window: Box::new(TimestampedWindow {
                binding: Some(stamped_binding()),
                authoritative_origin: true,
                cover: None,
                missing_valuations: Vec::new(),
                late: spine::LateInputs::default(),
            }),
        };
        let batch = batch_over(&world, "Window", &trace);
        assert_eq!(
            members(&advance.report),
            members(&batch),
            "Window after position {index}"
        );
        assert_eq!(state.retained(), 0, "Window after position {index}");
    }

    // Progressed, event-position `on each`: the report and the open-scope
    // `decided` reading.
    let mut state = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Past"),
        &clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(events_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    let mut documents = Vec::new();
    for index in 0..count {
        let observed = text(if index % 11 == 3 { 9 } else { level(index) });
        state
            .advance(admitted(&world, "Past", &observed, index), &cancel)
            .expect("advances");
        documents.push(spine::sample_position(&observed));
        let advance = state
            .assert_progress(&progress(index), &cancel)
            .expect("progress");
        let trace = TraceInput::Progressed {
            trace: documents.clone(),
            progress: progress(index),
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: events_binding(),
        };
        let batch = batch_over(&world, "Past", &trace);
        assert_eq!(
            members(&advance.report),
            members(&batch),
            "Past after position {index}"
        );
        assert_eq!(state.retained(), 0, "Past after position {index}");
    }

    // Finite, event-position: `decided` is FR-504's open-scope reading,
    // carried.
    let mut state = finite_state(&world, "Past");
    let mut decided = Vec::new();
    for index in 0..count {
        let observed = text(if index % 11 == 3 { 9 } else { level(index) });
        let advance = state
            .advance(admitted(&world, "Past", &observed, index), &cancel)
            .expect("advances");
        if let Some(report) = advance.decided {
            decided.push(report);
        }
    }
    assert_eq!(decided.len(), usize::try_from(count).expect("a count"));
}

/// The batch report of `name` over `trace` from `ledger`, read
/// unauthenticated as a carried state reads it.
fn batch_from(
    world: &World,
    name: &str,
    trace: &TraceInput,
    ledger: Option<&fsl_eval::temporal::ProgressLedger>,
) -> ClauseRunReport {
    run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name,
        trace,
        over: None,
        ledger,
        sources: &world.sources,
        authentication: None,
    })
}

/// The contradicted dimension of a progress-refused report, if any.
fn contradicted(report: &ClauseRunReport) -> Option<String> {
    match &report.disposition {
        spine::ClauseDisposition::ProgressContradiction(contradiction) => contradiction
            .record
            .fields
            .get("contradicted_dimension")
            .cloned(),
        _ => None,
    }
}

/// Whether every covered position of `ledger` is named by its index alone
/// and carries a content fingerprint (FR-993), holding no sample text.
fn content_named(ledger: &fsl_eval::temporal::ProgressLedger) -> bool {
    ledger
        .entries()
        .flat_map(|(_, entry)| entry.covered())
        .all(|position| {
            let index = position
                .identity
                .strip_prefix("13:record-sample")
                .and_then(|rest| rest.split_once(':'))
                .is_some_and(|(_, index)| index.parse::<u64>().is_ok());
            let fingerprint = position.fingerprint.as_deref().is_some_and(|fingerprint| {
                fingerprint.strip_prefix("sha256:").is_some_and(|digits| {
                    digits.len() == 64
                        && digits
                            .bytes()
                            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
                })
            });
            index && fingerprint && !format!("{position:?}").contains("level")
        })
}

/// FR-502-AC-10 (TC-1296) over record samples: once `Complete { through }`
/// is retained, a later request that lists the same sample at a covered
/// position is accepted, and one that lists a different sample there is
/// refused `Completeness`, for a `Progressed` and for a `Timestamped` trace.
/// The ledger names each sample by its content identity, not its text.
#[test]
#[trace("TC-1296", "FR-502-AC-10")]
fn a_different_record_sample_at_a_covered_position_is_refused() {
    let world = world();
    let progressed = |levels: &[i64], through: u64| TraceInput::Progressed {
        trace: levels
            .iter()
            .map(|level| spine::sample_position(&text(*level)))
            .collect(),
        progress: progress(through),
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: events_binding(),
    };
    let held = batch_from(&world, "Past", &progressed(&[1, 2], 1), None)
        .ledger
        .expect("the retained ledger");
    assert!(content_named(&held), "{held:?}");
    let same = batch_from(&world, "Past", &progressed(&[1, 2, 3], 2), Some(&held));
    assert_eq!(contradicted(&same), None, "{:?}", same.disposition);
    assert!(same.ledger.is_some_and(|ledger| ledger != held));
    let other = batch_from(&world, "Past", &progressed(&[1, 5, 3], 2), Some(&held));
    assert_eq!(contradicted(&other).as_deref(), Some("Completeness"));
    assert_eq!(other.ledger, Some(held));

    let stamped = |levels: &[i64], through: u64| TraceInput::Timestamped {
        observations: levels
            .iter()
            .zip(0u64..)
            .map(|(level, stamp)| TimestampedObservation {
                document: spine::sample_position(&text(*level)),
                stamp,
                order_key: None,
            })
            .collect(),
        progress: progress(through),
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: spine::LateInputs::default(),
        }),
    };
    let held = batch_from(&world, "Window", &stamped(&[1, 2], 1), None)
        .ledger
        .expect("the retained ledger");
    assert!(content_named(&held), "{held:?}");
    let same = batch_from(&world, "Window", &stamped(&[1, 2, 3], 2), Some(&held));
    assert_eq!(contradicted(&same), None, "{:?}", same.disposition);
    assert!(same.ledger.is_some_and(|ledger| ledger != held));
    let other = batch_from(&world, "Window", &stamped(&[1, 5, 3], 2), Some(&held));
    assert_eq!(contradicted(&other).as_deref(), Some("Completeness"));
    assert_eq!(other.ledger, Some(held));
}

/// FR-820-AC-1 (TC-2320) over snapshots: `Bounded`, `Reaches` and
/// `always holds(c.value <= 1)` over `c.value` 0, 1, 2, 1, 0. Each snapshot is
/// admitted once; the report after each `advance` is FR-330's over the prefix,
/// member for member (the violation's decisive record included), a state
/// read back from its bytes continues the same, and the state keeps only the
/// snapshots a decisive record can still read. Over 120 positions of an
/// `always` clause that holds, it keeps one snapshot and each step's work is
/// flat.
#[test]
#[trace("TC-2320", "FR-820-AC-1")]
fn each_snapshot_advance_reports_the_batch_report_over_the_prefix() {
    use crate::counter::{document, mixed_package_with_clauses};
    use fsl_replay::spine::OverObject;
    let document = document(false);
    let (package, source) = mixed_package_with_clauses(
        &document,
        &[("Bounded", "", "eventually[0,1] holds(c.value = 2)")],
        &[
            ("Reaches", "", "eventually holds(c.value = 2)"),
            ("Small", "", "always holds(c.value <= 1)"),
        ],
    );
    let mut documents = ModelDocuments::new(document);
    let mut values = vec![0, 1, 2, 1, 0];
    values.extend((0..115).map(|index| index % 2));
    let refs: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(index, value)| documents.start(&format!("s-{index}"), &[("c1", *value)]))
        .collect();
    let provision: DocumentProvision = documents
        .snapshot_bytes()
        .map(|(reference, bytes)| (reference.clone(), bytes.clone()))
        .collect();
    let bytes: Vec<&[u8]> = refs
        .iter()
        .map(|reference| provision.get(reference).expect("provisioned").as_slice())
        .collect();
    let over = OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            "ix://test/counter/counters".to_owned(),
        ),
        key: "c1".to_owned(),
    };
    let sources = [source];
    let request = ClauseOpen {
        kind: ClauseTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        sources: &sources,
        authentication: None,
        packages: &documents.packages,
        over: Some(over.clone()),
        limits: CarriedClauseLimits {
            model: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
    };
    let node = |name: &str| {
        package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
            .expect("declared")
    };
    let batch = |name: &str, upto: usize| {
        run_package_temporal(&PackageTemporalRequest {
            bounds: Default::default(),
            package: &package,
            packages: &documents.packages,
            model_limits: ModelNormalizationLimits::default(),
            snapshots: &provision,
            observation_limits: ObservationLimits::default(),
            name,
            trace: &TraceInput::Finite(refs[..upto].to_vec()),
            over: Some(&over),
            ledger: None,
            sources: &sources,
            authentication: None,
        })
    };
    let position = |index: usize| AdmittedPosition {
        reference: refs[index].clone(),
        stamp: index as u64,
        order_key: None,
        value: AdmittedValue::Snapshot(bytes[index]),
        absent: Vec::new(),
    };
    let cancel = Cancel::new();
    for name in ["Bounded", "Reaches", "Small"] {
        let mut state = open_clause_state(&package, node(name), &request).expect("opens");
        for index in 0..5 {
            if index == 3 {
                // Read back from its bytes, the state continues as the
                // original does.
                let saved = state.to_bytes().expect("writes");
                state = ClauseState::from_bytes(&package, node(name), &request, &saved, &cancel)
                    .expect("reads back");
            }
            let advance = state.advance(position(index), &cancel).expect("advances");
            assert_eq!(
                members(&advance.report),
                members(&batch(name, index + 1)),
                "{name} after position {index}"
            );
            assert!(
                state.retained() <= 2,
                "{name} keeps {} snapshots after position {index}",
                state.retained()
            );
        }
    }
    // The violation of `always holds(c.value <= 1)` at position 2 carries its
    // decisive record, read from the one snapshot the state kept for it.
    let mut small = open_clause_state(&package, node("Small"), &request).expect("opens");
    for index in 0..3 {
        small.advance(position(index), &cancel).expect("advances");
    }
    assert_eq!(
        small.report().decisive.as_ref().map(|_| ()),
        Some(()),
        "{:?}",
        small.report()
    );
    // `always holds(c.value <= 1)` from position 5 on holds over 0 and 1: no
    // snapshot but position 0 is kept, and each step does the same work.
    let mut held = open_clause_state(&package, node("Small"), &request).expect("opens");
    let mut steps = Vec::new();
    for index in 5..values.len() {
        let advance = held.advance(position(index), &cancel).expect("advances");
        steps.push(advance.report.usage.temporal_visits);
        if index % 40 == 0 || index + 1 == values.len() {
            let batch = run_package_temporal(&PackageTemporalRequest {
                bounds: Default::default(),
                package: &package,
                packages: &documents.packages,
                model_limits: ModelNormalizationLimits::default(),
                snapshots: &provision,
                observation_limits: ObservationLimits::default(),
                name: "Small",
                trace: &TraceInput::Finite(refs[5..=index].to_vec()),
                over: Some(&over),
                ledger: None,
                sources: &sources,
                authentication: None,
            });
            assert_eq!(members(&advance.report), members(&batch), "at {index}");
        }
        assert_eq!(held.retained(), 1, "at {index}");
    }
    let late = &steps[steps.len() - 20..];
    assert!(
        late.iter().all(|step| *step <= steps[10]),
        "per-step temporal visits stay flat: {steps:?}"
    );
}

/// FR-820-AC-1 (TC-2320) over a `Progressed` snapshot trace: the
/// event-position clauses `eventually[0,1] holds(c.value = 2)` and
/// `always[0,9] holds(c.value <= 1)` over `c.value` 0, 1, 2, 1, 0, each position
/// followed by progress through it. Each report is FR-330's over the prefix
/// under that progress, member for member, the violation's decisive record
/// included, also after a state read back from its bytes; the state keeps at
/// most two snapshots.
#[test]
#[trace("TC-2320", "FR-820-AC-1")]
fn a_progressed_snapshot_state_reports_the_batch_report() {
    use crate::counter::{document, mixed_package_with_clauses};
    use fsl_replay::spine::OverObject;
    let document = document(false);
    let (package, source) = mixed_package_with_clauses(
        &document,
        &[
            ("Bounded", "", "eventually[0,1] holds(c.value = 2)"),
            ("Small", "", "always[0,9] holds(c.value <= 1)"),
        ],
        &[],
    );
    let mut documents = ModelDocuments::new(document);
    let values = [0, 1, 2, 1, 0];
    let refs: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(index, value)| documents.start(&format!("s-{index}"), &[("c1", *value)]))
        .collect();
    let provision: DocumentProvision = documents
        .snapshot_bytes()
        .map(|(reference, bytes)| (reference.clone(), bytes.clone()))
        .collect();
    let over = OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(
            "ix://test/counter/counters".to_owned(),
        ),
        key: "c1".to_owned(),
    };
    let binding = TraceBinding {
        profile: EVENTS.into(),
        clock_name: "model-steps".into(),
        parameters: ClockConfiguration::EventPosition {
            sequence_authority: "model-steps".into(),
        },
    };
    let sources = [source];
    let request = ClauseOpen {
        kind: ClauseTraceKind::Progressed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(binding.clone()),
        cover: None,
        ledger: None,
        sources: &sources,
        authentication: None,
        packages: &documents.packages,
        over: Some(over.clone()),
        limits: CarriedClauseLimits {
            model: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
    };
    let cancel = Cancel::new();
    for name in ["Bounded", "Small"] {
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
            .expect("declared");
        let mut state = open_clause_state(&package, node, &request).expect("opens");
        for index in 0..values.len() {
            if index == 3 {
                let saved = state.to_bytes().expect("writes");
                state = ClauseState::from_bytes(&package, node, &request, &saved, &cancel)
                    .expect("reads back");
            }
            state
                .advance(
                    AdmittedPosition {
                        reference: refs[index].clone(),
                        stamp: index as u64,
                        order_key: None,
                        absent: Vec::new(),
                        value: AdmittedValue::Snapshot(
                            provision.get(&refs[index]).expect("provisioned"),
                        ),
                    },
                    &cancel,
                )
                .expect("advances");
            let advance = state
                .assert_progress(&progress(index as u64), &cancel)
                .expect("progresses");
            let batch = run_package_temporal(&PackageTemporalRequest {
                bounds: Default::default(),
                package: &package,
                packages: &documents.packages,
                model_limits: ModelNormalizationLimits::default(),
                snapshots: &provision,
                observation_limits: ObservationLimits::default(),
                name,
                trace: &TraceInput::Progressed {
                    trace: refs[..=index].to_vec(),
                    progress: progress(index as u64),
                    lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                    binding: binding.clone(),
                },
                over: Some(&over),
                ledger: None,
                sources: &sources,
                authentication: None,
            });
            assert_eq!(
                members(&advance.report),
                members(&batch),
                "{name} after position {index}"
            );
            assert!(state.retained() <= 2, "{name} at {index}");
        }
        if name == "Small" {
            assert!(state.report().decisive.is_some(), "{:?}", state.report());
        }
    }
}

/// How many sample values `bytes` (or a report's debug form) spell: each
/// sample's canonical text gives its `level` member a value
/// (`"level":{...}`). The field name alone, which a clause's identity in an
/// evidence key spells (`"level",` among the clause JSON), is no sample value.
fn spelled_samples(text: &str) -> usize {
    text.matches(r#"\"level\":{"#).count()
}

/// FR-330-AC-18, FR-643 Decision, FR-820 "Identities" (TC-2320): every
/// reading of a record-sample trace cites each position by its index, never
/// by its value. Over equal samples at many positions, each state's bytes
/// name every position by its index, spell no more sample values than
/// `retained()` counts, and every report, its ledger and finite-window
/// record included, spells none, while each report still equals FR-330's
/// over the prefix. The readings: the trace-subject (`Past`), the
/// infinite-trace streamed (`Below`), the fixed-sample streamed (`Sampled`),
/// and, opened from a ledger, the refused infinite-trace reading (`Below`)
/// and the `Finite` observed fixed-sample reading (`Sampled`), and the observed
/// `Progressed` (`Past`) and `Timestamped` (`Window`) readings.
#[test]
#[trace("TC-2320", "FR-820-AC-1", "FR-643-AC-9", "FR-330-AC-18")]
fn every_reading_cites_its_samples_by_index() {
    let world = world();
    // The oracle sees a sample value: one sample spells one.
    assert_eq!(
        spelled_samples(&format!("{:?}", spine::sample_position(&text(2)))),
        1
    );
    let cancel = Cancel::new();
    let count: u64 = 30;
    let level = |index: u64| i64::try_from(index % 3).expect("a level");
    let check = |name: &str, state: &ClauseState<'_>, report: &ClauseRunReport, at: u64| {
        let bytes = String::from_utf8(state.to_bytes().expect("bytes")).expect("UTF-8");
        let carried: serde_json::Value = serde_json::from_str(&bytes).expect("JSON");
        for (index, position) in carried["positions"]
            .as_array()
            .expect("positions")
            .iter()
            .enumerate()
        {
            // FR-993: the index alone; a progress-carrying trace's sample
            // also carries its content fingerprint, as a member of its own.
            assert_eq!(
                position["identity"],
                index.to_string(),
                "{name} at {at}: {position}"
            );
            let fingerprint = &position["fingerprint"];
            assert!(
                fingerprint.is_null()
                    || fingerprint
                        .as_str()
                        .and_then(|text| text.strip_prefix("sha256:"))
                        .is_some_and(|digits| digits.len() == 64),
                "{name} at {at}: {position}"
            );
        }
        let retained = usize::try_from(state.retained()).expect("a count");
        assert!(
            spelled_samples(&bytes) <= retained,
            "{name} at {at}: {} spelled, {retained} retained: {bytes}",
            spelled_samples(&bytes)
        );
        let debug = format!("{report:?}");
        assert_eq!(spelled_samples(&debug), 0, "{name} at {at}: {debug}");
    };

    for (name, ledgered) in [
        ("Past", false),
        ("Below", false),
        ("Sampled", false),
        ("Below", true),
        ("Sampled", true),
    ] {
        let ledger = ledgered.then(fsl_eval::temporal::ProgressLedger::new);
        let mut state = ledger_state(&world, name, ledger.clone());
        let mut documents = Vec::new();
        for index in 0..count {
            let observed = text(level(index));
            documents.push(spine::sample_position(&observed));
            let advance = state
                .advance(admitted(&world, name, &observed, index), &cancel)
                .expect("advances");
            check(name, &state, &advance.report, index);
            if let Some(decided) = &advance.decided {
                check(name, &state, decided, index);
            }
            let trace = TraceInput::Finite(documents.clone());
            assert_eq!(
                members(&advance.report),
                members(&batch_from(&world, name, &trace, ledger.as_ref())),
                "{name} (ledger {ledgered}) at {index}"
            );
        }
    }

    // Observed `Progressed`: the ledger names each position by its index.
    let mut state = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Past"),
        &clause_open(
            &world,
            ClauseTraceKind::Progressed,
            Some(events_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    let mut documents = Vec::new();
    for index in 0..count {
        let observed = text(level(index));
        state
            .advance(admitted(&world, "Past", &observed, index), &cancel)
            .expect("advances");
        documents.push(spine::sample_position(&observed));
        let advance = state
            .assert_progress(&progress(index), &cancel)
            .expect("progress");
        check("Past (progressed)", &state, &advance.report, index);
        let ledger = advance.report.ledger.as_ref().expect("a ledger");
        let identities: Vec<String> = ledger
            .entries()
            .flat_map(|(_, entry)| entry.covered().map(|position| position.identity.clone()))
            .collect();
        assert_eq!(identities.len(), documents.len(), "{identities:?}");
        let trace = TraceInput::Progressed {
            trace: documents.clone(),
            progress: progress(index),
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: events_binding(),
        };
        assert_eq!(
            members(&advance.report),
            members(&batch_over(&world, "Past", &trace)),
            "Past (progressed) at {index}"
        );
    }

    // Observed `Timestamped`: equal samples share a stamp; a sample is named
    // by its text only until progress covers it, counted in `retained()`.
    let mut state = open_clause_state(
        world.unit.package(),
        clause_node(&world, "Window"),
        &clause_open(
            &world,
            ClauseTraceKind::Timestamped,
            Some(stamped_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    let mut observations = Vec::new();
    for index in 0..count {
        let stamp = index / 3;
        let observed = text(level(index / 3));
        let mut position = admitted(&world, "Window", &observed, stamp);
        position.stamp = stamp;
        state.advance(position, &cancel).expect("advances");
        observations.push(TimestampedObservation {
            document: spine::sample_position(&observed),
            stamp,
            order_key: None,
        });
        if index % 3 != 2 {
            assert_eq!(state.retained(), index % 3 + 1, "Window at {index}");
            continue;
        }
        let advance = state
            .assert_progress(&progress(stamp), &cancel)
            .expect("progress");
        assert_eq!(state.retained(), 0, "Window at {index}");
        check("Window", &state, &advance.report, index);
        let trace = TraceInput::Timestamped {
            observations: observations.clone(),
            progress: progress(stamp),
            window: Box::new(TimestampedWindow {
                binding: Some(stamped_binding()),
                authoritative_origin: true,
                cover: None,
                missing_valuations: Vec::new(),
                late: spine::LateInputs::default(),
            }),
        };
        assert_eq!(
            members(&advance.report),
            members(&batch_over(&world, "Window", &trace)),
            "Window at {index}"
        );
    }
}

/// A `Finite` state of `name` opened from `ledger`.
fn ledger_state<'a>(
    world: &'a World,
    name: &str,
    ledger: Option<fsl_eval::temporal::ProgressLedger>,
) -> ClauseState<'a> {
    let mut open = clause_open(
        world,
        ClauseTraceKind::Finite,
        None,
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    open.ledger = ledger;
    open_clause_state(world.unit.package(), clause_node(world, name), &open).expect("opens")
}

/// FR-820 "Summarized positions" (TC-2320): the `Finite` states the observed
/// reading carried before, those opened from a ledger, do flat work per step.
/// FR-330 refuses a ledger over a `Finite` trace before it reads a position;
/// the infinite-trace state (`Below`) runs that refusal over one position and
/// holds none, and the fixed-sample state (`Sampled`) carries its `decided`
/// open-scope reading. Over 200 positions the last steps' work is at most
/// twice the first steps', and each report equals FR-330's over the prefix.
#[test]
#[trace("TC-2320", "FR-820-AC-1", "FR-820-AC-2")]
fn a_finite_observed_state_does_flat_temporal_visits_per_step() {
    let world = world();
    let cancel = Cancel::new();
    let count: u64 = 200;
    let ledger = fsl_eval::temporal::ProgressLedger::new();
    for name in ["Below", "Sampled"] {
        let mut state = ledger_state(&world, name, Some(ledger.clone()));
        let mut documents = Vec::new();
        let mut steps = Vec::new();
        for index in 0..count {
            let value = i64::try_from(index % 7).expect("a level");
            let observed = text(value);
            documents.push(spine::sample_position(&observed));
            let advance = state
                .advance(admitted(&world, name, &observed, index), &cancel)
                .expect("advances");
            let decided = advance
                .decided
                .as_ref()
                .map_or(0, |decided| decided.usage.temporal_visits);
            steps.push(
                advance.report.usage.temporal_visits
                    + advance.report.usage.trace_positions
                    + decided,
            );
            assert_eq!(state.retained(), 0, "{name} at {index}");
            if index % 50 == 0 || index == count - 1 {
                let trace = TraceInput::Finite(documents.clone());
                assert_eq!(
                    members(&advance.report),
                    members(&batch_from(&world, name, &trace, Some(&ledger))),
                    "{name} at {index}"
                );
            }
        }
        let early = steps[1..11].iter().max().copied().unwrap_or(0);
        let late = steps[steps.len() - 10..].iter().max().copied().unwrap_or(0);
        assert!(late <= early.max(1) * 2, "{name}: {steps:?}");
    }
}

/// FR-993-AC-1 (batch half), FR-993-AC-2 (TC-2810): a later batch request
/// that re-delivers a changed record sample at an index the input ledger
/// covers is refused `Completeness` and returns that ledger; the same
/// samples are accepted. Covered samples are named by index with a
/// fingerprint, and no ledger spells a sample's text or value. The carried
/// half (a `ClauseState` opened on the ledger, before and after
/// `from_bytes`) is covered by the `ClauseState` unit tests.
#[test]
#[trace("TC-2810", "FR-993-AC-1", "FR-993-AC-2")]
fn a_re_delivered_changed_sample_is_refused_in_batch_and_carried_evaluation() {
    let world = world();
    let run =
        |levels: &[i64], through: u64, ledger: Option<&fsl_eval::temporal::ProgressLedger>| {
            let trace = TraceInput::Progressed {
                trace: levels
                    .iter()
                    .map(|level| spine::sample_position(&text(*level)))
                    .collect(),
                progress: progress(through),
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding: events_binding(),
            };
            run_package_temporal(&PackageTemporalRequest {
                bounds: Default::default(),
                package: world.unit.package(),
                packages: &world.packages,
                model_limits: ModelNormalizationLimits::default(),
                snapshots: &DocumentProvision::new(),
                observation_limits: ObservationLimits::default(),
                name: "E",
                trace: &trace,
                over: None,
                ledger,
                sources: &world.sources,
                authentication: None,
            })
        };
    // The covered entries: the binding names the clause's declared types,
    // `integer` among them, which is no sample value.
    let valueless = |ledger: &fsl_eval::temporal::ProgressLedger| {
        let spelled = format!(
            "{:?}",
            ledger
                .entries()
                .flat_map(|(_, entry)| entry.covered())
                .collect::<Vec<_>>()
        );
        assert!(!spelled.contains("integer"), "a sample value: {spelled}");
        assert!(!spelled.contains("level"), "a sample text: {spelled}");
    };
    let held = run(&[1, 2], 1, None).ledger.expect("the retained ledger");
    valueless(&held);
    let other = run(&[1, 5, 3], 2, Some(&held));
    let refused = format!("{:?}", other.disposition);
    assert!(refused.contains("Completeness"), "{refused}");
    assert_eq!(other.ledger.as_ref(), Some(&held));
    let same = run(&[1, 2, 3], 2, Some(&held));
    let accepted = format!("{:?}", same.disposition);
    assert!(!accepted.contains("Completeness"), "{accepted}");
    valueless(&same.ledger.expect("the updated ledger"));
}

/// A `Progressed` `Past` state opened on `ledger` under a covered-position
/// bound of `covered_positions`.
fn progressed_state<'a>(
    world: &'a World,
    ledger: Option<fsl_eval::temporal::ProgressLedger>,
    covered_positions: u64,
) -> ClauseState<'a> {
    let mut open = clause_open(
        world,
        ClauseTraceKind::Progressed,
        Some(events_binding()),
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    open.ledger = ledger;
    open.limits.covered_positions = covered_positions;
    open_clause_state(world.unit.package(), clause_node(world, "Past"), &open).expect("opens")
}

/// A `Progressed` trace of record samples at `levels` under
/// `Complete { through }`.
fn progressed_levels(levels: &[i64], through: u64) -> TraceInput {
    TraceInput::Progressed {
        trace: levels
            .iter()
            .map(|level| spine::sample_position(&text(*level)))
            .collect(),
        progress: progress(through),
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: events_binding(),
    }
}

/// Advance `state` over `levels` from position `from` on, then assert
/// `Complete { through }`.
fn deliver(
    world: &World,
    state: &mut ClauseState<'_>,
    levels: &[i64],
    from: usize,
    through: u64,
) -> Result<spine::Advance, spine::ClauseRefusal> {
    let cancel = Cancel::new();
    for (index, level) in levels.iter().enumerate().skip(from) {
        state.advance(
            admitted(world, "Past", &text(*level), index as u64),
            &cancel,
        )?;
    }
    state.assert_progress(&progress(through), &cancel)
}

/// `state` itself, or read back by `from_bytes` from its bytes under the
/// same opening request when `restored`.
fn reopen<'a>(
    world: &'a World,
    held: &fsl_eval::temporal::ProgressLedger,
    state: ClauseState<'a>,
    restored: bool,
) -> ClauseState<'a> {
    if !restored {
        return state;
    }
    let bytes = state.to_bytes().expect("bytes");
    let mut open = clause_open(
        world,
        ClauseTraceKind::Progressed,
        Some(events_binding()),
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    open.ledger = Some(held.clone());
    ClauseState::from_bytes(
        world.unit.package(),
        clause_node(world, "Past"),
        &open,
        &bytes,
        &Cancel::new(),
    )
    .expect("reads back")
}

/// FR-993-AC-1 (carried half), FR-820 "Content fingerprints", FR-502-AC-10
/// (TC-2810): a `ClauseState` opened on the ledger a batch run over levels
/// 1, 2 returned refuses levels 1, 5, 3 `Completeness`, unchanged, and
/// accepts levels 1, 2, 3 with the ledger the batch run returns, before and
/// after a `from_bytes` restore taken after the first position. No ledger
/// spells a sample's value.
#[test]
#[trace("TC-2810", "FR-993-AC-1", "FR-993-AC-2", "FR-820-AC-1", "FR-502-AC-10")]
fn a_carried_state_refuses_a_changed_sample_at_a_covered_index_before_and_after_restore() {
    let world = world();
    let cancel = Cancel::new();
    let held = batch_from(&world, "Past", &progressed_levels(&[1, 2], 1), None)
        .ledger
        .expect("the retained ledger");
    assert!(content_named(&held), "{held:?}");
    let accepted = batch_from(
        &world,
        "Past",
        &progressed_levels(&[1, 2, 3], 2),
        Some(&held),
    );
    let accepted_ledger = accepted.ledger.clone().expect("the updated ledger");
    assert!(content_named(&accepted_ledger), "{accepted_ledger:?}");

    for restored in [false, true] {
        // A changed sample at the covered index 1.
        let mut state = progressed_state(
            &world,
            Some(held.clone()),
            fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        );
        state
            .advance(admitted(&world, "Past", &text(1), 0), &cancel)
            .expect("advances");
        let mut state = reopen(&world, &held, state, restored);
        for (index, level) in [(1, 5), (2, 3)] {
            state
                .advance(admitted(&world, "Past", &text(level), index), &cancel)
                .expect("advances");
        }
        let before = state.to_bytes().expect("bytes");
        let refused = state.assert_progress(&progress(2), &cancel);
        let Err(spine::ClauseRefusal::Contradiction(contradiction)) = refused else {
            panic!("restored {restored}: a contradiction, got {refused:?}");
        };
        assert_eq!(
            contradiction.contradiction.dimension,
            ContradictedDimension::Completeness,
            "restored {restored}"
        );
        assert_eq!(
            state.to_bytes().expect("bytes"),
            before,
            "restored {restored}: the refused call leaves the state unchanged"
        );

        // The same samples are accepted with the batch run's ledger.
        let mut state = progressed_state(
            &world,
            Some(held.clone()),
            fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        );
        state
            .advance(admitted(&world, "Past", &text(1), 0), &cancel)
            .expect("advances");
        let mut state = reopen(&world, &held, state, restored);
        let advance = deliver(&world, &mut state, &[1, 2, 3], 1, 2).expect("accepted");
        assert_eq!(
            members(&advance.report),
            members(&accepted),
            "restored {restored}"
        );
        assert_eq!(advance.report.ledger.as_ref(), Some(&accepted_ledger));
        let bytes = String::from_utf8(state.to_bytes().expect("bytes")).expect("UTF-8");
        assert_eq!(spelled_samples(&bytes), 0, "restored {restored}: {bytes}");
        let spelled = format!("{:?}", advance.report);
        assert_eq!(
            spelled_samples(&spelled),
            0,
            "restored {restored}: {spelled}"
        );
    }
}

/// FR-993-AC-3 (TC-2810): with `progress.covered_positions` 2, covering a
/// third record-sample position returns `ProgressLimitReached` naming the
/// setting and leaves the ledger as it was, two fingerprints held, in batch
/// and carried evaluation alike.
#[test]
#[trace("TC-2810", "FR-993-AC-3")]
fn the_covered_positions_bound_counts_each_fingerprinted_sample() {
    let world = world();
    let held = batch_from(&world, "Past", &progressed_levels(&[1, 2], 1), None)
        .ledger
        .expect("the retained ledger");
    let fingerprints = |ledger: &fsl_eval::temporal::ProgressLedger| {
        ledger
            .entries()
            .flat_map(|(_, entry)| entry.covered())
            .filter(|position| position.fingerprint.is_some())
            .count()
    };
    assert_eq!(fingerprints(&held), 2);
    let limited = |report: &ClauseRunReport| match &report.disposition {
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::ProgressLimitReached(
            reached,
        )) => Some((reached.value, reached.setting)),
        _ => None,
    };

    let batch = run_package_temporal(&PackageTemporalRequest {
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name: "Past",
        trace: &progressed_levels(&[1, 2, 3], 2),
        over: None,
        ledger: Some(&held),
        sources: &world.sources,
        authentication: None,
        bounds: spine::TemporalBounds {
            covered_positions: 2,
            ..Default::default()
        },
    });
    assert_eq!(
        limited(&batch),
        Some((2, "progress.covered_positions")),
        "{:?}",
        batch.disposition
    );

    let mut state = progressed_state(&world, Some(held.clone()), 2);
    let carried = deliver(&world, &mut state, &[1, 2, 3], 0, 2).expect("reports");
    assert_eq!(
        limited(&carried.report),
        Some((2, "progress.covered_positions")),
        "{:?}",
        carried.report.disposition
    );
    for report in [&batch, &*carried.report] {
        if let Some(ledger) = &report.ledger {
            assert_eq!(ledger, &held, "the ledger is unchanged");
            assert_eq!(fingerprints(ledger), 2);
        }
    }
    assert_eq!(members(&carried.report), members(&batch));
}
/// QSL-2138, FR-820, FR-194 "Evaluation": the carried clause state of a
/// closed timestamped trace reads a window aggregate (a filtered count and a
/// quantile) over the same window contents as the one-shot run, so after every
/// position, and after a `from_bytes` restore, its report is the batch report.
#[test]
#[trace("TC-629", "FR-194-AC-1", "FR-820-AC-1")]
fn a_carried_timestamped_state_reads_a_window_aggregate_as_the_one_shot_run() {
    let world = world();
    let cancel = Cancel::new();
    for (name, levels) in [
        ("Twos", [2, 0, 2, 2, 1, 1, 0, 2]),
        ("Median", [0, 1, 3, 3, 2, 0, 0, 1]),
    ] {
        let mut seen_violation = false;
        for restore_after in [None, Some(3_usize)] {
            let open = clause_open(
                &world,
                ClauseTraceKind::Timestamped,
                Some(stamped_binding()),
                ProgressLowerBoundary::AuthoritativeOrigin,
            );
            let mut state =
                open_clause_state(world.unit.package(), clause_node(&world, name), &open)
                    .expect("opens");
            let mut observations: Vec<TimestampedObservation> = Vec::new();
            for (index, level) in levels.iter().enumerate() {
                if restore_after == Some(index) {
                    let bytes = state.to_bytes().expect("writes");
                    state = ClauseState::from_bytes(
                        world.unit.package(),
                        clause_node(&world, name),
                        &open,
                        &bytes,
                        &cancel,
                    )
                    .expect("reads back");
                }
                let stamp = index as u64;
                let observed = text(*level);
                state
                    .advance(admitted(&world, name, &observed, stamp), &cancel)
                    .expect("advances");
                observations.push(TimestampedObservation {
                    document: spine::sample_position(&observed),
                    stamp,
                    order_key: None,
                });
                let advance = state
                    .assert_progress(&progress(stamp), &cancel)
                    .expect("progress");
                let trace = TraceInput::Timestamped {
                    observations: observations.clone(),
                    progress: progress(stamp),
                    window: Box::new(TimestampedWindow {
                        binding: Some(stamped_binding()),
                        authoritative_origin: true,
                        cover: None,
                        missing_valuations: Vec::new(),
                        late: spine::LateInputs::default(),
                    }),
                };
                let batch = batch_over(&world, name, &trace);
                assert!(
                    !matches!(
                        advance.report.disposition,
                        spine::ClauseDisposition::TraceRefused(_)
                            | spine::ClauseDisposition::EvaluateFault(_)
                    ),
                    "{name} {restore_after:?} at {index}: {:?}",
                    advance.report.disposition
                );
                assert_eq!(
                    members(&advance.report),
                    members(&batch),
                    "{name} restored after {restore_after:?} at {index}"
                );
                seen_violation |= format!("{:?}", batch.disposition).contains("Violated");
            }
        }
        assert!(seen_violation, "{name}: the trace violates the clause");
    }
}

/// The `Timestamped` batch trace of `levels` stamped 0, 1, 2 and so on, under
/// `progress`.
fn stamped_levels(levels: &[i64], progress: ProgressAssertion) -> TraceInput {
    stamped_levels_missing(levels, progress, &[])
}

/// [`stamped_levels`] with `missing` entries: `(position, atom)` valuations
/// the observations hold none of (FR-641).
fn stamped_levels_missing(
    levels: &[i64],
    progress: ProgressAssertion,
    missing: &[(u64, u64)],
) -> TraceInput {
    TraceInput::Timestamped {
        observations: levels
            .iter()
            .enumerate()
            .map(|(stamp, level)| TimestampedObservation {
                document: spine::sample_position(&text(*level)),
                stamp: stamp as u64,
                order_key: None,
            })
            .collect(),
        progress,
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: missing
                .iter()
                .map(|(position, atom)| spine::TimestampedMissingValuation {
                    position: *position,
                    atom: *atom,
                })
                .collect(),
            late: spine::LateInputs::default(),
        }),
    }
}

/// FR-820 "Summarized positions", QSL-2138: over a long closed timestamped
/// stream a carried window-aggregate state holds a sample by value only while
/// a window can still read it, so `retained()` is bounded by the window
/// (an open `always[0,5]` activation reads 5 further positions, each its
/// `past[0 ms, 3 ms]`: stamps `T - 8` to `T`), not the trace, and its report
/// still equals the batch report at every position, with and without a
/// `from_bytes` restore taken mid-stream. A restored state holds the same
/// samples as the uninterrupted one.
#[test]
#[trace("TC-2320", "FR-820-AC-2", "FR-194-AC-1")]
fn a_long_carried_timestamped_stream_holds_only_its_windows() {
    let world = world();
    let cancel = Cancel::new();
    let levels: Vec<i64> = (0..60).map(|index| (index * 7 + index / 3) % 5).collect();
    for name in ["Twos", "Median"] {
        let open = clause_open(
            &world,
            ClauseTraceKind::Timestamped,
            Some(stamped_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        let mut state = open_clause_state(world.unit.package(), clause_node(&world, name), &open)
            .expect("opens");
        let mut peak = 0;
        for (index, level) in levels.iter().enumerate() {
            if index == 30 {
                let bytes = state.to_bytes().expect("writes");
                let before = state.retained();
                state = ClauseState::from_bytes(
                    world.unit.package(),
                    clause_node(&world, name),
                    &open,
                    &bytes,
                    &cancel,
                )
                .expect("reads back");
                assert_eq!(state.retained(), before, "{name}: a restore holds the same");
            }
            let stamp = index as u64;
            state
                .advance(admitted(&world, name, &text(*level), stamp), &cancel)
                .expect("advances");
            let advance = state
                .assert_progress(&progress(stamp), &cancel)
                .expect("progress");
            let batch = batch_over(
                &world,
                name,
                &stamped_levels(&levels[..=index], progress(stamp)),
            );
            assert_eq!(
                members(&advance.report),
                members(&batch),
                "{name} at {index}"
            );
            peak = peak.max(state.retained());
        }
        assert!(
            peak <= 11,
            "{name}: retained {peak} samples over 60 positions, the horizon and windows hold 10"
        );
    }
}

/// The carried report and the batch report of clause `name` over `levels` after each
/// progress assertion of `steps` (completeness `through`, `watermark`), the
/// assertions made one after another on one carried state.
fn clause_progressed(
    name: &str,
    levels: &[i64],
    steps: &[(u64, u64)],
) -> Vec<(std::sync::Arc<ClauseRunReport>, ClauseRunReport)> {
    let world = world();
    let cancel = Cancel::new();
    let mut state = open_clause_state(
        world.unit.package(),
        clause_node(&world, name),
        &clause_open(
            &world,
            ClauseTraceKind::Timestamped,
            Some(stamped_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        ),
    )
    .expect("opens");
    for (index, level) in levels.iter().enumerate() {
        state
            .advance(admitted(&world, name, &text(*level), index as u64), &cancel)
            .expect("advances");
    }
    steps
        .iter()
        .map(|(through, watermark)| {
            let assertion = ProgressAssertion {
                watermark: *watermark,
                completeness: ProgressCompleteness::Complete { through: *through },
                scope: ProgressClosure::Open,
                execution: ProgressClosure::Open,
            };
            let advance = state
                .assert_progress(&assertion, &cancel)
                .expect("progress");
            let batch = batch_over(&world, name, &stamped_levels(levels, assertion));
            (advance.report, batch)
        })
        .collect()
}

/// [`clause_progressed`] for `Twos`.
fn twos_progressed(
    levels: &[i64],
    steps: &[(u64, u64)],
) -> Vec<(std::sync::Arc<ClauseRunReport>, ClauseRunReport)> {
    clause_progressed("Twos", levels, steps)
}

/// The carried report and the batch report of `Twos` over `levels` with
/// completeness asserted only through 2 and the watermark at 5.
fn twos_complete_through_two(levels: &[i64]) -> (std::sync::Arc<ClauseRunReport>, ClauseRunReport) {
    twos_progressed(levels, &[(2, 5)]).remove(0)
}

fn is_violated(report: &ClauseRunReport) -> bool {
    matches!(
        report.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Violated { .. })
    )
}

/// FR-194-AC-16, carried route: with completeness asserted only through 2 and
/// the watermark at 5, the carried report equals the batch report.
#[test]
#[trace("TC-629", "FR-194-AC-16", "FR-820-AC-1")]
fn a_carried_window_not_asserted_complete_equals_the_batch() {
    let (carried, batch) = twos_complete_through_two(&[2, 0, 2, 2, 1, 1]);
    assert_eq!(members(&carried), members(&batch));
}

/// FR-194-AC-16: the atom at stamp 3 reaches stamps the completeness through 2
/// does not cover, so a later event could still enter its window and the
/// result is never a final `violated`. The levels refute the clause only at
/// stamps 3, 4 and 5, where the window is not asserted complete (`[2, 0, 2, ..]`
/// would refute it at the covered stamp 2, which is final: see
/// `a_refutation_by_a_complete_atom_stays_final`).
#[test]
#[trace("TC-629", "FR-194-AC-16")]
fn a_window_not_asserted_complete_is_never_a_final_violation() {
    let (carried, batch) = twos_complete_through_two(&[2, 0, 0, 2, 2, 1]);
    for report in [&*carried, &batch] {
        assert!(!is_violated(report), "{:?}", report.disposition);
    }
    assert_eq!(members(&carried), members(&batch));
}

/// FR-194-AC-16: an atom whose window the completeness covers is definite, so
/// its refutation is final whatever the uncovered atoms read.
#[test]
#[trace("TC-629", "FR-194-AC-16")]
fn a_refutation_by_a_complete_atom_stays_final() {
    let (carried, batch) = twos_complete_through_two(&[2, 0, 2, 2, 1, 1]);
    assert!(is_violated(&batch), "{:?}", batch.disposition);
    assert_eq!(members(&carried), members(&batch));
}

/// FR-194-AC-16, progressed trace: the same open carried state first asserted
/// complete through 2 reports no violation, then asserted complete through 5
/// becomes the final `violated` the batch reports, and at every assertion the
/// carried report equals the batch report.
#[test]
#[trace("TC-629", "FR-194-AC-16", "FR-820-AC-1")]
fn a_window_becomes_a_final_verdict_once_completeness_covers_it() {
    let reports = twos_progressed(&[2, 0, 0, 2, 2, 1], &[(2, 5), (3, 5), (5, 5)]);
    let finality: Vec<bool> = reports
        .iter()
        .map(|(carried, batch)| {
            assert_eq!(members(carried), members(batch));
            is_violated(batch)
        })
        .collect();
    assert_eq!(finality, [false, true, true]);
}

/// FR-194-AC-16, `min_count`: `TwosMin` sums the 2s of `past[0 ms, 3 ms]`
/// with `min_count 2` at stamps 2 to 5. Over levels `[2, 0, 2, 0, 1, 1]` the
/// windows at stamps 4 and 5 hold one value, short of 2. With completeness
/// through 5 that is `InsufficientData`; with completeness through 2 those
/// windows are not asserted complete, so the atoms are two-valued, never
/// `InsufficientData`, and the result is indeterminate with reason
/// `IncompleteInput`, not undefined.
#[test]
#[trace("TC-629", "FR-194-AC-16")]
fn an_incomplete_window_short_of_min_count_is_two_valued() {
    let levels = [2, 0, 2, 0, 1, 1];
    let covered = clause_progressed("TwosMin", &levels, &[(5, 5)]).remove(0);
    assert_eq!(published_members(&covered.0), published_members(&covered.1));
    assert!(
        matches!(
            covered.1.disposition,
            spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Undefined { .. })
        ),
        "{:?}",
        covered.1.disposition
    );
    let (carried, batch) = clause_progressed("TwosMin", &levels, &[(2, 5)]).remove(0);
    assert_eq!(published_members(&carried), published_members(&batch));
    assert!(
        !format!("{:?}", batch.disposition).contains("InsufficientData"),
        "{:?}",
        batch.disposition
    );
    assert!(
        !matches!(
            batch.disposition,
            spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Undefined { .. })
        ),
        "{:?}",
        batch.disposition
    );
}

/// `Twos`'s aggregate atom, under `always` (node 0).
const TWOS_AGGREGATE: u64 = 1;

/// `admitted`, the observation holding no valuation of the atoms `absent`.
fn admitted_absent(
    world: &World,
    name: &str,
    text: &str,
    index: u64,
    absent: &[u64],
) -> AdmittedPosition<'static> {
    AdmittedPosition {
        absent: absent.to_vec(),
        ..admitted(world, name, text, index)
    }
}

/// FR-194-AC-17, carried route: a state whose observation at position 1
/// holds no valuation of the aggregate atom reports, at every step and after a
/// `from_bytes` restore taken mid-stream, what the batch run over the same
/// `missing` entry reports; the atoms whose windows hold position 1 are
/// `MissingValuation` and the closed run is `indeterminate` with reason
/// `missing-valuation` at position 1.
#[test]
#[trace("TC-629", "FR-194-AC-17", "FR-820-AC-1")]
fn a_carried_window_member_without_a_valuation_equals_the_batch() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [1_i64; 14];
    let open = clause_open(
        &world,
        ClauseTraceKind::Timestamped,
        Some(stamped_binding()),
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    let mut state =
        open_clause_state(world.unit.package(), clause_node(&world, "Twos"), &open).expect("opens");
    for (index, level) in levels.iter().enumerate() {
        if index == 4 {
            let bytes = state.to_bytes().expect("writes");
            let before = state.retained();
            state = ClauseState::from_bytes(
                world.unit.package(),
                clause_node(&world, "Twos"),
                &open,
                &bytes,
                &cancel,
            )
            .expect("reads back");
            assert_eq!(state.retained(), before, "a restore holds the same");
            assert_eq!(state.to_bytes().expect("writes"), bytes);
            // The reader is strict: an absence list is ascending without repeats.
            let text = String::from_utf8(bytes.clone()).expect("UTF-8");
            assert!(text.contains(r#""absent":[1]"#), "{text}");
            for bad in [r#""absent":[1,1]"#, r#""absent":[2,1]"#] {
                let tampered = text.replace(r#""absent":[1]"#, bad);
                assert!(
                    ClauseState::from_bytes(
                        world.unit.package(),
                        clause_node(&world, "Twos"),
                        &open,
                        tampered.as_bytes(),
                        &cancel,
                    )
                    .is_err(),
                    "{bad}"
                );
            }
        }
        let stamp = index as u64;
        let absent: &[u64] = if index == 1 { &[TWOS_AGGREGATE] } else { &[] };
        state
            .advance(
                admitted_absent(&world, "Twos", &text(*level), stamp, absent),
                &cancel,
            )
            .expect("advances");
        let advance = state
            .assert_progress(&progress(stamp), &cancel)
            .expect("progress");
        let missing: Vec<(u64, u64)> = (index >= 1)
            .then_some((1, TWOS_AGGREGATE))
            .into_iter()
            .collect();
        let batch = batch_over(
            &world,
            "Twos",
            &stamped_levels_missing(&levels[..=index], progress(stamp), &missing),
        );
        assert_eq!(members(&advance.report), members(&batch), "at {index}");
        if index == levels.len() - 1 {
            let shown = format!("{:?}", batch.disposition);
            assert!(shown.contains("MissingValuation"), "{shown}");
            assert!(shown.contains("position: 1"), "{shown}");
        }
    }
}

/// FR-993, FR-194-AC-17: an absence is content of its position, so a state
/// that delivers a position without the absence the covered ledger holds for
/// it is refused as a `Completeness` contradiction, before and after a
/// `from_bytes` restore, including when a later position is still uncovered.
#[test]
#[trace("TC-629", "FR-194-AC-17", "FR-993-AC-1")]
fn a_changed_absence_at_a_covered_index_is_a_completeness_contradiction() {
    let world = world();
    let cancel = Cancel::new();
    let levels = [1_i64; 4];
    let held = batch_from(
        &world,
        "Twos",
        &stamped_levels_missing(&levels, progress(3), &[(1, TWOS_AGGREGATE)]),
        None,
    )
    .ledger
    .expect("the retained ledger");
    for (restored, uncovered) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut open = clause_open(
            &world,
            ClauseTraceKind::Timestamped,
            Some(stamped_binding()),
            ProgressLowerBoundary::AuthoritativeOrigin,
        );
        open.ledger = Some(held.clone());
        let mut state = open_clause_state(world.unit.package(), clause_node(&world, "Twos"), &open)
            .expect("opens");
        let advance = state
            .advance(admitted(&world, "Twos", &text(1), 0), &cancel)
            .expect("advances");
        assert_eq!(advance.report.ledger.as_ref(), Some(&held));
        if restored {
            let bytes = state.to_bytes().expect("writes");
            state = ClauseState::from_bytes(
                world.unit.package(),
                clause_node(&world, "Twos"),
                &open,
                &bytes,
                &cancel,
            )
            .expect("reads back");
            assert_eq!(state.report().ledger.as_ref(), Some(&held));
        }
        for index in 1..4_u64 {
            // The covered index 1 arrives without its absence.
            state
                .advance(admitted(&world, "Twos", &text(1), index), &cancel)
                .expect("advances");
        }
        if uncovered {
            state
                .advance(admitted(&world, "Twos", &text(1), 5), &cancel)
                .expect("an uncovered observation asserts no progress");
        }
        let before = state.to_bytes().expect("writes before the assertion");
        let refused = state.assert_progress(&progress(3), &cancel);
        let Err(spine::ClauseRefusal::Contradiction(contradiction)) = refused else {
            panic!("restored {restored}, uncovered {uncovered}: a contradiction, got {refused:?}");
        };
        assert_eq!(
            contradiction.contradiction.dimension,
            ContradictedDimension::Completeness,
            "restored {restored}, uncovered {uncovered}"
        );
        assert_eq!(state.to_bytes().expect("writes after refusal"), before);
    }
}

/// FR-194: only a `Timestamped` state evaluates absent valuations, so any
/// other kind refuses a position that names some, before changing anything.
#[test]
#[trace("TC-629", "FR-194-AC-17")]
fn an_absent_valuation_needs_a_timestamped_state() {
    let world = world();
    let mut state = finite_state(&world, "Past");
    let before = state.to_bytes().expect("writes");
    let refused = state.advance(
        admitted_absent(&world, "Past", &text(1), 0, &[1]),
        &Cancel::new(),
    );
    assert!(
        matches!(refused, Err(spine::ClauseRefusal::Fault(_))),
        "{refused:?}"
    );
    assert_eq!(state.to_bytes().expect("writes"), before);
}
fn qsl_2750_world() -> World {
    world_source(&format!(
        "{UNIT}\nrecord Response {{ latency: Quantity<ms>; }}\n\
        temporal MissingQuantile using w over (r: Response) clock \"plant-ms\" on origin {{\n\
        always[0,300000] (quantile 0.95 of r.latency over past[0 ms,300 s] <= 5 ms) }}\n"
    ))
}

fn qsl_2750_atom(world: &World) -> u64 {
    u64::try_from(
        clause_node(world, "MissingQuantile")
            .clause()
            .formula()
            .nodes()
            .iter()
            .position(|node| {
                matches!(
                    node,
                    filament_checked::model::temporal::FormulaNode::Aggregate
                )
            })
            .expect("the real checked clause contains its aggregate atom"),
    )
    .unwrap()
}

fn qsl_2750_open(world: &World) -> MonitorOpen<'_> {
    MonitorOpen {
        clauses: clauses(&["MissingQuantile"]),
        kind: MonitorTraceKind::Timestamped,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: Some(stamped_binding()),
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    }
}

fn qsl_2750_response(latency: i64) -> String {
    serde_json::json!({"latency":{"kind":"quantity", "unit":"ms",
        "magnitude":{"kind":"rational","numerator":latency.to_string(),"denominator":"1"}}})
    .to_string()
}

fn qsl_2750_trace(
    observations: Vec<TimestampedObservation>,
    missing: Vec<spine::TimestampedMissingValuation>,
    assertion: ProgressAssertion,
) -> TraceInput {
    TraceInput::Timestamped {
        observations,
        progress: assertion,
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: missing,
            late: Default::default(),
        }),
    }
}

#[test]
#[trace("FR-643-AC-13", "FR-194-AC-17")]
fn qsl_2750_missing_window_matches_batch_and_checkpoint() {
    let world = qsl_2750_world();
    qsl_2750_uncovered_reordering(&world);
    qsl_2750_late_values_do_not_settle_early(&world);
    let cancel = Cancel::new();
    let atom = qsl_2750_atom(&world);
    for absent in [false, true] {
        for restore in [false, true] {
            let mut session = MonitorSession::open(
                world.unit.package(),
                qsl_2750_open(&world),
                &limits(100),
                &cancel,
            )
            .unwrap();
            let mut frozen = None;
            let mut observed = Vec::new();
            let mut missing = Vec::new();
            let mut assertion = ProgressAssertion {
                watermark: 0,
                completeness: ProgressCompleteness::Incomplete,
                scope: ProgressClosure::Open,
                execution: ProgressClosure::Open,
            };
            for index in 0_u64..20 {
                let response = qsl_2750_response(match index {
                    18 => 6,
                    19 => 7,
                    _ => 1,
                });
                let entries = if absent && index == 18 {
                    vec![spine::TimestampedMissingValuation {
                        position: index,
                        atom,
                    }]
                } else {
                    Vec::new()
                };
                let step = session
                    .step(
                        MonitorObservation {
                            position: MonitorPosition::Sample(&response),
                            stamp: Some(MonitorStamp::Tick(index)),
                            order_key: None,
                            missing: &entries,
                        },
                        &cancel,
                    )
                    .unwrap();
                observed.push(TimestampedObservation {
                    document: spine::sample_position(&response),
                    stamp: index,
                    order_key: None,
                });
                missing.extend(entries);
                let batch = qsl_2750_batch_over(
                    &world,
                    "MissingQuantile",
                    &qsl_2750_trace(observed.clone(), missing.clone(), assertion),
                );
                qsl_2750_assert_status(&step.statuses[0].1, &batch, &mut frozen);
                if restore && index == 18 {
                    session = qsl_2750_restore_report(&world, session, &batch, &frozen, &cancel);
                }
                assertion = progress(index);
                let step = session.assert_progress(assertion, &cancel).unwrap();
                let batch = qsl_2750_batch_over(
                    &world,
                    "MissingQuantile",
                    &qsl_2750_trace(observed.clone(), missing.clone(), assertion),
                );
                qsl_2750_assert_status(&step.statuses[0].1, &batch, &mut frozen);
                if restore && index == 18 {
                    session = qsl_2750_restore_report(&world, session, &batch, &frozen, &cancel);
                }
            }
            assertion = ProgressAssertion {
                watermark: 300000,
                completeness: ProgressCompleteness::Complete { through: 300000 },
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
            };
            let step = session.assert_progress(assertion, &cancel).unwrap();
            let batch = qsl_2750_batch_over(
                &world,
                "MissingQuantile",
                &qsl_2750_trace(observed, missing, assertion),
            );
            qsl_2750_assert_status(&step.statuses[0].1, &batch, &mut frozen);
            let final_report = session.finish(&cancel).unwrap();
            qsl_2750_assert_finished(&final_report.records[0], &batch, &frozen);
            if absent {
                assert!(
                    matches!(
                        &batch.disposition,
                        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Indeterminate {
                            reason: spine::TemporalIndeterminateReason::MissingValuation {
                                position: 18,
                                ..
                            },
                            ..
                        })
                    ),
                    "{:?}",
                    batch.disposition
                );
            } else {
                assert_eq!(
                    final_report.records[0].category,
                    filament_semantic_value::catalog::Category::Violation
                );
            }
        }
    }
}

#[test]
#[trace("FR-643-AC-14")]
fn qsl_2750_missing_marker_refusals_preserve_session_state() {
    let world = qsl_2750_world();
    let cancel = Cancel::new();
    let response = qsl_2750_response(1);
    let atom = qsl_2750_atom(&world);
    let non_atom = u64::try_from(
        clause_node(&world, "MissingQuantile")
            .clause()
            .formula()
            .nodes()
            .iter()
            .position(|node| {
                !matches!(
                    node,
                    filament_checked::model::temporal::FormulaNode::Holds
                        | filament_checked::model::temporal::FormulaNode::Aggregate
                )
            })
            .expect("the surrounding always node is not an atom"),
    )
    .unwrap();
    let mut session = MonitorSession::open(
        world.unit.package(),
        qsl_2750_open(&world),
        &limits(100),
        &cancel,
    )
    .unwrap();
    session.step(stamped(&response, 0), &cancel).unwrap();
    let before = session.checkpoint().unwrap();
    for marker in [
        spine::TimestampedMissingValuation { position: 0, atom },
        spine::TimestampedMissingValuation { position: 2, atom },
        spine::TimestampedMissingValuation {
            position: 1,
            atom: non_atom,
        },
        spine::TimestampedMissingValuation {
            position: 1,
            atom: u64::MAX,
        },
    ] {
        let mut observation = stamped(&response, 1);
        observation.missing = std::slice::from_ref(&marker);
        assert!(matches!(
            session.step(observation, &cancel),
            Err(StageFailure::Refused(MonitorRefusal::Observation {
                member: "missing",
                cause: "invalid-value"
            }))
        ));
        assert_eq!(session.observations_seen(), 1);
        assert_eq!(session.checkpoint().unwrap().as_bytes(), before.as_bytes());
    }
    session.step(stamped(&response, 1), &cancel).unwrap();
    assert_eq!(session.observations_seen(), 2);
    let ordinary = self::world();
    for (kind, name, binding) in [
        (MonitorTraceKind::Finite, "Never", None),
        (
            MonitorTraceKind::Progressed,
            "Recent",
            Some(events_binding()),
        ),
    ] {
        let mut session = ordinary.open(&[name], kind, binding, 100).unwrap();
        let text = text(0);
        session.step(sample(&text), &cancel).unwrap();
        let before = session.checkpoint().unwrap();
        let marker = [spine::TimestampedMissingValuation {
            position: 1,
            atom: 0,
        }];
        let mut observation = sample(&text);
        observation.missing = &marker;
        assert!(matches!(
            session.step(observation, &cancel),
            Err(StageFailure::Refused(MonitorRefusal::Observation {
                member: "missing",
                cause: "invalid-value"
            }))
        ));
        assert_eq!(session.checkpoint().unwrap().as_bytes(), before.as_bytes());
        session.step(sample(&text), &cancel).unwrap();
    }
}

/// Provisional reports must leave the uncovered arrival order and values
/// available for a later event, even across a checkpoint.
fn qsl_2750_uncovered_reordering(world: &World) {
    let cancel = Cancel::new();
    let atom = qsl_2750_atom(world);
    let mut session = MonitorSession::open(
        world.unit.package(),
        qsl_2750_open(world),
        &limits(100),
        &cancel,
    )
    .unwrap();
    let initial = ProgressAssertion {
        watermark: 0,
        completeness: ProgressCompleteness::Incomplete,
        scope: ProgressClosure::Open,
        execution: ProgressClosure::Open,
    };
    let mut observed = Vec::new();
    let mut missing = Vec::new();
    let mut inputs = Vec::new();
    for (index, (stamp, value)) in [
        (0_u64, 1),
        (2, 4),
        (2, 7),
        (400_000, 1),
        (300_000, 4),
    ]
        .into_iter()
        .enumerate()
    {
        let text = qsl_2750_response(value);
        let entries = if index == 3 {
            vec![spine::TimestampedMissingValuation {
                position: index as u64,
                atom,
            }]
        } else {
            Vec::new()
        };
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(&text),
                    stamp: Some(MonitorStamp::Tick(stamp)),
                    order_key: None,
                    missing: &entries,
                },
                &cancel,
            )
            .unwrap();
        observed.push(TimestampedObservation {
            document: spine::sample_position(&text),
            stamp,
            order_key: None,
        });
        missing.extend(entries);
        inputs.push((stamp, text));
        let batch = qsl_2750_batch_over(
            world,
            "MissingQuantile",
            &qsl_2750_trace(observed.clone(), missing.clone(), initial),
        );
        assert_eq!(
            qsl_2750_report_fields(step.statuses[0].1.record().report()),
            qsl_2750_report_fields(&batch),
            "uncovered step {index}"
        );
        let checkpoint = session.checkpoint().unwrap();
        let saved: serde_json::Value = serde_json::from_slice(checkpoint.as_bytes()).unwrap();
        assert!(
            saved["ledger"].is_null(),
            "a provisional report asserts no watermark"
        );
        assert!(saved["assertion"].is_null());
        let clause: serde_json::Value =
            serde_json::from_str(saved["clauses"][0]["state"].as_str().unwrap()).unwrap();
        assert!(
            clause["evaluated"].is_null(),
            "the uncovered canonical prefix is not frozen"
        );
        let positions = clause["positions"].as_array().unwrap();
        assert_eq!(positions.len(), inputs.len());
        for (position, (stamp, text)) in positions.iter().zip(&inputs) {
            assert_eq!(position["stamp"], *stamp, "arrival order stays mutable");
            assert_eq!(
                position["identity"], *text,
                "a later window can still read the sample"
            );
        }
        session = MonitorSession::resume(
            world.unit.package(),
            &checkpoint,
            qsl_2750_open(world),
            &limits(100),
            &cancel,
        )
        .unwrap();
        assert_eq!(
            session.checkpoint().unwrap().as_bytes(),
            checkpoint.as_bytes(),
            "resume preserves the uncovered state"
        );
    }
    let covered = ProgressAssertion {
        watermark: 400000,
        completeness: ProgressCompleteness::Complete { through: 400000 },
        scope: ProgressClosure::Closed,
        execution: ProgressClosure::Closed,
    };
    let step = session.assert_progress(covered, &cancel).unwrap();
    let batch = qsl_2750_batch_over(
        world,
        "MissingQuantile",
        &qsl_2750_trace(observed.clone(), missing.clone(), covered),
    );
    assert_eq!(
        batch.disposition.category(),
        filament_semantic_value::catalog::Category::Violation,
        "the trace contains a planted aggregate breach"
    );
    let counterexample = batch
        .counterexample
        .as_ref()
        .expect("the breach retains an observed temporal counterexample");
    let fsl_replay::ClauseRunCounterexample::Observed(counterexample) = counterexample
    else {
        panic!("the record-sample breach has an observed counterexample");
    };
    let first_breach = usize::try_from(counterexample.trace_position.index()).unwrap();
    assert_eq!(first_breach, 0, "the cited position is the on-origin activation");
    assert_eq!(
        counterexample.prefix[first_breach].document.authority,
        spine::SAMPLE_AUTHORITY
    );
    assert_eq!(counterexample.prefix[first_breach].document.identity, "0");
    let finite_window = batch
        .finite_window
        .as_ref()
        .expect("the closed finite window retains its support");
    let support_positions = match finite_window {
        fsl_replay::spine::FiniteWindowReportView::Owned(window) => {
            window
                .support
                .iter()
                .map(|support| support.position)
                .collect::<Vec<_>>()
        }
        fsl_replay::spine::FiniteWindowReportView::Shared(window) => window
            .evaluation
            .support_positions()
            .map(|(position, _)| position)
            .collect::<Vec<_>>(),
    };
    assert!(
        support_positions == [3],
        "the closed-window aggregate is supported at canonical final position 3: {support_positions:?}"
    );
    assert_eq!(step.statuses.len(), 1, "terminal assertion reports every clause");
    for (name, status) in &step.statuses {
        assert_eq!(name, "MissingQuantile");
        assert_eq!(
            qsl_2750_report_fields(status.record().report()),
            qsl_2750_report_fields(&batch),
            "the real assertion canonicalizes all original evidence"
        );
    }
    let finished = session.finish(&cancel).unwrap();
    assert_eq!(finished.records.len(), 1);
    for record in &finished.records {
        assert_eq!(record.clause, "MissingQuantile");
        assert_eq!(
            qsl_2750_report_fields(record.report()),
            qsl_2750_report_fields(&batch)
        );
    }

    // Correct the late tied breach from seven to four. The incremental and
    // batch reports first agree in full; then the same native correction
    // chain replaces the sole over-threshold tied value and is checked for
    // its predecessor, lineage and ledger.
    let mut corrected = inputs.clone();
    corrected[2].1 = qsl_2750_response(4);
    corrected[1].1 = qsl_2750_response(4);
    qsl_2750_correction_chain(world, inputs, missing, corrected, covered, &cancel);
}

fn qsl_2750_correction_chain(
    world: &World,
    original: Vec<(u64, String)>,
    missing: Vec<spine::TimestampedMissingValuation>,
    corrected: Vec<(u64, String)>,
    assertion: ProgressAssertion,
    cancel: &Cancel,
) {
    use fsl_foundation::identity_text::WireLimits;
    use fsl_replay::spine::{settle_correction, RunRelation};

    let observations = |inputs: &[(u64, String)]| {
        inputs
            .iter()
            .map(|(stamp, text)| TimestampedObservation {
                document: spine::sample_position(text),
                stamp: *stamp,
                order_key: None,
            })
            .collect::<Vec<_>>()
    };
    let original_trace = qsl_2750_trace(observations(&original), missing.clone(), assertion);
    let mut prior = qsl_2750_batch_over(world, "MissingQuantile", &original_trace);
    let wire = WireLimits::new(
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    );
    settle_correction(&mut prior, RunRelation::Original, None, false, &wire)
        .expect("the original result starts the correction chain");
    let prior_record = prior
        .finite_window
        .as_ref()
        .and_then(|window| window.correction())
        .expect("finite-window result records the original correction");
    let predecessor = prior_record.result_identity.clone();
    let ledger = fsl_replay::spine::read_evidence_ledger(
        &serde_json::to_vec(&prior_record.ledger).expect("serializes the original ledger"),
    )
    .expect("reads the original correction ledger");

    let corrected_trace = qsl_2750_trace(observations(&corrected), missing.clone(), assertion);
    let mut batch = qsl_2750_batch_over(world, "MissingQuantile", &corrected_trace);
    let mut incremental = MonitorSession::open(
        world.unit.package(),
        qsl_2750_open(world),
        &limits(100),
        cancel,
    )
    .unwrap();
    for (index, (stamp, text)) in corrected.iter().enumerate() {
        let entries = missing
            .iter()
            .filter(|entry| entry.position == index as u64)
            .cloned()
            .collect::<Vec<_>>();
        let step = incremental
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(text),
                    stamp: Some(MonitorStamp::Tick(*stamp)),
                    order_key: None,
                    missing: &entries,
                },
                cancel,
            )
            .unwrap();
        let prefix_missing = missing
            .iter()
            .filter(|entry| entry.position <= index as u64)
            .cloned()
            .collect();
        let prefix = qsl_2750_batch_over(
            world,
            "MissingQuantile",
            &qsl_2750_trace(
                observations(&corrected[..=index]),
                prefix_missing,
                ProgressAssertion {
                    watermark: 0,
                    completeness: ProgressCompleteness::Incomplete,
                    scope: ProgressClosure::Open,
                    execution: ProgressClosure::Open,
                },
            ),
        );
        assert_eq!(
            step.statuses.len(),
            1,
            "all selected clause events are present"
        );
        for (name, status) in &step.statuses {
            assert_eq!(name, "MissingQuantile");
            assert_eq!(
                qsl_2750_report_fields(status.record().report()),
                qsl_2750_report_fields(&prefix),
                "corrected prefix {index} event, first witness and report match batch"
            );
        }
    }
    let step = incremental.assert_progress(assertion, cancel).unwrap();
    let final_batch = qsl_2750_batch_over(world, "MissingQuantile", &corrected_trace);
    assert_eq!(
        final_batch.disposition.category(),
        filament_semantic_value::catalog::Category::Success,
        "the correction removes the tied breach"
    );
    assert_eq!(step.statuses.len(), 1, "terminal assertion reports every clause");
    for (name, status) in &step.statuses {
        assert_eq!(name, "MissingQuantile");
        assert_eq!(
            qsl_2750_report_fields(status.record().report()),
            qsl_2750_report_fields(&final_batch),
            "corrected complete report preserves full events and first witness"
        );
    }
    let outcome = incremental.finish(cancel).unwrap();
    assert_eq!(
        qsl_2750_report_fields(outcome.records[0].report()),
        qsl_2750_report_fields(&final_batch),
        "corrected finish matches batch"
    );
    assert_eq!(outcome.settlements.len(), 1);
    if let Some(event_settlement) = step.statuses[0].1.settlement() {
        assert_eq!(outcome.settlements[0], *event_settlement);
    } else {
        assert_eq!(
            outcome.settlements[0].trigger,
            fsl_analyze::monitor::SettleTrigger::Finish
        );
    }
    let mut carried = qsl_2750_correction_copy(outcome.records[0].report());

    let relation = RunRelation::Superseding(predecessor.clone());
    settle_correction(
        &mut batch,
        relation.clone(),
        Some(ledger.clone()),
        false,
        &wire,
    )
    .expect("corrected result supersedes the original");
    settle_correction(&mut carried, relation.clone(), Some(ledger), false, &wire)
        .expect("the carried result accepts the same correction chain");
    assert_eq!(
        qsl_2750_correction_fields(&carried),
        qsl_2750_correction_fields(&batch),
        "corrected carried and batch finite-window correction reports agree"
    );
    let correction = batch
        .finite_window
        .as_ref()
        .and_then(|window| window.correction())
        .expect("corrected result records its correction");
    assert_eq!(correction.relation, relation);
    assert_eq!(correction.lineage, 1);
    assert!(correction.ledger["results"]
        .as_array()
        .is_some_and(|rows| !rows.is_empty()));
}

/// `settle_correction` only mutates `finite_window`. Keep a test-owned copy of
/// that field; the full carried verdict and witness were compared with batch
/// immediately before applying the correction.
fn qsl_2750_correction_copy(report: &ClauseRunReport) -> ClauseRunReport {
    let mut copy = fsl_replay::spine::pending_report();
    copy.finite_window = report.finite_window.clone();
    copy
}

fn qsl_2750_correction_fields(report: &ClauseRunReport) -> String {
    format!("{:?}", report.finite_window)
}

/// Every ClauseRunReport field except usage, which FR-643 explicitly excludes
/// from batch equality. The deciding report is captured from the batch oracle.
fn qsl_2750_report_fields(report: &ClauseRunReport) -> String {
    format!(
        "{:?}",
        (
            &report.disposition,
            &report.basis,
            &report.witness,
            &report.state_clause_counterexample,
            &report.frame_field_values,
            &report.consequent_source_events,
            &report.ledger,
            &report.finite_window,
            &report.counterexample,
            &report.decisive,
            &report.authenticated_temporal_selection,
            &report.refused_at
        )
    )
}

fn qsl_2750_assert_status(
    status: &fsl_analyze::monitor_session::ClauseStatus,
    current: &ClauseRunReport,
    frozen: &mut Option<(String, u64)>,
) {
    let record = status.record();
    assert_eq!(
        record.category,
        current.disposition.category(),
        "category agrees over every extension"
    );
    assert_eq!(
        record.report().disposition.truth(),
        current.disposition.truth(),
        "truth agrees over every extension"
    );
    let batch = qsl_2750_report_fields(current);
    let settlement = status.settlement();
    let later_event = settlement.is_some_and(|settlement| {
        frozen
            .as_ref()
            .is_some_and(|(_, primary_step)| settlement.step > *primary_step)
    });
    if later_event {
        let settlement = settlement.expect("later events have a settlement");
        let report = status.record().report();
        assert!(
            matches!(
                &report.disposition,
                fsl_replay::spine::ClauseDisposition::Temporal(
                    fsl_replay::spine::TemporalVerdict::Violated { at }
                ) if settlement.reading.as_ref().and_then(|reading| reading.position) == Some(*at)
            ),
            "the later event retains its breach position and witness: {:?} {:?}",
            report.disposition,
            settlement.reading
        );
        assert!(report.ledger.is_none(), "a later event is not the frozen primary ledger");
        return;
    }
    let expected = if status.is_settled() {
        let settlement_step = settlement.expect("settled status has settlement").step;
        &frozen.get_or_insert((batch, settlement_step)).0
    } else {
        assert!(frozen.is_none(), "a settled clause never becomes pending");
        &batch
    };
    assert_eq!(
        &qsl_2750_report_fields(record.report()),
        expected,
        "pending reports equal B(k); settled reports retain every member of B(s)"
    );
}

fn qsl_2750_assert_finished(
    record: &fsl_analyze::monitor::MonitorRecord,
    current: &ClauseRunReport,
    frozen: &Option<(String, u64)>,
) {
    assert_eq!(record.category, current.disposition.category());
    assert_eq!(
        record.report().disposition.truth(),
        current.disposition.truth()
    );
    let batch = qsl_2750_report_fields(current);
    assert_eq!(
        &qsl_2750_report_fields(record.report()),
        frozen.as_ref().map(|(report, _)| report).unwrap_or(&batch)
    );
}

/// Inspect the resumed report through finish on an independent resume, so the
/// primary session can continue without introducing a new counted call.
fn qsl_2750_restore_report<'a>(
    world: &'a World,
    session: MonitorSession<'a>,
    batch: &ClauseRunReport,
    frozen: &Option<(String, u64)>,
    cancel: &Cancel,
) -> MonitorSession<'a> {
    let checkpoint = session.checkpoint().unwrap();
    let resume = || {
        MonitorSession::resume(
            world.unit.package(),
            &checkpoint,
            qsl_2750_open(world),
            &limits(100),
            cancel,
        )
        .unwrap()
    };
    let probe = resume().finish(cancel).unwrap();
    qsl_2750_assert_finished(&probe.records[0], batch, frozen);
    let resumed = resume();
    assert_eq!(
        resumed.checkpoint().unwrap().as_bytes(),
        checkpoint.as_bytes()
    );
    resumed
}

/// Without completeness, later on-time window members can change the
/// quantile. Reporting a prefix must not turn its provisional value final.
fn qsl_2750_late_values_do_not_settle_early(world: &World) {
    let cancel = Cancel::new();
    let mut session = MonitorSession::open(
        world.unit.package(),
        qsl_2750_open(world),
        &limits(100),
        &cancel,
    )
    .unwrap();
    let default = ProgressAssertion {
        watermark: 0,
        completeness: ProgressCompleteness::Incomplete,
        scope: ProgressClosure::Open,
        execution: ProgressClosure::Open,
    };
    let covered = ProgressAssertion {
        watermark: 600000,
        completeness: ProgressCompleteness::Complete { through: 600000 },
        scope: ProgressClosure::Closed,
        execution: ProgressClosure::Closed,
    };
    let mut observed = Vec::new();
    let mut frozen = None;
    for (index, stamp) in std::iter::once(200000_u64).chain(1..=20).enumerate() {
        let sample = qsl_2750_response(if index == 0 { 6 } else { 1 });
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(&sample),
                    stamp: Some(MonitorStamp::Tick(stamp)),
                    order_key: None,
                    missing: &[],
                },
                &cancel,
            )
            .unwrap();
        observed.push(TimestampedObservation {
            document: spine::sample_position(&sample),
            stamp,
            order_key: None,
        });
        let batch = qsl_2750_batch_over(
            world,
            "MissingQuantile",
            &qsl_2750_trace(observed.clone(), Vec::new(), default),
        );
        qsl_2750_assert_status(&step.statuses[0].1, &batch, &mut frozen);
        assert!(
            !step.statuses[0].1.is_settled(),
            "uncovered quantile can still change at arrival {index}"
        );
        if index == 0 {
            // The first value would refute a completed trace, but no such
            // completeness has been asserted on the live session.
            let closed = qsl_2750_batch_over(
                world,
                "MissingQuantile",
                &qsl_2750_trace(observed.clone(), Vec::new(), covered),
            );
            assert_eq!(
                closed.disposition.category(),
                filament_semantic_value::catalog::Category::Violation
            );
            session = qsl_2750_restore_report(world, session, &batch, &frozen, &cancel);
        }
    }
    let step = session.assert_progress(covered, &cancel).unwrap();
    let batch = qsl_2750_batch_over(
        world,
        "MissingQuantile",
        &qsl_2750_trace(observed, Vec::new(), covered),
    );
    assert_eq!(
        batch.disposition.category(),
        filament_semantic_value::catalog::Category::Success,
        "twenty late values of one change the quantile from six to one"
    );
    qsl_2750_assert_status(&step.statuses[0].1, &batch, &mut frozen);
    let finished = session.finish(&cancel).unwrap();
    qsl_2750_assert_finished(&finished.records[0], &batch, &frozen);
}

/// The session authenticates its clock selections when it opens; its batch
/// oracle supplies that same proving-package context on every prefix.
fn qsl_2750_batch_over(world: &World, name: &str, trace: &TraceInput) -> ClauseRunReport {
    let cancel = Cancel::new();
    let authentication = spine::authenticate_emission(
        world.unit.package(),
        &world.selections,
        &world.packages,
        &SpineLimits::default(),
        &cancel,
    )
    .expect("the fixture's same temporal selections authenticate");
    run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name,
        trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: Some(authentication.temporal()),
    })
}

/// A `Progressed` trace of record samples at `levels` under `assertion`.
fn progressed_under(levels: &[i64], assertion: ProgressAssertion) -> TraceInput {
    TraceInput::Progressed {
        trace: levels
            .iter()
            .map(|level| spine::sample_position(&text(*level)))
            .collect(),
        progress: assertion,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: events_binding(),
    }
}

/// An assertion at `watermark`, `Incomplete` or `Complete` through it.
fn asserted(watermark: u64, complete: bool) -> ProgressAssertion {
    ProgressAssertion {
        completeness: if complete {
            ProgressCompleteness::Complete { through: watermark }
        } else {
            ProgressCompleteness::Incomplete
        },
        ..progress(watermark)
    }
}

/// What one request answers: the ledger it returns, or the contradiction it
/// is refused with (dimension, retained value, asserted value).
type Answer = Result<
    fsl_eval::temporal::ProgressLedger,
    (
        fsl_foundation::progress::ContradictedDimension,
        fsl_foundation::progress::ProgressValue,
        fsl_foundation::progress::ProgressValue,
    ),
>;

/// The `Timestamped` record-sample trace of `samples`, each `(level, stamp)`,
/// under `assertion`.
fn stamped_at(samples: &[(i64, u64)], assertion: ProgressAssertion) -> TraceInput {
    TraceInput::Timestamped {
        observations: samples
            .iter()
            .map(|(level, stamp)| TimestampedObservation {
                document: spine::sample_position(&text(*level)),
                stamp: *stamp,
                order_key: None,
            })
            .collect(),
        progress: assertion,
        window: Box::new(TimestampedWindow {
            binding: Some(stamped_binding()),
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: spine::LateInputs::default(),
        }),
    }
}

/// The batch run's answer for `trace` over `held`: a refusal returns the
/// ledger it was given.
fn batch_answer(
    world: &World,
    name: &str,
    held: Option<&fsl_eval::temporal::ProgressLedger>,
    trace: &TraceInput,
) -> Answer {
    let report = batch_from(world, name, trace, held);
    match &report.disposition {
        spine::ClauseDisposition::ProgressContradiction(refusal) => {
            assert_eq!(report.ledger.as_ref(), held, "a refusal returns the ledger");
            let found = &refusal.contradiction;
            Err((
                found.dimension,
                found.retained.clone(),
                found.asserted.clone(),
            ))
        }
        other => {
            assert!(
                !matches!(other, spine::ClauseDisposition::TraceRefused(_)),
                "{other:?}"
            );
            Ok(report.ledger.expect("the updated ledger"))
        }
    }
}

/// The carried state's answer for `samples`, each `(level, stamp)`, opened on
/// `held` over a `Progressed` (`timestamped` false, clause `Past`) or a
/// `Timestamped` (clause `Twos`) trace, optionally read back from its bytes
/// after its first position.
fn carried_answer(
    world: &World,
    held: &fsl_eval::temporal::ProgressLedger,
    timestamped: bool,
    samples: &[(i64, u64)],
    assertion: ProgressAssertion,
    restored: bool,
) -> Answer {
    let cancel = Cancel::new();
    let (name, kind, binding) = if timestamped {
        ("Twos", ClauseTraceKind::Timestamped, stamped_binding())
    } else {
        ("Past", ClauseTraceKind::Progressed, events_binding())
    };
    let mut open = clause_open(
        world,
        kind,
        Some(binding),
        ProgressLowerBoundary::AuthoritativeOrigin,
    );
    open.ledger = Some(held.clone());
    let mut state =
        open_clause_state(world.unit.package(), clause_node(world, name), &open).expect("opens");
    for (index, (level, stamp)) in samples.iter().enumerate() {
        if restored && index == 1 {
            let bytes = state.to_bytes().expect("bytes");
            state = ClauseState::from_bytes(
                world.unit.package(),
                clause_node(world, name),
                &open,
                &bytes,
                &cancel,
            )
            .expect("reads back");
        }
        state
            .advance(admitted(world, name, &text(*level), *stamp), &cancel)
            .expect("advances");
    }
    match state.assert_progress(&assertion, &cancel) {
        Ok(advance) => Ok(advance.report.ledger.clone().expect("the updated ledger")),
        Err(spine::ClauseRefusal::Contradiction(refusal)) => {
            let found = refusal.contradiction;
            Err((found.dimension, found.retained, found.asserted))
        }
        Err(other) => panic!("a contradiction or an answer, got {other:?}"),
    }
}

/// What a case must answer: accepted, or refused with this asserted value
/// (`Some(None)` a position, `Some(Some(c))` the completeness `c`).
#[derive(Clone, Copy, Debug)]
enum Expect {
    Accepted,
    ChangedSample,
    Regressed(ProgressCompleteness),
}

fn check_expect(case: &str, answer: &Answer, retained: ProgressCompleteness, expect: Expect) {
    match (expect, answer) {
        (Expect::Accepted, Ok(_)) => {}
        (
            Expect::ChangedSample,
            Err((dimension, kept, fsl_foundation::progress::ProgressValue::Position(_))),
        ) => {
            assert_eq!(*dimension, ContradictedDimension::Completeness, "{case}");
            assert_eq!(
                *kept,
                fsl_foundation::progress::ProgressValue::Completeness(retained),
                "{case}"
            );
        }
        (Expect::Regressed(value), Err((dimension, kept, asserted))) => {
            assert_eq!(*dimension, ContradictedDimension::Completeness, "{case}");
            assert_eq!(
                *kept,
                fsl_foundation::progress::ProgressValue::Completeness(retained),
                "{case}"
            );
            assert_eq!(
                *asserted,
                fsl_foundation::progress::ProgressValue::Completeness(value),
                "{case}"
            );
        }
        (expected, found) => panic!("{case}: expected {expected:?}, found {found:?}"),
    }
}

/// One case: its name, its samples `(level, stamp)`, its assertion and the
/// answer FR-944 states.
type Case = (&'static str, Vec<(i64, u64)>, ProgressAssertion, Expect);

/// Run `cases` over `held` in batch and carried evaluation (restored or not)
/// and require equal answers, the refusal's dimension, retained and asserted
/// values included, and the stated answer.
fn compare_cases(
    world: &World,
    timestamped: bool,
    held: &fsl_eval::temporal::ProgressLedger,
    retained: ProgressCompleteness,
    cases: &[Case],
) {
    let name = if timestamped { "Twos" } else { "Past" };
    for (case, samples, assertion, expect) in cases {
        let trace = if timestamped {
            stamped_at(samples, *assertion)
        } else {
            let levels: Vec<i64> = samples.iter().map(|(level, _)| *level).collect();
            progressed_under(&levels, *assertion)
        };
        let batch = batch_answer(world, name, Some(held), &trace);
        check_expect(case, &batch, retained, *expect);
        for restored in [false, true] {
            let carried = carried_answer(world, held, timestamped, samples, *assertion, restored);
            assert_eq!(carried, batch, "{case}, restored {restored}");
        }
    }
}

/// `levels` at stamps 0, 1, 2 and so on.
fn at_index(levels: &[i64]) -> Vec<(i64, u64)> {
    levels
        .iter()
        .enumerate()
        .map(|(stamp, level)| (*level, stamp as u64))
        .collect()
}

/// FR-944-AC-4 and AC-16 (TC-2624), FR-820: batch evaluation and carried
/// evaluation, the carried state read back by `from_bytes` or not, give
/// equal answers, refusals compared by dimension, retained value and asserted
/// value, on every case a record-sample trace expresses: an identical
/// redelivery, a changed sample at a covered index after `Complete` and after
/// `Incomplete`, `Incomplete` after `Complete` (`CompleteRegressed`),
/// `Complete` through a lower bound (`BoundaryRegressed`), and a covered
/// position one request omits and a later one supplies again. Not expressible
/// by a trace (event-position indices always start at stamp 0, and a
/// record sample always has a fingerprint): a new position at stamp 0 after
/// `Incomplete` and a fingerprint present against absent; those are ledger
/// tests. The timestamped re-stamp is its own test.
#[test]
#[trace("TC-2624", "FR-944-AC-4", "FR-944-AC-16", "FR-820-AC-1")]
fn carried_and_batch_evaluation_answer_the_completeness_cases_alike() {
    let world = world();
    for retained_complete in [true, false] {
        let retained = if retained_complete {
            ProgressCompleteness::Complete { through: 1 }
        } else {
            ProgressCompleteness::Incomplete
        };
        let held = batch_answer(
            &world,
            "Past",
            None,
            &progressed_under(&[1, 2], asserted(1, retained_complete)),
        )
        .expect("the first request is accepted");
        let mut cases: Vec<Case> = vec![
            (
                "the same samples",
                at_index(&[1, 2]),
                asserted(1, retained_complete),
                Expect::Accepted,
            ),
            (
                "a changed sample",
                at_index(&[1, 5, 3]),
                asserted(2, retained_complete),
                Expect::ChangedSample,
            ),
            (
                "the same samples and one more",
                at_index(&[1, 2, 3]),
                asserted(2, true),
                Expect::Accepted,
            ),
            (
                "a covered position omitted",
                at_index(&[1]),
                asserted(1, retained_complete),
                Expect::Accepted,
            ),
        ];
        if retained_complete {
            cases.push((
                "Incomplete after Complete",
                at_index(&[1, 2]),
                asserted(1, false),
                Expect::Regressed(ProgressCompleteness::Incomplete),
            ));
        }
        compare_cases(&world, false, &held, retained, &cases);
        if retained_complete {
            // A retained boundary above the watermark, then a lower one.
            let wide = ProgressCompleteness::Complete { through: 2 };
            let held_wide = batch_answer(
                &world,
                "Past",
                None,
                &progressed_under(
                    &[1, 2],
                    ProgressAssertion {
                        completeness: wide,
                        ..asserted(1, true)
                    },
                ),
            )
            .expect("the first request is accepted");
            compare_cases(
                &world,
                false,
                &held_wide,
                wide,
                &[(
                    "Complete through a lower bound",
                    at_index(&[1, 2]),
                    asserted(1, true),
                    Expect::Regressed(ProgressCompleteness::Complete { through: 1 }),
                )],
            );
        }
        // The omitted position is supplied again by a later request.
        let omitted = batch_answer(
            &world,
            "Past",
            Some(&held),
            &progressed_under(&[1], asserted(1, retained_complete)),
        )
        .expect("omitting a covered position is accepted");
        compare_cases(
            &world,
            false,
            &omitted,
            retained,
            &[(
                "re-supplied after the omission",
                at_index(&[1, 2, 3]),
                asserted(2, true),
                Expect::Accepted,
            )],
        );
    }
}

/// FR-944-AC-16 (TC-2624), FR-993: under a `Timestamped` record-sample trace,
/// after a retained `Complete { through: 5 }` covering index 1 at stamp 1,
/// index 1 re-delivered at stamp 2 with changed content is refused
/// `MemberObservationChanged` (a contradiction on `Completeness` naming the
/// position), with the same content is accepted as the same member, and the
/// returned ledger lists the index once, at stamp 1 with its fingerprint.
#[test]
#[trace("TC-2624", "FR-944-AC-16", "FR-993-AC-1")]
fn a_re_stamped_timestamped_sample_is_the_same_member_in_batch_evaluation() {
    let world = world();
    let retained = ProgressCompleteness::Complete { through: 5 };
    let held = batch_answer(
        &world,
        "Twos",
        None,
        &stamped_at(&[(1, 0), (2, 1)], asserted(5, true)),
    )
    .expect("the first request is accepted");
    let same = batch_answer(
        &world,
        "Twos",
        Some(&held),
        &stamped_at(&[(1, 0), (2, 2)], asserted(5, true)),
    );
    check_expect("the same content", &same, retained, Expect::Accepted);
    let ledger = same.expect("accepted");
    let covered: Vec<(String, u64)> = ledger
        .entries()
        .flat_map(|(_, entry)| entry.covered())
        .map(|position| (position.identity.clone(), position.stamp))
        .collect();
    let stamps: Vec<u64> = covered
        .iter()
        .filter(|(identity, _)| identity.ends_with(":1"))
        .map(|(_, stamp)| *stamp)
        .collect();
    assert_eq!(
        stamps,
        [1],
        "index 1 is listed once, at stamp 1: {covered:?}"
    );
    assert_eq!(covered.len(), 2, "no entry is added: {covered:?}");
    let changed = batch_answer(
        &world,
        "Twos",
        Some(&held),
        &stamped_at(&[(1, 0), (5, 2)], asserted(5, true)),
    );
    check_expect("changed content", &changed, retained, Expect::ChangedSample);
}

/// The carried side of the re-stamp case above.
#[test]
#[trace("TC-2624", "FR-944-AC-16", "FR-820-AC-1")]
fn a_re_stamped_timestamped_sample_is_the_same_member_in_carried_evaluation() {
    let world = world();
    let retained = ProgressCompleteness::Complete { through: 5 };
    let held = batch_answer(
        &world,
        "Twos",
        None,
        &stamped_at(&[(1, 0), (2, 1)], asserted(5, true)),
    )
    .expect("the first request is accepted");
    compare_cases(
        &world,
        true,
        &held,
        retained,
        &[
            (
                "the same content at stamp 2",
                vec![(1, 0), (2, 2)],
                asserted(5, true),
                Expect::Accepted,
            ),
            (
                "changed content at stamp 2",
                vec![(1, 0), (5, 2)],
                asserted(5, true),
                Expect::ChangedSample,
            ),
        ],
    );
}
