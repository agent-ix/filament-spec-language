// SPDX-License-Identifier: AGPL-3.0-or-later
//! The command's one deadline timer. Every run that bounds work by a request
//! deadline arms it here.

use std::cell::Cell;
use std::sync::mpsc::{channel, RecvTimeoutError, Sender};
use std::sync::{
    atomic::{AtomicU8, Ordering},
    Arc,
};
use std::time::{Duration, Instant};

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;

/// Peek only the finite deadline while the route still owns its original
/// request bytes. The route's ordinary reader validates the other members.
/// Invalid deadline values are refused before any dependent files are read.
pub(in crate::command) fn request_milliseconds(bytes: &[u8]) -> super::super::Result<Option<u64>> {
    #[derive(serde::Deserialize)]
    struct Envelope {
        request: Option<Body>,
    }
    #[derive(serde::Deserialize)]
    struct Body {
        #[serde(default, deserialize_with = "super::super::wire::deadline")]
        deadline_ms: Option<u64>,
    }
    // The command reader owns errors unrelated to the deadline (including
    // argv envelopes). Only inspect a deadline in an admitted request body.
    let value: serde_json::Value = serde_json::from_slice(bytes)?;
    let outer = if value.pointer("/request/deadline_ms").is_some() {
        let envelope: Envelope = serde_json::from_slice(bytes)?;
        envelope.request.and_then(|body| body.deadline_ms)
    } else {
        None
    };
    // Synthesis has an authored deadline member in its own selection. Its
    // reader still owns invalid member values; a valid shorter deadline is
    // inherited from intake just like the outer route's deadline.
    let synthesis = value
        .pointer("/request/synthesis/deadline_ms")
        .and_then(serde_json::Value::as_u64);
    Ok(outer.into_iter().chain(synthesis).min())
}

/// Run `work`, cancelling `cancel` with [`CancelCause::Deadline`] once
/// `remaining` elapses; `None` arms no timer. A zero `remaining` has passed
/// before `work` starts (FR-287).
#[cfg(test)]
pub(in crate::command) fn with_deadline<T>(
    cancel: &Cancel,
    remaining: Option<Duration>,
    work: impl FnOnce() -> T,
) -> T {
    match remaining {
        None => work(),
        Some(wait) => with_route_deadline(cancel, wait, |_| work()),
    }
}

/// Provisional finite command deadline until the measured default is published.
/// It uses the existing ten-minute provider default as a finite ceiling.
pub(in crate::command) const DEFAULT_DEADLINE_MS: u64 =
    match fsl_foundation::Setting::EvaluationDeadlineMs.default_bound() {
        Some(milliseconds) => milliseconds,
        None => panic!("the lifecycle deadline has a finite default"),
    };

enum TimerMessage {
    Shorten(Duration),
    Finished,
}

const ACTIVE: u8 = 0;
const EXPIRED: u8 = 1;
const FINISHED: u8 = 2;

#[cfg(test)]
thread_local! {
    static FAKE_ELAPSED: Cell<Option<Duration>> = const { Cell::new(None) };
    static FAKE_NOW: std::cell::RefCell<Option<FakeNow>> = const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
type FakeNow = Arc<dyn Fn() -> Duration + Send + Sync>;

#[derive(Clone)]
struct MonotonicClock {
    started: Instant,
    #[cfg(test)]
    fake_elapsed: Option<Duration>,
    #[cfg(test)]
    fake_now: Option<(FakeNow, Duration)>,
}

impl MonotonicClock {
    fn start() -> Self {
        Self {
            started: Instant::now(),
            #[cfg(test)]
            fake_elapsed: FAKE_ELAPSED.get(),
            #[cfg(test)]
            fake_now: FAKE_NOW.with(|slot| slot.borrow().as_ref().map(|now| (now.clone(), now()))),
        }
    }

    fn elapsed(&self) -> Duration {
        #[cfg(test)]
        if let Some((now, started)) = &self.fake_now {
            return now().saturating_sub(*started);
        }
        #[cfg(test)]
        if let Some(elapsed) = self.fake_elapsed {
            return elapsed;
        }
        self.started.elapsed()
    }
}

#[cfg(test)]
pub(in crate::command) fn with_fake_now<T>(now: FakeNow, work: impl FnOnce() -> T) -> T {
    struct Restore(Option<FakeNow>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FAKE_NOW.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(FAKE_NOW.with(|slot| slot.replace(Some(now))));
    work()
}

#[cfg(test)]
pub(in crate::command) fn with_fake_elapsed<T>(elapsed: Duration, work: impl FnOnce() -> T) -> T {
    struct Restore(Option<Duration>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FAKE_ELAPSED.set(self.0);
        }
    }
    let _restore = Restore(FAKE_ELAPSED.replace(Some(elapsed)));
    work()
}

fn expire(state: &AtomicU8, cancel: &Cancel) {
    let old = state.compare_exchange(ACTIVE, EXPIRED, Ordering::AcqRel, Ordering::Acquire);
    if old.is_ok() || old == Err(EXPIRED) {
        cancel.cancel(CancelCause::Deadline);
    }
}

/// The time allowance of one operation, measured from its intake. Learning
/// a shorter request deadline changes the expiry of the existing timer.
pub(in crate::command) struct RouteDeadline<'a> {
    clock: MonotonicClock,
    limit: Cell<Duration>,
    cancel: &'a Cancel,
    timer: Sender<TimerMessage>,
    state: Arc<AtomicU8>,
    worker: Option<std::thread::JoinHandle<()>>,
}

impl<'a> RouteDeadline<'a> {
    /// Arm at intake and retain the timer across a split command entry.
    pub(in crate::command) fn start(cancel: &'a Cancel, limit: Duration) -> Self {
        Self::start_at(cancel, MonotonicClock::start(), limit)
    }

    fn start_at(cancel: &'a Cancel, clock: MonotonicClock, limit: Duration) -> Self {
        let (timer, messages) = channel();
        let state = Arc::new(AtomicU8::new(ACTIVE));
        let worker_state = state.clone();
        let handle = cancel.clone();
        let worker_clock = clock.clone();
        let worker = std::thread::spawn(move || {
            let mut limit = limit;
            loop {
                let wait = limit.saturating_sub(worker_clock.elapsed());
                if wait.is_zero() {
                    expire(&worker_state, &handle);
                    break;
                }
                match messages.recv_timeout(wait) {
                    Ok(TimerMessage::Shorten(earlier)) => limit = limit.min(earlier),
                    Err(RecvTimeoutError::Timeout) => continue,
                    Ok(TimerMessage::Finished) | Err(RecvTimeoutError::Disconnected) => break,
                }
            }
        });
        let deadline = Self {
            clock,
            limit: Cell::new(limit),
            cancel,
            timer,
            state,
            worker: Some(worker),
        };
        deadline.poll();
        deadline
    }

    pub(in crate::command) fn cancel(&self) -> &Cancel {
        self.cancel
    }

    /// Execute using the retained timer. If a retained selection is used for
    /// another invocation, the new timer still has the original intake epoch.
    pub(in crate::command) fn run<T>(&self, work: impl FnOnce(&RouteDeadline<'_>) -> T) -> T {
        if self.state.load(Ordering::Acquire) == FINISHED {
            let deadline = Self::start_at(self.cancel, self.clock.clone(), self.limit.get());
            let value = work(&deadline);
            deadline.finish();
            return value;
        }
        self.poll();
        let value = work(self);
        self.finish();
        value
    }
    /// A request can only shorten its inherited deadline. A deadline already
    /// reached at this boundary is observed synchronously.
    pub(in crate::command) fn shorten(&self, milliseconds: Option<u64>) {
        if let Some(milliseconds) = milliseconds {
            let earlier = self.limit.get().min(Duration::from_millis(milliseconds));
            if earlier < self.limit.get() {
                self.limit.set(earlier);
                let _ = self.timer.send(TimerMessage::Shorten(earlier));
            }
        }
        self.poll();
    }

    pub(in crate::command) fn poll(&self) {
        if self.state.load(Ordering::Acquire) == EXPIRED || self.remaining().is_zero() {
            expire(&self.state, self.cancel);
        }
    }

    pub(in crate::command) fn remaining(&self) -> Duration {
        self.limit.get().saturating_sub(self.clock.elapsed())
    }

    pub(in crate::command) fn started(&self) -> Instant {
        self.clock.started
    }

    pub(in crate::command) fn milliseconds(&self) -> u64 {
        u64::try_from(self.limit.get().as_millis()).unwrap_or(u64::MAX)
    }

    /// Close a streaming monitor's open window before reading records.
    /// Subsequent records use the same configured duration, each measured
    /// from the arrival of the record rather than the opening of the stream.
    pub(in crate::command) fn finish_window(&self) -> Duration {
        self.poll();
        self.finish();
        self.limit.get()
    }

    fn finish(&self) {
        if self
            .state
            .compare_exchange(ACTIVE, FINISHED, Ordering::AcqRel, Ordering::Acquire)
            == Err(EXPIRED)
        {
            self.cancel.cancel(CancelCause::Deadline);
        }
        let _ = self.timer.send(TimerMessage::Finished);
    }
}

impl Drop for RouteDeadline<'_> {
    fn drop(&mut self) {
        self.finish();
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}

/// Arm the command's sole timer before intake. The clock measures the same
/// start throughout decoding, including the time spent before a request can
/// supply a shorter deadline.
#[implements("FR-620-AC-6")]
pub(in crate::command) fn with_route_deadline<T>(
    cancel: &Cancel,
    limit: Duration,
    work: impl FnOnce(&RouteDeadline<'_>) -> T,
) -> T {
    RouteDeadline::start(cancel, limit).run(work)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;
    use syn::visit::{self, Visit};

    use super::with_deadline;

    #[test]
    #[trace("FR-620-AC-6")]
    fn only_a_reached_deadline_cancels_the_handle() {
        for unreached in [None, Some(Duration::from_secs(3600))] {
            let cancel = Cancel::new();
            assert_eq!(with_deadline(&cancel, unreached, || cancel.cause()), None);
            assert_eq!(cancel.cause(), None);
        }
        let cancel = Cancel::new();
        assert_eq!(
            with_deadline(&cancel, Some(Duration::ZERO), || cancel.cause()),
            Some(CancelCause::Deadline)
        );
        let cancel = Cancel::new();
        let seen = with_deadline(&cancel, Some(Duration::from_millis(1)), || {
            let give_up = Instant::now() + Duration::from_secs(30);
            while cancel.cause().is_none() && Instant::now() < give_up {
                std::thread::yield_now();
            }
            cancel.cause()
        });
        assert_eq!(seen, Some(CancelCause::Deadline));
    }

    #[test]
    #[trace("FR-620-AC-6")]
    fn shortening_measures_from_the_intake_even_when_discovered_late() {
        let cancel = Cancel::new();
        let (timer, _messages) = std::sync::mpsc::channel();
        // Model an intake that already consumed five seconds of its allowance.
        let deadline = super::RouteDeadline {
            clock: super::MonotonicClock {
                started: Instant::now(),
                fake_elapsed: Some(Duration::from_secs(5)),
                fake_now: None,
            },
            limit: std::cell::Cell::new(Duration::from_secs(10)),
            cancel: &cancel,
            timer,
            state: std::sync::Arc::new(std::sync::atomic::AtomicU8::new(super::ACTIVE)),
            worker: None,
        };
        deadline.shorten(Some(20_000));
        assert_eq!(deadline.limit.get(), Duration::from_secs(10));
        assert_eq!(cancel.cause(), None);
        deadline.shorten(Some(1_000));
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    }

    struct NoNegotiation;

    impl fsl_analyze::analyze::document::Negotiate for NoNegotiation {
        fn negotiate(
            &self,
            _: &fsl_analyze::analyze::ClaimItem,
            _: &fsl_route::CandidateOutcome,
        ) -> (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ) {
            panic!("a stopped route must not reach negotiation")
        }
    }

    fn assert_intake_stop(error: Box<crate::command::RunError>, path: &Path, operation: &str) {
        let value = error.value().unwrap();
        assert_eq!(error.category().exit_code(), 22, "{value}");
        assert_eq!(value["code"], "cancelled", "{value}");
        assert_eq!(value["cause"], "deadline", "{value}");
        let outcome =
            crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
        assert_eq!(outcome["operation"], operation, "{outcome}");
        assert_eq!(outcome["category"], "incomplete", "{outcome}");
        assert!(outcome["last_stage"].is_null(), "{outcome}");
        assert_eq!(outcome["diagnostics"][0]["cause"], "deadline", "{outcome}");
        assert_eq!(
            outcome["diagnostics"][0]["locus"],
            serde_json::json!({
                "kind":"input", "operand":path.to_string_lossy(),
                "member":null, "pointer":null
            }),
            "{outcome}"
        );
        assert!(outcome["result"].is_null(), "{outcome}");
        assert_eq!(outcome["items"], serde_json::json!([]), "{outcome}");
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_native_call_plan_and_export_at_intake() {
        use crate::command::{self, RunRequest};
        let directory = tempfile::tempdir().unwrap();
        for (member, operation) in [
            (
                serde_json::json!({"call":{"function":"add","arguments":[]}}),
                "execute",
            ),
            (
                serde_json::json!({"verification_plan":{"plan":"P","emit":true}}),
                "execute",
            ),
            (
                serde_json::json!({"export":{"profile":"filament.output.tla2/v1","obligations":["Bounded"],"output":{"file":"stopped.tla"}}}),
                "export",
            ),
        ] {
            let mut request = serde_json::json!({"format":"native-run/1","request":{
                "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
                "deadline_ms":1
            }});
            request["request"]
                .as_object_mut()
                .unwrap()
                .extend(member.as_object().unwrap().clone());
            let path = directory.path().join("request.json");
            std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
            let error = super::with_fake_elapsed(Duration::from_millis(2), || {
                command::run(&RunRequest::new(&path, &NoNegotiation))
            })
            .expect_err("the authored deadline is measured from intake");
            assert_intake_stop(error, &path, operation);
            assert!(!directory.path().join("stopped.tla").exists());
        }
    }

    #[test]
    #[trace("FR-287-AC-15", "FR-276-AC-7")]
    fn fake_clock_preflight_inherits_configured_default_and_original_intake() {
        use crate::command::{self, CommandLimits, RequestOverrides, RunRequest};
        use fsl_foundation::{Setting, SettingName};
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[]}
        }}).to_string()).unwrap();
        let configured = super::DEFAULT_DEADLINE_MS + 100;
        let mut caller = CommandLimits::analyze();
        caller
            .set(
                SettingName::Stage(Setting::EvaluationDeadlineMs),
                configured,
            )
            .unwrap();
        assert_eq!(caller.deadline_ms(), configured);
        let limits =
            std::collections::BTreeMap::from([(Setting::EvaluationDeadlineMs, configured)]);
        let overrides = RequestOverrides {
            limits: Some(&limits),
            ..RequestOverrides::default()
        };
        let cancel = Cancel::new();
        let mut run = RunRequest::new(&path, &NoNegotiation);
        run.overrides = overrides;
        let selection = super::with_fake_elapsed(
            Duration::from_millis(super::DEFAULT_DEADLINE_MS + 1),
            || {
                command::preflight_execution_with_overrides(
                    filament_eval::ExecutionBackendChoice::Jit,
                    &path,
                    run.limits,
                    &overrides,
                    &cancel,
                )
            },
        )
        .expect("the configured finite default remains in force");
        assert_eq!(cancel.cause(), None);
        run.execution = Some(selection.execution());
        run.cancel = Some(&cancel);
        run.limits.deadline_ms = Some(1);
        let error = command::run(&run).unwrap_err();
        assert_intake_stop(error, &path, "execute");
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-296-AC-9")]
    fn an_authored_deadline_stops_both_engines_before_provider_startup() {
        use crate::command::{self, RunLimits};
        use filament_eval::ExecutionBackendChoice;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[]}, "deadline_ms":1
        }}).to_string()).unwrap();
        for backend in [
            ExecutionBackendChoice::Interpreter,
            ExecutionBackendChoice::Jit,
        ] {
            let cancel = Cancel::new();
            let result = super::with_fake_elapsed(Duration::from_millis(2), || {
                command::preflight_execution(backend, &path, RunLimits::default(), &cancel)
            });
            let error = result
                .err()
                .expect("preflight consumed the authored deadline");
            assert_intake_stop(error, &path, "execute");
            assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
        }
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-665-AC-1", "FR-810-AC-2")]
    fn a_compile_deadline_at_joint_publication_leaves_neither_output() {
        use crate::command::{self, CompileRequest};
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };

        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("unit.native");
        std::fs::write(
            &source,
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
        )
        .unwrap();
        let request_path = directory.path().join("compile.json");
        let package = directory.path().join("package.json");
        let handoff = directory.path().join("handoff");
        let mut request = serde_json::json!({"format":"native-compile/1", "request":{
            "models":[],
            "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "handoff":{"directory":"handoff","package_name":"test:unit","native_join":{"work_units":1_u64 << 40,"storage":1_u64 << 24}},
            "output":{"package":"package.json"}
        }});
        std::fs::write(&request_path, request.to_string()).unwrap();
        command::compile(&CompileRequest::new(&request_path)).unwrap();
        assert!(package.is_file() && handoff.is_dir());
        std::fs::remove_file(&package).unwrap();
        std::fs::remove_dir_all(&handoff).unwrap();

        request["request"]["deadline_ms"] = serde_json::json!(100);
        std::fs::write(&request_path, request.to_string()).unwrap();
        let expires = Arc::new(AtomicBool::new(false));
        let at_publication = expires.clone();
        let parent = directory.path().to_owned();
        let cancel = Cancel::new();
        let result = super::with_fake_now(
            Arc::new(move || {
                let mut staged_tree = false;
                let mut staged_package = false;
                for entry in std::fs::read_dir(&parent).unwrap().flatten() {
                    let name = entry.file_name();
                    let name = name.to_string_lossy();
                    staged_tree |= name.starts_with(".handoff-writing-");
                    staged_package |= name.starts_with(".tmp");
                }
                if staged_tree && staged_package {
                    at_publication.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if at_publication.load(Ordering::Relaxed) {
                    100
                } else {
                    0
                })
            }),
            || command::compile_with_cancel(&CompileRequest::new(&request_path), &cancel),
        );
        let error = result
            .err()
            .expect("the deadline expires with both outputs staged");
        assert!(
            expires.load(Ordering::Relaxed),
            "both outputs reached staging"
        );
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
        assert_eq!(error.category().exit_code(), 22, "{error:?}");
        assert!(!package.exists() && !handoff.exists());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 2);
    }

    #[test]
    #[trace("FR-620-AC-6")]
    fn trusted_local_opt_out_applies_only_to_local_source_evaluation() {
        use crate::command::{self, RunRequest};
        use fsl_analyze::analyze::DeadlineSupply;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(
            directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
        )
        .unwrap();
        let mut request = serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[
                {"parameter":"a","value":{"type":"integer","value":"1"}},
                {"parameter":"b","value":{"type":"integer","value":"2"}}]}
        }});
        std::fs::write(&path, request.to_string()).unwrap();
        let control = command::run_trusted_local(
            &RunRequest::new(&path, &NoNegotiation),
            DeadlineSupply::Unbounded,
        )
        .unwrap();
        assert_eq!(control.exit_code, 0);
        request["request"]["deadline_ms"] = serde_json::json!(0);
        std::fs::write(&path, request.to_string()).unwrap();
        let error = command::run_trusted_local(
            &RunRequest::new(&path, &NoNegotiation),
            DeadlineSupply::Unbounded,
        )
        .unwrap_err();
        assert_intake_stop(error, &path, "execute");
        for external in [
            serde_json::json!({"format":"native-run/1","request":{"models":[],"package":{"directory":"missing"},"call":{"function":"add","arguments":[]}}}).to_string(),
            command::request_example("native-replay/1", None).unwrap(),
        ] {
            std::fs::write(&path, external).unwrap();
            let error = command::run_trusted_local(
                &RunRequest::new(&path, &NoNegotiation),
                DeadlineSupply::Unbounded,
            )
            .unwrap_err();
            assert_eq!(error.category().exit_code(), 20, "{error:?}");
            let value = error.value().unwrap();
            assert!(value.to_string().contains("deadline_ms"), "{value}");
        }
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_analyze_prove_replay_and_monitor_before_admission() {
        use crate::command::{
            self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
        };
        use fsl_foundation::{Setting, SettingName};
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("unread.json");
        let expire = |mut caller: CommandLimits| {
            caller
                .set(SettingName::Stage(Setting::EvaluationDeadlineMs), 1)
                .unwrap();
            caller
        };
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::analyze_with_limits(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::analyze()),
                &NoNegotiation,
                &cancel,
            )
        })
        .expect_err("analyze must stop before file intake");
        assert_intake_stop(error, &path, "analyze");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::prove_with_limits(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::prove()),
                &NoNegotiation,
                &cancel,
            )
        })
        .expect_err("prove must stop before file intake");
        assert_intake_stop(error, &path, "prove");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::replay_with_limits_and_cancel(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::replay()),
                &cancel,
            )
        })
        .expect_err("replay must stop before file intake");
        assert_intake_stop(error, &path, "replay");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::monitor(
                &path,
                std::iter::empty(),
                &mut |_| panic!("an expired open must not publish an event"),
                MonitorProviders {
                    negotiate: &NoNegotiation,
                    providers: Vec::new(),
                    options: &fsl_analyze::provider::ProviderOptions::default(),
                },
                RunLimits::default(),
                &expire(CommandLimits::monitor(MonitorPreparationLimits {
                    work: 1,
                    storage: 1,
                })),
                &cancel,
            )
        })
        .expect_err("monitor must stop before opening a session");
        assert_intake_stop(error, &path, "monitor");
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_compile_and_check_before_admission() {
        use crate::command::{self, CheckInputs, CompileRequest, RunLimits};
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("unread.json");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::compile_with_cancel(
                &CompileRequest {
                    limits: Some(RunLimits {
                        deadline_ms: Some(1),
                        ..RunLimits::default()
                    }),
                    ..CompileRequest::new(&path)
                },
                &cancel,
            )
        })
        .err()
        .expect("compile must stop before file intake");
        assert_intake_stop(error, &path, "package");
        let cancel = Cancel::new();
        let outcome = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::check_outcome_with_source(
                &path,
                &CheckInputs {
                    deadline_ms: 1,
                    ..CheckInputs::default()
                },
                None,
                &std::collections::BTreeMap::new(),
                &cancel,
            )
        });
        let document = outcome.document();
        assert_eq!(document.category().exit_code(), 22);
        assert_eq!(document.diagnostics()[0].code(), "cancelled");
        assert_eq!(document.diagnostics()[0].cause(), Some("deadline"));
        assert_eq!(
            document.diagnostics()[0].locus(),
            Some(&fsl_replay::OutcomeLocus::Input {
                operand: path.to_string_lossy().into_owned(),
                member: None,
                pointer: None,
            })
        );
        let outcome = crate::outcome_format::outcome_document_value(document).unwrap();
        assert_eq!(outcome["operation"], "check");
        assert!(outcome["result"].is_null(), "{outcome}");
        assert_eq!(outcome["items"], serde_json::json!([]), "{outcome}");
    }

    #[test]
    #[trace("FR-644-AC-37", "FR-853-AC-1")]
    fn fake_clock_stops_the_next_monitor_record_and_retains_the_prefix() {
        use crate::command::{
            self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
        };
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile i = \"filament.temporal.infinite-trace/v1\";\n\
             record Reading { level: Int[0, 9]; }\n\
             temporal Reaches using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 2) }\n"
        ).unwrap();
        let path = directory.path().join("monitor.json");
        std::fs::write(&path, serde_json::json!({"format":"native-monitor/1","request": {
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "clauses":[{"name":"Reaches"}], "trace":{"kind":"finite"}, "deadline_ms": 1
        }}).to_string()).unwrap();
        let cancel = Cancel::new();
        let records = [0, 2].into_iter().map(|level| {
            if level == 2 {
                super::FAKE_ELAPSED.set(Some(Duration::from_millis(2)));
            }
            Ok(serde_json::json!({"observation":{"sample":{"level":{"integer":level.to_string()}}}}).to_string().into_bytes())
        });
        let summary = super::with_fake_elapsed(Duration::ZERO, || {
            command::monitor(
                &path,
                records,
                &mut |_| {},
                MonitorProviders {
                    negotiate: &NoNegotiation,
                    providers: Vec::new(),
                    options: &fsl_analyze::provider::ProviderOptions::default(),
                },
                RunLimits::default(),
                &CommandLimits::monitor(MonitorPreparationLimits {
                    work: 16_777_216,
                    storage: 268_435_456,
                }),
                &cancel,
            )
        })
        .expect("a stopped record preserves the earlier monitor session");
        let value = summary.as_value();
        assert_eq!(summary.exit_code, 22, "{value}");
        assert_eq!(value["records"], 1, "{value}");
        assert_eq!(value["cancelled"], "deadline", "{value}");
        assert_eq!(value["clauses"][0]["settled"], false, "{value}");
    }

    /// What one function body does that makes it a deadline timer.
    #[derive(Default)]
    struct Body {
        names_deadline: bool,
        cancels: bool,
        waits: bool,
    }

    /// The functions of one source file that are deadline timers: each names
    /// `CancelCause::Deadline`, calls `.cancel(..)` and waits on a clock, in
    /// its own body or its closures. `#[cfg(test)]` and `#[test]` items are
    /// not read.
    ///
    /// Not seen: a cause that reaches the body from outside it (a parameter, a
    /// field, a constant or an imported bare `Deadline`), a timer split over
    /// two functions, and code written inside a macro's arguments. A file
    /// reached by a `#[cfg(test)] mod name;` declaration is read as any other.
    #[derive(Default)]
    struct Timers {
        body: Body,
        found: Vec<String>,
    }

    impl Timers {
        fn in_source(source: &str) -> Vec<String> {
            let mut timers = Self::default();
            timers.visit_file(&syn::parse_file(source).unwrap());
            timers.found
        }

        fn function(&mut self, name: &syn::Ident, walk: impl FnOnce(&mut Self)) {
            let outer = std::mem::take(&mut self.body);
            walk(self);
            let body = std::mem::replace(&mut self.body, outer);
            if body.names_deadline && body.cancels && body.waits {
                self.found.push(name.to_string());
            }
        }
    }

    fn is_test_only(attributes: &[syn::Attribute]) -> bool {
        attributes.iter().any(|attribute| {
            attribute.path().is_ident("test")
                || (attribute.path().is_ident("cfg")
                    && attribute
                        .parse_args::<syn::Ident>()
                        .is_ok_and(|predicate| predicate == "test"))
        })
    }

    impl<'ast> Visit<'ast> for Timers {
        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_mod(self, item);
            }
        }

        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_impl(self, item);
            }
        }

        fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_item_fn(timers, item);
                });
            }
        }

        fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_impl_item_fn(timers, item);
                });
            }
        }

        fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_trait_item_fn(timers, item);
                });
            }
        }

        fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
            let mut segments = expression.path.segments.iter().rev();
            if segments.next().is_some_and(|last| last.ident == "Deadline")
                && segments.next().is_some_and(|of| of.ident == "CancelCause")
            {
                self.body.names_deadline = true;
            }
            visit::visit_expr_path(self, expression);
        }

        fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
            self.body.cancels |= call.method == "cancel";
            self.body.waits |= ["recv_timeout", "recv_deadline", "wait_timeout"]
                .iter()
                .any(|wait| call.method == wait);
            visit::visit_expr_method_call(self, call);
        }

        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(function) = &*call.func {
                if function
                    .path
                    .segments
                    .last()
                    .is_some_and(|last| last.ident == "expire")
                {
                    self.body.names_deadline = true;
                    self.body.cancels = true;
                }
                self.body.waits |= function.path.segments.last().is_some_and(|last| {
                    ["sleep", "sleep_until", "park_timeout"]
                        .iter()
                        .any(|wait| last.ident == wait)
                });
            }
            visit::visit_expr_call(self, call);
        }
    }

    fn crate_timers(directory: &Path, found: &mut Vec<(PathBuf, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                crate_timers(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let source = std::fs::read_to_string(&path).unwrap();
                for function in Timers::in_source(&source) {
                    found.push((path.clone(), function));
                }
            }
        }
    }

    #[test]
    fn the_command_has_one_deadline_timer() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = Vec::new();
        crate_timers(&source, &mut found);
        let timer = source.join("command/analyze/deadline.rs");
        assert_eq!(found, [(timer, "start_at".to_owned())]);
    }

    #[test]
    fn the_guard_finds_a_cause_split_over_lines_or_bound_in_the_body() {
        let split = "fn split(c: &Cancel, r: Receiver<()>) {
            let _ = r.recv_timeout(WAIT);
            c.cancel(
                filament_exact::CancelCause::
                    Deadline,
            );
        }";
        assert_eq!(Timers::in_source(split), ["split"]);
        let bound = "impl T { fn bound(c: Cancel) {
            let cause = CancelCause::Deadline;
            spawn(move || { std::thread::sleep(WAIT); c.cancel(cause) });
        } }";
        assert_eq!(Timers::in_source(bound), ["bound"]);
    }

    #[test]
    fn the_guard_reads_each_production_function_by_itself() {
        let none = "
            fn stops(c: &Cancel) { c.cancel(CancelCause::Deadline) }
            fn pauses() { std::thread::sleep(WAIT) }
            fn forwards(c: &Cancel, r: Receiver<()>, cause: CancelCause) {
                let _ = r.recv_timeout(WAIT);
                c.cancel(cause)
            }
            #[test]
            fn a_test(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            #[cfg(test)]
            mod tests {
                fn helper(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            }
        ";
        assert_eq!(Timers::in_source(none), Vec::<String>::new());
    }
}
