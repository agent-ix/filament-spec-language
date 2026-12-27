// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_exact::CancelCause;
use fsl_analyze::semantic_mutation::{
    run_bounded_with_windows, MutationWindow, MutationWindowProvider, PreparedMutationWindows,
    WindowFault, WindowProgress, WindowReply,
};
use fsl_command::semantic_mutation::CudaMutationWindows;
use fsl_eval::execution::PrepareLimits;

use super::*;

fn accelerated<'p>(
    request: BoundedCampaign<'p>,
    provider: &mut impl MutationWindowProvider,
    campaign_limits: CampaignLimits,
) -> CampaignReport<'p> {
    let bounds = Bounds::new(default_value_limits(), Cancel::new());
    let storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    run_bounded_with_windows(
        request,
        &Jit,
        provider,
        CampaignResources {
            bounds: &bounds,
            storage: &storage,
            limits: campaign_limits,
            workers: 4,
        },
    )
    .unwrap()
}

fn assert_native_parity(cpu: &CampaignReport<'_>, proposals: &CampaignReport<'_>) {
    assert_eq!(proposals.original, cpu.original);
    assert_eq!(proposals.domain, cpu.domain);
    assert_eq!(proposals.original_rows, cpu.original_rows);
    assert_eq!(proposals.original_stop, cpu.original_stop);
    assert_eq!(proposals.mutants, cpu.mutants);
    assert_eq!(proposals.distinguishable, cpu.distinguishable);
    assert_eq!(proposals.detected, cpu.detected);
    assert_eq!(proposals.sensitivity, cpu.sensitivity);
    assert_eq!(proposals.work.admitted, cpu.work.admitted);
    assert_eq!(proposals.work.native_calls, cpu.work.native_calls);
    assert_eq!(proposals.work.committed, cpu.work.committed);
}

#[test]
#[ignore = "requires a working CUDA device"]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn cuda_checked_signed_matrix_matches_cpu_with_unsupported_entry_fallback() {
    let signed = Domain { first: -5, last: 5 };
    let scenario = Scenario::with_domain(signed, "x <= 0", &["x <= 2", "x > 0", "x < 1", "x = 0"]);
    let mutants = scenario.variants();
    let fixed = [
        FixedCase {
            ordinal: 1,
            expected: true,
        },
        FIXED[1],
        FIXED[2],
    ];
    let cpu = run(scenario.request(&mutants, &fixed), &Jit, 4, limits()).unwrap();
    let proposals = accelerated(
        scenario.request(&mutants, &fixed),
        &mut CudaMutationWindows::new(4 * 8),
        limits(),
    );
    assert_native_parity(&cpu, &proposals);
    assert_eq!(proposals.original_rows, 11);
    assert_eq!(
        proposals.mutants[0]
            .semantic
            .mutant_only
            .as_ref()
            .unwrap()
            .input,
        1
    );
    assert_eq!(
        proposals.mutants[1]
            .semantic
            .original_only
            .as_ref()
            .unwrap()
            .input,
        -5
    );
    assert_eq!(
        proposals.mutants[1]
            .fixed
            .original_only
            .as_ref()
            .unwrap()
            .input,
        -4
    );
    assert_eq!(proposals.mutants[2].disposition, Disposition::Equivalent);
    assert_eq!(proposals.work.committed, 55);
    assert_eq!(proposals.work.executed, 55);
    assert_eq!(proposals.work.submitted, 44);
    assert_eq!(proposals.work.accelerated, 44);
    assert_eq!(proposals.work.submission_unknown, 0);
    assert_eq!(proposals.work.execution_unknown, 0);
}

#[test]
#[trace("FR-1075-AC-1")]
fn workspace_refusal_falls_back_before_any_cuda_dispatch() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    let cpu = run(scenario.request(&mutants, &FIXED), &Jit, 4, limits()).unwrap();
    let proposals = accelerated(
        scenario.request(&mutants, &FIXED),
        &mut CudaMutationWindows::new(0),
        limits(),
    );
    assert_native_parity(&cpu, &proposals);
    assert_eq!(proposals.work.executed, 22);
    assert_eq!(proposals.work.submitted, 0);
    assert_eq!(proposals.work.accelerated, 0);
}

struct DecliningProvider<'a> {
    attempts: usize,
    limits: Vec<PrepareLimits>,
    storage: Option<&'a StorageBudget>,
    reserved_on_attempt: Vec<u64>,
}

impl MutationWindowProvider for DecliningProvider<'_> {
    type Prepared = TestPredicate;

    fn prepare(
        &mut self,
        _: Predicate<'_>,
        _: Domain,
        _: usize,
        limits: &PrepareLimits,
        _: &Cancel,
    ) -> Result<Option<Self::Prepared>, WindowFault> {
        self.attempts += 1;
        self.limits.push(*limits);
        if let Some(storage) = self.storage {
            self.reserved_on_attempt.push(storage.reserved_bytes());
        }
        Ok(None)
    }
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn declined_provider_preparation_keeps_cpu_compile_budget_and_evidence() {
    let scenario = Scenario::new(&["x <= 3"]);
    let mutants = scenario.variants();
    let ceilings = limits();
    let bounded = CampaignLimits {
        compile_steps: 2 * ceilings.prepare.compile_steps,
        ..ceilings
    };
    let cpu = run(scenario.request(&mutants, &FIXED), &Jit, 4, bounded).unwrap();
    let mut provider = DecliningProvider {
        attempts: 0,
        limits: Vec::new(),
        storage: None,
        reserved_on_attempt: Vec::new(),
    };
    let proposals = accelerated(scenario.request(&mutants, &FIXED), &mut provider, bounded);

    assert_native_parity(&cpu, &proposals);
    assert_eq!(proposals.mutants, cpu.mutants);
    assert_eq!(proposals.original_rows, cpu.original_rows);
    assert_eq!(proposals.work.preparations, 2);
    assert_eq!(proposals.work.provider_preparations, 2);
    assert_eq!(provider.attempts, 2);
    assert_eq!(provider.limits, vec![ceilings.prepare; 2]);
    assert_eq!(
        proposals.mutants[0]
            .semantic
            .original_only
            .as_ref()
            .unwrap()
            .input,
        4
    );
    assert_eq!(
        proposals.mutants[0]
            .fixed
            .original_only
            .as_ref()
            .unwrap()
            .input,
        5
    );
    assert_eq!(proposals.mutants[0].suite, SuiteDisposition::Detected);
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn provider_scratch_denial_keeps_exact_cpu_storage_admission() {
    let scenario = Scenario::new(&["x <= 3"]);
    let mutants = scenario.variants();
    let ceilings = limits();
    let bounded = CampaignLimits {
        compile_steps: 2 * ceilings.prepare.compile_steps,
        ..ceilings
    };
    let measurement_storage = StorageBudget::new(StorageClass::Retained, 64 * 1024 * 1024);
    let mut measurement = DecliningProvider {
        attempts: 0,
        limits: Vec::new(),
        storage: Some(&measurement_storage),
        reserved_on_attempt: Vec::new(),
    };
    let measured = run_bounded_with_windows(
        scenario.request(&mutants, &FIXED),
        &Jit,
        &mut measurement,
        CampaignResources {
            bounds: &Bounds::new(default_value_limits(), Cancel::new()),
            storage: &measurement_storage,
            limits: bounded,
            workers: 4,
        },
    )
    .unwrap();
    assert_eq!(measurement.attempts, 2);
    assert_eq!(measured.work.provider_preparations, 2);
    let provider_bytes = 2 * 4 * std::mem::size_of::<u32>() as u64;
    let exact_cpu_storage = measurement.reserved_on_attempt[0] - provider_bytes;
    assert_eq!(
        measurement.reserved_on_attempt,
        vec![exact_cpu_storage + provider_bytes; 2]
    );

    let cpu_storage = StorageBudget::new(StorageClass::Retained, exact_cpu_storage);
    let cpu = run_bounded(
        scenario.request(&mutants, &FIXED),
        &Jit,
        CampaignResources {
            bounds: &Bounds::new(default_value_limits(), Cancel::new()),
            storage: &cpu_storage,
            limits: bounded,
            workers: 4,
        },
    )
    .unwrap();
    let provider_storage = StorageBudget::new(StorageClass::Retained, exact_cpu_storage);
    let mut provider = DecliningProvider {
        attempts: 0,
        limits: Vec::new(),
        storage: Some(&provider_storage),
        reserved_on_attempt: Vec::new(),
    };
    let proposals = run_bounded_with_windows(
        scenario.request(&mutants, &FIXED),
        &Jit,
        &mut provider,
        CampaignResources {
            bounds: &Bounds::new(default_value_limits(), Cancel::new()),
            storage: &provider_storage,
            limits: bounded,
            workers: 4,
        },
    )
    .unwrap();

    assert_native_parity(&cpu, &proposals);
    assert_eq!(proposals.mutants, cpu.mutants);
    assert_eq!(proposals.work.preparations, 2);
    assert_eq!(proposals.work.provider_preparations, 0);
    assert_eq!(provider.attempts, 0);
}

#[derive(Clone, Copy)]
enum Damage {
    None,
    Truncate,
    Malformed,
    Forge,
    RefuseDispatch,
    UnknownExecution,
    Cancel,
}

struct TestProvider {
    next: usize,
    damage: Damage,
}

struct TestPredicate {
    threshold: i64,
    damage: Option<Damage>,
}

impl MutationWindowProvider for TestProvider {
    type Prepared = TestPredicate;

    fn prepare(
        &mut self,
        _: Predicate<'_>,
        _: Domain,
        _: usize,
        _: &PrepareLimits,
        _: &Cancel,
    ) -> Result<Option<Self::Prepared>, WindowFault> {
        let original = self.next == 0;
        self.next += 1;
        Ok(Some(TestPredicate {
            threshold: if original { 5 } else { 7 },
            damage: (!original).then_some(self.damage),
        }))
    }
}

impl PreparedMutationWindows for TestPredicate {
    fn propose(&mut self, window: MutationWindow, cancel: &Cancel) -> WindowReply {
        use WindowProgress::{All, Unknown};

        let second = window.ordinals.start == 4;
        let mut words: Vec<u32> = window
            .ordinals
            .map(|ordinal| u32::from(window.domain.input(ordinal).unwrap() <= self.threshold))
            .collect();
        let mut submission = All;
        let mut execution = All;
        let result = match self.damage.filter(|_| second) {
            Some(Damage::Truncate) => {
                words.pop();
                Ok(words)
            }
            Some(Damage::Malformed) => {
                words[3] = 2;
                Ok(words)
            }
            Some(Damage::Forge) => {
                words[3] = 0;
                Ok(words)
            }
            Some(Damage::RefuseDispatch) => {
                submission = WindowProgress::None;
                execution = WindowProgress::None;
                Err(WindowFault::Dispatch)
            }
            Some(Damage::UnknownExecution) => {
                execution = Unknown;
                Err(WindowFault::Dispatch)
            }
            Some(Damage::Cancel) => {
                cancel.cancel(CancelCause::Requested);
                submission = Unknown;
                execution = Unknown;
                Err(WindowFault::Cancelled(CancelCause::Requested))
            }
            Some(Damage::None) | None => Ok(words),
        };
        WindowReply {
            submission,
            execution,
            result,
        }
    }
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn valid_window_respects_native_replay_budget_and_verified_prefix() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    let constrained = CampaignLimits {
        native_calls: 20,
        ..limits()
    };
    let cpu = run(scenario.request(&mutants, &FIXED), &Jit, 4, constrained).unwrap();
    let proposals = accelerated(
        scenario.request(&mutants, &FIXED),
        &mut TestProvider {
            next: 0,
            damage: Damage::None,
        },
        constrained,
    );
    assert_native_parity(&cpu, &proposals);
    let mutant = &proposals.mutants[0];
    assert_eq!(mutant.stop.as_ref().unwrap().ordinal, Some(6));
    assert_eq!(
        mutant.stop.as_ref().unwrap().cause,
        CampaignStop::NativeCalls
    );
    assert_eq!(mutant.verified_rows, 6);
    assert!(mutant.semantic.mutant_only.is_none());
    assert_eq!(proposals.work.executed, 19);
    assert_eq!(proposals.work.native_calls, 19);
    assert_eq!(proposals.work.committed, 17);
}

#[test]
#[trace("FR-1075-AC-1", "FR-1075-AC-2")]
fn invalid_window_cannot_publish_an_earlier_witness_or_fixed_row() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    for (damage, fault) in [
        (
            Damage::Truncate,
            WindowFault::Length {
                expected: 4,
                actual: 3,
            },
        ),
        (Damage::Malformed, WindowFault::Word { offset: 3 }),
        (Damage::Forge, WindowFault::Disagreement { ordinal: 7 }),
    ] {
        let report = accelerated(
            scenario.request(&mutants, &FIXED),
            &mut TestProvider { next: 0, damage },
            limits(),
        );
        let mutant = &report.mutants[0];
        let stop = mutant.stop.as_ref().unwrap();
        assert_eq!(stop.ordinal, Some(4));
        assert_eq!(stop.cause, CampaignStop::Window(fault));
        assert_eq!(mutant.verified_rows, 4);
        assert_eq!(mutant.fixed_rows, 1);
        assert!(mutant.semantic.mutant_only.is_none());
        assert_eq!(mutant.suite, SuiteDisposition::Incomplete);
        assert_eq!(report.sensitivity, None);
        assert_eq!(report.work.committed, 15);
        assert_eq!(report.work.executed, 19);
        assert_eq!(report.work.native_calls, 19);
    }
}

#[test]
#[trace("FR-1075-AC-1")]
fn dispatch_and_cancellation_keep_actual_work_separate_from_unknown_work() {
    let scenario = Scenario::new(&["x <= 7"]);
    let mutants = scenario.variants();
    let dispatch = || CampaignStop::Window(WindowFault::Dispatch);
    for (damage, cause, submitted, submission_unknown, execution_unknown, native) in [
        (Damage::RefuseDispatch, dispatch(), 15, 0, 0, 19),
        (Damage::UnknownExecution, dispatch(), 19, 0, 4, 19),
        (
            Damage::Cancel,
            CampaignStop::Cancelled(CancelCause::Requested),
            15,
            4,
            4,
            15,
        ),
    ] {
        let report = accelerated(
            scenario.request(&mutants, &FIXED),
            &mut TestProvider { next: 0, damage },
            limits(),
        );
        let stop = report.mutants[0].stop.as_ref().unwrap();
        assert_eq!(stop.ordinal, Some(4));
        assert_eq!(stop.cause, cause);
        assert_eq!(report.work.attempted, 19);
        assert_eq!(report.work.committed, 15);
        assert_eq!(report.work.executed, 15);
        assert_eq!(report.work.submitted, submitted);
        assert_eq!(report.work.submission_unknown, submission_unknown);
        assert_eq!(report.work.execution_unknown, execution_unknown);
        assert_eq!(report.work.native_calls, native);
    }
}
