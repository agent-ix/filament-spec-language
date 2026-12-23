// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one classifier of how a stop ends a multi-instance model-check item
//! (FR-126 "TP-4 items"; arch rulings Q1 to Q3 on QSL-3601).

use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;

/// What a stop ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum End {
    /// The whole run: no later instance is decided. `cancel` is set for a
    /// cancellation or deadline, which overrides an earlier instance's outcome.
    Run {
        /// Whether the stop is a cancellation or a deadline.
        cancel: bool,
    },
    /// The one instance: the next instance is decided.
    Instance,
}

/// FR-126 "TP-4 items": the run-level ends are `max_states`,
/// `max_transitions`, the evaluation meter, `analysis.retained_bytes` and
/// cancellation (Q1, Q2); `max_clocks` is a property of the subject, the same
/// for every instance, so it ends the run too. Every other stop, including an
/// expansion stop that names no limit, ends its instance only (Q3).
#[implements("FR-126-AC-30", "FR-126-AC-31")]
pub fn instance_end(stop: &StopRecord) -> End {
    if fsl_foundation::stop_record::is_interruption(stop) {
        return End::Run { cancel: true };
    }
    let run_level = [
        ModelCheckLimit::MaxStates,
        ModelCheckLimit::MaxTransitions,
        ModelCheckLimit::AnalysisRetainedBytes,
        ModelCheckLimit::MaxClocks,
    ];
    if run_level
        .into_iter()
        .any(|limit| stop.setting == Some(limit.setting()))
    {
        End::Run { cancel: false }
    } else {
        End::Instance
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};

    fn reached(setting: &'static str) -> StopRecord {
        StopRecord::named_limit(StopCause::SearchLimit, setting, 1, 2, StopUnit::Count)
            .expect("a named search bound")
    }

    fn end(setting: &'static str) -> End {
        instance_end(&reached(setting))
    }

    /// The classifier alone (the engine-level assertions are in `scripted.rs`):
    /// `max_states` stops the run; the closed run-level list of
    /// FR-126 "TP-4 items" is the only list that does.
    #[test]
    fn only_the_listed_limits_end_the_run() {
        for run in [
            ModelCheckLimit::MaxStates,
            ModelCheckLimit::MaxTransitions,
            ModelCheckLimit::AnalysisRetainedBytes,
            ModelCheckLimit::MaxClocks,
        ] {
            assert_eq!(end(run.setting()), End::Run { cancel: false }, "{run:?}");
        }
        for binding in [
            ModelCheckLimit::MaxCandidates,
            ModelCheckLimit::MaxAutomatonStates,
        ] {
            assert_eq!(end(binding.setting()), End::Instance, "{binding:?}");
        }
    }

    /// The classifier alone: a cancellation ends the run and overrides.
    #[test]
    fn a_cancellation_ends_the_run_and_overrides() {
        let cancelled = StopRecord::from_kernel(
            filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested,
            },
            "model.check",
        )
        .expect("cancellation is a stop");
        assert_eq!(instance_end(&cancelled), End::Run { cancel: true });
    }

    /// Arch Q3: an expansion stop with no named limit ends its instance.
    #[test]
    fn a_stop_with_no_named_limit_ends_the_instance_only() {
        assert_eq!(instance_end(&reached("model.other")), End::Instance);
    }
}
