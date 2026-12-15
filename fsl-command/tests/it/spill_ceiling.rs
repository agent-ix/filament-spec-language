// SPDX-License-Identifier: AGPL-3.0-or-later
//! The optional EN-1 ceiling through the public caller interface.

use fsl_command::command::{accepted_settings, CommandLimits, MonitorPreparationLimits, RunRoute};
use fsl_foundation::{setting::parse_operands, SettingLimits, SettingName, UsageCause};
use ix_trace_rs::trace;

const CEILING: &str = "model_check.spill_memory_ceiling_bytes";

#[trace("FR-255-AC-24", "FR-255-AC-49")]
#[test]
fn spill_ceiling_is_a_positive_optional_analyze_and_routed_monitor_setting() {
    let unknown = "model_check.spill_memory_bytes=1024";
    let refusal = parse_operands([unknown]).unwrap_err();
    assert_eq!(refusal.cause, UsageCause::UnknownSetting);
    assert_eq!(refusal.operand, unknown);

    let operand = "model_check.spill_memory_ceiling_bytes=1024";
    let parsed = parse_operands([operand]).expect("the canonical EN-1 ceiling is a setting");
    let &[(SettingName::Stage(setting), 1024)] = parsed.as_slice() else {
        panic!("expected one exact stage operand: {parsed:?}");
    };
    assert_eq!(setting.name(), CEILING);
    assert_eq!(setting.default_bound(), None);
    let zero = "model_check.spill_memory_ceiling_bytes=0";
    let refusal = parse_operands([zero]).unwrap_err();
    assert_eq!(refusal.cause, UsageCause::NotAnInteger);
    assert_eq!(refusal.operand, zero);
    let mut replay = CommandLimits::replay();
    assert!(!accepted_settings(RunRoute::Replay).contains(&parsed[0].0));
    assert_eq!(
        replay.set(parsed[0].0, parsed[0].1).unwrap_err().setting,
        parsed[0].0
    );

    let monitor = CommandLimits::monitor(MonitorPreparationLimits {
        work: 4096,
        storage: 4096,
    });
    for (route, mut caller) in [
        (RunRoute::Analyze, CommandLimits::analyze()),
        (RunRoute::Monitor, monitor),
    ] {
        let names = accepted_settings(route);
        assert_eq!(
            names.iter().filter(|name| name.name() == CEILING).count(),
            1
        );
        let before = caller.bounds();
        assert!(!before.iter().any(|(key, _)| *key == setting));
        caller.set(parsed[0].0, parsed[0].1).unwrap();
        let configured: Vec<_> = caller
            .bounds()
            .into_iter()
            .filter(|(key, _)| *key == setting)
            .collect();
        assert_eq!(configured, [(setting, 1024)]);
        let mut after = caller.bounds();
        after.retain(|(key, _)| *key != setting);
        assert_eq!(after, before);
        if route == RunRoute::Monitor {
            assert_eq!(
                caller.require_no_routed_only().unwrap_err().setting,
                parsed[0].0
            );
        }
    }
}
