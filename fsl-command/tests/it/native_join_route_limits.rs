// SPDX-License-Identifier: AGPL-3.0-or-later
//! A value synthesis uses the same native budget from checked-package
//! admission through the final supply join.

use std::collections::BTreeMap;
use std::path::Path;

use fsl_command::command::{self, RequestOverrides, RunRequest};
use fsl_foundation::{Setting, SourceIdentity};
use fsl_package::{BarePackage, BareSupply, Emission, NativeJoinFailure, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const NAME: &str = "test:route-limits";
const PICK: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    type Digit = Int[0, 9];\n\
    synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };\n";

fn run_under(
    request: &Path,
    setting: Setting,
    bound: u64,
) -> Result<command::RunResult, Box<command::RunError>> {
    let limits = BTreeMap::from([(setting, bound)]);
    command::run(&RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(request, &crate::negotiation::Fr290)
    })
}

/// Mirror the synthesis pass up to the point where the command converts
/// the typed supply denial to a clause request error. An earlier refusal
/// must fail the test, even if it names the same setting.
fn supply(emission: &Emission, limits: V2ReadLimits) -> Result<(u64, u64), NativeJoinFailure> {
    let mut budget = limits.native_join_budget();
    let evidence = fsl_package::checked_package_evidence(&Default::default(), &BTreeMap::new())
        .expect("no dependencies");
    let bytes = emission.package().bytes();
    let admitted = fsl_package::admit_checked_package_with_catalog(
        bytes,
        &evidence,
        &Default::default(),
        limits,
        &mut budget,
    )
    .expect("the checked package admits");
    let identities =
        fsl_package::identity_rows(emission, &admitted, &mut budget).expect("identity rows");
    let equality =
        fsl_package::equality_witness(emission, &admitted, &mut budget).expect("equality rows");
    BarePackage::new(&admitted)
        .with_canonical_bytes(bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )?;
    Ok((budget.consumed().work, budget.consumed().storage))
}

#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_the_native_join_budget_of_synthesis() {
    let directory = tempfile::tempdir().unwrap();
    let unit = directory.path().join("unit.native");
    std::fs::write(&unit, PICK).unwrap();
    let request = directory.path().join("run.json");
    let source = json!({"file": "unit.native", "authority": "agent-ix", "identity": NAME,
        "document": "RouteLimits", "formal_revision": 1});
    let body = json!({"format": "native-run/1", "request": {
        "models": [], "program": {"source": source}, "synthesis": {"declaration": "Pick"}
    }});
    std::fs::write(&request, body.to_string()).unwrap();

    let compiled = fsl_replay::compile_package(fsl_replay::CompileRequest::new(
        fsl_replay::CompileUnit {
            source: SourceIdentity::new("agent-ix", NAME),
            package_name: NAME.to_owned(),
            path: unit.to_str().unwrap(),
            bytes: PICK.as_bytes(),
        },
        &Default::default(),
        &Default::default(),
        Default::default(),
        Default::default(),
    ))
    .expect("Pick compiles");
    let limits = fsl_replay::spine::SpineLimits::default().imports;
    let emission = compiled.emission();
    let (work, storage) = supply(emission, limits).expect("the supply joins");
    for (setting, need) in [
        (Setting::I2WorkUnits, work),
        (Setting::I2NativeJoinStorage, storage),
    ] {
        assert!(need > 0, "{setting:?} must be charged");
        let at = |bound| {
            let mut adjusted = limits;
            if setting == Setting::I2WorkUnits {
                adjusted.work = bound;
            } else {
                adjusted.storage = bound;
            }
            supply(emission, adjusted)
        };
        assert_eq!(at(need).unwrap(), (work, storage));
        let denial = at(need - 1).expect_err("the supply join must refuse");
        let limit = denial.limit().expect("a typed native denial");
        assert_eq!(limit.setting(), setting);
        assert_eq!(limit.configured_bound(), need - 1);
        assert_eq!(limit.actual(), u128::from(need));

        let result = run_under(&request, setting, need).expect("the measured allowance suffices");
        assert_eq!(result.exit_code, 0);
        let document: Value = serde_json::from_str(&result.value.to_string()).unwrap();
        assert_eq!(document["synthesis"]["status"], "candidate");
        let short = run_under(&request, setting, need - 1).expect_err("one below the supply need");
        let command::RunCause::ClauseRequest { member, reason } = &short.cause else {
            panic!("{setting:?}: {:?}", short.cause);
        };
        assert_eq!(member, "synthesis");
        assert!(
            reason.starts_with("/request/synthesis: package admission:"),
            "{reason}"
        );
        let envelope = short.value().expect("a refusal envelope");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert_eq!(envelope["stage"], "request", "{envelope}");
    }
}
