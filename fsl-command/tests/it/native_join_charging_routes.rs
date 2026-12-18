// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66 at package admission, source evaluation and source settlement.
//! Each operation gets its own measured boundary with earlier stages funded.

use std::path::{Path, PathBuf};

use fsl_command::command;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const COUNTER: &[u8] = include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json");
const WIDE: u64 = 1 << 40;
const SOURCE_ID: &str = "test:charging:unit.native";

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:charging:{file}"),
        "document": "Charging", "formal_revision": 1})
}

/// The smallest bound in `1..=ceiling` for which `succeeds` holds.
fn smallest_sufficient(ceiling: u64, succeeds: impl Fn(u64) -> bool) -> u64 {
    assert!(succeeds(ceiling), "the ceiling suffices");
    let (mut low, mut high) = (0_u64, ceiling);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

/// Compile a chain of two imports and retain only its handoff.
fn compile_handoff(directory: &Path) {
    let files = [
        ("a.native", format!("{HEADER}function answer using v(): Integer pure {{ 42 }}\n")),
        ("z.native", format!("{HEADER}import \"test/a\" as a; function answer using v(): Integer pure {{ a::answer() }}\n")),
        ("unit.native", format!("{HEADER}import \"test/z\" as z; function answer using v(): Integer pure {{ z::answer() }}\n")),
    ];
    for (file, body) in &files {
        std::fs::write(directory.join(file), body).unwrap();
    }
    let libraries = json!([
        {"identity": "test/a", "source": source("a.native")},
        {"identity": "test/z", "source": source("z.native")}]);
    let compile = json!({"models": [], "program": {"source": source("unit.native")},
        "libraries": libraries,
        "handoff": {"directory": "handoff", "package_name": "charging-root",
            "native_join": {"work_units": WIDE, "storage": 1_u64 << 26}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": compile})).unwrap(),
    )
    .unwrap();
    command::compile(&command::CompileRequest::new(&path)).expect("the library program compiles");
    for (file, _) in &files {
        std::fs::remove_file(directory.join(file)).unwrap();
    }
}

/// Explicitly request no items. All artifacts, witnesses and dependency
/// joins are still admitted, and no later engine can spend the allowance.
fn analyze_request(directory: &Path) -> PathBuf {
    compile_handoff(directory);
    let request = json!({"models": [], "package": {"directory": "handoff"}, "items":[]});
    let path = directory.join("analyze.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/2", "accounting_policy":"filament.value.accounting/v2", "request": request})).unwrap(),
    )
    .unwrap();
    path
}

/// Stop at the command's admission visitor. Later engine and recording
/// operations have their own needs and cannot own this refusal.
fn admit(request: &Path, setting: Setting, bound: u64) -> Result<usize, Box<command::RunError>> {
    let mut caller = command::CommandLimits::analyze();
    assert!(caller.set_bound(Setting::ReplayInputBytes, 1 << 20));
    assert!(caller.set_bound(setting, bound));
    command::with_analyze_execution(
        request,
        command::RunLimits::default(),
        &caller,
        &crate::negotiation::Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        &filament_exact::Cancel::new(),
        |execution| execution.selection().requests().len(),
    )
}

#[trace("FR-255-AC-66")]
#[test]
fn the_package_analyze_route_native_join_is_bounded_by_each_setting() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path());
    for (setting, expected) in [
        (Setting::I2WorkUnits, "work-budget-exceeded"),
        (Setting::I2NativeJoinStorage, "logical-storage-exceeded"),
    ] {
        let need = smallest_sufficient(1 << 24, |bound| admit(&request, setting, bound).is_ok());
        assert_eq!(admit(&request, setting, need).unwrap(), 0);
        let refusal = admit(&request, setting, need - 1).unwrap_err();
        let command::RunCause::AnalyzePackage {
            code,
            cause,
            message,
            ..
        } = refusal.cause
        else {
            panic!("the native admission owns the denial: {refusal:?}");
        };
        assert_eq!(code, fsl_foundation::Code::StageLimitExceeded);
        assert_eq!(cause.as_deref(), Some(expected));
        assert!(message.contains(setting.name()), "{message}");
    }
}

/// A model plus a source record exercises both work and owned identity rows.
const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
model M = \"test/counter\";\n\
record Sample { level: Integer; }\n\
pre Space using v on M::Counter::inc { self.value < 3 }\n\
post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

fn supply_cost(
    read: &fsl_package::AdmittedPackageRead<'_>,
    limits: fsl_package::V2ReadLimits,
) -> Result<(u64, u64), fsl_package::NativeJoinFailure> {
    let mut budget = limits.native_join_budget();
    fsl_package::source_supply(read, &mut budget).map_err(|refusal| match refusal {
        fsl_package::SourceSupplyRefusal::Native(failure) => failure,
        other => panic!("incomplete source supply: {other}"),
    })?;
    Ok((budget.consumed().work, budget.consumed().storage))
}

fn check_source(
    models: &fsl_semantics::model::intake::ModelPackageInput,
) -> fsl_replay::spine::CheckedUnit {
    use fsl_replay::spine;
    let cancel = filament_exact::Cancel::new();
    let limits = command::CommandLimits::analyze().spine();
    let identity = fsl_foundation::SourceIdentity::new("agent-ix", SOURCE_ID);
    let parsed = spine::parse(
        &spine::ParseRequest {
            source: &identity,
            path: "unit.native",
            bytes: PROGRAM.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .unwrap()
    .into_value();
    let selected = spine::select(&parsed, models, limits.model, &cancel)
        .unwrap()
        .into_value();
    spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            SOURCE_ID.to_owned(),
            &selected,
            &Default::default(),
            limits,
            &cancel,
        ),
    )
    .unwrap()
    .into_value()
}

/// Fund the strict read separately. Observe the evaluation view's real
/// supplier, then bracket the source supply used by admitted settlement.
#[trace("FR-255-AC-66")]
#[test]
fn source_supply_charges_both_limits_after_the_strict_read() {
    let limits = command::CommandLimits::analyze().spine();
    let models = fsl_model_intake::package_input([COUNTER]).unwrap();
    let unit = check_source(&models);
    let package = unit.package();
    let read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(SOURCE_ID).unwrap(),
        &models,
        limits.imports,
        limits.package.emit(),
    )
    .unwrap();
    let observed = std::cell::Cell::new(None);
    let mut changed = command::CommandLimits::analyze();
    assert!(changed.set_bound(Setting::I2WorkUnits, WIDE));
    assert!(changed.set_bound(Setting::I2NativeJoinStorage, WIDE - 1));
    let observed_read = fsl_package::read_evaluation_emission(
        package,
        read.emission(),
        fsl_semantics::library::LibraryName::new(SOURCE_ID).unwrap(),
        &models,
        changed.spine().imports,
        limits.package.emit(),
        ObserveSupply {
            source: fsl_package::SourceWitnessSupplier::new(read.emission()),
            observed: &observed,
        },
    )
    .unwrap();
    observed_read.evaluation_view().expect("the witness joins");
    assert_eq!(
        observed.get(),
        Some(fsl_package::NativeJoinLimits::new(WIDE, WIDE - 1))
    );
    let measured = supply_cost(&read, limits.imports).unwrap();
    for (setting, need) in [
        (Setting::I2WorkUnits, measured.0),
        (Setting::I2NativeJoinStorage, measured.1),
    ] {
        assert!(need > 0);
        let mut caller = command::CommandLimits::analyze();
        assert!(caller.set_bound(setting, need));
        assert_eq!(
            supply_cost(&read, caller.spine().imports).unwrap(),
            measured
        );
        assert!(caller.set_bound(setting, need - 1));
        let refusal = supply_cost(&read, caller.spine().imports).unwrap_err();
        let limit = refusal
            .limit()
            .expect("the native owner attaches a typed denial");
        assert_eq!(limit.setting(), setting);
        assert_eq!(limit.configured_bound(), need - 1);
        assert_eq!(limit.actual(), u128::from(need));
    }
}

/// Inspect the budget the evaluation view actually hands its supplier.
/// The supplier builds the ordinary identity witness and pays for it on
/// this budget. An earlier strict read has a separate work allowance.
struct ObserveSupply<'a> {
    source: fsl_package::SourceWitnessSupplier,
    observed: &'a std::cell::Cell<Option<fsl_package::NativeJoinLimits>>,
}

impl fsl_package::EvaluationWitnessSupplier for ObserveSupply<'_> {
    fn supply(
        &self,
        admitted: &filament_contract_model::CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<fsl_package::EvaluationWitnesses, fsl_package::WitnessSupplyFailure> {
        let supplied = self.source.supply(admitted, budget)?;
        assert!(budget.consumed().work > 0);
        assert!(budget.consumed().storage > 0);
        self.observed
            .set(Some(fsl_package::NativeJoinLimits::from_budget(budget)));
        Ok(supplied)
    }
}
