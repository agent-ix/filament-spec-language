// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66 at package admission, source evaluation and source settlement.
//! Each operation gets its own measured boundary with earlier stages funded.

use std::path::{Path, PathBuf};

use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_command::command;
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay_base::test_support::FixtureContext;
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
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": compile})).unwrap(),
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
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": request})).unwrap(),
    )
    .unwrap();
    path
}

/// Stop at the command's admission visitor. Later engine and recording
/// operations have their own needs and cannot own this refusal.
fn admit(request: &Path, bound: u64) -> Result<usize, Box<command::RunError>> {
    let mut caller = command::CommandLimits::analyze();
    assert!(caller.set_bound(Setting::ReplayInputBytes, 1 << 20));
    assert!(caller.set_bound(Setting::I2NativeJoinStorage, bound));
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
fn the_package_analyze_route_native_join_obeys_its_storage_bound() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path());
    let need = smallest_sufficient(1 << 24, |bound| admit(&request, bound).is_ok());
    assert_eq!(admit(&request, need).unwrap(), 0);
    let refusal = admit(&request, need - 1).unwrap_err();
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
    assert_eq!(cause.as_deref(), Some("logical-storage-exceeded"));
    assert!(message.contains(Setting::I2NativeJoinStorage.name()), "{message}");
}

/// A model plus a source record exercises owned identity rows.
const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.value.complete/v1\";\n\
model M = \"test/counter\";\n\
record Sample { level: Integer; }\n\
pre Space using v on M::Counter::inc { self.value < 3 }\n\
post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

fn supply_under_storage(
    read: &fsl_package::AdmittedPackageRead<'_>,
    limits: fsl_package::V2ReadLimits,
    bound: u64,
) -> Result<(), fsl_package::NativeJoinFailure> {
    let context = FixtureContext::new();
    let storage = StorageBudget::new(StorageClass::Workspace, bound);
    let mut budget = limits
        .native_join_budget()
        .with_execution(context.bounds(), &storage);
    fsl_package::source_supply(read, &mut budget)
        .map(|_| ())
        .map_err(|refusal| match refusal {
            fsl_package::SourceSupplyRefusal::Native(failure) => failure,
            other => panic!("incomplete source supply: {other}"),
        })
}

fn check_source(
    models: &fsl_semantics::model::intake::ModelPackageInput,
) -> fsl_replay::spine::CheckedUnit {
    use fsl_replay::spine;
    let cancel = filament_exact::Cancel::new();
    let context = FixtureContext::new().with_cancel(cancel.clone());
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
    let selected = spine::select(&parsed, models, limits.model, context.bounds(), context.storage())
        .unwrap()
        .into_value();
    spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            SOURCE_ID.to_owned(),
            &selected,
            &Default::default(),
            limits,
            context.bounds(),
            context.storage(),
        ),
    )
    .unwrap()
    .into_value()
}

/// Fund the strict read separately. Observe the evaluation view's real
/// supplier, then bracket the live storage required by admitted settlement.
#[trace("FR-255-AC-66")]
#[test]
fn source_supply_obeys_storage_after_the_strict_read() {
    let limits = command::CommandLimits::analyze().spine();
    let models = crate::fixture_package_input([COUNTER]).unwrap();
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
    assert!(changed.set_bound(Setting::I2NativeJoinStorage, WIDE - 1));
    let changed_limits = changed.spine().imports;
    let observed_read = fsl_package::read_evaluation_emission(
        package,
        read.emission(),
        fsl_semantics::library::LibraryName::new(SOURCE_ID).unwrap(),
        &models,
        changed_limits,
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
        Some(changed_limits.native_join_budget().storage().bound())
    );
    let need = smallest_sufficient(1 << 24, |bound| {
        match supply_under_storage(&read, limits.imports, bound) {
            Ok(()) => true,
            Err(refusal) => match refusal.stop() {
                Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    bound: configured,
                    ..
                })) if *configured == bound => false,
                _ => panic!("unexpected source supply refusal at {bound} bytes: {refusal:?}"),
            },
        }
    });
    assert!(need > 1);
    supply_under_storage(&read, limits.imports, need).expect("the measured storage fits");
    let short = supply_under_storage(&read, limits.imports, need - 1)
        .expect_err("one byte below the measured storage must stop");
    assert!(matches!(
        short.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit { bound, .. })) if *bound == need - 1
    ));
}

/// Observe the storage bound the evaluation view hands its identity supplier.
struct ObserveSupply<'a> {
    source: fsl_package::SourceWitnessSupplier,
    observed: &'a std::cell::Cell<Option<u64>>,
}

impl fsl_package::EvaluationWitnessSupplier for ObserveSupply<'_> {
    fn supply(
        &self,
        admitted: &filament_contract_model::CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<fsl_package::EvaluationWitnesses, fsl_package::WitnessSupplyFailure> {
        let supplied = self.source.supply(admitted, budget)?;
        self.observed.set(Some(budget.storage().bound()));
        Ok(supplied)
    }
}
