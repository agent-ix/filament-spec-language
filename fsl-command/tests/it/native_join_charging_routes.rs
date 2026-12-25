// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66 at package admission, source evaluation and source settlement.
//! Each operation gets its own measured boundary with earlier stages funded.

use std::path::{Path, PathBuf};

use filament_exact::{Cancel, PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_command::checked_handoff::{self, CheckedHandoffRequest, Corpus};
use fsl_command::{command, package_inputs};
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;
use serde_json::json;

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const COUNTER: &[u8] = include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json");
const SOURCE_ID: &str = "test:charging:unit.native";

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
    checked_handoff::write(
        &CheckedHandoffRequest {
            emit: package_inputs::Request {
                source: directory.join("unit.native"),
                package_name: "charging-root".to_owned(),
                models: Vec::new(),
                libraries: vec![
                    ("test/a".to_owned(), directory.join("a.native")),
                    ("test/z".to_owned(), directory.join("z.native")),
                ],
                execution_points: None,
                temporal_selections: Vec::new(),
                out: None,
            },
            corpus: Corpus::None,
            bounds: filament_exact::Bounds::new(
                fsl_replay_base::limits::default_value_limits(),
                filament_exact::Cancel::new(),
            ),
            storage: StorageBudget::new(StorageClass::Builder, 1 << 26),
        },
        &directory.join("handoff"),
    )
    .expect("the library program compiles to a handoff");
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
    admit_under(request, &[(Setting::I2NativeJoinStorage, bound)])
}

fn admit_under(request: &Path, bounds: &[(Setting, u64)]) -> Result<usize, Box<command::RunError>> {
    let mut caller = command::CommandLimits::analyze();
    assert!(caller.set_bound(Setting::ReplayInputBytes, 1 << 20));
    for (setting, bound) in bounds {
        assert!(caller.set_bound(*setting, *bound), "{}", setting.name());
    }
    command::with_analyze_execution(
        request,
        command::RunLimits::default(),
        &caller,
        &mut crate::negotiation::Fr290,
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
    let assert_storage_refusal = |refusal: &command::RunError| {
        let command::RunCause::AnalyzePackage {
            code,
            cause,
            message,
            ..
        } = &refusal.cause
        else {
            panic!("the native admission owns the denial: {refusal:?}");
        };
        assert_eq!(*code, fsl_foundation::Code::StageLimitExceeded);
        assert_eq!(cause.as_deref(), Some("logical-storage-exceeded"));
        assert!(
            message.contains(Setting::I2NativeJoinStorage.name()),
            "{message}"
        );
    };
    let need = smallest_sufficient(1 << 24, |bound| match admit(&request, bound) {
        Ok(selections) => {
            assert_eq!(selections, 0);
            true
        }
        Err(refusal) => {
            assert_storage_refusal(&refusal);
            false
        }
    });
    assert_eq!(admit(&request, need).unwrap(), 0);
    let refusal = admit(&request, need - 1).unwrap_err();
    assert_storage_refusal(&refusal);
}

/// The strict read and the witness joins each have their own storage owner:
/// either setting at zero denies its own work and names itself, however large
/// the other is.
#[trace("FR-255-AC-16", "FR-255-AC-66")]
#[test]
fn each_i2_storage_setting_denies_its_own_work_while_the_other_is_large() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path());
    let settings = [Setting::I2ReadStorageBytes, Setting::I2NativeJoinStorage];
    for (denied, large) in [(settings[0], settings[1]), (settings[1], settings[0])] {
        let refusal = admit_under(&request, &[(denied, 0), (large, 1 << 28)])
            .expect_err("a zero bound denies the first charge");
        let document = refusal
            .value()
            .expect("the refusal has a document")
            .to_string();
        assert!(
            document.contains(denied.name()) || refusal.to_string().contains(denied.name()),
            "{}: {document}",
            denied.name()
        );
        assert!(
            !document.contains(large.name()),
            "{} is not exhausted: {document}",
            large.name()
        );
    }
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
    bound: u64,
) -> Result<(), fsl_package::NativeJoinFailure> {
    let context = FixtureContext::new();
    let storage = StorageBudget::new(StorageClass::Workspace, bound);
    fsl_package::source_supply(read, context.bounds(), &storage)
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
    let selected = spine::select(
        &parsed,
        models,
        limits.model,
        context.bounds(),
        context.storage(),
    )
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

/// Fund the strict read separately, then bracket the live storage required
/// by the real source supplier during admitted settlement.
#[trace("FR-255-AC-66")]
#[test]
fn source_supply_obeys_storage_after_the_strict_read() {
    let limits = command::CommandLimits::analyze().spine();
    let models = crate::fixture_package_input([COUNTER]).unwrap();
    let unit = check_source(&models);
    let package = unit.package();
    let source_storage = 1 << 26;
    let read_limits = limits.imports.with_storage(source_storage);
    let read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(SOURCE_ID).unwrap(),
        &models,
        read_limits,
        limits.package.emit(),
    )
    .expect("the strict source package read succeeds");
    assert_eq!(read.effective_limits().storage, source_storage);
    let (bounds, storage) = read.effective_limits().execution_resources(&Cancel::new());
    read.evaluation_view(&bounds, &storage)
        .expect("the source witness joins");
    let need = smallest_sufficient(1 << 24, |bound| match supply_under_storage(&read, bound) {
        Ok(()) => true,
        Err(refusal) => match refusal.stop() {
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: configured, ..
            })) if *configured == bound => false,
            _ => panic!("unexpected source supply refusal at {bound} bytes: {refusal:?}"),
        },
    });
    assert!(need > 1);
    supply_under_storage(&read, need).expect("the measured storage fits");
    let short = supply_under_storage(&read, need - 1)
        .expect_err("one byte below the measured storage must stop");
    assert!(matches!(
        short.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit { bound, .. })) if *bound == need - 1
    ));
}
