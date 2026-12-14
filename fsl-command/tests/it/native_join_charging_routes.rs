// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66 through `analyze` over a program with library dependencies,
//! the fixture whose supply, bare and dependency joins charge native work and
//! storage. The package route reads a compiled handoff directory; the source
//! route compiles the same program.

use std::path::{Path, PathBuf};

use fsl_command::command;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const COUNTER: &[u8] = include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json");
const WIDE: u64 = 1 << 40;
/// The exit of the fixture's refuted `LibraryBound` claim: every item settled.
const SETTLED: u8 = 10;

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

/// `0` and every power of two up to `2^20`.
fn grid() -> impl Iterator<Item = u64> {
    std::iter::once(0).chain((0..=20).map(|power| 1_u64 << power))
}

/// A program importing a library that imports a library, with two timed claims
/// over the Counter model, compiled to a `handoff` package. The returned
/// `analyze.json` selects the compiled package (sources deleted) when
/// `package`, else the program and its libraries.
fn analyze_request(directory: &Path, package: bool) -> PathBuf {
    let unit = format!(
        "{HEADER}profile paths = \"filament.temporal.infinite-trace/v1\";\n\
        import \"test/z\" as z;\n\
        model M = \"test/counter\";\n\
        pre Space using v on M::Counter::inc {{ self.value < 3 }}\n\
        post Inc using v on M::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
        temporal Bounded using paths over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= 3) }}\n\
        temporal LibraryBound using paths over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= z::answer() - 40) }}\n"
    );
    let files = [
        ("a.native", format!("{HEADER}record A {{ level: Integer; }} function answer using v(): Integer pure {{ 42 }}\n")),
        ("z.native", format!("{HEADER}import \"test/a\" as a; function answer using v(): Integer pure {{ a::answer() }}\n")),
        ("unit.native", unit),
    ];
    for (file, body) in &files {
        std::fs::write(directory.join(file), body).unwrap();
    }
    std::fs::write(directory.join("counter.json"), COUNTER).unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": source("counter.json")}]);
    let libraries = json!([
        {"identity": "test/a", "source": source("a.native")},
        {"identity": "test/z", "source": source("z.native")}]);
    let compile = json!({"models": models, "program": {"source": source("unit.native")},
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
    let start = json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": "contracts", "identity": "counter-start"},
        "observation": "current", "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "counter-start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "counter", "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": "0"}}}]}]});
    std::fs::write(
        directory.join("start.json"),
        serde_json::to_vec(&start).unwrap(),
    )
    .unwrap();
    let selection = if package {
        std::fs::remove_dir_all(directory.join("handoff/sources")).ok();
        for (file, _) in &files {
            std::fs::remove_file(directory.join(file)).unwrap();
        }
        json!({"package": {"directory": "handoff"}})
    } else {
        json!({"program": {"source": source("unit.native")}, "libraries": libraries})
    };
    let mut request = json!({"models": models, "documents": [{"file": "start.json"}],
        "items": [{"claim": "LibraryBound"}, {"claim": "Bounded"}]});
    for (member, value) in selection.as_object().unwrap() {
        request[member] = value.clone();
    }
    let path = directory.join("analyze.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": request})).unwrap(),
    )
    .unwrap();
    path
}

/// The analyze exit and document under the caller limit `setting=bound`.
fn analyze_under(request: &Path, setting: Setting, bound: u64) -> (u8, Value) {
    let mut caller = command::CommandLimits::analyze();
    assert!(caller.set_bound(Setting::ReplayInputBytes, 1 << 20));
    assert!(
        caller.set_bound(setting, bound),
        "analyze exposes {}",
        setting.name()
    );
    match command::analyze_with_limits(
        request,
        command::RunLimits::default(),
        &caller,
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    ) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(
                    &error.outcome_document(fsl_replay::Operation::Analyze),
                )
                .unwrap(),
            )
            .unwrap(),
        ),
    }
}

/// FR-255-AC-66: on the package route of `analyze` the caller's two settings
/// bound the native join of the compiled handoff. Wide, every item settles;
/// under a short bound the run stops at the join with `stage_limit_exceeded`,
/// the cause naming the denied charge (`work-budget-exceeded` or
/// `logical-storage-exceeded`) and the denial carrying its setting and bound.
/// The diagnostic holds both only as text, never as `details`.
#[trace("FR-255-AC-66")]
#[test]
fn the_package_analyze_route_native_join_is_bounded_by_each_setting() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path(), true);
    for (setting, cause, spelling) in [
        (Setting::I2WorkUnits, "work-budget-exceeded", "I2WorkUnits"),
        (
            Setting::I2NativeJoinStorage,
            "logical-storage-exceeded",
            "I2NativeJoinStorage",
        ),
    ] {
        assert_eq!(analyze_under(&request, setting, WIDE).0, SETTLED);
        let denied: Vec<_> = grid()
            .filter_map(|bound| {
                let (exit, document) = analyze_under(&request, setting, bound);
                let diagnostic = document["diagnostics"][0].clone();
                (exit == 22 && diagnostic["cause"] == cause).then_some((bound, diagnostic))
            })
            .collect();
        assert!(
            !denied.is_empty(),
            "{}: a bound the join denies",
            setting.name()
        );
        for (bound, diagnostic) in denied {
            assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{diagnostic}");
            let message = diagnostic["message"].as_str().unwrap();
            assert!(
                message.contains(&format!("setting: {spelling}, configured_bound: {bound},")),
                "{}: bound {bound}: {message}",
                setting.name()
            );
        }
    }
}

/// FINDING (observed): on the package route of `analyze` the measured need of
/// either setting passes, but one unit below it is not a native-join denial.
/// The join itself is funded; the settlement stage then runs out and the
/// outcome is exit 30 `internal-failure` at S8 with no diagnostic, one item
/// `failed`, naming neither setting nor bound. Not AC-66 evidence.
#[test]
fn the_package_analyze_route_one_unit_short_of_the_need_is_an_unnamed_internal_failure() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path(), true);
    for setting in [Setting::I2WorkUnits, Setting::I2NativeJoinStorage] {
        let need = smallest_sufficient(1 << 24, |bound| {
            analyze_under(&request, setting, bound).0 == SETTLED
        });
        let (exit, short) = analyze_under(&request, setting, need - 1);
        assert_eq!(exit, 30, "{}: {short}", setting.name());
        assert_eq!(short["category"], "internal-failure", "{}", setting.name());
        assert_eq!(short["last_stage"], "S8", "{}", setting.name());
        assert_eq!(short["diagnostics"], json!([]), "{}", setting.name());
        assert_eq!(
            short["aggregate"]["gaps"][1]["result"],
            "failed",
            "{}: {short}",
            setting.name()
        );
    }
}

/// FINDING (observed): a program with library dependencies never reaches the
/// admitted-package settlement on the source route of `analyze` (the gates
/// `selects_only_admitted_families` and `selects_only_timed_claims` in
/// `fsl-command/src/command/analyze.rs` require no source packages), so
/// `i2.native_join_storage` is charged nowhere there: it passes at 0 and at
/// the wide bound. `i2.work_units` is denied only by the compiled-package
/// admission, `resource_exhausted` at S4 with no setting, bound or detail.
/// The same program through the package route needs far more of either.
#[test]
fn the_source_analyze_route_of_a_library_program_never_reaches_the_native_join_budget() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_request(directory.path(), false);
    assert_eq!(
        analyze_under(&request, Setting::I2NativeJoinStorage, 0).0,
        SETTLED,
        "storage 0 settles every item"
    );
    assert_eq!(
        analyze_under(&request, Setting::I2NativeJoinStorage, WIDE).0,
        SETTLED
    );
    let need = smallest_sufficient(1 << 24, |bound| {
        analyze_under(&request, Setting::I2WorkUnits, bound).0 == SETTLED
    });
    let (exit, short) = analyze_under(&request, Setting::I2WorkUnits, need - 1);
    assert_eq!(exit, 22, "{short}");
    assert_eq!(short["last_stage"], "S4", "{short}");
    let diagnostic = &short["diagnostics"][0];
    assert_eq!(diagnostic["code"], "resource_exhausted", "{short}");
    assert_eq!(diagnostic["cause"], Value::Null, "{short}");
    assert_eq!(diagnostic["details"], Value::Null, "{short}");
    assert_eq!(
        diagnostic["message"],
        "the package the run compiled is not admitted: resource_exhausted"
    );
}
