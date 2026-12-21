// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-218-AC-17 (TC-2978): each protocol decision refusal names its
//! offending item by its typed cause (the declared decision name and slot,
//! or the undeclared owner) at the item's span, and the FR-865 text line
//! shows that name and the span's path, line and column.

use std::path::{Path, PathBuf};

use fsl_command::command::{self, CheckInputs};
use fsl_inspect::{render_outcome, RenderForm};
use fsl_replay::RenderLimits;
use ix_trace_rs::trace;
use serde_json::Value;

#[test]
#[trace("FR-895-AC-57", "FR-531-AC-30")]
fn recording_latched_native_denial_performs_no_allocation_or_new_charge() {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
    use fsl_analyze::protocol_analysis::recording::RecordingAllowanceProbe;
    use fsl_foundation::Setting;
    use fsl_package_base::{NativeJoinCause, NativeJoinFailure, NativeRowError};
    use std::error::Error;

    let _ = allocation_counter::measure(|| {});
    let mut measured_totals = [(0, 0); 2];
    for (index, (kind, paid, attempt, later_kind)) in [
        (
            NativeJoinChargeKind::Work,
            2,
            2,
            NativeJoinChargeKind::Storage,
        ),
        (
            NativeJoinChargeKind::Storage,
            5,
            3,
            NativeJoinChargeKind::Work,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let probe = RecordingAllowanceProbe::new(3, 7);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(7),
            form: "recording-package-metadata",
        };
        probe.charge(kind, paid, locus).unwrap();
        let first = probe.charge(kind, attempt, locus).unwrap_err();
        let before = probe.snapshot();
        assert_eq!(before.first_denial.unwrap().kind, kind);
        assert_eq!(before.first_denial.unwrap().amount, attempt);
        assert_eq!(before.first_denial_locus, Some(locus));
        assert_eq!(
            (before.work_consumed, before.storage_consumed),
            match kind {
                NativeJoinChargeKind::Work => (2, 0),
                NativeJoinChargeKind::Storage => (0, 5),
            }
        );

        let (setting, bound, actual, cause) = match kind {
            NativeJoinChargeKind::Work => (Setting::I2WorkUnits, 3, 4, "work-budget-exceeded"),
            NativeJoinChargeKind::Storage => (
                Setting::I2NativeJoinStorage,
                7,
                8,
                "logical-storage-exceeded",
            ),
        };
        assert!(first.is_limit());
        assert_eq!(first.code().code(), "stage_limit_exceeded");
        let native = first.native_join().expect("first native budget refusal");
        assert_eq!(native.setting(), Some(setting));
        let limit = native
            .limit()
            .expect("first refusal has a stage diagnostic");
        assert_eq!(limit.setting(), setting);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), actual);
        assert_eq!(
            limit.catalog_code(),
            CatalogCode::new("stage_limit_exceeded", cause)
        );
        let source = first
            .source()
            .and_then(|source| source.downcast_ref::<NativeJoinFailure>())
            .expect("first refusal keeps its concrete native source");
        assert!(std::ptr::eq(source, native));
        let row = source
            .source()
            .and_then(|source| source.downcast_ref::<NativeRowError>())
            .expect("first refusal keeps its concrete row source");
        let NativeJoinCause::Rows(retained_row) = native.native() else {
            panic!("first refusal exposes the original native row");
        };
        assert!(std::ptr::eq(row, retained_row));
        assert_eq!(row.denied(), before.first_denial);
        assert_eq!(row.configured_bound(), Some(bound));
        assert_eq!(row.locus(), Some(locus));

        let mut later = None;
        let measured = allocation_counter::measure(|| {
            later = Some(probe.charge(
                later_kind,
                999,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(99),
                    form: "later-refused-copy",
                },
            ));
        });
        let later = later.unwrap().unwrap_err();
        assert_eq!(
            probe.snapshot(),
            before,
            "latched denial changes no ledger state"
        );
        assert_eq!(later, first, "later charge retains the first typed stop");
        assert_eq!(later.native_join(), first.native_join());
        let original_source = later
            .source()
            .unwrap()
            .downcast_ref::<fsl_package_base::NativeJoinFailure>()
            .expect("latched denial keeps its concrete native owner source");
        assert!(std::ptr::eq(original_source, later.native_join().unwrap()));
        measured_totals[index] = (measured.count_total, measured.bytes_total);
    }
    assert_eq!(
        measured_totals,
        [(0, 0), (0, 0)],
        "work then storage latched denials must allocate nothing (count, bytes)"
    );
}

#[test]
#[trace("FR-895-AC-57")]
fn recording_latched_refusal_carrier_performs_no_allocation_or_new_charge() {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use fsl_analyze::protocol_analysis::recording::{RecordingAllowanceProbe, RecordingRefusal};
    use std::error::Error;

    let _ = allocation_counter::measure(|| {});
    let mut measured_totals = [(0, 0); 2];
    for (index, (kind, paid, attempt, later_kind)) in [
        (
            NativeJoinChargeKind::Work,
            2,
            2,
            NativeJoinChargeKind::Storage,
        ),
        (
            NativeJoinChargeKind::Storage,
            5,
            3,
            NativeJoinChargeKind::Work,
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let probe = RecordingAllowanceProbe::new(3, 7);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(7),
            form: "recording-package-metadata",
        };
        probe.charge(kind, paid, locus).unwrap();
        let first = probe.charge(kind, attempt, locus).unwrap_err();
        let before = probe.snapshot();
        assert_eq!(before.first_denial.unwrap().kind, kind);
        assert_eq!(before.first_denial.unwrap().amount, attempt);
        assert_eq!(before.first_denial_locus, Some(locus));
        assert_eq!(
            (before.work_consumed, before.storage_consumed),
            match kind {
                NativeJoinChargeKind::Work => (2, 0),
                NativeJoinChargeKind::Storage => (0, 5),
            }
        );

        // The preexisting native diagnostic allocation is tracked by QSL-4800.
        // This PR's control encloses only the refusal carrier's construction.
        let later = probe
            .charge(
                later_kind,
                999,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(99),
                    form: "later-refused-copy",
                },
            )
            .unwrap_err();
        assert_eq!(
            probe.snapshot(),
            before,
            "latched denial changes no ledger state"
        );
        assert_eq!(later, first, "later charge retains the first typed stop");
        assert_eq!(later.native_join(), first.native_join());
        let original_source = later
            .source()
            .unwrap()
            .downcast_ref::<fsl_package_base::NativeJoinFailure>()
            .expect("latched denial keeps its concrete native owner source");
        assert!(std::ptr::eq(original_source, later.native_join().unwrap()));
        let native = later.native_join().unwrap().clone();
        let mut carried = None;
        let measured = allocation_counter::measure(|| {
            carried = Some(RecordingRefusal::native_denial(native));
        });
        let carried = carried.unwrap();
        assert_eq!(carried, later);
        assert_eq!(carried.native_join(), first.native_join());
        assert_eq!(probe.snapshot(), before);
        measured_totals[index] = (measured.count_total, measured.bytes_total);
    }
    assert_eq!(
        measured_totals,
        [(0, 0), (0, 0)],
        "work then storage refusal carrier construction must allocate nothing (count, bytes)"
    );
}

#[test]
#[trace("FR-895-AC-57")]
fn recording_poisoned_original_budget_returns_static_fault_without_allocation() {
    use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_analyze::protocol_analysis::recording::RecordingAllowanceProbe;
    use std::error::Error;

    let probe = RecordingAllowanceProbe::new(3, 7);
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(7),
        form: "recording-package-metadata",
    };
    probe.charge(NativeJoinChargeKind::Work, 2, locus).unwrap();
    probe.poison();
    let _ = allocation_counter::measure(|| {});

    let mut stopped = None;
    let measured = allocation_counter::measure(|| {
        stopped = Some(probe.charge(NativeJoinChargeKind::Work, 1, locus));
    });
    let refusal = stopped.unwrap().unwrap_err();
    assert!(refusal.is_fault());
    assert_eq!(
        refusal.code(),
        CatalogCode::new("runtime_invariant", "established-invariant-broken")
    );
    assert_eq!(refusal.cause(), "recording-package-original-budget");
    assert_eq!(
        refusal.to_string(),
        "runtime_invariant/established-invariant-broken: original native-join allowance is unavailable"
    );
    assert!(refusal.source().is_none());
    assert!(!refusal.header_admitted());
    assert_eq!((measured.count_total, measured.bytes_total), (0, 0));
}

/// The spine-model unit with the protocol profile and `run` as the body of
/// protocol `Decide` over `input: M::Gadget` with role `R`.
fn unit(run: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model M = \"acme/orders\";\n\
         protocol Decide using p over (input: M::Gadget) on origin {{\n\
         role R on M::Gadget;\n\
         run {run}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}\n"
    )
}

fn model() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/fixtures/spine-model.semantic-ir.json")
}

/// The check of `text`: its document, its text form and its path.
fn refuse(text: &str) -> (Value, String, String) {
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("decide.fsl");
    std::fs::write(&file, text).unwrap();
    let inputs = CheckInputs {
        models: vec![("acme/orders".to_owned(), model())],
        ..CheckInputs::default()
    };
    let outcome = command::check_outcome(&file, &inputs);
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["category"], "refusal", "{document}");
    let render_context = fsl_replay::test_support::FixtureContext::new();
    let rendered = render_outcome(
        outcome.document(),
        RenderForm::Text,
        &crate::render_sources(outcome.sources()),
        RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("the refusal renders");
    (
        document,
        rendered.value().as_str().to_owned(),
        file.to_string_lossy().into_owned(),
    )
}

/// The one-based line of the first occurrence of `needle` in `text`.
fn line_of(text: &str, needle: &str) -> usize {
    let at = text.find(needle).expect("the item is in the source");
    text[..at].matches('\n').count() + 1
}

/// Asserts the first diagnostic is `code`/`cause` at exactly `item`, that its
/// message names each of `names`, and that its text line shows the path and
/// the item's line.
fn assert_named(text: &str, item: &str, code: &str, cause: &str, names: &[&str]) {
    let (document, rendered, path) = refuse(text);
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], code, "{document}");
    assert_eq!(diagnostic["cause"], cause, "{document}");
    let start = diagnostic["locus"]["start"]
        .as_u64()
        .expect("a region start") as usize;
    let end = diagnostic["locus"]["end"].as_u64().expect("a region end") as usize;
    assert_eq!(&text[start..end], item, "{diagnostic}");
    let message = diagnostic["message"].as_str().expect("a message");
    for name in names {
        assert!(
            message.to_lowercase().contains(&name.to_lowercase()),
            "{message} names {name}"
        );
    }
    let line = format!("{path}:{}:", line_of(text, item));
    let shown = rendered
        .lines()
        .find(|shown| shown.starts_with(&line))
        .unwrap_or_else(|| panic!("a text line at {line}: {rendered}"));
    for name in names {
        assert!(
            shown.to_lowercase().contains(&name.to_lowercase()),
            "{shown} names {name}"
        );
    }
}

/// FR-218-AC-17: the `over` read, the unlisted fact read and the undeclared
/// owner each refuse at the item, named by declared name and slot, and the
/// text form shows that name and location.
#[test]
#[trace("TC-2978", "FR-218-AC-17")]
fn each_protocol_refusal_names_its_subject() {
    let over = unit(
        "sequence Main { choice Pick by R visible () { \
         case big when { input.code > 0 } sequence Big { } \
         case small when { not (input.code > 0) } sequence Small { } } }",
    );
    assert_named(
        &over,
        "input.code",
        "ill_typed",
        "operator-ineligible",
        &["Pick", "guard"],
    );

    let unlisted = unit(
        "sequence Main { event Seen by R as (seen: Boolean) { true }; \
         choice Pick by R visible () { \
         case yes when { seen } sequence Yes { } \
         case no when { not seen } sequence No { } } }",
    );
    assert_named(
        &unlisted,
        "seen",
        "wrong_snapshot",
        "wrong-observation",
        &["Pick", "seen"],
    );

    let owner = unit(
        "sequence Main { choice Pick by Nobody visible () { \
         case yes when { true } sequence Yes { } \
         case no when { false } sequence No { } } }",
    );
    assert_named(
        &owner,
        "Nobody",
        "missing_declaration",
        "missing-name",
        &["Nobody"],
    );
}
