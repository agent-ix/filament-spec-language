// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-901: the Check operation over an FCD-authored spec artifact inventory.

use std::path::PathBuf;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use fsl_foundation::source_map::{Layout, Segment, SourceMap};
use fsl_foundation::{Setting, Source, SourceIdentity, Span};
use ix_trace_rs::trace;

use super::{check_fences, CheckLimits, FenceArtifact, FenceCheckRequest, FilamentFenceCheckCause};

const ROOT: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences"
);
const SPEC: &[u8] =
    b"---\norg: fixture\nname: domain\ntitle: Account test bundle\n---\n# Account test bundle\n";
const ACCOUNT_PREFIX: &str = "---\nid: account\ntitle: Account\nobject: entity\ntype: entity\nname: Account\n---\n# Account\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| account_id | Integer | 1 | identity |\n| verified | Boolean | 1 | |\n| suspended | Boolean | 1 | |\n| first_order | Integer | 0..1 | |\n| suspended_at | Integer | 0..1 | |\n\n## Invariants\n\n";
const MODULE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences/modules/fixture-domain"
);

struct Entry {
    path: String,
    bytes: Vec<u8>,
}

fn account(clauses: &[(&str, &str)], crlf: bool) -> Entry {
    let mut text = ACCOUNT_PREFIX.to_owned();
    for (id, expression) in clauses {
        text.push_str(&format!("### {id}\n\n```filament\n{expression}\n```\n\n"));
    }
    if crlf {
        text = text.replace('\n', "\r\n");
    }
    Entry {
        path: "spec/functional/account.md".to_owned(),
        bytes: text.into_bytes(),
    }
}

fn inventory(account: Entry, tier: Option<Entry>) -> Vec<Entry> {
    let mut entries = vec![Entry {
        path: "spec/spec.md".to_owned(),
        bytes: SPEC.to_vec(),
    }];
    entries.push(account);
    if let Some(tier) = tier {
        entries.push(tier);
    }
    entries
}

fn tier() -> Entry {
    Entry {
        path: "spec/functional/tier.md".to_owned(),
        bytes: b"---\nid: tier\ntitle: Tier\nobject: enumeration\ntype: enumeration\nname: Tier\n---\n# Tier\n\n## Values\n\n| Value | Description |\n|-------|-------------|\n| Standard | Standard tier |\n| Gold | Gold tier |\n".to_vec(),
    }
}

fn run(
    entries: &[Entry],
    limits: CheckLimits,
    cancel: &Cancel,
) -> Result<super::FenceReport, fsl_foundation::diagnostic::StageFailure<FilamentFenceCheckCause>> {
    let artifacts: Vec<_> = entries
        .iter()
        .map(|entry| FenceArtifact {
            path: &entry.path,
            bytes: &entry.bytes,
            identity: SourceIdentity::new("test", format!("ix://test/{}", entry.path)),
        })
        .collect();
    let module_roots = [PathBuf::from(MODULE)];
    let intake_artifacts: Vec<_> = entries
        .iter()
        .map(|entry| fsl_model_intake::ArtifactInput {
            path: &entry.path,
            bytes: &entry.bytes,
        })
        .collect();
    let admitted = fsl_model_intake::package_input_from_inventory(
        std::path::Path::new(ROOT),
        &intake_artifacts,
        &module_roots,
        limits.spine.model.intake.input_bytes,
        cancel,
    )
    .map_err(|failure| match failure {
        fsl_model_intake::InventoryPackageFailure::InputLimit(limit) => {
            fsl_foundation::diagnostic::StageFailure::Limit(limit)
        }
        fsl_model_intake::InventoryPackageFailure::Cancelled(cause) => {
            fsl_foundation::diagnostic::StageFailure::Cancelled(cause)
        }
        failure => {
            fsl_foundation::diagnostic::StageFailure::Refused(FilamentFenceCheckCause::Intake {
                code: fsl_foundation::Code::InvalidModelBinding,
                detail: failure.to_string(),
            })
        }
    })?;
    let metadata = admitted
        .artifacts
        .iter()
        .map(|(path, artifact)| {
            (
                path.clone(),
                super::FenceArtifactMetadata {
                    id: artifact.id.clone(),
                },
            )
        })
        .collect();
    let request = FenceCheckRequest {
        inventory: &artifacts,
        package: &admitted.input,
        artifacts: &metadata,
        alias: "Accounts",
    };
    check_fences::<fsl_package::UseEmissionBudget>(&request, limits, cancel).map(|staged| staged.into_value())
}

fn clauses() -> Vec<(&'static str, &'static str)> {
    vec![
        (
            "first_order_requires_verification",
            "present(self.first_order) implies self.verified",
        ),
        (
            "suspension_has_timestamp",
            "self.suspended = present(self.suspended_at)",
        ),
    ]
}

#[test]
#[trace("TC-901", "FR-355-AC-1", "FR-355-AC-2", "FR-355-AC-6")]
fn accepted_and_refused_invariants_are_reported_in_order_deterministically() {
    let mut valid_clauses = clauses();
    let valid = inventory(account(&valid_clauses, false), None);
    let first = run(&valid, CheckLimits::default(), &Cancel::new()).expect("valid inventory");
    assert_eq!(first.fences.len(), 2);
    assert!(
        first
            .fences
            .iter()
            .all(|fence| fence.category == Category::Success && fence.diagnostics.is_empty()),
        "successful fence results had unexpected diagnostics: {:#?}",
        first.fences
    );

    valid_clauses.extend([
        ("verified_is_not_optional", "present(self.verified)"),
        ("account_id_is_not_boolean", "self.account_id"),
        ("unknown_nickname", "self.nickname"),
        ("truncated_expression", "self.suspended and"),
    ]);
    let invalid = inventory(account(&valid_clauses, false), None);
    let report = run(&invalid, CheckLimits::default(), &Cancel::new()).expect("fence results");
    let repeated = run(&invalid, CheckLimits::default(), &Cancel::new()).expect("same report");
    assert_eq!(report, repeated);
    assert_eq!(report.fences.len(), 6);
    assert!(
        report.fences[..2]
            .iter()
            .all(|fence| fence.diagnostics.is_empty()),
        "valid fences had unexpected diagnostics: {:#?}",
        &report.fences[..2]
    );
    let errors = report.fences[2..]
        .iter()
        .map(|fence| {
            let diagnostic = &fence.diagnostics[0].diagnostic;
            (diagnostic.code(), diagnostic.cause())
        })
        .collect::<Vec<_>>();
    assert_eq!(
        errors,
        [
            ("ill_typed", Some("type-mismatch")),
            ("ill_typed", Some("non-boolean-root")),
            ("ill_typed", Some("type-mismatch")),
            ("invalid_syntax", Some("unexpected-token")),
        ]
    );
    assert!(report.fences[2..]
        .iter()
        .all(|fence| fence.diagnostics[0].diagnostic.locus().is_some_and(|locus| {
            matches!(locus, crate::OutcomeLocus::Located { file, span } if file == "spec/functional/account.md" && span.start.line == fence.first_line)
        })), "refusal lacks translated artifact path/line: {:#?}", &report.fences[2..]);

    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    assert!(matches!(
        run(&invalid, CheckLimits::default(), &cancelled),
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(_))
    ));
}

#[test]
#[trace("FR-355-AC-10")]
fn obsolete_only_and_mixed_clause_fences_refuse_the_whole_inventory() {
    for language in [
        "quire",
        "fsl",
        "Filament",
        "QUIRE",
        "",
        "unknown",
        "acme:",
        ":tla",
        "acme:tla:extra",
    ] {
        for mixed in [false, true] {
            let mut artifact = account(&[("obsolete", "true")], false);
            let text = String::from_utf8(artifact.bytes).expect("authored UTF-8");
            let mut text = text.replace("```filament", &format!("```{language}"));
            if mixed {
                text.push_str("\n### current\n\n```filament\ntrue\n```\n");
            }
            artifact.bytes = text.into_bytes();
            let error = run(
                &inventory(artifact, None),
                CheckLimits::default(),
                &Cancel::new(),
            )
            .expect_err("an obsolete clause language prevents the whole report");
            let fsl_foundation::diagnostic::StageFailure::Refused(cause) = error else {
                panic!("obsolete language must be a typed refusal");
            };
            assert_eq!(cause.code(), fsl_foundation::Code::InvalidModelBinding);
        }
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-3")]
fn enumeration_references_are_checked_against_the_bundle() {
    let mut source_clauses = clauses();
    source_clauses.push((
        "enumeration_reference",
        "self.verified implies Accounts::tier::Gold = Accounts::tier::Gold",
    ));
    source_clauses.push((
        "enum_sequence_query",
        "let tiers: Sequence<Accounts::tier>[1, 1] = sequence[Accounts::tier::Gold] in size(filter(x in tiers: true)) = 1",
    ));
    source_clauses.push(("unsupported_object_navigation", "deref(self).verified"));
    let entries = inventory(account(&source_clauses, false), Some(tier()));
    let report = run(&entries, CheckLimits::default(), &Cancel::new()).expect("inventory intake");
    assert_eq!(report.fences.len(), 5);
    assert!(
        report.fences[..2]
            .iter()
            .all(|fence| fence.diagnostics.is_empty()),
        "valid account fences had unexpected diagnostics: {:#?}",
        &report.fences[..2]
    );
    assert_eq!(report.fences[2].category, Category::Success);
    assert!(report.fences[2].diagnostics.is_empty());
    assert_eq!(report.fences[3].category, Category::Success);
    assert!(report.fences[3].diagnostics.is_empty());

    let Some(diagnostic) = report.fences[4].diagnostics.first() else {
        panic!(
            "expected unsupported object navigation: {:#?}",
            report.fences[4]
        );
    };
    let diagnostic = &diagnostic.diagnostic;
    assert_eq!(
        diagnostic.code(),
        "unsupported_construct",
        "unexpected object-navigation result: {:#?}",
        report.fences[4]
    );
    assert_eq!(
        diagnostic.cause(),
        Some("expression-form"),
        "unexpected object-navigation cause: {:#?}",
        report.fences[4]
    );
}

#[test]
#[trace("TC-901", "FR-355-AC-4")]
fn multiline_refusal_maps_through_lf_and_crlf_source_maps() {
    for crlf in [false, true] {
        let source = account(&[("broken", "true implies\n  self.account_id")], crlf);
        let original = String::from_utf8(source.bytes.clone()).expect("fixture utf-8");
        let report = run(
            &inventory(source, None),
            CheckLimits::default(),
            &Cancel::new(),
        )
        .expect("source map check");
        let diagnostic = &report.fences[0].diagnostics[0].diagnostic;
        let Some(crate::OutcomeLocus::Located { file, span }) = diagnostic.locus() else {
            panic!(
                "expected original artifact coordinates, got: {:#?}",
                report.fences[0]
            );
        };
        assert_eq!(file, "spec/functional/account.md");
        let target = original.find("self.account_id").unwrap();
        let before = &original[..target];
        assert_eq!(
            span.start.line,
            before.matches('\n').count() + 1,
            "unexpected original line for {crlf:?} line endings"
        );
        assert_eq!(
            span.start.column,
            before.rsplit('\n').next().unwrap().chars().count() + 1,
            "unexpected original column for {crlf:?} line endings"
        );
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-8")]
fn failed_source_map_verification_skips_all_offset_translation() {
    let original = Source::read(
        SourceIdentity::new("test", "ix://test/original"),
        "original.md",
        b"orig",
        4,
    )
    .expect("original source");
    let body = Source::read(
        SourceIdentity::new("test", "ix://test/body"),
        "body.quire",
        b"body",
        4,
    )
    .expect("body source");
    let verification = SourceMap::verify(
        original,
        body,
        Span { start: 0, end: 4 },
        vec![Segment {
            body: Span { start: 0, end: 4 },
            original: Span { start: 0, end: 4 },
        }],
        Layout::default(),
        1,
    )
    .map(|map| vec![map]);
    assert!(
        verification.is_err(),
        "mismatched source-map bytes verified"
    );

    let translations = std::cell::Cell::new(0);
    let result = super::with_verified_fences(verification, |maps| {
        for map in maps {
            translations.set(translations.get() + 1);
            let _ = map.map_regions(map.body(), Span { start: 0, end: 1 });
        }
        Ok(())
    });
    assert!(
        result.is_err(),
        "failed map verification was not propagated"
    );
    assert_eq!(
        translations.get(),
        0,
        "offset translation ran on an unverified map"
    );
}

#[test]
#[trace("TC-901", "FR-355-AC-5")]
fn text_fences_are_ignored_and_unavailable_object_types_are_local_refusals() {
    let mut text = ACCOUNT_PREFIX.to_owned();
    text.push_str("## Notes\n\n```text\nplain prose\n```\n");
    let text_only = Entry {
        path: "spec/functional/account.md".to_owned(),
        bytes: text.into_bytes(),
    };
    assert!(run(
        &inventory(text_only, None),
        CheckLimits::default(),
        &Cancel::new(),
    )
    .expect("text-only artifact")
    .fences
    .is_empty());

    let unknown = Entry {
        path: "spec/functional/gadget.md".to_owned(),
        bytes: ACCOUNT_PREFIX
            .replace("id: account", "id: gadget")
            .replace("object: entity", "object: gadget")
            .replace(
                "## Invariants\n\n",
                "## Invariants\n\n### unknown_type\n\n```filament\ntrue\n```\n\n",
            )
            .into_bytes(),
    };
    let mut entries = inventory(account(&clauses(), false), None);
    entries.push(unknown);
    let report = run(&entries, CheckLimits::default(), &Cancel::new())
        .expect("unknown object type is local to its fence");
    assert_eq!(report.fences.len(), 3);
    assert!(report.fences[..2]
        .iter()
        .all(|fence| fence.category == Category::Success && fence.diagnostics.is_empty()));
    let diagnostic = &report.fences[2].diagnostics[0].diagnostic;
    assert_eq!(diagnostic.code(), "missing_declaration");
    assert_eq!(diagnostic.cause(), Some("missing-name"));
}

#[test]
#[trace("TC-901", "FR-355-AC-7")]
fn inventory_extraction_and_check_limits_are_whole_operation_failures() {
    let mut repeated = account(&[("duplicate", "true"), ("duplicate", "false")], false);
    repeated.path = "spec/functional/gadget.md".to_owned();
    repeated.bytes = String::from_utf8(repeated.bytes)
        .expect("fixture utf-8")
        .replace("id: account", "id: gadget")
        .replace("object: entity", "object: gadget")
        .into_bytes();
    let mut extraction_entries = inventory(account(&clauses(), false), None);
    extraction_entries.push(repeated);
    let extraction = run(&extraction_entries, CheckLimits::default(), &Cancel::new());
    assert!(
        matches!(
            &extraction,
            Err(fsl_foundation::diagnostic::StageFailure::Refused(
                FilamentFenceCheckCause::Extraction(_)
            ))
        ),
        "duplicate Quire extraction did not refuse the inventory: {extraction:#?}"
    );

    let mut duplicate = account(&clauses(), false);
    duplicate.path = "spec/functional/duplicate.md".to_owned();
    assert!(matches!(
        run(
            &inventory(account(&clauses(), false), None)
                .into_iter()
                .chain([duplicate])
                .collect::<Vec<_>>(),
            CheckLimits::default(),
            &Cancel::new(),
        ),
        Err(fsl_foundation::diagnostic::StageFailure::Refused(
            FilamentFenceCheckCause::Intake { .. }
        ))
    ));

    let mut limits = CheckLimits::default();
    limits.spine.source.tokens = 1;
    assert!(matches!(
        run(
            &inventory(account(&clauses(), false), None),
            limits,
            &Cancel::new(),
        ),
        Err(fsl_foundation::diagnostic::StageFailure::Limit(_))
    ));

    let mut intake_limited = CheckLimits::default();
    intake_limited.spine.model.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(1);
    let intake_failure = run(
        &inventory(account(&clauses(), false), None),
        intake_limited,
        &Cancel::new(),
    )
    .expect_err("inventory preflight must stop before FCD parsing");
    let fsl_foundation::diagnostic::StageFailure::Limit(limit) = intake_failure else {
        panic!("intake preflight returned the wrong whole-operation result: {intake_failure:#?}");
    };
    assert_eq!(limit.setting(), Setting::IntakeInputBytes);
}

#[test]
#[trace("TC-901", "FR-355-AC-7")]
fn cancellation_during_inventory_preflight_and_intake_is_a_typed_failure() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    // Poll 1 is the first per-artifact preflight charge; poll 3 follows Bundle intake.
    for cancel_poll in [1, 3] {
        let handle = Arc::new(OnceLock::<Cancel>::new());
        let observed_polls = Arc::new(AtomicUsize::new(0));
        let callback_handle = Arc::clone(&handle);
        let callback_polls = Arc::clone(&observed_polls);
        let cancel = Cancel::observing(move || {
            if callback_polls.fetch_add(1, Ordering::Relaxed) == cancel_poll {
                callback_handle
                    .get()
                    .expect("cancel handle installed")
                    .cancel(CancelCause::Requested);
            }
        });
        assert!(handle.set(cancel.clone()).is_ok());

        let result = run(
            &inventory(account(&clauses(), false), None),
            CheckLimits::default(),
            &cancel,
        );
        assert!(
            matches!(
                &result,
                Err(fsl_foundation::diagnostic::StageFailure::Cancelled(
                    CancelCause::Requested
                ))
            ),
            "poll {cancel_poll} did not stop inventory intake with a typed cancellation: {result:#?}"
        );
        assert_eq!(
            observed_polls.load(Ordering::Relaxed),
            cancel_poll + 1,
            "cancellation should return at the poll where it was requested"
        );
    }
}
