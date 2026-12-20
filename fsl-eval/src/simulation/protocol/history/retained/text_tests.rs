// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real native Text storage ownership through the original retention walk.

use filament_exact::{
    admit_text, text_from_str, Bounds, Cancel, Outcome, StorageBudget, StorageClass, Text,
    TextProfile, TextProvenance, TextType, Value, ValueLimits,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;
use ix_trace_rs::trace;

const LIMITS: ValueLimits = ValueLimits {
    integer_bits: 100_000,
    decimal_digits: 100_000,
    scale_expansion: 100_000,
    text_input_bytes: 100_000,
    text_scalars: 100_000,
    normalized_scalars: 100_000,
    unit_edges: 100_000,
    value_occurrences: 100_000,
};

// The ordinary input's actual native constructor is separate from the
// diagnostic copy/retention owner under test. No input bytes are transferred
// into that owner's ledger by the fixture.
fn native_text(profile: TextProfile, runtime: bool) -> Text {
    let kind = TextType::new(0, 100, profile).expect("native text bounds");
    let bounds = Bounds::new(LIMITS, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Builder, 1 << 20);
    let completed = if runtime {
        text_from_str("e\u{301}", &kind, &bounds, &storage)
    } else {
        let payload = crate::simulation::protocol::history::test_kit::text_payload(
            "e\u{301}",
            Some(r#""e\u0301""#),
        );
        admit_text(&payload, &kind, &bounds, &storage)
    };
    let Outcome::Completed(text) = completed else {
        panic!("the original native kernel admits the fixture");
    };
    assert_eq!(text.payload().as_str(), "e\u{301}");
    let expected = if profile == TextProfile::Nfc {
        "é"
    } else {
        "e\u{301}"
    };
    assert_eq!(text.retained(), expected);
    assert_eq!(
        text.retained_storage().is_some(),
        !runtime || profile == TextProfile::Nfc
    );
    text
}

fn owned_text_bytes(text: &Text) -> u64 {
    let provenance = match text.payload().provenance() {
        TextProvenance::SourceLiteral(spelling) => spelling.len(),
        TextProvenance::Runtime => 0,
    };
    u64::try_from(
        text.payload().as_str().len() + text.retained_storage().map_or(0, str::len) + provenance,
    )
    .expect("finite fixture")
}

use super::{LogicalValueRetention, ProjectionStop};

fn retained_bytes(value: &Value, bound: u64) -> (Result<(), ProjectionStop>, u64) {
    let cancel = Cancel::new();
    let owner = DiagnosticBudget::new(bound, LIMITS, &cancel);
    let result = LogicalValueRetention::new(&owner).retain(value);
    (result, owner.usage().retained_bytes)
}

#[trace("FR-226-AC-13")]
#[test]
fn native_text_retention_counts_only_original_owned_buffers() {
    let (baseline, overhead) = retained_bytes(&Value::Boolean(false), 100_000);
    baseline.expect("original root/worklist overhead");
    for profile in [
        TextProfile::BinaryUtf8,
        TextProfile::UnicodeScalars,
        TextProfile::Nfc,
    ] {
        for runtime in [false, true] {
            let text = native_text(profile, runtime);
            let expected = overhead + owned_text_bytes(&text);
            let (result, actual) = retained_bytes(&Value::Text(text), expected);
            result.expect("the exact original owned lengths fit");
            assert_eq!(actual, expected, "profile={profile:?}, runtime={runtime}");
        }
    }
}

#[trace("FR-226-AC-13")]
#[test]
fn native_text_retention_preserves_original_denial_and_input() {
    let (baseline, overhead) = retained_bytes(&Value::Boolean(false), 100_000);
    baseline.expect("original root/worklist overhead");
    for profile in [TextProfile::UnicodeScalars, TextProfile::Nfc] {
        for runtime in [false, true] {
            let text = native_text(profile, runtime);
            let expected = overhead + owned_text_bytes(&text);
            let original = Value::Text(text);
            let (result, actual) = retained_bytes(&original, expected - 1);
            assert!(matches!(result,
                Err(ProjectionStop::Owned(BudgetStop::Limit(stop)))
                if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, expected - 1, u128::from(expected))));
            assert!(actual < expected);
            let Value::Text(text) = &original else {
                panic!("original native Text")
            };
            assert_eq!(text.payload().as_str(), "e\u{301}");
            assert_eq!(
                text.retained(),
                if profile == TextProfile::Nfc {
                    "é"
                } else {
                    "e\u{301}"
                }
            );
            let (retry, actual) = retained_bytes(&original, expected);
            retry.expect("identical native input remains available to a separately funded run");
            assert_eq!(actual, expected);
        }
    }
}
