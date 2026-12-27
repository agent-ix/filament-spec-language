// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real package-bound scalar carrier resource boundaries.

use super::{Admission, ReferenceResources};
use filament_exact::{
    Bounds, Cancel, CancelCause, Stop, StorageBudget, StorageClass, StorageLease, ValueLimits,
};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::cell::RefCell;

fn limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 16,
        scale_expansion: 1 << 16,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 10,
        value_occurrences: 1 << 20,
    }
}

/// Finite route resources for scalar carrier fixtures.
struct Budget {
    bounds: Bounds,
    storage: StorageBudget,
    held: RefCell<Option<StorageLease>>,
}

impl Budget {
    fn new(storage: usize) -> Self {
        Self::under(storage, Cancel::new())
    }

    fn under(storage: usize, cancel: Cancel) -> Self {
        Self {
            bounds: Bounds::new(limits(), cancel),
            storage: StorageBudget::new(StorageClass::Builder, storage as u64),
            held: RefCell::new(None),
        }
    }

    /// Bytes this budget's admission holds.
    fn spent_storage(&self) -> u64 {
        self.held.borrow().as_ref().map_or(0, StorageLease::bytes)
    }

    fn admission(&self) -> Admission<'_> {
        Admission::new(&self.bounds, &self.storage, &self.held)
    }

    fn resources(&self) -> ReferenceResources<'_> {
        ReferenceResources::new(&self.bounds, &self.storage)
    }
}

#[trace("FR-1059-AC-4")]
#[test]
fn canonical_result_member_stays_funded_through_typed_admission() {
    let frame = br#"{"outcome":{"type":"integer","value":"1"}}"#;
    let document = filament_canonical::read(frame, frame.len() as u64).unwrap();
    let outcome = document.root().get("outcome").unwrap();
    let funded = Budget::new(1 << 20);
    let decoded = super::with_admitted_json_member(outcome, funded.resources(), |node| {
        assert!(funded.storage.live() > 0);
        assert_eq!(node, &json!({"type": "integer", "value": "1"}));
        node["value"].as_str().unwrap().parse::<i64>().unwrap()
    })
    .unwrap();
    assert_eq!(decoded, 1);
    assert_eq!(funded.storage.live(), 0);

    let empty = Budget::new(0);
    let refusal = super::with_admitted_json_member(outcome, empty.resources(), |_| {
        panic!("an unfunded result never reaches typed admission")
    });
    assert!(refusal.is_err());
    assert_eq!(empty.storage.live(), 0);
}

#[trace("FR-1059-AC-4")]
#[test]
fn native_leaf_spelling_stays_funded_for_its_original_reader() {
    let text = r#"["filament.native-result-leaf/v1","stop",["cancelled","requested"]]"#;
    let document = filament_canonical::read(text.as_bytes(), text.len() as u64).unwrap();
    let funded = Budget::new(1 << 20);
    let read = super::with_canonical_member_text(
        document.root(),
        text.len() as u64,
        funded.resources(),
        |observed| {
            assert_eq!(observed, text);
            assert!(funded.storage.live() >= text.len() as u64);
            observed.len()
        },
    );
    assert_eq!(read.unwrap(), text.len());
    assert_eq!(funded.storage.live(), 0);
    let denied: Result<(), ModelKeyError> = super::with_canonical_member_text(
        document.root(),
        text.len() as u64 - 1,
        funded.resources(),
        |_| panic!("an overlong leaf never reaches its reader"),
    );
    assert!(denied.is_err());
    assert_eq!(funded.storage.live(), 0);
}

#[trace("FR-1059-AC-3")]
#[test]
fn owned_exact_leaf_emits_a_nested_value_instead_of_quoted_json() {
    use filament_canonical::{Encode, Limits, Writer};

    let text = r#"["filament.native-result-leaf/v1","stop",["cancelled","requested"]]"#;
    let funded = Budget::new(1 << 20);
    let value = filament_exact::JsonObject::from_json_text(text, &funded.bounds, &funded.storage)
        .unwrap();
    let original = funded.storage.live();
    let mut bytes = Vec::new();
    let mut writer = Writer::new(&mut bytes, Limits::new(1 << 10));
    writer.begin_array().unwrap();
    super::with_exact_leaf_member(&value, 1 << 10, funded.resources(), |node| {
        assert!(funded.storage.live() > original);
        node.encode_into(&mut writer).unwrap();
    })
    .unwrap();
    assert_eq!(funded.storage.live(), original);
    writer.end_array().unwrap();
    writer.finish().unwrap();
    assert_eq!(bytes, format!("[{text}]").into_bytes());
}

/// The least byte allowance under which `succeeds` holds, found by search.
fn least_storage(succeeds: impl Fn(usize) -> bool) -> usize {
    let mut high = 1_usize;
    while !succeeds(high) {
        high *= 2;
        assert!(high < 1 << 30, "no storage allowance admits the call");
    }
    let mut low = 0_usize;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

#[trace("FR-895-AC-57", "FR-895-AC-58")]
#[test]
fn written_native_json_integer_boundaries_admit_exact_digits_before_construction() {
    use filament_canonical::{Limits, Node};
    let limit = 1_i64 << 53;
    for integer in [-limit, -limit + 1, -1, 0, limit - 1, limit] {
        // The actual original integer writer, not an arbitrary text input,
        // establishes the source representation before the measured boundary.
        let bytes = filament_canonical::to_vec(&integer, Limits::new(128)).unwrap();
        let document = filament_canonical::read(&bytes, 128).unwrap();
        let Node::Number(number) = document.root().node() else {
            panic!("integer writer emits a number")
        };
        let text = integer.to_string();
        let digits = text.len();
        let exact = Budget::new(digits);
        let actual = exact.admission().json_written_integer(number).unwrap();
        assert_eq!(actual.as_str(), text);
        assert_eq!(
            exact.spent_storage(),
            digits as u64,
            "only actual owned digit bytes, no parser private growth tariff"
        );
        let storage_short = Budget::new(digits - 1);
        assert!(matches!(
            storage_short.admission().json_written_integer(number),
            Err(ModelKeyError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
        ));
        assert_eq!(
            storage_short.spent_storage(),
            0,
            "number construction follows its full digit reservation"
        );
    }
    assert!(
        filament_canonical::to_vec(&(limit + 1), Limits::new(128)).is_err(),
        "original integer writer refuses beyond its exact bound"
    );
    let fractional = filament_canonical::to_vec(&1.25_f64, Limits::new(128)).unwrap();
    let document = filament_canonical::read(&fractional, 128).unwrap();
    let Node::Number(number) = document.root().node() else {
        panic!("number")
    };
    let budget = Budget::new(1000);
    assert!(matches!(
        budget.admission().json_written_integer(number),
        Err(ModelKeyError::Unsupported(
            "native-written integral JSON number"
        ))
    ));
    assert_eq!(
        budget.spent_storage(),
        0,
        "unsupported numeric source stops before number allocation"
    );
    for untrusted in ["9007199254740993", "1e2", "-0"] {
        let document = filament_canonical::read(untrusted.as_bytes(), 128).unwrap();
        let Node::Number(number) = document.root().node() else {
            panic!("number")
        };
        let budget = Budget::new(1000);
        assert!(
            matches!(
                budget.admission().json_written_integer(number),
                Err(ModelKeyError::Unsupported(
                    "native-written integer spelling"
                ))
            ),
            "no rounded/respelt untrusted number becomes output"
        );
    }
}

const RECORDING_HINT_IDENTITY: filament_semantic_value::identity_limits::IdentityLimits =
    filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: 1_000_000,
    };

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_preserve_exact_original_families_and_safe_new_integer() {
    let text = r#"{"numbers":[9007199254740993,1.50,-0,1e+40,-2.125e-30],"new":2}"#;
    let original: Value = serde_json::from_str(text).expect("owned original numbers");
    // serde_json's original owned Number keeps the authored -0 spelling.
    // Candidate wire must follow that immutable owner's actual serialization.
    let serialized = serde_json::to_string(&original).expect("original produced serialization");
    assert_eq!(original["numbers"][2].as_number().unwrap().as_str(), "-0");
    let candidate = serialized.replace("\"new\":2", "\"new\":3");
    let document = filament_canonical::read(candidate.as_bytes(), u64::MAX)
        .expect("one original canonical document");
    let budget = Budget::new(1_000_000);
    let actual = super::materialize_recording_document_with_budget(
        &document,
        &original,
        budget.resources(),
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|error| panic!("exact original lexical number hints: {error:?}"));
    for (index, expected) in ["9007199254740993", "1.50", "-0", "1e+40", "-2.125e-30"]
        .iter()
        .enumerate()
    {
        assert_eq!(
            actual["numbers"][index]
                .as_number()
                .expect("owned number")
                .as_str(),
            *expected
        );
    }
    assert_eq!(
        actual["new"]
            .as_number()
            .expect("safe independently materialized integer")
            .as_str(),
        "3"
    );
    let unsigned: Value = serde_json::from_str(&text.replace(",-0,", ",0,"))
        .expect("owned original with an unsigned zero");
    let authored = filament_canonical::read(text.as_bytes(), u64::MAX).unwrap();
    assert!(
        matches!(
            super::materialize_recording_document_with_budget(&authored, &unsigned, budget.resources(), RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/numbers/2"
        ),
        "raw -0 cannot borrow an original owner's 0 token"
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_reject_lexical_changes_and_foreign_array_positions() {
    let original: Value = serde_json::from_str(r#"{"a/b~c":[1.50,2.50]}"#).unwrap();
    for candidate in [r#"{"a/b~c":[1.50,2.500]}"#, r#"{"a/b~c":[2.50,1.50]}"#] {
        let document = filament_canonical::read(candidate.as_bytes(), u64::MAX).unwrap();
        let budget = Budget::new(1_000_000);
        match super::materialize_recording_document_with_budget(
            &document,
            &original,
            budget.resources(),
            RECORDING_HINT_IDENTITY,
        ) {
            Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) => assert_eq!(
                pointer,
                if candidate.contains("2.500]") {
                    "/a~1b~0c/1"
                } else {
                    "/a~1b~0c/0"
                }
            ),
            _ => panic!("a numeric token at another position never lends its owner"),
        }
    }
    let rounded = filament_canonical::read(b"9007199254740993", u64::MAX).unwrap();
    let budget = Budget::new(1_000_000);
    assert!(
        matches!(super::materialize_recording_document_with_budget(&rounded, &json!(0), budget.resources(), RECORDING_HINT_IDENTITY),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer.is_empty())
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_keep_storage_and_cancellation_bounds() {
    let original: Value =
        serde_json::from_str(r#"{"value":[12345678901234567890.125e+30]}"#).unwrap();
    let document =
        filament_canonical::read(br#"{"value":[12345678901234567890.125e+30]}"#, u64::MAX).unwrap();
    let storage = least_storage(|bytes| {
        let budget = Budget::new(bytes);
        super::materialize_recording_document_with_budget(
            &document,
            &original,
            budget.resources(),
            RECORDING_HINT_IDENTITY,
        )
        .is_ok()
    });
    assert!(storage > 0);
    let exact = Budget::new(storage);
    super::materialize_recording_document_with_budget(
        &document,
        &original,
        exact.resources(),
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|_| panic!("exact storage allowance admits the original value"));
    let storage_short = Budget::new(storage - 1);
    assert!(matches!(
        super::materialize_recording_document_with_budget(
            &document,
            &original,
            storage_short.resources(),
            RECORDING_HINT_IDENTITY,
        ),
        Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(record)))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let unspent = Budget::under(1_000_000, cancel);
        assert!(
            matches!(super::materialize_recording_document_with_budget(&document, &original, unspent.resources(), RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(record))) if record.cause == match cause {
                CancelCause::Requested => fsl_foundation::stop_record::StopCause::Cancelled,
                CancelCause::Deadline => fsl_foundation::stop_record::StopCause::Deadline,
            })
        );
        assert_eq!(unspent.storage.live(), 0);
    }
}

fn materialize(
    document: &filament_canonical::Document,
    original: &Value,
    storage: usize,
) -> Result<Value, super::RecordingJsonBuildError> {
    let budget = Budget::new(storage);
    super::materialize_recording_document_with_budget(
        document,
        original,
        budget.resources(),
        RECORDING_HINT_IDENTITY,
    )
}

#[test]
#[trace("FR-286-AC-26", "FR-286-AC-32", "FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_accept_actual_native_canonical_spelling_without_rounding() {
    let original: Value = serde_json::from_str(r#"{"a":1.50,"b":0.0000001,"c":1}"#).unwrap();
    // This is the exact owner NativeResult::to_bytes calls, not serde's spelling.
    let produced = fsl_foundation::canonical_json::encode_value(&original).unwrap();
    assert_eq!(produced, br#"{"a":1.5,"b":1e-7,"c":1}"#);
    for candidate in [
        produced.as_slice(),
        br#"{"a":1.5,"b":1e-7,"c":2}"#.as_slice(),
    ] {
        let document = filament_canonical::read(candidate, u64::MAX).unwrap();
        let actual = materialize(&document, &original, 1_000_000)
            .unwrap_or_else(|error| panic!("original canonical scalar correspondence: {error:?}"));
        assert_eq!(actual["a"].as_number().unwrap().as_str(), "1.50");
        assert_eq!(actual["b"].as_number().unwrap().as_str(), "0.0000001");
        assert_eq!(
            actual["c"],
            if candidate == produced.as_slice() {
                json!(1)
            } else {
                json!(2)
            }
        );
    }
    let document = filament_canonical::read(&produced, u64::MAX).unwrap();
    let storage = least_storage(|bytes| materialize(&document, &original, bytes).is_ok());
    assert!(storage > 0);
    assert!(matches!(
        materialize(&document, &original, storage - 1),
        Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(record)))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    let unsafe_original: Value = serde_json::from_str(r#"{"a":9007199254740993}"#).unwrap();
    assert!(matches!(
        fsl_foundation::canonical_json::encode_value(&unsafe_original),
        Err(fsl_foundation::canonical_json::CanonicalJsonError::UnsafeInteger { .. })
    ));
    let rounded = filament_canonical::read(br#"{"a":9007199254740992}"#, u64::MAX).unwrap();
    assert!(matches!(materialize(&rounded, &unsafe_original, 1_000_000),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/a"));
    let unrelated =
        filament_canonical::read(br#"{"a":1.5,"b":1e-7,"c":2,"d":0.33}"#, u64::MAX).unwrap();
    assert!(matches!(materialize(&unrelated, &original, 1_000_000),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/d"));
}
