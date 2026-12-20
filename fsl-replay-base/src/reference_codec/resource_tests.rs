// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real package-bound scalar carrier resource boundaries.

use super::{Admission, ReferenceResources, CALLER_WORK_REFUSED};
use filament_exact::{
    Bounds, Cancel, CancelCause, Stop, StorageBudget, StorageClass, StorageLease, ValueLimits,
};
use fsl_eval::simulation::model::ModelKeyError;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::cell::{Cell, RefCell};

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

/// Finite route resources for scalar carrier fixtures: bounds, a byte owner
/// and a caller work allowance that counts what it admits.
struct Budget {
    bounds: Bounds,
    storage: StorageBudget,
    held: RefCell<Option<StorageLease>>,
    work_left: Cell<u64>,
    spent_work: Cell<u64>,
    trip: Option<Cancel>,
}

impl Budget {
    fn new(work: u64, storage: usize) -> Self {
        Self::under(work, storage, Cancel::new())
    }

    fn under(work: u64, storage: usize, cancel: Cancel) -> Self {
        Self {
            bounds: Bounds::new(limits(), cancel),
            storage: StorageBudget::new(StorageClass::Builder, storage as u64),
            held: RefCell::new(None),
            work_left: Cell::new(work),
            spent_work: Cell::new(0),
            trip: None,
        }
    }

    /// Admit `units`; a large unit count fires the trip handle, as a
    /// deadline would arrive during long work.
    fn spend(&self, units: u64) -> bool {
        let Some(left) = self.work_left.get().checked_sub(units) else {
            return false;
        };
        self.work_left.set(left);
        self.spent_work.set(self.spent_work.get() + units);
        if units >= 4_000 {
            if let Some(cancel) = &self.trip {
                cancel.cancel(CancelCause::Deadline);
            }
        }
        true
    }

    /// Bytes this budget's admission holds.
    fn spent_storage(&self) -> u64 {
        self.held.borrow().as_ref().map_or(0, StorageLease::bytes)
    }

    fn admission<'a>(&'a self, work: &'a dyn Fn(u64) -> bool) -> Admission<'a> {
        Admission::new(&self.bounds, &self.storage, &self.held, None, None).with_work(Some(work))
    }

    fn resources<'a>(&'a self, work: &'a dyn Fn(u64) -> bool) -> ReferenceResources<'a> {
        ReferenceResources::new(&self.bounds, &self.storage).with_work(work)
    }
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

#[trace("FR-895-AC-58")]
#[test]
fn admitted_native_number_clone_charges_original_spelling_before_owned_copy() {
    // Parsing creates this already-owned input before the measured clone boundary.
    let number: serde_json::Number = "123456789012345678901234567890.125e+99".parse().unwrap();
    let bytes = number.as_str().len();
    let exact = Budget::new(bytes as u64, bytes);
    let work = |units| exact.spend(units);
    let actual = exact.admission(&work).json_number_clone(&number).unwrap();
    assert_eq!(actual.as_str(), number.as_str());
    assert_eq!(exact.work_left.get(), 0);
    assert_eq!(
        (exact.spent_work.get(), exact.spent_storage()),
        (bytes as u64, bytes as u64)
    );

    let work_short = Budget::new(bytes as u64 - 1, bytes);
    let work = |units| work_short.spend(units);
    assert!(matches!(
        work_short.admission(&work).json_number_clone(&number),
        Err(ModelKeyError::Unsupported(CALLER_WORK_REFUSED))
    ));
    assert_eq!(work_short.spent_storage(), 0);
    let storage_short = Budget::new(bytes as u64, bytes - 1);
    let work = |units| storage_short.spend(units);
    assert!(matches!(
        storage_short.admission(&work).json_number_clone(&number),
        Err(ModelKeyError::Stopped(Stop::Physical(_)))
    ));
    assert_eq!(storage_short.spent_work.get(), bytes as u64);
    assert_eq!(storage_short.spent_storage(), 0);
}

#[trace("FR-895-AC-57", "FR-895-AC-58")]
#[test]
fn admitted_native_number_clone_preserves_deadline_before_storage() {
    let text = format!("1{}", "0".repeat(4_000));
    let number: serde_json::Number = text.parse().unwrap();
    let cancel = Cancel::new();
    let mut budget = Budget::under(10_000, 10_000, cancel.clone());
    budget.trip = Some(cancel);
    let work = |units| budget.spend(units);
    assert!(matches!(
        budget.admission(&work).json_number_clone(&number),
        Err(ModelKeyError::Stopped(Stop::Cancelled {
            cause: CancelCause::Deadline
        }))
    ));
    assert_eq!(budget.spent_work.get(), number.as_str().len() as u64);
    assert_eq!(budget.spent_storage(), 0);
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
        let work = 1 + 2 * digits as u64;
        let exact = Budget::new(work, digits);
        let hook = |units| exact.spend(units);
        let actual = exact
            .admission(&hook)
            .json_written_integer(number)
            .unwrap();
        assert_eq!(actual.as_str(), text);
        assert_eq!(exact.work_left.get(), 0);
        assert_eq!(
            exact.spent_storage(),
            digits as u64,
            "only actual owned digit bytes, no parser private growth tariff"
        );
        let storage_short = Budget::new(work, digits - 1);
        let hook = |units| storage_short.spend(units);
        assert!(matches!(
            storage_short.admission(&hook).json_written_integer(number),
            Err(ModelKeyError::Stopped(Stop::Physical(_)))
        ));
        assert_eq!(
            storage_short.spent_storage(),
            0,
            "number construction follows its full digit reservation"
        );
        let work_short = Budget::new(work - 1, digits);
        let hook = |units| work_short.spend(units);
        assert!(matches!(
            work_short.admission(&hook).json_written_integer(number),
            Err(ModelKeyError::Unsupported(CALLER_WORK_REFUSED))
        ));
        assert_eq!(work_short.spent_storage(), 0);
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
    let budget = Budget::new(1000, 1000);
    let hook = |units| budget.spend(units);
    assert!(matches!(
        budget.admission(&hook).json_written_integer(number),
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
        let budget = Budget::new(1000, 1000);
        let hook = |units| budget.spend(units);
        assert!(
            matches!(
                budget.admission(&hook).json_written_integer(number),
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
    // serde's original owned integer Number normalizes authored -0 to 0.
    // Candidate wire must follow that immutable owner's actual serialization.
    let serialized = serde_json::to_string(&original).expect("original produced serialization");
    assert_eq!(original["numbers"][2].as_number().unwrap().as_str(), "0");
    let candidate = serialized.replace("\"new\":2", "\"new\":3");
    let document = filament_canonical::read(candidate.as_bytes(), u64::MAX)
        .expect("one original canonical document");
    let budget = Budget::new(1_000_000, 1_000_000);
    let work = |units| budget.spend(units);
    let actual = super::materialize_recording_document_with_budget(
        &document,
        &original,
        budget.resources(&work),
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|error| panic!("exact original lexical number hints: {error:?}"));
    for (index, expected) in ["9007199254740993", "1.50", "0", "1e+40", "-2.125e-30"]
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
    let authored = filament_canonical::read(text.as_bytes(), u64::MAX).unwrap();
    assert!(
        matches!(
            super::materialize_recording_document_with_budget(&authored, &original, budget.resources(&work), RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/numbers/2"
        ),
        "raw -0 cannot borrow the original owner's normalized 0 token"
    );
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_reject_lexical_changes_and_foreign_array_positions() {
    let original: Value = serde_json::from_str(r#"{"a/b~c":[1.50,2.50]}"#).unwrap();
    for candidate in [r#"{"a/b~c":[1.50,2.500]}"#, r#"{"a/b~c":[2.50,1.50]}"#] {
        let document = filament_canonical::read(candidate.as_bytes(), u64::MAX).unwrap();
        let budget = Budget::new(1_000_000, 1_000_000);
        let work = |units| budget.spend(units);
        match super::materialize_recording_document_with_budget(
            &document,
            &original,
            budget.resources(&work),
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
    let budget = Budget::new(1_000_000, 1_000_000);
    let work = |units| budget.spend(units);
    assert!(
        matches!(super::materialize_recording_document_with_budget(&rounded, &json!(0), budget.resources(&work), RECORDING_HINT_IDENTITY),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer.is_empty())
    );
}

/// Run the materializer over `document` under exactly `work` units of caller
/// work and `storage` bytes.
fn materialize(
    document: &filament_canonical::Document,
    original: &Value,
    work: u64,
    storage: usize,
) -> Result<Value, super::RecordingJsonBuildError> {
    let budget = Budget::new(work, storage);
    let hook = |units| budget.spend(units);
    super::materialize_recording_document_with_budget(
        document,
        original,
        budget.resources(&hook),
        RECORDING_HINT_IDENTITY,
    )
}

/// The work the materializer admits, measured under generous allowances.
fn measured_work(document: &filament_canonical::Document, original: &Value) -> u64 {
    let budget = Budget::new(1_000_000, 1_000_000);
    let hook = |units| budget.spend(units);
    super::materialize_recording_document_with_budget(
        document,
        original,
        budget.resources(&hook),
        RECORDING_HINT_IDENTITY,
    )
    .unwrap_or_else(|_| panic!("measure original materializer"));
    budget.spent_work.get()
}

#[test]
#[trace("FR-895-AC-57", "FR-895-AC-58")]
fn recording_number_hints_keep_exact_work_storage_and_cancellation() {
    let original: Value =
        serde_json::from_str(r#"{"value":[12345678901234567890.125e+30]}"#).unwrap();
    let document =
        filament_canonical::read(br#"{"value":[12345678901234567890.125e+30]}"#, u64::MAX).unwrap();
    let work = measured_work(&document, &original);
    let storage = least_storage(|bytes| materialize(&document, &original, work, bytes).is_ok());
    assert!(storage > 0);
    materialize(&document, &original, work, storage)
        .unwrap_or_else(|_| panic!("exact allowance has no duplicate ownership charge"));
    assert!(matches!(
        materialize(&document, &original, work - 1, storage),
        Err(super::RecordingJsonBuildError::Key(
            ModelKeyError::Unsupported(CALLER_WORK_REFUSED)
        ))
    ));
    assert!(matches!(
        materialize(&document, &original, work, storage - 1),
        Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(
            Stop::Physical(_)
        )))
    ));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let unspent = Budget::under(1_000_000, 1_000_000, cancel);
        let hook = |units| unspent.spend(units);
        assert!(
            matches!(super::materialize_recording_document_with_budget(&document, &original, unspent.resources(&hook), RECORDING_HINT_IDENTITY),
            Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(Stop::Cancelled { cause: actual }))) if actual == cause)
        );
        assert_eq!(unspent.spent_work.get(), 0);
        assert_eq!(unspent.storage.live(), 0);
    }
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
        let actual = materialize(&document, &original, 1_000_000, 1_000_000)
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
    let work = measured_work(&document, &original);
    let storage = least_storage(|bytes| materialize(&document, &original, work, bytes).is_ok());
    assert!(storage > 0);
    assert!(matches!(
        materialize(&document, &original, work - 1, storage),
        Err(super::RecordingJsonBuildError::Key(
            ModelKeyError::Unsupported(CALLER_WORK_REFUSED)
        ))
    ));
    assert!(matches!(
        materialize(&document, &original, work, storage - 1),
        Err(super::RecordingJsonBuildError::Key(ModelKeyError::Stopped(
            Stop::Physical(_)
        )))
    ));
    let unsafe_original: Value = serde_json::from_str(r#"{"a":9007199254740993}"#).unwrap();
    assert!(matches!(
        fsl_foundation::canonical_json::encode_value(&unsafe_original),
        Err(fsl_foundation::canonical_json::CanonicalJsonError::UnsafeInteger { .. })
    ));
    let rounded = filament_canonical::read(br#"{"a":9007199254740992}"#, u64::MAX).unwrap();
    assert!(
        matches!(materialize(&rounded, &unsafe_original, 1_000_000, 1_000_000),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/a")
    );
    let unrelated =
        filament_canonical::read(br#"{"a":1.5,"b":1e-7,"c":2,"d":0.33}"#, u64::MAX).unwrap();
    assert!(
        matches!(materialize(&unrelated, &original, 1_000_000, 1_000_000),
        Err(super::RecordingJsonBuildError::NumberHintMismatch { pointer }) if pointer == "/d")
    );
}
