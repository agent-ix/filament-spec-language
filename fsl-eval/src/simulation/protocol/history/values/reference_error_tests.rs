// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native errors through the actual first-stop owner. These are
//! adverse component controls, not malformed admitted Source/Bare states.

use super::super::admission::ProjectionStop;
use super::super::source_tests::LIMITS;
use super::NativeValues;
use crate::simulation::model::{DiagnosticValueAdmission, ModelKeyExpansionError};
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{
    Cancel, CancelCause, EffectiveId, InvalidNodeKey, NodeKey, ObjectId, OriginalDeclarationKey,
    PathSegment, Reservation,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::Setting;
use fsl_semantics::model::normalize::{ObjectUniverse, UniverseIdentityError};
use ix_trace_rs::trace;

#[derive(Clone, Copy, Debug)]
enum Case {
    NoRoot,
    EmptyPackage,
    EmptyPath,
    Ordinal,
    EmptyObject,
}
const CASES: [Case; 5] = [
    Case::NoRoot,
    Case::EmptyPackage,
    Case::EmptyPath,
    Case::Ordinal,
    Case::EmptyObject,
];

// Invoke actual public native owners to obtain the ORIGINAL error; no
// AdmissionRecord/Fault/catalog record or source location is constructed.
// Inputs and their native validation are outside the measured slot owner.
fn original(case: Case) -> ProjectionStop {
    match case {
        Case::NoRoot | Case::EmptyPackage => {
            let roots = match case {
                Case::NoRoot => Vec::new(),
                Case::EmptyPackage => {
                    vec![EffectiveId::new(None, OriginalDeclarationKey::new("", "T"))]
                }
                _ => unreachable!(),
            };
            let universe = ObjectUniverse {
                model_selection: DomainPackageRef {
                    identity: "test/native-errors".to_owned(),
                },
                root_types: roots,
            };
            ProjectionStop::UniverseIdentity(
                universe
                    .identity_view()
                    .expect_err("original native universe error"),
            )
        }
        Case::EmptyPath | Case::Ordinal => {
            let (path, ordinal) = match case {
                Case::EmptyPath => (Vec::new(), 0),
                Case::Ordinal => (vec![PathSegment::Text("T".to_owned())], u64::MAX),
                _ => unreachable!(),
            };
            let native = NodeKey::try_new("test/native-errors".to_owned(), path, ordinal)
                .expect_err("original malformed native node");
            // This is the SAME wrapper used by ObjectUniverse::identity's
            // original map_err, not a replacement classifier or native key.
            ProjectionStop::UniverseIdentity(UniverseIdentityError::Key(native))
        }
        Case::EmptyObject => ProjectionStop::EmptyObjectIdentity(
            ObjectId::new("").expect_err("original native empty object identity"),
        ),
    }
}

fn preserve(
    original: ProjectionStop,
    admission: &mut dyn DiagnosticValueAdmission,
) -> ModelKeyExpansionError {
    match original {
        ProjectionStop::UniverseIdentity(original) => {
            admission.preserve_universe_identity_failure(original)
        }
        ProjectionStop::EmptyObjectIdentity(original) => {
            admission.preserve_empty_object_identity(original)
        }
        other => panic!("unexpected native component error: {other:?}"),
    }
}

fn assert_original(case: Case, actual: ProjectionStop) {
    match (case, actual) {
        (Case::NoRoot, ProjectionStop::UniverseIdentity(UniverseIdentityError::NoRootType))
        | (
            Case::EmptyPackage,
            ProjectionStop::UniverseIdentity(UniverseIdentityError::Key(
                InvalidNodeKey::EmptyPackage,
            )),
        )
        | (
            Case::EmptyPath,
            ProjectionStop::UniverseIdentity(UniverseIdentityError::Key(InvalidNodeKey::EmptyPath)),
        )
        | (
            Case::Ordinal,
            ProjectionStop::UniverseIdentity(UniverseIdentityError::Key(
                InvalidNodeKey::OrdinalOutOfRange,
            )),
        )
        | (Case::EmptyObject, ProjectionStop::EmptyObjectIdentity(_)) => {}
        (case, other) => panic!("original {case:?} was replaced by {other:?}"),
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn native_reference_semantic_errors_move_unchanged_before_later_cancellation() {
    for case in CASES {
        let original = original(case);
        let request = Cancel::new();
        let _polls = request.count_charges();
        let owner = DiagnosticBudget::new(100_000_000, LIMITS, &request);
        let mut values = NativeValues::new(&owner);
        let before = owner.usage();
        let result = values.with_admission(|admission| {
            let marker = preserve(original, admission);
            owner.cancel(CancelCause::Requested);
            assert!(filament_exact::IntegerDecimalBudget::work(admission, 1).is_err());
            marker
        });
        assert_original(case, result.expect_err("actual first-slot native record"));
        assert_eq!(
            owner.usage(),
            before,
            "retaining the original slot adds no invented fee"
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_admission_prefix_wins_or_preserves_native_reference_error_at_zero_n_and_n_plus_one() {
    // The byte is ready before its actual initialized-slot grant. Fixture
    // capacity is outside this component measurement; this is no physical
    // allocation or whole-reference tariff qualification.
    for case in CASES {
        for bound in [0, 1, 2] {
            let original = original(case);
            let mut held_prefix = Vec::with_capacity(1);
            let request = Cancel::new();
            let _polls = request.count_charges();
            let owner = DiagnosticBudget::new(bound, LIMITS, &request);
            let mut values = NativeValues::new(&owner);
            let result = values.with_admission(|admission| {
                let prefix = Reservation::reserve(admission, 1);
                assert_eq!(prefix.is_ok(), bound != 0);
                if prefix.is_ok() {
                    held_prefix.push(b'x');
                }
                let marker = preserve(original, admission);
                owner.cancel(CancelCause::Requested);
                assert!(filament_exact::IntegerDecimalBudget::work(admission, 1).is_err());
                marker
            });
            let actual = result.expect_err("original native/denial slot, never None/Fault");
            if bound == 0 {
                assert!(
                    matches!(actual, ProjectionStop::Owned(BudgetStop::Limit(original))
                    if original == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 1))
                );
                assert_eq!(owner.usage().retained_bytes, 0);
            } else {
                assert_original(case, actual);
                assert_eq!(owner.usage().retained_bytes, 1);
            }
            assert_eq!(
                held_prefix.as_slice(),
                if bound == 0 { &[][..] } else { &b"x"[..] }
            );
            assert_eq!(owner.usage().work_units, 0);
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        }
    }
}
