// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-010-AC-8: stable native codes round-trip and match their documentation.

use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::{catalog_category, Code};
use std::collections::BTreeSet;

const DOCUMENTATION: &str = include_str!("../../docs/native-error-codes.md");

/// FR-010-AC-8: every stable code has exactly one documented catalogue row,
/// and documentation cannot retain a code that the Rust catalogue removed.
#[test]
fn documented_rows_match_the_code_catalogue_in_both_directions() {
    let documented = DOCUMENTATION
        .lines()
        .filter_map(|line| line.strip_prefix("| "))
        .filter_map(|row| row.split_once(" |"))
        .map(|(code, _)| code)
        .filter(|code| *code != "Code" && *code != "---")
        .collect::<BTreeSet<_>>();
    let implemented = Code::all()
        .iter()
        .map(|code| code.as_str())
        .collect::<BTreeSet<_>>();

    assert_eq!(
        documented, implemented,
        "documented and implemented codes differ"
    );
}

/// FR-010-AC-8: each code in the complete vocabulary resolves to itself and
/// has a defined outcome category.
#[test]
fn every_code_round_trips_through_the_catalogue() {
    for code in Code::all() {
        assert_eq!(Code::from_code(code.as_str()), Some(*code), "{code}");
        let _ = code.category();
    }
}

/// FR-301/FR-285: exit class is a function of the stable code. This table
/// covers the complete diagnostic refusal corpus, including unsupported,
/// incomplete and internal-failure codes.
#[ix_trace_rs::trace("TC-769", "FR-285-AC-1")]
#[test]
fn every_code_maps_to_its_exit_class() {
    let cases = [
        (Code::IoError, 20),
        (Code::InvalidRequest, 20),
        (Code::InvalidIdentifier, 20),
        (Code::OutputFailure, 30),
        (Code::InvalidResult, 20),
        (Code::UnsupportedProjection, 21),
        (Code::InvalidProjectionCorrespondence, 20),
        (Code::ExtractionRequiresRun, 20),
        (Code::ExtractionPackageConflict, 20),
        (Code::ExtractionClauseCount, 20),
        (Code::InvalidQuireContext, 20),
        (Code::InvalidSourceIdentity, 20),
        (Code::InvalidSourceMap, 20),
        (Code::IdentityContentConflict, 20),
        (Code::InvalidUtf8, 20),
        (Code::InvalidSyntax, 20),
        (Code::UnsupportedConstruct, 21),
        (Code::UnrepresentableConstraint, 20),
        (Code::UnknownLanguage, 20),
        (Code::UnknownEdition, 20),
        (Code::UnknownProfile, 20),
        (Code::InvalidPackage, 20),
        (Code::UnknownWire, 20),
        (Code::UnknownRequiredFeature, 21),
        (Code::ResourceExhausted, 22),
        (Code::MissingImport, 20),
        (Code::StaleDependency, 20),
        (Code::AmbiguousDeclaration, 20),
        (Code::MissingDeclaration, 20),
        (Code::ConflictingDeclaration, 20),
        (Code::InvalidModelBinding, 20),
        (Code::InvalidRuntimeInput, 20),
        (Code::WrongSnapshot, 20),
        (Code::IllTyped, 20),
        (Code::UndefinedExpression, 20),
        (Code::DanglingReference, 20),
        (Code::IncompletePopulation, 22),
        (Code::UnavailableObservation, 22),
        (Code::PopulationDeltaMismatch, 20),
        (Code::FrameViolation, 20),
        (Code::Cancelled, 22),
        (Code::RuntimeInvariant, 30),
        (Code::AmbiguousDispatch, 20),
        (Code::ForeignReference, 20),
        (Code::CardinalityOutOfBound, 20),
        (Code::DuplicateSelection, 20),
        (Code::DuplicateObject, 20),
        (Code::StageLimitExceeded, 22),
        (Code::NoncanonicalWire, 20),
        (Code::UnimplementedCapability, 21),
        (Code::EnvironmentRefused, 21),
        (Code::InvalidProbabilisticModel, 20),
        (Code::InvalidTimedModel, 20),
        (Code::RunTokenExhausted, 20),
    ];

    assert_eq!(cases.len(), Code::all().len(), "table covers every code");
    for (code, exit_code) in cases {
        assert!(Code::all().contains(&code), "{code} is in the catalogue");
        assert_eq!(
            code.category().exit_code(),
            exit_code,
            "{} must map to exit {exit_code}",
            code.as_str()
        );
    }
}

/// FR-404-AC-11: exhaustion is a refusal in the native catalog.
#[ix_trace_rs::trace("TC-1173", "FR-404-AC-11")]
#[test]
fn run_token_exhaustion_is_catalogued_as_refusal() {
    assert_eq!(
        catalog_category(Code::RunTokenExhausted.as_str()),
        Some(Category::Refusal)
    );
}
