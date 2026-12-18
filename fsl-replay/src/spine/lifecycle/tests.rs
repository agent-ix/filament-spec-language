// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-755 to TC-757 and TC-759: the front-end operations are typed library
//! operations over a caller-owned handle, and compose to a checked,
//! emitted package.

use fsl_package_base::EmitLimits;
use fsl_replay_base::limits::CallerLimitsExt as _;
use fsl_replay_spine::spine::lifecycle::CheckedUnitExt as _;
use fsl_semantics::check::capability_wire;
use fsl_semantics::check::Edge;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};

use crate::spine::spine_model;
use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, CancelCause, Integer, Outcome, Value};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_cst::SyntaxLimits as SourceLimits;
use fsl_foundation::diagnostic::{
    LimitExceeded, LimitKind as FoundationKind, StageFailure, Staged,
};
use fsl_foundation::QualifiedName;
use fsl_foundation::{Code, Setting, SourceIdentity};
use fsl_package::{read_import_view, AdmittedPackages};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

#[path = "kept_refusal_tests.rs"]
mod kept_refusal;

use super::{
    admit_parsed_unit_list, check_units_controlled, failure_of, parse, preflight_unit_list,
    refusal_or_fault, select, select_units, temporal_selections_for_source, AdmittedModels,
    CheckedUnit, EmittedUnit, FrontEndFailure, PackageEmissionLimits, ParseRequest,
    ParsedUnitSource, UnitCheckOptions,
};
use crate::bounds::ReplayLimits;
use crate::limits::spine_limits::StageLimits;
use crate::limits::CallerLimits;
use crate::outcome::OutcomeDocument;
use crate::spine::RunRefusal;
use crate::spine::{
    check, check_units, default_accounting, package, package_with_temporal_selections,
    CompileRefusal, DependencyInput, SpineLimits, SpineStage, SuppliedLibrary, DEFAULT_WORK_UNITS,
};

const FIXTURE: &str = include_str!("../../../../tests/fixtures/spine-compile.native");
const MODEL_DOCUMENT: &[u8] = spine_model::DOCUMENT;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile Complete = \"filament.protocol.finite-global/v1\";\n";

#[test]
#[trace("FSpec-TC-223", "FSpec-FR-303-AC-5")]
fn authoring_observes_one_check_without_changing_stage_work_or_emission() {
    let types =
        format!("{HEADER}type Small = Int[0, 9]; function f using v(x: Small): Small pure {{ x }}");
    let (_, answer) = authoring_completion_preserves_check(
        &types,
        types.find("x: Small").unwrap() + "x: ".len(),
        None,
    );
    let [small] = answer.candidates.as_slice() else {
        panic!("one admitted alias: {answer:?}");
    };
    assert_eq!(small.spelling, "Small");
    assert!(matches!(
        small.resolved_type,
        fsl_semantics::check::ResolvedDeclarationType::AdmittedValue(
            filament_exact::ValueType::Int(_)
        )
    ));

    let model = format!(
        "{HEADER}profile m = \"filament.model.complete/v1\";
        object Order identity (total) {{
            total: Int[0, 9]; population orders;
            operation size(): Integer; operation count(): Integer;
        }}
        body Size using m on Order::size() {{ 1 }}
        body Count using m on Order::count() {{ 2 }}
        invariant Check using m on Order at current {{ self.size() = 1 }}"
    );
    let point = model.find("self.size()").unwrap() + "self.".len();
    let (_, answer) = authoring_completion_preserves_check(&model, point, None);
    let [count, size] = answer.candidates.as_slice() else {
        panic!("both admitted dispatch families: {answer:?}");
    };
    assert_eq!((&*count.spelling, &*size.spelling), ("count", "size"));
    assert_eq!(answer.replacement.start, point);
    assert_eq!(answer.replacement.end, point + "size".len());
}

#[test]
#[trace("FSpec-TC-223", "FSpec-FR-303-AC-5")]
fn authoring_observes_dedicated_conditions_with_the_same_work_and_emission() {
    use fsl_semantics::check::PositionProfile;

    const TEMPORAL: &str = "filament.temporal.event-position.false-extension/v1";
    const PROTOCOL: &str = "filament.protocol.finite-global/v1";
    let temporal = format!(
        "{HEADER}profile t = \"{TEMPORAL}\";
         temporal Watch using t over (signal: Boolean) clock \"events\" on origin {{
             capture spare: Boolean = signal;
             holds(signal and spare)
         }}"
    );
    let protocol = format!(
        "{HEADER}object Actor {{ population actors; }}
         protocol Pipe using Complete over (input: Boolean) on origin {{
             role R on Actor;
             run sequence Main {{ }}
             finish End as (outcome: Boolean) {{ input and outcome }};
         }}"
    );
    let clock = fsl_package::ClockConfiguration::EventPosition {
        sequence_authority: "events".into(),
    };
    for (source, expected, expression, names, clock) in [
        (
            temporal,
            TEMPORAL,
            "signal and spare",
            ["signal", "spare"],
            Some(clock),
        ),
        (
            protocol,
            PROTOCOL,
            "input and outcome",
            ["input", "outcome"],
            None,
        ),
    ] {
        let point = source.find(expression).unwrap();
        let (profile, answer) = authoring_completion_preserves_check(&source, point, clock);
        assert_eq!(
            profile,
            Some(PositionProfile::Scoped {
                effective: expected.into(),
                provider: expected.into(),
            }),
        );
        let [first, second] = answer.candidates.as_slice() else {
            panic!("both dedicated condition binders: {answer:?}");
        };
        assert_eq!([first.spelling.as_str(), second.spelling.as_str()], names);
        assert_eq!(first.owner, second.owner);
        assert_ne!(first.declaration, second.declaration);
    }
}

fn authoring_completion_preserves_check(
    bytes: &str,
    point: usize,
    clock: Option<fsl_package::ClockConfiguration>,
) -> (
    Option<fsl_semantics::check::PositionProfile>,
    fsl_semantics::check::CompletionAnswer,
) {
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_semantics::check::{AuthoringObservation, AuthoringQueryKind, AuthoringQueryOutput};

    let cancel = Cancel::new();
    let identity = identity();
    let parsed = parse(
        &ParseRequest {
            source: &identity,
            path: "authoring.native",
            bytes: bytes.as_bytes(),
        },
        SourceLimits::default(),
        &cancel,
    )
    .unwrap()
    .into_value();
    let inputs = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let models = select(&parsed, &inputs, SpineLimits::default().model, &cancel)
        .unwrap()
        .into_value();
    let options = || {
        UnitCheckOptions::new(
            "fixture".into(),
            &models,
            &dependencies,
            SpineLimits::default(),
            &cancel,
        )
    };
    let query = |limits| {
        AuthoringObservation::new(
            parsed.source().clone(),
            point,
            AuthoringQueryKind::Completion,
            limits,
            cancel.clone(),
        )
    };

    let dormant = query(OutputAdmissionLimits {
        work_units: 0,
        output_bytes: 0,
    });
    super::UNIT_FINISHES.with(|finishes| finishes.set(0));
    let ordinary = check(&parsed, options()).unwrap();
    assert_eq!(super::UNIT_FINISHES.with(std::cell::Cell::get), 1);
    assert!(matches!(
        dormant.finish().unwrap().1,
        AuthoringQueryOutput::Unavailable
    ));

    let observed = query(OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: 16_777_216,
    });
    super::UNIT_FINISHES.with(|finishes| finishes.set(0));
    let actual = super::check_for_authoring::<fsl_package::UseEmissionBudget>(
        crate::spine::CheckSubject::from(&parsed),
        options(),
        &observed,
    )
    .unwrap();
    assert_eq!(super::UNIT_FINISHES.with(std::cell::Cell::get), 1);
    assert_eq!(ordinary.work(), actual.work());
    let (profile, output) = observed.finish().unwrap();
    let AuthoringQueryOutput::Completion(answer) = output else {
        panic!("the original check supplies the completion view: {output:?}");
    };
    let selection = clock.map(|clock| {
        let clause = parsed
            .unit()
            .forms()
            .iter()
            .find(|form| matches!(form.form(), fsl_forms::DeclarationForm::Temporal(_)))
            .expect("a clock selection names an authored temporal clause");
        fsl_package::temporal_clock_selection(
            parsed.source().reference().clone(),
            clause.span(),
            clock,
        )
    });
    let emit = |checked: &CheckedUnit| {
        package_with_temporal_selections(
            checked,
            selection.as_slice(),
            PackageEmissionLimits::default(),
            &cancel,
        )
        .unwrap()
        .into_value()
    };
    let original = emit(&ordinary.into_value());
    let observed = emit(&actual.into_value());
    assert_eq!(original.package().bytes(), observed.package().bytes());
    (profile, answer)
}

#[test]
#[trace("FSpec-TC-223")]
fn authoring_capture_polls_the_original_cancel_without_starting_s3() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    use filament_exact::CancelCause;
    use fsl_foundation::budget::OutputAdmissionLimits;
    use fsl_semantics::check::{AuthoringObservation, AuthoringQueryKind};

    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let source = format!("{HEADER}function f using v(x: Boolean): Boolean pure {{ x }}");
        let name = identity();
        let armed = Arc::new(AtomicBool::new(false));
        let probe = Arc::clone(&armed);
        let owner = Arc::new(OnceLock::<Cancel>::new());
        let owner_ref = Arc::downgrade(&owner);
        let polls = AtomicUsize::new(0);
        let cancel = Cancel::observing(move || {
            if probe.load(Ordering::Relaxed) && polls.fetch_add(1, Ordering::Relaxed) == 8 {
                owner_ref.upgrade().unwrap().get().unwrap().cancel(cause);
            }
        });
        owner.set(cancel.clone()).unwrap();
        let parsed = parse(
            &ParseRequest {
                source: &name,
                path: "authoring.native",
                bytes: source.as_bytes(),
            },
            SourceLimits::default(),
            &cancel,
        )
        .unwrap()
        .into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            SpineLimits::default().model,
            &cancel,
        )
        .unwrap()
        .into_value();
        let dependencies = DependencyInput::default();
        let options = UnitCheckOptions::new(
            "fixture".into(),
            &models,
            &dependencies,
            SpineLimits::default(),
            &cancel,
        );
        let observation = AuthoringObservation::new(
            parsed.source().clone(),
            source.rfind('x').unwrap(),
            AuthoringQueryKind::Navigation,
            OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: 16_777_216,
            },
            cancel.clone(),
        );
        super::UNIT_FINISHES.with(|finishes| finishes.set(0));
        armed.store(true, Ordering::Relaxed);
        let result = super::check_for_authoring::<fsl_package::UseEmissionBudget>(
            crate::spine::CheckSubject::from(&parsed),
            options,
            &observation,
        );
        assert!(
            matches!(result, Err(fsl_foundation::diagnostic::StageFailure::Cancelled(actual)) if actual == cause)
        );
        assert_eq!(super::UNIT_FINISHES.with(std::cell::Cell::get), 0);
    }
}

fn identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "test:lifecycle")
}

#[trace("FR-050-AC-6")]
#[test]
fn temporal_selection_partition_uses_the_exact_source_reference() {
    use fsl_foundation::source::provenance::RawSourceRef;
    use fsl_foundation::Span;
    use fsl_package::ClockConfiguration;

    let root = RawSourceRef::new("test-authority", "root.native").expect("valid source");
    let library = RawSourceRef::new("test-authority", "library.native").expect("valid source");
    let selections = [
        fsl_package::temporal_clock_selection(
            root.clone(),
            Span { start: 10, end: 20 },
            ClockConfiguration::EventPosition {
                sequence_authority: "root-events".into(),
            },
        ),
        fsl_package::temporal_clock_selection(
            library.clone(),
            Span { start: 30, end: 40 },
            ClockConfiguration::EventPosition {
                sequence_authority: "library-events".into(),
            },
        ),
    ];

    assert_eq!(
        temporal_selections_for_source(&selections, &root),
        [selections[0].clone()]
    );
    assert_eq!(
        temporal_selections_for_source(&selections, &library),
        [selections[1].clone()]
    );
}

fn request(bytes: &[u8]) -> ParseRequest<'_> {
    // The identity lives for the whole process, so a request can borrow it.
    static IDENTITY: OnceLock<SourceIdentity> = OnceLock::new();
    ParseRequest {
        source: IDENTITY.get_or_init(identity),
        path: "unit.native",
        bytes,
    }
}

fn parse_named(identity: &SourceIdentity, bytes: &[u8]) -> ParsedUnitSource {
    parse(
        &ParseRequest {
            source: identity,
            path: "unit.native",
            bytes,
        },
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect("source unit parses")
    .into_value()
}

#[trace("FR-480-AC-4")]
#[test]
fn unit_list_preflight_refuses_empty_duplicate_and_library_owner_before_parsing() {
    let dependencies = DependencyInput::default();
    assert!(matches!(
        preflight_unit_list(&[], &dependencies).map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(
            crate::spine::UnitListRefusal::Empty
        ))
    ));

    let owner = SourceIdentity::new("test", "unit");
    let duplicate_requests = [
        ParseRequest {
            source: &owner,
            path: "bad-a",
            bytes: b"not valid",
        },
        ParseRequest {
            source: &owner,
            path: "bad-b",
            bytes: b"also not valid",
        },
    ];
    assert!(matches!(
        preflight_unit_list(&duplicate_requests, &dependencies).map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(
            crate::spine::UnitListRefusal::DuplicateOwner {
                first: 0,
                second: 1,
                ..
            }
        ))
    ));

    let library = SuppliedLibrary {
        identity: "library".into(),
        source: owner.clone(),
        path: "library.native".into(),
        bytes: Vec::new(),
    };
    let dependencies = DependencyInput::new([library]).expect("one library is valid");
    let requests = [ParseRequest {
        source: &owner,
        path: "bad",
        bytes: b"not valid",
    }];
    assert!(matches!(
        preflight_unit_list(&requests, &dependencies).map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(
            crate::spine::UnitListRefusal::LibraryOwner { unit: 0, .. }
        ))
    ));
}

/// FR-865-AC-22, FR-286-AC-40: an import naming a sibling unit writes the
/// `sibling-unit` kind and that row's hint.
#[trace("TC-3199", "FR-865-AC-22", "FR-865-AC-24", "FR-286-AC-40")]
#[test]
fn sibling_import_diagnostic_carries_its_selection() {
    let first = SourceIdentity::new("test", "z-unit");
    let second = SourceIdentity::new("test", "a-unit");
    let unit_a = format!("{HEADER}function left(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n");
    let sibling_import = format!(
        "{HEADER}import \"a-unit\";\nfunction local(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
    );
    let refused = admit_parsed_unit_list(
        vec![
            parse_named(&first, sibling_import.as_bytes()),
            parse_named(&second, unit_a.as_bytes()),
        ],
        &DependencyInput::default(),
    )
    .map(|_| ())
    .unwrap_err();
    let diagnostic = crate::outcome::OutcomeDiagnostic::from_compile_refusal(&refused);
    let wire = crate::outcome_diagnostic_fixture::assert_diagnostic_valid(&diagnostic);
    assert_eq!(wire["code"], "missing_import", "{wire}");
    assert_eq!(wire["cause"], "missing-selection", "{wire}");
    assert_eq!(wire["selection"], "sibling-unit", "{wire}");
    assert_eq!(
        wire["hint"], "Supply the imported unit as a library, not as a sibling unit.",
        "{wire}"
    );
}

#[trace("FR-480-AC-2", "FR-480-AC-4")]
#[test]
fn parsed_unit_list_rejects_cross_unit_names_and_orders_distinct_units_canonically() {
    let first = SourceIdentity::new("test", "z-unit");
    let second = SourceIdentity::new("test", "a-unit");
    let declaration = format!("{HEADER}function shared(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n");
    let duplicate = admit_parsed_unit_list(
        vec![
            parse_named(&first, declaration.as_bytes()),
            parse_named(&second, declaration.as_bytes()),
        ],
        &DependencyInput::default(),
    );
    assert!(matches!(
        duplicate.map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(crate::spine::UnitListRefusal::DuplicateName { name, first_unit, second_unit, .. })) if name == "shared" && first_unit.identity == "z-unit" && second_unit.identity == "a-unit"
    ));

    let unit_a = format!("{HEADER}function left(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n");
    let unit_z = format!("{HEADER}function right(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n");
    let admitted = admit_parsed_unit_list(
        vec![
            parse_named(&first, unit_z.as_bytes()),
            parse_named(&second, unit_a.as_bytes()),
        ],
        &DependencyInput::default(),
    )
    .expect("distinct empty units share compatible headers");
    assert_eq!(admitted.units()[0].source().identity().identity, "a-unit");
    assert_eq!(admitted.units()[1].source().identity().identity, "z-unit");

    let sibling_import = format!(
        "{HEADER}import \"a-unit\";\nfunction local(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n"
    );
    let refused = admit_parsed_unit_list(
        vec![
            parse_named(&first, sibling_import.as_bytes()),
            parse_named(&second, unit_a.as_bytes()),
        ],
        &DependencyInput::default(),
    );
    assert!(matches!(
        refused.map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(crate::spine::UnitListRefusal::SiblingImport { identity, unit, region: Some(region) })) if identity == "a-unit" && unit.identity == "a-unit" && region.source().identity() == "z-unit" && region.start() < region.end()
    ));

    let different_profiles =
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"other.profile/v1\";\nfunction local(x: Int[0, 9]): Boolean pure { x < 5 }\n"
            .to_owned();
    let refused = admit_parsed_unit_list(
        vec![
            parse_named(&first, unit_z.as_bytes()),
            parse_named(&second, different_profiles.as_bytes()),
        ],
        &DependencyInput::default(),
    );
    assert!(matches!(
        refused.map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(crate::spine::UnitListRefusal::HeaderConflict {
            first_unit,
            second_unit,
            first_header,
            second_header,
            region: Some(region),
        })) if first_unit.identity == "z-unit"
            && second_unit.identity == "a-unit"
            && first_header.start == 0
            && second_header.start == 0
            && region.source().identity() == "a-unit"
            && usize::try_from(region.end()).unwrap() == second_header.end
    ));

    let profile_order_first =
        "language \"ix:native\" edition \"1-draft\";\nprofile x = \"p1\";\nprofile y = \"p2\";\nfunction ordered_a(x: Int[0, 9]): Boolean pure { x < 5 }\n"
            .to_owned();
    let profile_order_second =
        "language \"ix:native\" edition \"1-draft\";\nprofile y = \"p2\";\nprofile x = \"p1\";\nfunction ordered_b(x: Int[0, 9]): Boolean pure { x < 5 }\n"
            .to_owned();
    assert!(matches!(
        admit_parsed_unit_list(
            vec![
                parse_named(&first, profile_order_first.as_bytes()),
                parse_named(&second, profile_order_second.as_bytes()),
            ],
            &DependencyInput::default(),
        )
        .map_err(|refusal| *refusal),
        Err(CompileRefusal::UnitList(
            crate::spine::UnitListRefusal::HeaderConflict { .. }
        ))
    ));

    assert!(!super::headers_match(
        Some("1-draft"),
        &["p1"],
        Some("0-draft"),
        &["p1"],
    ));

    let alias_first =
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction from_v using v(x: Int[0, 9]): Boolean pure { x < 5 }\n"
            .to_owned();
    let alias_second =
        "language \"ix:native\" edition \"1-draft\";\nprofile w = \"filament.value.complete/v1\";\nfunction from_w using w(x: Int[0, 9]): Boolean pure { x < 5 }\n"
            .to_owned();
    assert!(admit_parsed_unit_list(
        vec![
            parse_named(&first, alias_first.as_bytes()),
            parse_named(&second, alias_second.as_bytes()),
        ],
        &DependencyInput::default(),
    )
    .is_ok());
}

fn protocol_source(name: &str, close: bool) -> String {
    format!(
        "protocol {name} using Complete over (input: M::Widget) on origin {{\n\
         role R on M::Widget;\n\
         run sequence Main {{ }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         {}",
        if close { "}" } else { "" }
    )
}

/// FR-503-AC-2 (TC-1298 rows 1-2): S1's attributable refusal retains every
/// delimited protocol result in declaration order.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn parse_carries_protocol_results_for_a_confined_syntax_refusal() {
    let w = protocol_source("W", true);
    let x = protocol_source("X", false);
    let z = protocol_source("Z", true);
    let unit = format!("{HEADER}{w}\n{x}\n{z}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("X has an attributable syntax refusal");
    let StageFailure::RefusedWithPayload(refusal, results) = failure else {
        panic!("expected a refusal with protocol results, got {failure:?}");
    };
    assert_eq!(refusal.code(), Code::InvalidSyntax);
    assert!(matches!(
        results.protocol_results.as_slice(),
        [
            crate::spine::ProtocolResult::Cleared { declaration: w, stage: SpineStage::Forms },
            crate::spine::ProtocolResult::Refused { declaration: x, source_index: 1, .. },
            crate::spine::ProtocolResult::Cleared { declaration: z, stage: SpineStage::Forms },
        ] if w == "W" && x == "X" && z == "Z"
    ));
}

/// FR-503-AC-2 (TC-1298 row 2): header syntax errors are unattributable and
/// carry no protocol results.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn header_syntax_error_does_not_attach_protocol_results() {
    let complete = protocol_source("W", true);
    let unit = format!("language broken;\n{HEADER}{complete}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the header syntax is invalid");
    assert!(
        failure
            .payload()
            .is_none_or(|payload| payload.protocol_results.is_empty()),
        "{failure:?}"
    );
}

/// FR-503-AC-2 (TC-1298 row 2): an unbounded protocol EOF remains
/// unattributable and carries no protocol results.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn unbounded_protocol_eof_does_not_attach_protocol_results() {
    let unit = format!("{HEADER}{}", protocol_source("X", false));
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the protocol reaches EOF without its closing delimiter");
    assert!(
        failure
            .payload()
            .is_none_or(|payload| payload.protocol_results.is_empty()),
        "{failure:?}"
    );
}

/// FR-503-AC-2 (TC-1298 row 2): a bounded non-protocol refusal after the
/// only protocol still reports that protocol as cleared.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn bounded_nonprotocol_error_after_single_protocol_keeps_it_cleared() {
    let w = protocol_source("W", true);
    let broken_clause = "invariant Bad using Complete on M::Widget at current { true; }";
    let unit = format!("{HEADER}\n{w}\n{broken_clause}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the bounded state-clause syntax error refuses the unit");
    let results = failure
        .payload()
        .expect("the bounded protocol retains its reached-stage result");
    assert!(matches!(
        results.protocol_results.as_slice(),
        [crate::spine::ProtocolResult::Cleared {
            declaration,
            stage: SpineStage::Forms
        }] if declaration == "W"
    ));
}

/// FR-503-AC-2 (TC-1298 row 2): `protocol QualifiedName` in a function body
/// is an expression, not another top-level protocol result.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn protocol_expression_is_not_counted_as_a_declaration() {
    let w = protocol_source("W", true);
    let expression =
        "function references using Complete (): Boolean pure { protocol QualifiedName }";
    let broken_clause = "invariant Bad using Complete on M::Widget at current { true; }";
    let unit = format!("{HEADER}\n{w}\n{expression}\n{broken_clause}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the bounded state-clause syntax error refuses the unit");
    let results = failure
        .payload()
        .expect("W remains the only actual protocol declaration");
    assert!(matches!(
        results.protocol_results.as_slice(),
        [crate::spine::ProtocolResult::Cleared {
            declaration,
            stage: SpineStage::Forms
        }] if declaration == "W"
    ));
}

/// FR-503-AC-2 (TC-1298 row 2): a non-protocol declaration that runs to EOF
/// is unbounded and carries no protocol results.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn unbounded_nonprotocol_eof_does_not_attach_protocol_results() {
    let w = protocol_source("W", true);
    let broken_clause = "invariant Bad using Complete on M::Widget at current { true";
    let unit = format!("{HEADER}\n{w}\n{broken_clause}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the state clause reaches EOF without a closing delimiter");
    assert!(
        failure
            .payload()
            .is_none_or(|payload| payload.protocol_results.is_empty()),
        "{failure:?}"
    );
}

/// FR-503-AC-2 (TC-1298 row 2): a non-protocol brace error between two
/// protocols is unit-level; both bounded protocols remain Cleared.
#[trace("TC-1298", "FR-503-AC-2")]
#[test]
fn non_protocol_unterminated_state_clause_has_no_protocol_results() {
    let w = protocol_source("W", true);
    let z = protocol_source("Z", true);
    let broken_clause = "invariant Bad using Complete on M::Widget at current { true";
    let unit = format!("{HEADER}\n{w}\n{broken_clause}\n{z}");
    let failure = parse(
        &request(unit.as_bytes()),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect_err("a state-clause brace error cannot be attributed to protocol W");

    let results = failure
        .payload()
        .expect("bounded protocols retain their reached-stage results");
    assert!(matches!(
        results.protocol_results.as_slice(),
        [
            crate::spine::ProtocolResult::Cleared { declaration: w, stage: SpineStage::Forms },
            crate::spine::ProtocolResult::Cleared { declaration: z, stage: SpineStage::Forms },
        ] if w == "W" && z == "Z"
    ));
}

/// FR-503-AC-1 (TC-1298 row 3): S2's recovery-aware build retains clean
/// siblings and attributes X to its own declaration in the library source.
#[trace("TC-1298", "FR-503-AC-1")]
#[test]
fn forms_refusal_is_attributed_to_its_declaration_and_source() {
    use crate::spine::ProtocolResult;
    use fsl_cst::Production;
    use fsl_forms::FormsCause;

    let root_bytes = format!(
        "{HEADER}\n{}\n{}\n{}",
        protocol_source("W", true),
        protocol_source("X", true),
        protocol_source("Z", true)
    );
    let library_bytes = format!(
        "{HEADER}\n{}\n{}\n{}",
        protocol_source("W", true),
        protocol_source("X", false),
        protocol_source("Z", true)
    );
    let cancel = Cancel::new();
    let parse_source = |location: &str, bytes: &str| {
        let source = SourceIdentity::new("agent-ix", location);
        super::fixture_parse_unit(
            source,
            "unit.native",
            bytes.as_bytes(),
            &super::HeldExtensions::default(),
            SourceLimits::default(),
            &cancel,
            None,
        )
        .unwrap_or_else(|_| panic!("the source reaches the protocol-aware forms builder"))
    };
    let root = parse_source("test:lifecycle-root", &root_bytes);
    let library = parse_source("test:lifecycle-library", &library_bytes);
    assert!(root.fixture_forms_refusal().is_none());
    assert_eq!(root.unit().forms().len(), 3);
    assert_eq!(library.unit().forms().len(), 2, "W and Z forms survive");
    let forms_refusal = library
        .fixture_forms_refusal()
        .expect("the recovering CST produces an S2 refusal");
    assert!(matches!(
        &forms_refusal.cause,
        FormsCause::DiagnosedSource(Code::InvalidSyntax)
    ));
    assert_eq!(forms_refusal.recoveries.len(), 1);

    let root_results = root.protocol_results();
    assert!(root_results.iter().all(|result| matches!(
        result,
        ProtocolResult::Cleared {
            stage: SpineStage::Forms,
            ..
        }
    )));

    let (_, forms_refusals) = fsl_forms::build_unit_with_protocol_results(library.syntax())
        .expect("the recovery is scoped to protocol X");
    assert_eq!(forms_refusals.len(), 1);
    assert_eq!(forms_refusals[0].declaration, "X");
    assert!(matches!(
        &forms_refusals[0].refusal.cause,
        FormsCause::DiagnosedSource(Code::InvalidSyntax)
    ));
    let declaration_span = library
        .syntax()
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == Production::Declaration)
        .find(|node| {
            library
                .syntax()
                .source()
                .text()
                .get(node.span().start..node.span().end)
                .is_some_and(|text| text.contains("protocol X"))
        })
        .expect("X's declaration node")
        .span();
    assert_eq!(forms_refusals[0].declaration_span, declaration_span);
    let library_results = super::forms_protocol_results(library.syntax(), &forms_refusals)
        .expect("library protocol results");
    assert!(matches!(
        library_results.as_slice(),
        [
            ProtocolResult::Cleared { declaration: w, stage: SpineStage::Forms },
            ProtocolResult::Refused {
                declaration: x,
                source_index: 1,
                locus: Some(fsl_foundation::diagnostic::Locus::Region(locus)),
                ..
            },
            ProtocolResult::Cleared { declaration: z, stage: SpineStage::Forms },
        ] if w == "W"
            && x == "X"
            && z == "Z"
            && locus.source() == library.source().reference()
            && locus.source() != root.source().reference()
            && locus.start() == declaration_span.start as u64
            && locus.end() == declaration_span.end as u64
    ));
}

/// FR-503-AC-3..6 (TC-1298 rows 3-8): S4 replaces cleared declarations with
/// emission results in place and preserves earlier scoped refusals.
#[trace("TC-1298", "FR-503-AC-3", "FR-503-AC-4", "FR-503-AC-5", "FR-503-AC-6")]
#[test]
fn emission_results_preserve_order_and_prior_refusals() {
    use crate::spine::ProtocolResult;
    use fsl_foundation::{Code, Span};

    let checked = vec![
        ProtocolResult::Cleared {
            declaration: "W".to_owned(),
            stage: SpineStage::Check,
        },
        ProtocolResult::Refused {
            declaration: "X".to_owned(),
            source_index: 0,
            declaration_span: Span { start: 10, end: 30 },
            code: Code::InvalidSyntax,
            cause: "invalid-syntax".to_owned(),
            locus: None,
        },
        ProtocolResult::Cleared {
            declaration: "Z".to_owned(),
            stage: SpineStage::Check,
        },
    ];
    let emission = vec![
        ProtocolResult::Emitted {
            declaration: "W".to_owned(),
            clause_key: "W::complete".to_owned(),
            nodes: vec![serde_json::json!({"kind": "protocol"})],
        },
        ProtocolResult::Emitted {
            declaration: "Z".to_owned(),
            clause_key: "Z::complete".to_owned(),
            nodes: vec![serde_json::json!({"kind": "protocol"})],
        },
    ];
    let merged = super::merge_emission_results(&checked, emission);
    assert!(matches!(
        merged.as_slice(),
        [
            ProtocolResult::Emitted { declaration: w, .. },
            ProtocolResult::Refused { declaration: x, .. },
            ProtocolResult::Emitted { declaration: z, .. },
        ] if w == "W" && x == "X" && z == "Z"
    ));
}

/// [`check`](super::check) of the `fixture` package with no dependencies.
fn check_fixture(
    parsed: &ParsedUnitSource,
    models: &AdmittedModels,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    let dependencies = DependencyInput::default();
    let name = "fixture".to_owned();
    check(
        parsed,
        UnitCheckOptions::new(name, models, &dependencies, limits, cancel),
    )
}

fn protocol_check_stage(
    bytes: &[u8],
    checking: CheckingLimits,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    protocol_check_stage_with_packages(bytes, checking, &packages)
}

fn protocol_check_stage_with_packages(
    bytes: &[u8],
    checking: CheckingLimits,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Result<Staged<CheckedUnit>, FrontEndFailure> {
    let cancel = Cancel::new();
    let parsed = super::parse_for_continuation(&request(bytes), SourceLimits::default(), &cancel)
        .unwrap_or_else(|failure| panic!("protocol source parses: {failure:?}"))
        .into_value();
    let models = select(
        &parsed,
        packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .unwrap_or_else(|failure| panic!("fixture model admits: {failure:?}"))
    .into_value();
    let limits = SpineLimits {
        checking,
        ..SpineLimits::default()
    };
    check_fixture(&parsed, &models, limits, &cancel)
}

fn standalone_protocol_check_code(bytes: &[u8]) -> Code {
    let cancel = Cancel::new();
    let parsed = parse(&request(bytes), SourceLimits::default(), &cancel)
        .expect("standalone protocol source parses")
        .into_value();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .expect("fixture model admits")
    .into_value();
    let failure = check_fixture(&parsed, &models, SpineLimits::default(), &cancel)
        .expect_err("the standalone protocol refuses");
    refusal_or_fault(failure)
        .expect("the standalone check returns a refusal")
        .code()
}

/// FR-048-AC-4 successor coverage (FR-513-AC-12, TC-1308 row 22): the spine
/// must retain S3's typed visible-entry refusal even when the unavailable
/// read occurs only in a short-circuited guard operand.
#[trace("FR-048-AC-4", "FR-218-AC-17", "FR-513-AC-12", "TC-1308")]
#[test]
fn spine_refuses_every_invisible_guard_atom_even_in_a_skipped_operand() {
    use fsl_semantics::check::{CheckCause, ProtocolAnchorCause};

    let check_skipped = |protocol: &str, with_touch: bool| {
        let check = |protocol: &str, skipped: bool| {
            let source = format!(
                "{HEADER}model M = \"acme/orders\";\n\
                 record Plain {{ ready: Boolean; }}\n\
                 {protocol}"
            );
            let checked = if with_touch {
                let (_, packages) = widget_with_touch(&[]);
                protocol_check_stage_with_packages(
                    source.as_bytes(),
                    CheckingLimits::default(),
                    &packages,
                )
            } else {
                protocol_check_stage(source.as_bytes(), CheckingLimits::default())
            };
            let failure = checked.expect_err("an invisible guard read refuses through the spine");
            let refusal = refusal_or_fault(failure).expect("a typed S3 refusal");
            let CompileRefusal::Check { refusals } = *refusal else {
                panic!("the spine reaches protocol checking: {refusal:?}");
            };
            assert!(
                refusals.iter().any(|refusal| matches!(
                    refusal.cause.as_ref(),
                    CheckCause::ProtocolAnchor(cause)
                        if matches!(cause.as_ref(),
                            ProtocolAnchorCause::WrongObservation { .. }
                            | ProtocolAnchorCause::Shadow { .. }
                            | ProtocolAnchorCause::SlotClause { .. })
                )),
                "the refusal retains an FR-218 typed visible-entry cause (skipped={skipped}): {refusals:?}"
            );
            refusals
        };
        let direct = protocol.replace("true or ", "");
        (check(&direct, false), check(protocol, true))
    };

    // A value produced in a sibling branch is outside this branch's entry.
    let (sibling_direct, sibling) = check_skipped(
        "protocol Flow using Complete over (input: M::Widget) on origin {\n\
           role R on M::Widget; role S on M::Widget;\n\
           run parallel Both {\n\
             branch left sequence Left { event Early by R as (left: Plain) { true }; }\n\
             branch right sequence Right { choice Pick by S visible () {\n\
               case yes when { true or left.ready } sequence Yes { }\n\
               case no when { false } sequence No { }\n\
             } }\n\
           } join all [left, right];\n\
           finish End as (outcome: Boolean) { true };\n\
         }",
        false,
    );
    assert!(sibling.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::SlotClause { .. })
    )));
    assert!(sibling_direct.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::SlotClause { .. })
    )));

    // An effect result exists only on the successful path of its attempt.
    let (effect_direct, effect) = check_skipped(
        "protocol Flow using Complete over (input: M::Widget) on origin {\n\
           role R on M::Widget; role S on M::Widget;\n\
           run sequence Main {\n\
             attempt Did by R on M::Widget::touch contracts [] as (did: Boolean) { true };\n\
             effect Applied of Did as (applied: Plain) { true };\n\
             choice Pick by R visible () { case yes when { true or applied.ready } sequence Yes { }\
               case no when { false } sequence No { } }\n\
           }\n\
           finish End as (outcome: Boolean) { true };\n\
         }",
        true,
    );
    assert!(effect.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::WrongObservation { .. })
    )));
    assert!(effect_direct.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::WrongObservation { .. })
    )));

    // The receive binder belongs to S, so R cannot inspect it.
    let (other_role_direct, other_role) = check_skipped(
        "protocol Flow using Complete over (input: M::Widget) on origin {\n\
           role R on M::Widget; role S on M::Widget;\n\
           channel ch from R to S carries Plain ordering unordered delivery unknown capacity 2 overflow block;\n\
           run sequence Main {\n\
             send Tx via ch as (tx: Plain) { true };\n\
             receive Rx via ch of Tx as (rx: Plain) { true };\n\
             choice Pick by R visible () { case yes when { true or rx.ready } sequence Yes { }\
               case no when { false } sequence No { } }\n\
           }\n\
           finish End as (outcome: Boolean) { true };\n\
         }",
        false,
    );
    assert!(other_role.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::WrongObservation { .. })
    )));
    assert!(other_role_direct.iter().any(|refusal| matches!(
        refusal.cause.as_ref(),
        CheckCause::ProtocolAnchor(cause)
            if matches!(cause.as_ref(), ProtocolAnchorCause::WrongObservation { .. })
    )));
}

/// TC-1308 row 22b (FR-513-AC-12, FR-113, FR-218-AC-17/18): a same-spelled
/// name of another owner is not a visible-entry case. A second binder of a
/// used name refuses `ambiguous_declaration`/`ambiguous-name` at that binder,
/// naming the first, and a guard that reads a name bound only in another
/// protocol refuses `missing_declaration`/`missing-name` at the read. When a
/// `true or` skips that read, it stays `ill_typed` (FSpec FR-006-AC-5).
#[trace(
    "FR-048-AC-4",
    "FR-513-AC-12",
    "FR-013-AC-3",
    "FSpec-FR-006-AC-5",
    "TC-1308"
)]
#[test]
fn spine_refuses_a_same_spelled_binder_and_an_other_protocol_read() {
    use filament_exact::IllTypedCause;
    use fsl_semantics::check::{CheckCause, ProtocolAnchorCause, ShadowedDeclaration};

    let refusals = |protocols: &str| {
        let source = format!(
            "{HEADER}model M = \"acme/orders\";\n\
             record Plain {{ ready: Boolean; }}\n\
             {protocols}"
        );
        let failure = protocol_check_stage(source.as_bytes(), CheckingLimits::default())
            .expect_err("the spine refuses the guard");
        let refusal = refusal_or_fault(failure).expect("a typed S3 refusal");
        let CompileRefusal::Check { refusals } = *refusal else {
            panic!("the spine reaches protocol checking: {refusal:?}");
        };
        refusals
    };

    for guard in ["rx.ready", "true or rx.ready"] {
        let found = refusals(&format!(
            "protocol Flow using Complete over (input: M::Widget) on origin {{\n\
               role R on M::Widget; role S on M::Widget;\n\
               channel ch from R to S carries Plain ordering unordered delivery unknown capacity 2 overflow block;\n\
               run parallel Both {{\n\
                 branch left sequence Left {{ event Earlier by R as (rx: Plain) {{ true }}; }}\n\
                 branch right sequence Right {{ send Tx via ch as (tx: Plain) {{ true }};\n\
                   receive Rx via ch of Tx as (rx: Plain) {{ true }};\n\
                   choice Pick by R visible () {{ case yes when {{ {guard} }} sequence Yes {{ }}\n\
                     case no when {{ false }} sequence No {{ }} }} }}\n\
               }} join all [left, right];\n\
               finish End as (outcome: Boolean) {{ true }};\n\
             }}"
        ));
        let shadow = found.iter().find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::ProtocolAnchor(cause)
                    if matches!(cause.as_ref(),
                        ProtocolAnchorCause::Shadow {
                            name,
                            shadowed: ShadowedDeclaration::Binder(_),
                            ..
                        } if name == "rx")
            )
        });
        let shadow = shadow.unwrap_or_else(|| panic!("second `rx` binder refuses: {found:?}"));
        assert_eq!(shadow.cause.code().as_str(), "ambiguous_declaration");
        assert_eq!(shadow.cause.cause(), Some("ambiguous-name"));
    }

    let other_protocol = |guard: &str| {
        refusals(&format!(
            "protocol First using Complete over (input: M::Widget) on origin {{\n\
               role R on M::Widget;\n\
               run sequence Main {{ event Early by R as (rx: Plain) {{ true }}; }}\n\
               finish End as (outcome: Boolean) {{ true }};\n\
             }}\n\
             protocol Second using Complete over (input: M::Widget) on origin {{\n\
               role R on M::Widget;\n\
               run sequence Main {{ choice Pick by R visible () {{\n\
                 case yes when {{ {guard} }} sequence Yes {{ }}\n\
                 case no when {{ false }} sequence No {{ }} }} }}\n\
               finish End as (outcome: Boolean) {{ true }};\n\
             }}"
        ))
    };

    // A reached read of a name bound only in the other protocol refuses
    // `missing-name` at the read.
    let found = other_protocol("rx.ready or true");
    assert!(
        found.iter().any(|refusal| {
            refusal.cause.code().as_str() == "missing_declaration"
                && refusal.cause.cause() == Some("missing-name")
        }),
        "the other-protocol read refuses missing-name: {found:?}"
    );

    // FSpec FR-006-AC-5: the same read in an operand a `true or` skips stays
    // `ill_typed`, so the type-judgment refusal fires first there.
    let skipped = other_protocol("true or rx.ready");
    let typed = skipped.iter().find(|refusal| {
        matches!(
            refusal.cause.as_ref(),
            CheckCause::ProtocolAnchor(cause)
                if matches!(cause.as_ref(), ProtocolAnchorCause::SlotClause { cause, .. }
                    if matches!(cause.as_ref(),
                        CheckCause::IllTyped(IllTypedCause::TypeMismatch)))
        )
    });
    let typed = typed
        .unwrap_or_else(|| panic!("the skipped other-protocol read stays ill_typed: {skipped:?}"));
    let CheckCause::ProtocolAnchor(anchor) = typed.cause.as_ref() else {
        unreachable!("matched above");
    };
    let ProtocolAnchorCause::SlotClause { span, .. } = anchor.as_ref() else {
        unreachable!("matched above");
    };
    assert_eq!(
        span.end - span.start,
        "rx".len(),
        "the refusal is located at the `rx` read: {typed:?}"
    );
    assert!(
        skipped
            .iter()
            .all(|refusal| refusal.cause.cause() != Some("missing-name")),
        "the typing refusal fires first, so no missing-name is reported: {skipped:?}"
    );
}

/// A guard reading the repeat body's binder checks as a post-test repeat.
#[trace("FR-880-AC-8", "FR-218-AC-33", "TC-1308")]
#[test]
fn spine_checks_post_test_repeat_guard_reading_the_body_binder() {
    let source = format!(
        "{HEADER}model M = \"acme/orders\";\n\
         record Plain {{ ready: Boolean; }}\n\
         protocol Flow using Complete over (input: M::Widget) on origin {{\n\
           role R on M::Widget;\n\
           run sequence Main {{\n\
             repeat Again by R visible (seen.ready) max 1 while {{ not seen.ready }}\n\
               sequence Body {{ event E by R as (seen: Plain) {{ true }}; }}\n\
             exhausted sequence Done {{ }}\n\
           }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let checked = protocol_check_stage(source.as_bytes(), CheckingLimits::default())
        .expect("post-test repeat checks through the spine");
    let protocol = checked
        .value()
        .package()
        .checked()
        .protocol("Flow")
        .expect("the declared protocol checks");
    let repeat = protocol
        .slots()
        .repeats()
        .first()
        .expect("the checked repeat");
    assert_eq!(protocol.slots().repeats().len(), 1);
    assert!(repeat.post_test());
    assert_eq!(repeat.maximum(), Some(1));
    assert!(repeat.decisions_read_body());
}

/// FR-048-AC-4 successor: repeat guards refuse a sibling-branch binder at
/// the spine with the typed FR-218 visible-entry cause, including when the
/// unavailable read is in a skipped Boolean operand.
#[trace("FR-048-AC-4", "FR-218-AC-17", "FR-513-AC-12", "TC-1308")]
#[test]
fn spine_refuses_repeat_guard_reads_outside_entry_visibility() {
    use fsl_semantics::check::{CheckCause, ProtocolAnchorCause};

    for (case, guard) in [("direct", "left.ready"), ("skipped", "true or left.ready")] {
        let source = format!(
            "{HEADER}model M = \"acme/orders\";\n\
             record Plain {{ ready: Boolean; }}\n\
             protocol Flow using Complete over (input: M::Widget) on origin {{\n\
               role R on M::Widget; role S on M::Widget;\n\
               run parallel Both {{\n\
                 branch left sequence Left {{ event Early by R as (left: Plain) {{ true }}; }}\n\
                 branch right sequence Right {{\n\
                   repeat Loop by S visible () max 1 while {{ {guard} }}\n\
                     sequence Body {{ event Tick by S as (tick: Plain) {{ true }}; }}\n\
                   exhausted sequence Exhausted {{ }}\n\
                 }}\n\
               }} join all [left, right];\n\
               finish End as (outcome: Boolean) {{ true }};\n\
             }}"
        );
        let failure = protocol_check_stage(source.as_bytes(), CheckingLimits::default())
            .expect_err("repeat guard with invisible sibling-branch binder refuses");
        let refusal = refusal_or_fault(failure).expect("typed S3 refusal");
        let CompileRefusal::Check { refusals } = *refusal else {
            panic!("the spine reaches protocol checking: {refusal:?}");
        };
        assert!(
            refusals.iter().any(|refusal| matches!(
                refusal.cause.as_ref(),
                CheckCause::ProtocolAnchor(cause)
                    if matches!(cause.as_ref(), ProtocolAnchorCause::SlotClause { .. })
            )),
            "the {case} repeat guard retains an FR-218 typed visible-entry refusal: {refusals:?}"
        );
    }
}

fn checked_protocol_source(bytes: &[u8]) -> CheckedUnit {
    protocol_check_stage(bytes, CheckingLimits::default())
        .unwrap_or_else(|failure| panic!("protocol source checks: {failure:?}"))
        .into_value()
}

/// FR-036-AC-8 / TC-114 row 7: registered definition closure is retained on
/// the spine's profile-aware check result, separately from protocol
/// use-site-kind admission.
#[trace("FR-036-AC-8", "TC-114")]
#[test]
fn profile_aware_spine_check_retains_closure_and_distinct_wrong_kind() {
    use fsl_semantics::library::bundle::{
        Definition, DefinitionCatalog, DefinitionRole, ReaderAuthority, ResolvedPackageLimits,
    };

    let root_identity = "filament.value.complete/v1";
    let authority = "agent-ix";
    let root_definition = Definition::from_exact_bytes(
        &ReaderAuthority::fixture(),
        authority,
        root_identity,
        DefinitionRole::ValueModelExpression,
        std::collections::BTreeSet::new(),
        Default::default(),
        b"registered protocol definition",
    )
    .unwrap();
    let root = root_definition.exact().clone();
    let catalog = DefinitionCatalog::new(vec![root_definition]).unwrap();
    let bytes = format!(
        "{HEADER}
         model M = \"acme/orders\";\n\
         protocol Flow using v over (input: M::Widget) on origin {{\n\
           role R on M::Widget; run sequence Main {{ }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(&identity(), bytes.as_bytes());
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("fixture model admits")
    .into_value();
    let result = crate::spine::check_with_profile_catalog(
        &parsed,
        super::ProfileCatalogInput {
            catalog: &catalog,
            limits: ResolvedPackageLimits::default(),
        },
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Cancel::new(),
        ),
    );
    let Err(super::ProfileCheckFailure::Check {
        failure,
        profile_uses,
    }) = result
    else {
        panic!("closure completes but protocol use-site kind refuses: {result:?}");
    };
    let refusal = refusal_or_fault(*failure).expect("typed use-site refusal");
    assert!(
        matches!(
            refusal.as_ref(),
            CompileRefusal::Check { refusals }
                if refusals.iter().any(|refusal| matches!(
                    refusal.cause.as_ref(),
                    fsl_semantics::check::CheckCause::ProtocolAnchor(cause)
                        if matches!(cause.as_ref(), fsl_semantics::check::ProtocolAnchorCause::WrongProfileKind { .. })
                ))
        ),
        "the use-site kind is a separate typed refusal: {refusal:?}"
    );
    let [use_result] = profile_uses.as_slice() else {
        panic!("one per-protocol profile use: {profile_uses:?}");
    };
    assert_eq!(use_result.source, parsed.source().reference().clone());
    assert_eq!(use_result.protocol, "Flow");
    assert_eq!(use_result.alias, "v");
    assert_eq!(use_result.selected.as_deref(), Some(root_identity));
    assert_eq!(
        use_result.required_kind,
        crate::spine::ProfileUseKind::Protocol
    );
    assert_eq!(
        use_result.admission,
        crate::spine::ProfileUseAdmission::WrongProfileKind
    );
    let crate::spine::ProfileClosureStatus::Complete(closure) = &use_result.closure else {
        panic!("the selected value profile closure completes: {use_result:?}");
    };
    assert_eq!(closure.selected(), &root);
}

/// FR-036-AC-8 / TC-114 row 7: a finite-global protocol selection is retained
/// as both a complete registered closure and an admitted use-site identity.
#[trace("FR-036-AC-8", "TC-114")]
#[test]
fn profile_aware_spine_check_admits_registered_finite_global_protocol() {
    use fsl_semantics::library::bundle::{
        Definition, DefinitionCatalog, DefinitionRole, ReaderAuthority, ResolvedPackageLimits,
    };

    let selected_identity = "filament.protocol.finite-global/v1";
    let definition = Definition::from_exact_bytes(
        &ReaderAuthority::fixture(),
        "agent-ix",
        selected_identity,
        DefinitionRole::Protocol,
        std::collections::BTreeSet::new(),
        Default::default(),
        b"registered finite-global protocol definition",
    )
    .unwrap();
    let selected = definition.exact().clone();
    let catalog = DefinitionCatalog::new(vec![definition]).unwrap();
    let bytes = format!(
        "{HEADER}model M = \"acme/orders\";\n\
         protocol Flow using Complete over (input: M::Widget) on origin {{\n\
           role R on M::Widget; run sequence Main {{ }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(&identity(), bytes.as_bytes());
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("fixture model admits")
    .into_value();
    let checked = crate::spine::check_with_profile_catalog(
        &parsed,
        super::ProfileCatalogInput {
            catalog: &catalog,
            limits: ResolvedPackageLimits::default(),
        },
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Cancel::new(),
        ),
    )
    .expect("registered finite-global selection admits")
    .into_value();
    let [use_result] = checked.profile_uses() else {
        panic!(
            "one retained protocol-profile use: {:?}",
            checked.profile_uses()
        );
    };
    assert_eq!(use_result.selected.as_deref(), Some(selected_identity));
    assert_eq!(
        use_result.admission,
        crate::spine::ProfileUseAdmission::Admitted
    );
    let crate::spine::ProfileClosureStatus::Complete(closure) = &use_result.closure else {
        panic!("registered protocol closure completes: {use_result:?}");
    };
    assert_eq!(closure.selected(), &selected);
}

/// FR-036-AC-8 / TC-114 row 7: a missing registered dependency is retained as
/// an exact typed closure cause, and the spine returns no complete package.
#[trace("FR-036-AC-8", "TC-114")]
#[test]
fn profile_aware_spine_check_refuses_an_omitted_protocol_definition() {
    use filament_semantic_value::selection::DefinitionRef;
    use fsl_semantics::library::bundle::{
        Definition, DefinitionCatalog, DefinitionRole, PackageError, ReaderAuthority,
        ResolvedPackageLimits,
    };

    let protocol = DefinitionRef::new("agent-ix", "filament.protocol.finite-global/v1").unwrap();
    let observation = Definition::from_exact_bytes(
        &ReaderAuthority::fixture(),
        "agent-ix",
        "filament.observation.binding/v1",
        DefinitionRole::Observation,
        [protocol.clone()].into_iter().collect(),
        Default::default(),
        b"registered observation definition",
    )
    .unwrap();
    let catalog = DefinitionCatalog::new(vec![observation]).unwrap();
    let bytes = format!(
        "{HEADER}profile ob = \"filament.observation.binding/v1\";\n\
         model M = \"acme/orders\";\n\
         protocol Flow using ob over (input: M::Widget) on origin {{\n\
           role R on M::Widget; run sequence Main {{ }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(&identity(), bytes.as_bytes());
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("fixture model admits")
    .into_value();
    let result = crate::spine::check_with_profile_catalog(
        &parsed,
        super::ProfileCatalogInput {
            catalog: &catalog,
            limits: ResolvedPackageLimits::default(),
        },
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Cancel::new(),
        ),
    );
    let Err(super::ProfileCheckFailure::Closure { profile_uses }) = result else {
        panic!("a profile with an omitted dependency refuses before package admission: {result:?}");
    };
    let [use_result] = profile_uses.as_slice() else {
        panic!("one profile closure failure: {profile_uses:?}");
    };
    assert_eq!(
        use_result.admission,
        crate::spine::ProfileUseAdmission::ClosureRefused
    );
    assert!(matches!(
        &use_result.closure,
        crate::spine::ProfileClosureStatus::Refused(
            fsl_semantics::library::profile_closure::ProfileClosureRefusal::Dependency(ref refusal)
        ) if matches!(
            refusal.cause,
            PackageError::MissingDefinition(ref missing) if missing == &protocol
        )
    ));
}

/// FR-040-AC-11 / TC-119 row 11: a typed protocol check value is discharged
/// only through exact FSL source/clause and formal Handler correspondence.
#[trace("FR-040-AC-8", "FR-040-AC-11", "TC-119")]
#[test]
fn protocol_check_proof_retains_goals_and_refuses_adverse_correspondence() {
    use filament_contract_model as ir;

    let bytes = format!(
        "{HEADER}
         model M = \"acme/orders\";\n\
         protocol Flow using Complete over (input: M::Widget) on origin {{\n\
           role R on M::Widget;\n\
           run sequence Main {{ check Ensure using v {{ true }}; }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(&identity(), bytes.as_bytes());
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("fixture model admits")
    .into_value();
    let checked = check_fixture(&parsed, &models, SpineLimits::default(), &Cancel::new())
        .expect("the typed protocol check passes S3")
        .into_value();
    let [site] = checked.protocol_check_sites() else {
        panic!(
            "one checked protocol check site: {:?}",
            checked.protocol_check_sites()
        );
    };

    let formal_source = ir::SourceIdentity::new(
        ir::SourceDocumentId::new("ProtocolProofs").unwrap(),
        ir::SourceRevision::new(1).unwrap(),
    );
    let formal_span = ir::SourceSpan::new(
        ir::SourceLocation::new(formal_source.clone(), 1, 1, 0).unwrap(),
        ir::SourceLocation::new(formal_source.clone(), 1, 5, 4).unwrap(),
    )
    .unwrap();
    let owner = ir::RequirementRef::new(
        ir::PackageId::new("test/protocol-proof").unwrap(),
        ir::RequirementId::new("Flow").unwrap(),
        ir::RequirementRevision::new(1).unwrap(),
    );
    let correspondence = crate::spine::ProtocolProofCorrespondence {
        fsl_source: checked.source().identity().clone(),
        protocol: site.protocol.clone(),
        clause: site.clause.clone(),
        fsl_region: site.region,
        formal_source: formal_source.clone(),
        formal_clause: ir::ClauseRef::new(owner.clone(), ir::ClauseId::new("ensure").unwrap()),
        expected_handler: ir::ExecutionPointName::new("validate").unwrap(),
        execution_point: ir::ExecutionPoint::Handler {
            name: ir::AnchorName::new("validate").unwrap().into(),
        },
        environment: ir::DeclarationEnvironment::new(owner, Vec::new(), Vec::new(), Vec::new())
            .unwrap(),
        expression: ir::Expression::new(
            ir::ExpressionKind::BooleanLiteral { value: true },
            formal_span,
        ),
    };
    let valid = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![correspondence.clone()],
    });
    let [proof] = valid.as_slice() else {
        panic!("one per-protocol proof result: {valid:?}");
    };
    assert_eq!(
        proof.disposition,
        crate::spine::ProtocolProofDisposition::Discharged
    );
    assert!(proof.causes.is_empty());
    assert_eq!(proof.goals.len(), 1);
    assert!(proof.goals[0].obligations().is_empty());
    assert!(matches!(
        checked.protocol_results(),
        [crate::spine::ProtocolResult::Cleared { declaration, .. }] if declaration == "Flow"
    ));

    let missing = checked.prove_protocols(&crate::spine::ProtocolProofRequest::default());
    assert_eq!(
        missing[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        missing[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::MissingCorrespondence { clause }] if clause == "Ensure"
    ));

    let duplicate = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![correspondence.clone(), correspondence.clone()],
    });
    assert_eq!(
        duplicate[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(duplicate[0].causes.iter().any(|cause| matches!(
        cause,
        crate::spine::ProtocolProofCause::DuplicateCorrespondence { clause } if clause == "Ensure"
    )));

    let mut foreign_source = correspondence.clone();
    foreign_source.fsl_source = SourceIdentity::new("foreign", "protocol");
    let mut foreign_clause = correspondence.clone();
    foreign_clause.clause = "Different".to_owned();
    let mut foreign_owner = correspondence.clone();
    let other_owner = ir::RequirementRef::new(
        ir::PackageId::new("test/protocol-proof").unwrap(),
        ir::RequirementId::new("OtherProtocol").unwrap(),
        ir::RequirementRevision::new(1).unwrap(),
    );
    foreign_owner.formal_clause =
        ir::ClauseRef::new(other_owner, ir::ClauseId::new("ensure").unwrap());
    let mut foreign_formal_source = correspondence.clone();
    foreign_formal_source.formal_source = ir::SourceIdentity::new(
        ir::SourceDocumentId::new("DifferentFormalSource").unwrap(),
        ir::SourceRevision::new(1).unwrap(),
    );
    let mut wrong_point = correspondence.clone();
    wrong_point.execution_point = ir::ExecutionPoint::Pre {
        operation: ir::AnchorName::new("validate").unwrap().into(),
    };
    let mut substituted_handler = correspondence;
    substituted_handler.execution_point = ir::ExecutionPoint::Handler {
        name: ir::AnchorName::new("different_handler").unwrap().into(),
    };
    let foreign_source_result = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![foreign_source],
    });
    assert_eq!(
        foreign_source_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        foreign_source_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::ForeignSource { clause }] if clause == "Ensure"
    ));

    let foreign_clause_result = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![foreign_clause],
    });
    assert_eq!(
        foreign_clause_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        foreign_clause_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::ForeignClause { clause }] if clause == "Different"
    ));

    let foreign_owner_result = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![foreign_owner],
    });
    assert_eq!(
        foreign_owner_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        foreign_owner_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::ClauseOwner { clause }] if clause == "Ensure"
    ));

    let foreign_formal_source_result =
        checked.prove_protocols(&crate::spine::ProtocolProofRequest {
            correspondences: vec![foreign_formal_source],
        });
    assert_eq!(
        foreign_formal_source_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        foreign_formal_source_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::FormalSource { clause }] if clause == "Ensure"
    ));

    let wrong_point_result = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![wrong_point],
    });
    assert_eq!(
        wrong_point_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        wrong_point_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::ExecutionPoint { clause }] if clause == "Ensure"
    ));

    let substituted_handler_result = checked.prove_protocols(&crate::spine::ProtocolProofRequest {
        correspondences: vec![substituted_handler],
    });
    assert_eq!(
        substituted_handler_result[0].disposition,
        crate::spine::ProtocolProofDisposition::Refused
    );
    assert!(matches!(
        substituted_handler_result[0].causes.as_slice(),
        [crate::spine::ProtocolProofCause::ExecutionPoint { clause }] if clause == "Ensure"
    ));
}

/// FR-514-AC-8 (TC-1309 row 13): `T0` is a function, a post claim, a temporal
/// clause and a protocol with a check. Its `Complete` inventory holds one
/// obligation row per pending obligation, each with its exact capability kind
/// and the ordinal of the requirement form that holds its span.
#[trace("FR-514-AC-8", "TC-1309")]
#[test]
fn t0_inventory_gives_every_obligation_its_owning_requirement_form() {
    use filament_contract_model::source_obligation::{
        SourceDeclarationHandle, SourceInventoryIdentity, SourcePendingObligationKind,
    };

    static SOURCE: OnceLock<SourceIdentity> = OnceLock::new();
    let source = SOURCE.get_or_init(|| SourceIdentity::new("agent-ix", "test:t0-inventory"));
    let text = format!(
        "{HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model M = \"acme/orders\";\n\
         function g using v(x: Int[0, 9]): Int[0, 10] pure {{ x + 1 }}\n\
         post Keep using v on M::Widget::touch {{ true }}\n\
         temporal Due using inf over (input: M::Widget) clock \"model-steps\" on origin {{ always holds(true) }}\n\
         protocol Fill using Complete over (input: M::Widget) on origin {{\n\
           role R on M::Widget;\n\
           requires temporal Due;\n\
           run sequence Main {{ check After using v {{ true }}; }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(source, text.as_bytes());
    let (_, packages) = widget_with_touch(&[]);
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("model and profile selections admit")
    .into_value();
    let checked = check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "t0-inventory".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Cancel::new(),
        ),
    );
    let unit = checked.as_ref().expect("T0 checks").value();
    let obligations = unit.type_report().obligations();
    assert!(
        obligations.len() >= 4,
        "value, post, temporal and protocol obligations"
    );
    let formal = filament_contract_model::SourceIdentity::new(
        filament_contract_model::SourceDocumentId::new("NativeTypes0").expect("a document id"),
        filament_contract_model::SourceRevision::new(1).expect("a revision"),
    );
    let outcome = crate::source_inventory::fsl_inventory(Some(&parsed), &checked, &formal)
        .expect("a Complete inventory for a unit with post, temporal and protocol obligations");
    let found: Vec<(String, usize)> = outcome
        .items()
        .iter()
        .filter_map(|row| match row.identity() {
            SourceInventoryIdentity::PendingObligation(id) => {
                let SourcePendingObligationKind::CapabilityKind(label) = &id.kind else {
                    panic!("every obligation carries its capability kind");
                };
                let SourceDeclarationHandle(owner) = id.site.declaration;
                Some((label.to_string(), owner))
            }
            _ => None,
        })
        .collect();
    assert_eq!(found.len(), obligations.len());
    // Requirement forms in source order: g = 0, Keep = 1, Due = 2, Fill = 3;
    // the expected owner is read from where each obligation sits in the text.
    let starts: Vec<usize> = ["function g", "post Keep", "temporal Due", "protocol Fill"]
        .iter()
        .map(|form| text.find(form).expect("the declaration is present"))
        .collect();
    for (pending, (label, owner)) in obligations.iter().zip(&found) {
        assert_eq!(label, pending.capability_kind());
        let expected = starts
            .iter()
            .rposition(|start| *start <= pending.span().start)
            .expect("a requirement form holds the span");
        assert_eq!(*owner, expected, "{label} at {:?}", pending.span());
    }
    let labels: std::collections::BTreeSet<&str> =
        found.iter().map(|(label, _)| label.as_str()).collect();
    for label in [
        "value-validity",
        "global-conformance",
        "operation-contract",
        "temporal-satisfaction",
    ] {
        assert!(labels.contains(label), "{label} in {labels:?}");
    }
    let protocol_check = found
        .iter()
        .find(|(label, _)| label == "global-conformance")
        .expect("the protocol check obligation");
    assert_eq!(
        protocol_check.1, 3,
        "the check belongs to the protocol form"
    );
}

/// FR-514-AC-1: the checked unit retains source-owned declaration type facts,
/// with no source identity copied into the report.
#[trace("FR-514-AC-1")]
#[test]
fn checked_unit_type_report_lists_its_checked_declarations() {
    use fsl_semantics::check::NodeTag;

    static SOURCE: OnceLock<SourceIdentity> = OnceLock::new();
    let source = SOURCE.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle"));
    let text = format!(
        "{HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model M = \"acme/orders\";\n\
         function g using v(x: Int[0, 9]): Int[0, 10] pure {{ x + 1 }}\n\
         function f using v(x: Int[0, 9]): Int[0, 10] pure {{ g(x) }}\n\
         post Keep using v on M::Widget::touch {{ true }}\n\
         temporal Due using inf over (input: M::Widget) clock \"model-steps\" on origin {{ always holds(true) }}\n\
         protocol Fill using Complete over (input: M::Widget) on origin {{\n\
           role R on M::Widget;\n\
           requires temporal Due;\n\
           run sequence Main {{ check After using v {{ true }}; }}\n\
           finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    );
    let parsed = parse_named(source, text.as_bytes());
    let (_, packages) = widget_with_touch(&[]);
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("model and profile selections admit")
    .into_value();
    let checked = check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "type-report".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &Cancel::new(),
        ),
    )
    .expect("function, post-claim, and protocol checks")
    .into_value();
    let declarations = checked.type_report().declarations();
    assert!(declarations
        .windows(2)
        .all(|pair| pair[0].node() < pair[1].node()));
    let functions: Vec<_> = declarations
        .iter()
        .filter(|declaration| declaration.kind() == NodeTag::Function)
        .collect();
    assert_eq!(
        functions.len(),
        2,
        "both function declarations are retained"
    );
    assert!(functions
        .iter()
        .all(|declaration| declaration.value_type().is_some()));
    assert!(!checked.type_report().requirements().is_empty());
    assert!(checked
        .type_report()
        .requirements()
        .iter()
        .all(|requirement| requirement.span().start < requirement.span().end));
    assert_eq!(
        checked.type_report().requirements().len(),
        checked
            .type_report()
            .requirements()
            .iter()
            .map(|requirement| requirement.occurrence())
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        "each checked requirement occurrence has one report row"
    );
    assert!(checked
        .type_report()
        .requirements()
        .iter()
        .any(|requirement| {
            capability_wire(requirement.record().requirements().kind()) == "value-validity"
        }));
    let source_text = checked.source().text();
    let report_slice = |span: fsl_foundation::Span| {
        source_text
            .get(span.start..span.end)
            .expect("report spans index the source unit")
    };
    let post_start = source_text
        .find("post Keep")
        .expect("the post claim is present");
    let post_end = source_text
        .find("temporal Due")
        .expect("the temporal claim follows the post claim");
    let check_start = source_text
        .find("check After")
        .expect("the protocol check claim is present");
    let check_end = source_text
        .find("finish End")
        .expect("the protocol finish follows the check claim");
    let exact_body_span = |range: std::ops::Range<usize>| {
        let relative = source_text[range.clone()]
            .find("true")
            .expect("the claim body contains true");
        fsl_foundation::Span {
            start: range.start + relative,
            end: range.start + relative + "true".len(),
        }
    };
    let post_claim_span = exact_body_span(post_start..post_end);
    let protocol_check_span = exact_body_span(check_start..check_end);
    assert!(checked
        .type_report()
        .requirements()
        .iter()
        .filter(|requirement| {
            capability_wire(requirement.record().requirements().kind()) == "value-validity"
        })
        .any(|requirement| report_slice(requirement.span()) == "x + 1"));
    assert!(checked
        .type_report()
        .obligations()
        .iter()
        .any(|obligation| obligation.capability_kind() == "value-validity"));
    assert!(
        checked
            .type_report()
            .obligations()
            .iter()
            .any(|obligation| {
                obligation.capability_kind() == "operation-contract"
                    && obligation.span() == post_claim_span
            }),
        "the post claim has one operation-contract obligation at its exact span"
    );
    assert!(checked
        .type_report()
        .obligations()
        .iter()
        .all(|obligation| obligation.state() == super::ObligationState::Pending));
    let temporal_requirements: Vec<_> = checked
        .type_report()
        .obligations()
        .iter()
        .filter(|obligation| obligation.capability_kind() == "temporal-satisfaction")
        .collect();
    assert_eq!(temporal_requirements.len(), 2);
    assert!(temporal_requirements
        .iter()
        .all(|obligation| { obligation.span().start < obligation.span().end }));
    assert!(
        temporal_requirements
            .iter()
            .any(|obligation| report_slice(obligation.span()) == "Due"),
        "temporal obligation spans: {:?}",
        temporal_requirements
            .iter()
            .map(|obligation| report_slice(obligation.span()))
            .collect::<Vec<_>>()
    );
    let true_spans: Vec<_> = checked
        .type_report()
        .obligations()
        .iter()
        .filter(|obligation| report_slice(obligation.span()) == "true")
        .map(|obligation| obligation.span())
        .collect();
    assert!(
        true_spans.iter().any(|span| {
            (post_start..post_end).contains(&span.start)
                && (post_start..post_end).contains(&span.end)
        }),
        "the post claim's pending obligation is located in its own body"
    );
    assert!(
        true_spans.iter().any(|span| {
            (check_start..check_end).contains(&span.start)
                && (check_start..check_end).contains(&span.end)
        }),
        "the protocol check's pending obligation is located in its own body"
    );
    let global_conformance: Vec<_> = checked
        .type_report()
        .obligations()
        .iter()
        .filter(|obligation| obligation.capability_kind() == "global-conformance")
        .collect();
    assert_eq!(global_conformance.len(), 1);
    assert_eq!(global_conformance[0].span(), protocol_check_span);
}

/// FR-480-AC-2/AC-8 and FR-514-AC-2: aggregate type resolution returns two
/// checked units sharing the package graph, each with only its own report.
#[trace("FR-480-AC-2", "FR-480-AC-8", "FR-514-AC-2")]
#[test]
fn aggregate_check_returns_source_bound_units_and_reports() {
    use fsl_semantics::check::NodeTag;

    static SOURCE_A: OnceLock<SourceIdentity> = OnceLock::new();
    static SOURCE_B: OnceLock<SourceIdentity> = OnceLock::new();
    let source_a =
        SOURCE_A.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:unit-a"));
    let source_b =
        SOURCE_B.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:unit-b"));
    let a = parse_named(
        source_a,
        format!("{HEADER}record Point {{ x: Integer; }}").as_bytes(),
    );
    let b = parse_named(
        source_b,
        format!("{HEADER}function px using v(p: Point): Integer pure {{ p.x + 1 }}").as_bytes(),
    );
    let dependencies = DependencyInput::default();
    let admitted = admit_parsed_unit_list(vec![b, a], &dependencies)
        .expect("the distinct source units are admitted");
    let checked = check_units(
        &admitted,
        crate::spine::UnitCheckOptions::new(
            "aggregate-package".to_owned(),
            &AdmittedModels::default(),
            &dependencies,
            SpineLimits::default(),
            &Cancel::new(),
        ),
    )
    .expect("cross-unit type references check")
    .into_value();
    let [checked_a, checked_b] = checked.as_slice() else {
        panic!("one checked unit per canonical source is returned");
    };
    assert_eq!(checked_a.source().identity(), source_a);
    assert_eq!(checked_b.source().identity(), source_b);
    assert!(Arc::ptr_eq(
        checked_a.shared_package(),
        checked_b.shared_package()
    ));
    assert_eq!(checked_a.type_report().declarations().len(), 1);
    assert_eq!(checked_b.type_report().declarations().len(), 1);
    assert!(checked_a.type_report().requirements().is_empty());
    assert!(!checked_b.type_report().requirements().is_empty());
    assert!(checked_b
        .type_report()
        .requirements()
        .iter()
        .all(|requirement| requirement.span().start < requirement.span().end));
    assert_eq!(
        checked_b.type_report().declarations()[0].kind(),
        NodeTag::Function
    );
}

/// FR-480-AC-4: each source unit's admitted profile alias remains available
/// while the aggregate namespace checks declarations from later units.
#[trace("FR-480-AC-4")]
#[test]
fn aggregate_check_resolves_profiles_selected_under_later_unit_aliases() {
    static SOURCE_A: OnceLock<SourceIdentity> = OnceLock::new();
    static SOURCE_B: OnceLock<SourceIdentity> = OnceLock::new();
    let source_a =
        SOURCE_A.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:profile-a"));
    let source_b =
        SOURCE_B.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:profile-b"));
    let a = parse_named(
        source_a,
        b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction from_v using v(x: Int[0, 9]): Boolean pure { x < 5 }",
    );
    let b = parse_named(
        source_b,
        b"language \"ix:native\" edition \"1-draft\";\nprofile w = \"filament.value.complete/v1\";\nfunction from_w using w(x: Int[0, 9]): Boolean pure { x < 5 }",
    );
    let dependencies = DependencyInput::default();
    let admitted = admit_parsed_unit_list(vec![b, a], &dependencies)
        .expect("distinct source units are admitted");
    let checked = check_units(
        &admitted,
        crate::spine::UnitCheckOptions::new(
            "aggregate-profile-package".to_owned(),
            &AdmittedModels::default(),
            &dependencies,
            SpineLimits::default(),
            &Cancel::new(),
        ),
    )
    .expect("both source-local profile aliases resolve")
    .into_value();
    assert_eq!(checked.len(), 2);
    assert!(checked
        .iter()
        .all(|unit| unit.type_report().declarations().len() == 1));
}

/// FR-514-AC-5, FR-480-AC-6 and FR-091-AC-47: aggregate quantity failures preserve their
/// topology cause, dependency edges, declaration span and owning source.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-17")]
#[trace("FR-514-AC-5", "FR-480-AC-6", "FR-091-AC-47", "TC-1309")]
#[test]
fn aggregate_quantity_cycles_and_zero_scale_name_the_declaration_source() {
    fn refusal(documents: &[(&str, &str)]) -> (Box<CompileRefusal>, Vec<SourceIdentity>) {
        let identities: Vec<_> = documents
            .iter()
            .map(|(identity, _)| SourceIdentity::new("agent-ix", *identity))
            .collect();
        let parsed = documents
            .iter()
            .zip(&identities)
            .map(|((_, source), identity)| {
                parse_named(identity, format!("{HEADER}{source}").as_bytes())
            })
            .collect();
        let admitted = admit_parsed_unit_list(parsed, &DependencyInput::default())
            .expect("distinct source documents are admitted");
        let Err(StageFailure::Refused(refusal)) = check_units(
            &admitted,
            crate::spine::UnitCheckOptions::new(
                "aggregate-quantity-cycle".to_owned(),
                &AdmittedModels::default(),
                &DependencyInput::default(),
                SpineLimits::default(),
                &Cancel::new(),
            ),
        ) else {
            panic!("the invalid aggregate quantity declarations are refused");
        };
        (refusal, identities)
    }

    fn assert_region_source(
        refusal: &CompileRefusal,
        expected_source: &SourceIdentity,
        source_body: &str,
        declaration_kind: &str,
        declaration_name: &str,
    ) {
        let region = refusal
            .region()
            .expect("the declaration has a source region");
        assert_eq!(
            region.source().identity(),
            expected_source.identity.as_str()
        );
        let source = format!("{HEADER}{source_body}");
        let marker = format!("{declaration_kind} {declaration_name}");
        let start = source
            .find(&marker)
            .expect("the expected declaration is in its source")
            + declaration_kind.len()
            + 1;
        let end = start + declaration_name.len();
        assert_eq!(
            region.start(),
            u64::try_from(start).expect("source is small")
        );
        assert_eq!(region.end(), u64::try_from(end).expect("source is small"));
    }

    let document_one = (
        "test:lifecycle:quantity-zero-a",
        "dimension T; unit z : T = rational(0, 1) * z2; unit z2 : T = rational(1, 1);",
    );
    let document_two = (
        "test:lifecycle:quantity-self-b",
        "dimension L; unit u_self : L = rational(1, 1) * u_self;",
    );
    let (zero_scale, identities) = refusal(&[document_one, document_two]);
    assert_eq!(zero_scale.code(), Code::InvalidPackage);
    assert_eq!(zero_scale.cause(), Some("invalid-value"));
    assert_region_source(&zero_scale, &identities[0], document_one.1, "unit", "z");
    let zero_region = zero_scale
        .region()
        .expect("U11q's first refusal has a source region");
    assert_eq!(
        zero_region.source().authority(),
        "agent-ix",
        "[doc1, doc2] names doc1's source authority"
    );
    assert_eq!(
        zero_region.source().identity(),
        document_one.0,
        "[doc1, doc2] attributes the zero-scale refusal to doc1"
    );

    let (single_cycle, identities) = refusal(&[document_two, document_one]);
    assert_eq!(single_cycle.code(), Code::InvalidPackage);
    assert_eq!(single_cycle.cause(), Some("definition-cycle"));
    assert_region_source(
        &single_cycle,
        &identities[0],
        document_two.1,
        "unit",
        "u_self",
    );
    let cycle_region = single_cycle
        .region()
        .expect("U11q's second refusal has a source region");
    assert_eq!(
        cycle_region.source().authority(),
        "agent-ix",
        "[doc2, doc1] names doc2's source authority"
    );
    assert_eq!(
        cycle_region.source().identity(),
        document_two.0,
        "[doc2, doc1] attributes the cycle refusal to doc2"
    );
    let CompileRefusal::Assembly {
        refusal: assembly_refusal,
        ..
    } = single_cycle.as_ref()
    else {
        panic!("quantity cycles are assembler refusals");
    };
    // FR-091-AC-47: a unit-graph cycle is a topology refusal retaining its
    // edges from the least unit by source position.
    assert_eq!(
        assembly_refusal.pairs()[0].first().cause,
        fsl_semantics::check::AssemblyCause::UnitGraphTopology {
            fault: fsl_semantics::check::TopologyFault::TargetCycle,
            retained: vec![fsl_semantics::check::TopologyRetained::Edge {
                from: "u_self".to_owned(),
                to: "u_self".to_owned(),
            }],
        }
    );

    let (cross_unit_cycle, identities) = refusal(&[
        (
            "test:lifecycle:quantity-cross-a",
            "dimension T; unit z : T = rational(2, 1) * z2;",
        ),
        (
            "test:lifecycle:quantity-cross-b",
            "unit z2 : T = rational(2, 1) * z;",
        ),
    ]);
    assert_eq!(cross_unit_cycle.code(), Code::InvalidPackage);
    assert_eq!(cross_unit_cycle.cause(), Some("definition-cycle"));
    assert_region_source(
        &cross_unit_cycle,
        &identities[0],
        "dimension T; unit z : T = rational(2, 1) * z2;",
        "unit",
        "z",
    );
    let CompileRefusal::Assembly {
        refusal: assembly_refusal,
        ..
    } = cross_unit_cycle.as_ref()
    else {
        panic!("quantity cycles are assembler refusals");
    };
    assert_eq!(
        assembly_refusal.pairs()[0].first().cause,
        fsl_semantics::check::AssemblyCause::UnitGraphTopology {
            fault: fsl_semantics::check::TopologyFault::TargetCycle,
            retained: vec![
                fsl_semantics::check::TopologyRetained::Edge {
                    from: "z".to_owned(),
                    to: "z2".to_owned(),
                },
                fsl_semantics::check::TopologyRetained::Edge {
                    from: "z2".to_owned(),
                    to: "z".to_owned(),
                },
            ],
        }
    );

    let (dimension_cycle, identities) = refusal(&[
        ("test:lifecycle:dimension-cycle-a", "dimension A = B;"),
        ("test:lifecycle:dimension-cycle-b", "dimension B = A;"),
    ]);
    assert_eq!(dimension_cycle.code(), Code::InvalidPackage);
    assert_eq!(dimension_cycle.cause(), Some("definition-cycle"));
    assert_region_source(
        &dimension_cycle,
        &identities[0],
        "dimension A = B;",
        "dimension",
        "A",
    );
    let CompileRefusal::Assembly {
        refusal: assembly_refusal,
        ..
    } = dimension_cycle.as_ref()
    else {
        panic!("dimension cycles are assembler refusals");
    };
    assert!(matches!(
        &assembly_refusal.pairs()[0].first().cause,
        fsl_semantics::check::AssemblyCause::QuantityCycle { edges }
            if edges == &[("A".to_owned(), "B".to_owned()), ("B".to_owned(), "A".to_owned())]
    ));
}

/// FR-480-AC-1: I1 has a public composition path for all model selections in
/// an admitted list, preserving every unit's alias and admitting the shared
/// identity once through the aggregate meter.
#[trace("FR-480-AC-1")]
#[test]
fn aggregate_model_selection_admits_selections_from_every_unit() {
    static SOURCE_A: OnceLock<SourceIdentity> = OnceLock::new();
    static SOURCE_B: OnceLock<SourceIdentity> = OnceLock::new();
    let source_a =
        SOURCE_A.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:model-a"));
    let source_b =
        SOURCE_B.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:model-b"));
    let a = parse_named(
        source_a,
        format!(
            "{HEADER}model A = \"acme/orders\";\n\
             function fa using v(x: Int[0, 9]): Boolean pure {{ x > 0 }}"
        )
        .as_bytes(),
    );
    let b = parse_named(
        source_b,
        format!(
            "{HEADER}model B = \"acme/orders\";\n\
             function fb using v(x: Int[0, 9]): Boolean pure {{ x > 0 }}"
        )
        .as_bytes(),
    );
    let dependencies = DependencyInput::default();
    let admitted = admit_parsed_unit_list(vec![b, a], &dependencies)
        .expect("distinct source units are admitted");
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let selected = select_units(
        &admitted,
        &packages,
        ModelNormalizationLimits::default(),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect("the aggregate model selections are admitted")
    .into_value();
    assert_eq!(selected.models().len(), 2);
    assert_eq!(
        selected
            .models()
            .iter()
            .map(|model| model.alias.as_str())
            .collect::<Vec<_>>(),
        ["A", "B"]
    );
}

/// FR-480-AC-8: E4 accepts a clock selection whose source is a non-first
/// root unit in the checked package and routes it to emission.
#[trace("FR-480-AC-8")]
#[test]
fn aggregate_package_accepts_temporal_selection_from_later_source() {
    use fsl_forms::DeclarationForm;
    use fsl_package::ClockConfiguration;

    static SOURCE_A: OnceLock<SourceIdentity> = OnceLock::new();
    static SOURCE_B: OnceLock<SourceIdentity> = OnceLock::new();
    let source_a =
        SOURCE_A.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:temporal-a"));
    let source_b =
        SOURCE_B.get_or_init(|| SourceIdentity::new("agent-ix", "test:lifecycle:temporal-b"));
    let header =
        format!("{HEADER}profile ev = \"filament.temporal.event-position.false-extension/v1\";\n");
    let a_text = format!(
        "{header}model M = \"acme/orders\";\n\
         record Point {{ x: Int[0, 9]; }}\n\
         temporal Root using ev over (input: M::Widget) clock \"model-steps\" on origin {{ eventually[0,1] holds(true) }}"
    );
    let a = parse_named(source_a, a_text.as_bytes());
    // FR-480: a model alias resolves only in the unit that declares it, so
    // the later source binds its own `M` to write `M::Widget`.
    let b_text = format!(
        "{header}model M = \"acme/orders\";\n\
         temporal Due using ev over (input: M::Widget) clock \"model-steps\" on origin {{ eventually[0,1] holds(true) }}"
    );
    let b = parse_named(source_b, b_text.as_bytes());
    let temporal_span = b
        .unit()
        .forms()
        .iter()
        .find(|form| matches!(form.form(), DeclarationForm::Temporal(_)))
        .expect("the later source contains Due")
        .span();
    let first_temporal_span = a
        .unit()
        .forms()
        .iter()
        .find(|form| matches!(form.form(), DeclarationForm::Temporal(_)))
        .expect("the first source contains Root")
        .span();
    let dependencies = DependencyInput::default();
    let admitted = admit_parsed_unit_list(vec![b, a], &dependencies)
        .expect("the distinct source units are admitted");
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select_units(
        &admitted,
        &packages,
        ModelNormalizationLimits::default(),
        SourceLimits::default(),
        &Cancel::new(),
    )
    .expect("the later source's model is admitted")
    .into_value();
    let checked = check_units(
        &admitted,
        crate::spine::UnitCheckOptions::new(
            "aggregate-temporal-package".to_owned(),
            &models,
            &dependencies,
            SpineLimits::default(),
            &Cancel::new(),
        ),
    )
    .expect("the aggregate temporal clause checks")
    .into_value();
    assert_eq!(checked[0].source().identity(), source_a);
    let first_selection = fsl_package::temporal_clock_selection(
        checked[0].source().reference().clone(),
        first_temporal_span,
        ClockConfiguration::EventPosition {
            sequence_authority: "aggregate-events".into(),
        },
    );
    let selection = fsl_package::temporal_clock_selection(
        checked[1].source().reference().clone(),
        temporal_span,
        ClockConfiguration::EventPosition {
            sequence_authority: "aggregate-events".into(),
        },
    );
    let emitted = package_with_temporal_selections(
        &checked[0],
        &[first_selection, selection],
        PackageEmissionLimits::default(),
        &Cancel::new(),
    )
    .expect("a selection for a later root source is not surplus")
    .into_value();
    assert!(!emitted.package().bytes().is_empty());

    let uncompiled = fsl_package::temporal_clock_selection(
        fsl_foundation::source::provenance::RawSourceRef::new(
            "test:lifecycle:uncompiled",
            "uncompiled:1",
        )
        .expect("the uncompiled source reference is valid"),
        temporal_span,
        ClockConfiguration::EventPosition {
            sequence_authority: "aggregate-events".into(),
        },
    );
    let refusal = package_with_temporal_selections(
        &checked[0],
        &[uncompiled],
        PackageEmissionLimits::default(),
        &Cancel::new(),
    )
    .expect_err("a selection for a source outside the checked package is refused");
    let refusal = refusal_or_fault(refusal).expect("the surplus selection is a refusal");
    assert!(matches!(
        &*refusal,
        CompileRefusal::Emit(
            fsl_package_base::EmitRefusal::SurplusTemporalClockSelection { .. },
            _
        )
    ));
}

/// FR-503-AC-3 (TC-1298 row 4): the compile continuation emits clean
/// siblings byte-for-byte and returns the ordered refusal payload without a
/// package.
#[trace("TC-1298", "FR-503-AC-3")]
#[test]
fn syntax_refusal_does_not_suppress_clean_protocol_emission() {
    use crate::spine::ProtocolResult;
    use fsl_package::{emit, ProtocolEmissionResult};

    let source = |protocols: &str| format!("{HEADER}model M = \"acme/orders\";\n{protocols}");
    let standalone_nodes = |name: &str| {
        let checked = checked_protocol_source(source(&protocol_source(name, true)).as_bytes());
        let emission = emit(
            checked.package(),
            &fsl_package::EmitRequest::new(EmitLimits::fixture())
                .through_original_operation()
                .protocol_results(),
        )
        .expect("a standalone protocol emits");
        let [ProtocolEmissionResult::Emitted { nodes, .. }] = emission.results() else {
            panic!("one standalone protocol emits: {:?}", emission.results());
        };
        nodes.clone()
    };
    let w_nodes = standalone_nodes("W");
    let z_nodes = standalone_nodes("Z");

    let unit = source(&format!(
        "{}\n{}\n{}",
        protocol_source("W", true),
        protocol_source("X", false),
        protocol_source("Z", true)
    ));
    let failure = crate::compile_package(crate::CompileRequest::new(
        crate::spine::compile::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: unit.as_bytes(),
        },
        &fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model packages admit"),
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
    ))
    .expect_err("X's syntax refusal prevents a unit package");
    assert_eq!(failure.code(), Code::InvalidSyntax);
    let results = failure
        .protocol_results()
        .expect("compile carries per-protocol results");
    let [ProtocolResult::Emitted {
        declaration: w,
        nodes: emitted_w,
        ..
    }, ProtocolResult::Refused { declaration: x, .. }, ProtocolResult::Emitted {
        declaration: z,
        nodes: emitted_z,
        ..
    }] = results
    else {
        panic!("ordered W/X/Z results: {results:?}");
    };
    assert_eq!(w, "W");
    assert_eq!(x, "X");
    assert_eq!(z, "Z");
    assert_eq!(emitted_w, &w_nodes);
    assert_eq!(emitted_z, &z_nodes);
}

/// FR-510-AC-5: continuation retains a graph for the clean sibling when one
/// protocol refuses, but exposes neither a subject nor partial references.
#[trace("FR-510-AC-5", "TC-1305")]
#[test]
fn a_continued_protocol_refusal_has_no_subject_or_partial_reference_rows() {
    let unit = format!(
        "{HEADER}model M = \"acme/orders\";\n\
         function base using v(x: Int[0, 9]): Int[0, 10] pure {{ x + 1 }}\n\
         function answer using v(x: Int[0, 9]): Int[0, 10] pure {{ base(x) }}\n\
         {}\n\
         {}",
        protocol_source("W", true),
        protocol_source("X", true).replace("M::Widget", "M::Absent")
    );
    let cancel = Cancel::new();
    let parsed =
        super::parse_for_continuation(&request(unit.as_bytes()), SourceLimits::default(), &cancel)
            .expect("the attributed protocol refusal is continuable")
            .into_value();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("the fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .expect("the fixture model admits")
    .into_value();
    let checked = super::check_for_continuation::<fsl_package::UseEmissionBudget>(
        super::CheckSubject::from(&parsed),
        UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            SpineLimits::default(),
            &cancel,
        ),
        None,
    )
    .expect("the compiler retains the clean sibling graph")
    .into_value();
    assert!(checked
        .protocol_results()
        .iter()
        .any(|result| matches!(result, super::super::ProtocolResult::Refused { declaration, .. } if declaration == "X")));
    assert!(!checked
        .package()
        .checker_record()
        .protocol_refusals()
        .is_empty());
    assert!(checked.static_subject().is_err());
    assert!(checked
        .package()
        .checker_record()
        .dependency_references()
        .is_empty());
}

/// FR-098: a replay recompile of a source-unit list keeps the continuation
/// past a protocol refusal, as the single-unit continuation does, and a
/// non-continuing check refuses at the first protocol failure.
#[trace("FR-098-AC-1")]
#[test]
fn check_units_continues_past_a_protocol_refusal_only_when_asked() {
    let unit = format!(
        "{HEADER}model M = \"acme/orders\";\n{}\n{}",
        protocol_source("W", true),
        protocol_source("X", true).replace("M::Widget", "M::Absent")
    );
    let cancel = Cancel::new();
    let dependencies = DependencyInput::default();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("the fixture model package input");
    let run = |continue_protocol_refusals| {
        let parsed = super::parse_for_continuation(
            &request(unit.as_bytes()),
            SourceLimits::default(),
            &cancel,
        )
        .expect("the attributed protocol refusal is continuable")
        .into_value();
        let admitted =
            admit_parsed_unit_list(vec![parsed], &dependencies).expect("the unit is admitted");
        let models = super::select_units(
            &admitted,
            &packages,
            ModelNormalizationLimits::default(),
            SourceLimits::default(),
            &cancel,
        )
        .expect("the fixture model admits")
        .into_value();
        check_units_controlled::<fsl_package::UseEmissionBudget>(
            &admitted,
            UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &dependencies,
                SpineLimits::default(),
                &cancel,
            ),
            super::CheckControls {
                continue_protocol_refusals,
                ..Default::default()
            },
        )
    };
    assert!(run(false).is_err(), "the first protocol refusal stops");
    let checked = run(true)
        .expect("the continuation keeps the clean sibling graph")
        .into_value();
    assert!(checked[0].static_subject().is_err());
    assert!(!checked[0]
        .package()
        .checker_record()
        .protocol_refusals()
        .is_empty());
}

/// FR-503-AC-4..5 (TC-1298 rows 5-6): an S3 refusal is attached to the
/// declaration and source index the checker owns, while clean siblings pass.
#[trace("TC-1298", "FR-503-AC-4", "FR-503-AC-5")]
#[test]
fn check_retains_the_owning_protocol_locus() {
    use crate::spine::ProtocolResult;

    let broken = protocol_source("X", true).replace("M::Widget", "M::Absent");
    let standalone_unit = format!("{HEADER}model M = \"acme/orders\";\n{broken}");
    let standalone_code = standalone_protocol_check_code(standalone_unit.as_bytes());
    let unit = format!(
        "{HEADER}model M = \"acme/orders\";\n{}\n{}",
        protocol_source("W", true),
        broken
    );
    let cancel = Cancel::new();
    let parsed = parse(&request(unit.as_bytes()), SourceLimits::default(), &cancel)
        .expect("the unit syntax is valid")
        .into_value();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .expect("fixture model admits")
    .into_value();
    let failure = check_fixture(&parsed, &models, SpineLimits::default(), &cancel)
        .expect_err("X's missing type refuses check");
    let x_start = unit.find("protocol X").expect("X's declaration") + "protocol ".len();
    let x_declaration_start = x_start - "protocol ".len();
    let x_end = x_declaration_start + broken.len();
    let StageFailure::RefusedWithPayload(refusal, results) = failure else {
        panic!("check retains protocol results: {failure:?}");
    };
    assert_eq!(refusal.code(), standalone_code);
    let with_payload_code = refusal.code();
    let with_payload_category = with_payload_code.category();
    let with_payload_exit = with_payload_category.exit_code();
    assert!(
        matches!(
            results.protocol_results.as_slice(),
            [
                ProtocolResult::Cleared {
                    declaration: w,
                    stage: SpineStage::Check
                },
                ProtocolResult::Refused {
                    declaration: x,
                    source_index: 1,
                    declaration_span,
                    locus: Some(fsl_foundation::diagnostic::Locus::Region(locus)),
                    ..
                }
            ] if w == "W"
                && x == "X"
                && declaration_span.start == x_start
                && declaration_span.end == x_start + 1
                && locus.source() == parsed.source().reference()
                && locus.start() >= x_start as u64
                && locus.end() <= x_end as u64
        ),
        "{:#?}",
        results.protocol_results
    );
    let without_payload = crate::ReplayRefusal::Recompile {
        refusal: *refusal,
        pointer: None,
    };
    assert_eq!(with_payload_category, without_payload.code().category());
    assert_eq!(
        with_payload_exit,
        without_payload.code().category().exit_code()
    );
}

/// FR-503-AC-5 (TC-1298 row 7): the shared S3 budget leaves the completed
/// first protocol cleared and the declarations it cannot reach incomplete.
#[trace("TC-1298", "FR-503-AC-5")]
#[test]
fn check_limit_retains_completed_and_incomplete_protocol_results() {
    use crate::spine::ProtocolResult;

    let unit = |protocols: &str| {
        format!(
            "{HEADER}model M = \"acme/orders\";\n\
             function baseline using v(): Boolean pure {{ true }}\n{protocols}"
        )
    };
    let no_protocols = protocol_check_stage(unit("").as_bytes(), CheckingLimits::default())
        .expect("the no-protocol unit checks");
    let base = no_protocols.work().s3;
    let one = protocol_check_stage(
        unit(&protocol_source("W", true)).as_bytes(),
        CheckingLimits::default(),
    )
    .expect("one protocol checks");
    let per_protocol = one.work().s3 - base;
    assert!(per_protocol > 0);

    let three = format!(
        "{}\n{}\n{}",
        protocol_source("W", true),
        protocol_source("Z", true),
        protocol_source("V", true)
    );
    let budget = base + per_protocol;
    let failure = protocol_check_stage(
        unit(&three).as_bytes(),
        CheckingLimits::default().with_work_budget(budget),
    )
    .expect_err("the second and third protocols exhaust the shared S3 budget");
    let StageFailure::LimitWithPayload(limit, results) = failure else {
        panic!("expected S3 limit with protocol results: {failure:?}");
    };
    assert_eq!(limit.setting(), Setting::S3WorkUnits);
    assert!(matches!(
        results.protocol_results.as_slice(),
        [
            ProtocolResult::Cleared { declaration: first, stage: SpineStage::Check },
            ProtocolResult::Incomplete { declaration: second, limit: second_limit },
            ProtocolResult::Incomplete { declaration: third, limit: third_limit },
        ] if first == "W"
            && second == "Z"
            && third == "V"
            && second_limit.setting() == Setting::S3WorkUnits
            && third_limit.setting() == Setting::S3WorkUnits
    ));
    assert_eq!(Code::StageLimitExceeded.category(), Category::Incomplete);
}

/// FR-503-AC-6 (TC-1298 row 8): a separate state-clause refusal keeps W
/// cleared through check and its payload does not change category or exit.
#[trace("TC-1298", "FR-503-AC-6")]
#[test]
fn state_clause_refusal_keeps_protocol_result_cleared() {
    use crate::spine::ProtocolResult;

    let unit = format!(
        "{HEADER}model M = \"acme/orders\";\n{}\n\
         invariant Bad using v on M::Widget at current {{ self.absent }}\n",
        protocol_source("W", true)
    );
    let cancel = Cancel::new();
    let parsed = parse(&request(unit.as_bytes()), SourceLimits::default(), &cancel)
        .expect("the unit syntax is valid")
        .into_value();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .expect("fixture model admits")
    .into_value();
    let failure = check_fixture(&parsed, &models, SpineLimits::default(), &cancel)
        .expect_err("the state clause's missing member refuses check");
    let StageFailure::RefusedWithPayload(refusal, results) = failure else {
        panic!("state-clause refusal keeps protocol results: {failure:?}");
    };
    let expected_code = refusal.code();
    let with_payload_category = expected_code.category();
    let with_payload_exit = with_payload_category.exit_code();
    assert_eq!(with_payload_category, Category::Refusal);
    assert_eq!(with_payload_exit, 20);
    assert!(matches!(
        results.protocol_results.as_slice(),
        [ProtocolResult::Cleared { declaration, stage: SpineStage::Check }]
            if declaration == "W"
    ));
    let without_payload = crate::ReplayRefusal::Recompile {
        refusal: *refusal,
        pointer: None,
    };
    assert_eq!(with_payload_category, without_payload.code().category());
    assert_eq!(
        with_payload_exit,
        without_payload.code().category().exit_code()
    );

    let compile_failure = crate::compile_package(crate::CompileRequest::new(
        crate::spine::compile::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: unit.as_bytes(),
        },
        &fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model packages admit"),
        &DependencyInput::default(),
        StageLimits::default(),
        ReplayLimits::default(),
    ))
    .expect_err("the state clause prevents a unit package");
    assert_eq!(compile_failure.code(), expected_code);
    assert!(matches!(
        compile_failure.protocol_results(),
        Some([ProtocolResult::Emitted { declaration, .. }]) if declaration == "W"
    ));
}

/// The one library the import tests supply: `x < 5` over a digit.
fn geometry() -> SuppliedLibrary {
    SuppliedLibrary {
        identity: "test/geometry".to_owned(),
        source: SourceIdentity::new("a", "geometry"),
        path: "geometry.native".to_owned(),
        bytes: format!("{HEADER}function f using v(x: Int[0, 9]): Boolean pure {{ x < 5 }}\n")
            .into_bytes(),
    }
}

/// Every operation's output over one source, from a live handle.
struct Chain {
    parsed: ParsedUnitSource,
    models: AdmittedModels,
    checked: CheckedUnit,
    emitted: EmittedUnit,
}

fn chain_of(
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<Chain, FrontEndFailure> {
    let cancel = Cancel::new();
    let parsed = parse(&request(bytes), limits.source, &cancel)?.into_value();
    let models = select(&parsed, packages, limits.model, &cancel)?.into_value();
    let checked = check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            dependencies,
            limits,
            &cancel,
        ),
    )?
    .into_value();
    let emitted = package(&checked, limits.package, &cancel)?.into_value();
    Ok(Chain {
        parsed,
        models,
        checked,
        emitted,
    })
}

fn fixture_chain() -> Chain {
    chain_of(
        FIXTURE.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the fixture compiles: {failure:?}"))
}

fn refusal(failure: FrontEndFailure) -> Box<CompileRefusal> {
    match failure {
        StageFailure::Refused(refusal) => refusal,
        StageFailure::RefusedWithPayload(refusal, _) => *refusal,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

fn seven() -> QualifiedName {
    QualifiedName::unqualified("seven").expect("an identifier")
}

fn interpret(
    checked: &CheckedUnit,
    function: QualifiedName,
    accounting: filament_exact::ScalarLimits,
    cancel: &Cancel,
) -> Result<filament_eval::Evaluation, CallFailure> {
    let limits = fsl_eval::execution::ExecuteLimits {
        prepare: fsl_eval::execution::PrepareLimits::default(),
        session: Default::default(),
    };
    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        SuppliedLimits::default(),
        cancel.clone(),
    )
    .map_err(CallFailure::Supplied)?;
    fsl_eval::execution::execute(
        checked.package(),
        &fsl_eval::execution::ExecuteRequest {
            selection: fsl_eval::execution::ExecuteSelection::Function {
                name: function,
                arguments: Vec::new(),
                environment: ObjectEnvironment::default(),
            },
            backend: filament_eval::ExecutionBackendChoice::Interpreter,
        },
        &fsl_eval::execution::SuppliedBackends::default(),
        &limits,
        &mut filament_exact::Meter::new(accounting).with_cancel(cancel.clone()),
        &mut run,
        cancel,
    )
    .map(|executed| executed.evaluation)
}

fn call_seven(
    checked: &CheckedUnit,
    accounting: filament_exact::ScalarLimits,
    cancel: &Cancel,
) -> Result<filament_eval::Evaluation, CallFailure> {
    interpret(checked, seven(), accounting, cancel)
}

/// FR-275-AC-1 (TC-755 steps 1 to 3): `parse`, `select`, `check` and
/// `package` over the compile fixture each return a `Staged` value, and
/// `execute` of `seven` over the checked package completes with the integer
/// 7.
#[trace("TC-755", "FR-275-AC-1")]
#[test]
fn the_chain_over_the_compile_fixture_returns_a_package_that_executes() {
    let chain = fixture_chain();
    let wire: serde_json::Value =
        serde_json::from_slice(chain.emitted.package().bytes()).expect("the wire is JSON");
    assert_eq!(wire["contract_version"], "filament.checked-package/v2");
    assert_eq!(chain.models.models().len(), 0);

    let evaluation = call_seven(
        &chain.checked,
        default_accounting(DEFAULT_WORK_UNITS),
        &Cancel::new(),
    )
    .expect("seven admits no argument and takes no object");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => {
            assert_eq!(value, Integer::from(7_i64));
        }
        other => panic!("expected the integer 7, got {other:?}"),
    }
}

/// FR-275-AC-2 (TC-755 step 5): the operations take their predecessor's own
/// type. Each `compile_fail` doctest of this module's header passes a value
/// of another stage and each has a compiling control; this test is the
/// control for the runtime half, that the correct types compose.
#[trace("TC-755", "FR-275-AC-2")]
#[test]
fn each_operation_takes_exactly_its_predecessors_output() {
    let chain = fixture_chain();
    let cancel = Cancel::new();
    // `check` takes the `ParsedUnitSource` and `AdmittedModels` of one source,
    // `package` the `CheckedUnit` of that check, and `execute` the same.
    let rechecked = check_fixture(
        &chain.parsed,
        &chain.models,
        SpineLimits::default(),
        &cancel,
    )
    .expect("the parsed source checks again")
    .into_value();
    let reemitted = package(&rechecked, PackageEmissionLimits::default(), &cancel)
        .expect("the checked package emits again")
        .into_value();
    assert_eq!(reemitted.package(), chain.emitted.package());
}

/// FR-275-AC-3 (TC-755 step 6): each operation, called twice with equal
/// requests and limits, returns equal outcomes.
#[trace("TC-755", "FR-275-AC-3")]
#[test]
fn equal_requests_return_equal_outcomes() {
    let first = fixture_chain();
    let second = fixture_chain();
    assert_eq!(
        first.parsed.source().reference(),
        second.parsed.source().reference()
    );
    assert_eq!(
        first.parsed.syntax().diagnostics(),
        second.parsed.syntax().diagnostics()
    );
    assert_eq!(first.models.models().len(), second.models.models().len());
    assert_eq!(
        first.checked.source().reference(),
        second.checked.source().reference()
    );
    assert_eq!(first.emitted.package(), second.emitted.package());
    assert_eq!(references(&first.emitted), references(&second.emitted));

    let outcome = |chain: &Chain| {
        call_seven(
            &chain.checked,
            default_accounting(DEFAULT_WORK_UNITS),
            &Cancel::new(),
        )
        .map(|evaluation| format!("{:?}", evaluation.outcome))
    };
    assert_eq!(outcome(&first), outcome(&second));

    let broken = b"function";
    let refusals = |bytes: &[u8]| {
        let failure = parse(
            &request(bytes),
            SpineLimits::default().source,
            &Cancel::new(),
        )
        .expect_err("a truncated unit does not parse");
        let refusal = refusal(failure);
        (refusal.code(), refusal.stage(), refusal.region().cloned())
    };
    assert_eq!(refusals(broken), refusals(broken));
}

/// A deterministic byte generator: the same seed gives the same bytes, so a
/// failing input reproduces.
struct Bytes(u64);

impl Bytes {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, bound: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(bound).expect("a small bound"))
            .expect("below the bound")
    }
}

/// FR-275-AC-4 (TC-756): arbitrary source bytes, and arbitrary edits of a
/// valid unit, make `parse`, `select`, `check` and `package` each return a
/// typed outcome and never panic.
#[trace("TC-756", "FR-275-AC-4")]
#[test]
fn arbitrary_source_bytes_never_panic_an_operation() {
    let mut generator = Bytes(0x9e37_79b9_7f4a_7c15);
    let valid = FIXTURE.as_bytes();
    let mut checked_units = 0_u32;
    for round in 0..600 {
        let mut bytes = valid.to_vec();
        match round % 3 {
            // Random bytes.
            0 => {
                bytes = (0..generator.below(200))
                    .map(|_| u8::try_from(generator.below(256)).expect("a byte"))
                    .collect();
            }
            // A few overwritten bytes of the valid unit.
            1 => {
                for _ in 0..=generator.below(4) {
                    let at = generator.below(bytes.len());
                    bytes[at] = u8::try_from(generator.below(256)).expect("a byte");
                }
            }
            // The valid unit cut short.
            _ => bytes.truncate(generator.below(bytes.len())),
        }
        if let Ok(chain) = chain_of(
            &bytes,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        ) {
            checked_units += 1;
            assert!(!chain.emitted.package().bytes().is_empty());
        }
    }
    // The valid unit's own edit-free rounds are among those that check.
    assert!(checked_units > 0, "some generated unit must compile");
}

/// A handle whose observer counts every charge made under it and, at charge
/// `at`, holds that charge until another thread has cancelled the handle. The
/// cancellation therefore lands at exactly one charge, whatever the
/// scheduler does.
struct Gate {
    cancel: Cancel,
    charges: Arc<AtomicU64>,
    after_cancel: Arc<AtomicU64>,
    reached: Arc<AtomicBool>,
    cancelled: Arc<AtomicBool>,
    finished: Arc<AtomicBool>,
}

/// A handle that holds charge `at`, or only counts when `at` is `None`.
fn gated(at: Option<u64>) -> Gate {
    let charges = Arc::new(AtomicU64::new(0));
    let after_cancel = Arc::new(AtomicU64::new(0));
    let reached = Arc::new(AtomicBool::new(false));
    let cancelled = Arc::new(AtomicBool::new(false));
    let finished = Arc::new(AtomicBool::new(false));
    let cancel = {
        let (charges, after_cancel, reached, cancelled) = (
            Arc::clone(&charges),
            Arc::clone(&after_cancel),
            Arc::clone(&reached),
            Arc::clone(&cancelled),
        );
        Cancel::observing(move || {
            let charge = charges.fetch_add(1, Ordering::SeqCst) + 1;
            if Some(charge) == at {
                reached.store(true, Ordering::SeqCst);
                while !cancelled.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            }
            if cancelled.load(Ordering::SeqCst) {
                after_cancel.fetch_add(1, Ordering::SeqCst);
            }
        })
    };
    Gate {
        cancel,
        charges,
        after_cancel,
        reached,
        cancelled,
        finished,
    }
}

impl Gate {
    /// A second thread that cancels the handle with `cause` once a charge
    /// holds at the gate. It returns whether it did: a run that ended before
    /// reaching the gate returns `false`.
    fn canceller(&self, cause: CancelCause) -> std::thread::JoinHandle<bool> {
        let cancel = self.cancel.clone();
        let (reached, cancelled, finished) = (
            Arc::clone(&self.reached),
            Arc::clone(&self.cancelled),
            Arc::clone(&self.finished),
        );
        std::thread::spawn(move || {
            while !reached.load(Ordering::SeqCst) {
                if finished.load(Ordering::SeqCst) {
                    return false;
                }
                std::thread::yield_now();
            }
            cancel.cancel(cause);
            cancelled.store(true, Ordering::SeqCst);
            true
        })
    }

    /// Run `operation` over this handle with a canceller thread, and return
    /// its result once the canceller has finished.
    fn run<T>(&self, cause: CancelCause, operation: impl FnOnce(&Cancel) -> T) -> T {
        let canceller = self.canceller(cause);
        let outcome = operation(&self.cancel);
        self.finished.store(true, Ordering::SeqCst);
        assert!(
            canceller.join().expect("the canceller finishes"),
            "the operation ended before charge {}",
            self.charges.load(Ordering::SeqCst)
        );
        outcome
    }

    /// The operation stopped at the held charge: that charge was the first
    /// and only one to see the cancellation.
    fn assert_stopped_at(&self, at: u64) {
        assert_eq!(self.charges.load(Ordering::SeqCst), at, "charges made");
        assert_eq!(
            self.after_cancel.load(Ordering::SeqCst),
            1,
            "charges made after the cancellation"
        );
    }
}

/// How many charges `operation` makes over a handle nobody cancels.
fn charges_of<T>(operation: impl FnOnce(&Cancel) -> T) -> u64 {
    let gate = gated(None);
    let _ = operation(&gate.cancel);
    gate.charges.load(Ordering::SeqCst)
}

/// FR-276-AC-1 (TC-757 step 1): each operation, called with a handle already
/// cancelled with `Requested`, returns its cancelled failure and no output.
#[trace("TC-757", "FR-276-AC-1")]
#[test]
fn a_handle_cancelled_before_the_call_stops_every_operation() {
    let chain = fixture_chain();
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let limits = SpineLimits::default();

    assert_requested(parse(
        &request(FIXTURE.as_bytes()),
        limits.source,
        &cancelled,
    ));
    assert_requested(select(
        &chain.parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &cancelled,
    ));
    assert_requested(check_fixture(
        &chain.parsed,
        &chain.models,
        limits,
        &cancelled,
    ));
    assert_requested(package(
        &chain.checked,
        PackageEmissionLimits::default(),
        &cancelled,
    ));
    assert_eq!(
        call_seven(
            &chain.checked,
            default_accounting(DEFAULT_WORK_UNITS),
            &cancelled
        )
        .unwrap_err(),
        CallFailure::Cancelled(CancelCause::Requested)
    );
}

/// `outcome` is `Cancelled(Requested)` and carries no output.
fn assert_requested<T>(outcome: Result<Staged<T>, FrontEndFailure>) {
    match outcome {
        Err(StageFailure::Cancelled(CancelCause::Requested)) => {}
        Err(other) => panic!("expected Cancelled(Requested), got {other:?}"),
        Ok(_) => panic!("a cancelled operation returned an output"),
    }
}

/// The text of each source `emitted` carries, in order.
fn references(emitted: &EmittedUnit) -> Vec<Vec<u8>> {
    emitted
        .sources()
        .iter()
        .map(|source| source.text().as_bytes().to_vec())
        .collect()
}

/// A source of `count` independent declarations, each `Integer`-valued.
fn declarations(count: usize) -> String {
    let mut source = String::from(HEADER);
    for index in 0..count {
        writeln!(source, "function f{index} using v(): Integer pure {{ 7 }}")
            .expect("a string write");
    }
    source
}

/// Limits raised to fit a source of `bytes`, so no default ceiling stops it.
fn wide(bytes: usize) -> SpineLimits {
    let mut limits = SpineLimits::default();
    limits.source.source_bytes = bytes;
    limits.source.tokens = usize::MAX / 2;
    limits.source.nodes = usize::MAX / 2;
    limits.checking = filament_semantic_value::checking::CheckingLimits::new(u64::MAX)
        .with_input_bytes(u64::MAX)
        .with_work_budget(u64::MAX);
    limits
}

/// FR-282-AC-21's source-parsing cancellation path: no parsed unit escapes
/// when the caller cancels while the source parser is still charging work.
#[trace("FR-282-AC-21")]
#[test]
fn source_parse_cancelled_while_in_progress_returns_no_unit() {
    let source = declarations(1_000);
    let limits = wide(source.len());
    let request = request(source.as_bytes());
    let total = charges_of(|cancel| parse(&request, limits.source, cancel));
    assert!(total > 2, "the source parse polled only {total} times");

    let charge = total / 2;
    let gate = gated(Some(charge));
    let outcome = gate.run(CancelCause::Requested, |cancel| {
        parse(&request, limits.source, cancel)
    });
    match outcome {
        Err(StageFailure::Cancelled(CancelCause::Requested)) => {}
        Err(other) => panic!("expected Cancelled(Requested), got {other:?}"),
        Ok(_) => panic!("a source parse cancelled in progress returned a parsed unit"),
    }
    gate.assert_stopped_at(charge);
}

/// Declarations in the cancelled-check test, as the AC names them.
const DECLARATIONS: usize = 200_000;

/// The unit of `count` declarations, parsed and with its models selected,
/// under limits raised to fit it.
fn parsed_declarations(count: usize) -> (ParsedUnitSource, AdmittedModels, SpineLimits) {
    let source = declarations(count);
    let limits = wide(source.len());
    let live = Cancel::new();
    let parsed = parse(&request(source.as_bytes()), limits.source, &live)
        .expect("the generated unit parses")
        .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &live,
    )
    .expect("a unit with no model selects nothing")
    .into_value();
    (parsed, models, limits)
}

/// `check` over `parsed`, cancelled with `cause` from a second thread at
/// charge `at`: the check returns `Cancelled(cause)` and no package, and
/// exactly one charge saw the cancellation.
fn assert_check_cancelled_at(
    (parsed, models, limits): &(ParsedUnitSource, AdmittedModels, SpineLimits),
    at: u64,
    cause: CancelCause,
) {
    let gate = gated(Some(at));
    let outcome = gate.run(cause, |cancel| {
        check_fixture(parsed, models, *limits, cancel)
    });
    match outcome {
        Err(StageFailure::Cancelled(seen)) => assert_eq!(seen, cause),
        Err(other) => panic!("expected Cancelled({cause:?}), got {other:?}"),
        Ok(_) => panic!("a cancelled check returned a package"),
    }
    gate.assert_stopped_at(at);
}

/// FR-276-AC-2 (TC-757 step 2): a `check` over a generated unit of
/// declarations, cancelled with `Deadline` from a second thread at its
/// 1,000th charge, returns `Cancelled(Deadline)` and no package, and
/// exactly one charge sees the cancellation.
///
/// The oracle counts polls of the handle, so it sees every charge only if
/// every charge site polls. The sites that poll are: the kernel `Meter`
/// charge, S1's leaf commit and parser step, I1's normalization `Meter`
/// charge, S3's contract meter (one `DeclarationCheck` charge per
/// declaration), S3's measure pass (one per node), S3's `Typer` node charge,
/// the type-environment work budget and E4's entry and per-node write. The
/// large-body, `select` and `package` tests below fail when their site does
/// not poll, because each asserts the uncancelled run made at least as many
/// charges as the input has nodes. Not polled: `model` dispatch linking,
/// which no spine operation calls.
#[trace("TC-757", "FR-276-AC-2")]
#[test]
fn a_check_cancelled_from_another_thread_stops_within_one_charge() {
    let _heavy = crate::heavy_test::heavy_test();
    let unit = parsed_declarations(DECLARATIONS);
    let total = charges_of(|cancel| check_fixture(&unit.0, &unit.1, unit.2, cancel));
    assert!(total > 1_000, "the check made only {total} charges");
    assert_check_cancelled_at(&unit, 1_000, CancelCause::Deadline);
}

/// `terms` ones added in one function body.
fn sum(terms: usize) -> String {
    let mut source = String::from(HEADER);
    source.push_str("function big using v(): Integer pure { 1");
    for _ in 1..terms {
        source.push_str(" + 1");
    }
    source.push_str(" }\n");
    source
}

/// FR-276-AC-2 (TC-757 step 2) for a cancel that lands inside one large
/// function body: the S3 node charge and the measure pass charge every node,
/// so the cancellation stops the check within one charge of landing in the
/// middle of the body, not at the next declaration.
#[trace("TC-757", "FR-276-AC-2")]
#[test]
fn a_cancel_inside_one_large_body_stops_within_one_charge() {
    const TERMS: usize = 3_000;
    let source = sum(TERMS);
    let limits = wide(source.len());
    let live = Cancel::new();
    let parsed = parse(&request(source.as_bytes()), limits.source, &live)
        .expect("the sum parses")
        .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &live,
    )
    .expect("a unit with no model selects nothing")
    .into_value();
    let unit = (parsed, models, limits);
    let total = charges_of(|cancel| check_fixture(&unit.0, &unit.1, unit.2, cancel));
    // Every term is a node that the measure pass and the typer each charge:
    // a site that did not poll would leave `total` below the node count.
    assert!(
        total >= u64::try_from(2 * TERMS).expect("a small count"),
        "the check of one {TERMS}-term body made only {total} charges"
    );
    assert_check_cancelled_at(&unit, total / 2, CancelCause::Requested);
}

/// FR-276-AC-2 for `select`: the I1 normalization meter polls the handle at
/// every charge, so a cancel landing in the middle of the model's
/// normalization stops it within one charge.
#[trace("TC-757", "FR-276-AC-2")]
#[test]
fn a_cancel_inside_select_stops_within_one_charge() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let limits = SpineLimits::default();
    let live = Cancel::new();
    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        limits.source,
        &live,
    )
    .expect("the model fixture parses")
    .into_value();
    let run = |cancel: &Cancel| select(&parsed, &packages, limits.model, cancel);
    let total = charges_of(run);
    assert!(total > 2, "select made only {total} charges");
    let at = total / 2;
    let gate = gated(Some(at));
    let outcome = gate.run(CancelCause::Requested, run);
    assert!(matches!(
        outcome,
        Err(StageFailure::Cancelled(CancelCause::Requested))
    ));
    gate.assert_stopped_at(at);
}

/// FR-260-AC-4 (FR-056-AC-2): a model document one byte over the caller's
/// `intake.input_bytes` refuses `resource_exhausted`/`intake-limit-exceeded`
/// through `select` (FR-255 Behavior 1 and FR-260 item 5: `IntakeLimits` is a
/// caller budget, not a stage's own limits type), naming that setting,
/// its bound and the document's size, never a missing package.
#[trace("TC-732", "FR-260-AC-4", "FR-255-AC-1", "FR-506-AC-5")]
#[test]
fn select_names_the_intake_limit_for_an_oversize_document() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let mut limits = SpineLimits::default();
    let size = u64::try_from(MODEL_DOCUMENT.len()).expect("a small document");
    limits.model.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(size - 1);
    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        limits.source,
        &Cancel::new(),
    )
    .expect("the model fixture parses")
    .into_value();
    let mut exact = limits.model;
    exact.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(size);
    assert!(select(&parsed, &packages, exact, &Cancel::new()).is_ok());
    let Err(StageFailure::Refused(refusal)) =
        select(&parsed, &packages, limits.model, &Cancel::new())
    else {
        panic!("a document over the intake limit is a caller-budget refusal");
    };
    assert_eq!(refusal.code(), Code::ResourceExhausted);
    assert_eq!(refusal.cause(), Some("intake-limit-exceeded"));
    assert_eq!(
        refusal.fields(),
        Some(BTreeMap::from([
            ("kind", "input-bytes-exceeded".to_owned()),
            ("bound", (size - 1).to_string()),
            ("actual", size.to_string()),
            ("setting", "intake.input_bytes".to_owned()),
        ]))
    );
    let mut zero = limits.model;
    zero.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(0);
    let Err(StageFailure::Refused(refusal)) = select(&parsed, &packages, zero, &Cancel::new())
    else {
        panic!("a nonempty document exceeds the zero intake limit");
    };
    assert_eq!(refusal.code(), Code::ResourceExhausted);
    assert_eq!(
        refusal
            .fields()
            .and_then(|fields| fields.get("setting").cloned()),
        Some("intake.input_bytes".to_owned())
    );
    assert_eq!(
        refusal
            .fields()
            .and_then(|fields| fields.get("actual").cloned()),
        Some(size.to_string())
    );
}

/// FR-276-AC-2 for `package`: the emitter polls the handle at entry and at
/// every node it writes.
#[trace("TC-757", "FR-276-AC-2")]
#[test]
fn a_cancel_inside_package_stops_within_one_charge() {
    let chain = fixture_chain();
    let run = |cancel: &Cancel| package(&chain.checked, PackageEmissionLimits::default(), cancel);
    let total = charges_of(run);
    assert!(total > 2, "package made only {total} charges");
    let at = total / 2;
    let gate = gated(Some(at));
    let outcome = gate.run(CancelCause::Deadline, run);
    assert!(matches!(
        outcome,
        Err(StageFailure::Cancelled(CancelCause::Deadline))
    ));
    gate.assert_stopped_at(at);
}

/// `levels` functions, each calling the one before it twice, so calling the
/// last evaluates `2^levels` leaves.
fn doubling(levels: usize) -> String {
    let mut source = String::from(HEADER);
    source.push_str("function d0 using v(): Integer pure { 1 }\n");
    for level in 1..levels {
        let below = level - 1;
        writeln!(
            source,
            "function d{level} using v(): Integer pure {{ d{below}() + d{below}() }}"
        )
        .expect("a string write");
    }
    source
}

/// FR-276-AC-3 (TC-757 step 3): an `execute` whose evaluation would charge
/// millions of work units, run with every accounting limit at `u64::MAX` and
/// cancelled from a second thread after 1,000 charges, returns
/// `CallFailure::Cancelled(Requested)` and no value.
#[trace("TC-757", "FR-276-AC-3")]
#[test]
fn an_execute_cancelled_from_another_thread_returns_no_value() {
    let source = doubling(24);
    let chain = chain_of(
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the doubling unit compiles: {failure:?}"));

    let gate = gated(Some(1_000));
    let function = QualifiedName::unqualified("d23").expect("an identifier");
    let outcome = gate.run(CancelCause::Requested, |cancel| {
        interpret(
            &chain.checked,
            function,
            default_accounting(u64::MAX),
            cancel,
        )
    });

    assert_eq!(
        outcome.map(|_| ()).unwrap_err(),
        CallFailure::Cancelled(CancelCause::Requested)
    );
    gate.assert_stopped_at(1_000);
}

/// FR-276-AC-5 (TC-757 step 5): a cancelled `execute` is category
/// incomplete, exit 22. (A cancelled `StageFailure` of each cause is checked
/// beside the type, in `fsl-foundation`.)
#[trace("TC-757", "FR-276-AC-5")]
#[test]
fn a_cancelled_call_is_incomplete_and_exits_22() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let category = CallFailure::Cancelled(cause).category();
        assert_eq!(category, Category::Incomplete);
        assert_eq!(category.exit_code(), 22);
    }
}

/// FR-100-AC-12 (TC-452 step 5): `spine::run` over `seven`, cancelled mid-run
/// (`Requested` at the last front-end charge, `Deadline` at the first S6a
/// charge) returns `RunRefusal::Cancelled` with the handle's cause, never a
/// fault, and `from_run` writes it incomplete, exit 22, no stage.
#[trace("TC-452", "FR-100-AC-12")]
#[test]
fn a_cancel_tripped_mid_run_is_cancelled_with_its_cause_never_a_fault() {
    let run_under = |cancel: &Cancel| {
        crate::spine::run(crate::RunRequest::new(
            crate::CompileUnit {
                source: identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: FIXTURE.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &crate::spine::Call {
                clocks: Default::default(),
                wire_arguments: Vec::new(),
                canonical_values: false,
                snapshot: None,
                function: "seven".to_owned(),
                arguments: Vec::new(),
                accounting: default_accounting(DEFAULT_WORK_UNITS),
                supplied: SuppliedLimits::default(),
                backend: filament_eval::ExecutionBackendChoice::Interpreter,
                live_occurrences: crate::spine::DEFAULT_LIVE_OCCURRENCES,
            },
            &ObjectEnvironment::default(),
            cancel,
        ))
        .map(|execution| execution.outcome)
    };
    let front_end = charges_of(|cancel| {
        let limits = SpineLimits::default();
        let parsed = parse(&request(FIXTURE.as_bytes()), limits.source, cancel)?.into_value();
        let models = select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            cancel,
        )?
        .into_value();
        let checked = check_fixture(&parsed, &models, limits, cancel)?.into_value();
        package(&checked, PackageEmissionLimits::default(), cancel).map(|_| ())
    });
    let total = charges_of(run_under);
    assert!(
        total > front_end,
        "S6a charges at least once: {front_end} of {total}"
    );

    for (at, cause, spelling) in [
        (front_end, CancelCause::Requested, "requested"),
        (front_end + 1, CancelCause::Deadline, "deadline"),
    ] {
        let gate = gated(Some(at));
        let mut result = gate.run(cause, run_under);
        gate.assert_stopped_at(at);
        let refusal = result.as_ref().err().map(AsRef::as_ref);
        assert!(
            matches!(refusal, Some(RunRefusal::Cancelled(seen)) if *seen == cause),
            "charge {at}: {refusal:?}"
        );
        assert_eq!(
            result.as_ref().unwrap_err().category(),
            Category::Incomplete
        );
        assert_eq!(result.as_ref().unwrap_err().stage(), None);
        let document = OutcomeDocument::from_run(&mut result, None)
            .expect("non-semantic run outcome serializes");
        assert_eq!(document.category().exit_code(), 22);
        assert_eq!(document.category(), Category::Incomplete);
        assert_eq!(document.last_stage(), None);
        assert!(!document.has_result());
        let [diagnostic] = document.diagnostics() else {
            panic!("one cancellation diagnostic");
        };
        assert_eq!(diagnostic.code(), "cancelled");
        assert_eq!(diagnostic.cause(), Some(spelling));
    }
}

/// FR-278-AC-1 (TC-759 step 1): the four operations composed over the
/// compile fixture, over a domain-package request and over a library
/// request each emit a package FSL's I2 reader reads back, and the same
/// composition twice emits the same bytes.
#[trace("TC-759", "FR-278-AC-1")]
#[test]
fn the_composition_emits_packages_the_i2_reader_reads_back() {
    // The compile fixture.
    let fixture = fixture_chain();
    read_back(
        &fixture,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        "fixture",
    );

    // A domain-package request: the unit's `model` names the document by
    // its `sha256-jcs` digest.
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let model = chain_of(
        spine_model::unit().as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the model fixture compiles: {failure:?}"));
    assert_eq!(model.models.models().len(), 1);
    read_back(&model, &packages, "fixture");
    let again = chain_of(
        spine_model::unit().as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the model fixture compiles again");
    assert_eq!(model.emitted.package(), again.emitted.package());

    // A library request: the unit imports a library the request supplies.
    let geometry = geometry();
    let dependencies = DependencyInput::new(vec![geometry.clone()]).expect("admissible");
    let unit = format!(
        "{HEADER}import \"test/geometry\" as g;\n\
         function h using v(): Boolean pure {{ true }}\n"
    );
    let importing = chain_of(
        unit.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &dependencies,
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the importing unit compiles: {failure:?}"));
    assert_eq!(importing.checked.libraries().len(), 1);
    read_back(
        &importing,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        "fixture",
    );
}

/// FR-147-AC-10 (TC-552): a supplied library's malformed internal-list
/// value is checked at that library's source even when the unit does not
/// import it.
#[trace("TC-552", "FR-147-AC-10")]
#[test]
fn an_unimported_library_internal_list_defect_refuses_the_compile_at_its_owner() {
    let dependencies = DependencyInput::new([geometry()])
        .expect("the library input is admissible")
        .with_refinement_internals([(
            "test/geometry".to_owned(),
            serde_json::json!([{"refinement":"NoSuchRefinement","internal":[]}]),
        )])
        .expect("the value belongs to the supplied library");
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let parsed = parse(&request(FIXTURE.as_bytes()), limits.source, &cancel)
        .expect("the root unit parses")
        .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &cancel,
    )
    .expect("the root unit has no model selections")
    .into_value();
    let failure = check(
        &parsed,
        crate::spine::UnitCheckOptions {
            ..crate::spine::UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &dependencies,
                limits,
                &cancel,
            )
        },
    )
    .expect_err("the unimported library value is still checked");
    let refusal = refusal_or_fault(failure).expect("this is a typed refusal");
    let CompileRefusal::Dependency { path, refusal } = *refusal else {
        panic!("the refusal names its supplied library owner: {refusal:?}");
    };
    assert_eq!(path[0].as_str(), "test/geometry");
    let nested = refusal.into_boxed();
    let CompileRefusal::Check { refusals } = &*nested else {
        panic!("the library's S3 list defect is located: {nested:?}");
    };
    let region = refusals.first_region();
    assert!(region.is_none(), "a value pointer is not a source span");
    let [refusal] = refusals.as_slice() else {
        panic!("one typed library-value refusal: {refusals:?}");
    };
    let fsl_semantics::check::CheckCause::Refinement(refusal) = &*refusal.cause else {
        panic!("the internal-list defect is typed: {refusal:?}");
    };
    let fsl_semantics::check::RefinementCause::InternalList(defect) = &refusal.cause else {
        panic!("the refusal identifies the list locus: {:?}", refusal.cause);
    };
    assert_eq!(defect.pointer, "/0/refinement");
}

/// `chain`'s emitted bytes through the I2 reader, as `identity` (the name the package was checked under).
fn read_back(
    chain: &Chain,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    identity: &str,
) {
    let emission = fsl_package::emit(
        chain.checked.package(),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the package emits");
    assert_eq!(emission.package(), chain.emitted.package());
    read_import_view(
        chain.checked.package(),
        &emission,
        LibraryName::new(identity).expect("a non-empty identity"),
        packages,
        &mut AdmittedPackages::default(),
        fsl_package_base::V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("the I2 reader refused {identity}: {refusal}"));
}

/// FR-278-AC-2 (TC-759 step 2): a syntax error is refused by `parse` with
/// `invalid_syntax`; a `model` declaration naming a document the request does
/// not supply is refused by `select` at the `model` declaration; an `inv`
/// function over an unconstrained integer is refused by `check` with
/// `ill_typed`. Each refusal names its stage.
#[trace("TC-759", "FR-278-AC-2")]
#[test]
fn each_operation_refuses_at_the_stage_that_owns_the_defect() {
    let limits = SpineLimits::default();
    let live = Cancel::new();

    let syntax = refusal(
        parse(
            &request(format!("{HEADER}function f using v(: Boolean pure {{ true }}\n").as_bytes()),
            limits.source,
            &live,
        )
        .expect_err("a syntax error does not parse"),
    );
    assert_eq!(syntax.code().as_str(), "invalid_syntax");
    assert_eq!(syntax.stage(), SpineStage::Source);

    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        limits.source,
        &live,
    )
    .expect("the model fixture parses")
    .into_value();
    let missing = refusal(
        select(
            &parsed,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            limits.model,
            &live,
        )
        .expect_err("no document is supplied"),
    );
    assert_eq!(missing.stage(), SpineStage::Compile);
    let region = missing.region().expect("the refusal is located");
    let (start, end) = (
        usize::try_from(region.start()).expect("a start offset"),
        usize::try_from(region.end()).expect("an end offset"),
    );
    let model_fixture = spine_model::unit();
    assert!(
        model_fixture[start..end].starts_with("model M"),
        "located at {:?}",
        &model_fixture[start..end]
    );

    let ill_typed = format!("{HEADER}function f using v(): Boolean pure {{ 1 + true }}\n");
    let parsed = parse(&request(ill_typed.as_bytes()), limits.source, &live)
        .expect("the ill-typed unit parses")
        .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &live,
    )
    .expect("a unit with no model selects nothing")
    .into_value();
    let refused =
        refusal(check_fixture(&parsed, &models, limits, &live).expect_err("the unit is ill typed"));
    assert_eq!(refused.code().as_str(), "ill_typed");
    assert_eq!(refused.stage(), SpineStage::Check);
}

/// FR-362-AC-2 / TC-1026: the production parser uses the complete-V1 source
/// grammar and refuses a composed-only profile version tail.
#[trace("TC-1026", "FR-362-AC-2")]
#[test]
fn the_producer_refuses_a_profile_version_tail_as_invalid_syntax() {
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let source = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\" version \"1\";\n";
    let failure = parse(&request(source.as_bytes()), limits.source, &cancel)
        .expect_err("the producer rejects a profile version tail");
    let syntax = refusal(failure);
    assert_eq!(syntax.code().as_str(), "invalid_syntax");
    assert_eq!(syntax.stage(), SpineStage::Source);
}

/// FR-278-AC-3 (TC-759 step 3): the `EmittedUnit` carries a source
/// provision that carries every source the package was compiled from.
/// (Replaying through that provision is checked beside the replay executor.)
#[trace("TC-759", "FR-278-AC-3")]
#[test]
fn the_provision_names_every_source_the_package_was_compiled_from() {
    let geometry = geometry();
    let unit = format!(
        "{HEADER}import \"test/geometry\" as g;\n\
         function h using v(): Boolean pure {{ true }}\n"
    );
    let chain = chain_of(
        unit.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::new(vec![geometry.clone()]).expect("admissible"),
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the importing unit compiles: {failure:?}"));

    assert_eq!(
        references(&chain.emitted),
        vec![unit.as_bytes().to_vec(), geometry.bytes.clone()]
    );
}

/// FR-275-AC-5 (TC-755 step 7): each operation reports the work of its own
/// stages. `parse` reports S1 work and none for S3, `check` over the same
/// `ParsedUnitSource` reports S3 work and zero for S1 and S2, and `package` over
/// its `CheckedUnit` reports E4 work and zero for S1 to S4. (`execute`
/// returns the evaluation of FR-277, whose counters are the S6a meter's.)
#[trace("TC-755", "FR-275-AC-5")]
#[test]
fn each_operation_reports_the_work_of_its_own_stages() {
    let limits = SpineLimits::default();
    let cancel = Cancel::new();
    let parsed =
        parse(&request(FIXTURE.as_bytes()), limits.source, &cancel).expect("the fixture parses");
    let parse_work = parsed.work();
    assert!(parse_work.s1 > 0, "parse reported no S1 work");
    assert_eq!(parse_work.s3, 0);
    let parsed = parsed.into_value();

    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        &cancel,
    )
    .expect("a unit with no model selects nothing");
    assert_eq!(models.work().s1, 0);
    let models = models.into_value();

    let checked = check_fixture(&parsed, &models, limits, &cancel).expect("the fixture checks");
    let check_work = checked.work();
    assert_eq!((check_work.s1, check_work.s2), (0, 0));
    assert!(check_work.s3 > 0, "check reported no S3 work");
    assert_eq!(check_work.e4, 0);
    let checked = checked.into_value();

    let emitted =
        package(&checked, PackageEmissionLimits::default(), &cancel).expect("the package emits");
    let emit_work = emitted.work();
    assert_eq!(
        (emit_work.s1, emit_work.s2, emit_work.s3, emit_work.s4),
        (0, 0, 0, 0)
    );
    assert!(emit_work.e4 > 0, "package reported no E4 work");
}

/// How one run of an operation under a limit ended.
enum Reached {
    /// It produced its output.
    Output,
    /// It stopped at a limit.
    Limit(LimitExceeded),
    /// It refused `resource_exhausted`: a ceiling of the caller's budget
    /// (ADR-014 section 1), with the cause and the typed fields it carries.
    Budget {
        cause: Option<&'static str>,
        fields: BTreeMap<&'static str, String>,
    },
}

fn reached<T>(outcome: Result<Staged<T>, FrontEndFailure>) -> Reached {
    match outcome {
        Ok(_) => Reached::Output,
        Err(StageFailure::Limit(limit)) => Reached::Limit(limit),
        Err(StageFailure::Refused(refusal)) if refusal.code() == Code::ResourceExhausted => {
            Reached::Budget {
                cause: refusal.cause(),
                fields: refusal
                    .fields()
                    .expect("a caller-budget refusal carries fields"),
            }
        }
        Err(other) => panic!("expected an output or a limit, got {other:?}"),
    }
}

/// FR-277-AC-1 for one limits field: the smallest value of the field at
/// which `run` produces its output is the counter the input reaches. One
/// below it, `run` stops with `LimitExceeded` naming `field` and carrying the
/// configured value; at it, `run` succeeds.
fn assert_field(
    field: Setting,
    kind: FoundationKind,
    high: u64,
    run: impl Fn(u64) -> Reached,
) -> u64 {
    assert_field_with(field, kind, high, |value| value, run)
}

/// The smallest value of `field` at which `run` produces its output, found
/// by bisection from `high`. Every run below it stops at `field` (a stage
/// limit or a caller-budget refusal naming that setting).
fn smallest_admitted(field: Setting, high: u64, run: &impl Fn(u64) -> Reached) -> u64 {
    assert!(
        matches!(run(high), Reached::Output),
        "`{field:?}` at {high} does not admit the input"
    );
    let (mut low, mut top) = (0_u64, high);
    while low < top {
        let middle = low + (top - low) / 2;
        match run(middle) {
            Reached::Output => top = middle,
            Reached::Limit(limit) => {
                assert_eq!(limit.setting(), field, "limit at {middle}");
                low = middle + 1;
            }
            Reached::Budget { fields, .. } => {
                assert_eq!(fields["setting"], field.name(), "limit at {middle}");
                low = middle + 1;
            }
        }
    }
    assert!(low > 0, "`{field:?}` is not reached by the input");
    low
}

/// [`assert_field`] for a field whose configured bound is `bound(value)`
/// rather than the value itself.
fn assert_field_with(
    field: Setting,
    kind: FoundationKind,
    high: u64,
    bound: impl Fn(u64) -> u64,
    run: impl Fn(u64) -> Reached,
) -> u64 {
    let counter = smallest_admitted(field, high, &run);
    match run(counter - 1) {
        Reached::Limit(limit) => {
            assert_eq!(limit.setting(), field);
            assert_eq!(limit.kind(), kind, "`{field:?}`");
            assert_eq!(limit.configured_bound(), bound(counter - 1), "`{field:?}`");
        }
        Reached::Output => panic!("`{field:?}` at {} admits the input", counter - 1),
        Reached::Budget { .. } => panic!("`{field:?}` is a stage limit, not a budget"),
    }
    assert!(
        matches!(run(counter), Reached::Output),
        "`{field:?}` at {counter}"
    );
    counter
}

/// [`assert_field`] for a field of the caller's budget (ADR-014 section 1,
/// FR-255 Behavior 1): one below the counter the input reaches, `run`
/// refuses `resource_exhausted` with `cause`, `setting` of `field`, the
/// effective `limit` and an `actual` past it; at the counter it succeeds.
fn assert_budget_field(
    field: Setting,
    cause: &str,
    high: u64,
    run: impl Fn(u64) -> Reached,
) -> u64 {
    let counter = smallest_admitted(field, high, &run);
    match run(counter - 1) {
        Reached::Budget {
            cause: seen,
            fields,
        } => {
            assert_eq!(seen, Some(cause), "`{field:?}`");
            assert_eq!(fields["setting"], field.name());
            assert_eq!(fields["limit"], (counter - 1).to_string(), "`{field:?}`");
            let actual: u128 = fields["actual"].parse().expect("a count");
            assert!(actual > u128::from(counter - 1), "`{field:?}`");
        }
        Reached::Output => panic!("`{field:?}` at {} admits the input", counter - 1),
        Reached::Limit(_) => panic!("`{field:?}` is a budget, not a stage limit"),
    }
    assert!(
        matches!(run(counter), Reached::Output),
        "`{field:?}` at {counter}"
    );
    counter
}

/// FR-277-AC-1 (TC-758 step 1) for `parse`: each field of the source limits.
#[trace("TC-758", "FR-001-AC-4", "FR-002-AC-4", "FR-277-AC-1")]
#[test]
fn parse_names_the_source_limit_field_it_reached() {
    let bytes = FIXTURE.as_bytes();
    let run = |edit: fn(&mut SourceLimits, u64)| {
        move |value: u64| {
            let mut limits = SpineLimits::default().source;
            edit(&mut limits, value);
            reached(parse(&request(bytes), limits, &Cancel::new()))
        }
    };
    assert_field(
        Setting::S1InputBytes,
        FoundationKind::InputBytes,
        10_000,
        run(|limits, value| limits.source_bytes = usize::try_from(value).expect("small")),
    );
    assert_field(
        Setting::S1Tokens,
        FoundationKind::TokenCount,
        10_000,
        run(|limits, value| limits.tokens = usize::try_from(value).expect("small")),
    );
    assert_field(
        Setting::S1Nodes,
        FoundationKind::NodeCount,
        10_000,
        run(|limits, value| limits.nodes = usize::try_from(value).expect("small")),
    );
    // The work bound is the unit's total step budget, in the same unit as
    // the counter; the field sets it per token. The scale is the budget at a
    // field value of 1.
    let scale =
        match run(|limits, value| limits.work_units = usize::try_from(value).expect("small"))(1) {
            Reached::Limit(limit) => limit.configured_bound(),
            Reached::Output | Reached::Budget { .. } => {
                panic!("one step per token refuses the fixture at a stage limit")
            }
        };
    assert_field_with(
        Setting::S1WorkUnits,
        FoundationKind::WorkBudget,
        256,
        |value| value * scale,
        run(|limits, value| limits.work_units = usize::try_from(value).expect("small")),
    );
    // The byte ceiling reports the source's real length as the counter.
    let length = u128::try_from(bytes.len()).expect("a small length");
    let mut limits = SpineLimits::default().source;
    limits.source_bytes = bytes.len() - 1;
    match reached(parse(&request(bytes), limits, &Cancel::new())) {
        Reached::Limit(limit) => assert_eq!(limit.actual(), length),
        Reached::Output | Reached::Budget { .. } => {
            panic!("one byte short refuses the fixture at a stage limit")
        }
    }
}

/// FR-277-AC-1 (TC-758 step 1) for `select`: each field of the model
/// normalization limits that a charge reaches. `ModelNormalizationLimitsV1`
/// is a caller budget, so `select` refuses `resource_exhausted` naming the
/// field (ADR-014 section 1, FR-255 Behavior 1), not `LimitExceeded`.
#[trace("TC-758", "FR-277-AC-1", "FR-255-AC-1")]
#[test]
fn select_names_the_model_limit_field_it_reached() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let live = Cancel::new();
    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        SpineLimits::default().source,
        &live,
    )
    .expect("the model fixture parses")
    .into_value();
    let run = |edit: fn(&mut ModelNormalizationLimits, u64)| {
        let (parsed, packages) = (&parsed, &packages);
        move |value: u64| {
            let mut limits = ModelNormalizationLimits::default();
            edit(&mut limits, value);
            reached(select(parsed, packages, limits, &Cancel::new()))
        }
    };
    assert_budget_field(
        Setting::ModelDeclarationRecords,
        "insufficient-next-charge",
        100_000,
        run(|limits, value| limits.declaration_records = value),
    );
    assert_budget_field(
        Setting::ModelDerivationFacts,
        "insufficient-next-charge",
        100_000,
        run(|limits, value| limits.derivation_facts = value),
    );
    assert_budget_field(
        Setting::ModelEffectiveDeclarations,
        "insufficient-next-charge",
        100_000,
        run(|limits, value| limits.effective_declarations = value),
    );
    assert_budget_field(
        Setting::ModelAncestorSteps,
        "insufficient-next-charge",
        10_000,
        run(|limits, value| limits.ancestor_steps = value),
    );
    assert_budget_field(
        Setting::ModelWorkUnits,
        "insufficient-next-charge",
        100_000,
        run(|limits, value| limits.work_units = value),
    );
    // `model.dispatch_candidates` and `model.family_steps` are charged only
    // where a dispatch family is linked (FR-302, TC-795), at `check`, and the
    // model fixture declares no dispatched operation, so no `select` run
    // reaches them; TC-795 and the dispatch tests in `fsl-semantics` drive them.
}

/// FR-255 Behavior 1 (QSL-745): a denied normalization charge through
/// `select` retains the stage, accounting contract, prior usage, denied
/// amount and charge point beside the setting, effective limit and actual.
#[trace("TC-758", "FR-255-AC-1")]
#[test]
fn select_retains_the_denied_charge_of_a_normalization_ceiling() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        SpineLimits::default().source,
        &Cancel::new(),
    )
    .expect("the model fixture parses")
    .into_value();
    let limits = ModelNormalizationLimits {
        work_units: 1,
        ..ModelNormalizationLimits::default()
    };
    let Err(StageFailure::Refused(refusal)) = select(&parsed, &packages, limits, &Cancel::new())
    else {
        panic!("one work unit cannot normalize the model");
    };
    assert_eq!(refusal.code(), Code::ResourceExhausted);
    assert_eq!(refusal.cause(), Some("insufficient-next-charge"));
    let fields = refusal.fields().expect("a denied charge carries fields");
    let keys: Vec<_> = fields.keys().copied().collect();
    assert_eq!(
        keys,
        [
            "accounting_contract",
            "actual",
            "charge_point",
            "consumed",
            "limit",
            "limit_kind",
            "next_charge",
            "setting",
            "stage"
        ]
    );
    assert_eq!(fields["setting"], "model.work_units");
    assert_eq!(fields["limit"], "1");
    assert_eq!(fields["stage"], "model-normalization");
    assert_eq!(fields["accounting_contract"], "ModelNormalizationLimitsV1");
    assert_eq!(fields["limit_kind"], "work_units");
    let consumed: u64 = fields["consumed"].parse().expect("a count");
    let next_charge: u64 = fields["next_charge"].parse().expect("a count");
    assert!(next_charge > 0);
    assert_eq!(fields["actual"], (consumed + next_charge).to_string());
    assert!(fields["charge_point"].starts_with("normalize."));
}

/// FR-277-AC-1 (TC-758 step 1) for `check`: each checking limit.
#[trace("TC-758", "FR-277-AC-1", "FR-506-AC-5")]
#[test]
fn check_names_the_checking_limit_field_it_reached() {
    let chain = fixture_chain();
    let run = |edit: fn(SpineLimits, u64) -> SpineLimits| {
        let chain = &chain;
        move |value: u64| {
            let limits = edit(SpineLimits::default(), value);
            reached(check_fixture(
                &chain.parsed,
                &chain.models,
                limits,
                &Cancel::new(),
            ))
        }
    };
    assert_field(
        Setting::S3Nodes,
        FoundationKind::NodeCount,
        100_000,
        run(|mut limits, value| {
            limits.checking = CheckingLimits::new(value)
                .with_input_bytes(limits.checking.input_bytes())
                .with_work_budget(limits.checking.work_budget());
            limits
        }),
    );
    let zero_nodes = run(|mut limits, _| {
        limits.checking = CheckingLimits::new(0)
            .with_input_bytes(limits.checking.input_bytes())
            .with_work_budget(limits.checking.work_budget());
        limits
    })(0);
    assert!(matches!(
        zero_nodes,
        Reached::Limit(limit) if limit.setting() == Setting::S3Nodes
    ));
    assert_field(
        Setting::S3InputBytes,
        FoundationKind::InputBytes,
        1_000_000,
        run(|mut limits, value| {
            limits.checking = limits.checking.with_input_bytes(value);
            limits
        }),
    );
    assert_field(
        Setting::S3WorkUnits,
        FoundationKind::WorkBudget,
        1_000_000,
        run(|mut limits, value| {
            limits.checking = limits.checking.with_work_budget(value);
            limits
        }),
    );
}

/// FR-506-AC-5 (TC-1301 row 11): the model's S3 formal nodes admit at their
/// exact count and refuse when the named setting is zero.
#[trace("FR-506-AC-5", "TC-1301")]
#[test]
fn selected_model_formal_node_limit_is_exact() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let parsed = parse(
        &request(spine_model::unit().as_bytes()),
        SpineLimits::default().source,
        &Cancel::new(),
    )
    .expect("the selected model unit parses")
    .into_value();
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &Cancel::new(),
    )
    .expect("the model selects")
    .into_value();
    let s3_nodes = |bound: u64| {
        let mut limits = SpineLimits::default();
        limits.checking = CheckingLimits::new(bound)
            .with_input_bytes(limits.checking.input_bytes())
            .with_work_budget(limits.checking.work_budget());
        reached(check_fixture(&parsed, &models, limits, &Cancel::new()))
    };
    assert_field(
        Setting::S3Nodes,
        FoundationKind::NodeCount,
        100_000,
        s3_nodes,
    );
    assert!(matches!(
        s3_nodes(0),
        Reached::Limit(limit) if limit.setting() == Setting::S3Nodes
    ));
}

/// FR-255-AC-4 at both entry points, stage-driven: an input that reaches a
/// limit stops with that limit's setting, and the same input passes once the
/// setting is raised, through the settings operation's operand and through a
/// replay request's `stage_limits` entry. Covers `s1.tokens` (parse),
/// `s3.nodes` and `s3.work_units` (check).
#[trace("TC-721", "FR-255-AC-4")]
#[test]
fn a_reached_limit_is_raised_by_the_settings_operation_and_by_a_request() {
    let chain = fixture_chain();
    let entry_points = |name: &'static str| {
        move |value: u64| -> [SpineLimits; 2] {
            let setting = Setting::from_name(name).expect("a table name is a setting");
            let operand = format!("{name}={value}");
            let by_operand = CallerLimits::from_operands([operand.as_str()])
                .expect("a well-formed operand")
                .spine;
            let entries: StageLimits = [(setting, value)].into_iter().collect();
            let by_request = CallerLimits::for_request(
                &entries,
                crate::limits::AccountingLimits::default().0,
                ReplayLimits::default(),
            )
            .spine;
            [by_operand, by_request]
        }
    };
    let check_under = |limits: SpineLimits| {
        reached(check_fixture(
            &chain.parsed,
            &chain.models,
            limits,
            &Cancel::new(),
        ))
    };
    for entry in 0..2 {
        let tokens = entry_points("s1.tokens");
        assert_field(
            Setting::S1Tokens,
            FoundationKind::TokenCount,
            10_000,
            |value| {
                reached(parse(
                    &request(FIXTURE.as_bytes()),
                    tokens(value)[entry].source,
                    &Cancel::new(),
                ))
            },
        );
        let nodes = entry_points("s3.nodes");
        assert_field(
            Setting::S3Nodes,
            FoundationKind::NodeCount,
            100_000,
            |value| check_under(nodes(value)[entry]),
        );
        let work = entry_points("s3.work_units");
        assert_field(
            Setting::S3WorkUnits,
            FoundationKind::WorkBudget,
            1_000_000,
            |value| check_under(work(value)[entry]),
        );
    }
}

/// FR-264-AC-7 and FR-255-AC-4 for `emit.output_bytes`: through the settings
/// operation's operand and a replay request's `stage_limits` entry, the E4
/// entry refuses one byte below the fixture package's canonical length with
/// the `emit.output_bytes` limit naming that bound, refuses at zero, and emits
/// at exactly the length, with the bytes the default ceiling writes.
#[trace("TC-738", "FR-264-AC-7")]
#[test]
fn the_emit_output_ceiling_is_raised_by_the_settings_operation_and_by_a_request() {
    let chain = fixture_chain();
    let default_bytes = chain.emitted.package().bytes().to_vec();
    let length = u64::try_from(default_bytes.len()).unwrap();
    let name = Setting::EmitOutputBytes.name();
    for entry in 0..2 {
        let run = |value: u64| {
            let operand = format!("{name}={value}");
            let by_operand = CallerLimits::from_operands([operand.as_str()])
                .expect("a well-formed operand")
                .spine;
            let entries: StageLimits = [(Setting::EmitOutputBytes, value)].into_iter().collect();
            let by_request = CallerLimits::for_request(
                &entries,
                crate::limits::AccountingLimits::default().0,
                ReplayLimits::default(),
            )
            .spine;
            let limits = [by_operand, by_request][entry];
            assert_eq!(limits.package.output_bytes, value);
            package(&chain.checked, limits.package, &Cancel::new())
        };
        let counter = assert_field(
            Setting::EmitOutputBytes,
            FoundationKind::InputBytes,
            length * 2,
            |value| reached(run(value)),
        );
        assert_eq!(counter, length);
        assert!(matches!(reached(run(0)), Reached::Limit(zero) if zero.actual() > 0));
        let exact = run(length).expect("the exact length emits").into_value();
        assert_eq!(exact.package().bytes(), default_bytes);
    }
    assert_eq!(
        SpineLimits::default().package.output_bytes,
        16_777_216,
        "the outer configuration states the published default"
    );
}

/// FR-255-AC-6, the second half: the effective limits a parsed source and a
/// checked package record equal the table's defaults when nothing is
/// configured.
#[trace("TC-721", "FR-255-AC-6")]
#[test]
fn the_effective_limits_a_checked_package_records_are_the_defaults() {
    use fsl_foundation::SettingLimits;

    let limits = CallerLimits::from_operands([]).expect("no operands").spine;
    let chain = fixture_chain();
    assert_eq!(
        chain.parsed.syntax().effective_limits(),
        SourceLimits::default()
    );
    assert_eq!(
        limits.source.bounds(),
        chain.parsed.syntax().effective_limits().bounds()
    );
    let checked = check_fixture(&chain.parsed, &chain.models, limits, &Cancel::new())
        .unwrap_or_else(|failure| panic!("the fixture checks: {failure:?}"))
        .into_value();
    assert_eq!(
        checked.package().checked().effective_limits(),
        CheckingLimits::default()
    );
}

/// FR-277-AC-1 (TC-758 step 1) for the type-environment ceilings `check`
/// admits the unit's object types under.
#[trace("TC-758", "FR-277-AC-1")]
#[test]
fn check_names_the_type_environment_limit_field_it_reached() {
    let packages = fsl_model_intake::package_input([MODEL_DOCUMENT]).unwrap();
    let model = chain_of(
        spine_model::unit().as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("the model fixture compiles: {failure:?}"));
    let run = |edit: fn(&mut SpineLimits, u64)| {
        let model = &model;
        move |value: u64| {
            let mut limits = SpineLimits::default();
            edit(&mut limits, value);
            reached(check_fixture(
                &model.parsed,
                &model.models,
                limits,
                &Cancel::new(),
            ))
        }
    };
    assert_field(
        Setting::EnvironmentAncestorSteps,
        FoundationKind::EdgeCount,
        10_000,
        run(|limits, value| limits.assembly.environment.ancestor_steps = value),
    );
    assert_field(
        Setting::EnvironmentWorkUnits,
        FoundationKind::WorkBudget,
        10_000_000,
        run(|limits, value| limits.assembly.environment.work_units = value),
    );
}

/// FR-277-AC-1 (TC-758 step 1) and FR-099-AC-7 for the S4 source
/// resolution `check` runs: a unit importing `test/geometry` reaches one
/// library, one import edge and the library's source bytes, and each
/// `dependency.*` limit one below that stops `check` with `LimitExceeded`
/// naming its field.
#[trace("TC-758", "FR-277-AC-1", "TC-446", "FR-099-AC-7")]
#[test]
fn check_names_the_dependency_limit_field_it_reached() {
    let dependencies = DependencyInput::new(vec![geometry()]).expect("admissible");
    let unit = format!(
        "{HEADER}import \"test/geometry\" as g;\n\
         function h using v(): Boolean pure {{ true }}\n"
    );
    let cancel = Cancel::new();
    let parsed = parse(
        &request(unit.as_bytes()),
        SpineLimits::default().source,
        &cancel,
    )
    .expect("the importing unit parses")
    .into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        SpineLimits::default().model,
        &cancel,
    )
    .expect("the importing unit selects no model")
    .into_value();
    let run = |edit: fn(&mut SpineLimits, usize)| {
        let (parsed, models, dependencies) = (&parsed, &models, &dependencies);
        move |value: u64| {
            let mut limits = SpineLimits::default();
            edit(
                &mut limits,
                usize::try_from(value).expect("a test bound fits usize"),
            );
            reached(check(
                parsed,
                crate::spine::UnitCheckOptions::new(
                    "fixture".to_owned(),
                    models,
                    dependencies,
                    limits,
                    &Cancel::new(),
                ),
            ))
        }
    };
    assert_field(
        Setting::DependencyLibraries,
        FoundationKind::NodeCount,
        10,
        run(|limits, value| limits.dependencies.libraries = value),
    );
    assert_field(
        Setting::DependencyImportEdges,
        FoundationKind::EdgeCount,
        10,
        run(|limits, value| limits.dependencies.import_edges = value),
    );
    assert_field(
        Setting::DependencySourceBytes,
        FoundationKind::InputBytes,
        1_000_000,
        run(|limits, value| limits.dependencies.source_bytes = value),
    );
}

/// A reached limit is a limit, never a refusal of the input or a fault, and
/// it reads back as the stage's limit refusal for a caller that renders it.
#[trace("TC-758", "FR-277-AC-1")]
#[test]
fn a_reached_limit_is_a_limit_not_a_fault() {
    let mut limits = SpineLimits::default().source;
    limits.tokens = 1;
    let failure = parse(&request(FIXTURE.as_bytes()), limits, &Cancel::new())
        .expect_err("one token does not hold the fixture");
    assert!(matches!(failure, StageFailure::Limit(_)), "{failure:?}");
    let refusal = refusal_or_fault(failure).expect("a limit is not a fault");
    assert_eq!(refusal.code().as_str(), "stage_limit_exceeded");
    assert_eq!(refusal.stage(), SpineStage::Source);
}

/// FR-275 (TC-769 step 3): an internal invariant failure is a
/// `StageFailure::Fault`, not a panic and not a refusal, and exits as an
/// internal failure.
#[trace("TC-769", "FR-285-AC-3")]
#[test]
fn an_internal_invariant_failure_is_a_fault() {
    use fsl_semantics::check::{CheckCause, KeyFault, SemanticCheckRefusal};
    let refusal = Box::new(CompileRefusal::Check {
        refusals: crate::spine::CheckRefusals::at_first(
            vec![SemanticCheckRefusal {
                location: filament_semantic_value::location::ExpressionLocation::root(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                ),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::UnresolvedDraft,
                ))),
            }],
            None,
        )
        .expect("a check refusal names a cause"),
    });
    let failure = failure_of(refusal.into(), &|_| None);
    assert!(matches!(failure, StageFailure::Fault(_)), "{failure:?}");
    assert!(refusal_or_fault(failure).is_err());
}

/// TC-796 step 4 (FR-303-AC-4), at the spine's failure handling: a checker refusal that names
/// a node rebound from declaration `d1` to `d2` leaves the front end as
/// `runtime_invariant`/`established-invariant-broken` in category internal
/// failure naming the node and both declarations, and no refusal or checked
/// package is returned for the unit.
#[trace("TC-796", "FR-303-AC-4")]
#[test]
fn a_rebound_model_node_leaves_the_front_end_as_an_internal_failure_with_no_package() {
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::correspondence::CorrespondenceConflict;
    use fsl_semantics::check::{CheckCause, KeyFault, SemanticCheckRefusal};
    let node = filament_exact::NodeKey::new(
        "fixture",
        vec![filament_exact::PathSegment::Text("node".into())],
        7,
    )
    .expect("a fixture key");
    let (d1, d2) = (
        DeclarationKey::fixture("ix://test/orders/Invoice"),
        DeclarationKey::fixture("ix://test/orders/Order"),
    );
    let refusal = Box::new(CompileRefusal::Check {
        refusals: crate::spine::CheckRefusals::at_first(
            vec![SemanticCheckRefusal {
                location: filament_semantic_value::location::ExpressionLocation::root(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                ),
                cause: Box::new(CheckCause::InternalFault(Box::new(
                    KeyFault::CorrespondenceConflict(Box::new(
                        CorrespondenceConflict::NodeRebound {
                            node: node.clone(),
                            recorded: d1.clone(),
                            offered: d2.clone(),
                        },
                    )),
                ))),
            }],
            None,
        )
        .expect("a check refusal names a cause"),
    });
    let failure = failure_of(refusal.into(), &|_| None);
    let fault = refusal_or_fault(failure)
        .expect_err("a rebound node is a fault: the unit yields no refusal and no package");
    assert_eq!(fault.stage(), "S3");
    assert_eq!(fault.invariant(), "model-correspondence-one-to-one");
    assert_eq!(
        fault.named(),
        [
            ("node", format!("{node:?}")),
            ("recorded", format!("{d1:?}")),
            ("offered", format!("{d2:?}")),
        ]
    );
    assert_eq!(
        fault.catalog_code(),
        filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken"
        )
    );
    assert_eq!(
        fault.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
}

/// The model fixture with an operation `touch` on `Widget` whose `pre`
/// holds `clauses` (`language`, `text`), and the unit selecting it.
fn widget_with_touch(
    clauses: &[(&str, &str)],
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let mut document: serde_json::Value =
        serde_json::from_slice(MODEL_DOCUMENT).expect("the model fixture is JSON");
    let generated = |identity: &str| {
        serde_json::json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity],
        }})
    };
    let identity = "ix://acme/orders/Widget/touch";
    let widget = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://acme/orders/Widget")
        .expect("the fixture declares Widget");
    widget["operations"] = serde_json::json!([{
        "identity": identity,
        "name": "touch",
        "params": [],
        "pre": (0..clauses.len())
            .map(|position| format!("pre{position}"))
            .collect::<Vec<_>>(),
        "post": [],
        "origin": generated(identity),
        "frame": {"modifies": [], "creates": [], "deletes": []},
    }]);
    widget["clauses"] = clauses
        .iter()
        .enumerate()
        .map(|(position, (language, text))| {
            serde_json::json!({
                "identity": format!("ix://acme/orders/Widget/pre{position}"),
                "clauseId": format!("pre{position}"),
                "language": language,
                "text": text,
                "origin": generated(identity),
            })
        })
        .collect();
    offered_model(&document)
}

/// The unit selecting `document`, the model fixture with its digest.
fn offered_model(
    document: &serde_json::Value,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let bytes = serde_json::to_vec(document).expect("the document serializes");
    let packages = fsl_model_intake::package_input([bytes.as_slice()]).unwrap();
    (spine_model::unit(), packages)
}

/// The model fixture with the clauses `clauses` (`name`, `language`, `text`)
/// on the type `Widget`, and the unit selecting it.
fn widget_with_type_clauses(
    clauses: &[(&str, &str, &str)],
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let mut document: serde_json::Value =
        serde_json::from_slice(MODEL_DOCUMENT).expect("the model fixture is JSON");
    let widget = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://acme/orders/Widget")
        .expect("the fixture declares Widget");
    widget["clauses"] = clauses
        .iter()
        .map(|(name, language, text)| {
            let identity = format!("ix://acme/orders/Widget/{name}");
            serde_json::json!({
                "identity": identity,
                "clauseId": name,
                "language": language,
                "text": text,
                "origin": {"generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }},
            })
        })
        .collect();
    offered_model(&document)
}

/// FR-366: the driver parses each type-level `Invariant` clause of a
/// selected model and leaves a clause in another language unparsed; an
/// invariant whose text does not parse refuses at I1 with the clause and its
/// `TypeDefinition.clauses[k]` member.
#[trace("TC-1050", "FR-366-AC-3")]
#[test]
fn select_parses_type_invariants_and_refuses_text_that_does_not_parse() {
    let limits = SpineLimits::default();
    let live = Cancel::new();
    let select_unit = |clauses: &[(&str, &str, &str)]| {
        let (unit, packages) = widget_with_type_clauses(clauses);
        let parsed = parse(&request(unit.as_bytes()), limits.source, &live)
            .expect("the unit parses")
            .into_value();
        select(&parsed, &packages, limits.model, &live)
    };
    let models = select_unit(&[
        ("Stable", "filament", "true"),
        ("Foreign", "acme:rules", "not an expression((("),
    ])
    .expect("a quire invariant parses and another language is kept verbatim")
    .into_value();
    let [model] = models.models() else {
        panic!("one model");
    };
    let [parsed] = model.type_invariants.as_slice() else {
        panic!("one parsed invariant");
    };
    assert_eq!(parsed.clause.node, "ix://acme/orders/Widget/Stable");
    assert_eq!(parsed.position, 0);

    let failure = select_unit(&[
        ("Stable", "filament", "true"),
        ("Broken", "filament", "true and"),
    ])
    .expect_err("the second clause does not parse");
    let refusal = refusal(failure);
    let CompileRefusal::TypeInvariant { clause, member, .. } = &*refusal else {
        panic!("expected a type invariant refusal, got {refusal:?}");
    };
    assert_eq!(clause.node, "ix://acme/orders/Widget/Broken");
    assert_eq!(
        *member,
        fsl_semantics::model::refusal::MemberPath::new(
            fsl_semantics::model::refusal::MemberRoot::TypeDefinition
        )
        .name("clauses")
        .index(1)
    );
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidSyntax);
}

/// FR-103-AC-8: the driver parses each kept `quire` clause of a selected
/// model's operations and leaves a clause in another language unparsed; a
/// kept clause whose text does not parse refuses at I1 with the operation and
/// its `Operation.pre[k]` member, never as a checked package.
#[trace("FR-103-AC-8", "TC-993")]
#[test]
fn select_parses_kept_operation_clauses_and_refuses_text_that_does_not_parse() {
    let limits = SpineLimits::default();
    let live = Cancel::new();
    let select_unit = |clauses: &[(&str, &str)]| {
        let (unit, packages) = widget_with_touch(clauses);
        let parsed = parse(&request(unit.as_bytes()), limits.source, &live)
            .expect("the unit parses")
            .into_value();
        select(&parsed, &packages, limits.model, &live)
    };
    let models = select_unit(&[
        ("filament", "true"),
        ("acme:rules", "not an expression ((("),
    ])
    .expect("a quire clause parses and another language is kept verbatim")
    .into_value();
    let [model] = models.models() else {
        panic!("one model");
    };
    assert_eq!(model.operation_clauses.len(), 1);
    assert_eq!(model.operation_clauses[0].position, 0);

    let failure = select_unit(&[("filament", "true"), ("filament", "true and")])
        .expect_err("the second clause does not parse");
    let refusal = refusal(failure);
    let CompileRefusal::OperationClause {
        operation, member, ..
    } = &*refusal
    else {
        panic!("expected an operation clause refusal, got {refusal:?}");
    };
    assert_eq!(operation.node, "ix://acme/orders/Widget/touch");
    assert_eq!(
        *member,
        fsl_semantics::model::refusal::MemberPath::new(
            fsl_semantics::model::refusal::MemberRoot::Operation
        )
        .name("pre")
        .index(1)
    );
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidSyntax);
}

/// A check refusal of the type invariant `Widget/Stable` carrying `cause`.
fn type_invariant_check_refusal(cause: fsl_semantics::check::CheckCause) -> CompileRefusal {
    use fsl_semantics::check::{CheckCause, SemanticCheckRefusal, TypeInvariantRefusal};
    CompileRefusal::Check {
        refusals: crate::spine::CheckRefusals::at_first(
            vec![SemanticCheckRefusal {
                location: filament_semantic_value::location::ExpressionLocation::root(
                    filament_semantic_value::location::ExpressionOwner::Expression,
                ),
                cause: Box::new(CheckCause::TypeInvariant(Edge::new(TypeInvariantRefusal {
                    clause: filament_checked::key::DeclarationKey {
                        package: "acme/orders".to_owned(),
                        node: "ix://acme/orders/Widget/Stable".to_owned(),
                    },
                    position: 1,
                    cause,
                }))),
            }],
            None,
        )
        .expect("a check refusal names a cause"),
    }
}

/// FR-366: a stage limit or an internal fault reached while checking a type
/// invariant is a limit or a fault, not a refusal of the input, and the
/// native result names the clause and its `TypeDefinition.clauses[k]`.
#[trace("TC-1050", "FR-366-AC-3")]
#[test]
fn a_limit_or_fault_inside_a_type_invariant_is_read_through_its_wrapper() {
    use fsl_semantics::check::{
        CheckCause, CheckingLimitKind, CheckingStage, KeyFault, StageLimitCause,
    };
    let limit =
        type_invariant_check_refusal(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
            stage: CheckingStage::Typing,
            kind: CheckingLimitKind::Nodes,
            limit: 10,
            actual: 11,
            region: None,
        })));
    let reached = super::limit_of(&limit, &|_| None).expect("a node ceiling is a limit");
    assert_eq!(reached.setting(), Setting::S3Nodes);

    let fault = type_invariant_check_refusal(CheckCause::InternalFault(Box::new(
        KeyFault::UnkeyableRequirements,
    )));
    assert!(super::fault_of(&fault).is_some());

    let named = type_invariant_check_refusal(CheckCause::NonBooleanRoot);
    let fields = named.fields().expect("the refusal names its clause");
    assert_eq!(fields["clause"], "ix://acme/orders/Widget/Stable");
    assert_eq!(fields["member"], "TypeDefinition.clauses[1]");
    assert!(named.to_string().contains("TypeDefinition.clauses[1]"));
}

/// FR-514-AC-1: building the type report resolves every requirement's
/// region without re-walking the location's ancestry per lookup, so a body
/// whose expression tree is 12,000 terms deep reports in time linear in its
/// size. Re-walking costs tens of seconds here; the shared memo costs about a second.
#[trace("FR-514-AC-1")]
#[test]
fn type_report_resolves_a_deep_body_without_rewalking_each_ancestry() {
    const TERMS: usize = 12_000;
    let sum = vec!["x"; TERMS].join(" + ");
    let text = format!("{HEADER}function f using v(x: Int[0, 9]): Boolean pure {{ {sum} < 5 }}\n");
    let cancel = Cancel::new();
    let source_limits = SourceLimits {
        source_bytes: 1 << 28,
        tokens: 1 << 28,
        nodes: 1 << 28,
        work_units: 1 << 20,
        ..SourceLimits::default()
    };
    let identity = identity();
    let parsed = parse(
        &ParseRequest {
            source: &identity,
            path: "unit.native",
            bytes: text.as_bytes(),
        },
        source_limits,
        &cancel,
    )
    .expect("the deep source parses under raised limits")
    .into_value();
    let packages =
        fsl_model_intake::package_input([MODEL_DOCUMENT]).expect("fixture model package input");
    let models = select(
        &parsed,
        &packages,
        ModelNormalizationLimits::default(),
        &cancel,
    )
    .expect("fixture model admits")
    .into_value();
    let raised = SpineLimits {
        source: source_limits,
        checking: SpineLimits::default()
            .checking
            .with_nodes(1 << 40)
            .with_input_bytes(1 << 40)
            .with_work_budget(1 << 40),
        ..SpineLimits::default()
    };
    let checked = check(
        &parsed,
        crate::spine::UnitCheckOptions::new(
            "deep-body".to_owned(),
            &models,
            &DependencyInput::default(),
            raised,
            &cancel,
        ),
    )
    .expect("the deep body checks under raised limits")
    .into_value();
    let started = std::time::Instant::now();
    let report = super::type_report(
        checked.package().checker_record(),
        parsed.source().reference(),
    );
    let elapsed = started.elapsed();
    assert!(
        report.requirements().len() >= TERMS,
        "every term of the body has a requirement row: {}",
        report.requirements().len()
    );
    assert!(
        elapsed < std::time::Duration::from_secs(10),
        "the type report took {elapsed:?}"
    );
}

/// FR-098-AC-34: the recompile checks under the mode it is given. A function
/// whose divisor may be zero is refused `unproved-nonzero` under `Linked`
/// and checks under `Kernel`, and the emitted package records `kernel` on it.
#[trace("TC-1784", "FR-098-AC-34")]
#[test]
fn the_recompile_checks_under_the_given_check_mode() {
    use filament_semantic_value::checking::CheckMode;
    let unit = format!("{HEADER}function r using v(x: Int[0, 9]): Integer pure {{ 10 mod x }}\n");
    let cancel = Cancel::new();
    let dependencies = DependencyInput::default();
    let packages = fsl_model_intake::package_input([]).expect("no model packages");
    let run = |check_mode| {
        let parsed = super::parse_for_continuation(
            &request(unit.as_bytes()),
            SourceLimits::default(),
            &cancel,
        )
        .expect("the unit parses")
        .into_value();
        let admitted =
            admit_parsed_unit_list(vec![parsed], &dependencies).expect("the unit is admitted");
        let models = super::select_units(
            &admitted,
            &packages,
            ModelNormalizationLimits::default(),
            SourceLimits::default(),
            &cancel,
        )
        .expect("no model is selected")
        .into_value();
        check_units_controlled::<fsl_package::UseEmissionBudget>(
            &admitted,
            UnitCheckOptions {
                check_mode,
                ..UnitCheckOptions::new(
                    "fixture".to_owned(),
                    &models,
                    &dependencies,
                    SpineLimits::default(),
                    &cancel,
                )
            },
            super::CheckControls::default(),
        )
    };
    assert!(run(None).is_err(), "Linked refuses the unproved divisor");
    assert!(
        run(Some(CheckMode::Linked)).is_err(),
        "an explicit Linked is the default"
    );
    let checked = run(Some(CheckMode::Kernel))
        .expect("Kernel leaves the divisor to run time")
        .into_value();
    assert_eq!(
        checked[0].package().checker_record().function_check_mode(0),
        Some(CheckMode::Kernel)
    );
}

/// QSL-2849: the `replay.input_bytes` allowance for library packages is
/// charged as each package is emitted. With no room left, the closure stops
/// at the first library it emits: the refusal's counter is that one package's
/// length, which a second library compiled before the check would have
/// raised, and the importing unit is never compiled.
#[test]
fn library_packages_are_charged_as_each_is_emitted() {
    let shapes = SuppliedLibrary {
        identity: "test/shapes".to_owned(),
        source: SourceIdentity::new("a", "shapes"),
        path: "shapes.native".to_owned(),
        bytes: format!(
            "{HEADER}function g using v(x: Int[0, 9]): Boolean pure {{ x < 7 }}\n\
             function k using v(x: Int[0, 9]): Boolean pure {{ x < 8 }}\n"
        )
        .into_bytes(),
    };
    let dependencies = DependencyInput::new(vec![geometry(), shapes]).expect("admissible");
    let unit = format!(
        "{HEADER}import \"test/geometry\" as g;\nimport \"test/shapes\" as s;\n\
         function h using v(): Boolean pure {{ true }}\n"
    );
    let cancel = Cancel::new();
    let packages = fsl_model_intake::package_input([]).expect("no model packages");
    let run = |bound: Option<u64>| {
        let spent = std::cell::Cell::new(0u128);
        let charge = |length: usize| {
            let total = spent.get().saturating_add(length as u128);
            spent.set(total);
            match bound {
                Some(max) if total > u128::from(max) => {
                    Err(LimitExceeded::new(Setting::ReplayInputBytes, max, total))
                }
                _ => Ok(()),
            }
        };
        let parsed = super::parse_for_continuation(
            &request(unit.as_bytes()),
            SourceLimits::default(),
            &cancel,
        )
        .expect("the unit parses")
        .into_value();
        let admitted =
            admit_parsed_unit_list(vec![parsed], &dependencies).expect("the unit is admitted");
        let models = super::select_units(
            &admitted,
            &packages,
            ModelNormalizationLimits::default(),
            SourceLimits::default(),
            &cancel,
        )
        .expect("no model is selected")
        .into_value();
        check_units_controlled::<fsl_package::UseEmissionBudget>(
            &admitted,
            UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                &dependencies,
                SpineLimits::default(),
                &cancel,
            ),
            super::CheckControls {
                external_package_bytes: bound
                    .map(|_| &charge as &dyn Fn(usize) -> Result<(), LimitExceeded>),
                ..Default::default()
            },
        )
    };
    super::UNIT_FINISHES.with(|finishes| finishes.set(0));
    let unbounded = run(None).expect("the closure compiles").into_value();
    let lengths: BTreeMap<String, usize> = unbounded[0]
        .shared_library_packages()
        .iter()
        .map(|(name, package)| (name.as_str().to_owned(), package.bytes().len()))
        .collect();
    assert_eq!(
        super::UNIT_FINISHES.with(std::cell::Cell::get),
        3,
        "the closure compiles two libraries and the importing unit"
    );
    assert_eq!(lengths.len(), 2);
    let first = lengths["test/geometry"];
    let total: usize = lengths.values().sum();
    assert!(first < total);

    super::UNIT_FINISHES.with(|finishes| finishes.set(0));
    let Err(StageFailure::Limit(limit)) = run(Some(0)) else {
        panic!("the allowance refuses the first library package");
    };
    assert_eq!(limit.setting(), Setting::ReplayInputBytes);
    assert_eq!(limit.configured_bound(), 0);
    assert_eq!(
        limit.actual(),
        first as u128,
        "the second library never ran"
    );
    assert_eq!(
        super::UNIT_FINISHES.with(std::cell::Cell::get),
        1,
        "only the first library compiled: the second library and the importing unit never did"
    );

    // Room for exactly the closure's packages admits it.
    run(Some(total as u64)).expect("an allowance equal to the packages admits the closure");
}
