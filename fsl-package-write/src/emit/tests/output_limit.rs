// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-264 Behavior 5, FR-255 `emit.output_bytes` (TC-738, TC-721): the
//! caller-owned ceiling on one emission's canonical bytes, driven through
//! zero, `N - 1` and `N` for the package's measured length `N`.

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::{Setting, SettingLimits};

use super::*;
use crate::EmitLimits;

/// The refusal an emission under `bound` returned, whose limit is the one
/// `emit.output_bytes` reached.
fn limit_of(refusal: EmitRefusal) -> fsl_foundation::diagnostic::LimitExceeded {
    assert_eq!(refusal.code(), Code::StageLimitExceeded);
    assert_eq!(refusal.cause(), Some("input-bytes-exceeded"));
    match refusal {
        EmitRefusal::OutputLimit(limit) => limit,
        other => panic!("expected the output limit, got {other:?}"),
    }
}

fn emitted_at(package: &CheckedPackage, bound: u64) -> Result<Emission, EmitRefusal> {
    crate::emit(
        package,
        &crate::EmitRequest::new(EmitLimits::new(bound)).regions(&whole_unit),
    )
    .map(|emission| {
        std::sync::Arc::into_inner(emission).expect("an unremembered emission has one owner")
    })
}

const UNIT_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                            profile v = \"filament.value.complete/v1\";\n\
                            function f using v(): Boolean pure { ";

/// A pure Boolean function whose body is `depth` nested `not` expressions,
/// read and checked from source with front-end ceilings raised to fit.
fn nested_not_package(depth: usize) -> CheckedPackage {
    checked_unit(&format!("{UNIT_HEADER}{}true }}\n", "not ".repeat(depth)))
}

/// A pure Boolean function whose body is `depth` nested `let`s, which hold no
/// term and so carry no body-location row.
fn nested_let_package(depth: usize) -> CheckedPackage {
    let bindings: String = (0..depth)
        .map(|level| format!("let b{level} = true in "))
        .collect();
    checked_unit(&format!("{UNIT_HEADER}{bindings}true }}\n"))
}

/// `source` read and checked with front-end ceilings raised to fit it.
fn checked_unit(source: &str) -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source_limits = fsl_cst::SyntaxLimits {
        source_bytes: source.len(),
        tokens: source.len(),
        nodes: source.len().saturating_mul(16),
        ..fsl_cst::SyntaxLimits::default()
    };
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "nested-not.native"),
        "nested-not.native",
        source.as_bytes(),
        source_limits,
    )
    .expect("nested-not source parses");
    assert!(parsed.is_admissible(), "nested-not source is admissible");
    let forms = fsl_forms::build_unit(&parsed).expect("nested-not source has forms");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "nested-not".to_owned(),
        forms,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("nested-not source assembles");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("nested-not source checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

fn emitted_byte_count(depth: usize) -> usize {
    let package = nested_let_package(depth);
    let emission = crate::emit(
        &package,
        &crate::EmitRequest::new(EmitLimits::new(u64::MAX)),
    )
    .unwrap_or_else(|refusal| panic!("depth {depth} emits under a raised output limit: {refusal}"));
    emission.package().bytes().len()
}

/// The bound is inclusive: `N` bytes under bound `N` are emitted, byte for
/// byte as under a larger bound; `N - 1` and `0` refuse, naming the setting,
/// the configured bound and the first unpaid byte, and return no partial package.
#[trace("TC-738", "FR-264-AC-6")]
#[test]
fn a_package_is_emitted_at_its_exact_length_and_refused_one_below_and_at_zero() {
    let package = package(vec![t()]);
    let larger = emitted_at(&package, u64::MAX).expect("an unbounded ceiling emits");
    let bytes = larger.package().bytes();
    let n = u64::try_from(bytes.len()).unwrap();
    assert!(n > 1, "the fixture package has bytes to bound");

    let exact = emitted_at(&package, n).expect("a ceiling of exactly N bytes emits");
    assert_eq!(exact.package().bytes(), bytes);

    for bound in [n - 1, 0] {
        let refusal = emitted_at(&package, bound).expect_err("a ceiling below N refuses");
        let limit = limit_of(refusal);
        assert_eq!(limit.setting(), Setting::EmitOutputBytes);
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(
            limit.actual(),
            u128::from(bound) + 1,
            "a fresh emission reports its first unpaid byte"
        );
        assert!(
            limit.to_string().contains("emit.output_bytes"),
            "the refusal names the setting that raises it: {limit}"
        );
    }
}

/// An emission remembered by an earlier call counts the same bytes against
/// the bound the later call supplies: refused below `N` with actual exactly
/// `bound + 1`, returned unchanged at `N`.
#[trace("TC-738", "FR-264-AC-7")]
#[test]
fn a_remembered_emission_is_held_to_the_bound_of_the_later_call() {
    let package = package(vec![t_read_from_text()]);
    let first = crate::emit(&package, &crate::EmitRequest::new(EmitLimits::fixture()))
        .expect("the package emits");
    let bytes = first.package().bytes().to_vec();
    let n = u64::try_from(bytes.len()).unwrap();

    let at = crate::emit(&package, &crate::EmitRequest::new(EmitLimits::new(n)))
        .expect("the remembered bytes fit N");
    assert_eq!(at.package().bytes(), bytes);

    for bound in [n - 1, 0] {
        let limit = limit_of(
            crate::emit(&package, &crate::EmitRequest::new(EmitLimits::new(bound)))
                .expect_err("N bytes exceed the bound"),
        );
        assert_eq!(limit.setting(), Setting::EmitOutputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
    }
}

/// The dependency emissions a link makes run under the caller's ceiling: a
/// dependency whose bytes exceed it refuses the link with the output limit.
#[trace("TC-738", "FR-264-AC-6")]
#[test]
fn a_link_refuses_a_dependency_whose_emission_exceeds_the_ceiling() {
    let refused = crate::link_with(
        root_graph(),
        vec![import("test/units", dependency("test/units"))],
        EmitLimits::new(1),
    )
    .expect_err("the dependency does not fit one byte");
    let crate::LinkRefusal::DependencyEmission {
        identity,
        refusal: Some(refusal),
    } = refused
    else {
        panic!("expected a dependency emission refusal, got {refused:?}");
    };
    assert_eq!(identity, lib("test/units"));
    let limit = limit_of(*refusal);
    assert_eq!(limit.configured_bound(), 1);
    crate::link_with(
        root_graph(),
        vec![import("test/units", dependency("test/units"))],
        EmitLimits::fixture(),
    )
    .expect("the same link under the fixture ceiling succeeds");
}

/// FR-255-AC-20: the setting names exactly the output-byte field, accepts
/// zero and `u64::MAX`, and no other setting changes it.
#[trace("TC-721", "FR-255-AC-20", "FR-255-AC-50")]
#[test]
fn emit_output_bytes_sets_only_the_output_byte_bound() {
    let mut limits = EmitLimits::new(7);
    assert_eq!(
        limits.bounds(),
        vec![
            (Setting::EmitOutputBytes, 7),
            (
                Setting::EmitUseLocationWorkUnits,
                fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS
            ),
            (
                Setting::EmitUseLocationStorage,
                fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE
            ),
        ]
    );
    for bound in [0, u64::MAX] {
        assert!(limits.set_bound(Setting::EmitOutputBytes, bound));
        assert_eq!(limits.output_bytes, bound);
    }
    assert!(!limits.set_bound(Setting::I2InputBytes, 1));
    assert_eq!(limits.output_bytes, u64::MAX);
    assert_eq!(Setting::EmitOutputBytes.name(), "emit.output_bytes");
    assert_eq!(Setting::EmitOutputBytes.kind(), LimitKind::InputBytes);
    assert_eq!(EmitLimits::new(1).with_output_bytes(9).output_bytes, 9);
    for setting in [
        Setting::EmitUseLocationWorkUnits,
        Setting::EmitUseLocationStorage,
    ] {
        let before = limits;
        assert!(limits.set_bound(setting, 0));
        assert_eq!(limits.output_bytes, before.output_bytes);
        if setting == Setting::EmitUseLocationWorkUnits {
            assert_eq!(limits.use_location_work_units, 0);
            assert_eq!(limits.use_location_storage, before.use_location_storage);
        } else {
            assert_eq!(limits.use_location_storage, 0);
            assert_eq!(
                limits.use_location_work_units,
                before.use_location_work_units
            );
        }
    }
}

/// QSL-1985: canonical emission cost for a body that holds no term row scales
/// with its nested `let` count; the measured bytes per level stay within 5%.
/// A body of nested terms also writes a body-location row per term, each row
/// carrying a compact relative path (FR-531); the next test exercises its
/// measured output-byte boundary.
#[trace("FR-264-AC-6", "FR-255-AC-1")]
#[test]
fn nested_let_emission_bytes_are_linear_at_one_and_five_thousand_levels() {
    let at_one_thousand = emitted_byte_count(1_000);
    let at_five_thousand = emitted_byte_count(5_000);
    let per_let_at_one_thousand = at_one_thousand / 1_000;
    let per_let_at_five_thousand = at_five_thousand / 5_000;
    let difference = per_let_at_one_thousand.abs_diff(per_let_at_five_thousand);

    eprintln!(
        "measured canonical bytes per let: depth 1,000 => {per_let_at_one_thousand}, depth 5,000 => {per_let_at_five_thousand}"
    );
    assert!(
        per_let_at_one_thousand > 0,
        "the emitted package is nonempty"
    );
    assert!(
        difference * 100 <= per_let_at_one_thousand.max(per_let_at_five_thousand) * 5,
        "bytes per let should remain linear: 1,000 => {at_one_thousand} bytes ({per_let_at_one_thousand}/let), 5,000 => {at_five_thousand} bytes ({per_let_at_five_thousand}/let)"
    );
}

/// FR-264: relative body locations keep 4,500 nested `not`s below the default
/// ceiling. An explicit ceiling one byte below their output still refuses at
/// a source occurrence, and raising that named ceiling admits the same bytes.
#[trace("FR-264-AC-6", "FR-255-AC-4")]
#[test]
fn a_deep_nested_not_names_and_obeys_the_output_byte_limit() {
    const DEFAULT_OUTPUT_BYTES: u64 = 16_777_216;
    let shallow = nested_not_package(100);
    crate::emit(
        &shallow,
        &crate::EmitRequest::new(EmitLimits::new(DEFAULT_OUTPUT_BYTES)),
    )
    .expect("100 nested nots emit under the default output limit");

    let deep = nested_not_package(4_500);
    let admitted = crate::emit(
        &deep,
        &crate::EmitRequest::new(EmitLimits::new(DEFAULT_OUTPUT_BYTES)),
    )
    .expect("relative body locations fit the default output ceiling");
    let bytes = u64::try_from(admitted.package().bytes().len()).expect("a fixture length");
    let refusal = crate::emit(
        &deep,
        &crate::EmitRequest::new(EmitLimits::new(
            bytes.checked_sub(1).expect("a nonempty package"),
        )),
    )
    .expect_err("one byte below the emitted package refuses");
    let EmitRefusal::OutputLimit(limit) = &refusal else {
        panic!("expected emit.output_bytes refusal, got {refusal:?}");
    };
    assert_eq!(limit.setting(), Setting::EmitOutputBytes);
    assert_eq!(limit.kind(), LimitKind::InputBytes);
    assert!(
        limit.locus().is_some(),
        "the emit refusal identifies a source occurrence"
    );
    let message = refusal.to_string();
    assert!(message.contains("output byte limit"), "{message}");
    assert!(message.contains("emit.output_bytes"), "{message}");

    let exact = crate::emit(&deep, &crate::EmitRequest::new(EmitLimits::new(bytes)))
        .expect("raising emit.output_bytes admits the 4,500-level package");
    assert_eq!(exact.package().bytes(), admitted.package().bytes());
}

/// FR-264-AC-6 over a body that writes body-location rows: a package of `N`
/// canonical bytes is emitted at bound `N`, byte for byte as under a larger
/// bound, so the byte charge of its rows never exceeds the bytes written; at
/// `N - 1` it is refused.
#[trace("TC-738", "FR-264-AC-6")]
#[test]
fn a_package_with_body_location_rows_is_emitted_at_its_exact_length() {
    let package = nested_not_package(300);
    let larger = crate::emit(
        &package,
        &crate::EmitRequest::new(EmitLimits::new(u64::MAX)),
    )
    .expect("an unbounded ceiling emits");
    let rows = serde_json::from_slice::<serde_json::Value>(larger.package().bytes())
        .expect("the package is JSON")["checked_term_data"]["body_locations"]
        .as_array()
        .map_or(0, Vec::len);
    assert!(rows >= 300, "the body writes a row per term: {rows}");
    let n = u64::try_from(larger.package().bytes().len()).unwrap();

    let exact = crate::emit(&package, &crate::EmitRequest::new(EmitLimits::new(n)))
        .expect("a ceiling of exactly N bytes emits");
    assert_eq!(exact.package().bytes(), larger.package().bytes());
    let limit = limit_of(
        crate::emit(&package, &crate::EmitRequest::new(EmitLimits::new(n - 1)))
            .expect_err("a ceiling below N refuses"),
    );
    assert_eq!(limit.configured_bound(), n - 1);
    assert!(limit.actual() > u128::from(n - 1));
}

/// QSL-2849: the source map is written verbatim, so a bound below its bytes
/// refuses before any typed row is built. Allocations are counted, not time: a
/// refusal the source map causes (bound N/10) allocates within 1% of a refusal
/// at bound 1, so nothing after the source-map charge ran, and the work it skips
/// (the gap to a refusal at the final encode, bound `N - 1`) is more than a
/// quarter of its own cost; the first unpaid byte is exactly `bound + 1` in all.
#[trace("TC-738", "FR-264-AC-9")]
#[test]
fn a_bound_below_the_source_map_refuses_before_the_typed_rows_are_built() {
    // A `let` chain has no body-location rows, which main already meters per
    // row, so only the source-map charge can refuse early here.
    let package = nested_let_package(1_000);
    let bytes = u64::try_from(emitted_byte_count_of(&package)).expect("a fixture length");

    let allocations = |bound: u64| {
        let mut outcome = None;
        let info = allocation_counter::measure(|| {
            outcome = Some(emitted_at(&package, bound));
        });
        let refusal = outcome
            .expect("emission ran")
            .expect_err("a bound below N refuses");
        let limit = limit_of(refusal);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
        info.count_total
    };
    // Initialize the measurement machinery before observing the emitter.
    let _ = allocation_counter::measure(|| {});

    let first = allocations(1);
    let early = allocations(bytes / 10);
    let late = allocations(bytes - 1);
    // A bound of one byte refuses at the first charge, so it is the whole cost
    // of building the source map. A refusal at N/10 must cost the same: nothing
    // after the source-map charge ran.
    assert!(
        early.abs_diff(first).saturating_mul(100) < first,
        "a refusal at the source map stops at its charge: {early} against {first}"
    );
    // The work an early refusal skips (typed rows and the final encode) is a
    // fixed fraction of the emission, not a rounding error.
    assert!(
        late.saturating_sub(early).saturating_mul(4) > early,
        "an early refusal skips the typed rows: {early} against {late}"
    );
}

/// QSL-2849: typed rows are charged as each section is built. A package whose
/// source map fits but whose claim-name rows overflow refuses before the
/// sections after them are built (allocations are counted, not time), with the
/// first unpaid byte exactly `bound + 1`.
#[trace("TC-738", "FR-264-AC-9")]
#[test]
fn a_bound_below_the_typed_rows_refuses_before_the_later_rows_are_built() {
    let claims: Vec<String> = (0..150)
        .map(|index| super::probabilistic::claim(&format!("C{index}_{}", "x".repeat(2_000)), "0.5"))
        .collect();
    let refs: Vec<&str> = claims.iter().map(String::as_str).collect();
    let package = super::probabilistic::claims_package_plain(&refs);
    let emit = |bound: u64| {
        crate::emit(
            &package,
            &crate::EmitRequest::new(EmitLimits::new(bound))
                .selections(&[])
                .cancel(&Cancel::new()),
        )
    };
    let bytes = u64::try_from(
        emit(u64::MAX)
            .expect("a raised output limit emits")
            .package()
            .bytes()
            .len(),
    )
    .expect("a fixture length");

    let allocations = |bound: u64| {
        let mut outcome = None;
        let info = allocation_counter::measure(|| {
            outcome = Some(emit(bound));
        });
        let limit = limit_of(
            outcome
                .expect("emission ran")
                .expect_err("a bound below N refuses"),
        );
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
        info.count_total
    };
    let _ = allocation_counter::measure(|| {});
    let wire: serde_json::Value =
        serde_json::from_slice(emit(u64::MAX).expect("emits").package().bytes())
            .expect("the package is JSON");
    let section = |name: &str| serde_json::to_vec(&wire[name]).expect("a section").len() as u64;
    let (map, names) = (section("source_map"), section("claim_names"));
    assert!(map < names, "the claim-name rows are the larger section");
    // A bound the source map fits under and the claim-name rows overflow.
    let bound = map + names / 2;
    let early = allocations(bound);
    let late = allocations(bytes - 1);
    assert!(
        early.saturating_mul(4) < late.saturating_mul(3),
        "refusing at the claim-name rows skips the rows after them: {early} against {late}"
    );
}

/// QSL-2849: body-location rows count into the same running total as the
/// sections before them, so a package that overruns only when its sections are
/// summed refuses inside the body rows, before the rows after them are built.
/// The bound sits below the summed sections and above the body-location rows
/// alone, which the rows' own meter did not refuse.
#[trace("TC-738", "FR-264-AC-9")]
#[test]
fn body_location_rows_count_into_the_shared_total() {
    let package = nested_not_package(1_000);
    let emit = |bound: u64| {
        crate::emit(
            &package,
            &crate::EmitRequest::new(EmitLimits::new(bound))
                .selections(&[])
                .cancel(&Cancel::new()),
        )
    };
    let emitted = emit(u64::MAX).expect("a raised output limit emits");
    let bytes = u64::try_from(emitted.package().bytes().len()).expect("a fixture length");
    let wire: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("the package is JSON");
    let map = serde_json::to_vec(&wire["source_map"])
        .expect("a section")
        .len() as u64;
    let rows = serde_json::to_vec(&wire["checked_term_data"]["body_locations"])
        .expect("a section")
        .len() as u64;
    let bound = map + rows / 2;
    assert!(
        rows < bound,
        "the rows alone fit the bound: {rows} against {bound}"
    );

    let allocations = |bound: u64| {
        let mut outcome = None;
        let info = allocation_counter::measure(|| {
            outcome = Some(emit(bound));
        });
        let limit = limit_of(
            outcome
                .expect("emission ran")
                .expect_err("a bound below N refuses"),
        );
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
        info.count_total
    };
    let _ = allocation_counter::measure(|| {});
    let (early, late) = (allocations(bound), allocations(bytes - 1));
    assert!(
        early.saturating_mul(4) < late.saturating_mul(3),
        "refusing inside the body rows skips the work after them: {early} against {late}"
    );
}

fn emitted_byte_count_of(package: &CheckedPackage) -> usize {
    emitted_at(package, u64::MAX)
        .expect("a raised output limit emits")
        .package()
        .bytes()
        .len()
}

/// A pure Integer function whose body is `terms` additions of its parameter,
/// nested on the right.
fn nested_sum_package(terms: usize) -> CheckedPackage {
    checked_unit(&format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function f using v(x: Integer): Integer pure {{ {}x }}\n",
        "x + ".repeat(terms)
    ))
}

/// A refused emission's peak live bytes grow with a sum's length, not with its
/// square. Every term of a sum is one level deeper than the one before, so
/// holding a child-index path for each position holds a quadratic number of
/// indices (over 16,000,000 at 4,000 terms). Four times the terms stays under
/// five times the peak; allocations are counted, not time or process memory.
#[test]
fn a_refused_deep_sum_peaks_in_proportion_to_its_length() {
    let peak = |terms: usize| {
        let package = nested_sum_package(terms);
        let mut outcome = None;
        let info = allocation_counter::measure(|| {
            outcome = Some(crate::emit(
                &package,
                &crate::EmitRequest::new(EmitLimits::new(1))
                    .selections(&[])
                    .cancel(&Cancel::new()),
            ));
        });
        let limit = limit_of(
            outcome
                .expect("emission ran")
                .expect_err("one byte does not fit"),
        );
        assert_eq!(limit.configured_bound(), 1);
        assert_eq!(limit.actual(), 2);
        info.bytes_max
    };
    let _ = allocation_counter::measure(|| {});

    let (short, long) = (peak(1_000), peak(4_000));
    assert!(
        long < short.saturating_mul(5),
        "peak live bytes grew faster than the sum: {short} at 1,000 terms, {long} at 4,000"
    );
}

/// A checked unit selecting a model package that holds a chain of `edges`
/// operation redefinitions: `edges + 1` object types, each a direct subtype of
/// the one before, whose one operation redefines its parent's. The effective
/// view holds one declaration per type and inherited member, so the model
/// correspondence body grows with the square of `edges`.
fn redefinition_chain_package(edges: usize) -> (CheckedPackage, Vec<u8>) {
    let (bounds, storage) = crate::emit::tests::execution();
    use super::tc235_k2::{declaration, domain_document, id, operation};

    let types: Vec<Value> = (0..=edges)
        .map(|level| {
            let name = format!("A{level}");
            let mut redefiner = operation(&name, &format!("op{level}"));
            let mut supertypes = Vec::new();
            if let Some(parent) = level.checked_sub(1) {
                redefiner["redefines"] = json!(id(&format!("A{parent}/op{parent}")));
                supertypes.push(id(&format!("A{parent}")));
            }
            declaration(
                &name,
                "thing",
                json!({
                    "supertypes": supertypes,
                    "fields": [], "operations": [redefiner],
                }),
            )
        })
        .collect();
    let document = super::wire_bytes(&domain_document(
        types,
        // An object type that needs no identity field, so the chain declares
        // operations and nothing else.
        vec![json!({
            "kind": {"module": super::tc235_k2::BUSINESS, "name": "thing"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "record", "members": {},
                "meaning": fsl_semantics::model::intake::meaning::OBJECT_TYPE,
            },
        })],
    ))
    .expect("the chain package encodes");
    let packages = crate::emit::tests::model_input([document.as_slice()])
        .expect("the chain package is admitted");
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
                profile P = \"filament.model.complete/v1\";\n\
                model M = \"test/orders\";\n\
                function keep using P(): Boolean pure { true }\n";
    let mut declarations = super::assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles against the chain package");
    let pending = declarations
        .link_dispatch(Default::default(), &bounds, &storage)
        .unwrap_or_else(|refusals| panic!("{refusals:?}"));
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{:?}", pending.report(refusals)));
    (CheckedPackage::link(graph), document)
}

/// The model correspondence body of a redefinition chain is charged while it
/// is built: a refused emission's peak live bytes stay near the bound when the
/// chain, and so the whole body, grows about fourfold. The charge never
/// exceeds what the package carries: at exactly its length it still emits, byte
/// for byte as under a larger bound.
#[trace("TC-738", "FR-264-AC-6", "FR-264-AC-9")]
#[test]
fn an_over_limit_model_correspondence_is_refused_before_it_is_built() {
    const BOUND: u64 = 64 * 1024;
    let refused = |package: &CheckedPackage, bound: u64| {
        let mut outcome = None;
        let info = allocation_counter::measure(|| {
            outcome = Some(crate::emit(
                package,
                &crate::EmitRequest::new(EmitLimits::new(bound))
                    .selections(&[])
                    .cancel(&Cancel::new()),
            ));
        });
        let limit = limit_of(
            outcome
                .expect("emission ran")
                .expect_err("a bound below N refuses"),
        );
        assert_eq!(limit.setting(), Setting::EmitOutputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
        info
    };
    let _ = allocation_counter::measure(|| {});

    let short = redefinition_chain_package(32).0;
    let long = redefinition_chain_package(64).0;
    let (short_peak, long_peak) = (
        refused(&short, BOUND).bytes_max,
        refused(&long, BOUND).bytes_max,
    );
    eprintln!("short_peak={short_peak} long_peak={long_peak}");
    assert!(
        long_peak < short_peak.saturating_mul(2),
        "peak live bytes follow the bound, not the chain: {short_peak} then {long_peak}"
    );

    let emit = |bound: u64| {
        crate::emit(
            &long,
            &crate::EmitRequest::new(EmitLimits::new(bound))
                .selections(&[])
                .cancel(&Cancel::new()),
        )
    };
    let larger = emit(u64::MAX).expect("a raised output limit emits");
    let bytes = u64::try_from(larger.package().bytes().len()).expect("a fixture length");
    let exact = emit(bytes).expect("a ceiling of exactly N bytes emits");
    assert_eq!(exact.package().bytes(), larger.package().bytes());
    let early = refused(&long, bytes / 10).count_total;
    let late = refused(&long, bytes - 1).count_total;
    eprintln!("bytes={bytes} early={early} late={late}");
    assert!(
        early.saturating_mul(3) < late.saturating_mul(2),
        "an early refusal skips the rest of the body: {early} against {late}"
    );
}

/// A chain package of `N` bytes is emitted at bound `N`, byte for byte as under
/// a larger bound, and refused at `N - 1` and `0`. The strict reader rebuilds,
/// from the package emitted at exactly its
/// length, one declaration per type and one per type and member it declares or
/// inherits, hidden redefined members included.
#[trace("TC-738", "FR-264-AC-6", "FR-400-AC-14")]
#[test]
fn a_chain_correspondence_emitted_at_its_length_reads_back_every_declaration() {
    let (package, document) = redefinition_chain_package(2);
    let emit = |bound: u64| {
        crate::emit(
            &package,
            &crate::EmitRequest::new(EmitLimits::new(bound))
                .selections(&[])
                .cancel(&Cancel::new()),
        )
    };
    let emitted = emit(u64::MAX).expect("a raised output limit emits");
    let bytes = u64::try_from(emitted.package().bytes().len()).expect("a fixture length");
    let emission = emit(bytes).expect("a ceiling of exactly N bytes emits");
    assert_eq!(emission.package().bytes(), emitted.package().bytes());
    for bound in [bytes - 1, 0] {
        let limit = limit_of(emit(bound).expect_err("a ceiling below N refuses"));
        assert_eq!(limit.setting(), Setting::EmitOutputBytes);
        assert_eq!(limit.kind(), LimitKind::InputBytes);
        assert_eq!(limit.configured_bound(), bound);
        assert_eq!(limit.actual(), u128::from(bound) + 1);
    }

    let mut read: Vec<(Option<String>, String)> =
        super::source_objects::read_correspondence(&emission, &document)
            .into_iter()
            .map(|preimage| {
                let owner = preimage
                    .owner_effective_type
                    .map(|owner| owner.original().node().to_owned());
                (owner, preimage.original.node)
            })
            .collect();
    read.sort();

    let id = super::tc235_k2::id;
    let declared = |name: &str| (None, id(name));
    let member = |owner: &str, name: &str| (Some(id(owner)), id(name));
    assert_eq!(
        read,
        vec![
            declared("A0"),
            declared("A1"),
            declared("A2"),
            member("A0", "A0/op0"),
            member("A1", "A0/op0"),
            member("A1", "A1/op1"),
            member("A2", "A0/op0"),
            member("A2", "A1/op1"),
            member("A2", "A2/op2"),
        ]
    );
}
