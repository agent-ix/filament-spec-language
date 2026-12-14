// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4601: an S3 refusal whose cause carries the span of the token it
//! concerns is located there, even when its `location` names no region
//! (a `verify` plan's `Origin::Expression`, a `synthesis` site).

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::SourceIdentity;
use ix_trace_rs::trace;

use crate::check::{CheckCause, PackageDeclarations, SemanticCheckRefusal};

const LANGUAGE: &str = "language \"ix:native\" edition \"1-draft\" ;";

/// The one S3 refusal of `text` and the source text its region names.
fn sole_refusal(text: &str) -> (SemanticCheckRefusal, Option<(usize, usize)>) {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "refusal-region"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "refusal-region".to_owned(),
        fsl_forms::build_unit(&parsed).expect("S2 builds the unit"),
        Vec::new(),
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the unit assembles: {refusal:?}"));
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the unit refuses");
    let [refusal] = <[SemanticCheckRefusal; 1]>::try_from(refusals)
        .unwrap_or_else(|refusals| panic!("{text}: one refusal, not {refusals:?}"));
    let region = regions.refusal_region(&refusal).map(|region| {
        assert_eq!(&region.source(), &parsed.source().reference());
        (
            usize::try_from(region.start()).unwrap(),
            usize::try_from(region.end()).unwrap(),
        )
    });
    (refusal, region)
}

/// The byte range of the `nth` (from 0) occurrence of `needle` in `text`.
fn nth(text: &str, needle: &str, n: usize) -> (usize, usize) {
    let start = text
        .match_indices(needle)
        .nth(n)
        .unwrap_or_else(|| panic!("`{needle}` occurs {} times", n + 1))
        .0;
    (start, start + needle.len())
}

/// FR-753-AC-2: a step `claim` naming nothing is refused at the claim's
/// name (the grammar-fuzz reproducer, claim at 89..95).
#[trace("FR-753-AC-2")]
#[test]
fn a_verify_step_missing_claim_is_located_at_the_claim_name() {
    let text = format!(
        "{LANGUAGE} verify sample using sample \
         {{ check sample claim sample method sample domain sample ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::MissingQualifiedName(name) = refusal.cause.as_ref() else {
        panic!("a missing qualified name: {refusal:?}");
    };
    let claim = nth(&text, "sample", 3);
    assert_eq!(claim, (89, 95));
    assert_eq!((name.span.start, name.span.end), claim);
    assert_eq!(region, Some(claim), "{refusal:?}");
}

/// FR-753-AC-2: a repeated step name is refused at the repeat, not the
/// first step.
#[trace("FR-753-AC-2")]
#[test]
fn a_duplicate_verify_step_is_located_at_the_repeated_name() {
    let step = "check sample claim sample method sample domain sample ;";
    let text = format!("{LANGUAGE} verify sample using sample {{ {step} {step} }}");
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::DuplicateVerificationStep { second, .. } = refusal.cause.as_ref() else {
        panic!("a duplicate step: {refusal:?}");
    };
    let repeat = nth(&text, "check sample", 1);
    let repeat = (repeat.0 + "check ".len(), repeat.1);
    assert_eq!((second.start, second.end), repeat);
    assert_eq!(region, Some(repeat), "{refusal:?}");
}

/// FR-753-AC-2: an explicit `bound 0` is refused at the zero literal.
#[trace("FR-753-AC-2")]
#[test]
fn a_zero_verify_bound_is_located_at_the_literal() {
    let text = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type D = Int[0, 2];\n\
         function c using v(): Boolean pure {{ true }}\n\
         verify P using v {{ check a claim c method model_check domain D bound 0 ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    assert!(
        matches!(
            refusal.cause.as_ref(),
            CheckCause::VerificationPlanBoundZero { .. }
        ),
        "a zero bound: {refusal:?}"
    );
    let zero = nth(&text, "bound 0", 0);
    assert_eq!(
        region,
        Some((zero.0 + "bound ".len(), zero.1)),
        "{refusal:?}"
    );
}

/// A `synthesis` whose `domain` names nothing is refused at the domain
/// name, though its `TypeDeclaration` site names no region.
#[test]
fn a_synthesis_missing_domain_is_located_at_the_domain_name() {
    let text = format!(
        "{LANGUAGE}\nprofile v = \"filament.value.complete/v1\";\n\
         type Digit = Int[0, 9];\n\
         synthesis Pick using v grammar Digit domain Nowhere satisfies {{ true }};"
    );
    let (refusal, region) = sole_refusal(&text);
    let CheckCause::MissingQualifiedName(name) = refusal.cause.as_ref() else {
        panic!("a missing qualified name: {refusal:?}");
    };
    let domain = nth(&text, "Nowhere", 0);
    assert_eq!((name.span.start, name.span.end), domain);
    assert_eq!(region, Some(domain), "{refusal:?}");
}

/// FR-753-AC-2: a method that does not apply to the claim's family is
/// refused at the method name.
#[trace("FR-753-AC-2")]
#[test]
fn an_inapplicable_verify_method_is_located_at_the_method_name() {
    let text = format!(
        "{LANGUAGE}\nprofile p = \"filament.temporal.infinite-trace/v1\";\n\
         type D = Int[0, 2];\n\
         temporal A using p over (b: Boolean) clock \"s\" on origin {{ holds(true) }}\n\
         verify P using p {{ check a claim A method schedulability domain D ; }}"
    );
    let (refusal, region) = sole_refusal(&text);
    assert!(
        matches!(
            refusal.cause.as_ref(),
            CheckCause::VerificationPlanInapplicableMethod { .. }
        ),
        "an inapplicable method: {refusal:?}"
    );
    assert_eq!(region, Some(nth(&text, "schedulability", 0)), "{refusal:?}");
}
