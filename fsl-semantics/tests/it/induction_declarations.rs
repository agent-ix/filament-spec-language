// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1064 (TC-3304): the S3 admission and typed refusals of an `induction`
//! declaration, over TC-458's `ConfigVersion` fixture package.

use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{AbstractionRefusal, CheckCause, InductionName, InductionRefusal};
use ix_trace_rs::trace;
use serde_json::json;

use crate::model_operations::{
    admit_and_assemble_with_body, attempt_update_modifies_version_number, config_version_document,
};

const DEFINITIONS: &str = "\
predicate Holds(x: Integer): Boolean { true }
predicate IsBase(x: Integer): Boolean { x = 0 }
predicate Extends(a: Integer, b: Integer): Boolean { b = a + 1 }
function Measure(x: Integer): Integer pure { x }
";
const COMPLETE: &str = "induction I of Holds { base IsBase; step Extends; order Measure; }\n";
const SECOND: &str = "induction J of Holds { base IsBase; step Extends; order Measure; }\n";

fn assert_duplicate_property(error: &InductionRefusal, text: &str) {
    assert_eq!(error.code(), Code::ConflictingDeclaration);
    assert_eq!(error.cause(), "duplicate-declaration");
    let InductionRefusal::DuplicateProperty {
        first,
        second,
        span,
    } = error
    else {
        panic!("expected two inductions of Holds: {error:?}");
    };
    assert_eq!((first.as_str(), second.as_str()), ("I", "J"));
    assert_eq!(&text[span.start..span.end], "J");
}

#[trace("FR-1064-AC-11", "TC-3304")]
#[test]
fn only_an_admitted_induction_reserves_the_property() {
    let both = format!("{COMPLETE}{SECOND}");
    assert_duplicate_property(
        &refusal(&both),
        &raw_source(&format!("{DEFINITIONS}{both}")),
    );
    let malformed = format!("induction I of Holds {{ base IsBase; order Measure; }}\n{SECOND}");
    assert!(matches!(
        refusal(&malformed),
        InductionRefusal::MissingMember { .. }
    ));
}

#[trace("FR-1064-AC-11", "TC-3304")]
#[test]
fn a_second_induction_in_another_unit_names_both_declarations() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let primary =
        format!("profile Complete = \"filament.value.complete/v1\";\n{DEFINITIONS}{COMPLETE}");
    let secondary = format!("profile Complete = \"filament.value.complete/v1\";\n{SECOND}");
    let declarations = crate::model_operations::assemble_units(
        &[("primary", &primary), ("secondary", &secondary)],
        &[&document],
    );
    let location = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
            name: "induction J".to_owned(),
        },
    );
    let region = declarations
        .region(&location)
        .expect("the later declaration");
    assert_eq!(region.source().identity(), "secondary");
    let errors = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the property already has an induction in primary");
    let [error] = errors.as_slice() else {
        panic!("expected one refusal: {errors:?}")
    };
    let CheckCause::Abstraction(cause) = error.cause.as_ref() else {
        panic!("{error:?}")
    };
    let AbstractionRefusal::Induction(reason) = cause.as_ref() else {
        panic!("{error:?}")
    };
    assert_eq!(error.location, location);
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{secondary}\n");
    assert_duplicate_property(reason, &source);
}

fn raw_source(body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = \"example/config-version\";\n{body}\n"
    )
}

fn check(declaration: &str) -> Result<SourceCheckedGraph, Vec<InductionRefusal>> {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let body = format!("{DEFINITIONS}{declaration}");
    let declarations = admit_and_assemble_with_body(&document, &body)
        .unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"));
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .map_err(|refusals| {
            refusals
                .into_iter()
                .map(|refusal| match *refusal.cause {
                    CheckCause::Abstraction(cause) => match *cause {
                        AbstractionRefusal::Induction(induction) => *induction,
                        other => panic!("{declaration}: not an induction refusal: {other:?}"),
                    },
                    other => panic!("{declaration}: not an induction refusal: {other:?}"),
                })
                .collect()
        })
}

fn refusal(declaration: &str) -> InductionRefusal {
    let mut refusals = check(declaration).expect_err("the declaration is refused");
    assert_eq!(refusals.len(), 1, "{declaration}: {refusals:?}");
    refusals.remove(0)
}

fn malformed(refusal: &InductionRefusal) {
    assert_eq!(refusal.code(), Code::InvalidModelBinding);
    assert_eq!(refusal.cause(), "malformed-declaration");
}

#[trace("FR-1064-AC-3", "TC-3304")]
#[test]
fn a_well_formed_induction_is_admitted() {
    let graph = check(COMPLETE).expect("the declaration is admitted");
    let [induction] = graph.inductions() else {
        panic!("one checked induction");
    };
    assert_eq!(induction.name(), "I");
    assert_eq!(
        induction.property(),
        &graph.function_identity("Holds").unwrap()
    );
    assert_eq!(
        induction.base(),
        &graph.function_identity("IsBase").unwrap()
    );
    assert_eq!(
        induction.step(),
        &graph.function_identity("Extends").unwrap()
    );
    assert_eq!(
        induction.order(),
        &graph.function_identity("Measure").unwrap()
    );
}

#[trace("FR-1064-AC-4", "TC-3304")]
#[test]
fn a_missing_base_step_or_order_is_refused() {
    for (source, word) in [
        (
            "induction I of Holds { step Extends; order Measure; }",
            "base",
        ),
        (
            "induction I of Holds { base IsBase; order Measure; }",
            "step",
        ),
        (
            "induction I of Holds { base IsBase; step Extends; }",
            "order",
        ),
    ] {
        let refused = refusal(source);
        malformed(&refused);
        let InductionRefusal::MissingMember { kind, .. } = refused else {
            panic!("{source}: {refused:?}");
        };
        assert_eq!(kind.word(), word, "{source}");
    }
}

#[trace("FR-1064-AC-5", "TC-3304")]
#[test]
fn a_repeated_member_is_refused() {
    let source = "induction I of Holds { base IsBase; base IsBase; step Extends; order Measure; }";
    let refused = refusal(source);
    malformed(&refused);
    let InductionRefusal::DuplicateMember { kind, second, .. } = refused else {
        panic!("duplicate member refusal: {refused:?}");
    };
    assert_eq!(kind.word(), "base");
    let body = raw_source(&format!("{DEFINITIONS}{source}"));
    assert_eq!(&body[second.start..second.end], "base IsBase;");
}

#[trace("FR-1064-AC-9", "TC-3304")]
#[test]
fn a_repeated_induction_name_is_refused_at_the_second_name() {
    let source = "induction I of Holds { base IsBase; step Extends; order Measure; }\ninduction I of Holds { base IsBase; step Extends; order Measure; }";
    let refused = refusal(source);
    assert_eq!(refused.code(), Code::ConflictingDeclaration);
    assert_eq!(refused.cause(), "duplicate-declaration");
    let InductionRefusal::DuplicateName { name, second, .. } = refused else {
        panic!("duplicate induction name refusal: {refused:?}");
    };
    assert_eq!(name, "I");
    let body = raw_source(&format!("{DEFINITIONS}{source}"));
    assert_eq!(&body[second.start..second.end], "I");
}

#[trace("FR-1064-AC-6", "TC-3304")]
#[test]
fn an_unresolved_or_non_predicate_name_is_refused() {
    let refused = refusal("induction I of Holds { base Unknown; step Extends; order Measure; }");
    assert_eq!(refused.code(), Code::MissingDeclaration);
    assert_eq!(refused.cause(), "missing-name");
    let refused = refusal("induction I of Holds { base Measure; step Extends; order Measure; }");
    malformed(&refused);
    assert!(matches!(
        refused,
        InductionRefusal::NotPredicate {
            what: InductionName::Base,
            ..
        }
    ));
}

#[trace("FR-1064-AC-7", "TC-3304")]
#[test]
fn an_order_that_is_not_an_integer_is_refused() {
    let refused = refusal("induction I of Holds { base IsBase; step Extends; order IsBase; }");
    malformed(&refused);
    assert!(matches!(
        refused,
        InductionRefusal::OrderNotWellFounded { .. }
    ));
}

#[trace("FR-1064-AC-8", "TC-3304")]
#[test]
fn a_member_with_the_wrong_parameters_is_refused() {
    let refused = refusal("induction I of Holds { base IsBase; step IsBase; order Measure; }");
    malformed(&refused);
    assert!(matches!(
        refused,
        InductionRefusal::Shape {
            what: InductionName::Step,
            ..
        }
    ));

    let source = "induction I of Holds { base IsBase; step WrongType; order Measure; }";
    let body = format!(
        "{DEFINITIONS}predicate WrongType(a: Text[0, 8; nfc], b: Integer): Boolean {{ true }}\n{source}"
    );
    let text = raw_source(&body);
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let declarations = admit_and_assemble_with_body(&document, &body).expect("unit assembles");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("wrong parameter type is refused");
    let CheckCause::Abstraction(cause) = refusals[0].cause.as_ref() else {
        panic!("not an abstraction refusal: {:?}", refusals[0]);
    };
    let AbstractionRefusal::Induction(induction) = cause.as_ref() else {
        panic!("not an induction refusal: {:?}", refusals[0]);
    };
    let InductionRefusal::Shape { what, span, .. } = induction.as_ref() else {
        panic!("wrong parameter type refusal: {refusals:?}");
    };
    assert_eq!(*what, InductionName::Step);
    assert_eq!(&text[span.start..span.end], "WrongType");
}

#[trace("FR-1064-AC-6", "TC-3304")]
#[test]
fn an_induction_refusal_uses_the_source_unit_that_owns_the_declaration() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let primary = format!("profile Complete = \"filament.value.complete/v1\";\n{DEFINITIONS}");
    let secondary = "profile Complete = \"filament.value.complete/v1\";\ninduction I of Holds { base Unknown; step Extends; order Measure; }";
    let declarations = crate::model_operations::assemble_units(
        &[("primary", &primary), ("secondary", secondary)],
        &[&document],
    );
    let location = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
            name: "induction I".to_owned(),
        },
    );
    let region = declarations
        .region(&location)
        .expect("the induction name has a source region");
    assert_eq!(region.source().identity(), "secondary");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the missing member name is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(refusal.location, location);
}

#[trace("FR-1064-AC-3", "TC-3304")]
#[test]
fn an_induction_resolves_its_names_across_package_units() {
    let document = config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    );
    let primary = format!("profile Complete = \"filament.value.complete/v1\";\n{DEFINITIONS}");
    let secondary = format!("profile Complete = \"filament.value.complete/v1\";\n{COMPLETE}");
    let declarations = crate::model_operations::assemble_units(
        &[("primary", &primary), ("secondary", &secondary)],
        &[&document],
    );
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the induction resolves against declarations across the package");
    let [induction] = graph.inductions() else {
        panic!("one checked induction");
    };
    assert_eq!(
        induction.property(),
        &graph.function_identity("Holds").unwrap()
    );
    assert_eq!(
        induction.base(),
        &graph.function_identity("IsBase").unwrap()
    );
    assert_eq!(
        induction.step(),
        &graph.function_identity("Extends").unwrap()
    );
    assert_eq!(
        induction.order(),
        &graph.function_identity("Measure").unwrap()
    );
}
