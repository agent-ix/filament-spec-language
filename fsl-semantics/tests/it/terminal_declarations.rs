// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124 (TC-519 step 1): the S3 check of a `terminal` declaration over
//! TC-458's `ConfigVersion` fixture package (`crate::model_operations`),
//! whose one population ranges over `ConfigVersion`, so the predicate's
//! `self` is a `ConfigVersion`.

use filament_checked::model::terminal::TerminalDeclaration;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::Span;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{AssemblyCause, AssemblyError, SemanticCheckRefusal};
use ix_trace_rs::trace;
use serde_json::json;

use crate::model_operations::{
    admit_and_assemble_with_body, attempt_update_modifies_version_number, config_unit_with_body,
    config_version_document,
};

const NONE: &str = "function noop using v(): Boolean pure { true }\n";
const WHEN: &str = "terminal Done using v on Config when { self.versionNumber = 1000 };\n";
const ANY: &str = "terminal Halt using v on Config any;\n";

fn document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

fn checked(body: &str) -> SourceCheckedGraph {
    let declarations = admit_and_assemble_with_body(&document(), body)
        .unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"));
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}"))
}

fn declaration(graph: &SourceCheckedGraph) -> &TerminalDeclaration {
    graph
        .terminal("Config")
        .expect("the selected model has a terminal declaration")
        .declaration()
}

/// A model with no `terminal` declaration checks to `None`, `terminal when`
/// to `When` with a Boolean body over `self`, and `terminal any` to `Any`.
/// Verifies the three checked values of FR-124-AC-1.
#[trace("TC-519")]
#[test]
fn a_model_checks_to_none_when_or_any() {
    let none = checked(NONE);
    let when = checked(WHEN);
    let any = checked(ANY);
    assert!(matches!(declaration(&none), TerminalDeclaration::None));
    assert_eq!(none.terminal("Config").and_then(|t| t.name()), None);
    let TerminalDeclaration::When(predicate) = declaration(&when) else {
        panic!("when: {:?}", declaration(&when));
    };
    assert_eq!(
        predicate.body().value_type(),
        &filament_exact::ValueType::Boolean
    );
    assert_eq!(
        predicate
            .parameters()
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["self"]
    );
    assert_eq!(when.terminal("Config").and_then(|t| t.name()), Some("Done"));
    assert!(matches!(declaration(&any), TerminalDeclaration::Any));
    assert_eq!(any.terminal("Config").and_then(|t| t.name()), Some("Halt"));
    assert!(none.terminal("Absent").is_none());
}

fn span_of(text: &str, needle: &str) -> Span {
    let start = text.find(needle).expect("the needle is in the unit");
    Span {
        start,
        end: start + needle.len(),
    }
}

/// A second `terminal` declaration for one model alias refuses
/// `ambiguous_declaration`/`ambiguous-name` at itself, naming both.
#[trace("TC-519")]
#[test]
fn a_second_declaration_for_one_model_refuses_naming_both() {
    let body = format!("{ANY}{WHEN}");
    let refusal = admit_and_assemble_with_body(&document(), &body)
        .expect_err("two declarations for one alias");
    let (text, _) = config_unit_with_body(&document(), &body);
    let (first, second) = (
        span_of(&text, ANY.trim_end()),
        span_of(&text, WHEN.trim_end()),
    );
    assert_eq!(
        refusal.errors(),
        [AssemblyError {
            cause: AssemblyCause::AmbiguousTerminal {
                model: "Config".into(),
                spans: vec![first, second],
            },
            span: second,
        }]
    );
    let cause = refusal.errors()[0].cause.clone();
    assert_eq!(cause.code(), Code::AmbiguousDeclaration);
    assert_eq!(cause.catalog_code().cause(), "ambiguous-name");
}

/// The code and cause of each refusal, and the checker's own refusals.
fn refusals_of(declarations: &str) -> Vec<SemanticCheckRefusal> {
    let declarations =
        admit_and_assemble_with_body(&document(), declarations).expect("the unit assembles");
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the unit refuses")
}

fn code_and_cause(refusals: &[SemanticCheckRefusal]) -> Vec<(Code, Option<&'static str>)> {
    refusals
        .iter()
        .map(|refusal| (refusal.cause.code(), refusal.cause.cause()))
        .collect()
}

/// A `terminal when` predicate that reads `pre(self.v)` refuses
/// as an invariant does, and the refusal resolves to the read in the unit.
#[trace("TC-519")]
#[test]
fn a_predicate_reading_a_pre_state_refuses_as_an_invariant_does() {
    let terminal = "terminal Done using v on Config when { pre(self.versionNumber) = 1000 };\n";
    let invariant = "invariant Same using v on Config::ConfigVersion at current { \
         pre(self.versionNumber) = 1000 }\n";
    let in_terminal = refusals_of(terminal);
    assert_eq!(
        code_and_cause(&in_terminal),
        [(Code::WrongSnapshot, Some("forbidden-pre-read"))]
    );
    assert_eq!(
        code_and_cause(&refusals_of(invariant)),
        code_and_cause(&in_terminal)
    );

    let declarations =
        admit_and_assemble_with_body(&document(), terminal).expect("the unit assembles");
    let regions = declarations.regions();
    let (text, _) = config_unit_with_body(&document(), terminal);
    let region = regions
        .refusal_region(&in_terminal[0])
        .expect("the refusal names a region of the unit");
    let read = span_of(&text, "pre(self.versionNumber)");
    assert_eq!(
        (region.start(), region.end()),
        (read.start as u64, read.end as u64)
    );
}

/// Only a predicate reading `self` needs exactly one covered object type.
#[trace("TC-519", "FR-124-AC-7")]
#[test]
fn terminal_self_requires_one_covered_type_and_refuses_at_self() {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document()).expect("JSON");
    envelope["populations"] = json!([]);
    let none = serde_json::to_vec(&envelope).expect("JSON");
    let several = crate::model_operations::with_unrelated_population(document());
    for (document, code, tag) in [
        (none, Code::MissingDeclaration, "missing-name"),
        (several, Code::MissingDeclaration, "missing-name"),
    ] {
        let refusal =
            admit_and_assemble_with_body(&document, WHEN).expect_err("no single state object type");
        let (text, _) = config_unit_with_body(&document, WHEN);
        assert_eq!(refusal.errors().len(), 1, "{tag}");
        assert_eq!(refusal.errors()[0].cause.code(), code);
        assert_eq!(refusal.errors()[0].cause.catalog_code().cause(), tag);
        assert_eq!(refusal.errors()[0].span, span_of(&text, "self"));
        let constant = "terminal Done using v on Config when { true };";
        let graph = admit_and_assemble_with_body(&document, constant)
            .expect("self-free predicate assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::reward_evaluator::ZeroRewardEvaluator,
            )
            .expect("self-free predicate checks");
        let TerminalDeclaration::When(predicate) = declaration(&graph) else {
            panic!("when predicate")
        };
        assert!(predicate.parameters().is_empty());
    }
}

#[trace("TC-519", "FR-124-AC-9")]
#[test]
fn terminal_self_refuses_two_covering_populations_but_quantification_checks() {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document()).expect("JSON");
    let mut archive = envelope["populations"][0].clone();
    let identity = "ix://example/config-version/archive";
    archive["identity"] = json!(identity);
    archive["displayName"] = json!(identity);
    archive["origin"]["generated"]["generatorIdentity"] = json!(identity);
    archive["origin"]["generated"]["inputIdentities"] = json!([identity]);
    envelope["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    let document = serde_json::to_vec(&envelope).expect("JSON");
    let refusal = admit_and_assemble_with_body(&document, WHEN).expect_err("two populations");
    let [error] = refusal.errors() else {
        panic!("one ambiguity: {refusal:?}")
    };
    assert_eq!(error.cause.code(), Code::AmbiguousDeclaration);
    assert_eq!(error.cause.catalog_code().cause(), "ambiguous-name");
    let AssemblyCause::AmbiguousPopulation { populations, .. } = &error.cause else {
        panic!("population ambiguity")
    };
    assert_eq!(
        populations
            .iter()
            .map(|key| key.node.rsplit('/').next().expect("population name"))
            .collect::<Vec<_>>(),
        ["archive", "config_history"]
    );
    let (text, _) = config_unit_with_body(&document, WHEN);
    assert_eq!(error.span, span_of(&text, "self"));
    check_population_terminal(&document);
    let several = crate::model_operations::with_unrelated_population(document);
    let refusal = admit_and_assemble_with_body(&several, WHEN).expect_err("several types");
    assert_eq!(refusal.errors()[0].cause.code(), Code::MissingDeclaration);
    check_population_terminal(&several);
}

fn check_population_terminal(document: &[u8]) {
    let body = "terminal Done using v on Config when { forall(c in Config::config_history : c.versionNumber = 1000) };";
    let graph = admit_and_assemble_with_body(document, body)
        .expect("population terminal assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("population terminal checks");
    let TerminalDeclaration::When(predicate) = declaration(&graph) else {
        panic!("when predicate")
    };
    assert!(predicate.parameters().is_empty());
    assert_eq!(
        predicate.body().value_type(),
        &filament_exact::ValueType::Boolean
    );
}

#[trace("TC-1076", "FR-391-AC-9", "TC-519", "FR-124-AC-6")]
#[test]
fn terminal_population_quantifier_checks_with_several_covered_types() {
    check_population_terminal(&crate::model_operations::with_unrelated_population(
        document(),
    ));
}

#[trace("TC-519", "FR-124-AC-7")]
#[test]
fn terminal_self_refuses_several_member_types_in_one_population() {
    let document = crate::model_operations::tc465_document_with_tag_type_sharing_a_field_name();
    let refusal = admit_and_assemble_with_body(&document, WHEN)
        .expect_err("one population covers ConfigVersion and Tag");
    let [error] = refusal.errors() else {
        panic!("one missing self binding: {refusal:?}");
    };
    assert_eq!(error.cause.code(), Code::MissingDeclaration);
    assert_eq!(error.cause.catalog_code().cause(), "missing-name");
    let (text, _) = config_unit_with_body(&document, WHEN);
    assert_eq!(error.span, span_of(&text, "self"));
}

/// STD-492: `terminal any` on a model that declares no object type names no
/// model node for S4 to write, so S3 refuses it `unsupported_construct`/
/// `declaration-form` at the declaration, never a fault from S4.
#[test]
fn terminal_any_on_a_model_with_no_object_type_is_refused_at_the_declaration() {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document()).expect("JSON");
    envelope["populations"] = json!([]);
    envelope["types"]
        .as_array_mut()
        .expect("types")
        .retain(|node| node["kind"]["name"] != "object_type");
    envelope["constructs"]
        .as_array_mut()
        .expect("constructs")
        .retain(|construct| {
            construct["kind"]["name"] != "object_type" && construct["kind"]["name"] != "population"
        });
    let bare = serde_json::to_vec(&envelope).expect("JSON");
    let declarations = admit_and_assemble_with_body(&bare, ANY).expect("the unit assembles");
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("a terminal declaration with no model node is refused");
    assert_eq!(
        code_and_cause(&refusals),
        [(Code::UnsupportedConstruct, Some("declaration-form"))]
    );
    let (text, _) = config_unit_with_body(&bare, ANY);
    let region = regions
        .refusal_region(&refusals[0])
        .expect("the refusal names a region");
    let declaration = span_of(&text, ANY.trim_end());
    assert_eq!(
        (region.start(), region.end()),
        (declaration.start as u64, declaration.end as u64)
    );
}
