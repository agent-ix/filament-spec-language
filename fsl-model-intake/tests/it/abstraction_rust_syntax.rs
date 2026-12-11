// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-304-AC-6 (TC-801): Rust spellings in abstraction bindings use Rust
//! 2021 identifier, path, field and receiver syntax.

use crate::reward_evaluator;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::{Code, SourceIdentity};
use fsl_model_intake::package_input_from_sources;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    AbstractionRefusal, AuthoredBinding, CheckCause, ObjectBinding, PackageDeclarations, RustPath,
    SemanticCheckRefusal,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;
use ix_trace_rs::trace;

const SHOP: &str = r#"language "ix:native" edition "1-draft";
domain "example/shop";
object Order identity (id) {
  id: Int[0, 999];
  operation pay(): Boolean modifies self.id {
    pre CanPay { self.id > 0 };
    post Paid { self.id = pre(self.id) - 1 };
  }
}
"#;

fn declarations(unit_text: &str) -> PackageDeclarations {
    let model = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("test", "abstraction-rust-model"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("model source metadata is admitted");
    let packages = package_input_from_sources([("example/shop", &model)])
        .expect("the model compiles to a package");

    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        SourceIdentity::new("test", "abstraction-rust-unit"),
        "unit.native",
        unit_text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the selected model is admitted");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "abstraction-rust-syntax-tests".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("S3 declarations are assembled")
}

fn checked_graph(unit_text: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let mut declarations = declarations(unit_text);
    declarations
        .link_dispatch(ModelNormalizationLimits::default())
        .expect("dispatch links");
    declarations.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &reward_evaluator::ZeroRewardEvaluator,
    )
}

fn unit(binding: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile P = \"filament.model.complete/v1\";\n\
         model M = \"example/shop\";\n\
         abstraction Link using P {{ {binding} }}\n"
    )
}

fn assert_rust_spelling_refusal(unit_text: &str, segment: &str, quoted: &str) {
    let refusals = checked_graph(unit_text).expect_err("malformed Rust spelling is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one malformed Rust spelling refusal: {refusals:#?}");
    };
    assert_eq!(refusal.cause.code(), Code::InvalidModelBinding);
    assert_eq!(
        refusal.cause.catalog_code().unwrap().cause(),
        "malformed-declaration"
    );
    let CheckCause::Abstraction(cause) = refusal.cause.as_ref() else {
        panic!("abstraction refusal: {refusal:#?}");
    };
    let AbstractionRefusal::InvalidRustSpelling {
        segment: found,
        span,
        ..
    } = cause.as_ref()
    else {
        panic!("invalid Rust spelling: {cause:#?}");
    };
    assert_eq!(found, segment);
    let span = span.expect("source-authored spellings retain their exact locus");
    let start = unit_text.find(quoted).expect("the authored spelling") + 1;
    assert_eq!(span.start, start);
    assert_eq!(span.end, start + segment.len());
}

#[trace("FR-304-AC-6", "TC-801")]
#[test]
fn abstraction_rust_path_field_and_receiver_spellings_follow_rust_syntax() {
    for (binding, segment, quoted) in [
        (r#"type M::Order to "type";"#, "type", "\"type\""),
        (r#"type M::Order to "9lives";"#, "9lives", "\"9lives\""),
        (
            r#"type M::Order to "config_store::Order" { id to "01"; };"#,
            "01",
            "\"01\"",
        ),
        (
            r#"operation M::Order::pay to "config_store::pay" receiver "0" ();"#,
            "0",
            "\"0\"",
        ),
    ] {
        let unit_text = unit(binding);
        assert_rust_spelling_refusal(&unit_text, segment, quoted);
    }

    for binding in [
        r#"type M::Order to "r#type::config_store" { id to "0"; };"#,
        r#"operation M::Order::pay to "config_store::pay" receiver "self" ();"#,
        r#"operation M::Order::pay to "config_store::pay" receiver "store" ();"#,
    ] {
        let unit_text = unit(binding);
        checked_graph(&unit_text).expect("valid Rust spelling is admitted");
    }
}

#[trace("FR-304-AC-6", "TC-801")]
#[test]
fn public_abstraction_check_refuses_synthetic_bad_spellings_without_a_fake_span() {
    let graph = checked_graph(&unit(r#"type M::Order to "Order";"#))
        .expect("the graph with a valid source abstraction checks");
    let binding = AuthoredBinding::Object {
        key: filament_checked::key::DeclarationKey {
            package: "example/shop".to_owned(),
            node: "Order".to_owned(),
        },
        value: ObjectBinding {
            rust_type: RustPath::new("9lives"),
            fields: std::collections::BTreeMap::new(),
        },
    };
    let refusals = graph
        .check_abstraction(&[binding])
        .expect_err("publicly supplied malformed spelling is refused");
    let [AbstractionRefusal::InvalidRustSpelling {
        segment,
        span: None,
        ..
    }] = refusals.as_slice()
    else {
        panic!("invalid public spelling without an authored span: {refusals:#?}");
    };
    assert_eq!(segment, "9lives");
}
