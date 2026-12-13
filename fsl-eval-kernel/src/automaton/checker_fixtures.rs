// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-built temporal inputs for the kernel's private oracle tests.

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::{CheckedTemporalClause, TimeSourceKind};
use filament_exact::{NodeKey, PathSegment};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::{SourceIdentity, Span};
use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::check::{check_clauses, ModelTimeSource, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_unit;

const PACKAGE: &str = "example/shop";
const OBJECT: &str = "ix://example/shop/Charge";

fn fixture_key() -> NodeKey {
    NodeKey::new("fixture", vec![PathSegment::Text("time".to_owned())], 0)
        .expect("the fixture key is valid")
}

/// Build all source bodies in one parser and checker invocation.
pub(crate) fn checked_bodies(
    bodies: &[String],
) -> Vec<Result<CheckedTemporalClause, StageFailure<SemanticCheckRefusal>>> {
    let mut source = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile t = \"filament.temporal.timed/v1\";\n\
         model M = \"example/shop\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n",
    );
    for (index, body) in bodies.iter().enumerate() {
        source.push_str(&format!(
            "temporal C{index} using t over (c: M::Charge) clock \"model-time\" on origin {{ {body} }}\n"
        ));
    }

    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser,
        SourceIdentity::new("kernel-test", "temporal-oracle"),
        "temporal-oracle.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1_000_000)
            .with_nodes(500_000),
    )
    .expect("the test unit parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("the test unit builds");
    let document = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/corpus/models/shop.semantic-ir.json"
    ));
    let packages = fsl_model_intake::package_input([document.as_slice()])
        .expect("the in-repository model fixture admits");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the model selection admits");
    let mut package = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "kernel-temporal-oracle".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the source unit assembles");
    package.time_sources = vec![ModelTimeSource {
        model: "M".to_owned(),
        span: Span { start: 0, end: 1 },
        declared_in: None,
        model_node: fsl_semantics::model::key::object_type_node_key(&DeclarationKey {
            package: PACKAGE.to_owned(),
            node: OBJECT.to_owned(),
        })
        .expect("the object type has a key"),
        tick_operation_key: None,
        source: TimeSourceKind::Dense,
        unit: "ms".to_owned(),
        unit_node: fixture_key(),
        time_dimension: fixture_key(),
        nominal_nodes: Vec::new(),
        tick_operation_span: None,
        tick_operation_anchor: None,
    }];

    let checked = check_clauses(&package);
    assert_eq!(
        checked.len(),
        bodies.len(),
        "one checker result per source body"
    );
    checked
        .into_iter()
        .map(|result| result.map(|(clause, _facts)| clause))
        .collect()
}
