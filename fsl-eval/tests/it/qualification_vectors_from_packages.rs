// SPDX-License-Identifier: AGPL-3.0-or-later
//! Published package-selection vectors whose unit graph spans domain packages.

use filament_exact::{Integer, Meter, Outcome, Quantity as ExactQuantity, Rational, Value};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_specification::{QualificationVector, TestCase, QUALIFICATION_VECTORS};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_eval::value::S6aRewardEvaluator;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    admit_integer_division, AssemblyCause, AssemblyRefusal, PackageDeclarations, TopologyFault,
    TopologyRetained,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, ModelPackageDocument, ModelPackageInput};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::DefinitionRole;
use ix_trace_rs::trace;

const P_WITH_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/p\";\n dimension L;\n unit m : L = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const P_WITHOUT_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/p\";\n dimension L;\n\
    object Anchor { operation anchor(): Boolean; }\n";
const P_WITH_TIME_UNITS: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/p\";\n dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const P_WITH_RATE_AND_LENGTH: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/p\";\n dimension Rate;\n\
    unit us : Rate = rational(1, 1);\n\
    dimension Length;\n\
    object Anchor { operation anchor(): Boolean; }\n";
const P_WITH_TIME_AND_LENGTH_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/p\";\n dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    dimension Length;\n unit m : Length = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const Q_WITH_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/q\";\n dimension T;\n unit s : T = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const Q_WITHOUT_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/q\";\n dimension T;\n\
    object Anchor { operation anchor(): Boolean; }\n";
const G_WITHOUT_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/g\";\n dimension Time;\n\
    object Anchor { operation anchor(): Boolean; }\n";
const G_WITH_MILLISECOND_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/g\";\n dimension Time;\n\
    unit ms : Time = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const Q_WITH_TIME_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/q\";\n dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";
const Q_WITH_TIME_AND_LENGTH_ROOT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"acme/q\";\n dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    dimension Length;\n unit m : Length = rational(1, 1);\n\
    object Anchor { operation anchor(): Boolean; }\n";

fn package_input_from(sources: &[&str]) -> ModelPackageInput {
    let mut documents: Vec<&[u8]> = sources.iter().map(|source| source.as_bytes()).collect();
    if !sources
        .iter()
        .any(|source| source.contains("domain \"acme/q\""))
    {
        documents.push(Q_WITHOUT_ROOT.as_bytes());
    }
    if !sources
        .iter()
        .any(|source| source.contains("domain \"acme/g\""))
    {
        documents.push(G_WITHOUT_ROOT.as_bytes());
    }
    fsl_model_intake::package_input(documents)
        .expect("authored domain packages compile into intake documents")
}

fn replace_package_document(
    packages: &mut ModelPackageInput,
    owner: &str,
    replacement: serde_json::Value,
) {
    let replacement_bytes = serde_json::to_vec(&replacement).expect("package JSON");
    let mut updated = ModelPackageInput::new();
    for (identity, document) in packages.iter() {
        let (tree, source_bytes) = if identity == owner {
            (
                replacement.clone(),
                u64::try_from(replacement_bytes.len()).expect("fixture size fits u64"),
            )
        } else {
            (
                document.tree().clone(),
                packages
                    .source_bytes(identity)
                    .expect("source size is retained"),
            )
        };
        updated
            .insert(
                identity.clone(),
                ModelPackageDocument::from_value(tree),
                source_bytes,
            )
            .expect("package identities remain unique");
    }
    *packages = updated;
}

/// Add a target edge to a package unit. The model-unit source adapter emits
/// roots only, while TC-187's imported multi-unit rows require this FCD wire
/// shape (`target` plus exact edge scale).
fn add_package_unit_edge(
    packages: &mut ModelPackageInput,
    owner: &str,
    name: &str,
    dimension: &str,
    target: &str,
    scale: &str,
) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["units"]
        .as_array_mut()
        .expect("unit rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/unit/{name}"),
            "name": name,
            "dimension": format!("ix://{owner}/dimension/{dimension}"),
            "target": format!("ix://{owner}/unit/{target}"),
            "scale": scale,
            "offset": "0",
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

fn add_package_unit_with_offset(
    packages: &mut ModelPackageInput,
    owner: &str,
    name: &str,
    dimension: &str,
    target: &str,
    scale: &str,
    offset: &str,
) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["units"]
        .as_array_mut()
        .expect("unit rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/unit/{name}"),
            "name": name,
            "dimension": format!("ix://{owner}/dimension/{dimension}"),
            "target": format!("ix://{owner}/unit/{target}"),
            "scale": scale,
            "offset": offset,
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

fn add_package_root_unit(
    packages: &mut ModelPackageInput,
    owner: &str,
    name: &str,
    dimension: &str,
) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["units"]
        .as_array_mut()
        .expect("unit rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/unit/{name}"),
            "name": name,
            "dimension": format!("ix://{owner}/dimension/{dimension}"),
            "scale": "1",
            "offset": "0",
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

/// Add one derived dimension directly to a package document. FSpec U11z1
/// needs an imported derived dimension; FR-710's model-unit parser emits base
/// dimensions only, so this uses the source-equivalent Semantic IR record.
fn add_derived_dimension(packages: &mut ModelPackageInput, owner: &str, name: &str, base: &str) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["dimensions"]
        .as_array_mut()
        .expect("dimension rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/dimension/{name}"),
            "name": name,
            "base": false,
            "terms": [{
                "dimension": base,
                "exponent": "2"
            }],
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

fn add_compound_dimension(
    packages: &mut ModelPackageInput,
    owner: &str,
    name: &str,
    terms: &[(&str, &str)],
) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["dimensions"]
        .as_array_mut()
        .expect("dimension rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/dimension/{name}"),
            "name": name,
            "base": false,
            "terms": terms.iter().map(|(dimension, exponent)| serde_json::json!({
                "dimension": dimension,
                "exponent": exponent,
            })).collect::<Vec<_>>(),
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

fn add_package_base_dimension(packages: &mut ModelPackageInput, owner: &str, name: &str) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    document["dimensions"]
        .as_array_mut()
        .expect("dimension rows")
        .push(serde_json::json!({
            "identity": format!("ix://{owner}/dimension/{name}"),
            "name": name,
            "base": true,
            "terms": [],
            "origin": origin,
        }));
    replace_package_document(packages, owner, document);
}

fn duplicate_package_dimension_identity(packages: &mut ModelPackageInput, owner: &str) {
    let mut document = packages
        .get(owner)
        .expect("the selected package exists")
        .tree()
        .clone();
    let first = document["dimensions"][0].clone();
    document["dimensions"]
        .as_array_mut()
        .expect("dimension rows")
        .push(first);
    replace_package_document(packages, owner, document);
}

fn vector(id: &str) -> &'static QualificationVector {
    QUALIFICATION_VECTORS
        .iter()
        .find(|vector| vector.test_case == TestCase::Tc187 && vector.id == id)
        .expect("published TC-187 vector identity")
}

fn division_vector(id: &str) -> &'static QualificationVector {
    QUALIFICATION_VECTORS
        .iter()
        .find(|vector| vector.test_case == TestCase::Tc192 && vector.id == id)
        .expect("published TC-192 vector identity")
}

fn vector_contains(id: &str, authored_phrase: &str) {
    assert!(
        vector(id).expected.contains(authored_phrase),
        "TC-187 {id} expected outcome {:?} does not include {authored_phrase:?}",
        vector(id).expected
    );
}

fn division_vector_contains(id: &str, authored_phrase: &str) {
    assert!(
        division_vector(id).expected.contains(authored_phrase),
        "TC-192 {id} expected outcome {:?} does not include {authored_phrase:?}",
        division_vector(id).expected
    );
}

fn division_vector_input_contains(id: &str, authored_phrase: &str) {
    assert!(
        division_vector(id).inputs.contains(authored_phrase),
        "TC-192 {id} inputs {:?} do not include {authored_phrase:?}",
        division_vector(id).inputs
    );
}

/// FR-670-AC-2/3 and TC-192 DIV-03/DIV-09: package closure mutation must
/// reject an incompatible `mod` law, missing or duplicated `div`/`rem` law,
/// and a definition that is not an integer-division law.
#[trace("FR-670-AC-2", "FR-670-AC-3", "FSpec-TC-192")]
#[test]
fn integer_division_wire_closure_rows_match_div03_and_div09() {
    use DefinitionRole::{
        IntegerDivisionEuclidean as Euclidean, IntegerDivisionFloor as Floor,
        IntegerDivisionTruncating as Truncating,
    };

    division_vector_input_contains("DIV-03", "truncating or floor");
    division_vector_contains("DIV-03", "incompatible-definition");
    division_vector_contains("DIV-09", "invalid_package");
    division_vector_input_contains("DIV-09", "Omit the division definition");
    division_vector_input_contains("DIV-09", "select two laws");
    division_vector_input_contains("DIV-09", "another definition identity");
    for modulo in [Floor, Truncating] {
        let mismatch = admit_integer_division(&[Euclidean.reference()], Some(&modulo.reference()))
            .expect_err("DIV-03: modulo law must match the div/rem closure");
        assert_eq!(mismatch.code.as_str(), "invalid_package", "DIV-03");
        assert_eq!(mismatch.cause.as_str(), "incompatible-definition", "DIV-03");
    }

    let missing = admit_integer_division(&[], None).expect_err("DIV-09: empty closure has no law");
    assert_eq!(missing.code.as_str(), "invalid_package", "DIV-09");
    assert_eq!(missing.cause.as_str(), "missing-member", "DIV-09");

    let conflict = admit_integer_division(&[Euclidean.reference(), Truncating.reference()], None)
        .expect_err("DIV-09: multiple retained laws conflict");
    assert_eq!(conflict.code.as_str(), "invalid_package", "DIV-09");
    assert_eq!(conflict.cause.as_str(), "conflicting-definition", "DIV-09");

    let wrong_role = admit_integer_division(&[DefinitionRole::Root.reference()], None)
        .expect_err("DIV-09: a root definition is not an integer-division law");
    assert_eq!(wrong_role.code.as_str(), "invalid_package", "DIV-09");
    assert_eq!(
        wrong_role.cause.as_str(),
        "incompatible-definition",
        "DIV-09"
    );
}

/// TC-192 DIV-07/14 are backend negotiation vectors; their executable
/// behavior is covered by the FR-495 tests in the analysis integration suite.
/// These assertions keep the qualification rows tied to the owning ACs and
/// their literal negotiated outcomes.
#[trace("FR-495-AC-5", "FR-495-AC-7", "FSpec-TC-192")]
#[test]
fn backend_division_rows_match_div07_and_div14() {
    division_vector_input_contains("DIV-07", "omit operand, intermediate and result bounds");
    division_vector_contains("DIV-07", "requires-bound");
    division_vector_contains("DIV-07", "evaluation is not invoked");

    division_vector_input_contains("DIV-14", "one mathematical-integer division obligation");
    division_vector_contains("DIV-14", "disposition is not itself a verdict");
    division_vector_contains("DIV-14", "holding obligation to the verdict `proved`");
    division_vector_contains("DIV-14", "violated obligation to `refuted`");
    division_vector_contains("DIV-14", "replayable counterexample");
    division_vector_contains("DIV-14", "never narrowed");
}

/// Runs a unit against the authored package inputs and returns its first
/// assembly refusal as the stable code/cause pair, or `None` when it checks.
fn refusal(packages: ModelPackageInput, unit_body: &str) -> Option<(String, String)> {
    let declarations = match assembled(packages, unit_body) {
        Ok(declarations) => declarations,
        Err(refusal) => {
            let error = refusal.errors().first().expect("one assembly error");
            return Some((
                error.cause.code().as_str().to_owned(),
                error.cause.catalog_code().cause().to_owned(),
            ));
        }
    };
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &S6aRewardEvaluator,
        )
        .err()
        .map(|errors| {
            let error = errors.first().expect("one check error");
            (
                error.cause.code().as_str().to_owned(),
                error.cause.cause().unwrap_or_default().to_owned(),
            )
        })
}

fn assembled(
    packages: ModelPackageInput,
    unit_body: &str,
) -> Result<PackageDeclarations, AssemblyRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let unit_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model P = \"acme/p\";\n\
         model Q = \"acme/q\";\n\
         model G = \"acme/g\";\n\
         {unit_body}"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("qualification", "package-vector"),
        "package-vector.native",
        unit_source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source intake");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("source forms");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("selected authored domain packages admit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qualification-package-vector".to_owned(),
        unit,
        models,
        Vec::new(),
    )
}

fn checked_package(packages: ModelPackageInput, unit_body: &str) -> CheckedPackage {
    let declarations = assembled(packages, unit_body).expect("the unit assembles");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &S6aRewardEvaluator,
            )
            .expect("the unit checks"),
    )
}

fn quantity_value(package: &CheckedPackage, name: &str, meter: &mut Meter) -> ExactQuantity {
    let evaluation = package
        .call(
            &QualifiedName::unqualified(name).expect("an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            meter,
        )
        .unwrap_or_else(|error| panic!("{name} runs: {error:?}"));
    match evaluation.outcome {
        filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(value))) => {
            value
        }
        other => panic!("{name} completes with a quantity, got {other:?}"),
    }
}

fn boolean_value(package: &CheckedPackage, name: &str, meter: &mut Meter) -> bool {
    let evaluation = package
        .call(
            &QualifiedName::unqualified(name).expect("an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            meter,
        )
        .unwrap_or_else(|error| panic!("{name} runs: {error:?}"));
    match evaluation.outcome {
        filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => value,
        other => panic!("{name} completes with a Boolean, got {other:?}"),
    }
}

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

/// FSpec FR-142-AC-11 and TC-187 U30: quantity literals are checked against
/// the exact unit node, while a bare unit name is not a value type.
#[trace("FSpec-FR-142-AC-11", "FSpec-TC-187")]
#[test]
fn source_quantity_literals_match_u30_and_do_not_charge_unit_edges() {
    vector_contains("U30", "missing-name");
    let package = package_input_from(&[P_WITHOUT_ROOT]);
    let body = "dimension Time;\n\
        unit s : Time = rational(1, 1);\n\
        unit ms : Time = rational(1, 1000) * s;\n\
        function f using v(d: Quantity<ms>): Quantity<ms> pure { d }\n\
        function invoke using v(): Quantity<ms> pure { f(3 ms) }\n";
    let checked = checked_package(package.clone(), body);
    let mut meter = Meter::new(super::quantity_literals::UNLIMITED);
    let value = quantity_value(&checked, "invoke", &mut meter);
    assert_eq!(value.magnitude(), &integer(3), "U30 literal is 3 ms");
    assert_eq!(
        value.unit(),
        match &checked
            .checked()
            .functions()
            .callable("invoke")
            .expect("invoke")
            .result()
        {
            filament_exact::ValueType::Quantity(unit) => unit,
            other => panic!("invoke returns a quantity: {other:?}"),
        },
        "U30 literal keeps the checked ms node"
    );
    assert_eq!(
        meter.consumed(filament_exact::LimitKind::UnitEdges),
        0,
        "U30 call"
    );

    for (source, cause) in [
        (
            "function f using v(d: ms): Boolean pure { true }\n",
            "missing-name",
        ),
        (
            "function f using v(d: Quantity<nothing>): Boolean pure { true }\n",
            "missing-name",
        ),
    ] {
        let found = refusal(
            package.clone(),
            &format!("dimension Time;\nunit ms : Time = rational(1, 1);\n{source}"),
        );
        assert_eq!(
            found,
            Some(("missing_declaration".to_owned(), cause.to_owned())),
            "U30 {source}"
        );
    }
    let (bare_source, bare_error) = unit_graph_error(
        package.clone(),
        "dimension Time;\nunit ms : Time = rational(1, 1);\n\
         function f using v(d: ms): Boolean pure { true }\n",
    );
    assert_eq!(
        bare_error.cause.code().as_str(),
        "missing_declaration",
        "U30 bare d: ms code"
    );
    assert_eq!(
        bare_error.cause.catalog_code().cause(),
        "missing-name",
        "U30 bare d: ms cause"
    );
    assert_eq!(
        &bare_source[bare_error.span.start..bare_error.span.end],
        "ms",
        "U30 bare d: ms refusal location"
    );
    assert_eq!(
        refusal(
            package.clone(),
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             function f using v(d: Quantity<ms>): Boolean pure { true }\n\
             function g using v(): Boolean pure { f(3 s) }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U30 s argument to Quantity<ms> is a type mismatch"
    );
}

/// FSpec TC-187 U32 refuses duplicate unit names at the `Quantity<ms>` use.
#[trace("FSpec-FR-142-AC-13", "FSpec-TC-187")]
#[test]
fn duplicate_unit_quantity_type_use_reports_u32_ambiguity() {
    vector_contains(
        "U32",
        "ambiguous_declaration`/`ambiguous-name` at `Quantity<ms>",
    );
    let source = "dimension Time;\n\
        unit ms : Time = rational(1, 1);\n\
        unit ms : Time = rational(1, 1);\n\
        function f using v(d: Quantity<ms>): Boolean pure { true }\n";
    let full_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model P = \"acme/p\";\n\
         model Q = \"acme/q\";\n\
         model G = \"acme/g\";\n\
         {source}"
    );
    let refusal = assembled(package_input_from(&[P_WITHOUT_ROOT]), source)
        .expect_err("two units named ms are refused");
    assert_eq!(refusal.errors().len(), 1, "U32 single ambiguity refusal");
    assert_eq!(
        refusal.errors()[0].cause.code().as_str(),
        "ambiguous_declaration",
        "U32 code"
    );
    assert_eq!(
        refusal.errors()[0].cause.catalog_code().cause(),
        "ambiguous-name",
        "U32 cause"
    );
    assert!(matches!(
        &refusal.errors()[0].cause,
        AssemblyCause::AmbiguousTypeName { name, candidates, native }
            if name == "ms" && candidates.len() == 2 && !*native
    ));
    assert_eq!(
        &full_source[refusal.errors()[0].span.start..refusal.errors()[0].span.end],
        "ms",
        "U32 refusal location"
    );
}

fn unit_graph_error(
    packages: ModelPackageInput,
    unit_body: &str,
) -> (String, fsl_semantics::check::AssemblyError) {
    let unit_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model P = \"acme/p\";\n\
         model Q = \"acme/q\";\n\
         model G = \"acme/g\";\n\
         {unit_body}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("qualification", "package-vector"),
        "package-vector.native",
        unit_source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("source intake");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("source forms");
    let models = admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("selected authored domain packages admit");
    let refusal = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "qualification-package-vector".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .expect_err("the unit graph row is refused during assembly");
    let error = refusal
        .into_errors()
        .into_iter()
        .next()
        .expect("one assembly error");
    (unit_source, error)
}

fn equivalence_retained(packages: ModelPackageInput, unit_body: &str) -> Vec<String> {
    let refusal = assembled(packages, unit_body).expect_err("equivalence leg refuses");
    let error = refusal.errors().first().expect("one equivalence error");
    let AssemblyCause::DimensionEquivalence { retained, .. } = &error.cause else {
        panic!(
            "expected a dimension-equivalence refusal, got {:?}",
            error.cause
        );
    };
    retained.iter().map(ToString::to_string).collect()
}

/// FR-091-AC-55 and FSpec FR-142-AC-18 / TC-187 U11r-U11u: imported unit
/// graphs provide the root, cycle, second-root, and invalid-scale outcomes.
#[trace("FR-091-AC-55", "FSpec-FR-142-AC-18", "FSpec-TC-187")]
#[test]
fn imported_unit_rows_match_the_published_u11r_through_u11u_outcomes() {
    vector_contains("U11r", "admitted");
    vector_contains("U11s", "definition-cycle");
    vector_contains("U11t", "conflicting-definition");
    vector_contains("U11u", "invalid-value");
    assert_eq!(
        refusal(
            package_input_from(&[P_WITH_ROOT]),
            "unit cm : P::L = rational(1, 100) * P::m;\n"
        ),
        None,
        "U11r: the local unit may target the imported root"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITH_ROOT]),
            "unit a : P::L = rational(1, 1) * b;\n\
             unit b : P::L = rational(1, 1) * a;\n"
        ),
        Some(("invalid_package".to_owned(), "definition-cycle".to_owned())),
        "U11s: the imported root does not hide a local cycle"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITH_ROOT]),
            "unit m2 : P::L = rational(1, 1);\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "conflicting-definition".to_owned()
        )),
        "U11t: a local root conflicts with the imported root"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITH_ROOT]),
            "unit z : P::L = rational(0, 1) * P::m;\n"
        ),
        Some(("invalid_package".to_owned(), "invalid-value".to_owned())),
        "U11u: zero scale is invalid even when the target is imported"
    );

    let (source, error) = unit_graph_error(
        package_input_from(&[P_WITH_ROOT]),
        "unit a : P::L = rational(1, 1) * b;\n\
         unit b : P::L = rational(1, 1) * a;\n",
    );
    assert_eq!(error.cause.code().as_str(), "invalid_package", "U11s");
    assert_eq!(
        error.cause.catalog_code().cause(),
        "definition-cycle",
        "U11s"
    );
    assert!(
        source[error.span.start..error.span.end].starts_with("model P"),
        "U11s package selection for retained node L: {:?}",
        &source[error.span.start..error.span.end]
    );
    let AssemblyCause::UnitGraphTopology { fault, retained } = error.cause else {
        panic!("U11s retains a unit graph cycle, got {:?}", error.cause);
    };
    assert_eq!(fault, TopologyFault::TargetCycle, "U11s");
    let edges = retained
        .iter()
        .filter_map(|item| match item {
            TopologyRetained::Edge { from, to } => Some((from.as_str(), to.as_str())),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(edges, [("a", "b"), ("b", "a")], "U11s retained edges");
    assert!(
        retained.iter().all(|item| !matches!(
            item,
            TopologyRetained::Unit { name, .. }
                if name.ends_with("::m") || name.ends_with("/unit/m")
        )),
        "U11s does not re-check imported m: {retained:?}"
    );

    let (_source, error) = unit_graph_error(
        package_input_from(&[P_WITH_ROOT]),
        "unit m2 : P::L = rational(1, 1);\n",
    );
    let AssemblyCause::UnitGraphTopology { fault, retained } = error.cause else {
        panic!("U11t retains two roots, got {:?}", error.cause);
    };
    assert_eq!(fault, TopologyFault::TwoRoots, "U11t");
    let roots = retained
        .iter()
        .filter_map(|item| match item {
            TopologyRetained::Unit { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert!(
        roots
            .iter()
            .any(|name| name.ends_with("::m") || name.ends_with("/unit/m")),
        "{roots:?}"
    );
    assert!(roots.iter().any(|name| name.ends_with("m2")), "{roots:?}");

    let (source, error) = unit_graph_error(
        package_input_from(&[P_WITH_ROOT]),
        "unit z : P::L = rational(0, 1) * P::m;\n",
    );
    assert_eq!(
        &source[error.span.start..error.span.end],
        "z",
        "U11u refusal location"
    );
    let AssemblyCause::UnitGraphTopology { fault, retained } = error.cause else {
        panic!("U11u retains its zero scale, got {:?}", error.cause);
    };
    assert_eq!(fault, TopologyFault::ZeroScale, "U11u");
    assert!(retained.iter().any(|item| matches!(
        item,
        TopologyRetained::Scale(scale) if scale == &filament_exact::Rational::from_integer(filament_exact::Integer::zero())
    )));
}

/// FSpec FR-142-AC-16/18, FSL FR-091-AC-55 / TC-187 U11y/z1/z2: imported
/// dimension turns are visited in their required order before local units.
#[trace(
    "FR-091-AC-55",
    "FSpec-FR-142-AC-16",
    "FSpec-FR-142-AC-18",
    "FSpec-TC-187"
)]
#[test]
fn imported_dimension_turns_match_u11y_and_u11z1_u11z2() {
    for id in ["U11y", "U11z1", "U11z2"] {
        vector_contains(id, "missing_declaration");
    }
    assert_eq!(
        refusal(
            package_input_from(&[P_WITHOUT_ROOT]),
            "dimension Area = P::L ^ 2;\nunit m2 : Area = rational(1, 1);\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U11y: the imported base dimension is visited before the derived dimension"
    );
    assert_eq!(
        refusal(
            {
                let mut packages = package_input_from(&[P_WITHOUT_ROOT]);
                add_derived_dimension(&mut packages, "acme/p", "Area", "ix://acme/p/dimension/L");
                packages
            },
            "unit m2 : P::Area = rational(1, 1);\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U11z1: the imported derived dimension reaches its missing base dimension"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITHOUT_ROOT, Q_WITH_ROOT]),
            "dimension X = P::L * Q::T;\n\
             unit x : X = rational(1, 1);\n\
             unit t : Q::T = rational(0, 1) * Q::s;\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U11z2: the P.L turn precedes the later zero-scale unit in Q"
    );

    for (id, packages, body, expected_unit) in [
        (
            "U11y",
            package_input_from(&[P_WITHOUT_ROOT]),
            "dimension Area = P::L ^ 2;\nunit m2 : Area = rational(1, 1);\n".to_owned(),
            "m2",
        ),
        (
            "U11z1",
            {
                let mut packages = package_input_from(&[P_WITHOUT_ROOT]);
                add_derived_dimension(&mut packages, "acme/p", "Area", "ix://acme/p/dimension/L");
                packages
            },
            "unit m2 : P::Area = rational(1, 1);\n".to_owned(),
            "m2",
        ),
        (
            "U11z2",
            package_input_from(&[P_WITHOUT_ROOT, Q_WITH_ROOT]),
            "dimension X = P::L * Q::T;\n\
             unit x : X = rational(1, 1);\n\
             unit t : Q::T = rational(0, 1) * Q::s;\n"
                .to_owned(),
            "x",
        ),
    ] {
        let (source, error) = unit_graph_error(packages, &body);
        assert_eq!(error.cause.code().as_str(), "missing_declaration", "{id}");
        assert_eq!(error.cause.catalog_code().cause(), "missing-name", "{id}");
        assert!(
            source[error.span.start..error.span.end].starts_with("model P"),
            "{id}: source selects the package whose retained graph names missing L, got {:?}",
            &source[error.span.start..error.span.end]
        );
        let AssemblyCause::UnanchoredBaseDimension { dimension, unit } = error.cause else {
            panic!(
                "{id}: expected unanchored base dimension, got {:?}",
                error.cause
            );
        };
        assert_eq!(dimension, "ix://acme/p/dimension/L", "{id} retained L");
        assert_eq!(unit, expected_unit, "{id} retained unit");
    }
}

/// FSpec FR-142-AC-19 and TC-187 U34: same-spelled local and package units
/// keep distinct identities, and imported base dimensions take their turn.
#[trace("FSpec-FR-142-AC-19", "FSpec-TC-187")]
#[test]
fn same_spelled_package_units_keep_their_identity_in_u34() {
    vector_contains("U34", "missing_declaration");
    let mut package = package_input_from(&[P_WITH_RATE_AND_LENGTH]);
    add_package_unit_edge(&mut package, "acme/p", "ms", "Rate", "us", "1000");
    assert_eq!(
        refusal(
            package.clone(),
            "dimension Time;\n\
             unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             function f using v(d: Quantity<ms>): Quantity<ms> pure { d }\n\
             function g using v(d: Quantity<P::ms>): Quantity<P::ms> pure { d }\n\
             unit tick : P::Rate = rational(1, 2) * P::us;\n"
        ),
        None,
        "U34: local ms, package ms, and the imported dimension remain distinguishable"
    );
    let checked = checked_package(
        {
            let mut selected = package_input_from(&[P_WITH_RATE_AND_LENGTH]);
            add_package_unit_edge(&mut selected, "acme/p", "ms", "Rate", "us", "1000");
            selected
        },
        "dimension Time; unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         function f using v(d: Quantity<ms>): Quantity<ms> pure { d }\n\
         function g using v(d: Quantity<P::ms>): Quantity<P::ms> pure { d }\n\
         unit tick : P::Rate = rational(1, 2) * P::us;\n",
    );
    let semantic = checked.checker_record().semantic_graph();
    let model_ms = semantic
        .nodes()
        .find(|node| {
            let key = node.key();
            key.package() == "acme/p"
                && key.path()
                    == [
                        filament_exact::PathSegment::Text("scalar_type".to_owned()),
                        filament_exact::PathSegment::Text("unit".to_owned()),
                        filament_exact::PathSegment::Text("ix://acme/p/unit/ms".to_owned()),
                    ]
                && node.semantic_form() == "unit"
        })
        .expect("U34 model unit node ms");
    let source_ms = semantic
        .nodes()
        .find(|node| {
            node.declaration()
                .is_some_and(|path| path.len() == 1 && path[0].as_str() == "ms")
                && node.semantic_form() == "unit"
        })
        .expect("U34 source unit node ms");
    assert_ne!(
        model_ms.key(),
        source_ms.key(),
        "U34 same spelling has distinct keys"
    );
    assert!(
        model_ms.declaration().is_none(),
        "U34 imported unit has no declaration"
    );
    assert_eq!(
        serde_json::to_value(model_ms.owner()).expect("model owner JSON"),
        serde_json::json!({
            "identity": "acme/p",
            "kind": "model",
            "node": "ix://acme/p/unit/ms"
        }),
        "U34 ModelOwner identifies the imported package node"
    );
    assert_eq!(
        refusal(
            package.clone(),
            "dimension Time;\nunit tick : Rate = rational(1, 2) * P::us;\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U34: an unqualified package dimension name is not in the local namespace"
    );
    assert_eq!(
        refusal(
            package.clone(),
            "dimension Area = P::Length ^ 2;\n\
             unit m2 : Area = rational(1, 1);\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U34: an imported unitless base dimension is rejected at its turn"
    );

    let (source, error) = unit_graph_error(
        package.clone(),
        "dimension Area = P::Length ^ 2;\nunit m2 : Area = rational(1, 1);\n",
    );
    assert_eq!(error.cause.code().as_str(), "missing_declaration", "U34");
    assert_eq!(error.cause.catalog_code().cause(), "missing-name", "U34");
    assert_eq!(
        &source[error.span.start..error.span.end],
        "model P = \"acme/p\";",
        "U34 source selects package whose retained graph names missing base"
    );
    let (unqualified_source, unqualified_error) =
        unit_graph_error(package, "unit tick : Rate = rational(1, 2) * P::us;\n");
    assert_eq!(
        unqualified_error.cause.code().as_str(),
        "missing_declaration",
        "U34 unqualified Rate code"
    );
    assert_eq!(
        unqualified_error.cause.catalog_code().cause(),
        "missing-name",
        "U34 unqualified Rate cause"
    );
    assert_eq!(
        &unqualified_source[unqualified_error.span.start..unqualified_error.span.end],
        "Rate",
        "U34 unqualified package dimension refusal location"
    );
}

/// FSpec FR-142-AC-20 and TC-187 U35: source and imported dimensions remain
/// distinct, while unknown aliases and names refuse at the unresolved name.
#[trace("FSpec-FR-142-AC-20", "FSpec-TC-187")]
#[test]
fn imported_dimensions_from_two_packages_match_u35() {
    vector_contains("U35", "ambiguous_declaration");
    vector_contains("U35", "conflicting-binding");
    let packages = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit tenth : P::Time = rational(1, 10) * P::s;\n\
             dimension Speed = P::Time ^ -1 * Q::Time;\n"
        ),
        None,
        "U35: source and imported dimension owners can compose"
    );
    assert_eq!(
        refusal(packages.clone(), "unit x : Time = rational(1, 1);\n"),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U35: bare Time has no local declaration"
    );
    assert_eq!(
        refusal(packages.clone(), "unit x : Z::Time = rational(1, 1);\n"),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U35: an undeclared model alias is refused"
    );
    assert_eq!(
        refusal(packages.clone(), "unit x : P::Speed = rational(1, 1);\n"),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U35: an absent imported dimension is refused"
    );
    assert_eq!(
        refusal(packages.clone(), "dimension Time;\ndimension Time;\n"),
        Some((
            "ambiguous_declaration".to_owned(),
            "ambiguous-name".to_owned()
        )),
        "U35: duplicate source dimensions make the bare name ambiguous"
    );

    let admitted = checked_package(
        package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]),
        "dimension Time; unit s : Time = rational(1, 1);\n\
         function local using v(d: Quantity<s>): Quantity<s> pure { d }\n\
         function p using v(d: Quantity<P::s>): Quantity<P::s> pure { d }\n\
         function q using v(d: Quantity<Q::s>): Quantity<Q::s> pure { d }\n",
    );
    let unit_of = |name: &str| match &admitted
        .checked()
        .functions()
        .callable(name)
        .expect("callable")
        .parameters()[0]
        .1
    {
        filament_exact::ValueType::Quantity(unit) => unit,
        other => panic!("{name} is quantity typed: {other:?}"),
    };
    assert_ne!(
        unit_of("local"),
        unit_of("p"),
        "U35 local and P dimensions differ"
    );
    assert_ne!(unit_of("p"), unit_of("q"), "U35 P and Q dimensions differ");

    for (body, expected_location, label) in [
        ("unit x : Time = rational(1, 1);\n", "Time", "bare Time"),
        (
            "unit x : Z::Time = rational(1, 1);\n",
            "Z::Time",
            "unknown alias Z::Time",
        ),
        (
            "unit x : P::Speed = rational(1, 1);\n",
            "P::Speed",
            "unknown P::Speed",
        ),
    ] {
        let (source, error) = unit_graph_error(packages.clone(), body);
        assert_eq!(
            error.cause.code().as_str(),
            "missing_declaration",
            "U35 {label}"
        );
        assert_eq!(
            error.cause.catalog_code().cause(),
            "missing-name",
            "U35 {label}"
        );
        assert_eq!(
            &source[error.span.start..error.span.end],
            expected_location,
            "U35 {label} refusal location"
        );
    }

    let mut conflicting = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
    duplicate_package_dimension_identity(&mut conflicting, "acme/p");
    let unit_source = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model P = \"acme/p\";\n";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("qualification", "u35-conflict"),
        "u35-conflict.native",
        unit_source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("U35 source intake");
    let unit = fsl_forms::build_unit(&parsed).expect("U35 source forms");
    let conflict = admit_unit(
        &unit.selections().models,
        &conflicting,
        ModelNormalizationLimits::default(),
    )
    .expect_err("U35 duplicated domain identity refuses at package intake");
    assert_eq!(conflict.alias, "P", "U35 conflicting model alias");
    assert_eq!(
        conflict.identity, "acme/p",
        "U35 conflicting package identity"
    );
    assert_eq!(
        conflict.cause.code().as_str(),
        "invalid_model_binding",
        "U35 conflict cause"
    );
    assert_eq!(
        conflict
            .cause
            .catalog_code()
            .expect("catalog cause")
            .cause(),
        "conflicting-binding",
        "U35 conflict cause detail"
    );
    let fsl_semantics::model::intake::UnitIntakeCause::Refused(refusals) = &conflict.cause else {
        panic!("U35 expects a refusal: {:?}", conflict.cause);
    };
    let first = refusals.iter().next().expect("one refusal");
    let fsl_semantics::model::normalize::ModelRefusalCause::ConflictingBinding { key, member } =
        &first.cause
    else {
        panic!("U35 expects a conflicting binding: {:?}", first.cause);
    };
    assert_eq!(
        member.as_ref().map(ToString::to_string).as_deref(),
        Some("Dimension.identity"),
        "U35 refuses at the later Dimension.identity"
    );
    assert_eq!(
        (key.package.as_str(), key.node.as_str()),
        ("acme/p", "ix://acme/p/dimension/Time"),
        "U35 names the repeated dimension identity"
    );
}

/// FSpec FR-142-AC-21 and TC-187 U36: dimensions belonging to different
/// packages do not become interchangeable merely because their names match.
#[trace("FSpec-FR-142-AC-21", "FSpec-TC-187")]
#[test]
fn values_from_distinct_package_dimensions_match_u36() {
    vector_contains("U36", "incompatible dimensions");
    let packages = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
    assert_eq!(
        refusal(
            packages.clone(),
            "function f using v(d: Quantity<P::s>): Boolean pure { true }\n\
             function g using v(): Boolean pure { f(3 Q::s) }\n"
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36: equal dimension names from distinct owners fail parameter typing"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "function f using v(): Quantity<P::s> pure { 3 P::s + 3 Q::s }\n"
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36: addition refuses quantities with incompatible dimensions"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "function f using v(): Boolean pure { 3 P::s < 3 Q::s }\n"
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36: comparison refuses quantities with incompatible dimensions"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "function f using v(): Quantity<Q::s> pure { convert<Quantity<Q::s>>(3 P::s) }\n"
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36: conversion refuses quantities with incompatible dimensions"
    );
    let admitted = checked_package(
        packages.clone(),
        "dimension Time; unit s : Time = rational(1, 1);\n\
         function f using v(d: Quantity<P::s>): Quantity<P::s> pure { d }\n\
         function g using v(): Quantity<P::s> pure { f(3 P::s) }\n\
         function local using v(d: Quantity<s>): Quantity<s> pure { d }\n\
         function foreign using v(d: Quantity<Q::s>): Quantity<Q::s> pure { d }\n",
    );
    let value = quantity_value(
        &admitted,
        "g",
        &mut Meter::new(super::quantity_literals::UNLIMITED),
    );
    assert_eq!(value.magnitude(), &integer(3), "U36 admitted call result");
    assert_eq!(
        value.unit(),
        match &admitted
            .checked()
            .functions()
            .callable("g")
            .expect("g")
            .result()
        {
            filament_exact::ValueType::Quantity(unit) => unit,
            other => panic!("g returns a quantity: {other:?}"),
        },
        "U36 result retains the checked P::s node"
    );
    let param = |name: &str| {
        &admitted
            .checked()
            .functions()
            .callable(name)
            .expect("callable")
            .parameters()[0]
            .1
    };
    assert_ne!(
        param("f"),
        param("local"),
        "U36 local and P dimensions differ"
    );
    assert_ne!(
        param("f"),
        param("foreign"),
        "U36 P and Q dimensions differ"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension Time; unit s : Time = rational(1, 1);\n\
             function f using v(d: Quantity<P::s>): Quantity<P::s> pure { d }\n\
             function good using v(): Quantity<P::s> pure { f(3 P::s) }\n",
        ),
        None,
        "U36: same-owner call admits"
    );
    for argument in ["3 Q::s", "3 s"] {
        assert_eq!(
            refusal(
                packages.clone(),
                &format!(
                    "dimension Time; unit s : Time = rational(1, 1);\n\
                     function f using v(d: Quantity<P::s>): Boolean pure {{ true }}\n\
                     function bad using v(): Boolean pure {{ f({argument}) }}\n"
                ),
            ),
            Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
            "U36 argument {argument}"
        );
    }
    assert_eq!(
        refusal(
            packages.clone(),
            "function cross using v(): Boolean pure { 3 P::s / 3 Q::s = 1 }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36 cross-owner quotient is dimensioned, not dimensionless"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "function same using v(): Boolean pure { 3 P::s / 3 P::s = 1 P::s / 1 P::s }\n",
        ),
        None,
        "U36 same-owner quotient is dimensionless"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "function cross using v(): Quantity<P::s> pure { 3 P::s * 2 Q::s }\n\
             function same using v(): Quantity<P::s> pure { 3 P::s * 2 P::s }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36 cross-owner and same-owner products have distinct compound units"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension Dur = P::Time; unit dsec : Dur = rational(1, 1);\n\
             function direct using v(): Quantity<dsec> pure { convert<Quantity<dsec>>(3 P::s) }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U36 direct conversion to a distinct unit refuses"
    );
    let let_case = checked_package(
        packages,
        "dimension Dur = P::Time; unit dsec : Dur = rational(1, 1);\n\
         function composed using v(): Boolean pure { let c = ((3 P::s) * (1 P::s)) / (1 P::s) in convert<Quantity<dsec>>(c) = 3 dsec }\n",
    );
    assert!(
        boolean_value(
            &let_case,
            "composed",
            &mut Meter::new(super::quantity_literals::UNLIMITED)
        ),
        "U36 composed unit result is exactly 3 dsec"
    );
}

/// FSpec FR-142-AC-22 and TC-187 U37: equivalence declarations preserve
/// package identity, reject cycles and inconsistent ratios, and require a
/// strictly positive root ratio.
#[trace("FSpec-FR-142-AC-22", "FSpec-TC-187")]
#[test]
fn dimension_equivalence_declarations_match_u37() {
    vector_contains("U37", "definition-cycle");
    vector_contains("U37", "incompatible-definition");
    let packages = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n"
        ),
        None,
        "U37: an equivalence between package dimensions admits its root equation"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             dimension P::Time ~ Time by 1 P::s = 1 s;\n"
        ),
        None,
        "U37: an equivalence may pair an imported and local dimension"
    );
    for (source, expected) in [
        (
            "dimension P::Time ~ Z::Time by 1 P::s = 1 Z::s;\n",
            "unknown model alias refuses",
        ),
        (
            "dimension P::Time ~ Nothing by 1 P::s = 1 P::s;\n",
            "unknown dimension refuses",
        ),
        (
            "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::second;\n",
            "unknown package unit refuses",
        ),
    ] {
        assert_eq!(
            refusal(packages.clone(), source),
            Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
            "U37: {expected}"
        );
    }
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ P::Time by 1 P::s = 1 P::s;\n"
        ),
        Some(("invalid_package".to_owned(), "definition-cycle".to_owned())),
        "U37: self-equivalence retains the cycle"
    );
    let self_cycle = assembled(
        packages.clone(),
        "dimension P::Time ~ P::Time by 1 P::s = 1 P::s;\n",
    )
    .expect_err("U37 self-equivalence cycle");
    let AssemblyCause::QuantityCycle { edges } = &self_cycle.errors()[0].cause else {
        panic!("U37 self-equivalence retains its cycle edge");
    };
    assert_eq!(edges, &[("P::Time".to_owned(), "P::Time".to_owned())]);
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n\
             dimension Q::Time ~ P::Time by 2 Q::s = 1 P::s;\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "conflicting-definition".to_owned()
        )),
        "U37: inconsistent reciprocal root ratios conflict"
    );
    let reciprocal = equivalence_retained(
        packages.clone(),
        "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n\
         dimension Q::Time ~ P::Time by 2 Q::s = 1 P::s;\n",
    );
    assert_eq!(
        reciprocal,
        ["P::Time ~ Q::Time", "Q::Time ~ P::Time"],
        "U37 reciprocal conflict retains both source declarations"
    );
    for (ratio, label) in [("0", "zero"), ("rational(-1, 1)", "negative")] {
        assert_eq!(
            refusal(
                packages.clone(),
                &format!("dimension P::Time ~ Q::Time by {ratio} P::s = 1 Q::s;\n")
            ),
            Some(("invalid_package".to_owned(), "invalid-value".to_owned())),
            "U37: {label} equivalence ratio refuses"
        );
    }

    let with_length = package_input_from(&[P_WITH_TIME_AND_LENGTH_ROOT, Q_WITH_TIME_ROOT]);
    assert_eq!(
        refusal(
            with_length.clone(),
            "dimension P::Time ~ Q::Time by 1 P::m = 1 Q::s;\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U37 a length unit cannot define a time equivalence"
    );
    let mut with_offset = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
    add_package_unit_with_offset(&mut with_offset, "acme/q", "local", "Time", "s", "1", "5");
    assert_eq!(
        refusal(
            with_offset,
            "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::local;\n"
        ),
        Some(("invalid_package".to_owned(), "invalid-value".to_owned())),
        "U37 a composed offset is not a valid dimension ratio"
    );
    let offset_retained = equivalence_retained(
        {
            let mut packages = package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT]);
            add_package_unit_with_offset(&mut packages, "acme/q", "local", "Time", "s", "1", "5");
            packages
        },
        "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::local;\n",
    );
    assert!(offset_retained.iter().any(|item| item == "Q::local"));
    assert!(
        offset_retained
            .iter()
            .any(|item| item == "5" || item == "5/1"),
        "U37 retains the composed offset value 5: {offset_retained:?}"
    );
}

/// FSpec FR-142-AC-22 and TC-187 U37: equivalence checks retain incompatible
/// derived declarations, compose base pairs, and are stable under reordering.
#[trace("FSpec-FR-142-AC-22", "FSpec-TC-187")]
#[test]
fn derived_equivalence_and_cycle_legs_match_u37() {
    let mut base_packages =
        package_input_from(&[P_WITH_TIME_AND_LENGTH_ROOT, Q_WITH_TIME_AND_LENGTH_ROOT]);
    add_derived_dimension(
        &mut base_packages,
        "acme/p",
        "Area",
        "ix://acme/p/dimension/Length",
    );
    add_package_root_unit(&mut base_packages, "acme/p", "m2", "Area");
    assert_eq!(
        refusal(
            base_packages.clone(),
            "dimension P::Time ~ P::Area by 1 P::s = 1 P::m2;\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U37 time and derived area are incompatible"
    );
    let area_retained = equivalence_retained(
        base_packages.clone(),
        "dimension P::Time ~ P::Area by 1 P::s = 1 P::m2;\n",
    );
    assert!(area_retained.iter().any(|item| item == "P::Time"));
    assert!(area_retained.iter().any(|item| item == "P::Area"));

    let local_duration = "dimension Dur = P::Time; unit dsec : Dur = rational(1, 1);\n";
    assert_eq!(
        refusal(
            base_packages.clone(),
            &format!("{local_duration}dimension Dur ~ Q::Time by 1 dsec = 1 Q::s;\n")
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U37 derived duration requires its base dimension pair"
    );
    assert_eq!(
        refusal(
            base_packages.clone(),
            &format!(
                "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n\
                 {local_duration}dimension Dur ~ Q::Time by 1 dsec = 1 Q::s;\n"
            )
        ),
        None,
        "U37 derived duration admits after the base dimension pair"
    );

    for owner in ["acme/p", "acme/q"] {
        let length = format!("ix://{owner}/dimension/Length");
        let time = format!("ix://{owner}/dimension/Time");
        add_compound_dimension(
            &mut base_packages,
            owner,
            "Speed",
            &[(&length, "1"), (&time, "-1")],
        );
        add_package_root_unit(&mut base_packages, owner, "mps", "Speed");
    }
    assert_eq!(
        refusal(
            base_packages.clone(),
            "dimension P::Speed ~ Q::Speed by 1 P::mps = 1 Q::mps;\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U37 speed equivalence requires length and time dimension pairs"
    );
    let speed_bases = "dimension P::Length ~ Q::Length by 1 P::m = 1 Q::m;\n\
                       dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n";
    assert_eq!(
        refusal(
            base_packages.clone(),
            &format!("{speed_bases}dimension P::Speed ~ Q::Speed by 1 P::mps = 1 Q::mps;\n")
        ),
        None,
        "U37 speed equivalence admits after both base pairs"
    );
    assert_eq!(
        refusal(
            base_packages.clone(),
            &format!("{speed_bases}dimension P::Speed ~ Q::Speed by 1 P::mps = 2 Q::mps;\n")
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U37 root speed ratio must agree with its base dimension pairs"
    );

    let mut cycle_packages =
        package_input_from(&[P_WITH_TIME_UNITS, Q_WITH_TIME_ROOT, G_WITH_MILLISECOND_ROOT]);
    add_package_unit_edge(&mut cycle_packages, "acme/g", "s", "Time", "ms", "1000");
    let cycle = [
        "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;",
        "dimension Q::Time ~ G::Time by 1 Q::s = 1000 G::ms;",
        "dimension G::Time ~ P::Time by 1000 G::ms = 1 P::s;",
    ];
    for order in [cycle, [cycle[2], cycle[1], cycle[0]]] {
        assert_eq!(
            refusal(cycle_packages.clone(), &order.join("\n")),
            None,
            "U37 consistent three-cycle and reversed order"
        );
    }
    let conflict = [
        cycle[0],
        cycle[1],
        "dimension G::Time ~ P::Time by 1 G::ms = 1 P::s;",
    ];
    for order in [conflict, [conflict[2], conflict[1], conflict[0]]] {
        assert_eq!(
            refusal(cycle_packages.clone(), &order.join("\n")),
            Some((
                "invalid_package".to_owned(),
                "conflicting-definition".to_owned()
            )),
            "U37 inconsistent three-cycle remains a conflict after reordering"
        );
    }
    let retained_cycle = equivalence_retained(
        cycle_packages,
        "dimension P::Time ~ Q::Time by 1 P::s = 1 Q::s;\n\
         dimension Q::Time ~ G::Time by 1 Q::s = 1000 G::ms;\n\
         dimension G::Time ~ P::Time by 1 G::ms = 1 P::s;\n",
    );
    assert_eq!(
        retained_cycle,
        [
            "P::Time ~ Q::Time",
            "Q::Time ~ G::Time",
            "G::Time ~ P::Time",
        ],
        "U37 conflicting cycle retains declarations in source order"
    );
}

/// FSpec FR-142-AC-23/24 and TC-187 U38: admitted equivalences allow explicit
/// conversion, retain distinct unit typing, and do not equate unrelated base
/// dimensions.
#[trace("FSpec-FR-142-AC-23", "FSpec-FR-142-AC-24", "FSpec-TC-187")]
#[test]
fn conversions_over_equivalent_dimensions_match_u38() {
    vector_contains("U38", "3000");
    let mut packages = package_input_from(&[P_WITH_TIME_AND_LENGTH_ROOT, Q_WITH_TIME_ROOT]);
    add_package_unit_edge(&mut packages, "acme/q", "ms", "Time", "s", "1/1000");
    let equivalence = "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n";
    assert_eq!(
        refusal(
            packages.clone(),
            &format!(
                "{equivalence}function f using v(): Quantity<Q::ms> pure {{ convert<Quantity<Q::ms>>(3 P::s) }}\n"
            )
        ),
        None,
        "U38: conversion between equivalent dimensions checks"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            &format!(
                "{equivalence}function f using v(): Quantity<P::s> pure {{ 3 P::s + 3 Q::s }}\n"
            )
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U38: equal dimension classes do not make distinct units interchangeable"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            &format!(
                "{equivalence}function f using v(): Quantity<P::m> pure {{ convert<Quantity<P::m>>(3 Q::s) }}\n"
            )
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U38: equivalence does not permit conversion between unrelated dimensions"
    );

    let executable = checked_package(
        packages.clone(),
        &format!(
            "{equivalence}function converted using v(): Quantity<Q::ms> pure {{ convert<Quantity<Q::ms>>(3 P::s) }}\n\
             function equal_converted using v(): Boolean pure {{ convert<Quantity<Q::ms>>(3 P::s) = 3000 Q::ms }}\n"
        ),
    );
    let mut meter = Meter::new(super::quantity_literals::UNLIMITED);
    let converted = quantity_value(&executable, "converted", &mut meter);
    assert_eq!(converted.magnitude(), &integer(3000), "U38 converted value");
    assert_eq!(
        meter.consumed(filament_exact::LimitKind::UnitEdges),
        2,
        "U38 conversion crosses the equivalence and Q::ms edges"
    );
    assert!(
        boolean_value(
            &executable,
            "equal_converted",
            &mut Meter::new(super::quantity_literals::UNLIMITED)
        ),
        "U38 equivalent conversion result"
    );
}

/// FSpec FR-142-AC-23/24 and TC-187 U38: equivalent roots convert with the
/// standard magnitudes and edge counts while keeping named units distinct.
#[trace("FSpec-FR-142-AC-23", "FSpec-FR-142-AC-24", "FSpec-TC-187")]
#[test]
fn equivalent_dimension_values_and_unit_edges_match_u38() {
    vector_contains("U38", "3000 F::ms");
    let mut packages = package_input_from(&[P_WITH_TIME_AND_LENGTH_ROOT, Q_WITH_TIME_ROOT]);
    add_package_unit_edge(&mut packages, "acme/q", "ms", "Time", "s", "1/1000");
    let source = "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
        function in_seconds using v(): Quantity<Q::s> pure { convert<Quantity<Q::s>>(3 P::s) }\n\
        function in_milliseconds using v(): Quantity<Q::ms> pure { convert<Quantity<Q::ms>>(3 P::s) }\n\
        function back_to_p using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(1500 Q::ms) }\n\
        function equal_roots using v(): Boolean pure { convert<Quantity<P::s>>(3 Q::s) = 3 P::s }\n\
        function add_after_convert using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(3 Q::s) + 3 P::s }\n\
        function pass_converted using v(): Boolean pure { takes_p(convert<Quantity<P::s>>(3 Q::s)) }\n\
        function takes_p using v(d: Quantity<P::s>): Boolean pure { d = 3 P::s }\n\
        function quotient using v(): Boolean pure { 3 P::s / 3 Q::s = 1 P::s / 1 Q::s }\n\
        function product_q using v(): Boolean pure { 3 P::s * 2 Q::s = 6 P::s * 1 P::s }\n\
        function product_p using v(): Boolean pure { 3 P::s * 2 P::s = 6 P::s * 1 P::s }\n";
    let checked = checked_package(packages.clone(), source);
    for (name, expected) in [
        ("in_seconds", integer(3)),
        ("in_milliseconds", integer(3000)),
    ] {
        let mut meter = Meter::new(super::quantity_literals::UNLIMITED);
        let value = quantity_value(&checked, name, &mut meter);
        assert_eq!(value.magnitude(), &expected, "U38 {name} value");
        assert_eq!(
            meter.consumed(filament_exact::LimitKind::UnitEdges),
            if name == "in_seconds" { 1 } else { 2 },
            "U38 {name} edge count"
        );
    }
    let mut back_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(&checked, "back_to_p", &mut back_meter).magnitude(),
        &integer(3).div(&integer(2)).expect("3/2"),
        "U38 reverse conversion is 3/2 R::s"
    );
    assert_eq!(
        back_meter.consumed(filament_exact::LimitKind::UnitEdges),
        2,
        "U38 reverse conversion crosses Q::ms and class identification"
    );
    for name in [
        "equal_roots",
        "pass_converted",
        "quotient",
        "product_q",
        "product_p",
    ] {
        assert!(
            boolean_value(
                &checked,
                name,
                &mut Meter::new(super::quantity_literals::UNLIMITED)
            ),
            "U38 {name} admitted outcome"
        );
    }
    assert_eq!(
        quantity_value(
            &checked,
            "add_after_convert",
            &mut Meter::new(super::quantity_literals::UNLIMITED)
        )
        .magnitude(),
        &integer(6),
        "U38 converted quantity plus same-unit value is 6 R::s"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
             function takes_p using v(d: Quantity<P::s>): Boolean pure { d = 3 P::s }\n\
             function wrong_argument using v(): Boolean pure { takes_p(3 Q::s) }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U38 unconverted F::s argument refuses at the parameter"
    );
    for expression in ["3 P::s + 3 Q::s", "3 P::s = 3 Q::s"] {
        assert_eq!(
            refusal(
                packages.clone(),
                &format!("function bad using v(): Boolean pure {{ {expression} }}\n"),
            ),
            Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
            "U38 named units remain distinct for {expression}"
        );
    }
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
             function bad using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(3 Q::s) + 3 P::s }\n",
        ),
        None,
        "U38 explicit conversion permits a same-unit sum"
    );
    let same_unit_sum = checked_package(
        packages,
        "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
         function combined using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(3 Q::s) + 3 P::s }\n",
    );
    assert_eq!(
        quantity_value(
            &same_unit_sum,
            "combined",
            &mut Meter::new(super::quantity_literals::UNLIMITED)
        )
        .magnitude(),
        &integer(6),
        "U38 converted same-unit sum is 6 R::s"
    );

    let mut three_roots = package_input_from(&[
        P_WITH_TIME_AND_LENGTH_ROOT,
        Q_WITH_TIME_ROOT,
        G_WITH_MILLISECOND_ROOT,
    ]);
    add_package_unit_edge(&mut three_roots, "acme/q", "ms", "Time", "s", "1/1000");
    add_package_unit_edge(&mut three_roots, "acme/g", "s", "Time", "ms", "1000");
    let three_root_source = "dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
        dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
        function q_to_p using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(3 Q::s) }\n\
        function p_to_g using v(): Quantity<G::ms> pure { convert<Quantity<G::ms>>(3 P::s) }\n\
        function q_to_g using v(): Quantity<G::ms> pure { convert<Quantity<G::ms>>(3 Q::s) }\n";
    let three_root_package = checked_package(three_roots, three_root_source);
    let mut q_to_p_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(&three_root_package, "q_to_p", &mut q_to_p_meter).magnitude(),
        &integer(3),
        "U38 conversion between two non-root units preserves value"
    );
    assert_eq!(
        q_to_p_meter.consumed(filament_exact::LimitKind::UnitEdges),
        2,
        "U38 conversion between two non-root units charges two edges"
    );
    let mut p_to_g_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(&three_root_package, "p_to_g", &mut p_to_g_meter).magnitude(),
        &integer(3000),
        "U38 conversion involving the class root preserves value"
    );
    assert_eq!(
        p_to_g_meter.consumed(filament_exact::LimitKind::UnitEdges),
        1,
        "U38 conversion involving the class root charges one edge"
    );
    let mut q_to_g_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(&three_root_package, "q_to_g", &mut q_to_g_meter).magnitude(),
        &integer(3000),
        "U38 conversion between non-class roots preserves value"
    );
    assert_eq!(
        q_to_g_meter.consumed(filament_exact::LimitKind::UnitEdges),
        1,
        "U38 conversion involving the class root charges one edge"
    );

    let mut mass_packages = package_input_from(&[P_WITHOUT_ROOT, Q_WITH_ROOT]);
    add_package_base_dimension(&mut mass_packages, "acme/p", "Mass");
    add_package_base_dimension(&mut mass_packages, "acme/q", "Mass");
    add_package_root_unit(&mut mass_packages, "acme/p", "kg", "Mass");
    assert_eq!(
        refusal(
            mass_packages.clone(),
            "dimension P::Mass ~ Q::Mass by 1 P::kg = 1 Q::kg;\n"
        ),
        Some(("missing_declaration".to_owned(), "missing-name".to_owned())),
        "U38 Mass equivalence refuses at the missing F::kg name"
    );
    let (mass_source, mass_error) = unit_graph_error(
        mass_packages,
        "dimension P::Mass ~ Q::Mass by 1 P::kg = 1 Q::kg;\n",
    );
    assert_eq!(mass_error.cause.code().as_str(), "missing_declaration");
    assert_eq!(mass_error.cause.catalog_code().cause(), "missing-name");
    assert_eq!(
        &mass_source[mass_error.span.start..mass_error.span.end],
        "Q::kg",
        "U38 Mass equivalence refusal location"
    );

    let mut force_packages = package_input_from(&[P_WITHOUT_ROOT, Q_WITH_ROOT]);
    add_package_base_dimension(&mut force_packages, "acme/p", "Mass");
    add_package_base_dimension(&mut force_packages, "acme/q", "Mass");
    add_package_root_unit(&mut force_packages, "acme/p", "kg", "Mass");
    let (_force_source, force_error) = unit_graph_error(
        force_packages,
        "dimension Force = Q::Mass;\nunit n : Force = rational(1, 1);\n",
    );
    assert_eq!(
        force_error.cause.code().as_str(),
        "missing_declaration",
        "U38 derived Force missing base code"
    );
    assert_eq!(
        force_error.cause.catalog_code().cause(),
        "missing-name",
        "U38 derived Force missing base cause"
    );
    let AssemblyCause::UnanchoredBaseDimension { dimension, unit } = force_error.cause else {
        panic!("U38 derived Force should retain its unanchored base");
    };
    assert_eq!(
        dimension, "ix://acme/q/dimension/Mass",
        "U38 missing Force base dimension"
    );
    assert_eq!(unit, "n", "U38 retained Force unit");

    let torque_source = "dimension Time;\n\
        unit s : Time = rational(1, 1);\n\
        dimension Length;\n\
        unit m : Length = rational(1, 1);\n\
        dimension Mass;\n\
        unit kg : Mass = rational(1, 1);\n\
        dimension Torque = Mass * Length ^ 2 / Time ^ 2;\n\
        unit N_m : Torque = rational(1, 1);\n\
        dimension Energy = Mass * Length ^ 2 / Time ^ 2;\n\
        unit J : Energy = rational(1, 1);\n";
    assert_eq!(
        refusal(
            package_input_from(&[P_WITHOUT_ROOT]),
            &format!(
                "{torque_source}function converted using v(): Quantity<J> pure {{ convert<Quantity<J>>(1 N_m) }}\n"
            ),
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U38 N_m does not convert to J without the Torque-Energy declaration"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITHOUT_ROOT]),
            &format!("{torque_source}dimension Torque ~ Energy by 1 N_m = 2 J;\n"),
        ),
        Some((
            "invalid_package".to_owned(),
            "incompatible-definition".to_owned()
        )),
        "U38 Torque-Energy ratio of 2 conflicts with derived maps"
    );
    let torque_package = checked_package(
        package_input_from(&[P_WITHOUT_ROOT]),
        &format!(
            "{torque_source}dimension Torque ~ Energy by 1 N_m = 1 J;\n\
             function converted using v(): Quantity<J> pure {{ convert<Quantity<J>>(1 N_m) }}\n"
        ),
    );
    assert_eq!(
        quantity_value(
            &torque_package,
            "converted",
            &mut Meter::new(super::quantity_literals::UNLIMITED)
        )
        .magnitude(),
        &integer(1),
        "U38 N_m converts exactly to 1 J"
    );
}

/// FSpec FR-142-AC-26 and TC-187 U40: root ratios are symmetric by spelling,
/// keep their canonical magnitude, and detect inconsistent three-owner cycles.
#[trace("FSpec-FR-142-AC-26", "FSpec-TC-187")]
#[test]
fn root_ratios_across_three_packages_match_u40() {
    vector_contains("U40", "1000");
    let mut packages = package_input_from(&[
        P_WITH_TIME_AND_LENGTH_ROOT,
        Q_WITH_TIME_ROOT,
        G_WITH_MILLISECOND_ROOT,
    ]);
    add_package_unit_edge(&mut packages, "acme/q", "ms", "Time", "s", "1/1000");
    add_package_unit_edge(&mut packages, "acme/g", "s", "Time", "ms", "1000");
    for source in [
        "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n",
        "dimension P::Time ~ G::Time by 1 P::s = 1 G::s;\n",
        "dimension G::Time ~ P::Time by 1000 G::ms = 1 P::s;\n",
    ] {
        assert_eq!(
            refusal(packages.clone(), source),
            None,
            "U40: equivalent root-ratio spelling admits: {source}"
        );
    }
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
             dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
             dimension Q::Time ~ G::Time by 1 Q::s = 1000 G::ms;\n",
        ),
        None,
        "U40 admits the consistent F-G third declaration"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
             dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
             dimension Q::Time ~ G::Time by 1 Q::s = 1001 G::ms;\n"
        ),
        Some((
            "invalid_package".to_owned(),
            "conflicting-definition".to_owned()
        )),
        "U40: inconsistent root ratios around a three-package cycle conflict"
    );

    let executable = checked_package(
        packages.clone(),
        "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
         function converted_ms using v(): Quantity<G::ms> pure { convert<Quantity<G::ms>>(3 P::s) }\n\
         function converted_root using v(): Quantity<G::s> pure { convert<Quantity<G::s>>(3 P::s) }\n\
         function quotient using v(): Boolean pure { 3 P::s / 3 G::ms = 1000 P::s / 1 P::s }\n\
         function product using v(): Boolean pure { 3 P::s * 2 G::ms = rational(3, 500) P::s * 1 P::s }\n",
    );
    let mut conversion_meter = Meter::new(super::quantity_literals::UNLIMITED);
    let converted = quantity_value(&executable, "converted_ms", &mut conversion_meter);
    assert_eq!(converted.magnitude(), &integer(3000), "U40 converted value");
    assert_eq!(
        conversion_meter.consumed(filament_exact::LimitKind::UnitEdges),
        1,
        "U40 conversion to G::ms traverses one edge"
    );
    let mut root_meter = Meter::new(super::quantity_literals::UNLIMITED);
    let root = quantity_value(&executable, "converted_root", &mut root_meter);
    assert_eq!(root.magnitude(), &integer(3), "U40 converted root value");
    assert_eq!(
        root_meter.consumed(filament_exact::LimitKind::UnitEdges),
        2,
        "U40 conversion to G::s traverses two edges"
    );
    for name in ["quotient", "product"] {
        assert!(
            boolean_value(
                &executable,
                name,
                &mut Meter::new(super::quantity_literals::UNLIMITED)
            ),
            "U40 {name} retains exact value and dimension"
        );
    }
    let mut reverse_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(
            &checked_package(
                packages.clone(),
                "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
                 function reverse using v(): Quantity<P::s> pure { convert<Quantity<P::s>>(1500 G::ms) }\n",
            ),
            "reverse",
            &mut reverse_meter,
        )
        .magnitude(),
        &integer(3).div(&integer(2)).expect("3/2"),
        "U40 reverse conversion is 3/2 R::s"
    );
    assert_eq!(
        reverse_meter.consumed(filament_exact::LimitKind::UnitEdges),
        1,
        "U40 reverse conversion charges one edge"
    );
    let root_conversion = checked_package(
        packages.clone(),
        "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
         function root using v(): Quantity<G::s> pure { convert<Quantity<G::s>>(3 P::s) }\n",
    );
    let mut root_conversion_meter = Meter::new(super::quantity_literals::UNLIMITED);
    assert_eq!(
        quantity_value(&root_conversion, "root", &mut root_conversion_meter).magnitude(),
        &integer(3),
        "U40 conversion to G::s is 3"
    );
    assert_eq!(
        root_conversion_meter.consumed(filament_exact::LimitKind::UnitEdges),
        2,
        "U40 conversion to G::s charges two edges"
    );
    assert_eq!(
        refusal(
            packages.clone(),
            "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
             function combined using v(): Quantity<P::s> pure { 3 P::s + 3 G::ms }\n",
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U40 sum of distinct named units refuses"
    );
    let sum_error = assembled(
        packages.clone(),
        "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
         function combined using v(): Quantity<P::s> pure { 3 P::s + 3 G::ms }\n",
    )
    .expect("U40 sum body assembles");
    let sum_error = sum_error
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &S6aRewardEvaluator,
        )
        .expect_err("U40 distinct unit sum is ill typed");
    assert_eq!(sum_error.len(), 1);
    assert_eq!(
        sum_error[0].cause.code().as_str(),
        "ill_typed",
        "U40 sum refusal code"
    );
    assert_eq!(
        sum_error[0]
            .cause
            .catalog_code()
            .expect("U40 sum catalog code")
            .cause(),
        "type-mismatch",
        "U40 sum refusal cause"
    );
    let conflicting_source = "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
        dimension P::Time ~ Q::Time by 1 P::s = 1000 Q::ms;\n\
        dimension Q::Time ~ G::Time by 1 Q::s = 1001 G::ms;\n";
    let full_conflicting_source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model P = \"acme/p\";\n\
         model Q = \"acme/q\";\n\
         model G = \"acme/g\";\n\
         {conflicting_source}"
    );
    let inconsistent = assembled(packages.clone(), conflicting_source)
        .expect_err("U40 conflicting three-package cycle");
    assert_eq!(
        inconsistent.errors()[0].cause.catalog_code().cause(),
        "conflicting-definition",
        "U40 conflict cell cause"
    );
    let AssemblyCause::DimensionEquivalence { retained, .. } = &inconsistent.errors()[0].cause
    else {
        panic!("U40 conflicting cycle retains its declarations");
    };
    let declarations = retained
        .iter()
        .filter_map(|item| match item {
            fsl_semantics::check::EquivalenceRetained::Declaration { dimensions, .. } => {
                Some(dimensions)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(declarations.len(), 3, "U40 retains three declarations");
    assert_eq!(declarations[0], &["P::Time", "G::Time"]);
    assert_eq!(declarations[1], &["P::Time", "Q::Time"]);
    assert_eq!(declarations[2], &["Q::Time", "G::Time"]);
    assert_eq!(
        &full_conflicting_source
            [inconsistent.errors()[0].span.start..inconsistent.errors()[0].span.end],
        "dimension Q::Time ~ G::Time by 1 Q::s = 1001 G::ms;",
        "U40 conflict is reported at the third declaration"
    );
    assert_eq!(
        refusal(
            package_input_from(&[P_WITH_TIME_AND_LENGTH_ROOT, G_WITH_MILLISECOND_ROOT]),
            "dimension P::Time ~ G::Time by 1 P::s = 1000 G::ms;\n\
             function combined using v(): Quantity<P::s> pure { 3 P::s + 3 G::ms }\n"
        ),
        Some(("ill_typed".to_owned(), "type-mismatch".to_owned())),
        "U40 equivalent dimensions do not make named units interchangeable"
    );
}
