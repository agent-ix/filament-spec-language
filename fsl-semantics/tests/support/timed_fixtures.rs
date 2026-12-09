// SPDX-License-Identifier: AGPL-3.0-or-later
//! The timed fixtures other areas also compile: the `ConfigVersion` package
//! with a `Time` dimension, and assembly over selected packages. Binaries
//! without the FR-230 tests load this file as `crate::timed_declarations`.

use serde_json::json;

use crate::model_operations::{
    attempt_update_modifies_version_number, config_version_document, config_version_identity,
    wire_field,
};

pub(crate) fn document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

/// `document` with the clock field `ConfigVersion.x`.
pub(crate) fn clock_document_over(document: Vec<u8>) -> Vec<u8> {
    let mut document: serde_json::Value =
        serde_json::from_slice(&document).expect("the fixture is JSON");
    let owner = "ix://example/config-version/ConfigVersion";
    let field = config_version_identity("x");
    let mut clock = wire_field(&field, "x", "ix://filament/native/Clock", "required", 1);
    // FCD admits a Clock field only with a non-unique multiplicity.
    clock["multiplicity"]["unique"] = json!(false);
    document["types"]
        .as_array_mut()
        .expect("the fixture declares types")
        .iter_mut()
        .find(|ty| ty["identity"] == owner)
        .expect("ConfigVersion is declared")["fields"]
        .as_array_mut()
        .expect("ConfigVersion declares fields")
        .push(clock);
    serde_json::to_vec(&document).expect("the fixture stays JSON")
}

/// The fixture package as `identity`, with a base dimension `Time` and the
/// units `(name, target, scale)`, and the clock field `ConfigVersion.x` when
/// `clocked` (a tick model's package must hold no clock).
pub(crate) fn time_package(
    identity: &str,
    clocked: bool,
    units: &[(&str, Option<&str>, &str)],
) -> Vec<u8> {
    // A clocked package's `attemptUpdate` also writes `x`.
    let base = if clocked {
        let mut operation = attempt_update_modifies_version_number();
        operation["frame"]["modifies"]
            .as_array_mut()
            .expect("a modifies list")
            .push(json!(config_version_identity("x")));
        clock_document_over(config_version_document(
            operation,
            Vec::new(),
            Vec::new(),
            json!([]),
        ))
    } else {
        document()
    };
    let mut package: serde_json::Value = serde_json::from_str(
        &String::from_utf8(base)
            .expect("UTF-8")
            .replace("example/config-version", identity),
    )
    .expect("the renamed fixture is JSON");
    let origin = package["types"][0]["origin"].clone();
    let time = format!("ix://{identity}/dimension/Time");
    package["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    package["units"] = units
        .iter()
        .map(|(name, target, scale)| {
            let mut unit = json!({
                "identity": format!("ix://{identity}/unit/{name}"), "name": name,
                "dimension": time, "scale": scale, "offset": "0", "origin": origin,
            });
            if let Some(target) = target {
                unit["target"] = json!(format!("ix://{identity}/unit/{target}"));
            }
            unit
        })
        .collect();
    serde_json::to_vec(&package).expect("JSON")
}

/// [`assemble_selected`] under the source owner `(authority, identity)`.
pub(crate) fn assemble_selected_as(
    (authority, identity): (&str, &str),
    packages: &[(&str, &str, Vec<u8>)],
    body: &str,
) -> (
    String,
    Result<fsl_semantics::check::PackageDeclarations, fsl_semantics::check::AssemblyRefusal>,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_unit;
    let inputs =
        crate::package_input(packages.iter().map(|(_, _, bytes)| bytes.as_slice())).unwrap();
    let selections: String = packages
        .iter()
        .map(|(alias, identity, _bytes)| format!("model {alias} = \"{identity}\";\n"))
        .collect();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         profile tt = \"filament.temporal.timed/v1\";\n\
         {selections}dimension Time;\nunit s : Time = rational(1, 1);\n{body}\n"
    );
    let built = crate::model_operations::parse_and_build(&text);
    let models = admit_unit(
        &built.selections().models,
        &inputs,
        ModelNormalizationLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("I1 admits the packages: {refusal:?}"));
    let raw = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new(authority, identity),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit")
    .source()
    .reference()
    .clone();
    let assembled = fsl_semantics::check::PackageDeclarations::assemble(
        raw,
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    );
    (text, assembled)
}
