// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-checked ConfigVersion items cross the production binding-export seam.

use super::*;

#[path = "../../../../examples/config-version/spine_unit.rs"]
mod config_version;

const OBJECT: &str =
    "type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\" means Int[0, 1000]; };";
const POPULATION: &str = "population Config::config_history to \"store::history\";";

fn config_version_package(population_bound: bool) -> CheckedPackage {
    let population = if population_bound { POPULATION } else { "" };
    let text = format!(
        "{}function bump using v(c: Config::ConfigVersion): Integer pure {{ \
         deref(c).versionNumber + 1 }}\n\
         abstraction A using v {{ {OBJECT} {population} }}\n",
        config_version::unit_text()
    );
    let (bounds, storage) = limits();
    let packages = fsl_model_intake::package_input(
        [config_version::DOMAIN_PACKAGE.as_bytes()],
        &bounds,
        &storage,
    )
    .unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:backend-binding-export"),
        "program.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the independently supplied source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("the source builds");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the unchanged ConfigVersion model admits");
    let graph = PackageDeclarations::assemble(
        raw,
        "backend-binding-export".to_owned(),
        unit,
        models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the source assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusal| panic!("the subset relation itself must check: {refusal:?}"));
    CheckedPackage::link(graph)
}

fn selected(package: &CheckedPackage) -> [OccurrenceKey; 2] {
    let mut bump_items = package
        .checker_record()
        .requirements()
        .iter()
        .filter(|(_, record)| {
            record.owner() == Some("bump")
                && record.requirements().kind() == Capability::ValueValidity
        })
        .map(|(key, _)| key.clone());
    let (Some(bump), None) = (bump_items.next(), bump_items.next()) else {
        panic!("the selected bump function has exactly one value-validity occurrence");
    };
    [bump, clause_item(package, "ParentOrder")]
}

fn original_population() -> AbstractionKey {
    AbstractionKey::Population(DeclarationKey {
        package: config_version::PACKAGE_IDENTITY.to_owned(),
        node: "ix://example/config-version/config_history".to_owned(),
    })
}

#[test]
#[trace("FR-307-AC-1", "FSpec-FR-353-AC-3")]
fn config_version_full_and_partial_relations_keep_the_bound_sibling() {
    let full = config_version_package(true);
    let partial = config_version_package(false);
    let items = selected(&full);
    assert_eq!(selected(&partial), items, "bindings do not rename items");
    let full_results = export_bindings(&full, &items);
    let [Ok(bump), Ok(parent)] = full_results.as_slice() else {
        panic!("both fully bound items must export: {full_results:?}");
    };
    assert_eq!(bump.item, items[0]);
    assert_eq!(parent.item, items[1]);
    assert_eq!(bump.bindings.len(), 1);
    assert_eq!(parent.bindings.len(), 2);
    let (AbstractionKey::Object(object), CheckedBinding::Object(binding)) = &bump.bindings[0]
    else {
        panic!("bump retains its object binding");
    };
    assert_eq!(object.package, config_version::PACKAGE_IDENTITY);
    assert_eq!(object.node, "ix://example/config-version/ConfigVersion");
    assert_eq!(binding.rust_type.as_str(), "store::Version");
    assert_eq!(binding.fields[&name("versionNumber")].as_str(), "number");
    assert_eq!(parent.bindings[0], bump.bindings[0]);
    assert_eq!(parent.bindings[1].0, original_population());
    let CheckedBinding::Population(population) = &parent.bindings[1].1 else {
        panic!("ParentOrder retains its population binding");
    };
    assert_eq!(population.collection.as_str(), "store::history");

    let partial_results = export_bindings(&partial, &items);
    assert_eq!(partial_results[0], full_results[0]);
    let Err(refusal @ ExportRefusal::Unbound { item, elements }) = &partial_results[1] else {
        panic!("only ParentOrder must refuse: {partial_results:?}");
    };
    assert_eq!(item, &items[1]);
    assert_eq!(refusal.code(), Code::MissingDeclaration);
    assert_eq!(elements.len(), 1);
    assert_eq!(elements[0].key, original_population());
    assert_eq!(elements[0].package, config_version::PACKAGE_IDENTITY);
}

#[test]
#[trace("FR-307-AC-1", "FR-307-AC-3")]
fn config_version_export_order_duplicates_and_unknown_items_preserve_results() {
    let package = config_version_package(false);
    let [bump, parent] = selected(&package);
    let baseline = export_bindings(&package, &[bump.clone(), parent.clone()]);
    let (bounds, storage) = limits();
    let node = fsl_semantics::check::structural_node_key(
        "foreign",
        vec![filament_exact::PathSegment::Text("unknown".to_owned())],
        0,
        &bounds,
        &storage,
    )
    .unwrap();
    let unknown = OccurrenceKey::declaration(node, &bounds, &storage).unwrap();
    let mixed = export_bindings(&package, &[parent, unknown.clone(), bump.clone(), bump]);
    assert_eq!(mixed.len(), 4, "every request retains one result");
    assert_eq!(mixed[0], baseline[1]);
    assert_eq!(mixed[1], Err(ExportRefusal::UnknownItem { item: unknown }));
    assert_eq!(mixed[2], baseline[0]);
    assert_eq!(mixed[3], baseline[0]);
    assert!(export_bindings(&package, &[]).is_empty());
}

fn updated_package(fully_bound: bool) -> CheckedPackage {
    let extra = if fully_bound {
        r#"population M::configs to "store::history";
           operation M::ConfigVersion::attemptUpdate to "store::Version::update"
           receiver "store" (n to "count" means Integer, m to "limit" means Integer);"#
    } else {
        ""
    };
    package(&format!(
        r#"post Updated using v on M::ConfigVersion::attemptUpdate {{ true }}
           abstraction A using v {{
             type M::ConfigVersion to "store::Version" {{ version to "number" means Integer; }};
             {extra}
           }}"#
    ))
}

#[test]
#[trace("FR-307-AC-2", "FR-307-AC-5")]
fn updated_export_retains_all_missing_elements_and_complete_frame_binding() {
    let partial = updated_package(false);
    let full = updated_package(true);
    let item = clause_item(&partial, "Updated");
    assert_eq!(clause_item(&full, "Updated"), item);
    let partial_results = export_bindings(&partial, std::slice::from_ref(&item));
    let [Err(refusal)] = partial_results.as_slice() else {
        panic!("Updated must refuse its two missing elements: {partial_results:?}");
    };
    assert_eq!(refusal.code(), Code::MissingDeclaration);
    let missing = unbound_keys(refusal);
    assert_eq!(missing.len(), 2, "unbound keys: {missing:?}");
    assert_eq!(
        missing,
        [
            (&population_key(), fixture::PACKAGE),
            (&operation_key(), fixture::PACKAGE)
        ]
    );
    let full_results = export_bindings(&full, std::slice::from_ref(&item));
    let [Ok(bound)] = full_results.as_slice() else {
        panic!("the complete Updated binding exports: {full_results:?}");
    };
    assert_eq!(bound.item, item);
    assert_eq!(bound.bindings.len(), 3);
    assert_eq!(bound.bindings[0].0, config_key());
    assert_eq!(bound.bindings[1].0, population_key());
    let (AbstractionKey::Frame(key), CheckedBinding::Frame(frame)) = &bound.bindings[2] else {
        panic!("the third binding retains the full frame");
    };
    assert_eq!(key.declaring, declaration("ConfigVersion"));
    assert_eq!(key.operation.as_str(), "attemptUpdate");
    let binding = frame.binding();
    assert_eq!(binding.function.as_str(), "store::Version::update");
    assert_eq!(
        binding.receiver,
        RustReceiver::Parameter(RustParameter::new("store"))
    );
    assert_eq!(binding.parameters.len(), 2);
    assert_eq!(binding.parameters[&name("n")].as_str(), "count");
    assert_eq!(binding.parameters[&name("m")].as_str(), "limit");
    assert!(frame.frame_nodes().is_some());
}
