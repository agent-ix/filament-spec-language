// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-045 D-5: keep completed identifier families out of public string positions.

use std::path::Path;

use serde::Deserialize;
use syn::visit::Visit;

use crate::{Error, Outcome, Result};

#[derive(Debug, Deserialize)]
struct Inventory {
    families: Vec<Family>,
}

#[derive(Debug, Deserialize)]
struct Family {
    name: String,
    fields: Vec<String>,
    remaining: Vec<String>,
    excluded: Vec<String>,
}

struct PublicPositions<'a> {
    file: &'a str,
    family: &'a Family,
    violations: Vec<String>,
    public_trait: bool,
    owner: String,
    impl_owner: Option<String>,
    trait_owner: Option<String>,
}

impl PublicPositions<'_> {
    fn matches_position(&self, name: &str) -> bool {
        self.family.fields.iter().any(|pattern| {
            pattern == name
                || pattern
                    .strip_prefix("*_")
                    .is_some_and(|suffix| name.ends_with(suffix))
                || pattern
                    .strip_suffix("_*")
                    .is_some_and(|prefix| name.starts_with(prefix))
        })
    }

    fn check(&mut self, name: &str, ty: &syn::Type, kind: &str) {
        if self.matches_position(name) && contains_string_type(ty) {
            self.violations
                .push(format!("{}::{}::{name} ({kind})", self.file, self.owner));
        }
    }
}

fn contains_string_type(ty: &syn::Type) -> bool {
    struct Strings(bool);
    impl<'ast> Visit<'ast> for Strings {
        fn visit_type_path(&mut self, ty: &'ast syn::TypePath) {
            let Some(segment) = ty.path.segments.last() else {
                return;
            };
            match segment.ident.to_string().as_str() {
                "String" | "str" => {
                    self.0 = true;
                    return;
                }
                "Cow" => {
                    if let syn::PathArguments::AngleBracketed(args) = &segment.arguments {
                        self.0 |= args.args.iter().any(|argument| {
                            matches!(argument, syn::GenericArgument::Type(syn::Type::Path(path)) if path.path.is_ident("str"))
                        });
                    }
                    return;
                }
                "BTreeMap" | "HashMap" | "IndexMap" | "BTreeSet" | "HashSet" => {
                    if let syn::PathArguments::AngleBracketed(args) = &segment.arguments {
                        if let Some(syn::GenericArgument::Type(key)) = args.args.first() {
                            self.visit_type(key);
                        }
                    }
                    return;
                }
                _ => {}
            }
            syn::visit::visit_type_path(self, ty);
        }
    }
    let mut strings = Strings(false);
    strings.visit_type(ty);
    strings.0
}

impl<'ast> Visit<'ast> for PublicPositions<'_> {
    fn visit_item_struct(&mut self, item: &'ast syn::ItemStruct) {
        if matches!(item.vis, syn::Visibility::Public(_)) {
            let previous = std::mem::replace(&mut self.owner, format!("struct::{}", item.ident));
            for field in &item.fields {
                if matches!(field.vis, syn::Visibility::Public(_)) {
                    if let Some(name) = &field.ident {
                        self.check(&name.to_string(), &field.ty, "field");
                    }
                }
            }
            self.owner = previous;
        }
        syn::visit::visit_item_struct(self, item);
    }

    fn visit_item_enum(&mut self, item: &'ast syn::ItemEnum) {
        if matches!(item.vis, syn::Visibility::Public(_)) {
            let previous = std::mem::replace(&mut self.owner, format!("enum::{}", item.ident));
            for variant in &item.variants {
                let previous_variant = std::mem::replace(
                    &mut self.owner,
                    format!("enum::{}::variant::{}", item.ident, variant.ident),
                );
                for field in &variant.fields {
                    if let Some(name) = &field.ident {
                        self.check(&name.to_string(), &field.ty, "field");
                    }
                }
                self.owner = previous_variant;
            }
            self.owner = previous;
        }
        syn::visit::visit_item_enum(self, item);
    }

    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if matches!(item.vis, syn::Visibility::Public(_)) {
            let previous = std::mem::replace(&mut self.owner, format!("fn::{}", item.sig.ident));
            self.signature(&item.sig);
            self.owner = previous;
        }
        syn::visit::visit_item_fn(self, item);
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if matches!(item.vis, syn::Visibility::Public(_)) {
            let previous = std::mem::replace(
                &mut self.owner,
                format!(
                    "impl::{}::method::{}",
                    self.impl_owner.as_deref().unwrap_or("?"),
                    item.sig.ident
                ),
            );
            self.signature(&item.sig);
            self.owner = previous;
        }
        syn::visit::visit_impl_item_fn(self, item);
    }

    fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
        if self.public_trait {
            let previous = std::mem::replace(
                &mut self.owner,
                format!(
                    "trait::{}::method::{}",
                    self.trait_owner.as_deref().unwrap_or("?"),
                    item.sig.ident
                ),
            );
            self.signature(&item.sig);
            self.owner = previous;
        }
        syn::visit::visit_trait_item_fn(self, item);
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let previous = self.impl_owner.replace(type_name(&item.self_ty));
        syn::visit::visit_item_impl(self, item);
        self.impl_owner = previous;
    }

    fn visit_item_trait(&mut self, item: &'ast syn::ItemTrait) {
        let was_public = self.public_trait;
        let previous_owner = self.trait_owner.replace(item.ident.to_string());
        self.public_trait = matches!(item.vis, syn::Visibility::Public(_));
        syn::visit::visit_item_trait(self, item);
        self.public_trait = was_public;
        self.trait_owner = previous_owner;
    }
}

fn type_name(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(path) => path
            .path
            .segments
            .iter()
            .map(|segment| segment.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        _ => "unknown".to_owned(),
    }
}

impl PublicPositions<'_> {
    fn signature(&mut self, sig: &syn::Signature) {
        for input in &sig.inputs {
            if let syn::FnArg::Typed(argument) = input {
                if let syn::Pat::Ident(name) = &*argument.pat {
                    self.check(&name.ident.to_string(), &argument.ty, "parameter");
                }
            }
        }
        if let syn::ReturnType::Type(_, ty) = &sig.output {
            self.check(&sig.ident.to_string(), ty, "return type");
        }
    }
}

fn check_workspace(workspace: &Path) -> Result<Vec<String>> {
    let table = std::fs::read_to_string(workspace.join("spec/architecture/typed-identifiers.toml"))
        .map_err(|error| Error::TypedIdentifiers(error.to_string()))?;
    let inventory: Inventory =
        toml::from_str(&table).map_err(|error| Error::TypedIdentifiers(error.to_string()))?;
    let dirs = [
        "fsl-foundation/src",
        "fsl-package/src",
        "fsl-semantics/src",
        "fsl-semantics-library/src",
        "fsl-semantics-check/src",
        "fsl-replay/src",
        "fsl-replay-base/src",
        "fsl-replay-spine/src",
        "fsl-replay-certificate-check/src",
        "fsl-replay-engine/src",
        "fsl-replay-clause/src",
        "fsl-replay-settle/src",
        "fsl-replay-outcome/src",
        "fsl-replay-planner/src",
        "fsl-eval/src",
        "fsl-jit/src",
        "fsl-bench/src",
        "fsl-conformance/src",
        "fsl-command/src",
        "fsl-analyze/src",
        "fsl-qualification/src",
    ];
    // Keep the shipped-file and cfg(test) boundary identical to typestate_scan.
    let files = arch_lint::typestate_scan::shipped_files(workspace, &dirs)
        .map_err(|error| Error::TypedIdentifiers(error.to_string()))?;
    let mut violations = Vec::new();
    for family in &inventory.families {
        let mut family_hits = Vec::new();
        for (file, ast) in &files {
            let mut scan = PublicPositions {
                file,
                family,
                violations: Vec::new(),
                public_trait: false,
                owner: "root".to_owned(),
                impl_owner: None,
                trait_owner: None,
            };
            scan.visit_file(ast);
            family_hits.extend(scan.violations);
        }
        violations.extend(compare_inventory(
            family,
            &family_hits,
            origin_positions(&family.name),
        ));
    }
    Ok(violations)
}

/// The PR1 population positions. The editable TOML inventory may only shrink
/// from this fixed origin list; adding a new public string position requires
/// an explicit guard change.
const POPULATION_ORIGIN_POSITIONS: &[&str] = &[
    "fsl-analyze/src/analyze/document.rs::enum::UniverseRefusal::variant::Incomplete::population (field)",
    "fsl-analyze/src/analyze/document.rs::struct::AmbiguousSourcePopulation::population (field)",
    "fsl-analyze/src/analyze/document.rs::struct::ReferenceSelection::population (field)",
    "fsl-replay-certificate-check/src/model_check/replay/native_wire.rs::impl::NativeProtocolPrefixView::method::recording_reference::population (parameter)",
    "fsl-replay/src/outcome.rs::struct::DocumentObjectLocus::population (field)",
    "fsl-replay/src/protocol_analysis/native_prefix.rs::impl::ProducerNativeProtocolPrefixView::method::recording_reference::population (parameter)",
    "fsl-replay/src/refinement_query.rs::impl::RefinementUniverse::method::for_population::population (parameter)",
    "fsl-replay/src/spine/clause.rs::enum::ClauseArgumentValue::variant::Reference::population (field)",
    "fsl-replay/src/spine/clause/temporal.rs::struct::OverObject::population (field)",
    "fsl-replay/src/spine/native_result/wire/locus.rs::struct::DocumentObject::population (field)",
    "fsl-replay/src/spine/request.rs::struct::ObjectReferenceWire::population (field)",
    "fsl-replay/src/spine/request.rs::struct::TemporalObjectWire::population (field)",
    "fsl-replay/src/target.rs::struct::ReplayOverBinding::population (field)",
    "fsl-bench/src/world.rs::struct::Model::population (field)",
    "fsl-eval/src/temporal/evidence/request.rs::struct::EvidenceRef::population (field)",
    "fsl-eval/src/value/expression/causes.rs::struct::OnlyNotOneCause::population (field)",
    "fsl-qualification/src/matrix.rs::struct::MonitorInput::population (field)",
    "fsl-semantics-check/src/check/refinement.rs::enum::RefinementCause::variant::PopulationBound::population (field)",
];

fn origin_positions(family: &str) -> &'static [&'static str] {
    match family {
        "population" => POPULATION_ORIGIN_POSITIONS,
        _ => &[],
    }
}

fn compare_inventory(family: &Family, hits: &[String], origin: &[&str]) -> Vec<String> {
    let expected: std::collections::BTreeSet<_> = family
        .remaining
        .iter()
        .chain(family.excluded.iter())
        .filter_map(|entry| inventory_path(entry.as_str()))
        .collect();
    let origin: std::collections::BTreeSet<_> =
        origin.iter().map(|site| (*site).to_owned()).collect();
    let actual: std::collections::BTreeSet<_> = hits.iter().cloned().collect();
    let mut violations = Vec::new();
    for site in expected.difference(&origin) {
        violations.push(format!(
            "{} inventory adds a position beyond its origin: {site}",
            family.name
        ));
    }
    for site in actual.difference(&expected) {
        violations.push(format!(
            "{} family has an unlisted string position: {site}",
            family.name
        ));
    }
    for site in expected.difference(&actual) {
        violations.push(format!("{} inventory entry is stale: {site}", family.name));
    }
    for entry in family.remaining.iter().chain(family.excluded.iter()) {
        if inventory_path(entry.as_str()).is_none() {
            violations.push(format!(
                "{} inventory entry must be `path | reason`: {entry}",
                family.name
            ));
        }
    }
    violations
}

fn inventory_path(entry: &str) -> Option<String> {
    entry.split_once(" | ").and_then(|(path, reason)| {
        (!path.is_empty() && !reason.trim().is_empty()).then(|| path.to_owned())
    })
}

/// Run `cargo xtask typed-identifiers` over this workspace.
pub fn run(workspace: &Path) -> Result<Outcome> {
    let violations = check_workspace(workspace)?;
    if violations.is_empty() {
        Ok(Outcome::success(
            "typed identifiers: population family clear\n".into(),
        ))
    } else {
        Ok(Outcome {
            stdout: format!("typed identifiers: failed\n{}\n", violations.join("\n")),
            code: 1,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{compare_inventory, Family, PublicPositions};
    use syn::visit::Visit;

    const TEST_ORIGIN: &[&str] = &[
        "replay.rs::Replay::population (field)",
        "fixture.rs::Fixture::population (field)",
    ];

    #[test]
    fn rejects_public_string_population_parameter() {
        let family = Family {
            name: "population".into(),
            fields: vec!["population".into()],
            remaining: vec![],
            excluded: vec![],
        };
        let ast =
            syn::parse_file("pub fn population_size(population: String) -> usize { 0 }").unwrap();
        let mut scan = PublicPositions {
            file: "fixture.rs",
            family: &family,
            violations: vec![],
            public_trait: false,
            owner: "root".into(),
            impl_owner: None,
            trait_owner: None,
        };
        scan.visit_file(&ast);
        assert_eq!(scan.violations.len(), 1);
    }

    #[test]
    fn allows_population_key_reference_and_pub_crate_parameter() {
        let family = Family {
            name: "population".into(),
            fields: vec!["population".into()],
            remaining: vec![],
            excluded: vec![],
        };
        let ast = syn::parse_file(
            "pub fn typed(population: &PopulationKey) {} pub(crate) fn internal(population: String) {}",
        )
        .unwrap();
        let mut scan = PublicPositions {
            file: "fixture.rs",
            family: &family,
            violations: vec![],
            public_trait: false,
            owner: "root".into(),
            impl_owner: None,
            trait_owner: None,
        };
        scan.visit_file(&ast);
        assert!(scan.violations.is_empty());
    }

    #[test]
    fn checks_only_exposed_fields_and_map_keys() {
        let family = Family {
            name: "population".into(),
            fields: vec![
                "population".into(),
                "populations".into(),
                "population_*".into(),
            ],
            remaining: vec![],
            excluded: vec![],
        };
        let ast = syn::parse_file(
            "pub struct Public { pub(crate) population: String, pub populations: std::collections::BTreeMap<PopulationKey, String>, pub population_index: Option<std::collections::BTreeMap<PopulationKey, String>> }",
        )
        .unwrap();
        let mut scan = PublicPositions {
            file: "fixture.rs",
            family: &family,
            violations: vec![],
            public_trait: false,
            owner: "root".into(),
            impl_owner: None,
            trait_owner: None,
        };
        scan.visit_file(&ast);
        assert!(scan.violations.is_empty());
    }

    #[test]
    fn rejects_string_map_keys_without_rejecting_map_values() {
        let family = Family {
            name: "population".into(),
            fields: vec!["populations".into(), "population_*".into()],
            remaining: vec![],
            excluded: vec![],
        };
        let ast = syn::parse_file(
            "pub struct Public { pub populations: std::collections::BTreeMap<String, PopulationKey>, pub population_index: Option<std::collections::BTreeMap<PopulationKey, String>> }",
        )
        .unwrap();
        let mut scan = PublicPositions {
            file: "fixture.rs",
            family: &family,
            violations: vec![],
            public_trait: false,
            owner: "root".into(),
            impl_owner: None,
            trait_owner: None,
        };
        scan.visit_file(&ast);
        assert_eq!(scan.violations.len(), 1);
        assert!(scan.violations[0].contains("populations (field)"));
    }

    fn inventory_family() -> Family {
        Family {
            name: "population".into(),
            fields: vec!["population".into()],
            remaining: vec![
                "replay.rs::Replay::population (field) | deferred replay identity".into(),
            ],
            excluded: vec!["fixture.rs::Fixture::population (field) | fixture display text".into()],
        }
    }

    #[test]
    fn accepts_exact_remaining_and_excluded_inventory_hits() {
        let family = inventory_family();
        let hits = [
            "replay.rs::Replay::population (field)".to_owned(),
            "fixture.rs::Fixture::population (field)".to_owned(),
        ];
        assert!(compare_inventory(&family, &hits, TEST_ORIGIN).is_empty());
    }

    #[test]
    fn rejects_unlisted_inventory_hits() {
        let family = inventory_family();
        let hits = ["new.rs::New::population (field)".to_owned()];
        let errors = compare_inventory(&family, &hits, TEST_ORIGIN);
        assert_eq!(errors.len(), 3); // one new hit and two stale entries
        assert!(errors
            .iter()
            .any(|error| error.contains("unlisted string position")));
    }

    #[test]
    fn rejects_stale_inventory_hits() {
        let family = inventory_family();
        let hits = ["replay.rs::Replay::population (field)".to_owned()];
        let errors = compare_inventory(&family, &hits, TEST_ORIGIN);
        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("inventory entry is stale"));
    }

    #[test]
    fn rejects_added_inventory_rows() {
        let mut family = inventory_family();
        family
            .remaining
            .push("new.rs::New::population (field) | newly approved identity".into());
        let hits = [
            "replay.rs::Replay::population (field)".to_owned(),
            "fixture.rs::Fixture::population (field)".to_owned(),
            "new.rs::New::population (field)".to_owned(),
        ];

        let errors = compare_inventory(&family, &hits, TEST_ORIGIN);
        assert_eq!(errors.len(), 1);
        assert!(errors[0].contains("inventory adds a position beyond its origin"));
    }

    #[test]
    fn checks_public_trait_string_positions_only() {
        let family = Family {
            name: "population".into(),
            fields: vec!["population".into()],
            remaining: vec![],
            excluded: vec![],
        };
        let ast = syn::parse_file(
            "pub trait Public { fn population(&self, population: std::borrow::Cow<'_, str>); fn population(&self, population: std::borrow::Cow<'_, String>); } trait Private { fn population(population: String); }",
        )
        .unwrap();
        let mut scan = PublicPositions {
            file: "fixture.rs",
            family: &family,
            violations: vec![],
            public_trait: false,
            owner: "root".into(),
            impl_owner: None,
            trait_owner: None,
        };
        scan.visit_file(&ast);
        assert_eq!(scan.violations.len(), 1);
        assert!(scan.violations[0].contains("population (parameter)"));
    }
}
