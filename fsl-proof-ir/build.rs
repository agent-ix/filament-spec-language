// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generate the closed operation vocabulary from its published owner.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use filament_verification_contracts::operation_catalog::CHECKED_OPERATION_CATALOG_V1;
use serde::Deserialize;

#[derive(Deserialize)]
struct Catalog {
    version: String,
    operations: Vec<Operation>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Operation {
    identity: String,
    operator: String,
    operands: Vec<String>,
    rest: Option<String>,
    result: String,
    laws: Vec<String>,
    mode: Option<String>,
    member: Option<String>,
    constraints: Vec<Constraint>,
    leaves: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Constraint {
    kind: String,
    #[serde(default)]
    operands: Vec<u32>,
    family: Option<String>,
}

fn main() {
    println!("cargo:rerun-if-changed=catalog-recipes.txt");
    let catalog: Catalog =
        serde_json::from_str(CHECKED_OPERATION_CATALOG_V1).expect("the published catalog parses");
    assert_eq!(catalog.version, "filament.checked-operation-catalog/v1");
    let mut recipes = BTreeMap::new();
    for line in include_str!("catalog-recipes.txt")
        .lines()
        .filter(|line| !line.starts_with("//"))
    {
        let (identity, recipe) = line
            .split_once(' ')
            .expect("exact identity and semantic recipe");
        assert!(
            recipes.insert(identity, recipe).is_none(),
            "duplicate recipe for {identity}"
        );
    }
    let mut variants = BTreeSet::new();
    let entries: Vec<_> = catalog
        .operations
        .iter()
        .map(|operation| {
            let identity = &operation.identity;
            let variant = variant(identity);
            assert!(
                variants.insert(variant.clone()),
                "colliding operation variant {variant}"
            );
            let recipe = recipes
                .remove(identity.as_str())
                .unwrap_or_else(|| panic!("no semantic recipe in ADR-005 §5.3 for {identity}"));
            (operation, variant, recipe)
        })
        .collect();
    assert!(
        recipes.is_empty(),
        "recipes for unpublished operations: {recipes:?}"
    );
    let source = generate(&entries);
    let output = PathBuf::from(std::env::var_os("OUT_DIR").expect("Cargo output directory"));
    std::fs::write(output.join("catalog.rs"), source).expect("write generated catalog interfaces");
}

fn variant(identity: &str) -> String {
    let mut name = String::new();
    let suffix = identity
        .strip_prefix("filament.op.")
        .expect("checked operation prefix");
    for word in suffix.split(|character: char| !character.is_ascii_alphanumeric()) {
        let mut characters = word.chars();
        let first = characters
            .next()
            .expect("nonempty operation identifier component");
        name.push(first.to_ascii_uppercase());
        name.extend(characters);
    }
    name
}

fn generate(entries: &[(&Operation, String, &str)]) -> String {
    let mut source = String::new();
    writeln!(
        source,
        "/// One exact identity from the published checked operation catalog."
    )
    .unwrap();
    writeln!(
        source,
        "#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]"
    )
    .unwrap();
    writeln!(source, "#[repr(u16)] pub enum OperationId {{").unwrap();
    for (operation, name, _) in entries {
        writeln!(source, "    /// `{}`.", operation.identity).unwrap();
        writeln!(source, "    {name},").unwrap();
    }
    writeln!(source, "}}").unwrap();
    writeln!(source, "impl OperationId {{").unwrap();
    writeln!(source, "/// Every published operation, in catalog order.").unwrap();
    writeln!(source, "pub const ALL: [Self; {}] = [", entries.len()).unwrap();
    for (_, name, _) in entries {
        writeln!(source, "    Self::{name},").unwrap();
    }
    writeln!(source, "];").unwrap();
    writeln!(
        source,
        "/// Resolve an exact checked identity at the catalog boundary."
    )
    .unwrap();
    writeln!(
        source,
        "pub fn from_identity(identity: &str) -> Option<Self> {{ match identity {{"
    )
    .unwrap();
    for (operation, name, _) in entries {
        writeln!(
            source,
            "    {:?} => Some(Self::{name}),",
            operation.identity
        )
        .unwrap();
    }
    writeln!(source, "    _ => None, }} }}").unwrap();
    writeln!(source, "/// The closed semantic recipe for this operation.").unwrap();
    writeln!(
        source,
        "pub const fn recipe(self) -> Recipe {{ match self {{"
    )
    .unwrap();
    for (_, name, recipe) in entries {
        writeln!(source, "    Self::{name} => Recipe::{recipe},").unwrap();
    }
    writeln!(source, "}} }}").unwrap();
    writeln!(
        source,
        "/// The immutable published signature for this operation."
    )
    .unwrap();
    writeln!(
        source,
        "pub const fn signature(self) -> &'static Signature {{ &SIGNATURES[self as usize] }}"
    )
    .unwrap();
    writeln!(source, "}}").unwrap();
    writeln!(
        source,
        "static SIGNATURES: [Signature; {}] = [",
        entries.len()
    )
    .unwrap();
    for (operation, _, _) in entries {
        write_signature(&mut source, operation);
    }
    writeln!(source, "];").unwrap();
    source
}

fn write_signature(source: &mut String, operation: &Operation) {
    writeln!(
        source,
        "Signature {{ identity: {:?}, operator: {:?},",
        operation.identity, operation.operator
    )
    .unwrap();
    writeln!(
        source,
        "    operands: &{:?}, rest: {:?}, result: {:?},",
        operation.operands,
        operation.rest.as_deref(),
        operation.result
    )
    .unwrap();
    writeln!(
        source,
        "    laws: &{:?}, mode: {:?}, member: {:?}, leaves: {:?}, constraints: &[",
        operation.laws,
        operation.mode.as_deref(),
        operation.member.as_deref(),
        operation.leaves.as_deref()
    )
    .unwrap();
    for constraint in &operation.constraints {
        writeln!(
            source,
            "        SignatureConstraint {{ kind: {:?}, operands: &{:?}, family: {:?} }},",
            constraint.kind,
            constraint.operands,
            constraint.family.as_deref()
        )
        .unwrap();
    }
    writeln!(source, "    ], }},").unwrap();
}
