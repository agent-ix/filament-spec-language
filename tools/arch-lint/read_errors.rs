// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1067: `arch-lint read-errors`, the check that a read refusal that is
//! only a location and a reason uses the shared `LocatedReason`, and that a
//! `match` over a read error names every variant.
//!
//! **Rule 1, shape.** In the packages of [`SHAPE_PACKAGES`], a struct or an
//! enum variant with named fields that are exactly one location (`member`,
//! `path`, `pointer` or `at`) and one reason (`reason` or `message`), each a
//! string, is a finding unless `tools/arch-lint/located-reason.baseline`
//! lists it. The baseline may only shrink: an entry that no longer matches
//! a site fails the check.
//!
//! **Rule 2, no catch-all.** In every production package, a `match` with an
//! arm whose pattern names a type of [`READ_ERRORS`] has no arm that
//! matches everything: `_`, a binding, or `Err(_)` / `Err(binding)`. A
//! binding arm that only hands the value on (`other => other`,
//! `error => Wrapper::Variant(error)`) maps no variant and is accepted. The
//! type is found by name through the file's `use` renames, so a foreign type
//! of the same name under another path (`filament_canonical::ReadError`) is
//! not one of them, and an arm only under `#[test]` or `cfg(test)` is
//! outside production.
//!
//! **Known limits.** Macro bodies are not read, a scrutinee's type is not
//! inferred (only the arm patterns name it), and a type alias of a listed
//! type is not followed.
//!
//! **Failing closed.** An unreadable or unparsable file, an unresolved
//! module, a listed type its file no longer defines, a stale baseline entry
//! and a scan that reads no file each fail the check.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::Command,
};

use ix_trace_rs::implements;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use crate::layering::Policy;
use crate::walk;

/// The packages whose read refusals rule 1 judges.
pub const SHAPE_PACKAGES: [&str; 1] = ["fsl-replay"];

/// The shared type, which is the shape and so is not a finding.
const SHARED: (&str, &str) = (
    "fsl-replay/src/shared_wire/located_reason.rs",
    "LocatedReason",
);

/// The read-error types rule 2 guards, each with the file that defines it.
pub const READ_ERRORS: &[(&str, &str)] = &[
    (
        "AccountingCompositionReadError",
        "fsl-replay/src/outcome/accounting.rs",
    ),
    (
        "AccountingReadError",
        "fsl-replay/src/outcome/accounting.rs",
    ),
    (
        "AnalyzeReadError",
        "fsl-command/src/command/analyze/persisted.rs",
    ),
    (
        "CanonicalValueReadError",
        "fsl-replay/src/spine/run_value.rs",
    ),
    (
        "ClockReadError",
        "fsl-replay/src/refinement/clock_enabled.rs",
    ),
    (
        "DiagnosticReadError",
        "fsl-replay/src/shared_wire/diagnostic.rs",
    ),
    (
        "EvidenceLedgerReadError",
        "fsl-replay/src/spine/clause/correction.rs",
    ),
    ("KeyReadError", "fsl-replay/src/protocol_analysis.rs"),
    (
        "NativeRunReadError",
        "fsl-replay/src/spine/native_result.rs",
    ),
    ("OutcomeReadError", "fsl-replay/src/outcome.rs"),
    (
        "StatisticalBoundReadError",
        "fsl-replay/src/statistical/result_reader.rs",
    ),
    (
        "StatisticalVerdictReadError",
        "fsl-replay/src/statistical/result_reader.rs",
    ),
];

const LOCATIONS: [&str; 4] = ["member", "path", "pointer", "at"];
const REASONS: [&str; 2] = ["reason", "message"];

/// The layers whose packages ship (see `string_errors`).
const PRODUCTION_LAYERS: [&str; 17] = [
    "root",
    "F",
    "I3",
    "1",
    "2",
    "3",
    "3-adapter",
    "4",
    "5",
    "6",
    "A",
    "command",
    "H",
    "P",
    "R",
    "X",
    "product-support",
];
const OTHER_LAYERS: [&str; 3] = ["repository-tool", "acceptance-support", "test-support"];

pub use crate::string_errors::Member;

/// What the check judges: the packages of rule 1, the shared type and the
/// guarded read errors of rule 2, each with its defining file.
#[derive(Clone, Copy, Debug)]
pub struct Rules<'a> {
    /// The packages whose read refusals rule 1 judges.
    pub shape_packages: &'a [&'a str],
    /// The shared type and its file, which is not a rule 1 finding.
    pub shared: (&'a str, &'a str),
    /// The read-error types and their files, for rule 2.
    pub read_errors: &'a [(&'a str, &'a str)],
}

/// The rules this workspace is checked against.
pub const RULES: Rules<'static> = Rules {
    shape_packages: &SHAPE_PACKAGES,
    shared: SHARED,
    read_errors: READ_ERRORS,
};

/// A struct or variant that is only a location and a reason.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Shape {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The type, or `Type::Variant`.
    pub item: String,
    /// The line.
    pub line: usize,
}

impl Shape {
    /// The baseline key of the site: file and item, no line.
    #[must_use]
    pub fn key(&self) -> String {
        format!("{}\t{}", self.file, self.item)
    }
}

/// A catch-all arm in a `match` over a read error.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CatchAll {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The line of the arm.
    pub line: usize,
    /// The listed type an arm of the same `match` names.
    pub names: String,
}

/// What one scan read and found.
#[derive(Debug, Default)]
pub struct Scan {
    /// The production packages scanned.
    pub packages: Vec<String>,
    /// How many source files were read.
    pub files: usize,
    /// Rule 1 sites, in file and line order.
    pub shapes: Vec<Shape>,
    /// Rule 2 findings, in file and line order.
    pub catch_alls: Vec<CatchAll>,
}

fn fail(message: impl Into<Box<str>>) -> Error {
    Error::new(Code::ReadErrors, message)
}

fn tree_error(error: walk::SourceTreeError) -> Error {
    match error {
        walk::SourceTreeError::Io(path, error) => Error::io(&path, error),
        walk::SourceTreeError::Parse(path, error) => Error::source_parse(&path, error),
        walk::SourceTreeError::Unresolved {
            module,
            declared_in,
            expected,
        } => fail(format!(
            "unresolved module `{module}` declared in {declared_in}: no file {}",
            expected.display()
        )),
    }
}

/// The name a path segment stands for in one file, through its renames.
fn resolved(renames: &BTreeMap<String, String>, segment: &syn::PathSegment) -> String {
    let written = segment.ident.to_string();
    renames.get(&written).cloned().unwrap_or(written)
}

fn is_string(ty: &syn::Type) -> bool {
    match ty {
        syn::Type::Reference(reference) => {
            matches!(&*reference.elem, syn::Type::Path(path) if path.path.is_ident("str"))
        }
        syn::Type::Path(path) => path.path.segments.last().is_some_and(|last| {
            last.ident == "String"
                || (last.ident == "Box"
                    && matches!(
                        &last.arguments,
                        syn::PathArguments::AngleBracketed(arguments)
                            if matches!(
                                arguments.args.first(),
                                Some(syn::GenericArgument::Type(syn::Type::Path(inner)))
                                    if inner.path.is_ident("str")
                            )
                    ))
        }),
        _ => false,
    }
}

/// Whether `fields` are exactly one string location and one string reason.
fn located_reason(fields: &syn::Fields) -> bool {
    let syn::Fields::Named(named) = fields else {
        return false;
    };
    if named.named.len() != 2 {
        return false;
    }
    let names: Vec<(String, bool)> = named
        .named
        .iter()
        .map(|field| {
            (
                field
                    .ident
                    .as_ref()
                    .map(ToString::to_string)
                    .unwrap_or_default(),
                is_string(&field.ty),
            )
        })
        .collect();
    let has = |set: &[&str]| {
        names
            .iter()
            .any(|(name, string)| *string && set.contains(&name.as_str()))
    };
    has(&LOCATIONS) && has(&REASONS)
}

/// The rule 1 sites of one item.
fn shapes_of(rules: &Rules<'_>, file: &str, item: &syn::Item, out: &mut Vec<Shape>) {
    match item {
        syn::Item::Struct(item)
            if located_reason(&item.fields)
                && (file, item.ident.to_string().as_str()) != rules.shared =>
        {
            out.push(Shape {
                file: file.to_owned(),
                item: item.ident.to_string(),
                line: item.ident.span().start().line,
            });
        }
        syn::Item::Enum(item) => {
            for variant in &item.variants {
                if located_reason(&variant.fields) && !walk::test_only(&variant.attrs) {
                    out.push(Shape {
                        file: file.to_owned(),
                        item: format!("{}::{}", item.ident, variant.ident),
                        line: variant.ident.span().start().line,
                    });
                }
            }
        }
        _ => {}
    }
}

/// The listed type names a pattern mentions.
struct Mentions<'a> {
    listed: &'a [(&'a str, &'a str)],
    renames: &'a BTreeMap<String, String>,
    found: Option<String>,
}

impl<'ast> Visit<'ast> for Mentions<'_> {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        // Only the first segment can be a `use` rename.
        for (index, segment) in path.segments.iter().enumerate() {
            let name = if index == 0 {
                resolved(self.renames, segment)
            } else {
                segment.ident.to_string()
            };
            if self.found.is_none() && self.listed.iter().any(|(listed, _)| *listed == name) {
                self.found = Some(name);
            }
        }
        syn::visit::visit_path(self, path);
    }
}

/// Whether a pattern matches every value of its type.
fn catches_all(pattern: &syn::Pat) -> bool {
    match pattern {
        syn::Pat::Wild(_) => true,
        syn::Pat::Ident(ident) => {
            ident.subpat.is_none()
                && ident
                    .ident
                    .to_string()
                    .chars()
                    .next()
                    .is_some_and(|first| first == '_' || first.is_lowercase())
        }
        syn::Pat::Paren(inner) => catches_all(&inner.pat),
        syn::Pat::Reference(inner) => catches_all(&inner.pat),
        syn::Pat::Or(or) => or.cases.iter().any(catches_all),
        syn::Pat::TupleStruct(tuple) => {
            tuple.path.is_ident("Err") && tuple.elems.len() == 1 && catches_all(&tuple.elems[0])
        }
        _ => false,
    }
}

/// Whether `arm` hands its binding on unchanged, as `other => other` or
/// `error => Wrapper::Variant(error)`: no variant is mapped to anything.
fn forwards(arm: &syn::Arm) -> bool {
    let syn::Pat::Ident(binding) = &arm.pat else {
        return false;
    };
    let is_binding = |expr: &syn::Expr| matches!(expr, syn::Expr::Path(path) if path.path.is_ident(&binding.ident));
    match &*arm.body {
        body if is_binding(body) => true,
        syn::Expr::Call(call) => {
            call.args.len() == 1
                && is_binding(&call.args[0])
                && matches!(
                    &*call.func,
                    syn::Expr::Path(path) if path.path.segments.last().is_some_and(
                        |last| last.ident.to_string().starts_with(char::is_uppercase)
                    )
                )
        }
        _ => false,
    }
}

/// Finds rule 2 violations in one file's items.
struct Matches<'a> {
    listed: &'a [(&'a str, &'a str)],
    file: &'a str,
    renames: &'a BTreeMap<String, String>,
    out: &'a mut Vec<CatchAll>,
}

impl<'ast> Visit<'ast> for Matches<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !walk::item_attributes(item).is_some_and(walk::test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_impl_item(&mut self, item: &'ast syn::ImplItem) {
        let attributes = match item {
            syn::ImplItem::Const(item) => &item.attrs,
            syn::ImplItem::Fn(item) => &item.attrs,
            syn::ImplItem::Type(item) => &item.attrs,
            _ => return,
        };
        if !walk::test_only(attributes) {
            syn::visit::visit_impl_item(self, item);
        }
    }

    fn visit_trait_item(&mut self, item: &'ast syn::TraitItem) {
        let attributes = match item {
            syn::TraitItem::Const(item) => &item.attrs,
            syn::TraitItem::Fn(item) => &item.attrs,
            syn::TraitItem::Type(item) => &item.attrs,
            _ => return,
        };
        if !walk::test_only(attributes) {
            syn::visit::visit_trait_item(self, item);
        }
    }

    fn visit_expr_block(&mut self, block: &'ast syn::ExprBlock) {
        if !walk::test_only(&block.attrs) {
            syn::visit::visit_expr_block(self, block);
        }
    }

    fn visit_expr_match(&mut self, matched: &'ast syn::ExprMatch) {
        if !walk::test_only(&matched.attrs) {
            let mut mentions = Mentions {
                listed: self.listed,
                renames: self.renames,
                found: None,
            };
            for arm in &matched.arms {
                mentions.visit_pat(&arm.pat);
            }
            if let Some(names) = mentions.found {
                for arm in &matched.arms {
                    if arm.guard.is_none() && catches_all(&arm.pat) && !forwards(arm) {
                        self.out.push(CatchAll {
                            file: self.file.to_owned(),
                            line: arm.pat.span().start().line,
                            names: names.clone(),
                        });
                    }
                }
            }
        }
        syn::visit::visit_expr_match(self, matched);
    }
}

/// The struct and enum names an item list defines, by file.
fn definitions(tree: &walk::SourceTree) -> BTreeSet<(String, String)> {
    let mut defined = BTreeSet::new();
    for (source, item) in &tree.items {
        let name = match item {
            syn::Item::Struct(item) => item.ident.to_string(),
            syn::Item::Enum(item) => item.ident.to_string(),
            _ => continue,
        };
        defined.insert((tree.files[*source].name.clone(), name));
    }
    defined
}

/// Scan the production packages among `members`, whose sources lie under
/// `root`, as `policy` classes them.
///
/// # Errors
///
/// A member without a policy row or with an unknown layer, an unreadable or
/// unparsable source, an unresolved module, a listed type its file does not
/// define, and a scan that reads no file.
#[implements("FR-1067-AC-1", "FR-1067-AC-4", "FR-356-AC-10")]
pub fn scan(root: &Path, policy: &Policy, members: &[Member], rules: &Rules<'_>) -> Result<Scan> {
    let mut scan = Scan::default();
    let mut defined = BTreeSet::new();
    for member in members {
        let layer = policy.layer(&member.name).ok_or_else(|| {
            fail(format!(
                "{}: workspace package has no layering policy",
                member.name
            ))
        })?;
        if OTHER_LAYERS.contains(&layer) {
            continue;
        }
        if !PRODUCTION_LAYERS.contains(&layer) {
            return Err(fail(format!("{}: unknown layer {layer}", member.name)));
        }
        scan.packages.push(member.name.clone());
        let mut tree = walk::SourceTree::default();
        for target in &member.roots {
            walk::read_source_tree(root, target, &mut tree).map_err(tree_error)?;
        }
        scan.files += tree.files.len();
        defined.extend(definitions(&tree));
        let judged = rules.shape_packages.contains(&member.name.as_str());
        for (source, item) in &tree.items {
            let file = &tree.files[*source];
            Matches {
                listed: rules.read_errors,
                file: &file.name,
                renames: &file.renames,
                out: &mut scan.catch_alls,
            }
            .visit_item(item);
            if judged && !walk::item_attributes(item).is_some_and(walk::test_only) {
                shapes_of(rules, &file.name, item, &mut scan.shapes);
            }
        }
    }
    if scan.files == 0 {
        return Err(fail("no production source file was read"));
    }
    for (name, file) in rules.read_errors {
        if !defined.contains(&((*file).to_owned(), (*name).to_owned())) {
            return Err(fail(format!(
                "the read-error type `{name}` is no longer defined in {file}: update READ_ERRORS"
            )));
        }
    }
    scan.shapes.sort();
    scan.shapes.dedup();
    scan.catch_alls.sort();
    scan.catch_alls.dedup();
    Ok(scan)
}

/// The sites of `baseline`, one `file<TAB>item` per line; `#` lines and
/// blank lines are comments.
fn baseline_keys(baseline: &str) -> BTreeSet<String> {
    baseline
        .lines()
        .map(str::trim_end)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_owned)
        .collect()
}

/// The verdict of `scan` against `baseline`.
#[derive(Debug, Default)]
pub struct Verdict {
    /// Rule 1 sites the baseline does not list.
    pub new_shapes: Vec<Shape>,
    /// Baseline entries that no site matches any more.
    pub stale: Vec<String>,
    /// Rule 2 findings.
    pub catch_alls: Vec<CatchAll>,
}

impl Verdict {
    /// Whether nothing is reported.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.new_shapes.is_empty() && self.stale.is_empty() && self.catch_alls.is_empty()
    }
}

/// Judge `scan` against the shrink-only `baseline`.
#[implements("FR-1067-AC-2", "FR-1067-AC-3")]
#[must_use]
pub fn judge(scan: &Scan, baseline: &str) -> Verdict {
    let listed = baseline_keys(baseline);
    let present: BTreeSet<String> = scan.shapes.iter().map(Shape::key).collect();
    Verdict {
        new_shapes: scan
            .shapes
            .iter()
            .filter(|shape| !listed.contains(&shape.key()))
            .cloned()
            .collect(),
        stale: listed.difference(&present).cloned().collect(),
        catch_alls: scan.catch_alls.clone(),
    }
}

/// The workspace members of the manifest at `root`.
fn members(root: &Path) -> Result<Vec<Member>> {
    let manifest = root.join("Cargo.toml");
    let output = Command::new("cargo")
        .args([
            "metadata",
            "--format-version=1",
            "--no-deps",
            "--offline",
            "--locked",
        ])
        .arg("--manifest-path")
        .arg(&manifest)
        .output()
        .map_err(|error| Error::io(&manifest, error))?;
    if !output.status.success() {
        return Err(Error::new(
            Code::CargoMetadata,
            String::from_utf8_lossy(&output.stderr).into_owned(),
        ));
    }
    let metadata: serde_json::Value = serde_json::from_slice(&output.stdout)
        .map_err(|error| Error::new(Code::InvalidMetadata, error.to_string()))?;
    let malformed = || Error::new(Code::InvalidMetadata, "unexpected cargo metadata shape");
    let mut members = Vec::new();
    for package in metadata["packages"].as_array().ok_or_else(malformed)? {
        let name = package["name"].as_str().ok_or_else(malformed)?;
        let mut roots = Vec::new();
        for target in package["targets"].as_array().ok_or_else(malformed)? {
            let ships = target["kind"]
                .as_array()
                .ok_or_else(malformed)?
                .iter()
                .any(|kind| {
                    !matches!(
                        kind.as_str(),
                        Some("test" | "bench" | "example" | "custom-build")
                    )
                });
            if ships {
                roots.push(target["src_path"].as_str().ok_or_else(malformed)?.into());
            }
        }
        members.push(Member {
            name: name.to_owned(),
            roots,
        });
    }
    Ok(members)
}

/// The shrink-only baseline of rule 1, relative to the workspace root.
pub const BASELINE: &str = "tools/arch-lint/located-reason.baseline";

/// FR-1067 over the workspace at `root`: the report and whether it passed.
///
/// # Errors
///
/// Those of [`scan`], an unreadable baseline, and a failing `cargo metadata`.
#[implements("FR-1067-AC-1")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let root = fs::canonicalize(root).map_err(|error| Error::io(root, error))?;
    let policy = Policy::load(&root)?;
    let baseline_path = root.join(BASELINE);
    let baseline =
        fs::read_to_string(&baseline_path).map_err(|error| Error::io(&baseline_path, error))?;
    let scan = scan(&root, &policy, &members(&root)?, &RULES)?;
    let verdict = judge(&scan, &baseline);
    let mut report = format!(
        "FR-1067 read errors: {} production packages, {} files\n",
        scan.packages.len(),
        scan.files
    );
    for shape in &verdict.new_shapes {
        report.push_str(&format!(
            "  {}:{}: `{}` is only a location and a reason: use LocatedReason\n",
            shape.file, shape.line, shape.item
        ));
    }
    for stale in &verdict.stale {
        report.push_str(&format!(
            "  {BASELINE}: `{}` no longer matches a site: remove it\n",
            stale.replace('\t', " ")
        ));
    }
    for found in &verdict.catch_alls {
        report.push_str(&format!(
            "  {}:{}: catch-all arm in a match over `{}`\n",
            found.file, found.line, found.names
        ));
    }
    let passed = verdict.passed();
    report.push_str(if passed {
        "  PASS: read errors are shaped and matched exhaustively\n"
    } else {
        "  FAIL\n"
    });
    Ok((report, passed))
}
