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
//! Inside an `impl` of a listed type, `Self::Variant` names it. A file that
//! imports the variants with `use Type::*` has its bare variant names read as
//! that type.
//!
//! **Known limits.** Macro bodies are not read, a scrutinee's type is not
//! inferred (only the arm patterns name it), a type alias of a listed type is
//! not followed, a `use` rename is read file-wide and not by scope, and rule 1
//! does not report a tuple struct of two strings or a field of type
//! `Cow<str>` or `Rc<str>`.
//!
//! **Failing closed.** An unreadable or unparsable file, an unresolved
//! module, a listed type its file no longer defines, a stale baseline entry
//! and a scan that reads no file each fail the check.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use ix_trace_rs::implements;
use syn::spanned::Spanned;
use syn::visit::Visit;

use crate::error::{Code, Error, Result};
use crate::layering::{source_tree_error, workspace_members, Policy};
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

pub use crate::layering::Member;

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
    /// The listed type this file glob-imports the variants of.
    glob: Option<&'a str>,
    /// The listed type whose `impl` holds the `match`, for `Self::Variant`.
    self_type: Option<&'a str>,
    found: Option<String>,
}

impl Mentions<'_> {
    fn is_listed(&self, name: &str) -> bool {
        self.listed.iter().any(|(listed, _)| *listed == name)
    }

    /// A bare variant name stands for the glob-imported type's variant.
    fn bare_variant(&mut self, name: &str) {
        if self.found.is_none()
            && name.starts_with(char::is_uppercase)
            && !matches!(name, "Ok" | "Err" | "Some" | "None")
        {
            self.found = self.glob.map(str::to_owned);
        }
    }
}

impl<'ast> Visit<'ast> for Mentions<'_> {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        // Only the first segment can be a `use` rename or `Self`.
        for (index, segment) in path.segments.iter().enumerate() {
            let name = if index == 0 && segment.ident == "Self" {
                self.self_type.map(str::to_owned).unwrap_or_default()
            } else if index == 0 {
                resolved(self.renames, segment)
            } else {
                segment.ident.to_string()
            };
            if self.found.is_none() && self.is_listed(&name) {
                self.found = Some(name);
            }
        }
        if path.segments.len() == 1 {
            self.bare_variant(&path.segments[0].ident.to_string());
        }
        syn::visit::visit_path(self, path);
    }

    fn visit_pat_ident(&mut self, pattern: &'ast syn::PatIdent) {
        self.bare_variant(&pattern.ident.to_string());
        syn::visit::visit_pat_ident(self, pattern);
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
    globs: &'a BTreeSet<String>,
    /// The listed type of the `impl` being read.
    self_type: Option<String>,
    out: &'a mut Vec<CatchAll>,
}

impl<'ast> Visit<'ast> for Matches<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        if !walk::item_attributes(item).is_some_and(walk::test_only) {
            syn::visit::visit_item(self, item);
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        let named = match &*item.self_ty {
            syn::Type::Path(path) => path.path.segments.last().map(|last| {
                self.renames
                    .get(&last.ident.to_string())
                    .cloned()
                    .unwrap_or_else(|| last.ident.to_string())
            }),
            _ => None,
        };
        let listed = named.filter(|name| self.listed.iter().any(|(listed, _)| listed == name));
        let outer = std::mem::replace(&mut self.self_type, listed);
        syn::visit::visit_item_impl(self, item);
        self.self_type = outer;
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
            let glob = self
                .listed
                .iter()
                .map(|(listed, _)| *listed)
                .find(|listed| self.globs.contains(*listed));
            let mut mentions = Mentions {
                listed: self.listed,
                renames: self.renames,
                glob,
                self_type: self.self_type.as_deref(),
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
        if !policy.production(&member.name, Code::ReadErrors)? {
            continue;
        }
        scan.packages.push(member.name.clone());
        let mut tree = walk::SourceTree::default();
        for target in &member.roots {
            walk::read_source_tree(root, target, &mut tree)
                .map_err(|error| source_tree_error(Code::ReadErrors, error))?;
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
                globs: &file.globs,
                self_type: None,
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

/// The rows of one `section` of `baseline`: `origin` is the inventory fixed
/// when the rule landed and `baseline` the part of it still allowed. Each row
/// is `section<TAB>file<TAB>item`; `#` lines and blank lines are comments.
fn section_keys(baseline: &str, section: &str) -> BTreeSet<String> {
    let prefix = format!("{section}\t");
    baseline
        .lines()
        .map(str::trim_end)
        .filter_map(|line| line.strip_prefix(prefix.as_str()))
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
    /// Baseline entries the origin inventory does not hold: an added allowance.
    pub grown: Vec<String>,
    /// The origin inventory differs from the pinned fingerprint.
    pub origin_changed: Option<(u64, u64)>,
    /// Rule 2 findings.
    pub catch_alls: Vec<CatchAll>,
}

impl Verdict {
    /// Whether nothing is reported.
    #[must_use]
    pub fn passed(&self) -> bool {
        self.new_shapes.is_empty()
            && self.stale.is_empty()
            && self.grown.is_empty()
            && self.origin_changed.is_none()
            && self.catch_alls.is_empty()
    }
}

/// Judge `scan` against the shrink-only `baseline`, whose `origin` section
/// must have the fingerprint `pinned`.
///
/// The `baseline` section may only lose rows: a row the `origin` section
/// does not hold, and a change to the `origin` section, each fail, so an
/// allowance for a new site cannot be added by editing the baseline.
#[implements("FR-1067-AC-2", "FR-1067-AC-3")]
#[must_use]
pub fn judge(scan: &Scan, baseline: &str, pinned: u64) -> Verdict {
    let listed = section_keys(baseline, "baseline");
    let origin = section_keys(baseline, "origin");
    let actual = origin_fingerprint(baseline);
    let present: BTreeSet<String> = scan.shapes.iter().map(Shape::key).collect();
    Verdict {
        new_shapes: scan
            .shapes
            .iter()
            .filter(|shape| !listed.contains(&shape.key()))
            .cloned()
            .collect(),
        stale: listed.difference(&present).cloned().collect(),
        grown: listed.difference(&origin).cloned().collect(),
        origin_changed: (actual != pinned).then_some((pinned, actual)),
        catch_alls: scan.catch_alls.clone(),
    }
}

/// The fingerprint of the `origin` section of baseline text.
#[must_use]
pub fn origin_fingerprint(baseline: &str) -> u64 {
    crate::size_baseline::fingerprint(baseline, "origin")
}

/// Fingerprint of the `origin` section of `located-reason.baseline`.
pub const ORIGIN_FINGERPRINT: u64 = 0x4bccb56d852b3687;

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
    let scan = scan(&root, &policy, &workspace_members(&root)?, &RULES)?;
    let verdict = judge(&scan, &baseline, ORIGIN_FINGERPRINT);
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
    for grown in &verdict.grown {
        report.push_str(&format!(
            "  {BASELINE}: `{}` is not in the origin inventory: a baseline may only shrink\n",
            grown.replace('\t', " ")
        ));
    }
    if let Some((expected, found)) = verdict.origin_changed {
        report.push_str(&format!(
            "  {BASELINE}: origin inventory changed (expected {expected:016x}, found {found:016x})\n"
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
