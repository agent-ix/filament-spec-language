// SPDX-License-Identifier: AGPL-3.0-or-later
//! `arch-lint trusted-base` (FR-1051): each certificate checker names only its
//! trusted base, shares no other function with the producer, is named by the
//! producer only through check entries, codec functions and types, and takes
//! no producer-built value. Every sharing that stands is an entry of
//! [`data::FSL`] naming its FR-1051 row.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt::Write as _,
    ops::ControlFlow,
    path::Path,
    rc::Rc,
};

use filament_walk::Children;
use ix_trace_rs::implements;

pub(crate) mod data;
mod index;
mod route_rules;
mod scan;
mod subject;

/// One semantic rule owner and the split entry points that must call it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RouteRule {
    /// Stable semantic rule or rule-set identity.
    pub(crate) id: &'static str,
    /// The one canonical function that owns the rule.
    pub(crate) owner: &'static str,
    /// Source entries, including separately callable checked-source entries.
    pub(crate) source: &'static [&'static str],
    /// Package entries for the same rule.
    pub(crate) package: &'static [&'static str],
    /// Producers applying that same admission, when any exist.
    pub(crate) producer: &'static [&'static str],
}

#[cfg(test)]
mod spec;
#[cfg(test)]
mod tests;

use crate::error::Result;
use index::{Index, ItemInfo, Kind, Resolved};

/// Which of the three rules a finding or an exception breaks.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Rule {
    /// Checker code relies on code outside its trusted base.
    SharedSemantics,
    /// Producer code names checker code other than an entry, codec or type.
    ProducerCall,
    /// A check entry takes a producer-built value.
    ProducerObject,
}

impl Rule {
    /// The rule's name in FR-1051's exception table.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::SharedSemantics => "Shared semantics",
            Self::ProducerCall => "Producer call into checker",
            Self::ProducerObject => "Producer object",
        }
    }
}

/// How much of a base row's modules checker code may name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Extent {
    /// Every item of the crate.
    WholeCrate,
    /// Every item of the module and its submodules, except the parts the
    /// listed exception rows concern.
    Module,
    /// The module's types, and the functions the row records. A nested row
    /// of this extent narrows a broader whole-crate or module row.
    TypeItems,
    /// Only the items the row records.
    Recorded,
    /// The recorded items, which are data only.
    DataItems,
}

/// A row of FR-1051's "Trusted base" table.
#[derive(Clone, Copy, Debug)]
pub(crate) struct BaseRow {
    pub(crate) id: &'static str,
    /// The crates and modules as the table writes them.
    pub(crate) modules: &'static [&'static str],
    /// The canonical prefix of `modules`.
    pub(crate) prefix: &'static str,
    pub(crate) extent: Extent,
    /// Exception row IDs and explicit producer-only source file selectors.
    pub(crate) except: &'static [&'static str],
    /// The items recorded under the row, canonical.
    pub(crate) recorded: &'static [&'static str],
    /// Exact native interface types, or the types retained when this row
    /// narrows a broader whole-crate or module row.
    pub(crate) type_items: &'static [&'static str],
}

/// A row of FR-1051's "Recorded exceptions" table.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ExceptionRow {
    pub(crate) id: &'static str,
    pub(crate) rule: Rule,
    /// Each name of the table's "Code it concerns" cell, with what it covers:
    /// a canonical module or item path, or a source file (`dir/**` for every
    /// file under a directory).
    pub(crate) concerns: &'static [(&'static str, &'static [&'static str])],
    /// The row may have no entry yet.
    pub(crate) planned: bool,
}

/// One recorded sharing.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Entry {
    pub(crate) row: &'static str,
    pub(crate) rule: Rule,
    /// The canonical item; for [`Rule::ProducerObject`], the check entry.
    pub(crate) item: &'static str,
    /// For [`Rule::ProducerObject`], the producer-built type taken, optionally
    /// followed by ` through ` and one exact parameter/field path.
    pub(crate) takes: &'static str,
}

/// A rule over what checker code may name of a row's recorded functions
/// (FR-1051 "Removal order": the S-1 data rule).
#[derive(Clone, Copy, Debug)]
pub(crate) struct NamedFrom {
    /// The row whose recorded functions and methods the rule covers.
    pub(crate) row: &'static str,
    /// The checker files the rule governs, as the class lists write them.
    pub(crate) files: &'static [&'static str],
    /// The recorded items still allowed, each with the ticket that removes
    /// it.
    pub(crate) allowed: &'static [(&'static str, &'static str)],
}

/// A checker subject (FR-1051 "No producer objects"): a type of checker
/// code that holds a `ModelSystem` the checker built itself.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Subject {
    /// The canonical type.
    pub(crate) item: &'static str,
    /// Each subject constructor with the routes it serves.
    pub(crate) constructors: &'static [(&'static str, &'static [&'static str])],
}

/// The classes of code (FR-1051 "Classes of code"). A crate is named by its
/// package name or its directory (`dir/**` for every crate under it); a file
/// of a by-file package is relative to that package's `src`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Classes {
    pub(crate) by_file: &'static [&'static str],
    pub(crate) checker_files: &'static [&'static str],
    /// Checker items inside producer files: `(file, item)`.
    pub(crate) checker_items: &'static [(&'static str, &'static str)],
    pub(crate) checker_crates: &'static [&'static str],
    /// A producer binary root beside a checker library (target, workspace file).
    pub(crate) producer_launchers: &'static [(&'static str, &'static str)],
    pub(crate) settling_files: &'static [&'static str],
    pub(crate) out_of_scope_files: &'static [&'static str],
    pub(crate) producer_files: &'static [&'static str],
    pub(crate) trusted_crates: &'static [&'static str],
    pub(crate) producer_crates: &'static [&'static str],
    pub(crate) tool_crates: &'static [&'static str],
}

/// Everything the check reads besides the source.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Policy {
    pub(crate) classes: Classes,
    pub(crate) base: &'static [BaseRow],
    pub(crate) exceptions: &'static [ExceptionRow],
    pub(crate) routes: &'static [&'static str],
    /// The producer-built types of "No producer objects".
    pub(crate) producer_types: &'static [&'static str],
    /// Each check entry with the routes it serves.
    pub(crate) check_entries: &'static [(&'static str, &'static [&'static str])],
    /// Settlement boundaries with checked inputs, separate from certificate routes.
    pub(crate) settlement_entries: &'static [&'static str],
    /// Replay observations and decisions excluded from settlement evidence inputs.
    pub(crate) replay_decision_types: &'static [&'static str],
    /// Each codec function with its codec class.
    pub(crate) codec: &'static [(&'static str, &'static str)],
    pub(crate) codec_classes: &'static [&'static str],
    pub(crate) entries: &'static [Entry],
    /// The checker subjects.
    pub(crate) subjects: &'static [Subject],
    /// Rules over the functions a row records.
    pub(crate) named_from: &'static [NamedFrom],
    /// Canonical owners of rules served through split source/package entries.
    pub(crate) route_rules: &'static [RouteRule],
    /// Settlement functions whose existence and class must remain visible.
    pub(crate) settlement_decisions: &'static [&'static str],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Class {
    Checker,
    Settling,
    OutOfScope,
    TrustedBase,
    Producer,
    Tools,
}

/// What the check found.
#[derive(Clone, Debug, Default)]
pub(crate) struct Outcome {
    /// Settlement entries checked by the inventory.
    pub(crate) settlement_entries: Vec<String>,
    /// Sharings no entry covers.
    pub(crate) findings: Vec<String>,
    /// Wrong data and wrongly classed code.
    pub(crate) errors: Vec<String>,
    /// How many findings entries cover.
    pub(crate) recorded: usize,
}

impl Outcome {
    pub(crate) fn passed(&self) -> bool {
        self.findings.is_empty() && self.errors.is_empty()
    }

    #[implements("FR-1051-AC-39")]
    pub(crate) fn report(&self) -> String {
        let mut report = String::from("FR-1051 certificate checker trusted base\n");
        for path in &self.settlement_entries {
            report.push_str(&format!("  settlement entry {path}\n"));
        }
        for line in self.errors.iter().chain(&self.findings) {
            let _ = writeln!(report, "  {line}");
        }
        let _ = writeln!(
            report,
            "  {}: {} uncovered, {} recorded, {} data or class errors",
            if self.passed() { "PASS" } else { "FAIL" },
            self.findings.len(),
            self.recorded,
            self.errors.len()
        );
        report
    }
}

/// Whether `pattern` (a file, or `dir/**`) matches `path`.
fn matches_file(pattern: &str, path: &str) -> bool {
    match pattern.strip_suffix("/**") {
        Some(directory) => path
            .strip_prefix(directory)
            .is_some_and(|rest| rest.starts_with('/')),
        None => pattern == path,
    }
}

fn under(path: &str, prefix: &str) -> bool {
    path.strip_prefix(prefix)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with("::"))
}

fn names_crate(tokens: &[&str], package: &index::Package) -> bool {
    tokens
        .iter()
        .any(|token| *token == package.name || matches_file(token, &package.dir))
}

struct Check<'a> {
    policy: &'a Policy,
    index: Index,
    items: HashMap<String, Vec<ItemInfo>>,
    entries: BTreeSet<&'a str>,
    codec: BTreeSet<&'a str>,
}

/// One item as a finding names it.
struct Named {
    path: String,
    kind: Option<Kind>,
    item: Option<ItemInfo>,
}

impl Check<'_> {
    fn crate_classes(&self, package: &index::Package) -> Vec<Class> {
        let classes = &self.policy.classes;
        [
            (classes.checker_crates, Class::Checker),
            (classes.trusted_crates, Class::TrustedBase),
            (classes.producer_crates, Class::Producer),
            (classes.tool_crates, Class::Tools),
        ]
        .into_iter()
        .filter(|(tokens, _)| names_crate(tokens, package))
        .map(|(_, class)| class)
        .collect()
    }

    /// The file's path below the by-file package's `src`, and whether it is
    /// there at all.
    fn by_file_path<'f>(&self, module: usize, file: &'f str) -> (&'f str, bool) {
        let package = self.index.package_of(module);
        let source = format!("{}/src/", package.dir);
        match file.strip_prefix(source.as_str()) {
            Some(relative) => (relative, true),
            None => (file, false),
        }
    }

    /// The classes of the file holding `module`.
    #[implements("FR-1051-AC-6")]
    fn file_classes(&self, module: usize) -> Vec<Class> {
        let package = self.index.package_of(module);
        let classes = &self.policy.classes;
        if !classes.by_file.contains(&package.name.as_str()) {
            let mut owners = self.crate_classes(package);
            let target = &self.index.targets[self.index.modules[module].target];
            let file = self.index.file_of(module);
            if owners == [Class::Checker]
                && classes
                    .producer_launchers
                    .contains(&(target.ident.as_str(), file))
            {
                owners = vec![Class::Producer];
            }
            return owners;
        }
        let (file, in_source) = self.by_file_path(module, self.index.file_of(module));
        let mut found: Vec<Class> = [
            (classes.checker_files, Class::Checker),
            (classes.settling_files, Class::Settling),
            (classes.out_of_scope_files, Class::OutOfScope),
            (classes.producer_files, Class::Producer),
        ]
        .into_iter()
        .filter(|(patterns, _)| {
            in_source && patterns.iter().any(|pattern| matches_file(pattern, file))
        })
        .map(|(_, class)| class)
        .collect();
        found.extend(self.crate_classes(package));
        found
    }

    /// The class of code at a site or definition: `within` names the items
    /// around it.
    #[implements("FR-1051-AC-1", "FR-1051-AC-2", "FR-1051-AC-3")]
    fn class(&self, module: usize, within: &str) -> Option<Class> {
        let (file, _) = self.by_file_path(module, self.index.file_of(module));
        let classes = &self.policy.classes;
        let package = self.index.package_of(module);
        let checker_item = classes.by_file.contains(&package.name.as_str())
            && classes
                .checker_items
                .iter()
                .any(|(at, item)| *at == file && under(within, item));
        if checker_item {
            Some(Class::Checker)
        } else {
            self.file_classes(module).first().copied()
        }
    }

    /// The item's name below its defining module (`Type::method`).
    fn local_name<'i>(&self, item: &'i ItemInfo) -> &'i str {
        let mut parts = item.path.rsplitn(3, "::");
        let last = parts.next().unwrap_or_default();
        match parts.next() {
            Some(owner) if owner.starts_with(char::is_uppercase) => {
                &item.path[item.path.len() - last.len() - owner.len() - 2..]
            }
            _ => &item.path[item.path.len() - last.len()..],
        }
    }

    fn item_class(&self, item: &ItemInfo) -> Option<Class> {
        self.class(item.module, self.local_name(item))
    }

    #[implements("FR-1051-AC-6")]
    fn class_errors(&self) -> Vec<String> {
        let mut errors = Vec::new();
        let describe = |subject: String, count: usize| match count {
            0 => Some(format!("{subject} is in no class")),
            1 => None,
            _ => Some(format!("{subject} is in two classes")),
        };
        let by_file = self.policy.classes.by_file;
        for package in &self.index.packages {
            if !by_file.contains(&package.name.as_str()) {
                let count = self.crate_classes(package).len();
                errors.extend(describe(format!("crate {}", package.name), count));
            }
        }
        let mut files = BTreeSet::new();
        for (module, record) in self.index.modules.iter().enumerate() {
            let package = self.index.package_of(module);
            if by_file.contains(&package.name.as_str()) && files.insert(record.file) {
                let count = self.file_classes(module).len();
                errors.extend(describe(
                    format!("file {}", self.index.file_of(module)),
                    count,
                ));
            }
        }
        errors
    }

    fn named(&self, target: &Resolved) -> Option<Named> {
        let item = match target {
            Resolved::Type(id) => &self.index.types[*id].item,
            Resolved::Value(id) => &self.index.values[*id].item,
            Resolved::External(path) => {
                return Some(Named {
                    path: path.clone(),
                    kind: None,
                    item: None,
                })
            }
            Resolved::Module(_) | Resolved::Unknown => return None,
        };
        Some(Named {
            path: item.path.clone(),
            kind: Some(item.kind),
            item: Some(item.clone()),
        })
    }

    /// Whether `selector` (a canonical path, or a file) covers `item`.
    fn covers(&self, selector: &str, item: &ItemInfo) -> bool {
        if selector.contains('/') {
            matches_file(selector, self.index.file_of(item.module))
        } else {
            under(&item.path, selector) || under(&self.index.modules[item.module].path, selector)
        }
    }

    fn row_concerns(&self, row: &str, item: &ItemInfo) -> bool {
        self.policy
            .exceptions
            .iter()
            .filter(|candidate| candidate.id == row)
            .flat_map(|candidate| candidate.concerns)
            .flat_map(|(_, selectors)| selectors.iter())
            .any(|selector| self.covers(selector, item))
    }

    /// Whether `row` of the trusted base reaches `item`'s module.
    fn row_holds(&self, row: &BaseRow, item: &ItemInfo) -> bool {
        let module = &self.index.modules[item.module].path;
        row.modules.iter().any(|name| match row.extent {
            Extent::WholeCrate => under(module, &name.replace('-', "_")),
            _ => under(module, &format!("{}{}", row.prefix, name.replace('-', "_"))),
        })
    }

    /// Whether a type-items row names a submodule of a broader base row.
    fn row_is_nested_under(&self, row: &BaseRow, broader: &BaseRow) -> bool {
        let selector = |row: &BaseRow, module: &str| match row.extent {
            Extent::WholeCrate => module.replace('-', "_"),
            _ => format!("{}{}", row.prefix, module.replace('-', "_")),
        };
        row.modules.iter().any(|module| {
            let nested = selector(row, module);
            broader.modules.iter().any(|broader_module| {
                let broader = selector(broader, broader_module);
                nested.starts_with(&format!("{broader}::"))
            })
        })
    }

    /// Whether checker code may name `named` (FR-1051 "Trusted base").
    #[implements("FR-1051-AC-1")]
    fn in_base(&self, named: &Named) -> bool {
        let Some(item) = &named.item else {
            let krate = match named.path.split("::").next().unwrap_or_default() {
                // The parts of `std` under their own crate names.
                "core" | "alloc" => "std",
                krate => krate,
            };
            return self
                .policy
                .base
                .iter()
                .any(|row| row.extent == Extent::WholeCrate && row.modules.contains(&krate));
        };
        // A nested type-items row narrows an enclosing whole-crate or module
        // row to its types and recorded functions.
        if let Some(row) = self
            .policy
            .base
            .iter()
            .filter(|row| {
                row.extent == Extent::TypeItems
                    && self.row_holds(row, item)
                    && self.policy.base.iter().any(|broader| {
                        matches!(broader.extent, Extent::WholeCrate | Extent::Module)
                            && self.row_holds(broader, item)
                            && self.row_is_nested_under(row, broader)
                    })
            })
            .max_by_key(|row| row.modules.iter().map(|name| name.len()).max())
        {
            return (item.kind == Kind::Type && self.row_holds(row, item))
                || row.recorded.contains(&item.path.as_str());
        }
        // A module row nested in another governs its own items, so that its
        // exceptions are not undone by the outer row.
        let nested = self
            .policy
            .base
            .iter()
            .filter(|row| row.extent == Extent::Module && self.row_holds(row, item))
            .max_by_key(|row| row.modules.iter().map(|name| name.len()).max());
        let module_row = nested.is_some_and(|row| {
            !row.except.iter().any(|selector| {
                self.row_concerns(selector, item)
                    || (selector.contains('/') && self.covers(selector, item))
            })
        });
        module_row
            || self.policy.base.iter().any(|row| {
                row.recorded.contains(&item.path.as_str())
                    || (item.kind == Kind::Type && row.type_items.contains(&item.path.as_str()))
                    || match row.extent {
                        Extent::WholeCrate => self.row_holds(row, item),
                        Extent::TypeItems => item.kind == Kind::Type && self.row_holds(row, item),
                        Extent::Module | Extent::Recorded | Extent::DataItems => false,
                    }
            })
    }

    #[implements("FR-1051-AC-8")]
    fn data_errors(&self) -> Vec<String> {
        let policy = self.policy;
        let mut errors = Vec::new();
        let found = |path: &str| self.items.get(path).map(Vec::as_slice).unwrap_or_default();
        let known_row = |id: &str| policy.exceptions.iter().find(|row| row.id == id);
        for entry in policy.entries {
            let subject = format!("entry {} {}", entry.row, entry.item);
            let Some(row) = known_row(entry.row) else {
                errors.push(format!("{subject}: no row {} in FR-1051", entry.row));
                continue;
            };
            if entry.rule != row.rule {
                errors.push(format!(
                    "{subject}: breaks \"{}\", but row {} is \"{}\"",
                    entry.rule.as_str(),
                    row.id,
                    row.rule.as_str()
                ));
            }
            let items = found(entry.item);
            if items.is_empty() {
                if !row.planned {
                    errors.push(format!("{subject}: the item does not exist"));
                }
            } else if !items.iter().any(|item| self.row_concerns(row.id, item)) {
                errors.push(format!(
                    "{subject}: the item is defined outside the modules row {} concerns",
                    row.id
                ));
            }
        }
        for row in policy.exceptions {
            if !row.planned && !policy.entries.iter().any(|entry| entry.row == row.id) {
                errors.push(format!("row {} has no entry", row.id));
            }
        }
        for (path, routes) in policy.check_entries {
            let items = found(path);
            if items.is_empty() {
                errors.push(format!("check entry {path}: the item does not exist"));
            } else if !items.iter().any(|item| {
                item.public
                    && item.kind == Kind::Function
                    && self.item_class(item) == Some(Class::Checker)
            }) {
                errors.push(format!(
                    "check entry {path}: not a public function of checker code"
                ));
            }
            if routes.is_empty() {
                errors.push(format!("check entry {path}: names no route"));
            }
            for route in *routes {
                if !policy.routes.contains(route) {
                    errors.push(format!("check entry {path}: no route {route} in FR-1051"));
                }
            }
        }
        for path in policy.settlement_entries {
            if !found(path).iter().any(|item| {
                item.public
                    && item.kind == Kind::Function
                    && self.item_class(item) == Some(Class::Settling)
            }) {
                errors.push(format!(
                    "settlement entry {path}: not a public function of settling code"
                ));
            }
        }
        for route in policy.routes {
            let served = policy
                .check_entries
                .iter()
                .any(|(_, routes)| routes.contains(route))
                || policy.subjects.iter().any(|subject| {
                    subject
                        .constructors
                        .iter()
                        .any(|(_, routes)| routes.contains(route))
                });
            if !served {
                errors.push(format!("route {route} has no check entry"));
            }
        }
        for (path, class) in policy.codec {
            if found(path).is_empty() {
                errors.push(format!("codec function {path}: the item does not exist"));
            }
            if !policy.codec_classes.contains(class) {
                errors.push(format!(
                    "codec function {path}: no codec class {class} in FR-1051"
                ));
            }
        }
        for row in policy.base {
            for path in row.type_items {
                let items = found(path);
                if items.is_empty() {
                    errors.push(format!(
                        "{} native type {path}: the item does not exist",
                        row.id
                    ));
                } else if items.iter().any(|item| item.kind != Kind::Type) {
                    errors.push(format!("{} native type {path}: is not a type item", row.id));
                }
            }
            for path in row.recorded {
                let items = found(path);
                if items.is_empty() {
                    errors.push(format!("{} item {path}: the item does not exist", row.id));
                } else if !items.iter().any(|item| self.row_holds(row, item)) {
                    errors.push(format!(
                        "{} item {path}: the item is defined outside the row's modules",
                        row.id
                    ));
                }
                if row.extent == Extent::DataItems
                    && items.iter().any(|item| item.kind == Kind::Function)
                {
                    errors.push(format!("{} item {path}: is a function, not data", row.id));
                }
            }
        }
        errors
    }

    /// The producer-built types and closures `ty` carries, each with the
    /// parameter or field that carries it.
    #[implements("FR-356-AC-10")]
    fn taken(&self, walk: &mut Taken, ty: &syn::Type, module: usize, at: &str) {
        self.take(walk, TakenNode::Type(ty, module, at.into()));
    }

    /// What the type arguments of a path segment carry, as [`Self::taken`].
    #[implements("FR-356-AC-10")]
    fn taken_arguments(
        &self,
        walk: &mut Taken,
        arguments: &syn::PathArguments,
        module: usize,
        at: &str,
    ) {
        self.take(walk, TakenNode::Arguments(arguments, module, at.into()));
    }

    /// Run [`Self::taken`]'s walk from `root`.
    fn take(&self, walk: &mut Taken, root: TakenNode<'_>) {
        // The generics are only read during the walk.
        let generics = std::mem::take(&mut walk.generics);
        let ControlFlow::Continue(()) = filament_walk::walk(
            &mut TakenWalk {
                check: self,
                generics: &generics,
                walk: &mut *walk,
            },
            root,
        );
        walk.generics = generics;
    }

    /// What a value of the workspace type `id` carries.
    #[implements("FR-356-AC-10")]
    fn taken_type<'a>(
        &'a self,
        walk: &mut Taken,
        id: usize,
        at: &Rc<str>,
        children: &mut Children<'_, TakenNode<'a>>,
    ) {
        let record = &self.index.types[id];
        // The alias's written type, whose arguments dealiasing would lose.
        if let Some(alias) = self.index.alias_of(id) {
            if walk.seen.insert(id) {
                children.push(TakenNode::Type(alias, record.item.module, at.clone()));
            }
            return;
        }
        let name = self.index.name_of(id);
        let producer = |name: &str| {
            self.policy.producer_types.contains(&name)
                || (walk.reject_replay_decisions
                    && self.policy.replay_decision_types.contains(&name))
        };
        // An implementation of a producer trait carries the trait's behaviour,
        // unless the checker defines it or it is the checked package.
        let implementation = record.implements.iter().any(|name| producer(name))
            && !matches!(name, "CheckedPackage" | "BarePackage")
            && self.item_class(&record.item) != Some(Class::Checker);
        if producer(name) || implementation {
            walk.hit(name, at);
        } else if self.is_subject(&record.item.path) {
            // The subject's holding fields are checked by its guards.
        } else if walk.seen.insert(id) {
            children.extend(record.fields.iter().map(|field| TakenNode::Field {
                ty: &field.ty,
                module: record.item.module,
                at: format!("{at}.{}", field.name).into(),
                self_type: id,
            }));
        }
    }

    #[implements("FR-356-AC-10")]
    fn arguments<'a>(
        arguments: &'a syn::PathArguments,
        module: usize,
        at: &Rc<str>,
        children: &mut Children<'_, TakenNode<'a>>,
    ) {
        if let syn::PathArguments::AngleBracketed(arguments) = arguments {
            for argument in &arguments.args {
                match argument {
                    syn::GenericArgument::Type(inner) => {
                        children.push(TakenNode::Type(inner, module, at.clone()));
                    }
                    syn::GenericArgument::AssocType(inner) => {
                        children.push(TakenNode::Type(&inner.ty, module, at.clone()));
                    }
                    _ => {}
                }
            }
        }
    }

    /// One bound: a closure or producer trait is a hit; any other bound
    /// carries what its arguments and, for a workspace trait, its
    /// supertraits carry.
    #[implements("FR-356-AC-10")]
    fn bounds<'a>(
        &self,
        walk: &mut Taken,
        bound: &'a syn::TypeParamBound,
        module: usize,
        at: &Rc<str>,
        children: &mut Children<'_, TakenNode<'a>>,
    ) {
        let syn::TypeParamBound::Trait(bound) = bound else {
            return;
        };
        let Some(last) = bound.path.segments.last() else {
            return;
        };
        let mut name = last.ident.to_string();
        if matches!(name.as_str(), "Fn" | "FnMut" | "FnOnce") {
            walk.hit("closure", at);
            return;
        }
        let resolved = match self.index.resolve_path(module, &bound.path, walk.self_type) {
            Resolved::Type(id) => {
                self.index.name_of(id).clone_into(&mut name);
                Some(id)
            }
            _ => None,
        };
        if self.policy.producer_types.contains(&name.as_str()) {
            walk.hit(&name, at);
            return;
        }
        Self::arguments(&last.arguments, module, at, children);
        // A workspace trait carries what its supertraits carry.
        if let Some(id) = resolved {
            children.push(TakenNode::Supertraits(id, at.clone()));
        }
    }

    /// Every `(check entry, producer-built type)` with the parameters and
    /// fields carrying it.
    #[implements("FR-1051-AC-4")]
    fn objects(&self) -> Vec<(String, String, String)> {
        let mut found = Vec::new();
        for path in self
            .policy
            .check_entries
            .iter()
            .map(|(path, _)| path)
            .chain(self.policy.settlement_entries.iter())
        {
            for value in self.index.values.iter().filter(|v| v.item.path == *path) {
                let Some(signature) = &value.signature else {
                    continue;
                };
                let mut walk = Taken {
                    reject_replay_decisions: self.policy.settlement_entries.contains(path),
                    generics: generics_of(value.impl_generics.as_ref(), &signature.generics),
                    self_type: value.self_type,
                    seen: BTreeSet::new(),
                    expanding: BTreeSet::new(),
                    supertraits: BTreeSet::new(),
                    found: BTreeMap::new(),
                };
                for input in &signature.inputs {
                    walk.seen.clear();
                    match input {
                        syn::FnArg::Receiver(_) => {
                            if let Some(id) = value.self_type {
                                let name = self.index.types[id].item.path.clone();
                                let name = name.rsplit("::").next().unwrap_or_default().to_owned();
                                let path: syn::Type = syn::parse_quote!(Self);
                                if self.policy.producer_types.contains(&name.as_str()) {
                                    walk.hit(&name, "self");
                                } else {
                                    self.taken(&mut walk, &path, value.item.module, "self");
                                }
                            }
                        }
                        syn::FnArg::Typed(typed) => {
                            let name = match typed.pat.as_ref() {
                                syn::Pat::Ident(pattern) => pattern.ident.to_string(),
                                _ => "_".to_owned(),
                            };
                            self.taken(&mut walk, &typed.ty, value.item.module, &name);
                        }
                    }
                }
                for (taken, at) in walk.found {
                    let at: Vec<String> = at.into_iter().collect();
                    found.push(((*path).to_owned(), taken, at.join(", ")));
                }
            }
        }
        found
    }

    fn site(&self, module: usize, line: usize) -> String {
        format!("{}:{line}", self.index.file_of(module))
    }

    #[implements("FR-1051-AC-2", "FR-1051-AC-3", "FR-1051-AC-7", "FR-1051-AC-10")]
    #[implements("FR-1051-AC-20", "FR-1051-AC-22")]
    #[implements("FR-1051-AC-39")]
    fn run(&self) -> Outcome {
        let mut outcome = Outcome {
            errors: self.class_errors(),
            ..Outcome::default()
        };
        for path in self.policy.settlement_decisions {
            let entries: Vec<_> = self
                .index
                .values
                .iter()
                .filter(|value| value.item.path == *path && value.signature.is_some())
                .collect();
            if entries.len() != 1 || self.item_class(&entries[0].item) != Some(Class::Settling) {
                outcome.errors.push(format!(
                    "settlement entry {path} must name one settling function"
                ));
            }
            outcome.settlement_entries.push((*path).to_owned());
        }
        outcome.errors.extend(self.data_errors());
        let (rule_findings, rule_errors) = self.route_rule_results();
        outcome.findings.extend(rule_findings);
        outcome.errors.extend(rule_errors);
        let (guards, subject_errors) = self.subject_results();
        outcome.findings.extend(guards);
        outcome.errors.extend(subject_errors);

        // Each item's distinct sites (file and line) in checker, producer and
        // settling code.
        let mut sites: BTreeMap<String, Sites> = BTreeMap::new();
        let wanted = |module: usize| {
            matches!(
                self.file_classes(module).first(),
                Some(Class::Checker | Class::Producer | Class::Settling)
            )
        };
        for reference in scan::references(&self.index, wanted) {
            let Some(named) = self.named(&reference.target) else {
                continue;
            };
            let Some(from) = self.class(reference.module, &reference.within) else {
                continue;
            };
            let site = self.site(reference.module, reference.line);
            let record = sites.entry(named.path.clone()).or_insert_with(|| Sites {
                named,
                checker: BTreeSet::new(),
                producer: BTreeSet::new(),
                settling: BTreeSet::new(),
            });
            match from {
                Class::Checker => record.checker.insert(site),
                Class::Producer => record.producer.insert(site),
                Class::Settling => record.settling.insert(site),
                Class::OutOfScope | Class::TrustedBase | Class::Tools => false,
            };
        }

        let entries = self.policy.entries;
        let mut used = vec![false; entries.len()];
        let mut cover = |rule: Rule, item: &str, takes: &str| {
            let mut covered = false;
            for (at, entry) in entries.iter().enumerate() {
                if entry.rule == rule && entry.item == item && entry.takes == takes {
                    used[at] = true;
                    covered = true;
                }
            }
            covered
        };
        let list = |sites: &BTreeSet<String>| {
            let first = sites.iter().next().cloned().unwrap_or_default();
            match sites.len() {
                0 | 1 => first,
                more => format!("{first} (+{} more)", more - 1),
            }
        };
        for (path, record) in &sites {
            let class = record
                .named
                .item
                .as_ref()
                .and_then(|item| self.item_class(item));
            let function = record.named.kind == Some(Kind::Function);
            let codec = self.codec.contains(path.as_str());
            let entry = self.entries.contains(path.as_str()) || self.is_subject_entry(path);
            if class == Some(Class::Checker) {
                let recorded_setting_name = record.named.kind == Some(Kind::Const)
                    && self
                        .policy
                        .base
                        .iter()
                        .any(|row| row.id == "B-19" && row.recorded.contains(&path.as_str()));
                if recorded_setting_name {
                    continue;
                }
                let value = matches!(record.named.kind, Some(Kind::Function | Kind::Const));
                if !value || codec || entry {
                    continue;
                }
                if !record.producer.is_empty() {
                    if cover(Rule::ProducerCall, path, "") {
                        outcome.recorded += 1;
                    } else {
                        outcome.findings.push(format!(
                            "producer code names checker item {path}, neither a check entry nor \
                             a codec function: {}",
                            list(&record.producer)
                        ));
                    }
                }
                let public = record.named.item.as_ref().is_some_and(|item| item.public);
                if public && !record.settling.is_empty() {
                    // A producer-call entry covers the item's settling
                    // callers too.
                    if cover(Rule::ProducerCall, path, "") {
                        if record.producer.is_empty() {
                            outcome.recorded += 1;
                        }
                    } else {
                        outcome.findings.push(format!(
                            "settling code names checker item {path}, neither a check entry nor \
                             a codec function: {}",
                            list(&record.settling)
                        ));
                    }
                }
                continue;
            }
            if record.checker.is_empty() || codec || self.in_base(&record.named) {
                continue;
            }
            let covered = cover(Rule::SharedSemantics, path, "");
            if covered {
                outcome.recorded += 1;
            } else if function && !record.producer.is_empty() {
                outcome.findings.push(format!(
                    "function {path} is shared outside the trusted base: checker code at {}, \
                     producer code at {}",
                    list(&record.checker),
                    list(&record.producer)
                ));
            } else {
                outcome.findings.push(format!(
                    "checker code names {path} outside the trusted base: {}",
                    list(&record.checker)
                ));
            }
        }
        for rule in self.policy.named_from {
            self.named_from(rule, &sites, &mut outcome);
        }
        for (check_entry, takes, at) in self.objects() {
            if cover(Rule::ProducerObject, &check_entry, &takes) {
                outcome.recorded += 1;
                continue;
            }
            let missing: Vec<_> = at
                .split(", ")
                .filter(|path| {
                    if cover(
                        Rule::ProducerObject,
                        &check_entry,
                        &format!("{takes} through {path}"),
                    ) {
                        outcome.recorded += 1;
                        false
                    } else {
                        true
                    }
                })
                .collect();
            if !missing.is_empty() {
                let at = missing.join(", ");
                outcome.findings.push(format!(
                    "check entry {check_entry} takes producer-built {takes} through {at}"
                ));
            }
        }
        for (entry, used) in entries.iter().zip(used) {
            let planned = self
                .policy
                .exceptions
                .iter()
                .any(|row| row.id == entry.row && row.planned);
            if !used && !planned {
                outcome.errors.push(format!(
                    "stale entry: row {} {} {} matches no finding",
                    entry.row, entry.item, entry.takes
                ));
            }
        }
        outcome
    }
}

impl Check<'_> {
    /// Fail for each function recorded under `rule.row` that checker code in
    /// `rule.files` names and the rule does not allow; fail an allowed item
    /// that is not recorded under the row, or no longer named from the files.
    #[implements("FR-1051-AC-7")]
    fn named_from(&self, rule: &NamedFrom, sites: &BTreeMap<String, Sites>, outcome: &mut Outcome) {
        let sources: Vec<_> = self
            .index
            .packages
            .iter()
            .filter(|package| self.policy.classes.by_file.contains(&package.name.as_str()))
            .map(|package| format!("{}/src/", package.dir))
            .collect();
        let recorded = |path: &str| {
            self.policy.entries.iter().any(|entry| {
                entry.row == rule.row && entry.rule == Rule::SharedSemantics && entry.item == path
            })
        };
        let governed = |site: &str| {
            let file = site.rsplit_once(':').map_or(site, |(file, _)| file);
            sources.iter().any(|source| {
                file.strip_prefix(source.as_str()).is_some_and(|relative| {
                    rule.files
                        .iter()
                        .any(|pattern| matches_file(pattern, relative))
                })
            })
        };
        let mut named_allowed = BTreeSet::new();
        for (path, record) in sites {
            if record.named.kind != Some(Kind::Function) || !recorded(path) {
                continue;
            }
            let here: BTreeSet<String> = record
                .checker
                .iter()
                .filter(|site| governed(site))
                .cloned()
                .collect();
            if here.is_empty() {
                continue;
            }
            if rule.allowed.iter().any(|(item, _)| item == path) {
                named_allowed.insert(path.as_str());
                continue;
            }
            let first = here.iter().next().cloned().unwrap_or_default();
            outcome.findings.push(format!(
                "checker code names {path}, recorded under {}, from {}: {first}{}",
                rule.row,
                rule.files.join(", "),
                match here.len() {
                    1 => String::new(),
                    more => format!(" (+{} more)", more - 1),
                }
            ));
        }
        for (item, ticket) in rule.allowed {
            if !recorded(item) {
                outcome.errors.push(format!(
                    "row {} allowed item {item}: not a function recorded under the row",
                    rule.row
                ));
            } else if !named_allowed.contains(item) {
                outcome.errors.push(format!(
                    "row {} allowed item {item} ({ticket}): no longer named from {}; delete it from the allow-list",
                    rule.row,
                    rule.files.join(", ")
                ));
            }
        }
    }
}

struct Sites {
    named: Named,
    checker: BTreeSet<String>,
    producer: BTreeSet<String>,
    settling: BTreeSet<String>,
}

/// The walk of one check entry's parameter types.
struct Taken {
    reject_replay_decisions: bool,
    generics: HashMap<String, Vec<syn::TypeParamBound>>,
    self_type: Option<usize>,
    seen: BTreeSet<usize>,
    expanding: BTreeSet<String>,
    supertraits: BTreeSet<usize>,
    found: BTreeMap<String, BTreeSet<String>>,
}

impl Taken {
    fn hit(&mut self, taken: &str, at: &str) {
        self.found
            .entry(taken.to_owned())
            .or_default()
            .insert(at.to_owned());
    }
}

/// One step of [`Check::taken`]'s walk.
enum TakenNode<'a> {
    /// What a written type carries.
    Type(&'a syn::Type, usize, Rc<str>),
    /// A field of the workspace type `self_type`, walked with `Self` as it.
    Field {
        ty: &'a syn::Type,
        module: usize,
        at: Rc<str>,
        self_type: usize,
    },
    /// The type arguments of a path segment.
    Arguments(&'a syn::PathArguments, usize, Rc<str>),
    /// A path type, resolved once its arguments are walked.
    Resolve(&'a syn::TypePath, usize, Rc<str>),
    /// One trait bound.
    Bound(&'a syn::TypeParamBound, usize, Rc<str>),
    /// The supertraits of the workspace trait `id`.
    Supertraits(usize, Rc<str>),
}

/// What a [`TakenNode`] undoes once its subtree is walked.
enum TakenFrame {
    Done,
    /// The generic parameter whose bounds were being expanded.
    Expanding(String),
    /// The `Self` type before a field's.
    SelfType(Option<usize>),
    /// The trait whose supertraits were being walked.
    Supertrait(usize),
}

struct TakenWalk<'a, 'p> {
    check: &'a Check<'p>,
    generics: &'a HashMap<String, Vec<syn::TypeParamBound>>,
    walk: &'a mut Taken,
}

impl<'a> filament_walk::Walk for TakenWalk<'a, '_> {
    type Node = TakenNode<'a>;
    type Frame = TakenFrame;
    type Stop = std::convert::Infallible;

    #[implements("FR-1051-AC-4")]
    fn enter(
        &mut self,
        node: TakenNode<'a>,
        children: &mut Children<'_, TakenNode<'a>>,
    ) -> ControlFlow<Self::Stop, TakenFrame> {
        let check = self.check;
        match node {
            TakenNode::Type(ty, module, at) => {
                let elem = match ty {
                    syn::Type::Reference(inner) => Some(&inner.elem),
                    syn::Type::Slice(inner) => Some(&inner.elem),
                    syn::Type::Array(inner) => Some(&inner.elem),
                    syn::Type::Ptr(inner) => Some(&inner.elem),
                    syn::Type::Paren(inner) => Some(&inner.elem),
                    syn::Type::Group(inner) => Some(&inner.elem),
                    _ => None,
                };
                if let Some(elem) = elem {
                    children.push(TakenNode::Type(elem, module, at));
                    return ControlFlow::Continue(TakenFrame::Done);
                }
                match ty {
                    syn::Type::Tuple(tuple) => children.extend(
                        tuple
                            .elems
                            .iter()
                            .map(|inner| TakenNode::Type(inner, module, at.clone())),
                    ),
                    syn::Type::BareFn(_) => self.walk.hit("fn pointer", &at),
                    syn::Type::ImplTrait(inner) => children.extend(
                        inner
                            .bounds
                            .iter()
                            .map(|bound| TakenNode::Bound(bound, module, at.clone())),
                    ),
                    syn::Type::TraitObject(inner) => children.extend(
                        inner
                            .bounds
                            .iter()
                            .map(|bound| TakenNode::Bound(bound, module, at.clone())),
                    ),
                    syn::Type::Path(path) => {
                        let Some(last) = path.path.segments.last() else {
                            return ControlFlow::Continue(TakenFrame::Done);
                        };
                        if path.path.segments.len() == 1 {
                            let name = last.ident.to_string();
                            if let Some(bounds) = self.generics.get(&name) {
                                if !self.walk.expanding.insert(name.clone()) {
                                    return ControlFlow::Continue(TakenFrame::Done);
                                }
                                children.extend(
                                    bounds
                                        .iter()
                                        .map(|bound| TakenNode::Bound(bound, module, at.clone())),
                                );
                                return ControlFlow::Continue(TakenFrame::Expanding(name));
                            }
                        }
                        let resolved =
                            check
                                .index
                                .resolve_path(module, &path.path, self.walk.self_type);
                        if matches!(resolved, Resolved::External(ref name)
                            if matches!(name.as_str(), "std::marker::PhantomData" | "core::marker::PhantomData"))
                        {
                            return ControlFlow::Continue(TakenFrame::Done);
                        }
                        Check::arguments(&last.arguments, module, &at, children);
                        children.push(TakenNode::Resolve(path, module, at));
                    }
                    _ => {}
                }
            }
            TakenNode::Field {
                ty,
                module,
                at,
                self_type,
            } => {
                let saved = self.walk.self_type.replace(self_type);
                children.push(TakenNode::Type(ty, module, at));
                return ControlFlow::Continue(TakenFrame::SelfType(saved));
            }
            TakenNode::Resolve(path, module, at) => {
                let segments: Vec<String> = path
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect();
                let resolved = check.index.resolve_aliased(
                    module,
                    path.path.leading_colon.is_some(),
                    &segments,
                    self.walk.self_type,
                );
                if let Resolved::Type(id) = resolved {
                    check.taken_type(self.walk, id, &at, children);
                }
            }
            TakenNode::Arguments(arguments, module, at) => {
                Check::arguments(arguments, module, &at, children);
            }
            TakenNode::Bound(bound, module, at) => {
                check.bounds(self.walk, bound, module, &at, children);
            }
            TakenNode::Supertraits(id, at) => {
                if self.walk.supertraits.insert(id) {
                    let record = &check.index.types[id];
                    children.extend(
                        record
                            .supertraits
                            .iter()
                            .map(|bound| TakenNode::Bound(bound, record.item.module, at.clone())),
                    );
                    return ControlFlow::Continue(TakenFrame::Supertrait(id));
                }
            }
        }
        ControlFlow::Continue(TakenFrame::Done)
    }

    fn exit(&mut self, frame: TakenFrame) -> ControlFlow<Self::Stop> {
        match frame {
            TakenFrame::Done => {}
            TakenFrame::Expanding(name) => {
                self.walk.expanding.remove(&name);
            }
            TakenFrame::SelfType(saved) => self.walk.self_type = saved,
            TakenFrame::Supertrait(id) => {
                self.walk.supertraits.remove(&id);
            }
        }
        ControlFlow::Continue(())
    }
}

/// Each type parameter in scope with every bound on it.
fn generics_of(
    outer: Option<&syn::Generics>,
    inner: &syn::Generics,
) -> HashMap<String, Vec<syn::TypeParamBound>> {
    let mut bounds: HashMap<String, Vec<syn::TypeParamBound>> = HashMap::new();
    for generics in outer.into_iter().chain([inner]) {
        for parameter in generics.type_params() {
            bounds
                .entry(parameter.ident.to_string())
                .or_default()
                .extend(parameter.bounds.iter().cloned());
        }
        for predicate in generics
            .where_clause
            .iter()
            .flat_map(|clause| &clause.predicates)
        {
            let syn::WherePredicate::Type(predicate) = predicate else {
                continue;
            };
            let syn::Type::Path(path) = &predicate.bounded_ty else {
                continue;
            };
            if let Some(name) = path.path.get_ident() {
                bounds
                    .entry(name.to_string())
                    .or_default()
                    .extend(predicate.bounds.iter().cloned());
            }
        }
    }
    bounds
}

/// Run the check over the workspace at `root`.
pub(crate) fn check(root: &Path, policy: &Policy) -> Result<Outcome> {
    let tools = policy.classes.tool_crates;
    let index = Index::load(root, |package| !names_crate(tools, package))?;
    let mut items: HashMap<String, Vec<ItemInfo>> = HashMap::new();
    for item in index.items() {
        items
            .entry(item.path.clone())
            .or_default()
            .push(item.clone());
    }
    let check = Check {
        policy,
        index,
        items,
        entries: policy.check_entries.iter().map(|(path, _)| *path).collect(),
        codec: policy.codec.iter().map(|(path, _)| *path).collect(),
    };
    Ok(check.run())
}
