// SPDX-License-Identifier: AGPL-3.0-or-later
//! `arch-lint trace-ids` validates Rust `#[trace]` markers against Quire's
//! current traceability model.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::implements;
use quire_rs::corpus::walk::load_repo;
use quire_rs::corpus::Spec;
use quire_rs::registry::Registry;
use quire_rs::symbols::trace::SymbolGraph;
use syn::visit::Visit;

#[derive(Debug)]
/// Failure while loading Quire's model or checking trace markers.
pub enum ScanError {
    /// A source or model path could not be read.
    Io {
        /// The unreadable path.
        path: PathBuf,
        /// The filesystem error.
        source: std::io::Error,
    },
    /// Quire could not load the traceability model or compute its targets.
    Model(String),
    /// A Rust source file containing a trace marker could not be parsed.
    Source(String),
    /// One or more trace markers violate the model.
    Dangling {
        /// The rendered findings.
        summary: String,
    },
}

impl std::fmt::Display for ScanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { path, source } => write!(f, "io: {source} ({})", path.display()),
            Self::Model(message) => write!(f, "Quire trace model: {message}"),
            Self::Source(message) => f.write_str(message),
            Self::Dangling { summary } => f.write_str(summary),
        }
    }
}

impl std::error::Error for ScanError {}

fn io_error(path: &Path, source: std::io::Error) -> ScanError {
    ScanError::Io {
        path: path.to_owned(),
        source,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum FindingKind {
    Unknown,
    Retired,
    Qualified,
}

impl FindingKind {
    fn message(&self) -> &'static str {
        match self {
            Self::Unknown => "unknown trace id",
            Self::Retired => "retired trace id",
            Self::Qualified => "path-qualified trace marker; use bare #[trace]",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Finding {
    path: String,
    line: usize,
    id: String,
    kind: FindingKind,
}

fn digits(text: &str) -> usize {
    text.bytes().take_while(u8::is_ascii_digit).count()
}

fn id_prefix(text: &str) -> Option<&str> {
    let rest = text
        .strip_prefix("NFR-")
        .or_else(|| text.strip_prefix("FR-"))?;
    let requirement = digits(rest);
    let rest = rest.get(requirement..)?.strip_prefix("-AC-")?;
    let criterion = digits(rest);
    if requirement == 0 || criterion == 0 {
        return None;
    }
    let length = text.len() - rest.len() + criterion;
    text.get(..length)
}

struct TraceVisitor<'a> {
    path: &'a str,
    live: &'a BTreeSet<String>,
    retired: &'a BTreeSet<String>,
    findings: Vec<Finding>,
}

impl TraceVisitor<'_> {
    #[implements("FR-059-AC-21")]
    fn visit_attribute(&mut self, attr: &syn::Attribute) {
        let segments: Vec<_> = attr.path().segments.iter().collect();
        if segments
            .last()
            .is_none_or(|segment| segment.ident != "trace")
        {
            return;
        }
        let qualified = segments.len() != 1;
        let syn::Meta::List(list) = &attr.meta else {
            return;
        };
        let parser = syn::punctuated::Punctuated::<syn::LitStr, syn::Token![,]>::parse_terminated;
        let Ok(ids) = list.parse_args_with(parser) else {
            return;
        };
        for literal in ids {
            let id = literal.value();
            let kind = if qualified {
                Some(FindingKind::Qualified)
            } else if id_prefix(&id) != Some(id.as_str()) {
                None
            } else if self.retired.contains(&id) {
                Some(FindingKind::Retired)
            } else if !self.live.contains(&id) {
                Some(FindingKind::Unknown)
            } else {
                None
            };
            if let Some(kind) = kind {
                self.findings.push(Finding {
                    path: self.path.to_owned(),
                    line: literal.span().start().line,
                    id,
                    kind,
                });
            }
        }
    }
}

impl<'ast> Visit<'ast> for TraceVisitor<'_> {
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        self.visit_attribute(attr);
        syn::visit::visit_attribute(self, attr);
    }
}

#[implements("FR-059-AC-21")]
fn criterion_ids(workspace_root: &Path) -> Result<(BTreeSet<String>, BTreeSet<String>), ScanError> {
    let module = workspace_root.join(".ix/modules/repository-traceability");
    let registry = Registry::load_module_strict(&module)
        .map_err(|error| ScanError::Model(error.to_string()))?;
    let spec = Spec::from_repo(load_repo(&workspace_root.join("spec")));
    registry
        .traceability()
        .ok_or_else(|| ScanError::Model("missing traceability model".into()))?;
    let report =
        quire_rs::coverage::compute(&spec, &registry, &SymbolGraph::default(), workspace_root)
            .map_err(|error| ScanError::Model(error.to_string()))?;
    let mut live = BTreeSet::new();
    let mut retired = BTreeSet::new();
    for target in report.minted_targets {
        if id_prefix(&target.id) != Some(target.id.as_str()) {
            continue;
        }
        if target.retired {
            retired.insert(target.id);
        } else {
            live.insert(target.id);
        }
    }
    Ok((live, retired))
}

fn source_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), ScanError> {
    for entry in fs::read_dir(dir).map_err(|source| io_error(dir, source))? {
        let entry = entry.map_err(|source| io_error(dir, source))?;
        let path = entry.path();
        let kind = entry
            .file_type()
            .map_err(|source| io_error(&path, source))?;
        if kind.is_dir() {
            let name = path
                .file_name()
                .and_then(std::ffi::OsStr::to_str)
                .unwrap_or_default();
            if name != "target" && !name.starts_with('.') {
                source_files(&path, out)?;
            }
        } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

#[implements("FR-059-AC-21")]
fn scan(workspace_root: &Path) -> Result<Vec<Finding>, ScanError> {
    let (live, retired) = criterion_ids(workspace_root)?;
    let paths = match crate::workspace::shared_paths_under(workspace_root) {
        Some(paths) => paths,
        None => {
            let mut paths = Vec::new();
            source_files(workspace_root, &mut paths)?;
            paths.sort();
            paths
        }
    };
    let mut findings = Vec::new();
    for path in paths {
        let shown = path
            .strip_prefix(workspace_root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let mut visit = |file: &syn::File| {
            let mut visitor = TraceVisitor {
                path: &shown,
                live: &live,
                retired: &retired,
                findings: Vec::new(),
            };
            visitor.visit_file(file);
            findings.extend(visitor.findings);
        };
        match crate::workspace::shared_text_path(&path) {
            Some(Ok(text)) => {
                if !has_trace_marker(&text) {
                    continue;
                }
                let file = crate::workspace::parse_file(workspace_root, &shown)
                    .map_err(|error| ScanError::Source(error.to_string()))?;
                visit(&file);
            }
            Some(Err(error)) => {
                return Err(io_error(&path, std::io::Error::other(error.to_string())))
            }
            None => {
                let source = fs::read_to_string(&path).map_err(|source| io_error(&path, source))?;
                if !has_trace_marker(&source) {
                    continue;
                }
                let file = syn::parse_file(&source)
                    .map_err(|error| ScanError::Source(format!("{error} ({})", path.display())))?;
                visit(&file);
            }
        }
    }
    findings.sort_by(|a, b| (&a.path, a.line, &a.id).cmp(&(&b.path, b.line, &b.id)));
    Ok(findings)
}

fn has_trace_marker(source: &str) -> bool {
    let compact: String = source
        .chars()
        .filter(|character| !character.is_whitespace())
        .collect();
    compact.contains("#[trace") || (compact.contains("#[") && compact.contains("::trace"))
}

#[cfg(test)]
mod tests {
    use super::{FindingKind, TraceVisitor};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;
    use std::path::Path;
    use syn::visit::Visit;

    fn findings(source: &str) -> Vec<super::Finding> {
        let file = syn::parse_file(source).expect("fixture is valid Rust");
        let mut visitor = TraceVisitor {
            path: "fixture.rs",
            live: &BTreeSet::from(["FR-1-AC-1".to_owned()]),
            retired: &BTreeSet::from(["FR-1-AC-2".to_owned()]),
            findings: Vec::new(),
        };
        visitor.visit_file(&file);
        visitor.findings
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn unknown_criterion_has_its_own_finding() {
        let found = findings("#[trace(\"FR-9-AC-1\")] fn fixture() {}");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].kind, FindingKind::Unknown);
        assert_eq!(found[0].kind.message(), "unknown trace id");
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn retired_criterion_has_its_own_finding() {
        let found = findings("#[trace(\"FR-1-AC-2\")] fn fixture() {}");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].kind, FindingKind::Retired);
        assert_eq!(found[0].kind.message(), "retired trace id");
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn path_qualified_marker_has_its_own_finding() {
        let found = findings("#[ix_trace_rs::trace(\"FR-1-AC-1\")] fn fixture() {}");
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].kind, FindingKind::Qualified);
        assert_eq!(
            found[0].kind.message(),
            "path-qualified trace marker; use bare #[trace]"
        );
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn multiline_path_qualified_marker_reaches_the_production_scan_visitor() {
        let source = "#[ix_trace_rs\n    ::trace(\"FR-1-AC-1\")] fn fixture() {}";
        assert!(super::has_trace_marker(source));
        let found = findings(source);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].kind, FindingKind::Qualified);
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn a_bare_trace_marker_for_a_live_criterion_is_accepted() {
        assert!(findings("#[trace(\"FR-1-AC-1\")] fn fixture() {}").is_empty());
        assert!(super::has_trace_marker("#[trace(\"FR-1-AC-1\")]"));
        assert!(super::has_trace_marker(
            "#[ix_trace_rs::trace(\"FR-1-AC-1\")]"
        ));
        assert!(!super::has_trace_marker("// trace id FR-1-AC-1"));
    }

    #[trace("FR-059-AC-21")]
    #[test]
    fn criterion_set_includes_rows_minted_by_the_workspace_model() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (live, retired) = super::criterion_ids(&root).expect("load Quire model and corpus");
        assert!(
            live.contains("FR-204-AC-43"),
            "known target missing; {} live ids: {:?}",
            live.len(),
            live.iter().take(8).collect::<Vec<_>>()
        );
        assert!(retired.contains("FR-051-AC-1"));
    }
}

/// Check workspace Rust trace attributes against Quire's minted targets.
///
/// # Errors
///
/// Returns an error if files or the traceability model cannot be read.
#[implements("FR-059-AC-21")]
pub fn check(workspace_root: &Path) -> Result<(String, bool), ScanError> {
    let found = scan(workspace_root)?;
    let mut report = String::new();
    for finding in &found {
        let _ = writeln!(
            report,
            "{}:{}: {}: {}",
            finding.path,
            finding.line,
            finding.kind.message(),
            finding.id
        );
    }
    let mut counts = BTreeMap::from([("unknown", 0usize), ("retired", 0), ("path-qualified", 0)]);
    for finding in &found {
        let key = match finding.kind {
            FindingKind::Unknown => "unknown",
            FindingKind::Retired => "retired",
            FindingKind::Qualified => "path-qualified",
        };
        *counts.get_mut(key).expect("fixed finding kind") += 1;
    }
    let _ = writeln!(
        report,
        "trace-ids: {} findings ({} unknown, {} retired, {} path-qualified)",
        found.len(),
        counts["unknown"],
        counts["retired"],
        counts["path-qualified"]
    );
    Ok((report, found.is_empty()))
}

/// Return the report or fail with its findings.
///
/// # Errors
///
/// Returns an error if files or the traceability model cannot be read, or if
/// any invalid marker is found.
pub fn run(workspace_root: &Path) -> Result<String, ScanError> {
    let (report, passed) = check(workspace_root)?;
    if passed {
        Ok(report)
    } else {
        Err(ScanError::Dangling { summary: report })
    }
}
