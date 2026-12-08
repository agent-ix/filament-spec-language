// SPDX-License-Identifier: AGPL-3.0-or-later
//! `arch-lint trace-ids` (QSL-4185): fails when a `.rs` file cites an
//! acceptance-criterion id as a whole string literal (the id between quotes),
//! that no `| FR-n-AC-m |` row under `spec/` defines. A standard id carries
//! the `FSpec-` prefix, is a different literal, and is
//! not read here.
//!
//! The scan is textual: every `.rs` file under the workspace root, skipping
//! `target` and hidden directories, and every Markdown file under `spec/`
//! except `spec/reviews`, whose tables record findings and not criteria.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

/// Failure while scanning the workspace's criterion citations.
#[derive(Debug)]
pub enum ScanError {
    /// A directory or source file could not be read.
    Io {
        /// The unreadable path.
        path: PathBuf,
        /// The filesystem error.
        source: std::io::Error,
    },
    /// A citation has no matching specification row.
    Dangling {
        /// The report of dangling sites.
        summary: String,
    },
}

impl std::fmt::Display for ScanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { path, source } => write!(f, "io: {source} ({})", path.display()),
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

/// One citation of an id that no spec row defines.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Dangling {
    /// The workspace-relative path of the citing file.
    pub path: String,
    /// The 1-based line of the citation.
    pub line: usize,
    /// The cited id.
    pub id: String,
}

/// The length of the digit run at the start of `text`, zero when none.
fn digits(text: &str) -> usize {
    text.bytes().take_while(u8::is_ascii_digit).count()
}

/// The `FR-n-AC-m` or `NFR-n-AC-m` id at the start of `text`, if one is.
#[ix_trace_rs::string_edge]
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

/// Each id cited as a whole string literal in `source`, with its 1-based line.
#[ix_trace_rs::string_edge]
pub fn cited_ids(source: &str) -> Vec<(usize, String)> {
    let mut cited = Vec::new();
    for (index, line) in source.lines().enumerate() {
        for (at, _) in line.match_indices('"') {
            let Some(after) = line.get(at + 1..) else {
                continue;
            };
            let Some(id) = id_prefix(after) else {
                continue;
            };
            if after
                .get(id.len()..)
                .is_some_and(|rest| rest.starts_with('"'))
            {
                cited.push((index + 1, id.to_owned()));
            }
        }
    }
    cited
}

/// Each id a `| id |` table row of `markdown` defines.
#[ix_trace_rs::string_edge]
pub fn defined_ids(markdown: &str) -> Vec<String> {
    markdown
        .lines()
        .filter_map(|line| {
            let after = line.strip_prefix("| ")?;
            let id = id_prefix(after)?;
            after
                .get(id.len()..)?
                .starts_with(" |")
                .then(|| id.to_owned())
        })
        .collect()
}

/// Every citation in `cited` of an id outside `defined`, in the map's order.
pub fn dangling(
    cited: &BTreeMap<String, Vec<(usize, String)>>,
    defined: &BTreeSet<String>,
) -> Vec<Dangling> {
    let mut found = Vec::new();
    for (path, sites) in cited {
        for (line, id) in sites {
            if !defined.contains(id) {
                found.push(Dangling {
                    path: path.clone(),
                    line: *line,
                    id: id.clone(),
                });
            }
        }
    }
    found
}

/// Append every file under `dir` for which `wanted` holds, skipping the
/// directories `skip` names; symbolic links are not followed.
fn files(
    dir: &Path,
    skip: &dyn Fn(&Path) -> bool,
    wanted: &dyn Fn(&Path) -> bool,
    out: &mut Vec<PathBuf>,
) -> std::result::Result<(), ScanError> {
    let entries = fs::read_dir(dir).map_err(|source| io_error(dir, source))?;
    for entry in entries {
        let entry = entry.map_err(|source| io_error(dir, source))?;
        let path = entry.path();
        let kind = entry
            .file_type()
            .map_err(|source| io_error(&path, source))?;
        if kind.is_dir() {
            if !skip(&path) {
                files(&path, skip, wanted, out)?;
            }
        } else if kind.is_file() && wanted(&path) {
            out.push(path);
        }
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
fn hidden_or_target(path: &Path) -> bool {
    path.file_name()
        .and_then(std::ffi::OsStr::to_str)
        .is_some_and(|name| name == "target" || name.starts_with('.'))
}

fn has_extension(path: &Path, extension: &str) -> bool {
    path.extension().is_some_and(|found| found == extension)
}

/// The dangling citations of the workspace at `workspace_root`.
///
/// # Errors
///
/// A directory or file that cannot be read.
pub fn scan(workspace_root: &Path) -> std::result::Result<Vec<Dangling>, ScanError> {
    let spec = workspace_root.join("spec");
    let reviews = spec.join("reviews");
    let mut documents = Vec::new();
    files(
        &spec,
        &|path| path == reviews,
        &|path| has_extension(path, "md"),
        &mut documents,
    )?;
    let mut defined = BTreeSet::new();
    for path in documents {
        let text = fs::read(&path).map_err(|source| io_error(&path, source))?;
        defined.extend(defined_ids(&String::from_utf8_lossy(&text)));
    }
    let sources = if let Some(sources) = crate::workspace::shared_paths_under(workspace_root) {
        sources
    } else {
        let mut sources = Vec::new();
        files(
            workspace_root,
            &hidden_or_target,
            &|path| has_extension(path, "rs"),
            &mut sources,
        )?;
        sources.sort();
        sources
    };
    let mut cited = BTreeMap::new();
    for path in sources {
        let text = match crate::workspace::shared_text_path(&path) {
            Some(text) => text
                .map_err(|error| io_error(&path, std::io::Error::other(error.to_string())))?
                .to_string(),
            None => {
                String::from_utf8_lossy(&fs::read(&path).map_err(|source| io_error(&path, source))?)
                    .into_owned()
            }
        };
        let sites = cited_ids(&text);
        if !sites.is_empty() {
            let shown = path.strip_prefix(workspace_root).unwrap_or(&path);
            cited.insert(shown.display().to_string(), sites);
        }
    }
    Ok(dangling(&cited, &defined))
}

/// Report every dangling citation, one `path:line: id` line each, then the
/// count of distinct ids, and fail when there is any.
///
/// # Errors
///
/// A file that cannot be read, or a dangling citation.
pub fn check(workspace_root: &Path) -> std::result::Result<(String, bool), ScanError> {
    let found = scan(workspace_root)?;
    let mut report = String::new();
    for site in &found {
        let _ = writeln!(report, "{}:{}: {}", site.path, site.line, site.id);
    }
    let distinct: BTreeSet<&str> = found.iter().map(|site| site.id.as_str()).collect();
    let _ = writeln!(
        report,
        "trace-ids: {} cited ids no spec row defines, at {} sites",
        distinct.len(),
        found.len()
    );
    if found.is_empty() {
        Ok((report, true))
    } else {
        Ok((report, false))
    }
}

/// Report dangling citations as a guard failure.
pub fn run(workspace_root: &Path) -> std::result::Result<String, ScanError> {
    let (report, passed) = check(workspace_root)?;
    if passed {
        Ok(report)
    } else {
        Err(ScanError::Dangling { summary: report })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use super::{check, cited_ids, dangling, defined_ids};

    fn id(prefix: &str, requirement: u32, criterion: u32) -> String {
        format!("{prefix}-{requirement}-AC-{criterion}")
    }

    #[ix_trace_rs::trace("QSL-4185")]
    #[test]
    fn only_whole_literal_ids_are_cited() {
        let source = "#[trace(\"FR-1-AC-2\", \"FSpec-FR-3-AC-4\")]\n\
                      let a = \"NFR-5-AC-6\"; // FR-7-AC-8\n\
                      let b = \"FR-9-AC-\"; let c = \"FR-10-AC-11 and more\";\n";
        assert_eq!(
            cited_ids(source),
            [(1, id("FR", 1, 2)), (2, id("NFR", 5, 6))]
        );
    }

    #[ix_trace_rs::trace("QSL-4185")]
    #[test]
    fn only_table_rows_define_ids() {
        let markdown = "| FR-1-AC-2 | text | Test |\n| NFR-5-AC-6 | text |\n\
                        FR-7-AC-8 in prose\n| FR-9-AC-10 text\n| FSpec-FR-3-AC-4 | x |\n";
        assert_eq!(defined_ids(markdown), [id("FR", 1, 2), id("NFR", 5, 6)]);
    }

    #[ix_trace_rs::trace("QSL-4185")]
    #[test]
    fn a_cited_id_no_row_defines_is_dangling_at_each_site() {
        let cited = BTreeMap::from([(
            "a.rs".to_owned(),
            vec![(3, id("FR", 1, 2)), (9, id("FR", 1, 3))],
        )]);
        let defined = BTreeSet::from([id("FR", 1, 2)]);
        let found = dangling(&cited, &defined);
        assert_eq!(found.len(), 1);
        assert_eq!(
            (found[0].line, found[0].id.as_str()),
            (9, id("FR", 1, 3).as_str())
        );
    }

    #[ix_trace_rs::trace("QSL-4185")]
    #[test]
    fn the_report_lists_sites_and_fails_on_a_dangling_id() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir_all(root.path().join("spec/reviews")).unwrap();
        std::fs::create_dir_all(root.path().join("target")).unwrap();
        std::fs::write(root.path().join("spec/FR-1.md"), "| FR-1-AC-1 | text |\n").unwrap();
        std::fs::write(
            root.path().join("spec/reviews/r.md"),
            "| FR-1-AC-9 | finding |\n",
        )
        .unwrap();
        std::fs::write(
            root.path().join("a.rs"),
            "#[trace(\"FR-1-AC-1\")]\n#[trace(\"FR-1-AC-9\")]\n",
        )
        .unwrap();
        std::fs::write(root.path().join("target/b.rs"), "\"FR-2-AC-2\"\n").unwrap();
        let (text, passed) = check(root.path()).unwrap();
        assert!(!passed);
        assert!(text.contains("a.rs:2: FR-1-AC-9"), "{text}");
        assert!(
            text.contains("1 cited ids no spec row defines, at 1 sites"),
            "{text}"
        );
        assert!(!text.contains(&id("FR", 2, 2)), "{text}");
    }
}
