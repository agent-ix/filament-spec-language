// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-060-AC-13's source guard: the checker names no wire type.
//!
//! The scan reads tokens, so test code, macro arguments, grouped imports and
//! renames are all judged by the item named from `filament_contract_model`.

use std::collections::BTreeSet;
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use ix_trace_rs::implements;
use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::error::{Code, Error, Result};

const SOURCE: &str = "fsl-semantics-check/src";
const CHECKER: &str = "fsl-semantics-check/src/check";
/// The other crates of the semantic core whose `pub use` and alias items
/// reach its public paths: the library member and the facade.
const MEMBERS: [&str; 2] = ["fsl-semantics-library/src", "fsl-semantics/src"];
const WIRE_CRATE: &str = "filament_contract_model";

/// The items the checker may name, each ratified in ADR-011 §6.1.1.
const ALLOWED: [&str; 6] = [
    // The accounting vocabulary the checker and the producer share.
    "NativeJoinBudget",
    "NativeJoinChargeKind",
    "NativeJoinDeniedCharge",
    "NativeJoinLocus",
    "NativeJoinLocusSource",
    // FR-531: the provider's closed consuming-slot vocabulary.
    "CheckedUseLocationSlot",
];

/// One naming of the wire crate the boundary refuses.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Finding {
    /// The file, relative to the workspace root.
    pub file: String,
    /// The 1-based line.
    pub line: usize,
    /// What is named.
    pub item: String,
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.file, self.line, self.item)
    }
}

/// Every `.rs` file under `dir`, in path order.
fn rust_files(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut pending = vec![dir.to_path_buf()];
    let mut files = Vec::new();
    while let Some(dir) = pending.pop() {
        for entry in std::fs::read_dir(&dir).map_err(|source| Error::io(&dir, source))? {
            let path = entry.map_err(|source| Error::io(&dir, source))?.path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

fn ident_is(token: Option<&TokenTree>, text: &str) -> bool {
    matches!(token, Some(TokenTree::Ident(ident)) if ident == text)
}

fn punct_is(token: Option<&TokenTree>, mark: char) -> bool {
    matches!(token, Some(TokenTree::Punct(punct)) if punct.as_char() == mark)
}

/// The first token of each comma-separated entry of a grouped import that is
/// not an allowed item.
fn refused_group_entries(group: TokenStream) -> Vec<String> {
    let mut refused = Vec::new();
    let mut at_start = true;
    for token in group {
        if at_start
            && !matches!(&token, TokenTree::Ident(ident) if ALLOWED.iter().any(|item| ident == item))
        {
            refused.push(token.to_string());
        }
        at_start = punct_is(Some(&token), ',');
    }
    refused
}

/// The tokens of one level from `position` to its next `;`.
fn statement(tokens: &[TokenTree], position: usize) -> &[TokenTree] {
    let rest = tokens.get(position..).unwrap_or_default();
    let end = rest
        .iter()
        .position(|token| punct_is(Some(token), ';'))
        .unwrap_or(rest.len());
    rest.get(..end).unwrap_or_default()
}

/// Every token stream of `source`: its own and each group's.
fn levels(source: TokenStream) -> Vec<Vec<TokenTree>> {
    let mut pending = vec![source];
    let mut levels = Vec::new();
    while let Some(stream) = pending.pop() {
        let tokens: Vec<TokenTree> = stream.into_iter().collect();
        for token in &tokens {
            if let TokenTree::Group(group) = token {
                pending.push(group.stream());
            }
        }
        levels.push(tokens);
    }
    levels
}

/// Whether `item`, groups included, names the wire crate or one of `names`.
fn names_wire(item: &[TokenTree], names: &BTreeSet<String>) -> bool {
    levels(item.iter().cloned().collect())
        .iter()
        .flatten()
        .any(|token| {
            matches!(token, TokenTree::Ident(ident)
                if ident == WIRE_CRATE || names.contains(&ident.to_string()))
        })
}

/// The names a `use` tree binds to the wire crate or its items. A glob is
/// recorded as `*`.
fn bound_by_use(tree: &[TokenTree], under_wire: bool, names: &mut BTreeSet<String>) {
    let mut pending = vec![(tree.to_vec(), under_wire, String::new())];
    while let Some((tree, inherited, parent)) = pending.pop() {
        for entry in tree.split(|token| punct_is(Some(token), ',')) {
            let mut wire = inherited;
            let mut last = parent.clone();
            let mut grouped = false;
            for token in entry {
                match token {
                    TokenTree::Ident(ident) => {
                        wire |= ident == WIRE_CRATE;
                        if ident != "as" && ident != "self" {
                            last = ident.to_string();
                        }
                    }
                    TokenTree::Punct(punct) if punct.as_char() == '*' => last = "*".to_owned(),
                    TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => {
                        grouped = true;
                        pending.push((group.stream().into_iter().collect(), wire, last.clone()));
                    }
                    TokenTree::Group(_) | TokenTree::Punct(_) | TokenTree::Literal(_) => {}
                }
            }
            if wire && !grouped && !last.is_empty() {
                names.insert(last);
            }
        }
    }
}

/// The names a file gives wire items: its imports, renames included, and its
/// type aliases of them.
fn wire_names(levels: &[Vec<TokenTree>]) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    for tokens in levels {
        for (position, token) in tokens.iter().enumerate() {
            if ident_is(Some(token), "use") {
                bound_by_use(statement(tokens, position + 1), false, &mut names);
            }
        }
    }
    loop {
        let before = names.len();
        for tokens in levels {
            for (position, token) in tokens.iter().enumerate() {
                if !ident_is(Some(token), "type") {
                    continue;
                }
                let item = statement(tokens, position + 1);
                if let Some(TokenTree::Ident(alias)) = item.first() {
                    if names_wire(item.get(1..).unwrap_or_default(), &names) {
                        names.insert(alias.to_string());
                    }
                }
            }
        }
        if names.len() == before {
            return names;
        }
    }
}

/// Outside the checker: each `pub use` or `pub type` of a wire item, and each
/// glob import of the wire crate, which would hide one.
fn scan_re_exports(file: &str, source: TokenStream, findings: &mut Vec<Finding>) {
    let levels = levels(source);
    let names = wire_names(&levels);
    for tokens in &levels {
        for (position, token) in tokens.iter().enumerate() {
            let TokenTree::Ident(keyword) = token else {
                continue;
            };
            let item = statement(tokens, position + 1);
            let refused = if keyword == "pub" {
                let item = match item.first() {
                    Some(TokenTree::Group(group))
                        if group.delimiter() == Delimiter::Parenthesis =>
                    {
                        item.get(1..).unwrap_or_default()
                    }
                    _ => item,
                };
                (ident_is(item.first(), "use") || ident_is(item.first(), "type"))
                    && names_wire(item.get(1..).unwrap_or_default(), &names)
            } else if keyword == "use" {
                let mut bound = BTreeSet::new();
                bound_by_use(item, false, &mut bound);
                bound.contains("*")
            } else {
                false
            };
            if refused {
                findings.push(Finding {
                    file: file.to_owned(),
                    line: keyword.span().start().line,
                    item: format!("re-export or glob of a `{WIRE_CRATE}` item"),
                });
            }
        }
    }
}

fn scan_checker(file: &str, source: TokenStream, findings: &mut Vec<Finding>) {
    let mut pending = vec![source];
    while let Some(stream) = pending.pop() {
        let tokens: Vec<TokenTree> = stream.into_iter().collect();
        for (position, token) in tokens.iter().enumerate() {
            let ident = match token {
                TokenTree::Group(group) => {
                    pending.push(group.stream());
                    continue;
                }
                TokenTree::Ident(ident) if ident == WIRE_CRATE => ident,
                _ => continue,
            };
            let line = ident.span().start().line;
            let mut push = |item: String| {
                findings.push(Finding {
                    file: file.to_owned(),
                    line,
                    item,
                })
            };
            if !(punct_is(tokens.get(position + 1), ':') && punct_is(tokens.get(position + 2), ':'))
            {
                push(format!("`{WIRE_CRATE}` named without an item"));
                continue;
            }
            match tokens.get(position + 3) {
                Some(TokenTree::Ident(item)) if ALLOWED.iter().any(|allowed| item == allowed) => {}
                Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Brace => {
                    for item in refused_group_entries(group.stream()) {
                        push(format!("`{WIRE_CRATE}::{item}`"));
                    }
                }
                Some(item) => push(format!("`{WIRE_CRATE}::{item}`")),
                None => push(format!("`{WIRE_CRATE}::`")),
            }
        }
    }
}

/// Scan the checker crate, the facade and the library member under `root`.
#[implements("FR-060-AC-13")]
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    let checker = root.join(CHECKER);
    let mut findings = Vec::new();
    let mut paths = rust_files(&root.join(SOURCE))?;
    for member in MEMBERS {
        paths.extend(rust_files(&root.join(member))?);
    }
    for path in paths {
        let text = std::fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
        let file = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let tokens = TokenStream::from_str(&text)
            .map_err(|error| Error::new(Code::SourceParse, format!("{file}: {error}")))?;
        if path.starts_with(&checker) {
            scan_checker(&file, tokens, &mut findings);
        } else {
            scan_re_exports(&file, tokens, &mut findings);
        }
    }
    findings.sort_by(|left, right| {
        (&left.file, left.line, &left.item).cmp(&(&right.file, right.line, &right.item))
    });
    Ok(findings)
}

/// Run FR-060-AC-13 and report any refused naming.
#[implements("FR-060-AC-13")]
pub fn run(root: &Path) -> Result<(String, bool)> {
    let findings = scan(root)?;
    let mut report = String::from("FR-060-AC-13 checker wire-type check\n");
    if findings.is_empty() {
        report.push_str("  PASS\n");
    } else {
        report.push_str("  FAIL\n");
        for finding in &findings {
            report.push_str(&format!("  {finding}\n"));
        }
    }
    Ok((report, findings.is_empty()))
}
