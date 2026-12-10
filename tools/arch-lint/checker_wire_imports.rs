// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-060-AC-13's source guard: the checker names no wire type.
//!
//! The scan reads tokens, so test code, macro arguments, grouped imports and
//! renames are all judged by the item named from `filament_contract_model`.

use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use ix_trace_rs::implements;
use proc_macro2::{Delimiter, TokenStream, TokenTree};

use crate::error::{Code, Error, Result};

const SOURCE: &str = "fsl-semantics/src";
const CHECKER: &str = "fsl-semantics/src/check";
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

/// Whether the tokens before `position` start a `pub use` or `pub type` item
/// that holds it.
fn in_public_item(tokens: &[TokenTree], position: usize) -> bool {
    let start = tokens[..position]
        .iter()
        .rposition(|token| {
            punct_is(Some(token), ';')
                || matches!(token, TokenTree::Group(group) if group.delimiter() == Delimiter::Brace)
        })
        .map_or(0, |end| end + 1);
    let item = &tokens[start..position];
    item.iter().any(|token| ident_is(Some(token), "pub"))
        && item
            .iter()
            .any(|token| ident_is(Some(token), "use") || ident_is(Some(token), "type"))
}

fn scan_file(file: &str, source: TokenStream, in_checker: bool, findings: &mut Vec<Finding>) {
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
            if !in_checker {
                if in_public_item(&tokens, position) {
                    push(format!("re-export of a `{WIRE_CRATE}` item"));
                }
                continue;
            }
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

/// Scan `fsl-semantics/src` under `root`.
#[implements("FR-060-AC-13")]
pub fn scan(root: &Path) -> Result<Vec<Finding>> {
    let checker = root.join(CHECKER);
    let mut findings = Vec::new();
    for path in rust_files(&root.join(SOURCE))? {
        let text = std::fs::read_to_string(&path).map_err(|source| Error::io(&path, source))?;
        let file = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .display()
            .to_string();
        let tokens = TokenStream::from_str(&text)
            .map_err(|error| Error::new(Code::SourceParse, format!("{file}: {error}")))?;
        scan_file(&file, tokens, path.starts_with(&checker), &mut findings);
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
