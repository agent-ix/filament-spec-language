// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shrink-only inventory used by the workspace size ratchet.

use std::collections::BTreeMap;

use crate::error::{Error, Result};

pub(crate) const BASELINE: &str = include_str!("../size-ratchet.baseline");
pub(crate) const MAX_FILE_LINES: usize = 3_000;

/// Fingerprint of the origin inventory in `size-ratchet.baseline`.
///
/// The current baseline may only lose rows or lower their limits. The fixed
/// origin inventory makes adding a new allowance fail even when a source file
/// and the mutable baseline are changed together.
pub(crate) const ORIGIN_FINGERPRINT: u64 = 0x6ced3f5883c7eb38;
pub(crate) const ACTIVE_FINGERPRINT: u64 = 0xcf05096517355999;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Kind {
    File,
    Function,
}

impl Kind {
    fn from_column(column: &str) -> Option<Self> {
        match column {
            "file" => Some(Self::File),
            "function" => Some(Self::Function),
            _ => None,
        }
    }

    pub(crate) fn limit(self) -> usize {
        match self {
            Self::File => MAX_FILE_LINES,
            Self::Function => crate::function_size::MAX_LINES,
        }
    }

    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Function => "function",
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Key {
    pub(crate) kind: Kind,
    pub(crate) path: String,
    pub(crate) item: String,
}

impl Key {
    pub(crate) fn file(path: String) -> Self {
        Self {
            kind: Kind::File,
            path,
            item: "-".to_owned(),
        }
    }

    pub(crate) fn function(path: String, item: String) -> Self {
        Self {
            kind: Kind::Function,
            path,
            item,
        }
    }
}

pub(crate) type Rows = BTreeMap<Key, usize>;

struct Baseline {
    origin: Rows,
    current: Rows,
}

/// Check observed source sizes against the frozen origin and shrink-only rows.
pub(crate) fn check(
    observed: &Rows,
    text: &str,
    expected_origin_fingerprint: u64,
    expected_active_fingerprint: u64,
) -> Result<Vec<String>> {
    let baseline = parse(text)?;
    let actual_origin_fingerprint = fingerprint(text, "origin");
    if actual_origin_fingerprint != expected_origin_fingerprint {
        return Err(Error::FunctionSizeFound {
            summary: format!(
                "size-ratchet: origin inventory changed (expected {expected_origin_fingerprint:016x}, found {actual_origin_fingerprint:016x})"
            ),
        });
    }
    let actual_active_fingerprint = fingerprint(text, "baseline");
    if actual_active_fingerprint != expected_active_fingerprint {
        return Err(Error::FunctionSizeFound {
            summary: format!(
                "size-ratchet: active baseline changed (expected {expected_active_fingerprint:016x}, found {actual_active_fingerprint:016x})"
            ),
        });
    }

    let mut problems = Vec::new();
    for (key, maximum) in &baseline.current {
        match baseline.origin.get(key) {
            None => problems.push(format!(
                "{} {} {}: baseline entry is not in the frozen origin inventory",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(origin_maximum) if maximum > origin_maximum => problems.push(format!(
                "{} {} {}: baseline grew from {origin_maximum} to {maximum} lines",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(_) => {}
        }
        if *maximum <= key.kind.limit() {
            problems.push(format!(
                "{} {} {}: remove the baseline row after dropping to {} lines or fewer",
                key.kind.label(),
                key.path,
                key.item,
                key.kind.limit()
            ));
        }
    }

    for (key, lines) in observed {
        let limit = key.kind.limit();
        if *lines <= limit {
            continue;
        }
        match baseline.current.get(key) {
            None if baseline.origin.contains_key(key) => problems.push(format!(
                "{} {} {}: {lines} lines exceeds {limit}; restore its baseline row or reduce it",
                key.kind.label(),
                key.path,
                key.item
            )),
            None => problems.push(format!(
                "{} {} {}: {lines} lines exceeds {limit}; new size violation",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(maximum) if lines > maximum => problems.push(format!(
                "{} {} {}: grew to {lines} lines; baseline is {maximum}",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(_) => {}
        }
    }

    for key in baseline.current.keys() {
        match observed.get(key) {
            None => problems.push(format!(
                "{} {} {}: remove the baseline row for a missing item",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(lines) if *lines <= key.kind.limit() => problems.push(format!(
                "{} {} {}: remove the baseline row; item is {lines} lines",
                key.kind.label(),
                key.path,
                key.item
            )),
            Some(_) => {}
        }
    }

    Ok(problems)
}

fn parse(text: &str) -> Result<Baseline> {
    let mut origin = Rows::new();
    let mut current = Rows::new();
    for (index, line) in text.lines().enumerate() {
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let mut columns = line.split('\t');
        let section = columns.next().unwrap_or_default();
        let kind = columns
            .next()
            .and_then(Kind::from_column)
            .ok_or_else(|| invalid_row(index + 1))?;
        let path = columns.next().filter(|value| !value.is_empty());
        let item = columns.next();
        let lines = columns.next().and_then(|value| value.parse::<usize>().ok());
        if columns.next().is_some() {
            return Err(invalid_row(index + 1));
        }
        let (Some(path), Some(item), Some(lines)) = (path, item, lines) else {
            return Err(invalid_row(index + 1));
        };
        if lines <= kind.limit() || (kind == Kind::File && item != "-") {
            return Err(invalid_row(index + 1));
        }
        let key = Key {
            kind,
            path: path.to_owned(),
            item: item.to_owned(),
        };
        let rows = match section {
            "origin" => &mut origin,
            "baseline" => &mut current,
            _ => return Err(invalid_row(index + 1)),
        };
        if rows.insert(key, lines).is_some() {
            return Err(invalid_row(index + 1));
        }
    }
    Ok(Baseline { origin, current })
}

fn invalid_row(line: usize) -> Error {
    Error::FunctionSizeFound {
        summary: format!("size-ratchet: malformed or duplicate baseline row at line {line}"),
    }
}

/// Stable FNV-1a fingerprint over one row section, including line endings.
fn fingerprint(text: &str, section: &str) -> u64 {
    let mut hash = 0xcbf29ce484222325_u64;
    let prefix = format!("{section}\t");
    for line in text.lines().filter(|line| line.starts_with(&prefix)) {
        for byte in line.bytes().chain(std::iter::once(b'\n')) {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x100000001b3);
        }
    }
    hash
}

#[cfg(test)]
pub(crate) fn test_fingerprint(text: &str) -> u64 {
    fingerprint(text, "origin")
}

#[cfg(test)]
pub(crate) fn test_active_fingerprint(text: &str) -> u64 {
    fingerprint(text, "baseline")
}
