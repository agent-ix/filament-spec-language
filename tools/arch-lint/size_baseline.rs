// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shrink-only inventory used by the workspace size ratchet.

use std::collections::BTreeMap;

pub const BASELINE: &str = include_str!("size-ratchet.baseline");
pub const MAX_FILE_LINES: usize = 3_000;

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
pub(crate) fn check(observed: &Rows, text: &str) -> Result<Vec<String>, String> {
    let baseline = parse(text)?;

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

fn parse(text: &str) -> Result<Baseline, String> {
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

fn invalid_row(line: usize) -> String {
    format!("size-ratchet: malformed or duplicate baseline row at line {line}")
}
