// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rows of FR-1051 "Named cases", read from the requirement itself, so a
//! row added to or removed from the table fails the every-row tests until the
//! cases follow.

use std::collections::BTreeSet;

/// The routes of the rows of the "Named cases" table whose tool is `tool`.
pub(crate) fn routes(tool: &str) -> BTreeSet<String> {
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../spec/functional");
    let file = std::fs::read_dir(&directory)
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
        .map(|entry| entry.expect("a directory entry").path())
        .find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("FR-1051-"))
        })
        .expect("the FR-1051 requirement file");
    let text = std::fs::read_to_string(&file)
        .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
    let (_, table) = text
        .split_once("#### Named cases")
        .expect("the requirement has a Named cases table");
    let table = table.split("\n#### ").next().expect("the table section");
    table
        .lines()
        .filter_map(|line| {
            let cells: Vec<_> = line.split('|').map(str::trim).collect();
            match cells.as_slice() {
                ["", row_tool, route, _, ""] if *row_tool == tool => Some((*route).to_owned()),
                _ => None,
            }
        })
        .collect()
}
