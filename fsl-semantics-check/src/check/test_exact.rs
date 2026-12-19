// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test fixtures for kernel values built through the kernel's public
//! bounded constructors, under a context whose limits no fixture reaches.
//!
//! Append-only: tests across the checker share these.

use super::stage_exec::StageExec;
use filament_exact::{Identifier, NodeKey, PathSegment};

/// A context whose limits no fixture reaches.
pub(crate) fn exec() -> StageExec {
    StageExec::roomy()
}

/// The structural key `package/<segments>#ordinal` of text segments.
pub(crate) fn key(package: &str, segments: &[&str], ordinal: u64) -> NodeKey {
    let exec = exec();
    NodeKey::construct(
        package.to_owned(),
        segments
            .iter()
            .map(|segment| PathSegment::Text((*segment).to_owned()))
            .collect(),
        ordinal,
        exec.bounds(),
        exec.storage(),
    )
    .expect("a structural fixture key")
}

/// The identifier spelled `text`.
pub(crate) fn identifier(text: &str) -> Identifier {
    let exec = exec();
    Identifier::construct(text.to_owned(), exec.bounds(), exec.storage())
        .expect("a lexical identifier")
}

/// The canonical structural spelling of `key`.
pub(crate) fn key_text(key: &NodeKey) -> String {
    let exec = exec();
    super::exact_ops::Exact::new(exec.bounds(), exec.storage())
        .key_text(key)
        .expect("key text within the fixture limits")
}
