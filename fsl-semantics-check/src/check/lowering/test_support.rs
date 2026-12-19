// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test helpers used by the default and heavy lowering test variants.

use super::*;

#[path = "tests/view.rs"]
pub(crate) mod view;

/// A structural fixture key for a declaration handle: package `fixture`, one
/// text segment, ordinal 0.
pub(crate) fn fixture_key(label: &str) -> NodeKey {
    crate::check::test_exact::node_key_of(
        "fixture",
        vec![filament_exact::PathSegment::Text(label.to_owned())],
        0,
    )
    .expect("a fixture key is a valid structural identity")
}
