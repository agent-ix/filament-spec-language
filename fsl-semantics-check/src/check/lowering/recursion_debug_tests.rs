// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a recursion group member's debug text holds.

use ix_trace_rs::trace;

use super::NodeRecursion;

/// Each member's debug text is the same size in a group of two as in a group
/// of many, so printing a group's members is linear in the group.
#[trace("NFR-011-AC-2")]
#[test]
fn a_members_debug_text_does_not_grow_with_its_group() {
    let text = |members: u64| {
        let keys: Vec<_> = (0..members)
            .map(|ordinal| {
                crate::check::declared_node_key(
                    "p",
                    &["f".to_owned()],
                    ordinal,
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                )
                .expect("the key is admitted")
            })
            .collect();
        format!(
            "{:?}",
            NodeRecursion {
                ordinal: 0,
                size: 2,
                members: keys.into(),
            }
        )
    };
    assert_eq!(text(2), text(64));
}
