// SPDX-License-Identifier: AGPL-3.0-or-later
//! The member pointers and member-name order that the readers of an FR-331
//! JSON object share.

use std::cmp::Ordering;

use serde_json::{Map, Value};

/// A pointer to `name` under `base`, with `~` and `/` escaped (RFC 6901).
#[doc(hidden)]
pub fn child(base: &str, name: &str) -> String {
    format!("{base}/{}", name.replace('~', "~0").replace('/', "~1"))
}

/// RFC 8785 member-name order: by UTF-16 code unit.
#[doc(hidden)]
pub fn name_order(left: &str, right: &str) -> Ordering {
    left.encode_utf16().cmp(right.encode_utf16())
}

/// The member names of `members` that `allowed` does not list, first in
/// member-name order.
#[doc(hidden)]
pub fn first_undefined<'a>(
    members: &'a Map<String, Value>,
    allowed: &[&str],
) -> Option<&'a str> {
    members
        .keys()
        .map(String::as_str)
        .filter(|name| !allowed.contains(name))
        .min_by(|left, right| name_order(left, right))
}
