// SPDX-License-Identifier: AGPL-3.0-or-later
//! The dimensions a bounded solver result establishes complete.

use serde::Serialize;

/// The dimension of a bounded solver result established complete.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum BoundDimension {
    /// Every behavior's jumps through the given time are within `jumps`.
    Time,
    /// Every behavior's first `jumps` jumps occur within `horizon`.
    Jumps,
}
