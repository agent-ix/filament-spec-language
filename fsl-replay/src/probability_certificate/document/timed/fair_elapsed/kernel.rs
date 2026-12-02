// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private checker data connecting original authentication and corner analysis.
//! These are reconstructed facts, never a serialized or producer-owned input.

use super::proper;
use crate::Schedule;

pub(super) struct Source {
    pub(super) roots: Vec<proper::Root>,
    pub(super) keys: Vec<Vec<u8>>,
    pub(super) schedules: Vec<Vec<Schedule>>,
    pub(super) live: Vec<bool>,
    pub(super) tracking: Vec<Option<usize>>,
}

pub(super) struct Grid {
    pub(super) scale: u64,
    pub(super) subdivisions: u64,
    pub(super) caps: Vec<u64>,
    pub(super) identities: Vec<Vec<u8>>,
}
