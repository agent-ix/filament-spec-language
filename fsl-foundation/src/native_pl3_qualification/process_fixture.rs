// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared inputs for the process qualification binaries.

use fsl_foundation::identity_text::WireLimits;

use super::{gateway_fixture, Binding};
pub(super) use fsl_foundation::native_pl3::ContentDigest;

pub(super) const RAW_REPORT: u8 = 0xf0;
pub(super) const RAW_PARTIAL: u8 = 0xf1;
pub(super) const NATIVE_CHILD_BYTES: u64 = 128 * 1024;

pub(super) fn native_binding(wire: &WireLimits<'_>) -> Binding {
    gateway_fixture::binding(
        ContentDigest::package(&[1]),
        ContentDigest::package(&[3]),
        wire,
    )
}
