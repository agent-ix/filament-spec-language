// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared inputs for the process qualification binaries.

use fsl_foundation::identity_text::WireLimits;

use super::{gateway_fixture, Binding};

pub(super) const RAW_REPORT: u8 = 0xf0;
pub(super) const RAW_PARTIAL: u8 = 0xf1;
pub(super) const NATIVE_CHILD_BYTES: u64 = 128 * 1024;

/// Fixed fixture digest bytes in the same canonical spelling as the gateway.
#[derive(Clone, Copy)]
pub(super) struct ContentDigest(pub(super) [u8; 32]);

impl std::fmt::Display for ContentDigest {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(out, "{byte:02x}")?;
        }
        Ok(())
    }
}

pub(super) fn native_binding(wire: &WireLimits<'_>) -> Binding {
    gateway_fixture::binding(ContentDigest([1; 32]), ContentDigest([3; 32]), wire)
}
