// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile qualification for the native PL-3 gateway and its owning codecs.

use sha2::{Digest, Sha256};

mod framing;
mod native_call;

const VERSION: &str = "filament.aot-plan/v1";

/// A validated package or plan digest with canonical lower-case spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ContentDigest([u8; 32]);

impl ContentDigest {
    /// The digest of the exact admitted package bytes.
    #[must_use]
    pub fn package(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
    }

    /// The version-domain digest of the exact encoded projection bytes.
    #[must_use]
    pub fn plan(bytes: &[u8]) -> Self {
        let mut hash = Sha256::new();
        hash.update(VERSION.as_bytes());
        hash.update([0]);
        hash.update(bytes);
        Self(hash.finalize().into())
    }
}

impl std::fmt::Display for ContentDigest {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 {
            write!(out, "{byte:02x}")?;
        }
        Ok(())
    }
}
