// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funded native PL-3 transport and its owning result codec.

use sha2::{Digest, Sha256};
use thiserror::Error;

#[path = "native_pl3_qualification/framing.rs"]
pub mod framing;
#[path = "native_pl3_qualification/native_call.rs"]
pub mod native_call;
#[path = "native_pl3_qualification/result_owner.rs"]
pub mod result_owner;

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

/// A malformed lower-case content digest.
#[derive(Clone, Copy, Debug, Error, Eq, PartialEq)]
#[error("content digest must be 64 lower-case hexadecimal characters")]
pub struct DigestError;

impl std::str::FromStr for ContentDigest {
    type Err = DigestError;

    fn from_str(spelling: &str) -> Result<Self, Self::Err> {
        let bytes = spelling.as_bytes();
        if bytes.len() != 64 {
            return Err(DigestError);
        }
        let mut digest = [0; 32];
        for (pair, byte) in bytes.chunks_exact(2).zip(&mut digest) {
            let nibble = |digit| match digit {
                b'0'..=b'9' => Ok(digit - b'0'),
                b'a'..=b'f' => Ok(digit - b'a' + 10),
                _ => Err(DigestError),
            };
            *byte = (nibble(pair[0])? << 4) | nibble(pair[1])?;
        }
        Ok(Self(digest))
    }
}
