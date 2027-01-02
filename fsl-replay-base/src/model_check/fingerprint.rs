// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126-AC-33: opt-in, keyed state fingerprints for inexact exploration.

use ix_trace_rs::implements;
use sha2::{Digest, Sha256};

/// The supported widths of an inexact model-check state identity.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FingerprintBits {
    /// Keep the first 64 bits of HMAC-SHA-256.
    Bits64,
    /// Keep the first 128 bits of HMAC-SHA-256.
    Bits128,
}

impl FingerprintBits {
    /// The selected width in bits.
    pub const fn get(self) -> u8 {
        match self {
            Self::Bits64 => 64,
            Self::Bits128 => 128,
        }
    }

    /// Number of retained bytes in this configured width.
    #[implements("FR-126-AC-33")]
    pub const fn byte_len(self) -> usize {
        match self {
            Self::Bits64 => 8,
            Self::Bits128 => 16,
        }
    }
}

/// A uniformly sampled 256-bit key for the run's HMAC fingerprints.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FingerprintSeed([u8; 32]);

impl FingerprintSeed {
    /// Construct a seed from exactly 64 lowercase hexadecimal digits.
    #[implements("FR-126-AC-33")]
    pub fn from_hex(value: &str) -> Option<Self> {
        if value.len() != 64
            || !value
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        {
            return None;
        }
        let mut seed = [0; 32];
        for (index, pair) in value.as_bytes().as_chunks::<2>().0.iter().enumerate() {
            let high = hex_nibble(pair[0])?;
            let low = hex_nibble(pair[1])?;
            seed[index] = (high << 4) | low;
        }
        Some(Self(seed))
    }

    /// Return the seed as its canonical lowercase hexadecimal representation.
    pub fn to_hex(self) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut result = String::with_capacity(64);
        for byte in self.0 {
            result.push(char::from(HEX[usize::from(byte >> 4)]));
            result.push(char::from(HEX[usize::from(byte & 0x0f)]));
        }
        result
    }

    /// Return the seed's 32 bytes in their HMAC key order.
    pub const fn bytes(self) -> [u8; 32] {
        self.0
    }
}

/// Width and seed selected for one inexact model-check request.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FingerprintOptions {
    /// Fingerprint width.
    pub bits: FingerprintBits,
    /// Run-specific HMAC key.
    pub seed: FingerprintSeed,
}

/// Compute the truncated HMAC-SHA-256 fingerprint of a canonical state key.
#[implements("FR-126-AC-33")]
pub fn fingerprint(options: FingerprintOptions, key: &[u8]) -> Vec<u8> {
    let mut fingerprint = [0; 16];
    let length = fingerprint_into(options, key, &mut fingerprint);
    fingerprint[..length].to_vec()
}

/// Compute a truncated fingerprint into caller-owned stack storage.
#[implements("FR-126-AC-33")]
pub fn fingerprint_into(options: FingerprintOptions, key: &[u8], output: &mut [u8; 16]) -> usize {
    let mut writer = FingerprintWriter::new(options);
    writer.inner.update(key);
    let length = options.bits.byte_len();
    output[..length].copy_from_slice(&writer.finish()[..length]);
    length
}

/// A canonical byte sink for the same HMAC used by `fingerprint_into`.
pub struct FingerprintWriter {
    inner: Sha256,
    outer_pad: [u8; 64],
    bits: FingerprintBits,
}

impl FingerprintWriter {
    /// Start hashing the canonical input under the requested seed and width.
    pub fn new(options: FingerprintOptions) -> Self {
        let (inner, outer_pad) = hmac_sha256_start(&options.seed.bytes());
        Self {
            inner,
            outer_pad,
            bits: options.bits,
        }
    }

    /// Return the configured digest, with zero padding after a 64 bit digest.
    #[implements("FR-126-AC-33")]
    pub fn finish(self) -> [u8; 16] {
        let digest = hmac_sha256_finish(self.inner, self.outer_pad);
        let mut output = [0; 16];
        let length = self.bits.byte_len();
        output[..length].copy_from_slice(&digest[..length]);
        output
    }
}

impl filament_canonical::Sink for FingerprintWriter {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        self.inner.update(bytes);
        Ok(())
    }
}

fn hmac_sha256_start(key: &[u8]) -> (Sha256, [u8; 64]) {
    const BLOCK: usize = 64;
    let mut key_block = [0; BLOCK];
    if key.len() > BLOCK {
        let digest = Sha256::digest(key);
        key_block[..digest.len()].copy_from_slice(&digest);
    } else {
        key_block[..key.len()].copy_from_slice(key);
    }
    let mut inner_pad = [0x36; BLOCK];
    let mut outer_pad = [0x5c; BLOCK];
    for (index, byte) in key_block.into_iter().enumerate() {
        inner_pad[index] ^= byte;
        outer_pad[index] ^= byte;
    }
    let mut inner = Sha256::new();
    inner.update(inner_pad);
    (inner, outer_pad)
}

fn hmac_sha256_finish(inner: Sha256, outer_pad: [u8; 64]) -> [u8; 32] {
    let digest = inner.finalize();
    let mut outer = Sha256::new();
    outer.update(outer_pad);
    outer.update(digest);
    outer.finalize().into()
}

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte - b'0'),
        b'a'..=b'f' => Some(byte - b'a' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{
        fingerprint, fingerprint_into, FingerprintBits, FingerprintOptions, FingerprintSeed,
        FingerprintWriter,
    };
    use filament_canonical::Sink;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-3244", "FR-126-AC-33")]
    fn seed_requires_canonical_lowercase_hex_and_round_trips() {
        let encoded = "0123456789abcdef".repeat(4);
        let seed = FingerprintSeed::from_hex(&encoded).expect("valid seed");
        assert_eq!(seed.to_hex(), encoded);
        assert!(FingerprintSeed::from_hex(&encoded.to_uppercase()).is_none());
        assert!(FingerprintSeed::from_hex(&encoded[..62]).is_none());
        assert!(FingerprintSeed::from_hex(&format!("{}g", &encoded[..63])).is_none());
    }

    #[test]
    #[trace("TC-3244", "FR-126-AC-33")]
    fn fingerprint_is_repeatable_seeded_and_width_limited() {
        let first = FingerprintSeed::from_hex(&"11".repeat(32)).expect("valid seed");
        let second = FingerprintSeed::from_hex(&"22".repeat(32)).expect("valid seed");
        let key = b"canonical state key";
        let digest64 = fingerprint(
            FingerprintOptions {
                bits: FingerprintBits::Bits64,
                seed: first,
            },
            key,
        );
        assert_eq!(digest64.len(), 8);
        assert_eq!(
            digest64,
            fingerprint(
                FingerprintOptions {
                    bits: FingerprintBits::Bits64,
                    seed: first
                },
                key,
            )
        );
        assert_ne!(
            digest64,
            fingerprint(
                FingerprintOptions {
                    bits: FingerprintBits::Bits64,
                    seed: second
                },
                key,
            )
        );
        assert_eq!(
            fingerprint(
                FingerprintOptions {
                    bits: FingerprintBits::Bits128,
                    seed: first
                },
                key,
            )
            .len(),
            16
        );
    }

    #[test]
    #[trace("TC-3244", "FR-126-AC-33")]
    fn fingerprint_canonical_chunks_match_contiguous_input() {
        let seed = FingerprintSeed::from_hex(&"ab".repeat(32)).expect("valid seed");
        for bits in [FingerprintBits::Bits64, FingerprintBits::Bits128] {
            let options = FingerprintOptions { bits, seed };
            let mut expected = [0; 16];
            assert_eq!(
                fingerprint_into(options, b"canonical state key", &mut expected),
                bits.byte_len(),
            );
            let mut writer = FingerprintWriter::new(options);
            writer.write_bytes(b"canonical ").unwrap();
            writer.write_bytes(b"state").unwrap();
            writer.write_bytes(b" key").unwrap();
            assert_eq!(writer.finish(), expected);
        }
    }

    #[test]
    #[trace("TC-3244", "FR-126-AC-33")]
    fn hmac_sha256_matches_rfc4231_case_one() {
        use sha2::Digest;
        let (mut inner, outer_pad) = super::hmac_sha256_start(&[0x0b; 20]);
        inner.update(b"Hi There");
        let digest = super::hmac_sha256_finish(inner, outer_pad);
        assert_eq!(
            digest,
            [
                0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53, 0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b,
                0xf1, 0x2b, 0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7, 0x26, 0xe9, 0x37, 0x6c,
                0x2e, 0x32, 0xcf, 0xf7,
            ]
        );
    }
}
