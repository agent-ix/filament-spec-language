// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original handoff file identities for the exact authored-induction certificate.

use super::HandoffSupply;
use filament_exact::{Bounds, Stop};
use ix_trace_rs::implements;
use serde::{de, Deserialize, Deserializer, Serialize, Serializer};
use sha2::{Digest, Sha256};

/// Both original file identities required by the exact authored certificate.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AuthoredInductionSidecars {
    /// Exact bytes of the original `identities.json`.
    pub identities: AuthoredInductionIdentities,
    /// Exact bytes of the original `equality.json`.
    pub equality: AuthoredInductionEquality,
}

/// Closed wire identity for `identities.json`.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AuthoredInductionIdentities {
    name: IdentitiesName,
    sha256: SidecarSha256,
}

/// Closed wire identity for `equality.json`.
#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct AuthoredInductionEquality {
    name: EqualityName,
    sha256: SidecarSha256,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
enum IdentitiesName {
    #[serde(rename = "identities.json")]
    Identities,
}

#[derive(Clone, Debug, Eq, PartialEq, Deserialize, Serialize)]
enum EqualityName {
    #[serde(rename = "equality.json")]
    Equality,
}

/// Why an exact certificate's original handoff association could not be established.
#[derive(Debug)]
pub enum AuthoredInductionSidecarRefusal {
    /// The original identities file is absent.
    MissingIdentities,
    /// The original equality file is absent.
    MissingEquality,
    /// The identities digest differs from the original bytes.
    IdentitiesMismatch,
    /// The equality digest differs from the original bytes.
    EqualityMismatch,
    /// The original route stopped while binding its bytes.
    Stopped(Stop),
}

impl AuthoredInductionSidecars {
    /// Build the transport from producer-computed SHA-256 digests.
    ///
    /// This constructor only spells the supplied digests in the closed wire
    /// form. Producers compute their own digests; checkers independently bind
    /// the original admitted bytes when validating the transport.
    #[implements("FR-621-AC-51")]
    pub fn from_sha256(identities: [u8; 32], equality: [u8; 32]) -> Self {
        Self {
            identities: AuthoredInductionIdentities {
                name: IdentitiesName::Identities,
                sha256: SidecarSha256::from_digest(identities),
            },
            equality: AuthoredInductionEquality {
                name: EqualityName::Equality,
                sha256: SidecarSha256::from_digest(equality),
            },
        }
    }

    /// Bind the original admitted byte slices for independent checking.
    ///
    /// # Errors
    /// Refuses a missing original file or a stop on the caller's bounds.
    #[implements("FR-621-AC-51")]
    fn from_handoff(
        supply: HandoffSupply<'_>,
        bounds: &Bounds,
    ) -> Result<Self, AuthoredInductionSidecarRefusal> {
        use AuthoredInductionSidecarRefusal::*;

        bounds.poll().map_err(Stopped)?;
        if supply.identities.is_empty() {
            return Err(MissingIdentities);
        }
        let equality = supply
            .equality
            .filter(|bytes| !bytes.is_empty())
            .ok_or(MissingEquality)?;
        Ok(Self {
            identities: AuthoredInductionIdentities {
                name: IdentitiesName::Identities,
                sha256: SidecarSha256::of(supply.identities, bounds).map_err(Stopped)?,
            },
            equality: AuthoredInductionEquality {
                name: EqualityName::Equality,
                sha256: SidecarSha256::of(equality, bounds).map_err(Stopped)?,
            },
        })
    }

    /// Compare both carried file identities with the original admitted handoff.
    ///
    /// # Errors
    /// Returns the missing file, mismatched file, or caller stop before proof checking.
    #[implements("FR-621-AC-51")]
    pub fn check_handoff(
        &self,
        supply: HandoffSupply<'_>,
        bounds: &Bounds,
    ) -> Result<(), AuthoredInductionSidecarRefusal> {
        use AuthoredInductionSidecarRefusal::*;

        let original = Self::from_handoff(supply, bounds)?;
        if self.identities != original.identities {
            return Err(IdentitiesMismatch);
        }
        if self.equality != original.equality {
            return Err(EqualityMismatch);
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SidecarSha256([u8; 64]);

impl SidecarSha256 {
    fn from_digest(digest: [u8; 32]) -> Self {
        use std::fmt::Write as _;

        let mut spelling = String::with_capacity(64);
        for byte in digest {
            write!(&mut spelling, "{byte:02x}").expect("writing to a string cannot fail");
        }
        Self(
            spelling
                .as_bytes()
                .try_into()
                .expect("SHA-256 has 64 hexadecimal digits"),
        )
    }

    fn of(bytes: &[u8], bounds: &Bounds) -> Result<Self, Stop> {
        let mut digest = Sha256::new();
        for chunk in bytes.chunks(64 * 1024) {
            bounds.poll()?;
            digest.update(chunk);
        }
        bounds.poll()?;
        let spelling = format!("{:x}", digest.finalize());
        Ok(Self(
            spelling
                .as_bytes()
                .try_into()
                .expect("SHA-256 has 64 hexadecimal digits"),
        ))
    }
}

impl Serialize for SidecarSha256 {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(std::str::from_utf8(&self.0).expect("validated ASCII digest"))
    }
}

impl<'de> Deserialize<'de> for SidecarSha256 {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct DigestVisitor;

        impl<'de> de::Visitor<'de> for DigestVisitor {
            type Value = SidecarSha256;

            fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                formatter.write_str("64 lowercase SHA-256 hexadecimal digits")
            }

            fn visit_str<E: de::Error>(self, value: &str) -> Result<Self::Value, E> {
                let bytes: [u8; 64] = value
                    .as_bytes()
                    .try_into()
                    .map_err(|_| E::invalid_value(de::Unexpected::Str(value), &self))?;
                if !bytes
                    .iter()
                    .all(|digit| digit.is_ascii_digit() || (b'a'..=b'f').contains(digit))
                {
                    return Err(E::invalid_value(de::Unexpected::Str(value), &self));
                }
                Ok(SidecarSha256(bytes))
            }
        }
        deserializer.deserialize_str(DigestVisitor)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::FixtureContext;
    use filament_exact::{Cancel, CancelCause};
    use fsl_semantics::library::bundle::DefinitionCatalog;
    use ix_trace_rs::trace;

    const IDENTITIES: &[u8] = b"{\"rows\":[]}";
    const EQUALITY: &[u8] = b"{\"decisions\":[]}";

    fn handoff<'a>(
        catalog: &'a DefinitionCatalog,
        identities: &'a [u8],
        equality: Option<&'a [u8]>,
    ) -> HandoffSupply<'a> {
        HandoffSupply {
            dependencies: &[],
            identities,
            equality,
            definition_catalog: catalog,
        }
    }

    #[test]
    #[trace("FR-621-AC-51")]
    fn authored_induction_sidecars_require_both_original_byte_slices() {
        use AuthoredInductionSidecarRefusal::*;

        let catalog = DefinitionCatalog::default();
        let bounds = FixtureContext::new();
        let bounds = bounds.bounds();
        let original = handoff(&catalog, IDENTITIES, Some(EQUALITY));
        let carried = AuthoredInductionSidecars::from_handoff(original, bounds).unwrap();
        carried.check_handoff(original, bounds).unwrap();
        assert!(matches!(
            carried.check_handoff(handoff(&catalog, b"", Some(EQUALITY)), bounds),
            Err(MissingIdentities)
        ));
        assert!(matches!(
            carried.check_handoff(handoff(&catalog, IDENTITIES, None), bounds),
            Err(MissingEquality)
        ));
        assert!(matches!(
            carried.check_handoff(handoff(&catalog, b"{\"rows\": []}", Some(EQUALITY)), bounds),
            Err(IdentitiesMismatch)
        ));
        assert!(matches!(
            carried.check_handoff(
                handoff(&catalog, IDENTITIES, Some(b"{\"decisions\": []}")),
                bounds
            ),
            Err(EqualityMismatch)
        ));
        assert!(matches!(
            carried.check_handoff(handoff(&catalog, EQUALITY, Some(IDENTITIES)), bounds),
            Err(IdentitiesMismatch)
        ));

        let cancel = Cancel::new();
        let stopped = FixtureContext::new().with_cancel(cancel.clone());
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            carried.check_handoff(original, stopped.bounds()),
            Err(Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
    }

    #[test]
    #[trace("FR-621-AC-51")]
    fn authored_induction_sidecar_wire_shape_is_closed_and_ordered_by_role() {
        let catalog = DefinitionCatalog::default();
        let context = FixtureContext::new();
        let carried = AuthoredInductionSidecars::from_handoff(
            handoff(&catalog, IDENTITIES, Some(EQUALITY)),
            context.bounds(),
        )
        .unwrap();
        let original = serde_json::to_value(&carried).unwrap();
        assert_eq!(original["identities"]["name"], "identities.json");
        assert_eq!(original["equality"]["name"], "equality.json");
        assert_eq!(
            serde_json::from_value::<AuthoredInductionSidecars>(original.clone()).unwrap(),
            carried
        );
        for (member, value) in [
            ("name", serde_json::json!("identities.json")),
            ("sha256", serde_json::json!("A".repeat(64))),
            ("sha256", serde_json::json!("a".repeat(63))),
            ("extra", serde_json::json!(false)),
        ] {
            let mut changed = original.clone();
            changed["equality"][member] = value;
            assert!(serde_json::from_value::<AuthoredInductionSidecars>(changed).is_err());
        }
        let duplicate = format!(
            r#"{{"identities":{},"equality":{},"equality":{}}}"#,
            original["identities"], original["equality"], original["equality"]
        );
        assert!(serde_json::from_str::<AuthoredInductionSidecars>(&duplicate).is_err());
        let mut missing = original;
        missing.as_object_mut().unwrap().remove("equality");
        assert!(serde_json::from_value::<AuthoredInductionSidecars>(missing).is_err());
    }
}
