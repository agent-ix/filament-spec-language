// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
/// The shared closed conditioning payload. Each enclosing certificate family
/// still admits only the roles its original checked claim establishes.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "mode", deny_unknown_fields)]
pub enum ProbabilityConditional<D = Box<serde_json::value::RawValue>> {
    /// A conditional quotient with exact numerator and denominator parts.
    #[serde(rename = "ratio")]
    Ratio {
        /// Evidence for the joint activated numerator.
        numerator: D,
        /// Evidence for activation probability.
        denominator: D,
    },
    /// An exact post-activation envelope and original reset/activation proof.
    #[serde(rename = "optimum")]
    Optimum {
        /// Evidence rebuilt in the original first-activation role.
        post: D,
        /// Evidence establishing the original activation premise.
        reset: D,
    },
    /// Independent enumeration established that activation is unreachable.
    #[serde(rename = "vacuous")]
    Vacuous,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, bound(deserialize = "D: Deserialize<'de>"))]
struct ConditionalParts<D> {
    mode: String,
    #[serde(default, deserialize_with = "present_conditional_part")]
    numerator: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    denominator: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    post: Option<D>,
    #[serde(default, deserialize_with = "present_conditional_part")]
    reset: Option<D>,
}

#[implements("FR-920-AC-12")]
pub(in crate::probability_certificate) fn present_conditional_part<
    'de,
    D: Deserialize<'de>,
    De: serde::Deserializer<'de>,
>(
    deserializer: De,
) -> Result<Option<D>, De::Error> {
    D::deserialize(deserializer).map(Some)
}

impl<'de, D: Deserialize<'de>> Deserialize<'de> for ProbabilityConditional<D> {
    #[implements("FR-920-AC-12")]
    fn deserialize<De: serde::Deserializer<'de>>(deserializer: De) -> Result<Self, De::Error> {
        // An internally tagged enum buffers its payload, losing RawValue's
        // original octets. Read typed parts directly from the JSON stream.
        let parts = ConditionalParts::<D>::deserialize(deserializer)?;
        match (
            parts.mode.as_str(),
            parts.numerator,
            parts.denominator,
            parts.post,
            parts.reset,
        ) {
            ("ratio", Some(numerator), Some(denominator), None, None) => Ok(Self::Ratio {
                numerator,
                denominator,
            }),
            ("optimum", None, None, Some(post), Some(reset)) => Ok(Self::Optimum { post, reset }),
            ("vacuous", None, None, None, None) => Ok(Self::Vacuous),
            _ => Err(<De::Error as serde::de::Error>::custom(
                "closed conditional member set",
            )),
        }
    }
}
