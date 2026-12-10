// SPDX-License-Identifier: AGPL-3.0-or-later
//! The request values recording assessment reads (ADR-040 D-6): the
//! activated role populations and the lowerable compensation limits.

use serde::Deserialize;
use serde_json::Value;

fn present_instance<'de, D: serde::Deserializer<'de>>(
    decoder: D,
) -> Result<Option<Value>, D::Error> {
    Value::deserialize(decoder).map(Some)
}

/// One activated protocol role population supplied with a recording request.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ActivatedRolePopulation {
    /// The checked protocol role whose activated members are listed.
    pub role: String,
    /// The protocol activation instance, when the protocol is `on each`.
    #[serde(default, deserialize_with = "present_instance")]
    pub instance: Option<Value>,
    /// The activated role members.
    pub members: Vec<ActivatedRoleMember>,
}

/// One authority-scoped identity in an activated role population.
#[derive(Clone, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
pub struct ActivatedRoleMember {
    /// The member reference authority.
    pub authority: String,
    /// The member reference identity.
    pub identity: String,
}

/// The request's lowerable limits for recording compensation assessment.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RecordingCompensationLimits {
    /// Definitions inspected for one established effect.
    pub max_compensation_definitions: Option<std::num::NonZeroU64>,
    /// Registrations retained by one registry.
    pub max_compensation_registrations: Option<std::num::NonZeroU64>,
    /// Nodes in one authored compensation causal order.
    pub max_compensation_order_nodes: Option<std::num::NonZeroU64>,
    /// Edges in one authored compensation causal order.
    pub max_compensation_order_edges: Option<std::num::NonZeroU64>,
    /// Distinct attempts held by one registration.
    pub max_compensation_attempts: Option<std::num::NonZeroU64>,
    /// Bytes in one offered protocol identity.
    pub max_compensation_identity_bytes: Option<std::num::NonZeroU64>,
}
