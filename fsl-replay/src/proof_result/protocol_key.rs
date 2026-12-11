// SPDX-License-Identifier: AGPL-3.0-or-later
//! The structural key of a protocol analysis (FR-572, PA-13), its bounds and
//! premises, and the refusals of reading a stored one (FSpec FR-352). A proof
//! result holds the key; `protocol_analysis` derives its premises.

use std::collections::BTreeSet;

use filament_contract_model::CheckedNodeId;
use serde::{Deserialize, Deserializer, Serialize};

/// The refusal of a key with an absent member: `invalid_runtime_input` with
/// cause `missing-member`, naming the member (FR-572, PA-13).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid_runtime_input/missing-member: the analysis key carries no `{member}`")]
pub struct MissingMember {
    /// The absent key member; a nested member is named by its path, such as
    /// `channels[0].delivery`.
    pub member: String,
}

impl MissingMember {
    /// A refusal naming `member`.
    #[must_use]
    pub fn new(member: impl Into<String>) -> Self {
        Self {
            member: member.into(),
        }
    }

    /// The catalog code of the refusal.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        "invalid_runtime_input"
    }

    /// The catalog cause of the refusal.
    #[must_use]
    pub const fn cause(&self) -> &'static str {
        "missing-member"
    }
}

/// Why a stored key did not read.
#[derive(Debug, thiserror::Error)]
pub enum KeyReadError {
    /// A member is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// A member is present in a shape the key does not admit, or is a member
    /// the key kind does not have.
    #[error("the analysis key does not read: {0}")]
    Malformed(#[from] serde_json::Error),
    /// The `kind` is present but names neither a projection nor a
    /// realizability key.
    #[error("the analysis key kind `{0}` is neither projection nor realizability")]
    UnknownKind(String),
}

impl KeyReadError {
    /// The catalog code of the refusal.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        "invalid_runtime_input"
    }

    /// The catalog cause of the refusal.
    #[must_use]
    pub const fn cause(&self) -> &'static str {
        match self {
            Self::Missing(_) => "missing-member",
            Self::Malformed(_) | Self::UnknownKind(_) => "invalid-value",
        }
    }
}

/// The two bounds that are key members (PA-14). There is no default.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Bounds {
    /// The horizon, in events along a path or play.
    pub max_depth: u64,
    /// The local history length; a member of a realizability key only.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_history: Option<u64>,
}

/// The bounds of a realizability key, whose members may be absent.
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundsDraft {
    /// The horizon.
    pub max_depth: Option<u64>,
    /// The local history length.
    pub max_history: Option<u64>,
}

/// The bounds of a projection key, whose `max_depth` may be absent. A
/// projection has no `max_history` member, so a stored one is refused.
#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectionBoundsDraft {
    /// The horizon.
    pub max_depth: Option<u64>,
}

/// A channel's ordering premise (FR-054).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "kebab-case")]
pub enum OrderingPremise {
    /// No order between receives.
    Unordered,
    /// Receives follow the FIFO key.
    Fifo {
        /// The message binder node.
        binder: CheckedNodeId,
        /// The key expression node.
        key: CheckedNodeId,
    },
}

/// A channel's delivery premise (FR-054, FR-509).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "kebab-case")]
pub enum DeliveryPremise {
    /// `unknown`.
    Unknown,
    /// `at-most-once`.
    AtMostOnce,
    /// `at-least-once`.
    AtLeastOnce,
    /// `exactly-once-premise`.
    ExactlyOncePremise,
    /// A declared count interval, both bounds inclusive.
    Between {
        /// The least count.
        lower: u64,
        /// The greatest count.
        upper: u64,
    },
}

/// A queue's capacity premise.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "kebab-case")]
pub enum CapacityPremise {
    /// A written integer capacity.
    Literal {
        /// The capacity.
        value: u64,
    },
    /// A symbolic capacity, by name, with the value the protocol subject's
    /// capacity binding gives it (FSpec FR-785). `None` records the value
    /// as not stated: the premise is present in the key either way.
    Symbolic {
        /// The capacity's name.
        name: String,
        /// The bound value, or `None` when the binding states none.
        value: Option<u64>,
    },
}

/// A queue's overflow premise.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "kebab-case")]
pub enum OverflowPremise {
    /// The send is refused.
    Reject,
    /// The send waits.
    Block,
    /// A message is dropped.
    Loss {
        /// Which message: `head`, `tail` or `new`.
        selector: LossPremise,
    },
}

/// Which message a lossy queue drops.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum LossPremise {
    /// The oldest queued message.
    Head,
    /// The newest queued message.
    Tail,
    /// The arriving message.
    New,
}

/// Premises group (a): one channel's FR-054 members with its queue's capacity
/// and overflow policy (PA-6).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChannelPremise {
    /// The channel node.
    pub channel: CheckedNodeId,
    /// The sending role node.
    pub sender: CheckedNodeId,
    /// The receiving role node.
    pub receiver: CheckedNodeId,
    /// The message type node.
    pub message_type: CheckedNodeId,
    /// The ordering policy.
    pub ordering: OrderingPremise,
    /// The delivery policy.
    pub delivery: DeliveryPremise,
    /// The queue capacity.
    pub capacity: CapacityPremise,
    /// The queue overflow policy.
    pub overflow: OverflowPremise,
}

/// Premises group (b): one `choice` control's owner and visible set (PA-6).
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ChoicePremise {
    /// The `choice` control node.
    pub choice: CheckedNodeId,
    /// The owning node.
    pub owner: CheckedNodeId,
    /// The visible `expression` nodes, in the order the node carries them.
    pub visible: Vec<CheckedNodeId>,
}

/// The premises of a protocol analysis (PA-6, PA-8). Groups (a) and (b) are
/// built from the linked package; groups (c) and (d) are authored by a
/// realizability claim. `None` is "not stated" and `Some` of an empty set is
/// "declared empty": different premises, both present.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProtocolPremises {
    /// Group (a): the channels, ascending by channel node.
    pub channels: Vec<ChannelPremise>,
    /// Group (b): the choices, ascending by choice node.
    pub choices: Vec<ChoicePremise>,
    /// Group (c): the shared facts a role may condition on.
    pub role_knowledge: Option<BTreeSet<String>>,
    /// Group (d): the admitted external events and channel outcomes.
    pub environment: Option<BTreeSet<String>>,
}

impl ProtocolPremises {
    /// Record in group (a) the value `value` gives each symbolic capacity's
    /// name, the protocol subject's capacity binding (FSpec FR-785). A name
    /// `value` gives none stays recorded as not stated.
    pub fn state_capacities(&mut self, value: impl Fn(&str) -> Option<u64>) {
        for channel in &mut self.channels {
            if let CapacityPremise::Symbolic {
                name,
                value: stated,
            } = &mut channel.capacity
            {
                *stated = value(name);
            }
        }
    }

    /// Whether some symbolic capacity of group (a) has no stated value.
    #[must_use]
    pub fn capacity_not_stated(&self) -> bool {
        self.channels.iter().any(|channel| {
            matches!(
                channel.capacity,
                CapacityPremise::Symbolic { value: None, .. }
            )
        })
    }
}

/// The producing analyzer's identity and version: a member of a realizability
/// key only (FR-175 "Derived-artifact identity"; PA-15).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnalyzerIdentity {
    /// `fsl-analyze::protocol_analysis`.
    pub identity: String,
    /// The crate version.
    pub version: String,
}

/// The members of a projection key (FR-174-AC-6).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ProjectionKey {
    /// The FR-288 qualified definition key.
    pub definition_key: String,
    /// The selected role.
    pub role: String,
    /// The projection profile.
    pub profile: String,
    /// The channel premises as selected.
    pub channels: Vec<ChannelPremise>,
    /// The choice and visibility premises as selected.
    pub choices: Vec<ChoicePremise>,
    /// The bounds; `max_depth` only.
    pub bounds: Bounds,
}

/// The members of a realizability key (FR-175-AC-6).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RealizabilityKey {
    /// The FR-288 qualified definition key.
    pub definition_key: String,
    /// The strategy profile.
    pub strategy_profile: String,
    /// The premises: role knowledge, visibility, channels and environment.
    #[serde(flatten)]
    pub premises: ProtocolPremises,
    /// The bounds; `max_depth` and `max_history`.
    pub bounds: Bounds,
    /// The producing analyzer identity and version.
    pub analyzer: AnalyzerIdentity,
}

/// The structural key of a protocol analysis result (PA-13).
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ProtocolAnalysisKey {
    /// A projection's key.
    Projection(ProjectionKey),
    /// A realizability result's key.
    Realizability(RealizabilityKey),
}

/// A projection key whose members may be absent.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectionKeyDraft {
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The selected role.
    pub role: Option<String>,
    /// The projection profile.
    pub profile: Option<String>,
    /// The channel premises.
    pub channels: Option<Vec<ChannelPremise>>,
    /// The choice and visibility premises.
    pub choices: Option<Vec<ChoicePremise>>,
    /// The bounds.
    pub bounds: Option<ProjectionBoundsDraft>,
}

/// A realizability key whose members may be absent. The optional-valued
/// premises are double options: the outer layer is the member, the inner the
/// value, so `Some(None)` ("not stated") is present.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RealizabilityKeyDraft {
    /// The FR-288 qualified definition key.
    pub definition_key: Option<String>,
    /// The strategy profile.
    pub strategy_profile: Option<String>,
    /// Group (c).
    #[serde(default, deserialize_with = "stated")]
    pub role_knowledge: Option<Option<BTreeSet<String>>>,
    /// The channel premises.
    pub channels: Option<Vec<ChannelPremise>>,
    /// The choice and visibility premises.
    pub choices: Option<Vec<ChoicePremise>>,
    /// Group (d).
    #[serde(default, deserialize_with = "stated")]
    pub environment: Option<Option<BTreeSet<String>>>,
    /// The bounds.
    pub bounds: Option<BoundsDraft>,
    /// The analyzer identity.
    pub analyzer: Option<AnalyzerIdentity>,
}

/// A member present with a value or `null`: `null` is `Some(None)`.
fn stated<'de, D, T>(deserializer: D) -> Result<Option<Option<T>>, D::Error>
where
    D: Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(deserializer).map(Some)
}

fn present<T>(member: Option<T>, name: &str) -> Result<T, MissingMember> {
    member.ok_or_else(|| MissingMember::new(name))
}

type Object = serde_json::Map<String, serde_json::Value>;

fn require(object: &Object, path: &str, members: &[&str]) -> Result<(), MissingMember> {
    for member in members {
        if !object.contains_key(*member) {
            return Err(MissingMember::new(format!("{path}.{member}")));
        }
    }
    Ok(())
}

/// Refuse the first absent member of a nested premise or the analyzer,
/// naming its path, before serde reads the document (PA-13).
fn require_nested(document: &Object) -> Result<(), MissingMember> {
    let entries = |name: &str| match document.get(name) {
        Some(serde_json::Value::Array(entries)) => entries.as_slice(),
        _ => &[],
    };
    for (at, channel) in entries("channels").iter().enumerate() {
        let serde_json::Value::Object(channel) = channel else {
            continue;
        };
        let path = format!("channels[{at}]");
        require(
            channel,
            &path,
            &[
                "channel",
                "sender",
                "receiver",
                "message_type",
                "ordering",
                "delivery",
                "capacity",
                "overflow",
            ],
        )?;
        if let Some(serde_json::Value::Object(ordering)) = channel.get("ordering") {
            if ordering.get("kind").and_then(serde_json::Value::as_str) == Some("fifo") {
                require(ordering, &format!("{path}.ordering"), &["binder", "key"])?;
            }
        }
    }
    for (at, choice) in entries("choices").iter().enumerate() {
        if let serde_json::Value::Object(choice) = choice {
            require(
                choice,
                &format!("choices[{at}]"),
                &["choice", "owner", "visible"],
            )?;
        }
    }
    if let Some(serde_json::Value::Object(analyzer)) = document.get("analyzer") {
        require(analyzer, "analyzer", &["identity", "version"])?;
    }
    Ok(())
}

impl ProtocolAnalysisKey {
    /// Build a projection key, refusing the first absent member (PA-13).
    ///
    /// # Errors
    ///
    /// [`MissingMember`] naming the first absent member in key order.
    pub fn projection(draft: ProjectionKeyDraft) -> Result<Self, MissingMember> {
        let definition_key = present(draft.definition_key, "definition_key")?;
        let role = present(draft.role, "role")?;
        let profile = present(draft.profile, "profile")?;
        let mut channels = present(draft.channels, "channels")?;
        let mut choices = present(draft.choices, "choices")?;
        let max_depth = present(
            present(draft.bounds, "bounds")?.max_depth,
            "bounds.max_depth",
        )?;
        channels.sort();
        choices.sort();
        Ok(Self::Projection(ProjectionKey {
            definition_key,
            role,
            profile,
            channels,
            choices,
            bounds: Bounds {
                max_depth,
                max_history: None,
            },
        }))
    }

    /// Build a realizability key, refusing the first absent member (PA-13).
    ///
    /// # Errors
    ///
    /// [`MissingMember`] naming the first absent member in key order.
    pub fn realizability(draft: RealizabilityKeyDraft) -> Result<Self, MissingMember> {
        let definition_key = present(draft.definition_key, "definition_key")?;
        let strategy_profile = present(draft.strategy_profile, "strategy_profile")?;
        let role_knowledge = present(draft.role_knowledge, "role_knowledge")?;
        let mut channels = present(draft.channels, "channels")?;
        let mut choices = present(draft.choices, "choices")?;
        let environment = present(draft.environment, "environment")?;
        let bounds = present(draft.bounds, "bounds")?;
        let max_depth = present(bounds.max_depth, "bounds.max_depth")?;
        let max_history = present(bounds.max_history, "bounds.max_history")?;
        let analyzer = present(draft.analyzer, "analyzer")?;
        channels.sort();
        choices.sort();
        Ok(Self::Realizability(RealizabilityKey {
            definition_key,
            strategy_profile,
            premises: ProtocolPremises {
                channels,
                choices,
                role_knowledge,
                environment,
            },
            bounds: Bounds {
                max_depth,
                max_history: Some(max_history),
            },
            analyzer,
        }))
    }

    /// Read a stored key, rebuilding it through the builder so an absent
    /// member is refused exactly as the builder refuses it (PA-13).
    ///
    /// # Errors
    ///
    /// [`KeyReadError::Missing`] naming the absent member (a nested one by
    /// its path), [`KeyReadError::UnknownKind`] for a `kind` of no key,
    /// [`KeyReadError::Malformed`] for a member in a shape the key does not
    /// admit, such as `bounds.max_history` on a projection key.
    pub fn from_json(text: &str) -> Result<Self, KeyReadError> {
        let mut document: serde_json::Map<String, serde_json::Value> = serde_json::from_str(text)?;
        let kind = document
            .remove("kind")
            .ok_or_else(|| MissingMember::new("kind"))?;
        require_nested(&document)?;
        match kind.as_str() {
            Some("projection") => {
                let draft = serde_json::from_value(document.into())?;
                Ok(Self::projection(draft)?)
            }
            Some("realizability") => {
                let draft = serde_json::from_value(document.into())?;
                Ok(Self::realizability(draft)?)
            }
            _ => Err(KeyReadError::UnknownKind(kind.to_string())),
        }
    }

    /// This key's stored structured value.
    ///
    /// # Errors
    ///
    /// A serialization error, which no key value produces.
    pub fn to_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string(self)
    }
}
