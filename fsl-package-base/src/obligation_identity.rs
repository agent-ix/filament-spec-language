// SPDX-License-Identifier: AGPL-3.0-or-later
//! O-09: structural identity of one checked obligation.

use alloc::{
    boxed::Box,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
use ix_trace_rs::implements;

use filament_exact::{NodeKey, Origin, PathSegment, Role};
use fsl_foundation::bound::ProofBound;
use serde::{
    de::Error as _, ser::Error as _, ser::SerializeMap, ser::SerializeSeq, Deserialize,
    Deserializer, Serialize, Serializer,
};

const MAX_OBLIGATION_NODE_DEPTH: usize = 32;

/// The identity of the domain package that owns an obligation.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModelIdentity(String);

impl ModelIdentity {
    /// The identity text of the selected domain package.
    pub fn new(identity: impl Into<String>) -> Self {
        Self(identity.into())
    }

    /// The identity text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl From<&filament_checked::model::domain_package::DomainPackageRef> for ModelIdentity {
    fn from(selection: &filament_checked::model::domain_package::DomainPackageRef) -> Self {
        Self(selection.identity.clone())
    }
}

/// The structural identity of one obligation: its node, optional owning
/// domain package, and occurrence ordinal.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObligationIdentity(Box<ObligationParts>);

/// Stable category for a rejected serialized obligation identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ObligationIdentityCodecErrorCode {
    /// A nested node exceeded the supported depth.
    NestingLimit,
    /// A node key failed its owning constructor's shape validation.
    InvalidNode,
    /// The caller's bounds, cancellation or storage owner stopped the decode.
    Stopped,
}

/// A typed error from the obligation identity wire codec.
#[derive(Debug)]
pub struct ObligationIdentityCodecError {
    /// Stable failure category.
    pub(crate) code: ObligationIdentityCodecErrorCode,
    /// Diagnostic detail.
    detail: String,
    source: Option<filament_exact::InvalidNodeKey>,
}

impl fmt::Display for ObligationIdentityCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.code, self.detail)
    }
}

impl core::error::Error for ObligationIdentityCodecError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        self.source
            .as_ref()
            .map(|source| source as &(dyn core::error::Error + 'static))
    }
}

/// Why a claim occurrence could not be represented as an obligation identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObligationIdentityError {
    /// The source occurrence ordinal exceeds the O-09 `u32` identity field.
    ClaimOrdinalOutOfRange {
        /// The original source occurrence ordinal.
        ordinal: u64,
    },
    /// Two declared domains of a `process-provider` identity name one domain
    /// key.
    DuplicateDomainKey,
}

impl fmt::Display for ObligationIdentityError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ClaimOrdinalOutOfRange { ordinal } => {
                write!(f, "claim occurrence ordinal {ordinal} exceeds u32::MAX")
            }
            Self::DuplicateDomainKey => {
                write!(f, "two declared domains name one domain key")
            }
        }
    }
}

impl core::error::Error for ObligationIdentityError {}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct ObligationParts {
    node: NodeKey,
    model: Option<ModelIdentity>,
    ordinal: u32,
    process_provider: Option<ProcessProviderParts>,
}

/// The members of a `process-provider` identity beyond node and ordinal.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ProcessProviderParts {
    role: Role,
    declared_domains: std::sync::Arc<[ProofBound]>,
}

impl Ord for ProcessProviderParts {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.role.cmp(&other.role).then_with(|| {
            self.declared_domains
                .iter()
                .map(|bound| (bound.domain(), bound.bound()))
                .cmp(
                    other
                        .declared_domains
                        .iter()
                        .map(|bound| (bound.domain(), bound.bound())),
                )
        })
    }
}

impl PartialOrd for ProcessProviderParts {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl ObligationIdentity {
    /// The identity of a checked claim occurrence.
    ///
    /// # Errors
    ///
    /// Returns [`ObligationIdentityError::ClaimOrdinalOutOfRange`] when its
    /// source occurrence ordinal exceeds `u32::MAX`.
    #[implements("FR-201-AC-87")]
    pub fn from_claim_occurrence(
        claim: &filament_semantic_value::provenance::OccurrenceKey,
    ) -> Result<Self, ObligationIdentityError> {
        let ordinal = claim.origin().ordinal();
        let ordinal = u32::try_from(ordinal)
            .map_err(|_| ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal })?;
        Ok(Self::new(claim.node().clone(), None, ordinal))
    }

    /// The obligation of `node` owned by `model` at occurrence `ordinal`.
    pub fn new(node: NodeKey, model: Option<ModelIdentity>, ordinal: u32) -> Self {
        Self(Box::new(ObligationParts {
            node,
            model,
            ordinal,
            process_provider: None,
        }))
    }

    /// The `process-provider` identity of `node` at `origin` over the
    /// item's declared domains `domains` (FSL FR-290-AC-13): the tuple
    /// `declared_domains`, `node`, `obligation_kind` `value-validity`,
    /// `occurrence_key` (role, ordinal) and `subject_kind`
    /// `process-provider`. The domains are held ascending by domain key, so
    /// the order given does not matter. No domain gives an empty list.
    ///
    /// # Errors
    ///
    /// Returns [`ObligationIdentityError::ClaimOrdinalOutOfRange`] when the
    /// occurrence ordinal exceeds `u32::MAX`, and
    /// [`ObligationIdentityError::DuplicateDomainKey`] when two domains name
    /// one key.
    #[implements("FR-290-AC-13")]
    pub fn process_provider(
        node: NodeKey,
        origin: &Origin,
        domains: Vec<ProofBound>,
    ) -> Result<Self, ObligationIdentityError> {
        let ordinal = origin.ordinal();
        let ordinal = u32::try_from(ordinal)
            .map_err(|_| ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal })?;
        let mut declared_domains = domains;
        declared_domains.sort_by(|left, right| left.domain().cmp(right.domain()));
        if declared_domains
            .windows(2)
            .any(|pair| pair[0].domain() == pair[1].domain())
        {
            return Err(ObligationIdentityError::DuplicateDomainKey);
        }
        Ok(Self(Box::new(ObligationParts {
            node,
            model: None,
            ordinal,
            process_provider: Some(ProcessProviderParts {
                role: origin.role().clone(),
                declared_domains: declared_domains.into(),
            }),
        })))
    }

    /// The declared domains of a `process-provider` identity, ascending by
    /// domain key; `None` for every other identity.
    pub fn declared_domains(&self) -> Option<&[ProofBound]> {
        self.0
            .process_provider
            .as_ref()
            .map(|parts| &*parts.declared_domains)
    }

    /// The occurrence role of a `process-provider` identity; `None` for
    /// every other identity.
    pub fn occurrence_role(&self) -> Option<&Role> {
        self.0.process_provider.as_ref().map(|parts| &parts.role)
    }

    /// The claim or obligation node.
    pub fn node(&self) -> &NodeKey {
        &self.0.node
    }

    /// The owning model, if any.
    pub fn model(&self) -> Option<&ModelIdentity> {
        self.0.model.as_ref()
    }

    /// The occurrence ordinal.
    pub fn ordinal(&self) -> u32 {
        self.0.ordinal
    }
}

impl fmt::Display for ObligationIdentity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&fsl_foundation::identity_text::node_for_message(
            &self.0.node,
        ))?;
        if let Some(model) = &self.0.model {
            write!(f, "@{}", model.as_str())?;
        }
        write!(f, "#{}", self.0.ordinal)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ModelIdentityWire {
    identity: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct NodeIdentityWire {
    package: String,
    path: Vec<NodeSegmentWire>,
    ordinal: u64,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum NodeSegmentWire {
    Text(String),
    Node(NodeIdentityWire),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ObligationIdentityWire {
    node: NodeIdentityWire,
    #[serde(default)]
    model: Option<ModelIdentityWire>,
    ordinal: u32,
}

fn node_from_wire(
    wire: NodeIdentityWire,
    depth: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeKey, ObligationIdentityCodecError> {
    if depth > MAX_OBLIGATION_NODE_DEPTH {
        return Err(ObligationIdentityCodecError {
            code: ObligationIdentityCodecErrorCode::NestingLimit,
            detail: "the obligation node nests past the supported depth".into(),
            source: None,
        });
    }
    let path = wire
        .path
        .into_iter()
        .map(|segment| match segment {
            NodeSegmentWire::Text(text) => Ok(PathSegment::Text(text)),
            NodeSegmentWire::Node(node) => {
                node_from_wire(node, depth + 1, bounds, storage).map(PathSegment::Node)
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    NodeKey::construct(wire.package, path, wire.ordinal, bounds, storage).map_err(|stop| match stop
    {
        filament_exact::Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => {
            ObligationIdentityCodecError {
                code: ObligationIdentityCodecErrorCode::InvalidNode,
                detail: error.to_string(),
                source: Some(error),
            }
        }
        stop => ObligationIdentityCodecError {
            code: ObligationIdentityCodecErrorCode::Stopped,
            detail: alloc::format!("{stop:?}"),
            source: None,
        },
    })
}

impl ObligationIdentity {
    /// Decode the state-frame wire form under the caller's bounds and live
    /// storage owner.
    ///
    /// # Errors
    ///
    /// The deserializer's refusal, a malformed or too deeply nested node, or
    /// the caller's stop.
    pub fn deserialize_bounded<'de, D: Deserializer<'de>>(
        deserializer: D,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, D::Error> {
        let wire = ObligationIdentityWire::deserialize(deserializer)?;
        let node = node_from_wire(wire.node, 1, bounds, storage).map_err(D::Error::custom)?;
        Ok(Self::new(
            node,
            wire.model.map(|model| ModelIdentity::new(model.identity)),
            wire.ordinal,
        ))
    }
}

struct NodeIdentityView<'a> {
    key: &'a NodeKey,
    depth: usize,
}

struct NodeSegmentsView<'a> {
    key: &'a NodeKey,
    depth: usize,
}

#[derive(Serialize)]
struct TextSegmentView<'a> {
    text: &'a str,
}

#[derive(Serialize)]
struct NodeSegmentView<'a> {
    node: NodeIdentityView<'a>,
}

impl Serialize for NodeSegmentsView<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let path = filament_exact::RankedNode::segments(self.key);
        let mut sequence = serializer
            .serialize_seq(Some(filament_exact::RankedNode::segments(self.key).count()))?;
        for segment in path {
            match segment {
                filament_exact::RankedSegment::Leaf { text, .. } => {
                    sequence.serialize_element(&TextSegmentView { text })?;
                }
                filament_exact::RankedSegment::Child(key) => {
                    sequence.serialize_element(&NodeSegmentView {
                        node: NodeIdentityView {
                            key,
                            depth: self.depth + 1,
                        },
                    })?
                }
            }
        }
        sequence.end()
    }
}

impl Serialize for NodeIdentityView<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if self.depth > MAX_OBLIGATION_NODE_DEPTH {
            return Err(S::Error::custom(
                "the obligation node nests past the supported depth",
            ));
        }
        let mut map = serializer.serialize_map(Some(3))?;
        map.serialize_entry("package", self.key.package())?;
        map.serialize_entry(
            "path",
            &NodeSegmentsView {
                key: self.key,
                depth: self.depth,
            },
        )?;
        map.serialize_entry("ordinal", &self.key.ordinal())?;
        map.end()
    }
}

#[derive(Serialize)]
struct ModelIdentityView<'a> {
    identity: &'a str,
}

impl Serialize for ObligationIdentity {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if self.0.process_provider.is_some() {
            return Err(S::Error::custom(
                "process-provider identities do not use the state-frame obligation wire form",
            ));
        }
        let model = self.model();
        let mut map = serializer.serialize_map(Some(2 + usize::from(model.is_some())))?;
        map.serialize_entry(
            "node",
            &NodeIdentityView {
                key: self.node(),
                depth: 1,
            },
        )?;
        if let Some(model) = model {
            map.serialize_entry(
                "model",
                &ModelIdentityView {
                    identity: model.as_str(),
                },
            )?;
        }
        map.serialize_entry("ordinal", &self.ordinal())?;
        map.end()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::borrow::ToOwned;
    use alloc::vec;
    use filament_exact::{Origin, PathSegment, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use ix_trace_rs::trace;

    use crate::wire_id::test_limits::limits;

    /// Two nodes with one ordinal and as many path segments have the same
    /// kernel `Debug` text, so the written identity must spell the node.
    #[test]
    #[trace("FR-201-AC-87")]
    fn distinct_nodes_are_written_as_distinct_obligations() {
        let written = |name: &str| {
            let node = make("pkg", vec![PathSegment::Text(name.to_owned())], 0);
            ObligationIdentity::new(node, None, 0).to_string()
        };
        assert_ne!(written("first"), written("second"));
    }

    fn make(package: &str, path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
        let (bounds, storage) = limits();
        NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage).unwrap()
    }

    fn node(ordinal: u64) -> NodeKey {
        make("pkg", vec![PathSegment::Text("claim".to_owned())], ordinal)
    }

    fn origin(role: &str, ordinal: u64) -> Origin {
        let (bounds, storage) = limits();
        let role = Role::construct(role.to_owned(), &bounds, &storage).unwrap();
        Origin::construct(role, ordinal, &bounds, &storage).unwrap()
    }

    fn decode<'de, D: Deserializer<'de>>(source: D) -> Result<ObligationIdentity, D::Error> {
        let (bounds, storage) = limits();
        ObligationIdentity::deserialize_bounded(source, &bounds, &storage)
    }

    fn nested_wire_node(depth: usize) -> serde_json::Value {
        let mut node = serde_json::json!({
            "package": "leaf",
            "path": [],
            "ordinal": 0,
        });
        for level in 1..depth {
            node = serde_json::json!({
                "package": "nested",
                "path": [{ "node": node }],
                "ordinal": level,
            });
        }
        node
    }

    #[trace("FSpec-FR-015-AC-138", "FSpec-FR-015-AC-139")]
    #[test]
    fn obligation_identity_serde_keeps_the_state_frame_wire_shape() {
        let identity = ObligationIdentity::new(
            make("pkg", vec![PathSegment::Text("claim".to_owned())], 7),
            Some(ModelIdentity::new("model")),
            3,
        );
        let json = serde_json::to_string(&identity).expect("serialize the identity");
        assert_eq!(
            json,
            r#"{"node":{"package":"pkg","path":[{"text":"claim"}],"ordinal":7},"model":{"identity":"model"},"ordinal":3}"#
        );
        let decoded = decode(&mut serde_json::Deserializer::from_str(&json))
            .expect("read the identity through its owner");
        assert_eq!(decoded, identity);
    }

    #[trace("FSpec-FR-015-AC-138")]
    #[test]
    fn obligation_identity_serde_accepts_the_maximum_nested_node_depth() {
        let mut node = make("leaf", vec![PathSegment::Text("leaf".into())], 0);
        for ordinal in 1..MAX_OBLIGATION_NODE_DEPTH as u64 {
            node = make("nested", vec![PathSegment::Node(node)], ordinal);
        }
        let identity = ObligationIdentity::new(node, None, 0);
        let json = serde_json::to_string(&identity).expect("serialize the deepest supported key");
        let decoded = decode(&mut serde_json::Deserializer::from_str(&json))
            .expect("read the deepest supported key");
        assert_eq!(decoded, identity);
    }

    #[trace("FSpec-FR-015-AC-138")]
    #[test]
    fn obligation_identity_serde_rejects_nodes_past_the_depth_limit() {
        let value = serde_json::json!({ "node": nested_wire_node(MAX_OBLIGATION_NODE_DEPTH + 1), "ordinal": 0 });
        let error = decode(value).expect_err("a nested key beyond the limit must be refused");
        assert!(error.to_string().contains("NestingLimit"));
    }

    #[trace("FSpec-FR-015-AC-139")]
    #[test]
    fn obligation_identity_serde_requires_the_node_and_occurrence_ordinal() {
        let missing_node = serde_json::json!({ "ordinal": 0 });
        let error = decode(missing_node).expect_err("the structural node is required");
        assert!(error.to_string().contains("node"));

        let missing_ordinal = serde_json::json!({
            "node": nested_wire_node(1),
        });
        let error = decode(missing_ordinal).expect_err("the occurrence ordinal is required");
        assert!(error.to_string().contains("ordinal"));
    }

    #[test]
    fn identity_equality_is_componentwise() {
        let a = ObligationIdentity::new(node(7), None, 0);
        assert_eq!(a, ObligationIdentity::new(node(7), None, 0));
        assert_ne!(a, ObligationIdentity::new(node(8), None, 0));
        assert_ne!(a, ObligationIdentity::new(node(7), None, 1));
        assert_ne!(
            a,
            ObligationIdentity::new(node(7), Some(ModelIdentity::new("m")), 0)
        );
    }

    #[test]
    fn claim_occurrence_mints_the_obligation_identity() {
        let claim = OccurrenceKey::new(node(3), origin("claim", 17));
        assert_eq!(
            ObligationIdentity::from_claim_occurrence(&claim),
            Ok(ObligationIdentity::new(node(3), None, 17))
        );
    }

    #[trace("TC-3243", "FR-201-AC-87")]
    #[test]
    fn claim_occurrence_ordinals_above_u32_are_not_aliased() {
        let node_key = node(3);
        let max = OccurrenceKey::new(node_key.clone(), origin("claim", u64::from(u32::MAX)));
        let overflow = OccurrenceKey::new(node_key, origin("claim", u64::from(u32::MAX) + 1));

        assert_eq!(
            ObligationIdentity::from_claim_occurrence(&max),
            Ok(ObligationIdentity::new(node(3), None, u32::MAX))
        );
        assert_eq!(
            ObligationIdentity::from_claim_occurrence(&overflow),
            Err(ObligationIdentityError::ClaimOrdinalOutOfRange {
                ordinal: u64::from(u32::MAX) + 1,
            })
        );
    }
}
