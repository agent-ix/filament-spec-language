// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-364's fairness member as read, with the declaration key and the
//! FR-201 effective identity it names.

use core::fmt;

use filament_checked::key::DeclarationKey;
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// A declaration key, its package and node.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct DeclarationKeyWire {
    pub(crate) package: String,
    pub(crate) node: String,
}

impl DeclarationKeyWire {
    pub(crate) fn typed(&self) -> DeclarationKey {
        DeclarationKey {
            package: self.package.clone(),
            node: self.node.clone(),
        }
    }
}

impl From<&DeclarationKey> for DeclarationKeyWire {
    fn from(value: &DeclarationKey) -> Self {
        Self {
            package: value.package.clone(),
            node: value.node.clone(),
        }
    }
}

/// FSpec FR-364's fairness member as read.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct FairnessRead {
    /// `weak` or `strong`.
    pub kind: FairnessKindRead,
    /// `whole` or `each`.
    pub granularity: FairnessGranularityRead,
    /// The resolved operation.
    pub operation: FairnessOperationRead,
}

impl FairnessRead {
    /// The typed constraint this record restores.
    pub(crate) fn typed(&self) -> filament_semantic_value::fairness::FairnessConstraint {
        use filament_semantic_value::fairness::{
            FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
        };
        FairnessConstraint::new(
            match self.kind {
                FairnessKindRead::Weak => FairnessKind::Weak,
                FairnessKindRead::Strong => FairnessKind::Strong,
            },
            FairnessOperation::new(
                self.operation.declaring_type.typed(),
                self.operation.name.clone(),
            ),
            match self.granularity {
                FairnessGranularityRead::Whole => FairnessGranularity::Whole,
                FairnessGranularityRead::Each => FairnessGranularity::Each,
            },
        )
    }
}

impl EffectiveIdRead {
    /// The typed identity, built from its root owner down without recursion.
    pub(crate) fn typed(&self) -> filament_exact::EffectiveId {
        let key = |original: &DeclarationKeyWire| {
            filament_exact::OriginalDeclarationKey::new(
                original.package.clone(),
                original.node.clone(),
            )
        };
        let mut members = Vec::new();
        let mut root = self;
        while let Some(owner) = root.owner_effective_type.as_deref() {
            members.push(&root.original);
            root = owner;
        }
        members.iter().rev().fold(
            filament_exact::EffectiveId::new(None, key(&root.original)),
            |owner, original| filament_exact::EffectiveId::new(Some(owner), key(original)),
        )
    }
}

/// A fairness kind as read.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FairnessKindRead {
    /// Weak fairness.
    Weak,
    /// Strong fairness.
    Strong,
}

/// A fairness granularity as read.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum FairnessGranularityRead {
    /// Whole-operation fairness.
    Whole,
    /// Per-invocation fairness.
    Each,
}

/// A fairness operation as read.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct FairnessOperationRead {
    /// The declaring type's FR-201 effective identity.
    pub declaring_type: EffectiveIdRead,
    /// The resolved operation name.
    pub name: String,
}

/// FR-201's recursive effective identity as read.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
#[allow(
    dead_code,
    reason = "the closed read shape validates every field during deserialization"
)]
pub struct EffectiveIdRead {
    /// The owner's effective type, `null` at the root.
    #[serde(deserialize_with = "nullable")]
    pub(crate) owner_effective_type: Option<Box<EffectiveIdRead>>,
    /// The original declaration key.
    pub(crate) original: DeclarationKeyWire,
}

enum Shown<'a> {
    Identity(&'a EffectiveIdRead),
    Owner(Option<&'a EffectiveIdRead>),
}

impl fmt::Debug for EffectiveIdRead {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Identity(self), |node| match node {
            Shown::Identity(identity) => DebugNode::record(
                "EffectiveIdRead",
                [
                    (
                        "owner_effective_type",
                        DebugField::Node(Shown::Owner(identity.owner_effective_type.as_deref())),
                    ),
                    ("original", DebugField::Value(&identity.original)),
                ],
            ),
            Shown::Owner(None) => DebugNode::unit("None"),
            Shown::Owner(Some(owner)) => {
                DebugNode::tuple("Some", [DebugField::Node(Shown::Identity(owner))])
            }
        })
    }
}

impl Drop for EffectiveIdRead {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        let mut next = self.owner_effective_type.take();
        while let Some(mut owner) = next {
            next = owner.owner_effective_type.take();
        }
    }
}

/// A member that must be present and may be `null`.
pub(crate) fn nullable<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(decoder)
}
