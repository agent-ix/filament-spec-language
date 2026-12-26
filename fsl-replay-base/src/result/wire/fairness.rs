// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FR-364 fairness member and the strong-fairness warning that carries it.

use core::fmt;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;

use crate::result::CauseCodecError;

/// FR-133 (ADR-019 SV-6): a strong constraint that would exclude a
/// reproduced lasso and that its clause does not carry. It is a
/// warning-severity diagnostic, [`Self::CODE`], on the item's terminal
/// record, outside the counterexample, its replay identity and the
/// obligation identity, and it changes no verdict.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StrongFairnessHint {
    /// The suggested constraint: kind `Strong`, the operation and the
    /// granularity.
    #[serde(
        rename = "constraint",
        serialize_with = "write_hint_constraint",
        deserialize_with = "read_hint_constraint"
    )]
    pub suggested: FairnessConstraint,
    /// For a `Each` hint, the transition identity that is enabled in the
    /// loop and never taken.
    #[serde(
        serialize_with = "write_hint_identity",
        deserialize_with = "read_hint_identity"
    )]
    pub identity: Option<ModelTransition>,
    /// The first loop position (zero-based from the loop's entry, so the
    /// loop's first state is 0 whatever the stem's length) at which the
    /// operation, or for `Each` the identity, is enabled.
    #[serde(
        rename = "position",
        serialize_with = "write_hint_position",
        deserialize_with = "read_hint_position"
    )]
    pub first_enabled_position: u64,
}

#[implements("FR-621-AC-37")]
fn write_hint_constraint<S: serde::Serializer>(
    constraint: &FairnessConstraint,
    writer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    fairness_wire(constraint)
        .map_err(serde::ser::Error::custom)?
        .serialize(writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_constraint<'de, D: serde::Deserializer<'de>>(
    reader: D,
) -> Result<FairnessConstraint, D::Error> {
    use serde::Deserialize;
    // A serde impl has no reader context: the fixed serde wire limits apply.
    let (bounds, storage) = crate::shared_wire::serde_context();
    let constraint = FairnessRead::deserialize(reader)?
        .typed(bounds, storage)
        .map_err(|_| {
            serde::de::Error::custom("a constraint exceeds the fixed serde wire limits")
        })?;
    if constraint.kind() != FairnessKind::Strong {
        return Err(serde::de::Error::custom(
            "a strong-fairness warning requires a strong constraint",
        ));
    }
    Ok(constraint)
}

#[implements("FR-621-AC-37")]
fn write_hint_identity<S: serde::Serializer>(
    identity: &Option<ModelTransition>,
    writer: S,
) -> Result<S::Ok, S::Error> {
    use serde::Serialize;
    identity
        .as_ref()
        .map(crate::shared_wire::TransitionIdentity::borrowed)
        .serialize(writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_identity<'de, D: serde::Deserializer<'de>>(
    reader: D,
) -> Result<Option<ModelTransition>, D::Error> {
    use serde::Deserialize;
    Option::<crate::shared_wire::TransitionIdentity<'static>>::deserialize(reader)
        .map(|identity| identity.map(crate::shared_wire::TransitionIdentity::into_model))
}

#[implements("FR-621-AC-37")]
fn write_hint_position<S: serde::Serializer>(position: &u64, writer: S) -> Result<S::Ok, S::Error> {
    crate::shared_wire::write_safe_count(*position, writer)
}

#[implements("FR-621-AC-38")]
fn read_hint_position<'de, D: serde::Deserializer<'de>>(reader: D) -> Result<u64, D::Error> {
    crate::shared_wire::read_safe_count(reader)
}

impl StrongFairnessHint {
    /// The diagnostic code of a hint.
    pub const CODE: &'static str = "fairness.strong-would-exclude";
}

/// The canonical FR-364 fairness member `{kind, operation, granularity}`.
#[doc(hidden)]
pub fn fairness_wire(
    constraint: &filament_semantic_value::fairness::FairnessConstraint,
) -> Result<Box<RawValue>, CauseCodecError> {
    let bytes = filament_canonical::to_vec(constraint, filament_canonical::Limits::new(u64::MAX))?;
    Ok(serde_json::from_slice(&bytes)?)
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

/// Internal operations on [`FairnessRead`] used by higher replay layers.
#[doc(hidden)]
pub trait FairnessReadExt: Sized {
    /// The typed constraint this record restores, under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop constructing the declaring type's identity.
    fn typed(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_semantic_value::fairness::FairnessConstraint, filament_exact::Stop>;
}

impl FairnessReadExt for FairnessRead {
    fn typed(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_semantic_value::fairness::FairnessConstraint, filament_exact::Stop> {
        use filament_semantic_value::fairness::{
            FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
        };
        Ok(FairnessConstraint::new(
            match self.kind {
                FairnessKindRead::Weak => FairnessKind::Weak,
                FairnessKindRead::Strong => FairnessKind::Strong,
            },
            FairnessOperation::new(
                self.operation.declaring_type.typed(bounds, storage)?,
                self.operation.name.clone(),
            ),
            match self.granularity {
                FairnessGranularityRead::Whole => FairnessGranularity::Whole,
                FairnessGranularityRead::Each => FairnessGranularity::Each,
            },
        ))
    }
}

/// Internal operations on [`EffectiveIdRead`] used by higher replay layers.
#[doc(hidden)]
pub trait EffectiveIdReadExt: Sized {
    /// The typed identity, built from its root owner down without recursion,
    /// under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop constructing an identity.
    fn typed(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_exact::EffectiveId, filament_exact::Stop>;
}

impl EffectiveIdReadExt for EffectiveIdRead {
    #[implements("NFR-011-AC-4")]
    fn typed(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_exact::EffectiveId, filament_exact::Stop> {
        let key = |original: &DeclarationKeyWire| {
            filament_exact::OriginalDeclarationKey::construct(
                original.package.clone(),
                original.node.clone(),
                bounds,
                storage,
            )
        };
        let mut members = vec![&self.original];
        let mut held = self;
        while let Some(owner) = held.owner_effective_type.as_deref() {
            members.push(&owner.original);
            held = owner;
        }
        let links = members.into_iter().rev().map(key);
        let effective = filament_exact::EffectiveId::from_chain(links, bounds, storage)?;
        Ok(effective.expect("the chain holds at least its own declaration"))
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

/// A declaration key, its package and node.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct DeclarationKeyWire {
    pub package: String,
    pub node: String,
}

impl DeclarationKeyWire {
    #[doc(hidden)]
    pub fn typed(&self) -> DeclarationKey {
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

/// A member that must be present and may be `null`.
#[doc(hidden)]
pub fn nullable<'de, D, T>(decoder: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    Option::<T>::deserialize(decoder)
}

#[cfg(feature = "test-support")]
impl EffectiveIdRead {
    /// Wrap a test identity in the next level of its owner chain.
    pub fn fixture_child(self, original: DeclarationKeyWire) -> Self {
        Self {
            owner_effective_type: Some(Box::new(self)),
            original,
        }
    }

    /// Borrow the fixture's original effective owner, when present.
    pub fn fixture_owner(&self) -> Option<&Self> {
        self.owner_effective_type.as_deref()
    }
    /// Borrow the original declaration identity retained by the fixture.
    pub fn fixture_original(&self) -> &DeclarationKeyWire {
        &self.original
    }
}

#[doc(hidden)]
pub fn bind_owner(parent: &mut EffectiveIdRead, owner: EffectiveIdRead) {
    parent.owner_effective_type = Some(Box::new(owner));
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::{fixture_bounds, fixture_storage};
    use ix_trace_rs::trace;

    /// The bytes allocated to build the identity a read form of `links`
    /// declarations holds.
    fn bytes_to_type(links: usize) -> u64 {
        let form = (0..links).fold(None, |owner, level| {
            Some(Box::new(EffectiveIdRead {
                owner_effective_type: owner,
                original: DeclarationKeyWire {
                    package: "p".to_owned(),
                    node: format!("n{level:06}"),
                },
            }))
        });
        let form = form.expect("the chain has a link");
        let (bounds, storage) = (fixture_bounds(), fixture_storage());
        let mut typed = None;
        let measured = allocation_counter::measure(|| {
            typed = form.typed(bounds, storage).ok();
        });
        assert_eq!(typed.expect("the chain builds").owner_chain().len(), links);
        measured.bytes_total
    }

    #[trace("NFR-011-AC-4")]
    #[test]
    fn typing_a_read_owner_chain_allocates_in_proportion_to_its_length() {
        let _ = allocation_counter::measure(|| {});
        let (short, long) = (bytes_to_type(256), bytes_to_type(1024));
        assert!(long < 6 * short, "{short} bytes became {long}");
    }
}
