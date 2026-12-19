// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

//! Original caller admission for the native reader's transient preparation.

// One shared original native-ID comparison bridge, also used by WireGraph's
// paid slot index. No raw-ID comparator or allowance is recreated here.
use ix_trace_rs::implements;

pub(crate) use crate::wire_id::compare_node_ids_with as compare_node_ids;

pub(super) mod body;
#[doc(hidden)]
pub mod caller;
pub(super) mod equality;
pub(super) mod map_funding;
pub(crate) mod native_expression;
pub(crate) mod native_type;
pub(super) mod node_map;
pub(super) mod protocol_rows;
#[doc(hidden)]
pub mod rational;
pub(super) mod text;

#[cfg(test)]
#[path = "preparation/text_support.rs"]
mod text_support;
pub(super) mod unit_copy;

/// The original reserved-decimal parser's complete digit/limb work bound.
#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(crate) fn integer_parse_work(length: usize) -> Option<usize> {
    let digits = length as u128;
    let limbs = digits.checked_mul(10)?.div_ceil(3).div_ceil(32).max(1);
    usize::try_from(digits.checked_mul(limbs)?).ok()
}

use crate::wire_id::WireGraphPreparationError;
use caller::AdmissionStopped;
use filament_contract_model::CheckedTraversalBudget;
use filament_exact::{Stop, StorageLease};

/// Why the root-context location walk stopped. `Retained` unwinds a cause
/// the borrowed provision or native lookup already holds.
pub(super) enum LocationError {
    Retained,
    Wire(WireGraphPreparationError),
}

impl From<WireGraphPreparationError> for LocationError {
    fn from(original: WireGraphPreparationError) -> Self {
        Self::Wire(original)
    }
}

impl From<Stop> for LocationError {
    fn from(stop: Stop) -> Self {
        Self::Wire(stop.into())
    }
}

impl From<std::collections::TryReserveError> for LocationError {
    fn from(original: std::collections::TryReserveError) -> Self {
        Self::Wire(WireGraphPreparationError::Allocation(original))
    }
}

/// Storage/identity operations of the original root-context location walk.
/// This selects the existing ordinary contract or borrows its actual caller.
struct LocationAdmission<'a> {
    caller: Option<&'a (dyn CheckedTraversalBudget<Error = Stop> + 'a)>,
    held: Option<StorageLease>,
    provision: Option<&'a dyn caller::ReaderProvision>,
    native: Option<&'a dyn super::native_index::NativeLookup>,
    failure: Option<super::BuildError>,
}

impl LocationAdmission<'_> {
    #[implements("FR-752-AC-26")]
    fn retain_native_failure(&mut self, original: super::TypeError) -> LocationError {
        if self.failure.is_none() {
            self.failure = Some(original.into());
        }
        LocationError::Retained
    }
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: usize) -> Result<(), LocationError> {
        if let Some(native) = self.native {
            native
                .work(units)
                .map_err(|original| self.retain_native_failure(original))?;
        }
        if let Some(provision) = self.provision {
            provision
                .work(units)
                .map_err(|AdmissionStopped| LocationError::Retained)?;
        }
        if let Some(caller) = self.caller {
            caller.bounds().poll()?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), LocationError> {
        if let Some(native) = self.native {
            native
                .storage(1, bytes)
                .map_err(|original| self.retain_native_failure(original))?;
        }
        if let Some(provision) = self.provision {
            provision
                .storage(bytes)
                .map_err(|AdmissionStopped| LocationError::Retained)?;
        }
        if let Some(caller) = self.caller {
            caller.bounds().poll()?;
            let bytes = u64::try_from(bytes).map_err(|_| WireGraphPreparationError::SizeOverflow)?;
            match &mut self.held {
                Some(held) => {
                    let total = held
                        .bytes()
                        .checked_add(bytes)
                        .ok_or(WireGraphPreparationError::SizeOverflow)?;
                    held.resize(total)?;
                }
                None => self.held = Some(caller.storage().reserve(bytes)?),
            }
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), LocationError> {
        self.work(1)?;
        self.storage(std::mem::size_of::<T>())?;
        if self.caller.is_some() || self.provision.is_some() || self.native.is_some() {
            if let Some(native) = self.native {
                native
                    .allocation(values.try_reserve_exact(1))
                    .map_err(|original| self.retain_native_failure(original))?;
            } else {
                values.try_reserve_exact(1)?;
            }
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn owner_copy(&mut self, owner: &super::Origin) -> Result<(), LocationError> {
        let text = match owner {
            super::Origin::Body { function, .. } | super::Origin::Measure { function, .. } => {
                Some(function)
            }
            super::Origin::TypeDeclaration { name } => Some(name),
            super::Origin::StateClause { clause, .. } => Some(clause),
            super::Origin::ModelOperationClause { operation, .. } => Some(operation),
            super::Origin::Expression | super::Origin::ProtocolAttempt { .. } => None,
        };
        if let Some(text) = text {
            self.work(text.len())?;
            self.storage(text.len())?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn copy(&mut self, location: &super::Location) -> Result<super::Location, LocationError> {
        self.work(1)?;
        // The containing projected node or admitted worklist slot owns the
        // inline location header. Only its actual String copy and shallow
        // parent-chain reference are new payload/reference ownership here.
        self.owner_copy(&location.origin)?;
        if location.depth() != 0 {
            self.storage(8)?;
        }
        Ok(location.clone())
    }
    #[implements("FR-226-AC-13")]
    fn child(
        &mut self,
        location: &super::Location,
        child: usize,
    ) -> Result<super::Location, LocationError> {
        self.charge_child(location)?;
        Ok(location.child(child))
    }
    /// What [`Self::child`] charges for one child of `location`. A caller that
    /// shares an already built, equal child calls this alone: the step is
    /// charged as before although no new link is retained.
    #[implements("FR-226-AC-13")]
    fn charge_child(&mut self, location: &super::Location) -> Result<(), LocationError> {
        self.work(1)?;
        // One native Link payload, its output Arc reference and (when present)
        // its parent-chain reference, per step, built or shared.
        self.storage(256)?;
        self.storage(8)?;
        if location.depth() != 0 {
            self.storage(8)?;
        }
        self.owner_copy(&location.origin)?;
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn locate_existing(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
) {
    let located = locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: None,
            held: None,
            provision: None,
            native: None,
            failure: None,
        },
    );
    assert!(
        located.is_ok(),
        "the original location walk has no admission refusal"
    );
}

#[implements("FR-226-AC-13")]
#[cfg(any(test, feature = "test-support"))]
pub(super) fn locate_with(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    caller: &dyn CheckedTraversalBudget<Error = Stop>,
) -> Result<(), WireGraphPreparationError> {
    locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: Some(caller),
            held: None,
            provision: None,
            native: None,
            failure: None,
        },
    )
    .map_err(|original| match original {
        LocationError::Wire(original) => original,
        LocationError::Retained => unreachable!("a caller-only walk retains no borrowed cause"),
    })
}

#[implements("FR-226-AC-13")]
pub(super) fn locate_with_provision(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    provision: &dyn caller::ReaderProvision,
) -> Result<(), super::BuildError> {
    locate_using(
        projection,
        root,
        owner,
        &mut LocationAdmission {
            caller: None,
            held: None,
            provision: Some(provision),
            native: None,
            failure: None,
        },
    )
    .map_err(|original| {
        if let LocationError::Wire(original) = original {
            provision.fail(original.into());
        }
        super::BuildError::Preparation
    })
}

/// Preserve original first-position/coercion policy while borrowing child
/// indices instead of cloning their list. The caller already owns `owner` and
/// moves its original text into the root; no new source position is invented.
#[implements("FR-226-AC-13")]
fn locate_using(
    projection: &mut super::ReaderProtocolProjection,
    root: usize,
    owner: super::Origin,
    admission: &mut LocationAdmission<'_>,
) -> Result<(), LocationError> {
    let mut pending = Vec::new();
    admission.push(&mut pending, (root, super::Location::root(owner)))?;
    while let Some((index, location)) = pending.pop() {
        admission.work(1)?;
        let Some(node) = projection.nodes.get_mut(index) else {
            continue;
        };
        if node.location.is_some() {
            continue;
        }
        let coerced = matches!(node.kind, super::NodeKind::Coerce(..));
        node.location = Some(admission.copy(&location)?);
        if coerced {
            // Keep the original forward push order for implicit coercions.
            for &child in &node.children {
                let location = admission.copy(&location)?;
                admission.push(&mut pending, (child, location))?;
            }
        } else {
            for (position, &child) in node.children.iter().enumerate().rev() {
                let location = admission.child(&location, position)?;
                admission.push(&mut pending, (child, location))?;
            }
        }
    }
    Ok(())
}
