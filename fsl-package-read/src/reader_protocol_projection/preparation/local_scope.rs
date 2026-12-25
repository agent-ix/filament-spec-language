// SPDX-License-Identifier: AGPL-3.0-or-later
//! The frame slots of the binders in scope at a projected node.

use std::cmp::Ordering;
use std::rc::Rc;

use filament_contract_model::CheckedNodeId;
use ix_trace_rs::implements;

use super::super::BuildError;
use super::map_funding::MapFunding;

/// The two reference counts of an `Rc` block.
const RC_COUNTS: usize = 2 * std::mem::size_of::<usize>();

type Link = Option<Rc<Branch>>;

/// A binder and the slot it is read from.
struct Local {
    binder: CheckedNodeId,
    slot: usize,
}

struct Branch {
    local: Rc<Local>,
    height: usize,
    left: Link,
    right: Link,
}

/// The binders in scope, each with its slot. Every projected child holds the
/// scope it is read in, so a clone shares the whole scope and an insertion
/// copies one path of a balanced tree: `n` nested binders hold
/// O(`n` log `n`) entries together, not `n²` (ADR-030 D-1).
#[derive(Clone, Default)]
pub(in crate::reader_protocol_projection) struct LocalScope {
    root: Link,
    highest: Option<usize>,
}

impl LocalScope {
    /// The slot of `binder`.
    #[implements("FR-226-AC-13", "FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn get(
        &self,
        binder: &CheckedNodeId,
        caller: Option<MapFunding<'_>>,
    ) -> Result<Option<usize>, BuildError> {
        let mut next = self.root.as_deref();
        while let Some(branch) = next {
            next = match compare(binder, &branch.local.binder, caller)? {
                Ordering::Equal => return Ok(Some(branch.local.slot)),
                Ordering::Less => branch.left.as_deref(),
                Ordering::Greater => branch.right.as_deref(),
            };
        }
        Ok(None)
    }

    /// Bind `binder` to `slot` in this scope alone, replacing an earlier slot
    /// of it. The projector hands out ascending slots, so a replaced slot is
    /// never the highest one afterwards.
    #[implements("FR-226-AC-13", "FR-752-AC-26")]
    pub(in crate::reader_protocol_projection) fn insert(
        &mut self,
        binder: CheckedNodeId,
        slot: usize,
        caller: Option<MapFunding<'_>>,
    ) -> Result<(), BuildError> {
        reserve::<Local>(caller)?;
        let local = Rc::new(Local { binder, slot });
        self.root = Some(inserted(&self.root, local, caller)?);
        self.highest = self.highest.max(Some(slot));
        Ok(())
    }

    /// The highest slot bound in this scope.
    pub(in crate::reader_protocol_projection) fn max_slot(&self) -> Option<usize> {
        self.highest
    }
}

#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn compare(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    caller: Option<MapFunding<'_>>,
) -> Result<Ordering, BuildError> {
    match caller {
        Some(caller) => {
            caller.work(1)?;
            caller.compare(left, right)
        }
        None => Ok(left.cmp(right)),
    }
}

/// Reserve one shared block holding a `T`.
#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn reserve<T>(caller: Option<MapFunding<'_>>) -> Result<(), BuildError> {
    match caller {
        Some(caller) => caller.storage(std::mem::size_of::<T>() + RC_COUNTS),
        None => Ok(()),
    }
}

fn height(link: &Link) -> usize {
    link.as_ref().map_or(0, |branch| branch.height)
}

#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn branch(
    local: &Rc<Local>,
    left: &Link,
    right: &Link,
    caller: Option<MapFunding<'_>>,
) -> Result<Rc<Branch>, BuildError> {
    reserve::<Branch>(caller)?;
    Ok(Rc::new(Branch {
        local: Rc::clone(local),
        height: height(left).max(height(right)) + 1,
        left: left.clone(),
        right: right.clone(),
    }))
}

/// `link` with `local` bound. The recursion follows one path of a balanced
/// tree, so its depth is logarithmic in the number of binders.
#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn inserted(
    link: &Link,
    local: Rc<Local>,
    caller: Option<MapFunding<'_>>,
) -> Result<Rc<Branch>, BuildError> {
    let Some(at) = link else {
        return branch(&local, &None, &None, caller);
    };
    match compare(&local.binder, &at.local.binder, caller)? {
        Ordering::Equal => branch(&local, &at.left, &at.right, caller),
        Ordering::Less => {
            let left = inserted(&at.left, local, caller)?;
            if left.height <= height(&at.right) + 1 {
                return branch(&at.local, &Some(left), &at.right, caller);
            }
            let left = match &left.right {
                Some(inner) if inner.height > height(&left.left) => {
                    raise_right(&left.local, &left.left, inner, caller)?
                }
                _ => left,
            };
            raise_left(&at.local, &left, &at.right, caller)
        }
        Ordering::Greater => {
            let right = inserted(&at.right, local, caller)?;
            if right.height <= height(&at.left) + 1 {
                return branch(&at.local, &at.left, &Some(right), caller);
            }
            let right = match &right.left {
                Some(inner) if inner.height > height(&right.right) => {
                    raise_left(&right.local, inner, &right.right, caller)?
                }
                _ => right,
            };
            raise_right(&at.local, &at.left, &right, caller)
        }
    }
}

/// The branch of `local`, `left` and `right`, rotated so `left` is its top.
#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn raise_left(
    local: &Rc<Local>,
    left: &Rc<Branch>,
    right: &Link,
    caller: Option<MapFunding<'_>>,
) -> Result<Rc<Branch>, BuildError> {
    let lowered = branch(local, &left.right, right, caller)?;
    branch(&left.local, &left.left, &Some(lowered), caller)
}

/// The branch of `local`, `left` and `right`, rotated so `right` is its top.
#[implements("FR-226-AC-13", "FR-752-AC-26")]
fn raise_right(
    local: &Rc<Local>,
    left: &Link,
    right: &Rc<Branch>,
    caller: Option<MapFunding<'_>>,
) -> Result<Rc<Branch>, BuildError> {
    let lowered = branch(local, left, &right.left, caller)?;
    branch(&right.local, &Some(lowered), &right.right, caller)
}

#[cfg(test)]
mod tests;
