// SPDX-License-Identifier: AGPL-3.0-or-later
//! Strong comparison of the original immutable origin backing and view.

use std::sync::Arc;

use filament_exact::{EffectiveId, NodeKey};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::FieldRef;

use super::super::{ReferenceOriginBuilder, ReferenceOriginLocus, ReferenceOrigins};

/// The caller's original comparison owner. No payload is retained, copied or
/// normalised by this interface. Each inspection is admitted before it runs.
pub trait ReferenceOriginComparison {
    /// The caller's first original refusal.
    type Error;
    /// Admit one actual inspection or iterator advance, including cancellation.
    fn visit(&mut self) -> Result<(), Self::Error>;
    /// Compare original UTF-8 text after its actual comparison admission.
    fn text_equal(&mut self, left: &str, right: &str) -> Result<bool, Self::Error>;
    /// Compare original native node identities with their original owner.
    fn node_equal(&mut self, left: &NodeKey, right: &NodeKey) -> Result<bool, Self::Error>;
    /// Compare original effective declaration identities, without rendering.
    fn effective_equal(
        &mut self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, Self::Error>;
}

impl ReferenceOrigins {
    /// Compare the full original backing, selected view and original locus.
    /// Different allocation addresses alone do not imply inequality. This
    /// deliberately strong proof relation does not discard unrelated backing
    /// paths or rewrite prefix ordinals to obtain a coarser abstraction.
    ///
    /// # Errors
    /// Returns the first caller refusal before further inspection.
    pub fn proof_equal_with<C: ReferenceOriginComparison>(
        &self,
        other: &Self,
        comparison: &mut C,
    ) -> Result<bool, C::Error> {
        comparison.visit()?;
        if self.prefix != other.prefix || self.blocked != other.blocked {
            return Ok(false);
        }
        comparison.visit()?;
        let locus = match (&self.locus, &other.locus) {
            (None, None) => true,
            (Some(left), Some(right)) => {
                Arc::ptr_eq(left, right) || locus_equal(left, right, comparison)?
            }
            (None | Some(_), _) => false,
        };
        if !locus {
            return Ok(false);
        }
        comparison.visit()?;
        match (&self.backing, &other.backing) {
            (None, None) => Ok(true),
            (Some(left), Some(right)) => {
                if Arc::ptr_eq(left, right) {
                    return Ok(true);
                }
                backing_equal(left, right, comparison)
            }
            (None | Some(_), _) => Ok(false),
        }
    }
}

fn pairs<I, J, C, F>(
    mut left: I,
    mut right: J,
    comparison: &mut C,
    mut equal: F,
) -> Result<bool, C::Error>
where
    I: Iterator,
    J: Iterator,
    C: ReferenceOriginComparison,
    F: FnMut(I::Item, J::Item, &mut C) -> Result<bool, C::Error>,
{
    loop {
        comparison.visit()?;
        match (left.next(), right.next()) {
            (None, None) => return Ok(true),
            (Some(left), Some(right)) => {
                if !equal(left, right, comparison)? {
                    return Ok(false);
                }
            }
            (None | Some(_), _) => return Ok(false),
        }
    }
}

fn step_equal<C: ReferenceOriginComparison>(
    left: &PathStep,
    right: &PathStep,
    comparison: &mut C,
) -> Result<bool, C::Error> {
    comparison.visit()?;
    match (left, right) {
        (PathStep::Field(left), PathStep::Field(right)) => comparison.text_equal(left, right),
        (PathStep::OptionValue, PathStep::OptionValue) => Ok(true),
        (PathStep::Index(left), PathStep::Index(right)) => Ok(left == right),
        (PathStep::Field(_) | PathStep::OptionValue | PathStep::Index(_), _) => Ok(false),
    }
}

fn backing_equal<C: ReferenceOriginComparison>(
    left: &ReferenceOriginBuilder,
    right: &ReferenceOriginBuilder,
    comparison: &mut C,
) -> Result<bool, C::Error> {
    if !pairs(
        left.prefixes.iter(),
        right.prefixes.iter(),
        comparison,
        |left, right, c| {
            c.visit()?;
            Ok(left.parent == right.parent && step_equal(&left.step, &right.step, c)?)
        },
    )? {
        return Ok(false);
    }
    if !pairs(
        left.fields.iter(),
        right.fields.iter(),
        comparison,
        |(lp, left), (rp, right), c| {
            c.visit()?;
            if lp != rp {
                return Ok(false);
            }
            pairs(left.iter(), right.iter(), c, |(ln, lp), (rn, rp), c| {
                c.visit()?;
                Ok(lp == rp && c.text_equal(ln, rn)?)
            })
        },
    )? {
        return Ok(false);
    }
    if !pairs(
        left.options.iter(),
        right.options.iter(),
        comparison,
        |left, right, c| {
            c.visit()?;
            Ok(left == right)
        },
    )? {
        return Ok(false);
    }
    if !pairs(
        left.indices.iter(),
        right.indices.iter(),
        comparison,
        |(lp, left), (rp, right), c| {
            c.visit()?;
            if lp != rp {
                return Ok(false);
            }
            pairs(left.iter(), right.iter(), c, |left, right, c| {
                c.visit()?;
                Ok(left == right)
            })
        },
    )? {
        return Ok(false);
    }
    if !pairs(
        left.references.iter(),
        right.references.iter(),
        comparison,
        |(lp, left), (rp, right), c| {
            c.visit()?;
            Ok(lp == rp && c.node_equal(left, right)?)
        },
    )? {
        return Ok(false);
    }
    pairs(
        left.unavailable.iter(),
        right.unavailable.iter(),
        comparison,
        |left, right, c| {
            c.visit()?;
            Ok(left == right)
        },
    )
}

fn field_equal<C: ReferenceOriginComparison>(
    left: &FieldRef,
    right: &FieldRef,
    comparison: &mut C,
) -> Result<bool, C::Error> {
    comparison.visit()?;
    Ok(comparison.effective_equal(&left.owner, &right.owner)?
        && comparison.text_equal(&left.name, &right.name)?)
}

fn locus_equal<C: ReferenceOriginComparison>(
    left: &ReferenceOriginLocus,
    right: &ReferenceOriginLocus,
    comparison: &mut C,
) -> Result<bool, C::Error> {
    comparison.visit()?;
    match (left, right) {
        (ReferenceOriginLocus::Receiver, ReferenceOriginLocus::Receiver)
        | (ReferenceOriginLocus::Result, ReferenceOriginLocus::Result) => Ok(true),
        (ReferenceOriginLocus::Parameter(left), ReferenceOriginLocus::Parameter(right)) => {
            comparison.text_equal(left, right)
        }
        (
            ReferenceOriginLocus::ObjectField {
                population: lp,
                owner: lo,
                field: lf,
            },
            ReferenceOriginLocus::ObjectField {
                population: rp,
                owner: ro,
                field: rf,
            },
        ) => Ok(comparison.node_equal(lp, rp)?
            && comparison.text_equal(lo, ro)?
            && field_equal(lf, rf, comparison)?),
        (
            ReferenceOriginLocus::ContextField {
                owner: left,
                field: lf,
            },
            ReferenceOriginLocus::ContextField {
                owner: right,
                field: rf,
            },
        ) => Ok(comparison
            .node_equal(left.universe().root_type(), right.universe().root_type())?
            && comparison.effective_equal(left.object_type(), right.object_type())?
            && comparison.text_equal(left.object().as_str(), right.object().as_str())?
            && field_equal(lf, rf, comparison)?),
        (
            ReferenceOriginLocus::Receiver
            | ReferenceOriginLocus::Result
            | ReferenceOriginLocus::Parameter(_)
            | ReferenceOriginLocus::ObjectField { .. }
            | ReferenceOriginLocus::ContextField { .. },
            _,
        ) => Ok(false),
    }
}
