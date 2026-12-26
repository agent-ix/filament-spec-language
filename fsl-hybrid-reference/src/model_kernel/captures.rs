// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture and activation bindings read directly from the original claim.

use super::definedness::{self, Def};
use super::expression::{self, Reads, Scalar};
use super::interval;
use super::resources::{Resources, Stop};
use super::source::Source;
use filament_exact::{Rational, ValueType};
use fsl_replay::{HybridBox, HybridTri};
use fsl_semantics::check::{CheckedHybridClaim, HybridActivation};

pub(super) struct Context<'a> {
    activation: &'a HybridBox,
    values: Vec<Scalar>,
}

pub(super) enum Status {
    Ready,
    Maybe,
    Undefined,
}

impl Context<'_> {
    pub(super) fn reads<'a>(&'a self, state: &'a HybridBox) -> Reads<'a> {
        Reads {
            current: state,
            activation: self.activation,
            captures: &self.values,
        }
    }
}

/// Validate the capture declarations and activation guard in their original
/// preparation order, after the formula's atom declarations.
pub(super) fn validate<'a>(
    source: &mut Source<'a>,
    claim: &'a CheckedHybridClaim,
    resources: &Resources<'_>,
) -> Result<(), Stop> {
    for capture in &claim.captures {
        source.validate(source.root(&capture.value), resources)?;
    }
    if let HybridActivation::Each {
        guard: Some(guard), ..
    } = &claim.activation
    {
        source.validate(source.root(guard), resources)?;
    }
    Ok(())
}

/// Read each initializer once against the same activation state and the
/// preceding capture values. The declaration's native value type supplies
/// only its real extent; no numeric precision or new type policy is imposed.
pub(super) fn context<'g, 'a>(
    source: &mut Source<'g>,
    claim: &'g CheckedHybridClaim,
    state: &HybridBox,
    activation: &'a HybridBox,
    resources: &mut Resources<'_>,
) -> Result<(Context<'a>, Status), Stop> {
    let mut values = Vec::with_capacity(claim.captures.len());
    for capture in &claim.captures {
        values.push(
            if matches!(capture.ty, ValueType::Boolean)
                || interval::numeric_bounds(&capture.ty, resources)?.is_none()
            {
                Scalar::Boolean(HybridTri::Unknown)
            } else {
                Scalar::Number(interval::whole())
            },
        );
    }
    let mut context = Context { activation, values };
    let mut status = Status::Ready;
    for (index, capture) in claim.captures.iter().enumerate() {
        let cursor = source.root(&capture.value);
        let zero = resources
            .numbers()
            .from_integer(&filament_exact::Integer::zero())?;
        match definedness::read(source, cursor, &context.reads(state), &zero, resources)? {
            Def::No { .. } => return Ok((context, Status::Undefined)),
            Def::Maybe => status = Status::Maybe,
            Def::Yes => {}
        }
        let value = expression::read(source, cursor, &context.reads(state), &zero, resources)?;
        let Some(bound) = interval::numeric_bounds(&capture.ty, resources)? else {
            // A Boolean capture's interval-coded native read is exactly its
            // three-valued truth, including the unknown [0,1] case.
            context.values[index] = Scalar::Boolean(value.truth());
            continue;
        };
        let value = value.number();
        let numbers = resources.numbers();
        let below = match (&bound.lower, &value.upper) {
            (Some(lower), Some(upper)) => {
                numbers.compare(upper, lower, filament_exact::OrderingOperator::Less)?
            }
            _ => false,
        };
        let above = match (&bound.upper, &value.lower) {
            (Some(upper), Some(lower)) => {
                numbers.compare(lower, upper, filament_exact::OrderingOperator::Greater)?
            }
            _ => false,
        };
        if below || above {
            return Ok((context, Status::Undefined));
        }
        let inside = match bound.lower.as_ref() {
            None => true,
            Some(lower) => match value.lower.as_ref() {
                Some(value) => numbers.compare(
                    value,
                    lower,
                    filament_exact::OrderingOperator::GreaterOrEqual,
                )?,
                None => false,
            },
        } && match bound.upper.as_ref() {
            None => true,
            Some(upper) => match value.upper.as_ref() {
                Some(value) => {
                    numbers.compare(value, upper, filament_exact::OrderingOperator::LessOrEqual)?
                }
                None => false,
            },
        };
        if !inside && matches!(status, Status::Ready) {
            status = Status::Maybe;
        }
        context.values[index] = Scalar::Number(value);
    }
    Ok((context, status))
}
