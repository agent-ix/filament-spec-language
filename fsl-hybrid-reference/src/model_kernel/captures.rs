// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture and activation bindings read directly from the original claim.

use super::definedness::{self, Def};
use super::expression::{self, Reads, Scalar};
use super::interval;
use super::resources::{Resources, Stop};
use super::source::Source;
use filament_exact::{Integer, Rational, ValueType};
use fsl_replay::{HybridBox, HybridTri, TermLocus, UndefinedCause};
use fsl_semantics::check::{CheckedHybridClaim, HybridActivation};

pub(super) struct Context<'a> {
    activation: &'a HybridBox,
    values: Vec<Scalar>,
}

pub(super) enum Status {
    Ready,
    Maybe,
    Undefined {
        locus: TermLocus,
        cause: UndefinedCause,
    },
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

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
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
    let mut context = Context {
        activation,
        values: claim
            .captures
            .iter()
            .map(|capture| {
                if matches!(capture.ty, ValueType::Boolean)
                    || interval::numeric_bounds(&capture.ty).is_none()
                {
                    Scalar::Boolean(HybridTri::Unknown)
                } else {
                    Scalar::Number(interval::whole())
                }
            })
            .collect(),
    };
    let mut status = Status::Ready;
    for (index, capture) in claim.captures.iter().enumerate() {
        let cursor = source.root(&capture.value);
        match definedness::read(source, cursor, &context.reads(state), &zero(), resources)? {
            Def::No { locus, cause } => return Ok((context, Status::Undefined { locus, cause })),
            Def::Maybe => status = Status::Maybe,
            Def::Yes => {}
        }
        let value = expression::read(source, cursor, &context.reads(state), &zero(), resources)?;
        let Some(bound) = interval::numeric_bounds(&capture.ty) else {
            // A Boolean capture's interval-coded native read is exactly its
            // three-valued truth, including the unknown [0,1] case.
            context.values[index] = Scalar::Boolean(value.truth());
            continue;
        };
        let value = value.number();
        let below =
            matches!((&bound.lower, &value.upper), (Some(lower), Some(upper)) if upper < lower);
        let above =
            matches!((&bound.upper, &value.lower), (Some(upper), Some(lower)) if lower > upper);
        if below || above {
            return Ok((
                context,
                Status::Undefined {
                    locus: TermLocus::default(),
                    cause: UndefinedCause::OutsideCaptureRange { capture: index },
                },
            ));
        }
        let inside = bound
            .lower
            .as_ref()
            .is_none_or(|lower| value.lower.as_ref().is_some_and(|value| value >= lower))
            && bound
                .upper
                .as_ref()
                .is_none_or(|upper| value.upper.as_ref().is_some_and(|value| value <= upper));
        if !inside && matches!(status, Status::Ready) {
            status = Status::Maybe;
        }
        context.values[index] = Scalar::Number(value);
    }
    Ok((context, status))
}
