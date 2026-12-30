// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parameters and selected results share one prepared C1 value projection.

use super::super::native_ir::{NativeOperation, NativeValueDomain};
use super::conditions::RegisterRange;
use super::{stop, ExpansionFailure, PackedLayout, BROKEN};
use crate::simulation::runtime_contract::RowLayoutErrorCode;
use fsl_eval_kernel::row_view::ValueRef;
use std::sync::Arc;

/// One signature shared by every receiver of this operation.
pub(super) struct Signature {
    pub(super) parameters: Vec<ValueProjection>,
    pub(super) result: Option<ValueProjection>,
}

impl Signature {
    pub(super) fn prepare(
        operation: &NativeOperation,
        result: Option<&NativeValueDomain>,
        bounds: &filament_exact::Bounds,
    ) -> Result<Option<triomphe::Arc<Self>>, ExpansionFailure> {
        let mut parameters = Vec::new();
        parameters
            .try_reserve_exact(operation.parameters.len())
            .map_err(|_| {
                ExpansionFailure::allocation(
                    operation
                        .parameters
                        .len()
                        .saturating_mul(std::mem::size_of::<ValueProjection>()),
                )
            })?;
        for parameter in &operation.parameters {
            let Some(view) = ValueProjection::bind(&parameter.domain, bounds)? else {
                return Ok(None);
            };
            parameters.push(view);
        }
        let result = match result {
            Some(domain) => {
                let Some(view) = ValueProjection::bind(domain, bounds)? else {
                    return Ok(None);
                };
                Some(view)
            }
            None => None,
        };
        triomphe::Arc::try_new(Self { parameters, result })
            .map(Some)
            .map_err(|_| ExpansionFailure::allocation(std::mem::size_of::<Self>()))
    }
}

pub(super) struct ValueProjection {
    pub(super) domain: RegisterRange,
    representation: Representation,
}

enum Representation {
    Boolean,
    Integer(Arc<filament_exact::Integer>),
    Enumeration(Vec<u8>),
}

impl ValueProjection {
    pub(super) fn bind(
        declared: &NativeValueDomain,
        bounds: &filament_exact::Bounds,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let Some(domain) = RegisterRange::bind(declared) else {
            return Ok(None);
        };
        let representation = match declared {
            NativeValueDomain::Boolean => Representation::Boolean,
            NativeValueDomain::Integer { lower_value, .. } => {
                Representation::Integer(lower_value.clone())
            }
            NativeValueDomain::Enumeration { declaration, .. } => Representation::Enumeration(
                PackedLayout::node_identity_bytes(declaration, bounds).map_err(|error| {
                    if let Some(cause) = error.stop {
                        return ExpansionFailure::from_stop(cause);
                    }
                    if error.code == RowLayoutErrorCode::Allocation {
                        return ExpansionFailure::allocation(std::mem::size_of::<u8>());
                    }
                    bounds
                        .poll()
                        .err()
                        .map(ExpansionFailure::from_stop)
                        .unwrap_or_else(|| stop(BROKEN))
                })?,
            ),
            _ => return Ok(None),
        };
        Ok(Some(Self {
            domain,
            representation,
        }))
    }

    pub(super) fn select(&self, value: i128) -> Result<ValueRef<'_>, ExpansionFailure> {
        if !self.domain.contains(value) {
            return Err(stop(BROKEN));
        }
        Ok(match &self.representation {
            Representation::Boolean => ValueRef::Bool(value != 0),
            Representation::Integer(lower) => ValueRef::BoundedInteger {
                lower,
                offset: u64::try_from(value - self.domain.lower).map_err(|_| stop(BROKEN))?,
            },
            Representation::Enumeration(family) => ValueRef::Enumeration {
                family,
                ordinal: u128::try_from(value).map_err(|_| stop(BROKEN))?,
            },
        })
    }
}
