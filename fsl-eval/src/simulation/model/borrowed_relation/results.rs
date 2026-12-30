// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parameters and selected results share one prepared C1 value projection.

use super::super::native_ir::NativeValueDomain;
use super::conditions::RegisterRange;
use super::{stop, ExpansionFailure, PackedLayout, BROKEN};
use fsl_eval_kernel::row_view::ValueRef;
use std::sync::Arc;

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
    ) -> Option<Self> {
        let domain = RegisterRange::bind(declared)?;
        let representation = match declared {
            NativeValueDomain::Boolean => Representation::Boolean,
            NativeValueDomain::Integer { lower_value, .. } => {
                Representation::Integer(lower_value.clone())
            }
            NativeValueDomain::Enumeration { declaration, .. } => Representation::Enumeration(
                PackedLayout::node_identity_bytes(declaration, bounds).ok()?,
            ),
            _ => return None,
        };
        Some(Self {
            domain,
            representation,
        })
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
