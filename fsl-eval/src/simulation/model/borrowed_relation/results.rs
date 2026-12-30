// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keep the selected result alive until the caller finishes observing the step.

use super::super::native_ir::NativeValueDomain;
use super::conditions::Domain;
use super::{stop, ExpansionFailure, BROKEN};
use fsl_eval_kernel::row_view::ValueRef;
use std::io::Write;

pub(super) struct ResultDomain {
    pub(super) domain: Domain,
    family: Option<Vec<u8>>,
}

impl ResultDomain {
    pub(super) fn bind(declared: &NativeValueDomain) -> Option<Self> {
        Some(Self {
            domain: Domain::bind(declared)?,
            family: super::bind::family(declared)?,
        })
    }

    pub(super) fn select(&self, value: i128) -> Result<SelectedResult<'_>, ExpansionFailure> {
        if !self.domain.contains(value) {
            return Err(stop(BROKEN));
        }
        Ok(SelectedResult::Inline(match self.domain {
            Domain::Boolean => ValueRef::Bool(value != 0),
            Domain::Integer { .. } => return SelectedResult::integer(value),
            Domain::Enumeration(_) => ValueRef::Enumeration {
                family: self.family.as_deref().ok_or_else(|| stop(BROKEN))?,
                ordinal: u128::try_from(value).map_err(|_| stop(BROKEN))?,
            },
        }))
    }
}

pub(super) enum SelectedResult<'a> {
    Inline(ValueRef<'a>),
    // i128::MIN uses one sign and 39 decimal digits. C1 lends the decimal
    // spelling, not the rank relative to the interval's lower endpoint.
    Negative { bytes: [u8; 40], len: usize },
}

impl SelectedResult<'_> {
    fn integer(value: i128) -> Result<Self, ExpansionFailure> {
        if let Ok(value) = u128::try_from(value) {
            return Ok(Self::Inline(ValueRef::Unsigned(value)));
        }
        let mut bytes = [0; 40];
        let mut out = bytes.as_mut_slice();
        write!(out, "{value}").map_err(|_| stop(BROKEN))?;
        let len = 40 - out.len();
        Ok(Self::Negative { bytes, len })
    }

    pub(super) fn view(&self) -> ValueRef<'_> {
        match self {
            Self::Inline(value) => *value,
            Self::Negative { bytes, len } => ValueRef::Integer(&bytes[..*len]),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9", "FR-226-AC-9")]
    fn signed_results_keep_the_canonical_decimal_spelling() {
        for value in [i128::MIN, -102, -1] {
            let result = SelectedResult::integer(value).unwrap();
            assert_eq!(
                result.view(),
                ValueRef::Integer(value.to_string().as_bytes())
            );
        }
        assert_eq!(
            SelectedResult::integer(0).unwrap().view(),
            ValueRef::Unsigned(0)
        );
    }
}
