// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-208 record-value-type binder.
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use crate::model::intake::{read_record_value_type, OperationNames};
use crate::model::intake::ReadFailure;

use super::meaning_dispatch::MeaningBindingContext;

pub(super) fn bind(context: &mut MeaningBindingContext<'_, '_>) -> Result<(), ReadFailure> {
    read_record_value_type(
        context.package,
        context.type_value,
        context.node,
        context.at,
        context.meanings_by_node,
        context.records,
        OperationNames::OwnerRefuses,
        context.pending,
        context.bounds,
        context.storage,
    )
}
