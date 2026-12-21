// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-208 persistence-interface binder.
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use crate::model::intake::{read_persistence_interface, NodeCtx};
use crate::model::intake::ReadFailure;

use super::meaning_dispatch::MeaningBindingContext;

pub(super) fn bind(context: &mut MeaningBindingContext<'_, '_>) -> Result<(), ReadFailure> {
    let node_context = NodeCtx::new(context.type_value, context.at);
    read_persistence_interface(
        context.package,
        context.node,
        &node_context,
        context.meanings_by_node,
        context.records,
        context.pending,
        context.bounds,
        context.storage,
    )
}
