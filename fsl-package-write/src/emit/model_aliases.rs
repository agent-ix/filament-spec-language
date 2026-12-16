// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain the root unit's authored model bindings under the emission owner.

use fsl_semantics::check::{SourceCheckedGraph, SourceUseLocus};
use ix_trace_rs::implements;

use super::use_locations::{reserve_slot, UseProducerBudget};
use super::{EmitRefusal, UseEmissionBudget};

#[implements("FR-531-AC-84", "FR-531-AC-68")]
pub(super) fn retain(
    graph: &SourceCheckedGraph,
    budget: &mut UseEmissionBudget,
) -> Result<Vec<(String, String)>, EmitRefusal> {
    let mut rows = Vec::new();
    graph.visit_root_model_aliases(budget, |alias, model, locus, owner| {
        reserve_slot(&mut rows, owner, locus)?;
        let alias = copy_text(alias, owner, locus)?;
        let model = copy_text(model, owner, locus)?;
        rows.push((alias, model));
        Ok(())
    })?;
    Ok(rows)
}

#[implements("FR-531-AC-84", "FR-531-AC-68")]
fn copy_text(
    text: &str,
    budget: &mut UseEmissionBudget,
    locus: SourceUseLocus,
) -> Result<String, EmitRefusal> {
    budget.text_copy(text, locus)?;
    let mut owned = String::new();
    owned
        .try_reserve_exact(text.len())
        .map_err(|_| EmitRefusal::UseLocationAllocation {
            requested: text.len() as u128,
            locus,
        })?;
    owned.push_str(text);
    Ok(owned)
}
