// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare authored state-clause names and source order from admitted rows.

use std::cmp::Ordering;

use filament_contract_model::{
    CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2, ClaimNameRow, NativeJoinLocus,
    NativeJoinLocusSource, StateForm,
};
use ix_trace_rs::implements;

use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::reader_protocol_projection::native_index::room_at;

pub(super) type ClauseRow<'a> = (usize, &'a ClaimNameRow);

pub(crate) struct PreparedRows<'a> {
    pub(crate) rows: Vec<ClauseRow<'a>>,
    pub(crate) ambiguous_state_clause_name: Option<&'a str>,
}

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "model-state-clause-claim-inventory",
};

type PreparationResult<T> = Result<T, InputPreparationFailure>;

#[derive(Clone, Copy)]
struct RankedClaim<'a> {
    index: usize,
    row: &'a ClaimNameRow,
    declaration_count: usize,
}

#[implements("FR-940-AC-67", "FR-940-AC-87")]
pub(crate) fn prepared_rows<'a>(
    admitted: &'a CheckedPackageV2,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<PreparedRows<'a>> {
    input.at_locus(LOCUS, |input| ordered_rows(admitted, input))
}

#[implements("FR-940-AC-67", "FR-940-AC-87")]
fn ordered_rows<'a>(
    admitted: &'a CheckedPackageV2,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<PreparedRows<'a>> {
    let all = admitted.claim_names().unwrap_or_default();
    let mut indexed = Vec::new();
    let mut regions = Vec::new();
    let mut start = 0;
    // Admission orders the rows of each structural node contiguously. Count
    // its distinct declaration regions once, including rows of other forms.
    while let Some(row) = all.get(start) {
        let mut end = start + 1;
        while let Some(next) = all.get(end) {
            input.poll()?;
            if !crate::wire_id::compare_node_ids_native(&row.declaration, &next.declaration, input)?
                .is_eq()
            {
                break;
            }
            end += 1;
        }
        regions.clear();
        for row in &all[start..end] {
            input.poll()?;
            if !has_region(&regions, row, input)? {
                room_at(&mut regions, input, LOCUS)?;
                regions.push(row);
            }
        }
        for (offset, row) in all[start..end].iter().enumerate() {
            room_at(&mut indexed, input, LOCUS)?;
            indexed.push(RankedClaim {
                index: start + offset,
                row,
                declaration_count: regions.len(),
            });
        }
        start = end;
    }

    stable_sort(&mut indexed, input, |left, right, input| {
        let suffix = text_order(&left.row.name, &right.row.name, input)?;
        if suffix.is_eq() {
            path_order(left.row, right.row, input)
        } else {
            Ok(suffix)
        }
    })?;
    let mut selected = Vec::new();
    let mut ambiguous_state_clause_name = None;
    let mut suffix_start = 0;
    while let Some(first) = indexed.get(suffix_start) {
        let mut suffix_end = suffix_start + 1;
        while let Some(next) = indexed.get(suffix_end) {
            if !text_order(&first.row.name, &next.row.name, input)?.is_eq() {
                break;
            }
            suffix_end += 1;
        }
        let mut bare_state_clause = None;
        let mut has_qualified_competitor = false;
        let mut path_start = suffix_start;
        while path_start < suffix_end {
            let first = indexed[path_start].row;
            let mut path_end = path_start + 1;
            let mut own = indexed[path_start];
            while path_end < suffix_end {
                let candidate = indexed[path_end];
                if !path_order(first, candidate.row, input)?.is_eq() {
                    break;
                }
                input.poll()?;
                // Strict claim-name admission already proved the own node's
                // declaration set is a strict subset of every other node's.
                // Its count identifies it, and no subset check is repeated.
                if (candidate.declaration_count, claim_order(candidate.row))
                    < (own.declaration_count, claim_order(own.row))
                {
                    own = candidate;
                }
                path_end += 1;
            }
            // Retain root paths even when another declaration shares their
            // suffix; the caller must refuse that ambiguity, not silently
            // remove the root claim from the operation footprint.
            if admitted.node_kind_with_budget(&own.row.declaration, input, LOCUS)?
                == Some(CheckedNodeKind::State(StateForm::StateClause))
            {
                if own.row.qualified_name.len() == 1 {
                    bare_state_clause = Some(own);
                }
                room_at(&mut selected, input, LOCUS)?;
                selected.push((own.index, own.row));
            }
            if own.row.qualified_name.len() != 1 {
                has_qualified_competitor = true;
            }
            path_start = path_end;
        }
        if let Some(bare) = bare_state_clause.filter(|_| has_qualified_competitor) {
            input.poll()?;
            ambiguous_state_clause_name = Some(bare.row.name.as_ref());
        }
        suffix_start = suffix_end;
    }
    stable_sort(
        &mut selected,
        input,
        |&(left_at, left), &(right_at, right), input| {
            let source = source_order(left, right, input)?;
            input.poll()?;
            Ok(source.then_with(|| {
                (left.declaration_region.start, left_at)
                    .cmp(&(right.declaration_region.start, right_at))
            }))
        },
    )?;
    Ok(PreparedRows {
        rows: selected,
        ambiguous_state_clause_name,
    })
}

fn claim_order(row: &ClaimNameRow) -> (bool, &filament_contract_model::CheckedOccurrence) {
    (
        row.occurrence.role != CheckedOccurrenceRole::Claim,
        &row.occurrence,
    )
}

fn has_region(
    regions: &[&ClaimNameRow],
    row: &ClaimNameRow,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<bool> {
    for held in regions {
        input.poll()?;
        if (held.declaration_region.start, held.declaration_region.end)
            == (row.declaration_region.start, row.declaration_region.end)
            && source_order(held, row, input)?.is_eq()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn source_order(
    left: &ClaimNameRow,
    right: &ClaimNameRow,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<Ordering> {
    let left = &left.declaration_region.source;
    let right = &right.declaration_region.source;
    let authority = text_order(&left.authority, &right.authority, input)?;
    if authority.is_eq() {
        text_order(&left.identity, &right.identity, input)
    } else {
        Ok(authority)
    }
}

fn path_order(
    left: &ClaimNameRow,
    right: &ClaimNameRow,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<Ordering> {
    for (left, right) in left.qualified_name.iter().zip(&right.qualified_name) {
        let order = text_order(left, right, input)?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    input.poll()?;
    Ok(left.qualified_name.len().cmp(&right.qualified_name.len()))
}

fn text_order(
    left: &str,
    right: &str,
    input: &mut InputPreparation<'_>,
) -> PreparationResult<Ordering> {
    input.poll()?;
    Ok(left.cmp(right))
}

/// Insert each row into the ordered prefix. The borrowed comparisons can
/// refuse, and the exact run of entries moved is paid before the rotation.
fn stable_sort<T>(
    rows: &mut [T],
    input: &mut InputPreparation<'_>,
    mut compare: impl FnMut(&T, &T, &mut InputPreparation<'_>) -> PreparationResult<Ordering>,
) -> PreparationResult<()> {
    for end in 1..rows.len() {
        let (mut low, mut high) = (0, end);
        while low < high {
            let middle = low + (high - low) / 2;
            if compare(&rows[end], &rows[middle], input)?.is_lt() {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        if low != end {
            input.poll()?;
            rows[low..=end].rotate_right(1);
        }
    }
    Ok(())
}
