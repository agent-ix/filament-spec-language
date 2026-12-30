// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consuming-use rows from original compiler captures, without occurrence joins.

use std::{
    collections::BTreeSet,
    hash::{DefaultHasher, Hash, Hasher},
};

use filament_contract_model::{
    CheckedOccurrenceRole, CheckedSourceMapEntry, CheckedSourceRef, CheckedSourceRegion,
    CheckedTraversalBudget, CheckedUseLocation, CheckedUseLocationRoot, CheckedUseSemanticLocation,
};
use filament_exact::{length_amount, LimitKind, NodeKey};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    source_use_text_order, SourceUseBudget, SourceUseKeyOrder, SourceUseLocus,
};
use ix_trace_rs::implements;

use super::location_paths::Paths;
use super::{checked_occurrence, source_artifact, EmitRefusal, OutputSteps};

/// The producer's one handle: `visit` observes the caller's cancellation,
/// and `bounds`/`storage` are the caller's value bounds and live storage
/// owner for every bounded copy or key the producer builds.
pub(crate) trait UseProducerBudget:
    SourceUseBudget<Error = EmitRefusal> + CheckedTraversalBudget<Error = EmitRefusal>
{
}

impl<B> UseProducerBudget for B where
    B: SourceUseBudget<Error = EmitRefusal> + CheckedTraversalBudget<Error = EmitRefusal> + ?Sized
{
}

struct SourceEntry {
    key: usize,
    original: usize,
}

/// The writer's one canonical graph correspondence and its source rows.
pub(super) struct UseGraph<'a> {
    pub nodes: &'a [filament_contract_model::CheckedSemanticNodeV2],
    pub canonical_keys: &'a [NodeKey],
    pub source_keys: &'a [NodeKey],
    pub substitutions: &'a [(NodeKey, NodeKey)],
    pub omitted_keys: &'a [&'a NodeKey],
    pub source_map: &'a [CheckedSourceMapEntry],
    pub excluded_reset_equality_keys: &'a BTreeSet<NodeKey>,
    #[cfg(any(test, feature = "test-support"))]
    pub probe: &'a mut dyn super::EmitProbe,
}

#[derive(Clone, Copy)]
struct ExcludedRegion<'a> {
    source: &'a CheckedSourceRef,
    start: u64,
    end: u64,
}

/// Materialize complete rows under the invocation's single producer allowance.
#[implements(
    "FR-531-AC-65",
    "FR-531-AC-66",
    "FR-531-AC-67",
    "FR-531-AC-68",
    "FR-940-AC-29"
)]
#[implements("FR-062-AC-9")]
pub(super) fn checked_use_locations(
    graph: &SourceCheckedGraph,
    graph_rows: UseGraph<'_>,
    regions: &impl Fn(&Location) -> Option<SourceRegion>,
    output: &mut OutputSteps,
    budget: &mut impl UseProducerBudget,
) -> Result<Vec<CheckedUseSemanticLocation>, EmitRefusal> {
    let UseGraph {
        nodes,
        canonical_keys,
        source_keys,
        substitutions,
        omitted_keys,
        source_map,
        excluded_reset_equality_keys,
        #[cfg(any(test, feature = "test-support"))]
        probe,
    } = graph_rows;
    let mut rows = Vec::new();
    let mut structural_roots = Vec::new();
    let mut roots = graph.use_location_roots();
    let mut next_root = roots.next_root(budget).map_err(super::source_use_refusal)?;
    if next_root.is_none() {
        return Ok(rows);
    }
    // These are the writer's original native keys, not reconstructed wire IDs.
    // The existing key-order owner charges the direct shapes, text comparisons
    // and shared-child ranks. Every later writer comparison uses integer classes.
    if nodes.len() != canonical_keys.len() || source_map.len() != source_keys.len() {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    let (excluded_regions, ordered_regions, source_region_count) = excluded_reset_regions(
        source_map,
        source_keys,
        excluded_reset_equality_keys,
        budget,
    )?;
    #[cfg(not(any(test, feature = "test-support")))]
    let _ = (ordered_regions, source_region_count);
    #[cfg(any(test, feature = "test-support"))]
    probe.event(super::EmitProbeEvent::ResetRegionIndex {
        ordered: ordered_regions,
        source_regions: source_region_count,
        merged_regions: excluded_regions.len(),
    });
    let mut canonical = Vec::new();
    let mut order = SourceUseKeyOrder::new();
    let mut canonical_classes = Vec::new();
    for (index, key) in canonical_keys.iter().enumerate() {
        let locus = SourceUseLocus::CanonicalNode(index);
        let class = order
            .class(key, budget, locus)
            .map_err(super::source_use_refusal)?;
        reserve_slot(&mut canonical_classes, budget, locus)?;
        canonical_classes.push(class);
        if insert_canonical(&mut canonical, class, index, budget, locus)?.is_some() {
            return Err(fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) });
        }
    }
    for (old, new) in substitutions.iter().rev() {
        let locus = SourceUseLocus::Root(0);
        let new = order
            .class(new, budget, locus)
            .map_err(super::source_use_refusal)?;
        let old = order
            .class(old, budget, locus)
            .map_err(super::source_use_refusal)?;
        let index = canonical_position(&canonical, new, budget, locus)?;
        insert_canonical(&mut canonical, old, index, budget, locus)?;
    }
    for key in omitted_keys {
        let locus = SourceUseLocus::Root(0);
        let class = order
            .class(key, budget, locus)
            .map_err(super::source_use_refusal)?;
        insert_omitted(&mut canonical, class, budget, locus)?;
    }
    let mut source_entries = Vec::new();
    for (index, source_key) in source_keys.iter().enumerate() {
        let locus = SourceUseLocus::SourceMap(index);
        budget.visit(1, locus)?;
        let class = order
            .class(source_key, budget, locus)
            .map_err(super::source_use_refusal)?;
        let key = canonical_position(&canonical, class, budget, locus)?;
        reserve_slot(&mut source_entries, budget, locus)?;
        source_entries.push(SourceEntry {
            key,
            original: index,
        });
    }
    heap_order(&mut source_entries, budget, &mut |left, right, budget| {
        budget.visit(1, SourceUseLocus::SourceMap(left.original))?;
        let a = &source_map[left.original];
        let b = &source_map[right.original];
        Ok(left
            .key
            .cmp(&right.key)
            .then(a.role.cmp(&b.role))
            .then(a.ordinal.cmp(&b.ordinal)))
    })?;
    for pair in source_entries.windows(2) {
        budget.visit(1, SourceUseLocus::SourceMap(pair[1].original))?;
        let a = &source_map[pair[0].original];
        let b = &source_map[pair[1].original];
        if pair[0].key == pair[1].key && a.role == b.role && a.ordinal == b.ordinal {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
    }
    while let Some(root) = next_root {
        let locus = root.locus();
        budget.visit(1, locus)?;
        let class = order
            .class(root.declaration, budget, locus)
            .map_err(super::source_use_refusal)?;
        let Some(root_position) = published_position(&canonical, class, budget, locus)? else {
            next_root = roots.next_root(budget).map_err(super::source_use_refusal)?;
            continue;
        };
        let declaration = &nodes[root_position].node_id;
        let root_key = canonical_classes[root_position];
        let claim = checked_occurrence(root.occurrence)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let mut locations = root.locations(budget).map_err(super::source_use_refusal)?;
        let mut paths = Paths::default();
        let mut previous = 0;
        let mut ordinals = GroupCounts::default();
        let mut visit = 0;
        while let Some(selected) = locations
            .next_location(budget)
            .map_err(|error| super::body_locations::carrier_capture_refusal(graph, error))?
        {
            let locus = selected.locus;
            budget.visit(1, locus)?;
            let missing_location = || {
                if super::body_locations::is_carrier_key(graph, selected.application) {
                    super::body_locations::missing_region(
                        selected.application,
                        selected.occurrence.ordinal(),
                    )
                } else {
                    EmitRefusal::SourceMapInvariant
                }
            };
            let selected_region = regions(selected.location).ok_or_else(missing_location)?;
            admit_text(budget, selected_region.source().authority())?;
            admit_text(budget, selected_region.source().identity())?;
            let region = CheckedSourceRegion {
                source: source_artifact(selected_region.source()),
                start: selected_region.start(),
                end: selected_region.end(),
            };
            let class = order
                .class(selected.application, budget, locus)
                .map_err(super::source_use_refusal)?;
            let application_key = canonical_position(&canonical, class, budget, locus)?;
            if excludes_reset_region(&excluded_regions, &region, budget, locus)? {
                continue;
            }
            let application = &nodes[application_key].node_id;
            let occurrence = checked_occurrence(selected.occurrence)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            if occurrence.role != CheckedOccurrenceRole::Expression {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            let mut low = 0;
            let mut high = source_entries.len();
            let mut source_entry = None;
            while low < high {
                let middle = low + (high - low) / 2;
                let indexed = &source_entries[middle];
                budget.visit(1, SourceUseLocus::SourceMap(indexed.original))?;
                let entry = &source_map[indexed.original];
                match indexed
                    .key
                    .cmp(&application_key)
                    .then(entry.role.cmp(&occurrence.role))
                    .then(entry.ordinal.cmp(&occurrence.ordinal))
                {
                    std::cmp::Ordering::Less => low = middle + 1,
                    std::cmp::Ordering::Greater => high = middle,
                    std::cmp::Ordering::Equal => {
                        source_entry = Some(indexed);
                        break;
                    }
                }
            }
            let source_entry = source_entry.ok_or_else(missing_location)?;
            // This callback is the original source provenance selector. Its
            // result is checked against the occurrence's complete region set;
            // array position and declaration containment select nothing.
            let mut member = false;
            // An authored interval row selects the pair's interval site, not
            // a member of the operator's ordinary regions (FSpec FR-322
            // "Authored temporal interval members").
            let interval_row = matches!(
                root.slot,
                filament_contract_model::CheckedUseLocationSlot::TemporalInterval { .. }
            );
            if interval_row {
                budget.visit(1, locus)?;
                member = source_map[source_entry.original]
                    .temporal_intervals
                    .iter()
                    .flatten()
                    .any(|pair| pair.region == region);
            }
            for candidate in source_map[source_entry.original]
                .regions
                .iter()
                .filter(|_| !interval_row)
            {
                budget.visit(1, locus)?;
                let authority = source_use_text_order(
                    &candidate.source.authority,
                    &region.source.authority,
                    budget,
                    locus,
                )
                .map_err(super::source_use_refusal)?;
                let same_source = authority.is_eq()
                    && source_use_text_order(
                        &candidate.source.identity,
                        &region.source.identity,
                        budget,
                        locus,
                    )
                    .map_err(super::source_use_refusal)?
                    .is_eq();
                member |=
                    same_source && candidate.start == region.start && candidate.end == region.end;
            }
            if !member {
                return Err(missing_location());
            }
            let current = paths.intern_using(selected.location, budget, locus)?;
            let (up, down) = paths
                .delta_using(previous, current, budget, locus)?
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            previous = current;
            let term_ordinal =
                ordinals.next(source_entry.key, occurrence.ordinal, budget, locus)?;
            reserve_slot(&mut rows, budget, locus)?;
            reserve_slot(&mut structural_roots, budget, locus)?;
            let row = CheckedUseSemanticLocation {
                root: CheckedUseLocationRoot {
                    declaration: declaration.clone(),
                    occurrence: claim.ordinal,
                    slot: root.slot,
                },
                visit,
                application: application.clone(),
                occurrence,
                term_ordinal,
                region,
                location: CheckedUseLocation { up, down },
            };
            // The canonical row's bytes are admitted before the output vector
            // owns it. The complete canonical graph is retained unchanged.
            output.charge(std::slice::from_ref(&row))?;
            rows.push(row);
            structural_roots.push((root_key, locus));
            visit = visit.saturating_add(1);
        }
        next_root = roots.next_root(budget).map_err(super::source_use_refusal)?;
    }
    // Final ranks are obtained after all classes, including original timed
    // aliases, have been interned; heap comparisons inspect only these integers.
    for (class, locus) in &mut structural_roots {
        *class = order
            .rank(*class, budget, *locus)
            .map_err(super::source_use_refusal)?;
    }
    sort_rows(&mut rows, &mut structural_roots, budget)?;
    Ok(rows)
}

/// Build a compact index of selected reset regions. Canonical source-map order
/// streams directly into the merged index. Only unordered groups need a
/// temporary vector of borrowed rows to resolve their order.
#[implements("FR-531-AC-68", "FR-940-AC-29")]
fn excluded_reset_regions<'a>(
    source_map: &'a [CheckedSourceMapEntry],
    source_keys: &[NodeKey],
    excluded_keys: &BTreeSet<NodeKey>,
    budget: &mut impl UseProducerBudget,
) -> Result<(Vec<ExcludedRegion<'a>>, bool, usize), EmitRefusal> {
    if excluded_keys.is_empty() {
        return Ok((Vec::new(), true, 0));
    }
    if source_map.len() != source_keys.len() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    let mut ordered = true;
    let mut previous: Option<&CheckedSourceRegion> = None;
    let mut source_region_count = 0_usize;
    for (index, (key, entry)) in source_keys.iter().zip(source_map).enumerate() {
        budget.visit(1, SourceUseLocus::SourceMap(index))?;
        if !excluded_keys.contains(key) {
            continue;
        }
        for region in &entry.regions {
            budget.visit(1, SourceUseLocus::SourceMap(index))?;
            if previous.is_some_and(|last| compare_regions(last, region).is_gt()) {
                ordered = false;
            }
            previous = Some(region);
            source_region_count = source_region_count.checked_add(1).ok_or_else(|| {
                super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(
                    SourceUseLocus::SourceMap(index),
                ))
            })?;
        }
    }
    let mut merged = Vec::new();
    if ordered {
        for (index, (key, entry)) in source_keys.iter().zip(source_map).enumerate() {
            budget.visit(1, SourceUseLocus::SourceMap(index))?;
            if excluded_keys.contains(key) {
                for region in &entry.regions {
                    push_merged(
                        &mut merged,
                        region,
                        budget,
                        SourceUseLocus::SourceMap(index),
                    )?;
                }
            }
        }
        return Ok((merged, true, source_region_count));
    }

    let mut unordered = Vec::new();
    for (index, (key, entry)) in source_keys.iter().zip(source_map).enumerate() {
        budget.visit(1, SourceUseLocus::SourceMap(index))?;
        if excluded_keys.contains(key) {
            for region in &entry.regions {
                reserve_slot(&mut unordered, budget, SourceUseLocus::SourceMap(index))?;
                unordered.push(region);
            }
        }
    }
    unordered.sort_unstable_by(|left, right| compare_regions(left, right));
    for region in unordered {
        push_merged(&mut merged, region, budget, SourceUseLocus::Root(0))?;
    }
    Ok((merged, false, source_region_count))
}

fn compare_regions(left: &CheckedSourceRegion, right: &CheckedSourceRegion) -> std::cmp::Ordering {
    left.source
        .cmp(&right.source)
        .then(left.start.cmp(&right.start))
        .then(left.end.cmp(&right.end))
}

fn push_merged<'a>(
    merged: &mut Vec<ExcludedRegion<'a>>,
    region: &'a CheckedSourceRegion,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<(), EmitRefusal> {
    budget.visit(1, locus)?;
    if let Some(previous) = merged.last_mut() {
        if previous.source == &region.source && region.start <= previous.end {
            previous.end = previous.end.max(region.end);
            return Ok(());
        }
    }
    reserve_slot(merged, budget, locus)?;
    merged.push(ExcludedRegion {
        source: &region.source,
        start: region.start,
        end: region.end,
    });
    Ok(())
}

/// Whether a source use falls inside one of the merged reset intervals.
#[implements("FR-531-AC-68", "FR-940-AC-29")]
fn excludes_reset_region(
    excluded: &[ExcludedRegion<'_>],
    region: &CheckedSourceRegion,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<bool, EmitRefusal> {
    let mut low = 0;
    let mut high = excluded.len();
    while low < high {
        budget.visit(1, locus)?;
        let middle = low + (high - low) / 2;
        let candidate = excluded[middle];
        let order = candidate
            .source
            .cmp(&region.source)
            .then(candidate.start.cmp(&region.start));
        if order != std::cmp::Ordering::Greater {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    let Some(candidate) = low.checked_sub(1).and_then(|index| excluded.get(index)) else {
        return Ok(false);
    };
    budget.visit(1, locus)?;
    Ok(candidate.source == &region.source
        && candidate.start <= region.start
        && region.end <= candidate.end)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Publication {
    Written(usize),
    ExplicitlyOmitted,
}

/// Retain one native-key correspondence before allocating its map entry.
#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn insert_canonical(
    index: &mut Vec<Option<Publication>>,
    key: usize,
    position: usize,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<Option<Publication>, EmitRefusal> {
    budget.visit(1, locus)?;
    while index.len() <= key {
        budget.visit(1, locus)?;
        reserve_slot(index, budget, locus)?;
        index.push(None);
    }
    Ok(index[key].replace(Publication::Written(position)))
}

#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn insert_omitted(
    index: &mut Vec<Option<Publication>>,
    key: usize,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<(), EmitRefusal> {
    budget.visit(1, locus)?;
    // A final written identity or its original timed alias is authoritative.
    if index.get(key).copied().flatten().is_some() {
        return Ok(());
    }
    while index.len() <= key {
        budget.visit(1, locus)?;
        reserve_slot(index, budget, locus)?;
        index.push(None);
    }
    index[key] = Some(Publication::ExplicitlyOmitted);
    Ok(())
}

#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn published_position(
    index: &[Option<Publication>],
    key: usize,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<Option<usize>, EmitRefusal> {
    budget.visit(1, locus)?;
    match index.get(key).copied().flatten() {
        Some(Publication::Written(position)) => Ok(Some(position)),
        Some(Publication::ExplicitlyOmitted) => Ok(None),
        None => Err(fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) }),
    }
}

#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn canonical_position(
    index: &[Option<Publication>],
    key: usize,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<usize, EmitRefusal> {
    published_position(index, key, budget, locus)?
        .ok_or(fsl_package_base::EmitRefusal::UseLocationInvariant { locus: Some(locus) })
}

fn reserve_to<T>(
    values: &mut Vec<T>,
    capacity: usize,
    locus: SourceUseLocus,
) -> Result<(), EmitRefusal> {
    if capacity > values.capacity() {
        let requested = capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or_else(|| {
                super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(
                    locus,
                ))
            })?;
        values
            .try_reserve_exact(capacity - values.len())
            .map_err(|_| {
                super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::Allocation {
                    requested: requested as u128,
                    locus,
                })
            })?;
    }
    Ok(())
}

/// Admit a container and its initialized entry before any explicit growth.
#[implements("FR-531-AC-68", "FR-277-AC-16")]
#[implements("FR-531-AC-68")]
pub(crate) fn reserve_slot<T>(
    values: &mut Vec<T>,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<(), EmitRefusal> {
    budget.visit(1, locus)?;
    if values.len() == values.capacity() {
        let required = values.len().checked_add(1).ok_or_else(|| {
            super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(locus))
        })?;
        let capacity = values
            .capacity()
            .checked_mul(2)
            .unwrap_or(required)
            .max(required)
            .max(4);
        if !values.is_empty() {
            budget.visit(values.len() as u128, locus)?;
        }
        reserve_to(values, capacity, locus)?;
    }
    Ok(())
}

/// Admit an owned copy of `text` under the caller's text-byte bound.
#[implements("FR-531-AC-68")]
pub(crate) fn admit_text(budget: &impl UseProducerBudget, text: &str) -> Result<(), EmitRefusal> {
    budget
        .bounds()
        .check(LimitKind::TextInputBytes, length_amount(text.len()))
        .map_err(EmitRefusal::from)
}

/// Heap ordering charges comparisons before inspection and owns no scratch.
#[implements("FR-531-AC-68", "FR-277-AC-16")]
pub(crate) fn heap_order<
    T,
    B: UseProducerBudget,
    F: FnMut(&T, &T, &mut B) -> Result<std::cmp::Ordering, EmitRefusal>,
>(
    values: &mut [T],
    budget: &mut B,
    compare: &mut F,
) -> Result<(), EmitRefusal> {
    fn sift<
        T,
        B: UseProducerBudget,
        F: FnMut(&T, &T, &mut B) -> Result<std::cmp::Ordering, EmitRefusal>,
    >(
        values: &mut [T],
        mut parent: usize,
        end: usize,
        budget: &mut B,
        compare: &mut F,
    ) -> Result<(), EmitRefusal> {
        loop {
            let Some(mut child) = parent
                .checked_mul(2)
                .and_then(|at| at.checked_add(1))
                .filter(|at| *at < end)
            else {
                return Ok(());
            };
            if child + 1 < end && compare(&values[child + 1], &values[child], budget)?.is_gt() {
                child += 1;
            }
            if !compare(&values[child], &values[parent], budget)?.is_gt() {
                return Ok(());
            }
            values.swap(parent, child);
            parent = child;
        }
    }
    let length = values.len();
    for parent in (0..length / 2).rev() {
        sift(values, parent, length, budget, compare)?;
    }
    for end in (1..length).rev() {
        values.swap(0, end);
        sift(values, 0, end, budget, compare)?;
    }
    Ok(())
}

type Group = (usize, u64, u64);

/// A root's semantic application/occurrence groups. The bucket positions are
/// storage addresses only; the original admitted key and ordinal decide every
/// match. Explicit Vec allocations keep physical byte requests observable.
#[derive(Default)]
struct GroupCounts {
    slots: Vec<Option<Group>>,
    used: usize,
}

impl GroupCounts {
    fn position(
        slots: &[Option<Group>],
        key: usize,
        occurrence: u64,
        budget: &mut impl UseProducerBudget,
        locus: SourceUseLocus,
    ) -> Result<usize, EmitRefusal> {
        budget.visit(1, locus)?;
        let mut hasher = DefaultHasher::new();
        key.hash(&mut hasher);
        occurrence.hash(&mut hasher);
        let mask = slots
            .len()
            .checked_sub(1)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let mask64 = u64::try_from(mask).map_err(|_| {
            super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(locus))
        })?;
        let mut at = usize::try_from(hasher.finish() & mask64).map_err(|_| {
            super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(locus))
        })?;
        for _ in 0..slots.len() {
            budget.visit(1, locus)?;
            match slots[at] {
                None => return Ok(at),
                Some((held, ordinal, _)) if held == key && ordinal == occurrence => return Ok(at),
                Some(_) => at = (at + 1) & mask,
            }
        }
        Err(fsl_package_base::EmitRefusal::SourceMapInvariant)
    }

    #[implements("FR-531-AC-68")]
    fn grow(
        &mut self,
        budget: &mut impl UseProducerBudget,
        locus: SourceUseLocus,
    ) -> Result<(), EmitRefusal> {
        let capacity = if self.slots.is_empty() {
            8
        } else {
            self.slots.len().checked_mul(2).ok_or_else(|| {
                super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(
                    locus,
                ))
            })?
        };
        budget.visit(capacity as u128, locus)?;
        let mut replacement = Vec::new();
        reserve_to(&mut replacement, capacity, locus)?;
        replacement.resize(capacity, None);
        for entry in &self.slots {
            budget.visit(1, locus)?;
            if let Some((key, occurrence, _)) = entry {
                let at = Self::position(&replacement, *key, *occurrence, budget, locus)?;
                replacement[at] = *entry;
            }
        }
        self.slots = replacement;
        Ok(())
    }

    #[implements("FR-531-AC-65", "FR-531-AC-68")]
    fn next(
        &mut self,
        key: usize,
        occurrence: u64,
        budget: &mut impl UseProducerBudget,
        locus: SourceUseLocus,
    ) -> Result<u64, EmitRefusal> {
        if self.slots.is_empty() {
            self.grow(budget, locus)?;
        }
        let mut at = Self::position(&self.slots, key, occurrence, budget, locus)?;
        if self.slots[at].is_none() {
            if self.used >= self.slots.len() / 2 {
                self.grow(budget, locus)?;
                at = Self::position(&self.slots, key, occurrence, budget, locus)?;
            }
            self.slots[at] = Some((key, occurrence, 0));
            self.used += 1;
        }
        let Some((_, _, next)) = &mut self.slots[at] else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let ordinal = *next;
        *next = next.checked_add(1).ok_or_else(|| {
            super::source_use_refusal(fsl_semantics::check::SourceUseRefusal::SizeOverflow(locus))
        })?;
        Ok(ordinal)
    }
}

/// In-place heap ordering requires no unaccounted sorting scratch. Declaration
/// comparisons use the checked graph's ranked structural keys, before any
/// conversion to document-held IDs.
#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn sort_rows(
    rows: &mut [CheckedUseSemanticLocation],
    roots: &mut [(usize, SourceUseLocus)],
    budget: &mut impl UseProducerBudget,
) -> Result<(), EmitRefusal> {
    fn greater(
        rows: &[CheckedUseSemanticLocation],
        roots: &[(usize, SourceUseLocus)],
        left: usize,
        right: usize,
        budget: &mut impl UseProducerBudget,
    ) -> Result<bool, EmitRefusal> {
        budget.visit(1, roots[left].1)?;
        Ok(roots[left]
            .0
            .cmp(&roots[right].0)
            .then(rows[left].root.occurrence.cmp(&rows[right].root.occurrence))
            .then(rows[left].root.slot.cmp(&rows[right].root.slot))
            .then(rows[left].visit.cmp(&rows[right].visit))
            .is_gt())
    }
    fn sift(
        rows: &mut [CheckedUseSemanticLocation],
        roots: &mut [(usize, SourceUseLocus)],
        mut parent: usize,
        end: usize,
        budget: &mut impl UseProducerBudget,
    ) -> Result<(), EmitRefusal> {
        loop {
            let Some(mut child) = parent
                .checked_mul(2)
                .and_then(|at| at.checked_add(1))
                .filter(|at| *at < end)
            else {
                return Ok(());
            };
            if child + 1 < end && greater(rows, roots, child + 1, child, budget)? {
                child += 1;
            }
            if !greater(rows, roots, child, parent, budget)? {
                return Ok(());
            }
            budget.visit(1, roots[parent].1)?;
            rows.swap(parent, child);
            roots.swap(parent, child);
            parent = child;
        }
    }
    let length = rows.len();
    for parent in (0..length / 2).rev() {
        sift(rows, roots, parent, length, budget)?;
    }
    for end in (1..length).rev() {
        budget.visit(1, roots[0].1)?;
        rows.swap(0, end);
        roots.swap(0, end);
        sift(rows, roots, 0, end, budget)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, PathSegment};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-68")]
    fn only_explicit_omissions_exclude_original_roots_and_written_aliases_win() {
        let cancel = Cancel::new();
        let mut budget =
            crate::UseEmissionBudget::new(fsl_package_base::EmitLimits::fixture(), &cancel);
        let keys = [
            ("pkg", "kept"),
            ("pkg", "gone"),
            ("foreign", "gone"),
            ("pkg", "other"),
        ]
        .map(|(package, alias)| {
            crate::emit::tests::node_key(package, vec![PathSegment::Text(alias.into())], 0)
        });
        let mut order = SourceUseKeyOrder::new();
        let classes = keys
            .iter()
            .map(|key| {
                order
                    .class(key, &mut budget, SourceUseLocus::Root(0))
                    .unwrap()
            })
            .collect::<Vec<_>>();
        let locus = SourceUseLocus::Root(0);
        let mut index = Vec::new();
        insert_canonical(&mut index, classes[0], 7, &mut budget, locus).unwrap();
        insert_omitted(&mut index, classes[0], &mut budget, locus).unwrap();
        insert_omitted(&mut index, classes[1], &mut budget, locus).unwrap();
        assert_eq!(
            published_position(&index, classes[0], &mut budget, locus).unwrap(),
            Some(7)
        );
        assert_eq!(
            published_position(&index, classes[1], &mut budget, locus).unwrap(),
            None
        );
        assert!(
            matches!(
                canonical_position(&index, classes[1], &mut budget, locus),
                Err(fsl_package_base::EmitRefusal::UseLocationInvariant { .. })
            ),
            "applications require Written"
        );
        for class in &classes[2..] {
            assert!(
                matches!(
                    published_position(&index, *class, &mut budget, locus),
                    Err(fsl_package_base::EmitRefusal::UseLocationInvariant { .. })
                ),
                "package and alias identities remain exact"
            );
        }
        insert_canonical(&mut index, classes[1], 11, &mut budget, locus).unwrap();
        insert_omitted(&mut index, classes[1], &mut budget, locus).unwrap();
        assert_eq!(
            published_position(&index, classes[1], &mut budget, locus).unwrap(),
            Some(11)
        );
    }
}
