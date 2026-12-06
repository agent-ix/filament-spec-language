// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual reader-minted UnitTable copy admission, without rebuilding a unit.

use ix_trace_rs::implements;

use filament_exact::{Integer, NodeKey, Rational, UnitId};
use filament_semantic_value::declaration::{
    AdmittedEqualityDecision, EqualityUnitDescriptor, EqualityUnitForm,
};
use filament_semantic_value::quantity::QuantityUnit;
use filament_semantic_value::unit::{Dimension, Unit};

use super::caller::{AdmissionStopped, ReaderProvision};

#[implements("FR-226-AC-13")]
fn invariant(caller: &dyn ReaderProvision, name: &'static str) -> AdmissionStopped {
    caller.fail(
        fsl_foundation::budget::DiagnosticStop::Fault(
            filament_semantic_value::catalog::InternalFault::new(
                "diagnostic-equality-unit-copy",
                name,
            ),
        )
        .into(),
    )
}

#[implements("FR-226-AC-13")]
fn slots<T>(caller: &dyn ReaderProvision, count: usize) -> Result<(), AdmissionStopped> {
    caller.storage(
        count
            .checked_mul(core::mem::size_of::<T>())
            .ok_or_else(|| caller.overflow())?,
    )
}

#[implements("FR-226-AC-13")]
fn rational(caller: &dyn ReaderProvision, value: &Rational) -> Result<(), AdmissionStopped> {
    caller.admit_integer_copy(value.numerator())?;
    caller.admit_integer_copy(value.denominator())
}

/// Admit the original native UnitId lexicographic comparison. This inspects
/// actual components only to fund the upcoming native comparison; it neither
/// returns an Ordering nor implements another equality relation.
#[implements("FR-226-AC-13")]
fn comparison(
    caller: &dyn ReaderProvision,
    left: &UnitId,
    right: &UnitId,
) -> Result<(), AdmissionStopped> {
    caller.work(1)?;
    let node = |left: &NodeKey, right: &NodeKey| {
        caller.admit_key_index(left, 1)?;
        caller.admit_key_index(right, 1)
    };
    match (left, right) {
        (UnitId::Declared(left), UnitId::Declared(right)) => node(left, right),
        (UnitId::Compound(left), UnitId::Compound(right)) => {
            for ((left_node, left_power), (right_node, right_power)) in
                left.iter().zip(right.iter())
            {
                caller.work(1)?;
                node(left_node, right_node)?;
                // Native Integer Ord borrows canonical u32 magnitudes. An
                // inline i128 view contains at most four digits; LargeDigits
                // borrows its full block. Both such bounds plus four fixed
                // sign/length/control steps cover its original lexical scan.
                // No lazy BigInt image or mathematical normalization occurs.
                caller.work(4)?;
                caller.work(left_power.copy_footprint().limbs.max(4))?;
                caller.work(right_power.copy_footprint().limbs.max(4))?;
            }
            caller.work(1)
        }
        _ => Ok(()),
    }
}

/// The actual ordinary UnitId Clone copies its compound Integer blocks;
/// native physical footprints are work, not another logical storage debit.
#[implements("FR-226-AC-13")]
fn id_copy(caller: &dyn ReaderProvision, unit: &UnitId) -> Result<(), AdmissionStopped> {
    caller.admit_unit_copy(unit)?;
    caller.work(1)?;
    if let UnitId::Compound(terms) = unit {
        for (_, exponent) in terms.iter() {
            caller.work(1)?;
            caller.work(exponent.copy_footprint().limbs)?;
        }
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
fn register_dimension_nodes(
    caller: &dyn ReaderProvision,
    original: &[(NodeKey, Integer)],
) -> Result<(), AdmissionStopped> {
    for (key, _) in original {
        caller.work(1)?;
        caller.retain_key_input(key)?;
    }
    Ok(())
}

/// These two original public native iterators are backed by BTreeMap::iter
/// and forward its exact size hint; they clone one shallow NodeKey on next.
/// Admit that temporary reference BEFORE next, and each real output map entry
/// and node reference before the upcoming UnitTable clone.
#[implements("FR-226-AC-13")]
fn map_terms<'a>(
    caller: &dyn ReaderProvision,
    mut terms: impl Iterator<Item = (NodeKey, &'a Integer)>,
) -> Result<(), AdmissionStopped> {
    caller.work(1)?;
    let (remaining, upper) = terms.size_hint();
    if upper != Some(remaining) {
        return Err(invariant(
            caller,
            "the-original-native-term-view-has-an-exact-length",
        ));
    }
    for _ in 0..remaining {
        caller.work(1)?;
        caller.storage(8)?;
        let (key, power) = terms
            .next()
            .ok_or_else(|| invariant(caller, "the-original-native-term-view-retains-its-length"))?;
        caller.storage(256)?;
        caller.admit_key_copy(&key)?;
        caller.admit_integer_copy(power)?;
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
fn dimension(
    caller: &dyn ReaderProvision,
    value: &Dimension,
    original: &[(NodeKey, Integer)],
) -> Result<(), AdmissionStopped> {
    // The original mint cloned THESE actual handles into this native map.
    // Registration precedes the shallow node copies made by exponents().next.
    register_dimension_nodes(caller, original)?;
    map_terms(caller, value.exponents())
}

#[implements("FR-226-AC-13")]
fn declared(
    caller: &dyn ReaderProvision,
    unit: &Unit,
    source: &EqualityUnitDescriptor,
    dimension_node: &NodeKey,
    dimension_terms: &[(NodeKey, Integer)],
    path: &[filament_semantic_value::declaration::EqualityUnitEdgeDescriptor],
) -> Result<(), AdmissionStopped> {
    caller.storage(256)?; // The actual new Box<Unit>, separate from its map entry.
    let key = source
        .id
        .declared_key()
        .ok_or_else(|| invariant(caller, "a-reader-declared-unit-retains-its-declared-id"))?;
    // Key getters clone native handles. The original mint uses these exact
    // descriptor handles; fund input registration and each temporary first.
    caller.admit_key_copy(key)?;
    let key = unit.key();
    caller.admit_key_copy(&key)?;
    caller.admit_key_copy(dimension_node)?;
    let actual_dimension = unit.dimension_node();
    caller.admit_key_copy(&actual_dimension)?;
    // Reader Unit::from_admitted sets its private conversion_class by cloning
    // that SAME dimension_node. This is an actual native source invariant,
    // not a class inferred from dimension or numerical equality.
    caller.admit_key_copy(&actual_dimension)?;
    let root = path
        .last()
        .map_or(source.id.declared_key(), |edge| Some(&edge.target))
        .ok_or_else(|| invariant(caller, "a-reader-declared-unit-retains-its-root"))?;
    caller.admit_key_copy(root)?;
    let root = unit.root();
    caller.admit_key_copy(&root)?;
    dimension(caller, unit.dimension(), dimension_terms)?;
    slots::<filament_semantic_value::unit::UnitEdge>(caller, unit.path().len())?;
    for edge in unit.path() {
        caller.work(1)?;
        rational(caller, edge.scale())?;
        rational(caller, edge.offset())?;
    }
    // Inspect ACTUAL already-folded native parts. Do not fold descriptor paths
    // a second time or substitute a different representation for the copy.
    rational(caller, unit.canonical().scale())?;
    rational(caller, unit.canonical().offset())?;
    rational(caller, unit.coherence())
}

/// Called ONLY for an actual original IR-reader decision immediately before
/// CheckedEquality::from_admitted_decision. That mint starts UnitTable::default
/// and insert_held never populates nominal rows; the table's nominal map is
/// therefore empty here. This is not a generic arbitrary-UnitTable inspector.
#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn admit(
    decision: &AdmittedEqualityDecision,
    caller: &dyn ReaderProvision,
) -> Result<(), AdmissionStopped> {
    let mut seen: Vec<&UnitId> = Vec::new();
    for source in decision.units() {
        caller.work(1)?;
        let mut present = false;
        for previous in &seen {
            comparison(caller, previous, &source.id)?;
            if *previous == &source.id {
                present = true;
                break;
            }
        }
        if present {
            continue;
        }
        caller.storage(256)?; // Actual copied UnitTable map entry.
        id_copy(caller, &source.id)?;
        let lookup = caller.copy_unit(&source.id)?;
        // The actual mint's complete descriptor IDs cover every possible
        // materialized table key. Prepay each possible native comparison
        // BEFORE entering its original BTreeMap::get; no comparator replica.
        for candidate in decision.units() {
            comparison(caller, &lookup, &candidate.id)?;
        }
        let actual = decision.resolved_units().get(lookup).ok_or_else(|| {
            invariant(caller, "a-reader-unit-descriptor-has-its-materialized-row")
        })?;
        match (actual, &source.form) {
            (
                QuantityUnit::Declared(unit),
                EqualityUnitForm::Declared {
                    dimension_node,
                    dimension_terms,
                    path,
                },
            ) => {
                declared(caller, unit, source, dimension_node, dimension_terms, path)?;
            }
            (QuantityUnit::Compound(unit), EqualityUnitForm::Compound { dimension_terms }) => {
                dimension(caller, unit.dimension(), dimension_terms)?;
                // Actual compound roots retain the original source UnitId
                // node handles, already registered by id_copy above.
                map_terms(caller, unit.terms())?;
            }
            _ => {
                return Err(invariant(
                    caller,
                    "a-reader-unit-row-retains-its-native-form",
                ))
            }
        }
        caller.storage(core::mem::size_of::<&UnitId>())?;
        caller.allocation(seen.try_reserve_exact(1))?;
        seen.push(&source.id);
    }
    Ok(())
}
