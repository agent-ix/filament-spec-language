// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rejoin producer equality evidence with the admitted IR equality decision.

use crate::native_row::{self as charge, NativeLedger};
use crate::NativeRowError;
use filament_contract_model::{
    CheckedPackageV2, NativeJoinLocus, NativeJoinLocusSource, SelectedEqualityApplicationRow,
    SelectedEqualityFactRow,
};
use filament_contract_model::{AdmittedEqualityBoundedReadError, LeasedEqualityDecision};
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

use fsl_package_base::{Emission, EqualityFactWitness, EqualityOperandTypeRole, EqualityUnitRole};

macro_rules! test_support_api {
    ($(#[$meta:meta])* struct $name:ident $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$meta])*
        pub struct $name $($item)*
        #[cfg(not(feature = "test-support"))]
        $(#[$meta])*
        pub(crate) struct $name $($item)*
    };

    ($(#[$meta:meta])* fn $name:ident $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$meta])*
        pub fn $name $($item)*
        #[cfg(not(feature = "test-support"))]
        $(#[$meta])*
        pub(crate) fn $name $($item)*
    };
}

test_support_api! {
/// The producer's equality rows of one emission rejoined to IR's row types,
/// built once and shared by every equality application read from it.
struct EqualityRows {
    application_rows: Vec<SelectedEqualityApplicationRow>,
    fact_rows: Vec<SelectedEqualityFactRow>,
}
}

#[cfg(feature = "test-support")]
test_support_api! {
fn admitted_equality(
    emission: &Emission,
    package: &CheckedPackageV2,
    application: &filament_contract_model::CheckedNodeId,
    occurrence: &filament_contract_model::CheckedOccurrence,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<LeasedEqualityDecision, fsl_package_base::NativeJoinFailure> {
    // Read the admitted equality decision for one exact emitted application.
    // The producer rows supply only identity correspondence; IR validates
    // them against this package's admitted decision before returning it.
    let rows = equality_rows(emission, bounds, storage)?;
    admitted_equality_from(emission, &rows, package, application, occurrence, bounds, storage)
        .map_err(propagate_stop)
}
}

/// [`Self::admitted_equality`] over rows already built by
/// [`Self::equality_rows`].
pub(crate) fn admitted_equality_from(
    emission: &Emission,
    rows: &EqualityRows,
    package: &CheckedPackageV2,
    application: &filament_contract_model::CheckedNodeId,
    occurrence: &filament_contract_model::CheckedOccurrence,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<LeasedEqualityDecision, AdmittedEqualityBoundedReadError> {
    package.admitted_equality_bounded(
        application,
        occurrence,
        &rows.application_rows,
        &rows.fact_rows,
        emission.selected_source_unit_rows(),
        bounds,
        storage,
    )
}

#[cfg(feature = "test-support")]
fn propagate_stop(error: AdmittedEqualityBoundedReadError) -> fsl_package_base::NativeJoinFailure {
    match error {
        AdmittedEqualityBoundedReadError::Refused(error) =>
            fsl_package_base::NativeJoinFailure::Equality(Box::new(error)),
        AdmittedEqualityBoundedReadError::Stopped(stop) =>
            crate::row_ledger::stopped("equality_decision")(stop).into(),
    }
}

/// The producer's equality witness of this emission for the package
/// `package` was emitted as, as the handoff writes it to `equality.json`
/// (FR-531 "The equality file").
///
/// # Errors
///
/// The original stop when cancellation or the storage owner interrupts the
/// read. No partial witness is returned.
#[implements("FR-531-AC-29")]
pub fn equality_witness(
    emission: &Emission,
    package: &CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<crate::ReadEqualityRows, NativeRowError> {
    let mut ledger = NativeLedger::new(bounds, storage)
        .map_err(crate::row_ledger::stopped("equality_witness"))?;
    let locus = charge::start(&mut ledger, "equality_witness")?;
    charge::text(&mut ledger, locus, package.name())?;
    charge::items(&mut ledger, locus, emission.selected_source_unit_rows().len())?;
    for (index, unit) in emission.selected_source_unit_rows().iter().enumerate() {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "equality_source_unit_row",
        };
        charge::source_unit(&mut ledger, locus, unit)?;
    }
    let rows = materialize_equality_rows(emission, &mut ledger)?;
    Ok(crate::ReadEqualityRows::of_rows(
        package,
        rows.application_rows,
        rows.fact_rows,
        emission.selected_source_unit_rows().to_vec(),
    ))
}

test_support_api! {
/// Every producer equality row of this emission, in IR's row types.
fn equality_rows(
    emission: &Emission,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EqualityRows, NativeRowError> {
    let mut ledger = NativeLedger::new(bounds, storage)
        .map_err(crate::row_ledger::stopped("equality_rows"))?;
    materialize_equality_rows(emission, &mut ledger)
}
}

fn materialize_equality_rows(
    emission: &Emission,
    budget: &mut NativeLedger<'_>,
) -> Result<EqualityRows, NativeRowError> {
    let locus = charge::start(budget, "equality_rows")?;
    charge::items(
        budget,
        locus,
        emission.equality_producer_identity_rows().len(),
    )?;
    charge::work(
        budget,
        locus,
        (emission.equality_producer_identity_rows().len() as u128).saturating_mul(2),
    )?;
    for (index, row) in emission
        .equality_producer_identity_rows()
        .iter()
        .enumerate()
    {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "equality_application_row",
        };
        charge::node(budget, locus, row.checked_node())?;
        charge::source_map(budget, locus, row.source_map_entry())?;
        charge::text(budget, locus, row.location().occurrence().role().as_str())?;
    }
    charge::work(
        budget,
        locus,
        (emission.equality_fact_witness_rows().len() as u128).saturating_mul(3),
    )?;
    let fact_count = emission
        .equality_fact_witness_rows()
        .iter()
        .filter(|row| row.selected_for_emission())
        .count();
    charge::items(budget, locus, fact_count)?;
    for row in emission
        .equality_fact_witness_rows()
        .iter()
        .enumerate()
        .filter(|(_, row)| row.selected_for_emission())
    {
        let (index, row) = row;
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "equality_fact_row",
        };
        charge::node(budget, locus, row.checked_application())?;
        charge::node(budget, locus, row.structural_node())?;
        charge::source_map(budget, locus, row.source_map_entry())?;
        if let Some(owner) = row.owner() {
            charge::owner(budget, locus, owner)?;
        }
        if let Some(value_type) = row.value_type() {
            charge::value_type(budget, locus, value_type)?;
        }
        match row.fact() {
            EqualityFactWitness::OperandType { .. } | EqualityFactWitness::TextPlanType { .. } => {}
            EqualityFactWitness::Unit {
                unit_id,
                quantity_type,
                ..
            } => {
                charge::unit(budget, locus, unit_id)?;
                charge::node(budget, locus, quantity_type)?;
            }
            EqualityFactWitness::DimensionDeclaration { unit_id, .. } => {
                charge::unit(budget, locus, unit_id)?
            }
            EqualityFactWitness::DimensionTerm {
                unit_id,
                base_node,
                exponent,
                ..
            } => {
                charge::unit(budget, locus, unit_id)?;
                charge::node(budget, locus, base_node)?;
                charge::text(budget, locus, exponent)?;
            }
            EqualityFactWitness::ConversionEdge {
                unit_id,
                target_node,
                scale,
                offset,
                ..
            } => {
                charge::unit(budget, locus, unit_id)?;
                charge::node(budget, locus, target_node)?;
                for value in [
                    &scale.numerator,
                    &scale.denominator,
                    &offset.numerator,
                    &offset.denominator,
                ] {
                    charge::text(budget, locus, value)?;
                }
            }
            EqualityFactWitness::EnumMember {
                source_declaration_node,
                declaration_node,
                member_node,
                case,
                ..
            } => {
                for node in [source_declaration_node, declaration_node, member_node] {
                    charge::node(budget, locus, node)?;
                }
                charge::text(budget, locus, case)?;
            }
        }
    }
    let application_rows = emission
        .equality_producer_identity_rows()
        .iter()
        .map(|row| {
            SelectedEqualityApplicationRow::new(
                row.checked_node().clone(),
                row.occurrence().clone(),
                row.source_map_entry().clone(),
                row.application().clone(),
                row.location().clone(),
            )
        })
        .collect::<Vec<_>>();
    let mut fact_rows = Vec::with_capacity(fact_count);
    for row in emission
        .equality_fact_witness_rows()
        .iter()
        .filter(|row| row.selected_for_emission())
    {
        use filament_contract_model::{
            EqualityDimensionRole as IrDimensionRole, EqualityFactWitness as IrFact,
            EqualityOperandTypeRole as IrOperandRole, EqualityUnitRole as IrUnitRole,
        };

        let fact = match row.fact() {
            EqualityFactWitness::OperandType { position, role } => IrFact::OperandType {
                position: *position,
                role: match role {
                    EqualityOperandTypeRole::Source => IrOperandRole::Source,
                    EqualityOperandTypeRole::ConversionTarget => IrOperandRole::ConversionTarget,
                },
            },
            EqualityFactWitness::Unit {
                unit_id,
                quantity_type,
                operand_position,
                role,
            } => IrFact::Unit {
                unit_id: unit_id.clone(),
                quantity_type: quantity_type.clone(),
                operand_position: *operand_position,
                role: match role {
                    EqualityUnitRole::Source => IrUnitRole::Source,
                    EqualityUnitRole::ConversionTarget => IrUnitRole::ConversionTarget,
                },
            },
            EqualityFactWitness::DimensionDeclaration {
                unit_id,
                operand_position,
                role,
                ordinal,
            } => IrFact::DimensionDeclaration {
                unit_id: unit_id.clone(),
                operand_position: *operand_position,
                role: match role {
                    fsl_semantics::check::EqualityDimensionRole::UnitDimension => {
                        IrDimensionRole::UnitDimension
                    }
                    fsl_semantics::check::EqualityDimensionRole::ConversionDimension => {
                        IrDimensionRole::ConversionDimension
                    }
                    fsl_semantics::check::EqualityDimensionRole::CompoundBase => {
                        IrDimensionRole::CompoundBase
                    }
                    fsl_semantics::check::EqualityDimensionRole::BaseDimension => {
                        IrDimensionRole::BaseDimension
                    }
                },
                ordinal: *ordinal,
            },
            EqualityFactWitness::DimensionTerm {
                unit_id,
                operand_position,
                ordinal,
                base,
                base_node,
                exponent,
            } => IrFact::DimensionTerm {
                unit_id: unit_id.clone(),
                operand_position: *operand_position,
                ordinal: *ordinal,
                base: base.clone(),
                base_node: base_node.clone(),
                exponent: exponent.clone(),
            },
            EqualityFactWitness::ConversionEdge {
                unit_id,
                operand_position,
                ordinal,
                target,
                target_node,
                scale,
                offset,
            } => IrFact::ConversionEdge {
                unit_id: unit_id.clone(),
                operand_position: *operand_position,
                ordinal: *ordinal,
                target: target.clone(),
                target_node: target_node.clone(),
                scale: scale.clone(),
                offset: offset.clone(),
            },
            EqualityFactWitness::TextPlanType { position, role } => IrFact::TextPlanType {
                position: *position,
                role: match role {
                    EqualityOperandTypeRole::Source => IrOperandRole::Source,
                    EqualityOperandTypeRole::ConversionTarget => IrOperandRole::ConversionTarget,
                },
            },
            EqualityFactWitness::EnumMember {
                source_declaration,
                source_declaration_node,
                declaration,
                declaration_node,
                member,
                member_node,
                case,
                ordinal,
                ordered,
            } => IrFact::EnumMember {
                source_declaration: source_declaration.clone(),
                source_declaration_node: source_declaration_node.clone(),
                declaration: declaration.clone(),
                declaration_node: declaration_node.clone(),
                member: member.clone(),
                member_node: member_node.clone(),
                case: case.clone(),
                ordinal: *ordinal,
                ordered: *ordered,
            },
        };
        fact_rows.push(SelectedEqualityFactRow {
            application: row.application().clone(),
            checked_application: row.checked_application().clone(),
            occurrence: row.occurrence().clone(),
            source_map_entry: row.source_map_entry().clone(),
            structural_key: row.structural_key().clone(),
            structural_node: row.structural_node().clone(),
            owner: row.owner().cloned(),
            value_type: row
                .value_type()
                .map(|value| {
                    value
                        .checked_copy(budget.bounds(), budget.owner())
                        .map(std::sync::Arc::new)
                })
                .transpose()
                .map_err(crate::row_ledger::stopped("equality_rows"))?,
            fact,
        });
    }
    Ok(EqualityRows {
        application_rows,
        fact_rows,
    })
}
