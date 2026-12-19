// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored temporal requirements of an admitted package protocol.

use filament_checked::model::temporal::{CheckedTemporalClause, CheckedTemporalClauseNode};
use filament_contract_model::{
    NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    UnavailableProtocolRequirementProvenance,
};
use filament_exact::{Origin, Role};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{ModelCheckInput, PendingClauseForm};
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use fsl_package::protocol_view::ProtocolExecutionView;
use fsl_package_base::wire_id::{compare_node_ids_native, compare_node_keys_native};
use fsl_replay_base::proof_result::native_prefix_refusal::{
    admit_recording_read_charge, NativeProtocolPrefixRefusal,
};
use ix_trace_rs::implements;

/// A stop while resolving exact required temporal claims from an admitted package.
pub enum RequiredRefusal {
    /// The selected claim could not be resolved against the admitted package.
    Broken,
    /// The carrier omitted exact authored requirement provenance.
    Unavailable(UnavailableProtocolRequirementProvenance),
    /// More than one requirement owner matches the selected protocol.
    AmbiguousOwner,
    /// The original native preparation stopped.
    Native(NativeProtocolPrefixRefusal),
    /// The selected temporal form failed to read or build.
    Form(Box<PendingClauseForm>),
}

pub(super) struct PackageRequirement {
    pub temporal: usize,
    pub clause: Box<CheckedTemporalClause>,
    pub occurrence: OccurrenceKey,
}

pub(super) enum RequirementOrder {
    Authored,
    Canonical,
}

/// One required clause from the selected intake, evaluated by the shared
/// temporal engine with that intake's admitted expression letters.
pub enum RequiredClause<'a> {
    /// A clause retained by the original checked-source intake.
    Source(&'a CheckedTemporalClauseNode),
    /// A clause and its consuming occurrence read from admitted package facts.
    Package {
        /// The admitted temporal clause evaluated by the shared engine.
        clause: Box<CheckedTemporalClause>,
        /// The package occurrence whose expression letters this clause consumes.
        occurrence: OccurrenceKey,
    },
}

/// Read the admitted package's required replay clauses in canonical order
/// using the original preparation budget and cancellation.
#[implements("FR-941-AC-4", "FR-941-AC-7", "FR-850-AC-2", "FR-850-AC-17")]
pub fn package_replay_required_clauses<'a>(
    input: &ModelCheckInput<'_>,
    form: &ProtocolExecutionView<'a>,
) -> Result<Vec<RequiredClause<'a>>, RequiredRefusal> {
    let required = package_required_clauses(input, form, RequirementOrder::Canonical)?;
    let mut clauses = Vec::new();
    clauses.try_reserve_exact(required.len()).map_err(|_| {
        RequiredRefusal::Native(super::recording::recording_value_allocation(
            required
                .len()
                .saturating_mul(core::mem::size_of::<RequiredClause<'_>>()),
        ))
    })?;
    clauses.extend(
        required
            .into_iter()
            .map(|required| RequiredClause::Package {
                clause: required.clause,
                occurrence: required.occurrence,
            }),
    );
    Ok(clauses)
}

/// Test-only fault injection after the exact package row and its run form were read.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub mod form_probe {
    use super::{OccurrenceKey, PendingClauseForm};
    use std::cell::RefCell;

    struct Probe {
        error: Option<PendingClauseForm>,
        read: Option<OccurrenceKey>,
    }

    thread_local! {
        static ACTIVE: RefCell<Option<Probe>> = const { RefCell::new(None) };
    }

    /// Replace the next successful required form read and report its exact claim.
    pub fn refuse_next<T>(
        error: PendingClauseForm,
        run: impl FnOnce() -> T,
    ) -> (T, Option<OccurrenceKey>) {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                ACTIVE.set(None);
            }
        }
        assert!(ACTIVE
            .replace(Some(Probe {
                error: Some(error),
                read: None,
            }))
            .is_none());
        let _reset = Reset;
        let result = run();
        (result, ACTIVE.take().expect("active form probe").read)
    }

    pub(super) fn take_refusal(occurrence: &OccurrenceKey) -> Option<PendingClauseForm> {
        ACTIVE.with_borrow_mut(|active| {
            let probe = active.as_mut()?;
            let error = probe.error.take()?;
            probe.read = Some(occurrence.clone());
            Some(error)
        })
    }
}

/// Read the protocol's exact claims and run forms in the requested order.
#[implements("FSpec-FR-464-AC-29", "FSpec-FR-464-AC-30")]
#[implements("FR-895-AC-67", "FR-941-AC-4", "FR-850-AC-17")]
pub(super) fn package_required_clauses(
    input: &ModelCheckInput<'_>,
    form: &ProtocolExecutionView<'_>,
    order: RequirementOrder,
) -> Result<Vec<PackageRequirement>, RequiredRefusal> {
    if form.protocol.requirements().is_empty() {
        return Ok(Vec::new());
    }
    let model = input.package_owner().ok_or(RequiredRefusal::Broken)?;
    let (budget, identity) = input.reference_budget().ok_or(RequiredRefusal::Native(
        NativeProtocolPrefixRefusal::MissingBudget,
    ))?;
    let original = model
        .original_preparation_budget()
        .ok_or(RequiredRefusal::Native(
            NativeProtocolPrefixRefusal::ForeignBudget,
        ))?;
    if !std::sync::Arc::ptr_eq(budget, &original.0) || identity != original.1 {
        return Err(RequiredRefusal::Native(
            NativeProtocolPrefixRefusal::ForeignBudget,
        ));
    }
    let cancel = model.preparation_cancel();
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "protocol-required-occurrences",
    };
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::AccountingLimits::default().0,
        cancel,
    );
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let check = || {
        admit_recording_read_charge(original, cancel, NativeJoinChargeKind::Work, 0, locus)
            .map_err(RequiredRefusal::Native)
    };
    let preparation_refusal = |failure: InputPreparationFailure| {
        use fsl_package_base::wire_id::NativeWireGraphError;
        match failure {
            InputPreparationFailure::Graph(NativeWireGraphError::NativeAllocation {
                requested,
                ..
            }) => RequiredRefusal::Native(super::recording::recording_value_allocation(requested)),
            _ => check().err().unwrap_or(RequiredRefusal::Broken),
        }
    };
    check()?;
    let mut rows = model
        .package()
        .package()
        .protocol_requirement_occurrences()
        .map_err(RequiredRefusal::Unavailable)?;
    let mut requirements = Vec::new();
    let mut owner_ordinal = None;
    let projection_bytes = match order {
        RequirementOrder::Authored => {
            core::mem::size_of::<super::recording_input::Requirement<'_>>()
                + core::mem::size_of::<OccurrenceKey>()
        }
        RequirementOrder::Canonical => core::mem::size_of::<RequiredClause<'_>>(),
    };
    for _ in 0..rows.len() {
        let growth = if requirements.len() == requirements.capacity() {
            requirements.len().max(1)
        } else {
            0
        };
        let selected = {
            let mut ledger = budget
                .lock()
                .map_err(|_| RequiredRefusal::Native(NativeProtocolPrefixRefusal::Poisoned))?;
            let mut preparation = InputPreparation::new(Some(&mut *ledger), cancel, locus);
            (|| {
                preparation.work(1)?;
                let row = rows
                    .next()
                    .expect("the admitted iterator has exact size")
                    .row;
                if !compare_node_ids_native(
                    form.protocol.clause(),
                    &row.protocol,
                    &mut preparation,
                )?
                .is_eq()
                {
                    return Ok(None);
                }
                let bytes = (growth as u128) * core::mem::size_of::<PackageRequirement>() as u128
                    + (projection_bytes + core::mem::size_of::<CheckedTemporalClause>()) as u128;
                preparation.storage(bytes, bytes)?;
                preparation.work(
                    1 + if growth == 0 {
                        0
                    } else {
                        requirements.len() as u128
                    },
                )?;
                let key = model.prepare_local_node_key(&row.required_temporal, &mut preparation)?;
                Ok(Some((row, key)))
            })()
        };
        let selected = selected.map_err(preparation_refusal)?;
        let Some((row, key)) = selected else { continue };
        let ordinal = row.protocol_occurrence.ordinal;
        if *owner_ordinal.get_or_insert(ordinal) != ordinal {
            return Err(RequiredRefusal::AmbiguousOwner);
        }
        requirements.try_reserve_exact(growth).map_err(|_| {
            RequiredRefusal::Native(super::recording::recording_value_allocation(
                requirements
                    .len()
                    .saturating_add(growth)
                    .saturating_mul(core::mem::size_of::<PackageRequirement>()),
            ))
        })?;
        let (bounds, storage) = (exec.bounds(), exec.storage().budget());
        let claim = Role::construct("claim".to_owned(), bounds, storage)
            .and_then(|role| Origin::construct(role, row.temporal_occurrence.ordinal, bounds, storage))
            .map_err(|_| check().err().unwrap_or(RequiredRefusal::Broken))?;
        let occurrence = OccurrenceKey::new(key, claim);
        let temporal = usize::try_from(row.temporal_declaration_position)
            .map_err(|_| RequiredRefusal::Broken)?;
        let form =
            model.temporal_run_clause_with_source(&occurrence, CheckingLimits::default().nodes());
        #[cfg(feature = "test-support")]
        let form =
            form.and_then(|form| form_probe::take_refusal(&occurrence).map_or(Ok(form), Err));
        let (clause, _) = form.map_err(|error| match check() {
            Err(stop) => stop,
            Ok(()) => RequiredRefusal::Form(Box::new(error)),
        })?;
        check()?;
        requirements.push(PackageRequirement {
            temporal,
            clause: Box::new(clause),
            occurrence,
        });
    }
    if matches!(order, RequirementOrder::Canonical) {
        let sorted = {
            let mut ledger = budget
                .lock()
                .map_err(|_| RequiredRefusal::Native(NativeProtocolPrefixRefusal::Poisoned))?;
            let mut preparation = InputPreparation::new(Some(&mut *ledger), cancel, locus);
            canonical_order(&mut requirements, &mut preparation)
        };
        sorted.map_err(preparation_refusal)?;
    }
    check()?;
    Ok(requirements)
}

/// Sort in place and stop before the next comparison or move on denial.
#[implements("FR-941-AC-7")]
fn canonical_order(
    requirements: &mut [PackageRequirement],
    preparation: &mut InputPreparation<'_>,
) -> Result<(), fsl_package::input_preparation::InputPreparationFailure> {
    for end in 1..requirements.len() {
        let mut left = 0;
        let mut right = end;
        let target = &requirements[end].occurrence;
        while left < right {
            let mid = left + (right - left) / 2;
            let candidate = &requirements[mid].occurrence;
            let order = compare_node_keys_native(candidate.node(), target.node(), preparation)?
                .then_with(|| candidate.origin().ordinal().cmp(&target.origin().ordinal()));
            if order.is_gt() {
                right = mid;
            } else {
                left = mid + 1;
            }
        }
        if left < end {
            preparation.work((end - left + 1) as u128)?;
            requirements[left..=end].rotate_right(1);
        }
    }
    Ok(())
}
