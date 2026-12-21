// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component refutation reuses a genuinely issued earlier obligation.

use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::CheckedPackage;
use fsl_replay_base::certificate::subject::vocabulary::SubjectBinding;
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::subject_universes::SubjectDocuments;
use fsl_replay_base::proof_result::transfer_context::{TransferContextInput, TransferOwner};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_semantics::check::CompositionRule;
use ix_trace_rs::implements;

use super::mismatch::{interface_mismatch, InterfaceMismatch};
use super::premise::{PremiseDecision, TransferPremiseValue};

/// The checked declaration or original premise could not issue this refutation.
#[derive(Debug)]
pub enum ComponentRefutationRefusal {
    /// The original occurrence does not select this owner's acyclic AG-1 item.
    Selection,
    /// A declaration mismatch precedes any failed-component decision.
    DeclaredMismatch(InterfaceMismatch),
    /// The selected slot is not an actual component guarantee.
    Slot,
    /// The effective decision has no unchanged native refutation custody.
    Premise,
    /// The earlier checked owner, kind, occurrence or selected scope differs.
    Binding(&'static str),
    /// The original invocation refused checking or retaining new metadata.
    Stopped(Stop),
    /// The actual admitted declaration or its cumulative native read refused.
    Package(super::mismatch::PackageMismatchRefusal),
}

/// Validate the actual admitted component slot and the original prior record
/// projection before publishing the parent composition's native refutation.
#[allow(
    clippy::too_many_arguments,
    reason = "original parent, prior obligation and distinct native/output owners"
)]
#[implements("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
pub fn settle_package_component_refutation(
    index: RequestIndex,
    backend: BackendId,
    package: &fsl_package::BarePackage<'_>,
    claim: &OccurrenceKey,
    slot: usize,
    premise: PremiseDecision<'_>,
    binding: &SubjectBinding<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(crate::TerminalRecord, RequestIndex), ComponentRefutationRefusal> {
    let selected = super::mismatch::package::component(package, claim, slot, bounds, storage)
        .map_err(|refusal| match refusal {
            super::mismatch::PackageMismatchRefusal::Stopped(stop) =>
                ComponentRefutationRefusal::Stopped(stop),
            refusal => ComponentRefutationRefusal::Package(refusal),
        })?
        .map_err(ComponentRefutationRefusal::DeclaredMismatch)?;
    let context = native_refutation(premise)?;
    let TransferOwner::Admitted {
        binding: actual,
        package: actual_name,
    } = context.owner()
    else {
        return Err(ComponentRefutationRefusal::Binding("admitted owner form"));
    };
    bounds.poll()?;
    if *actual != selected.owner.admission_binding()
        || !same_bytes(
            actual_name.as_bytes(),
            selected.owner.name().as_bytes(),
            bounds,
        )?
        || context.claim().node() != &selected.node
        || !super::is_origin(context.claim().origin(), "claim", 0)
    {
        return Err(ComponentRefutationRefusal::Binding(
            "admitted owner, clause or mode",
        ));
    }
    same_subject(context, binding, bounds)?;
    let storage = crate::settling::reserve_transfer_context(
        package.package().name(),
        claim,
        binding,
        None,
        bounds,
        storage,
    )?;
    let context = crate::settling::transfer_context(
        TransferOwner::Admitted {
            binding: package.package().admission_binding(),
            package: package.package().name().to_owned(),
        },
        crate::settling::TransferSubject {
            claim,
            binding,
            abstract_initial: None,
            stutter_closure: false,
        },
        &TerminalValue::Refuted,
        Capability::Composition,
        None,
        None,
        storage,
    );
    Ok((
        crate::settling::retain_transfer_context(
            crate::settling::refuted_record(index, backend, None),
            Some(context),
        ),
        premise.request_index(),
    ))
}

impl From<Stop> for ComponentRefutationRefusal {
    fn from(value: Stop) -> Self {
        Self::Stopped(value)
    }
}

/// Validate an actual earlier native component result against the original
/// checked declaration and current subject before issuing its parent's record.
/// The original replay-bearing record remains with its issuing owner outside
/// this boundary. The returned position is read from that original record.
#[allow(
    clippy::too_many_arguments,
    reason = "checked parent, selected prior obligation and original subject/output owner"
)]
#[implements("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
pub fn settle_source_component_refutation(
    index: RequestIndex,
    backend: BackendId,
    package: &CheckedPackage,
    claim: &OccurrenceKey,
    slot: usize,
    premise: PremiseDecision<'_>,
    binding: &SubjectBinding<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(crate::TerminalRecord, RequestIndex), ComponentRefutationRefusal> {
    bounds.poll()?;
    if !super::is_origin(claim.origin(), "claim", 0) {
        return Err(ComponentRefutationRefusal::Selection);
    }
    let composition = package
        .checker_record()
        .compositions()
        .iter()
        .find(|composition| composition.node() == claim.node())
        .filter(|composition| {
            composition.rule() == CompositionRule::AssumeGuarantee
                && composition.cycles().is_empty()
        })
        .ok_or(ComponentRefutationRefusal::Selection)?;
    if let Some(mismatch) = interface_mismatch(composition) {
        return Err(ComponentRefutationRefusal::DeclaredMismatch(mismatch));
    }
    // Component-guarantee slots are the declaration's guarantees in their
    // original order. Borrow that row instead of rebuilding every slot key.
    let selected = &composition
        .guarantees()
        .get(slot)
        .ok_or(ComponentRefutationRefusal::Slot)?
        .reference;
    let component = composition
        .components()
        .iter()
        .find(|component| component.name == selected.component)
        .ok_or(ComponentRefutationRefusal::Slot)?;
    let mut owner = None;
    for candidate in package.dependencies().values() {
        bounds.poll()?;
        if same_bytes(
            candidate.checked().package_name().as_bytes(),
            component.subject.package.as_bytes(),
            bounds,
        )? {
            if owner.is_some() {
                return Err(ComponentRefutationRefusal::Binding(
                    "ambiguous source owner",
                ));
            }
            owner = Some(candidate.as_ref());
        }
    }
    let owner = owner.ok_or(ComponentRefutationRefusal::Binding("missing source owner"))?;
    let context = native_refutation(premise)?;
    let TransferOwner::Source(actual) = context.owner() else {
        return Err(ComponentRefutationRefusal::Binding("source owner form"));
    };
    if !std::sync::Arc::ptr_eq(actual, &owner.shared_graph())
        || context.claim().node() != &selected.node
        || !super::is_origin(context.claim().origin(), "claim", 0)
    {
        return Err(ComponentRefutationRefusal::Binding(
            "source owner or clause",
        ));
    }
    let model = owner
        .checker_record()
        .owning_model(&selected.node)
        .ok_or(ComponentRefutationRefusal::Binding("source owning model"))?;
    if !same_bytes(model.as_bytes(), component.subject.model.as_bytes(), bounds)? {
        return Err(ComponentRefutationRefusal::Binding("source selected model"));
    }
    same_subject(context, binding, bounds)?;
    let storage = crate::settling::reserve_transfer_context(
        package.checked().package_name(),
        claim,
        binding,
        None,
        bounds,
        storage,
    )?;
    let context = crate::settling::transfer_context(
        TransferOwner::Source(package.shared_graph()),
        crate::settling::TransferSubject {
            claim,
            binding,
            abstract_initial: None,
            stutter_closure: false,
        },
        &TerminalValue::Refuted,
        Capability::Composition,
        None,
        None,
        storage,
    );
    Ok((
        crate::settling::retain_transfer_context(
            crate::settling::refuted_record(index, backend, None),
            Some(context),
        ),
        premise.request_index(),
    ))
}

#[implements("FR-289-AC-3", "FR-1030-AC-13")]
fn native_refutation(
    premise: PremiseDecision<'_>,
) -> Result<&TransferContextInput, ComponentRefutationRefusal> {
    let context = premise
        .transfer_context()
        .ok_or(ComponentRefutationRefusal::Premise)?;
    if premise.value() != TransferPremiseValue::Other(ItemLabel::Refuted)
        || !premise.matches_original()
        || context.label != ItemLabel::Refuted
        || context.kind != Capability::TemporalSatisfaction
        || context.contract.is_some()
        || context.contract_query.is_some()
        || context.abstract_initial().is_some()
    {
        return Err(ComponentRefutationRefusal::Premise);
    }
    // Assume-guarantee slots execute their declared clause ordinarily.
    // This projection holds no trace to distinguish a closure-only failure.
    if context.stutter_closure() {
        return Err(ComponentRefutationRefusal::Binding(
            "ordinary component mode",
        ));
    }
    Ok(context)
}

#[implements("FR-1051-AC-43")]
fn same_bytes(
    left: &[u8],
    right: &[u8],
    bounds: &Bounds,
) -> Result<bool, Stop> {
    bounds.poll()?;
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.chunks(4096).zip(right.chunks(4096)) {
        bounds.poll()?;
        if left != right {
            return Ok(false);
        }
    }
    Ok(true)
}

#[implements("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
fn same_subject(
    context: &TransferContextInput,
    binding: &SubjectBinding<'_>,
    bounds: &Bounds,
) -> Result<(), ComponentRefutationRefusal> {
    for (actual, expected) in [
        (context.initial(), binding.initial.as_slice()),
        (
            context.universe_selectors(),
            binding.universe_selectors.as_slice(),
        ),
    ] {
        bounds.poll()?;
        if actual.len() != expected.len() {
            return Err(ComponentRefutationRefusal::Binding(
                "subject selection count",
            ));
        }
        for (actual, expected) in actual.iter().zip(expected) {
            if !same_bytes(
                actual.authority.as_bytes(),
                expected.authority.as_bytes(),
                bounds,
            )? || !same_bytes(
                actual.identity.as_bytes(),
                expected.identity.as_bytes(),
                bounds,
            )? {
                return Err(ComponentRefutationRefusal::Binding(
                    "subject selection identity",
                ));
            }
            bounds.poll()?;
            let actual = SubjectDocuments::get(&context.documents(), actual).ok_or(
                ComponentRefutationRefusal::Binding("retained subject document"),
            )?;
            let expected =
                binding
                    .snapshots
                    .get(expected)
                    .ok_or(ComponentRefutationRefusal::Binding(
                        "selected subject document",
                    ))?;
            if !same_bytes(actual, expected, bounds)? {
                return Err(ComponentRefutationRefusal::Binding(
                    "subject document content",
                ));
            }
        }
    }
    bounds.poll()?;
    if context.universes().len() != binding.universes.len() {
        return Err(ComponentRefutationRefusal::Binding("population count"));
    }
    for (actual, expected) in context.universes().iter().zip(&binding.universes) {
        if !same_bytes(
            actual.population.package.as_bytes(),
            expected.population.package.as_bytes(),
            bounds,
        )? || !same_bytes(
            actual.population.node.as_bytes(),
            expected.population.node.as_bytes(),
            bounds,
        )? {
            return Err(ComponentRefutationRefusal::Binding("population identity"));
        }
        bounds.poll()?;
        if actual.keys.len() != expected.keys.len() {
            return Err(ComponentRefutationRefusal::Binding("population key count"));
        }
        for (actual, expected) in actual.keys.iter().zip(&expected.keys) {
            if !same_bytes(actual.as_bytes(), expected.as_bytes(), bounds)? {
                return Err(ComponentRefutationRefusal::Binding("population key order"));
            }
        }
    }
    Ok(())
}
