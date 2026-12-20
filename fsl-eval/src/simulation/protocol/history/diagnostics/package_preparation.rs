// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare original admitted-package slots and selected operation clauses.

use ix_trace_rs::implements;

use filament_exact::{EffectiveId, NodeKey};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_package_base::wire_id::WireGraphPreparationError;
use fsl_package_read::BareProtocolPreparationError;

use super::super::admission::ProjectionStop;
use super::super::native;
use super::super::package::PreparedSlot;
use super::super::producer::Producers;
use super::{
    field_setup_slot, point_fault, visit_program_rows, visit_stage_expressions, SetupStop,
};
use crate::simulation::model::{ModelKeyError, ModelSimState, ModelSystem, StateClauseEntry};
use crate::simulation::protocol::package_program::{
    PackageCapture, PackageChannel, PackageControl, PackageProtocolProgram, PackageRelated,
    PackageTerminal,
};
use crate::simulation::protocol::program::Program;
use crate::value::{ProjectedClause, ProtocolSlot};

pub(super) struct PreparedPackage<'package> {
    pub(super) slots: Vec<PreparedSlot>,
    pub(super) clauses: Vec<ProjectedClause>,
    pub(super) joins: Vec<fsl_package_read::reader_protocol_projection::ReaderProtocolProjection>,
    // Borrow original inputs ONLY for actual native shared-root liveness.
    // Owned copied Unit/operand buffers retain their separate copy charges.
    pub(super) equality_inputs:
        Vec<&'package filament_semantic_value::declaration::AdmittedEqualityDecision>,
}

/// Borrow the same authenticated package/world and original retained clause
/// rows. Native declaration listing and cold world construction are not used.
/// The one actual construction admission owns every preparation in this cache.
#[implements("FR-226-AC-13")]
pub(super) fn prepare_package<'package>(
    model: &ModelSystem<'package>,
    current: (
        &ModelSimState,
        &fsl_semantics::model::observation::Observation,
    ),
    program: &Program<'_>,
    package_program: &PackageProtocolProgram<'_>,
    owner: &DiagnosticBudget,
    producers: &Producers<'_>,
) -> Result<PreparedPackage<'package>, SetupStop> {
    if !producers.shares_owner_with(owner) {
        return Err(SetupStop::native(point_fault(
            "package-preparation-shares-the-original-request-owner",
        )));
    }
    let package = model.precheck_package_owner(current).map_err(|original| {
        SetupStop::native(native::Stop::Frame(
            fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original),
        ))
    })?;
    let (world, _) = model
        .precheck_package_context(current)
        .map_err(|original| {
            SetupStop::native(native::Stop::Frame(
                fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original),
            ))
        })?;
    let declarations = model
        .precheck_package_state_clauses(current)
        .map_err(|original| {
            SetupStop::native(native::Stop::Frame(
                fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original),
            ))
        })?;
    let bounds = owner.bounds();
    let storage = owner.workspace();
    let mut prepared = PreparedPackage {
        slots: Vec::new(),
        clauses: Vec::new(),
        joins: Vec::new(),
        equality_inputs: Vec::new(),
    };
    visit_slots(package_program, program, owner, &mut |descriptor| {
        // The public package selector owns its native metadata. This
        // temporary and the retained H descriptor are distinct actual
        // copies; each is retained, then native preparation runs once.
        let selected = copy_selector(descriptor, owner).map_err(projection_stop)?;
        let (slot, projection) = package
            .prepare_protocol_slot_with(&selected, world, bounds, storage)
            .map_err(preparation_stop)?;
        let descriptor = copy_slot(descriptor, owner).map_err(projection_stop)?;
        let ready = PreparedSlot {
            descriptor,
            slot,
            projection,
        };
        field_setup_slot(owner, &mut prepared.slots).map_err(projection_stop)?;
        prepared.slots.push(ready);
        Ok(())
    })?;
    visit_program_rows::<_, _, SetupStop>(
        owner,
        || declarations.iter(),
        &mut |declaration: &StateClauseEntry| {
            if !selected_clause(program, declaration, owner)? {
                return Ok(());
            }
            let declaration = copy_clause(declaration, owner).map_err(projection_stop)?;
            let clause = package
                .project_state_clause_with(
                    &declaration.identity,
                    &declaration.name,
                    world,
                    bounds,
                    storage,
                )
                .map_err(preparation_stop)?;
            let ready = ProjectedClause {
                declaration,
                clause,
            };
            field_setup_slot(owner, &mut prepared.clauses).map_err(projection_stop)?;
            prepared.clauses.push(ready);
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, SetupStop>(
        owner,
        || program.joins.values(),
        &mut |join: &crate::simulation::protocol::program::Join| {
            let filament_checked::model::protocol::CheckedJoinPolicy::Predicate { function } =
                &join.policy
            else {
                return Ok(());
            };
            let projection = fsl_package_read::BarePackage::prepare_clause_function_with(
                package, function, world, bounds, storage,
            )
            .map_err(preparation_stop)?;
            field_setup_slot(owner, &mut prepared.joins).map_err(projection_stop)?;
            prepared.joins.push(projection);
            Ok(())
        },
    )?;
    visit_program_rows::<_, _, SetupStop>(owner, || prepared.joins.iter(), &mut |projection| {
        collect_equality_inputs(package, projection, owner, &mut prepared.equality_inputs)
    })?;
    visit_program_rows::<_, _, SetupStop>(
        owner,
        || prepared.slots.iter(),
        &mut |slot: &PreparedSlot| {
            collect_equality_inputs(
                package,
                &slot.projection,
                owner,
                &mut prepared.equality_inputs,
            )
        },
    )?;
    visit_program_rows::<_, _, SetupStop>(
        owner,
        || prepared.clauses.iter(),
        &mut |clause: &ProjectedClause| {
            collect_equality_inputs(
                package,
                clause.clause.projection(),
                owner,
                &mut prepared.equality_inputs,
            )
        },
    )?;
    Ok(prepared)
}

/// The original package program owns each expression descriptor. Preserve its
/// table/row order and every supported slot category, including Each/Event/
/// Effect/Commit, related ends, channel keys and terminal/finish expressions.
#[implements("FR-226-AC-13")]
fn visit_slots(
    program: &PackageProtocolProgram<'_>,
    runtime: &Program<'_>,
    owner: &DiagnosticBudget,
    visit: &mut impl FnMut(&ProtocolSlot) -> Result<(), SetupStop>,
) -> Result<(), SetupStop> {
    (|| {
        visit_program_rows::<_, _, SetupStop>(
            owner,
            || program.captures.iter(),
            &mut |capture: &PackageCapture| visit(&capture.initializer),
        )?;
        super::super::driver::work(owner).map_err(projection_stop)?;
        if let Some(activation) = &program.activation {
            if let Some(guard) = &activation.guard {
                visit(guard)?;
            }
        }
        visit_program_rows::<_, _, SetupStop>(
            owner,
            || program.controls.values(),
            &mut |control: &PackageControl| {
                if let Some(slot) = &control.constraint {
                    visit(slot)?;
                }
                Ok(())
            },
        )?;
        visit_program_rows::<_, _, SetupStop>(
            owner,
            || program.choices.values(),
            &mut |choices: &Vec<(
                filament_checked::model::protocol::ProtocolNodeId,
                ProtocolSlot,
            )>| {
                visit_program_rows::<_, _, SetupStop>(
                    owner,
                    || choices.iter(),
                    &mut |row: &(
                        filament_checked::model::protocol::ProtocolNodeId,
                        ProtocolSlot,
                    )| { visit(&row.1) },
                )
            },
        )?;
        visit_program_rows::<_, _, SetupStop>(
            owner,
            || program.related.values(),
            &mut |related: &Vec<PackageRelated<'_>>| {
                visit_program_rows::<_, _, SetupStop>(
                    owner,
                    || related.iter(),
                    &mut |premise: &PackageRelated<'_>| {
                        visit(&premise.ends[0])?;
                        visit(&premise.ends[1])
                    },
                )
            },
        )?;
        visit_program_rows::<_, _, SetupStop>(
            owner,
            || program.channels.iter(),
            &mut |channel: &PackageChannel| {
                if let Some(key) = &channel.key {
                    visit(&key.slot)?;
                }
                Ok(())
            },
        )?;
        super::super::driver::work(owner).map_err(projection_stop)?;
        if let Some(slot) = &program.finish {
            visit(slot)?;
        }
        super::super::driver::work(owner).map_err(projection_stop)?;
        if let PackageTerminal::When(slot) = &program.terminal {
            visit(slot)?;
        }
        visit_stage_expressions(runtime, owner, &mut |expression| match expression {
            crate::simulation::protocol::program::Expression::Package { slot, .. } => visit(slot),
            crate::simulation::protocol::program::Expression::Source(_) => Err(SetupStop::native(
                point_fault("the-package-program-retains-package-expression-authority"),
            )),
        })
    })()
}

/// Same original anchored operation/name and selected-contract policy as the
/// ordinary package footprint. Compensation selects all matching clauses.
#[implements("FR-226-AC-13")]
fn selected_clause(
    program: &Program<'_>,
    clause: &StateClauseEntry,
    owner: &DiagnosticBudget,
) -> Result<bool, SetupStop> {
    let Some((declaring, operation)) = &clause.operation else {
        return Ok(false);
    };
    super::super::driver::work(owner).map_err(projection_stop)?;
    let mut attempts = program.attempts.values();
    loop {
        super::super::driver::work(owner).map_err(projection_stop)?;
        let Some(attempt) = attempts.next() else {
            break;
        };
        if same_anchor(
            declaring,
            operation,
            &attempt.declaring,
            &attempt.operation,
            owner,
        )
        .map_err(projection_stop)?
            && selected_key(&attempt.contracts, &clause.identity, owner)?
        {
            return Ok(true);
        }
    }
    super::super::driver::work(owner).map_err(projection_stop)?;
    let mut recommendations = program.recommendations.values();
    loop {
        super::super::driver::work(owner).map_err(projection_stop)?;
        let Some(recommendation) = recommendations.next() else {
            break;
        };
        if same_anchor(
            declaring,
            operation,
            &recommendation.declaring,
            &recommendation.operation,
            owner,
        )
        .map_err(projection_stop)?
            && selected_key(&recommendation.contracts, &clause.identity, owner)?
        {
            return Ok(true);
        }
    }
    super::super::driver::work(owner).map_err(projection_stop)?;
    let mut templates = program.templates.iter();
    loop {
        super::super::driver::work(owner).map_err(projection_stop)?;
        let Some(template) = templates.next() else {
            break;
        };
        if same_anchor(
            declaring,
            operation,
            &template.declaring,
            &template.operation,
            owner,
        )
        .map_err(projection_stop)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[implements("FR-226-AC-13")]
fn selected_key(
    keys: &std::collections::BTreeSet<NodeKey>,
    key: &NodeKey,
    owner: &DiagnosticBudget,
) -> Result<bool, SetupStop> {
    super::super::driver::work(owner).map_err(projection_stop)?;
    let mut keys = keys.iter();
    loop {
        super::super::driver::work(owner).map_err(projection_stop)?;
        let Some(candidate) = keys.next() else {
            return Ok(false);
        };
        if crate::value::native_frame_keys_equal(candidate, key, owner)
            .map_err(|original| SetupStop::native(native::Stop::Frame(original)))?
        {
            return Ok(true);
        }
    }
}

#[implements("FR-226-AC-13")]
fn same_anchor(
    left: &EffectiveId,
    left_name: &str,
    right: &EffectiveId,
    right_name: &str,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    super::super::driver::work(owner)?;
    Ok(left == right && left_name == right_name)
}

#[implements("FR-226-AC-13")]
fn copy_selector(
    descriptor: &ProtocolSlot,
    owner: &DiagnosticBudget,
) -> Result<fsl_package_read::ProtocolSlotDescriptor, ProjectionStop> {
    Ok(fsl_package_read::ProtocolSlotDescriptor::new(
        copy_node(&descriptor.node, owner)?,
        copy_text(&descriptor.member, owner)?,
        descriptor.index,
    ))
}

#[implements("FR-226-AC-13")]
fn copy_slot(
    descriptor: &ProtocolSlot,
    owner: &DiagnosticBudget,
) -> Result<ProtocolSlot, ProjectionStop> {
    Ok(ProtocolSlot {
        node: copy_node(&descriptor.node, owner)?,
        member: copy_text(&descriptor.member, owner)?,
        index: descriptor.index,
    })
}

#[implements("FR-226-AC-13")]
fn copy_clause(
    original: &StateClauseEntry,
    owner: &DiagnosticBudget,
) -> Result<fsl_package_read::BareStateClauseDeclaration, ProjectionStop> {
    let name = copy_text(&original.name, owner)?;
    let identity = copy_node(&original.identity, owner)?;
    super::super::driver::work(owner)?;
    retain(owner, 8)?;
    let claim = original.claim.clone();
    let context = copy_effective(&original.context, owner)?;
    let operation = match &original.operation {
        Some((declaring, operation)) => Some(fsl_package_read::BareFrameOperation {
            declaring: copy_effective(declaring, owner)?,
            operation: copy_text(operation, owner)?,
        }),
        None => None,
    };
    Ok(fsl_package_read::BareStateClauseDeclaration {
        name,
        identity,
        claim,
        context,
        operation,
        observation: original.observation,
        invariant: original.invariant,
    })
}

/// A key shares the original's storage owner; the copy retains its handle.
#[implements("FR-226-AC-13")]
fn copy_node(original: &NodeKey, owner: &DiagnosticBudget) -> Result<NodeKey, ProjectionStop> {
    super::super::driver::work(owner)?;
    retain(owner, 8)?;
    Ok(original.clone())
}

/// An identity shares the original's storage owner; the copy retains its handle.
#[implements("FR-226-AC-13")]
fn copy_effective(
    original: &EffectiveId,
    owner: &DiagnosticBudget,
) -> Result<EffectiveId, ProjectionStop> {
    super::super::driver::work(owner)?;
    retain(owner, 8)?;
    Ok(original.clone())
}

/// A retained text copy, its bytes retained in the request owner first.
#[implements("FR-226-AC-13")]
fn copy_text(original: &str, owner: &DiagnosticBudget) -> Result<String, ProjectionStop> {
    super::super::driver::work(owner)?;
    retain(owner, original.len())?;
    let mut text = String::new();
    text.try_reserve_exact(original.len()).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested: original.len(),
        }))
    })?;
    text.push_str(original);
    Ok(text)
}

#[implements("FR-226-AC-13")]
fn retain(owner: &DiagnosticBudget, bytes: usize) -> Result<(), ProjectionStop> {
    owner
        .retain(filament_exact::length_amount(bytes))
        .map_err(ProjectionStop::Owned)
}

#[implements("FR-226-AC-13")]
fn projection_stop(original: ProjectionStop) -> SetupStop {
    SetupStop::native(native::Stop::Projection(original))
}

/// A kernel stop met inside the provider's preparation is the diagnostic
/// owner's stop; every other refusal keeps its preparation record.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn preparation_stop(original: BareProtocolPreparationError) -> SetupStop {
    match original {
        BareProtocolPreparationError::Identity(WireGraphPreparationError::Stopped(stop)) => {
            projection_stop(ProjectionStop::Owned(BudgetStop::from(stop)))
        }
        original => SetupStop::Preparation(original),
    }
}

/// Keep borrowed original producer products through the real H cache lifetime.
/// This registers no payload and clones no roots. Actual ledger input hooks
/// precede the native copies; baseline collection marks only proved shared
/// NodeKey/descriptor/enum classes through these original products.
#[implements("FR-226-AC-13")]
fn collect_equality_inputs<'package>(
    package: &'package fsl_package_read::BarePackage<'_>,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    owner: &DiagnosticBudget,
    kept: &mut Vec<&'package filament_semantic_value::declaration::AdmittedEqualityDecision>,
) -> Result<(), SetupStop> {
    let covered = package.try_for_each_projection_equality_input_with_work(
        projection,
        &mut |_| {
            owner
                .bounds()
                .poll()
                .map_err(fsl_foundation::budget::BudgetStop::from)
                .map_err(|original| projection_stop(ProjectionStop::Owned(original)))
        },
        &mut |left, right| {
            crate::value::native_frame_keys_equal(left, right, owner)
                .map_err(|original| SetupStop::native(native::Stop::Frame(original)))
        },
        &mut |original| {
            super::super::driver::work(owner).map_err(projection_stop)?;
            let mut previous = kept.iter();
            loop {
                super::super::driver::work(owner).map_err(projection_stop)?;
                let Some(previous) = previous.next() else {
                    break;
                };
                // Exact same borrowed original product, never backing identity
                // of its shared descendants or equality of two decisions.
                if std::ptr::eq(*previous, original) {
                    return Ok(());
                }
            }
            field_setup_slot(owner, kept).map_err(projection_stop)?;
            kept.push(original);
            Ok(())
        },
    )?;
    if covered {
        Ok(())
    } else {
        Err(SetupStop::native(point_fault(
            "the-original-paid-reader-product-retains-its-actual-equality-inputs",
        )))
    }
}
