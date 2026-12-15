// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531, FR-533, FR-945: evaluation of calls from a package read from its
//! bytes alone.
//!
//! The call selects the slot from the package's `protocol` node, projects its
//! expression and the declarations it runs against from the package's nodes
//! and the identity rows, admits the supply, and runs the one S6a machine
//! over the projection. No value of the source side (a `CheckedPackage`, a
//! `CheckedBody`, a source graph) reaches any step.

mod join;
#[cfg(feature = "test-support")]
pub(super) mod funded_state;
use super::population::{self, Preflight};
pub(crate) use join::{
    evaluate_join_predicate, evaluate_prepared_package_join_with_points_diagnostic,
};

use filament_checked::model::expression::ExpressionRecord;
use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;
use filament_eval::{
    CallAdmissionFailure, CallAdmissionLocus, CallFailure, Evaluation, FamilyOutcome, SessionLimits,
};
use filament_exact::{Charge, ChargePoint, Meter, NodeKey, Outcome, Value};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::DiagnosticFrameError;
use fsl_package_read::{
    BareClauseTerm, BarePackage, BareSelectionFailure, BareSlot, BareWorld, ClauseBinder,
    ProtocolSlotDescriptor, SourceOperationClause,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use super::evaluate::reader_source::ReaderNode;
use super::evaluate::{DiagnosticRun, Machine, ReferenceOrigins, UnavailableRead, World};
use super::protocol_slot::{
    resolve, BinderCharges, ProtocolSlot, ProtocolSlotEvaluation, ProtocolSupply,
};
use super::slot_supply::{admit_slot_supply, AdmittedSupply, SlotHost, SourceView};
use super::{
    unsupported_projection, ApplicationObservation, ApplicationObservationOptions,
    CheckedPackageEvaluation, ClauseEvaluation, ClauseSetEvaluation, FrameEvaluation,
    QualifiedName, Separation, SuppliedFailure, SuppliedLimits, SuppliedRun,
    ValueInvariantEvaluation,
};

/// Evaluate one package capture with the model activation's observation and
/// original native ledger, using the same model-read policy as holds and guards.
#[allow(clippy::too_many_arguments)]
#[implements("FR-337-AC-11", "FR-531-AC-69")]
pub(crate) fn evaluate_model_capture(
    package: &BarePackage<'_>,
    clause: &NodeKey,
    index: usize,
    over: Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    meter: &mut Meter,
    consuming: Option<(&OccurrenceKey, &mut filament_contract_model::NativeJoinBudget)>,
) -> Result<Evaluation, super::TemporalUseFailure> {
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let term = if let Some((claim, budget)) = consuming {
        if clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        package
            .project_capture_for_use(claim, index, budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(package, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?
    } else {
        package
            .project_capture(clause, index)
            .map_err(|failure| refusal(package, failure))?
    };
    evaluate_model_term(
        &world,
        &term,
        &over,
        absent_population,
        captures,
        objects,
        reference_bindings,
        meter,
    )
    .map_err(super::TemporalUseFailure::Call)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-337-AC-11", "FR-125-AC-18")]
fn evaluate_model_term(
    world: &BareWorld,
    term: &BareClauseTerm,
    over: &Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    evaluate_model_term_in_world(
        World::Bytes(world),
        term,
        over,
        absent_population,
        captures,
        objects,
        reference_bindings,
        meter,
    )
}

#[allow(clippy::too_many_arguments)]
fn evaluate_model_term_in_world(
    world: World<'_>,
    term: &BareClauseTerm,
    over: &Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    let arguments = clause_arguments(term, over, captures)?;
    let reads = BTreeMap::new();
    let mut machine = Machine::with_world(world, objects, None, Some(&reads), meter, &[])
        .with_reference_bindings(reference_bindings);
    if let Some(population) = absent_population {
        let Value::Reference(key) = over else {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-125",
                "absent-model-over-is-reference",
            )));
        };
        for (slot, binder) in term.binders() {
            if matches!(binder, ClauseBinder::Over | ClauseBinder::Trigger) {
                machine =
                    machine.with_absent_key(*slot, population.as_str().to_owned(), key.clone());
            }
        }
    }
    machine
        .run(
            ReaderNode::root(term.projection()),
            term.projection().frame_slots(),
            arguments,
        )
        .map_err(CallFailure::Fault)
}

/// Evaluate a package `holds` projection against the model's admitted type
/// environment while retaining the package's own enum metadata.
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-6", "FR-850-AC-2")]
pub(crate) fn evaluate_model_holds_with_types(
    package: &BarePackage<'_>,
    atom: &super::HoldsAtom,
    over: Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let term = package
        .project_holds(&atom.clause, atom.position)
        .map_err(|failure| refusal(package, failure))?;
    evaluate_model_term_in_world(
        World::BytesWithTypes {
            world: &world,
            types,
        },
        &term,
        &over,
        absent_population,
        captures,
        objects,
        reference_bindings,
        meter,
    )
}

/// Evaluate a consuming package `holds` projection against the model's
/// admitted type environment and the invocation's original native ledger.
#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-6", "FR-850-AC-2")]
pub(crate) fn evaluate_model_holds_for_use_with_types(
    package: &BarePackage<'_>,
    atom: &super::HoldsAtom,
    over: Value,
    absent_population: Option<&PopulationKey>,
    captures: &[Value],
    objects: &ObjectEnvironment,
    reference_bindings: &crate::simulation::model::ReferenceBindings,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
    claim: &OccurrenceKey,
    native_budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<Evaluation, super::TemporalUseFailure> {
    if &atom.clause != claim.node() {
        return Err(CallFailure::Fault(InternalFault::new(
            "FR-940",
            "consuming-claim-matches-clause",
        ))
        .into());
    }
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let term = package
        .project_holds_for_use(claim, atom.position, native_budget)
        .map_err(|failure| match failure {
            fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                super::TemporalUseFailure::Call(refusal(package, failure))
            }
            fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                super::TemporalUseFailure::Use(failure)
            }
        })?;
    evaluate_model_term_in_world(
        World::BytesWithTypes {
            world: &world,
            types,
        },
        &term,
        &over,
        absent_population,
        captures,
        objects,
        reference_bindings,
        meter,
    )
    .map_err(super::TemporalUseFailure::Call)
}

/// Evaluate a reader projection over the local frame with the shared
/// bytes-only package machine.
pub fn evaluate_bare_expression(
    world: &BareWorld,
    expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    frame: Vec<Option<Value>>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let objects = ObjectEnvironment::default();
    let reads = BTreeMap::new();
    Machine::with_world(
        World::Bytes(world),
        &objects,
        None,
        Some(&reads),
        meter,
        &[],
    )
    .run_frame(ReaderNode::root(expression), frame)
}

/// Evaluate an admitted refinement row over the existing model world's
/// generated observation and original parameter values.
///
/// This borrows the world's already constructed declarations and uses the
/// caller's meter through the same machine entry as a source refinement row.
///
/// # Errors
/// Returns the evaluator's invariant fault without a fallback value.
pub fn evaluate_bare_refinement_row(
    world: &BareWorld,
    expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = BTreeMap::new();
    Machine::with_world(World::Bytes(world), current, None, Some(&reads), meter, &[]).run(
        ReaderNode::root(expression),
        expression.frame_slots(),
        bindings,
    )
}

/// Use the clause evaluator over a package history update's two observations.
#[implements("FR-138-AC-3", "FR-138-AC-11")]
pub(crate) fn evaluate_bare_history_update(
    world: &BareWorld,
    expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    (pre, post): (&ObjectEnvironment, &ObjectEnvironment),
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    // The ordinary history observation has no provenance trail. The
    // machine's lexical `pre` anchor selects the earlier observation,
    // including reads in a function reached from that anchor.
    let reads = BTreeMap::new();
    #[cfg(feature = "test-support")]
    let mut allocation = super::history_update_allocation::reservation();
    let machine = Machine::with_world(
        World::Bytes(world),
        post,
        Some(pre),
        Some(&reads),
        meter,
        &[],
    );
    #[cfg(feature = "test-support")]
    let machine = match allocation.as_mut() {
        Some(allocation) => machine.with_ordinary_allocation(allocation),
        None => machine,
    };
    machine.run(
        ReaderNode::root(expression),
        expression.frame_slots(),
        bindings,
    )
}

/// Evaluate an admitted source operation contract clause by its checked
/// operation anchor on the bytes-only route.
///
/// The anchor is joined to the package's source-operation identity rows before
/// the clause function is projected. This cannot call a synthesized
/// precondition by a public display name.
///
/// # Errors
///
/// Returns the same typed selection, argument-admission, or evaluator failure
/// used by the other bare-package evaluation entries.
#[implements("FR-531-AC-40")]
pub fn evaluate_bare_source_operation_clause(
    package: &BarePackage<'_>,
    anchor: &CheckedNodeId,
    clause: SourceOperationClause,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
    native_budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<Evaluation, BareSourceOperationEvaluationFailure> {
    let projection = package
        .project_source_operation_clause(anchor, clause, native_budget)
        .map_err(|failure| match failure {
            fsl_package_read::BareSourceOperationFailure::Selection(failure) => {
                BareSourceOperationEvaluationFailure::Call(refusal(package, failure))
            }
            fsl_package_read::BareSourceOperationFailure::NativeJoin(failure) => {
                BareSourceOperationEvaluationFailure::NativeJoin(failure)
            }
        })?;
    let selected = projection
        .selected_function()
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "FR-531",
                "bare-source-operation-clause-is-selected",
            ))
        })
        .map_err(BareSourceOperationEvaluationFailure::Call)?;
    let parameters = selected
        .parameters
        .iter()
        .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
        .collect::<Vec<_>>();
    let world = package
        .world_with_source_objects()
        .map_err(|failure| BareSourceOperationEvaluationFailure::Call(refusal(package, failure)))?;
    super::admit_arguments_under_meter(&parameters, &arguments, objects, world.types(), meter)
        .map_err(BareSourceOperationEvaluationFailure::Call)?;
    Machine::from_bare_package(&world, objects, meter)
        .run(ReaderNode::root(&projection), selected.slots, arguments)
        .map_err(|fault| BareSourceOperationEvaluationFailure::Call(CallFailure::Fault(fault)))
}

/// Why the ledger-less value-invariant entries of the evaluation trait refuse.
const UNFUNDED_INVARIANTS: &str = "type-invariants-need-the-callers-native-ledger";

/// Why the package form of a value-invariant selection stopped. The caller's
/// original native allowance and cancellation stay distinct from evaluator
/// and selection failures.
#[derive(Debug)]
pub enum BareValueInvariantFailure {
    /// The provider's funded table read was denied or cancelled by the
    /// caller's original ledger and handle.
    Funding(fsl_package_read::BareFundingFailure),
    /// The package carries no type-invariant table at all (FR-940-AC-65): a
    /// complete empty table is not this failure.
    TypeInvariantsUnavailable,
    /// The invariants did not read, or the evaluator
    /// failed.
    Call(CallFailure),
    /// Ordering the original typed value paths stopped under the output owner.
    PathComparison(fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure),
}

/// FR-652, FR-940: the no-clause value-invariant selection over the admitted
/// package's own invariant table and nodes, under the caller's original
/// native ledger `budget` and `cancel` for the funded table read and the
/// semantic `meter` for evaluation. The original request's `owner` funds
/// ordering the typed value paths and spans every selection in the request.
///
/// # Errors
///
/// [`BareValueInvariantFailure::Funding`] for the original denial or
/// cancellation of the table read; [`BareValueInvariantFailure::TypeInvariantsUnavailable`]
/// for a package with no table; otherwise the typed unread or
/// evaluator failure as [`BareValueInvariantFailure::Call`].
/// A stopped typed path comparison is preserved as
/// [`BareValueInvariantFailure::PathComparison`].
#[implements("FR-366-AC-4", "FR-940-AC-65")]
#[implements("FSpec-FR-331-AC-87")]
pub fn evaluate_bare_value_invariant_selection(
    package: &BarePackage<'_>,
    world: &fsl_package_read::BareWorld,
    observations: &fsl_semantics::model::observation::ValueInvariantObservations,
    meter: &mut Meter,
    budget: &mut filament_contract_model::NativeJoinBudget,
    cancel: &filament_exact::Cancel,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ValueInvariantEvaluation, BareValueInvariantFailure> {
    use fsl_package_read::BareTypeInvariantFailure as Read;
    let invariants = package
        .type_invariants(budget, cancel)
        .map_err(|failure| match failure {
            Read::Funding(failure) => BareValueInvariantFailure::Funding(failure),
            Read::Unavailable => BareValueInvariantFailure::TypeInvariantsUnavailable,
            Read::Selection(failure) => BareValueInvariantFailure::Call(refusal(package, failure)),
        })?;
    super::value_invariants::evaluate_selection_over_package(
        package,
        world,
        &invariants,
        observations,
        meter,
        owner,
    )
    .map_err(|failure| match failure {
        super::ValueInvariantEvaluationFailure::Call(failure) => {
            BareValueInvariantFailure::Call(failure)
        }
        super::ValueInvariantEvaluationFailure::PathComparison(failure) => {
            BareValueInvariantFailure::PathComparison(failure)
        }
    })
}

/// Refusal from the bytes-only source-operation entry. Native join exhaustion
/// remains separate from evaluator call failures and retains its typed limit.
#[derive(Debug)]
pub enum BareSourceOperationEvaluationFailure {
    /// Caller-owned native identity/projection work was exhausted.
    NativeJoin(fsl_package_base::NativeJoinFailure),
    /// The operation selection, argument admission or evaluator call failed.
    Call(CallFailure),
}

/// A selection or projection refusal as the call reports it (FR-533
/// "Refusals and loci of the bare slot call"): a witness refusal at the
/// `Package` locus, an unsupported projection at its `Node` locus, a missing
/// node or member at theirs.
pub(super) fn refusal(package: &BarePackage<'_>, failure: BareSelectionFailure) -> CallFailure {
    match failure.into_view(package.package().name()) {
        Ok(view) => unsupported_projection(&view),
        Err(failure) => resolve::selection_failure(failure),
    }
}

fn clock_declarations(
    package: &BarePackage<'_>,
) -> Result<fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable, CallFailure>
{
    use fsl_semantics::model::observation::AdmissionFailure;
    package
        .clock_declaration_table()
        .map_err(|failure| match failure {
            AdmissionFailure::Fault(fault) => CallFailure::Fault(fault),
            AdmissionFailure::Refused(record) => CallFailure::Admission(Box::new(
                CallAdmissionFailure::Refused(filament_eval::CallAdmissionRecord {
                    record: *record,
                    locus: CallAdmissionLocus::Package,
                }),
            )),
            AdmissionFailure::Incomplete(record) => CallFailure::Admission(Box::new(
                CallAdmissionFailure::Incomplete(filament_eval::CallAdmissionRecord {
                    record: *record,
                    locus: CallAdmissionLocus::Package,
                }),
            )),
        })
}

/// Run the package atom through the same component-aware machine as a source
/// atom, including absent-key bindings.
fn evaluate_hyper_holds(
    package: &BarePackage<'_>,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    evaluate_hyper_holds_inner(package, clause, atom, slots, components, None, meter)
}

/// FR-487 "Evaluating a match conjunct" over the admitted package: the
/// conjunct's condition node is projected as it stands in the package and
/// run with the conjunct's step-label slots bound. A step label is a
/// transition identity, so the conjunct reads no state and runs over an
/// empty object environment.
fn evaluate_package_step_predicate(
    package: &BarePackage<'_>,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    part: crate::hyper::MatchPart,
    conjunct: usize,
    labels: &[crate::hyper::StepLabel<'_>],
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    use crate::hyper::MatchPart;
    use filament_checked::model::hyper::StepRead;
    let fault = |invariant| CallFailure::Fault(InternalFault::new("S6a", invariant));
    let steps = clause.package_steps();
    let (conjuncts, expected) = match part {
        MatchPart::Universal => (
            steps.mu_universal(),
            clause
                .quantifiers()
                .iter()
                .filter(|quantifier| {
                    quantifier.kind() == filament_checked::model::hyper::QuantifierKind::Forall
                })
                .count(),
        ),
        MatchPart::Existential => (steps.mu_existential(), clause.quantifiers().len()),
    };
    let predicate = conjuncts
        .get(conjunct)
        .ok_or_else(|| fault("step-predicate-conjunct-in-range"))?;
    if labels.len() != expected {
        return Err(fault("step-predicate-reads-one-label-per-trace"));
    }
    let mut values = Vec::with_capacity(predicate.slots().len());
    for read in predicate.slots() {
        let trace = match read {
            StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
            StepRead::Argument(argument) => argument.trace(),
            StepRead::Stutter => return Err(fault("step-predicate-slot-is-a-read")),
        };
        let label = clause
            .quantifiers()
            .iter()
            .position(|quantifier| quantifier.variable() == trace)
            .and_then(|index| labels.get(index))
            .ok_or_else(|| fault("step-predicate-label-of-a-trace"))?;
        values.push(
            crate::hyper::slot_value(read, label)
                .map_err(|_| fault("step-label-decodes-at-its-type"))?,
        );
    }
    let (condition, count) = predicate.condition();
    if count != values.len() {
        return Err(fault("step-predicate-binds-one-value-per-slot"));
    }
    let claim = clause
        .occurrence()
        .ok_or_else(|| fault("hyper-clause-has-an-assembled-occurrence"))?;
    let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
    let projection =
        package
            .project_hyper_match(&claim, condition)
            .map_err(|failure| match failure {
                fsl_package_read::BareClauseRefusal::Selection(failure) => refusal(package, failure),
                fsl_package_read::BareClauseRefusal::Pending { fact, .. } => unmet(package, fact),
            })?;
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let no_objects: Vec<(
        filament_exact::ObjectReference,
        Vec<(&str, filament_exact::FieldValue)>,
    )> = Vec::new();
    let objects = ObjectEnvironment::new(
        filament_semantic_value::object_closure::ObjectClosure::new(world.types(), no_objects, &[])
            .map_err(|_| fault("empty-object-closure-admits"))?,
    );
    Machine::from_bare_package(&world, &objects, meter)
        .run(
            ReaderNode::root(&projection),
            projection.frame_slots(),
            values,
        )
        .map_err(CallFailure::Fault)
}

pub(crate) fn evaluate_hyper_holds_with_component_bindings(
    package: &BarePackage<'_>,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: &[&crate::simulation::model::ReferenceBindings],
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    evaluate_hyper_holds_inner(
        package,
        clause,
        atom,
        slots,
        components,
        Some(reference_bindings),
        meter,
    )
}

fn evaluate_hyper_holds_inner(
    package: &BarePackage<'_>,
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    atom: filament_checked::model::temporal::FormulaNodeId,
    slots: Vec<crate::hyper::HyperSlot>,
    components: &[&ObjectEnvironment],
    reference_bindings: Option<&[&crate::simulation::model::ReferenceBindings]>,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    let fault = |invariant| CallFailure::Fault(InternalFault::new("S6a", invariant));
    clause
        .package_atoms()
        .get(&atom.index())
        .ok_or_else(|| fault("hyper-atom-resolved-by-clause"))?;
    if slots.len() != clause.atom_slots().len() {
        return Err(fault("hyper-atom-binds-one-value-per-slot"));
    }
    if components.len() != clause.quantifiers().len() {
        return Err(fault("hyper-atom-observes-one-state-per-trace"));
    }
    let first = components
        .first()
        .copied()
        .ok_or_else(|| fault("hyper-atom-observes-one-state-per-trace"))?;
    let claim = clause
        .occurrence()
        .ok_or_else(|| fault("hyper-clause-has-an-assembled-occurrence"))?;
    let claim = OccurrenceKey::new(claim.node().clone(), claim.origin().clone());
    let term =
        package
            .project_hyper_holds(&claim, atom.index())
            .map_err(|failure| match failure {
                fsl_package_read::BareClauseRefusal::Selection(failure) => refusal(package, failure),
                fsl_package_read::BareClauseRefusal::Pending { fact, .. } => unmet(package, fact),
            })?;
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let mut machine = Machine::from_bare_package(&world, first, meter).with_components(
        super::evaluate::ComponentReads {
            environments: components,
            pre_environments: None,
            reads: term.component_reads(),
            observations: None,
        },
    );
    if let Some(reference_bindings) = reference_bindings {
        machine = machine.with_component_reference_bindings(reference_bindings);
    }
    let mut values = Vec::with_capacity(slots.len());
    for (slot, binding) in slots.into_iter().enumerate() {
        match binding {
            crate::hyper::HyperSlot::Bound(value) => values.push(value),
            crate::hyper::HyperSlot::Absent { key, population } => {
                machine =
                    machine.with_absent_key(slot, population.as_str().to_owned(), key.clone());
                values.push(Value::Reference(key));
            }
        }
    }
    machine
        .run(
            ReaderNode::root(term.projection()),
            term.projection().frame_slots(),
            values,
        )
        .map_err(CallFailure::Fault)
}

fn function_projection(
    package: &BarePackage<'_>,
    function: &QualifiedName,
) -> Result<fsl_package_read::reader_protocol_projection::ReaderProtocolProjection, CallFailure> {
    let name = function
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()))?;
    package
        .project_function(name)
        .map_err(|failure| function_refusal(package, failure))?
        .ok_or_else(|| InputRefusal::UnknownFunction(function.render_double_colon()).into())
}

fn function_refusal(package: &BarePackage<'_>, failure: BareSelectionFailure) -> CallFailure {
    match failure {
        BareSelectionFailure::FunctionParameterType { position, view } => {
            unsupported_function_type(&view, "position", position.to_string())
        }
        BareSelectionFailure::FunctionResultType { function, view } => {
            unsupported_function_type(&view, "function", function)
        }
        other => refusal(package, other),
    }
}

fn unsupported_function_type(
    view: &fsl_package_read::reader_protocol_projection::UnsupportedView,
    detail: &'static str,
    value: String,
) -> CallFailure {
    let (code, cause) = view.catalog();
    let mut record = super::occurrence_record(code, cause, Vec::new());
    record.fields.insert(detail, value);
    let locus = view
        .locus()
        .key()
        .map_or(CallAdmissionLocus::Package, |key| {
            CallAdmissionLocus::Node(key.clone())
        });
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        filament_eval::CallAdmissionRecord { record, locus },
    )))
}

/// What supply admission reads from a bytes-only package: the bare
/// environment, the package's model selections and population catalog, and
/// the owner of an observation (FR-533 "Observation admission").
struct BareHost<'w, 'p> {
    package: &'w BarePackage<'p>,
    world: &'w BareWorld,
    levels: BTreeMap<NodeKey, usize>,
}

impl SlotHost for BareHost<'_, '_> {
    fn types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        self.world.types()
    }

    fn clock_declarations(
        &self,
    ) -> Result<
        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
        CallFailure,
    > {
        clock_declarations(self.package)
    }

    fn binder_level(&self, key: &NodeKey) -> usize {
        self.levels.get(key).copied().unwrap_or(usize::MAX)
    }

    fn population_types(
        &self,
        node: &NodeKey,
    ) -> Option<(
        &filament_checked::key::DeclarationKey,
        &[filament_exact::EffectiveId],
    )> {
        self.package.population_types(node)
    }

    fn holds_model(
        &self,
        model: &filament_checked::model::domain_package::DomainPackageRef,
    ) -> bool {
        self.package.model_selections().contains(model)
    }

    fn observation_is_for_view(
        &self,
        observation: &fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
    ) -> bool {
        observation.is_for_bare_package(self.package)
    }
}

/// FR-533 "The call": evaluate `slot`, already selected from `package`'s
/// nodes, over `supply`.
///
/// # Errors
///
/// A [`CallFailure`]: a view-creation refusal as `Admission` with the
/// catalog pair `unknown_required_feature`/`unsupported-feature` before any
/// charge, a supply refusal as FR-390 states it, or a fault.
pub fn evaluate_selected_protocol_slot(
    package: &BarePackage<'_>,
    slot: &BareSlot,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    evaluate_selected_protocol_slot_with(package, slot, supply, meter, admit_slot_supply)
}

/// Internal model-engine entry for already generated binders. This is not a
/// public FR-390 supply port and never manufactures missing origin metadata.
pub(crate) fn evaluate_generated_package_protocol_slot(
    package: &BarePackage<'_>,
    descriptor: &ProtocolSlot,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    let descriptor = ProtocolSlotDescriptor::new(
        descriptor.node.clone(),
        descriptor.member.clone(),
        descriptor.index,
    );
    let selected = package
        .select_protocol_slot(&descriptor)
        .map_err(|failure| refusal(package, failure))?;
    evaluate_selected_protocol_slot_with(
        package,
        &selected,
        supply,
        meter,
        super::slot_supply::admit_generated_slot_supply,
    )
}

/// Retain the admitted generated slot's raw result and charge routing before
/// ordinary or diagnostic adapters discard native data. The caller supplies
/// its actual meter and explicit evaluation-session policy.
#[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[cfg(test)]
pub(crate) fn evaluate_generated_package_protocol_slot_native_frame(
    package: &BarePackage<'_>,
    descriptor: &ProtocolSlot,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
    session: SessionLimits,
) -> Result<ProtocolRun, CallFailure> {
    let descriptor = ProtocolSlotDescriptor::new(
        descriptor.node.clone(),
        descriptor.member.clone(),
        descriptor.index,
    );
    let selected = package
        .select_protocol_slot(&descriptor)
        .map_err(|failure| refusal(package, failure))?;
    evaluate_selected_protocol_slot_with_mode::<true>(
        package,
        &selected,
        supply,
        meter,
        Some(session),
        super::slot_supply::admit_generated_slot_supply,
    )
}

/// The same admitted generated-slot route, retaining its native result data.
#[implements("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
#[cfg(test)]
pub(crate) fn evaluate_generated_package_protocol_slot_diagnostic(
    package: &BarePackage<'_>,
    descriptor: &ProtocolSlot,
    supply: &ProtocolSupply<'_>,
    session: SessionLimits,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, CallFailure> {
    owner.with_invocation_meter(|meter| {
        let (result, _) = evaluate_generated_package_protocol_slot_native_frame(
            package, descriptor, supply, meter, session,
        )?;
        Ok(super::diagnostic::evaluation(result, meter))
    })
}

/// Evaluate an admitted refinement row using the selected model system's
/// type environment and the package's enum metadata.
#[implements("FR-940-AC-39")]
pub fn evaluate_bare_refinement_row_with_types(
    world: &BareWorld,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    expression: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    current: &ObjectEnvironment,
    bindings: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let reads = BTreeMap::new();
    Machine::with_world(
        World::BytesWithTypes { world, types },
        current,
        None,
        Some(&reads),
        meter,
        &[],
    )
    .run(
        ReaderNode::root(expression),
        expression.frame_slots(),
        bindings,
    )
}

#[implements("FR-1048-AC-3", "FR-1048-AC-4", "FR-1048-AC-5")]
#[implements("FR-533-AC-1")]
fn evaluate_selected_protocol_slot_with(
    package: &BarePackage<'_>,
    slot: &BareSlot,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
    admit: impl FnOnce(
        &dyn SlotHost,
        &[SourceView<'_>],
        usize,
        &ProtocolSupply<'_>,
    ) -> Result<AdmittedSupply, CallFailure>,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    let (result, charges) = evaluate_selected_protocol_slot_with_mode::<false>(
        package, slot, supply, meter, None, admit,
    )?;
    Ok(match result {
        Ok((evaluation, _, _)) => ProtocolSlotEvaluation::Evaluated(evaluation, charges),
        Err((binder, cause, location, _)) => ProtocolSlotEvaluation::Unavailable {
            binder,
            cause,
            location,
            charges,
        },
    })
}

type ProtocolRun = (Result<DiagnosticRun, UnavailableRead>, BinderCharges);

/// Move the request's global native roots into this prepared reader's local
/// binder positions. Only admitted structural keys establish correspondence.
/// ReferenceOrigins (including unavailable subtrees) and unavailable-slot
/// catalog markers are moved unchanged; neither is inspected as a value.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn reindex_package_protocol_frame(
    slot: &BareSlot,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    mut input: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>, DiagnosticFrameError> {
    use fsl_foundation::diagnostic::ProtocolFrame;

    let fail = |invariant| DiagnosticFrameError::Fault(InternalFault::new("FR-533", invariant));
    let Some(root) = projection.node_key(projection.root()) else {
        return Err(fail("native-frame-projection-has-admitted-root"));
    };
    if !native_frame_keys_equal(root, slot.root(), owner)? {
        return Err(fail("native-frame-projection-is-selected-slot"));
    }
    let mut output = ProtocolFrame {
        frame: Vec::new(),
        reference_origins: Vec::new(),
        unavailable: BTreeMap::new(),
        binder_slots: BTreeMap::new(),
    };
    native_frame_reserve(&mut output.frame, projection.frame_slots(), owner)?;
    output.frame.resize_with(projection.frame_slots(), || None);
    native_frame_reserve(
        &mut output.reference_origins,
        projection.frame_slots(),
        owner,
    )?;
    output
        .reference_origins
        .resize_with(projection.frame_slots(), ReferenceOrigins::default);
    for source in slot.sources() {
        // The prepared reader's local table has at most frame_slots entries.
        // Prepay every possible tree comparison against this borrowed key;
        // native comparison's indexed fallback is bounded by its own tokens.
        let comparison = native_frame_key_work(source.binder(), owner)?;
        native_frame_work(
            owner,
            comparison
                .checked_mul(projection.frame_slots().max(1))
                .ok_or(DiagnosticFrameError::SizeOverflow)?,
        )?;
        let Some(local) = projection.local_slot(source.binder()) else {
            return Err(fail("native-frame-selected-binder-has-local-slot"));
        };
        if local != source.index() || local >= output.frame.len() {
            return Err(fail("bare-slot-binder-is-the-selected-frame-slot"));
        }
        let mut selected = None;
        for (global, binder) in &input.binder_slots {
            native_frame_work(owner, 1)?;
            if native_frame_keys_equal(source.binder(), binder, owner)?
                && selected.replace(*global).is_some()
            {
                return Err(fail("native-frame-global-binder-is-unique"));
            }
        }
        let Some(global) = selected else {
            return Err(fail("native-frame-selected-binder-is-admitted"));
        };
        // Validate indices before moving any root; no numeric correspondence
        // between the global Program and selected SourceView is assumed.
        // Numeric tree operations inspect at most every remaining entry.
        // Pay their bounded comparisons before lookup/removal/insertion.
        let map_work = input
            .binder_slots
            .len()
            .checked_mul(2)
            .and_then(|n| n.checked_add(output.binder_slots.len()))
            .and_then(|n| n.checked_add(input.unavailable.len().checked_mul(2)?))
            .and_then(|n| n.checked_add(output.unavailable.len()))
            .ok_or(DiagnosticFrameError::SizeOverflow)?;
        native_frame_work(owner, map_work)?;
        let Some(value) = input.frame.get_mut(global) else {
            return Err(fail("native-frame-global-value-slot-exists"));
        };
        let Some(origins) = input.reference_origins.get_mut(global) else {
            return Err(fail("native-frame-global-origin-slot-exists"));
        };
        // The original key handle and marker handle are transferred. Only the
        // new tree entries are new storage; their payload is not cloned.
        owner.retain(256).map_err(DiagnosticFrameError::Budget)?;
        if input.unavailable.contains_key(&global) {
            owner.retain(256).map_err(DiagnosticFrameError::Budget)?;
        }
        let Some((_, binder)) = input.binder_slots.remove_entry(&global) else {
            return Err(fail("native-frame-selected-binder-remains-owned"));
        };
        output.frame[local] = value.take();
        output.reference_origins[local] = std::mem::take(origins);
        output.binder_slots.insert(local, binder);
        if let Some((_, marker)) = input.unavailable.remove_entry(&global) {
            output.unavailable.insert(local, marker);
        }
    }
    Ok(output)
}

#[implements("FR-226-AC-13")]
fn native_frame_reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<(), DiagnosticFrameError> {
    native_frame_work(owner, additional)?;
    let bytes = additional
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(DiagnosticFrameError::SizeOverflow)?;
    let requested = values
        .len()
        .checked_add(additional)
        .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
        .ok_or(DiagnosticFrameError::SizeOverflow)?;
    owner
        .retain(u64::try_from(bytes).map_err(|_| DiagnosticFrameError::SizeOverflow)?)
        .map_err(DiagnosticFrameError::Budget)?;
    values
        .try_reserve_exact(additional)
        .map_err(|_| DiagnosticFrameError::Allocation { requested })
}

#[implements("FR-226-AC-13")]
fn native_frame_work(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    amount: usize,
) -> Result<(), DiagnosticFrameError> {
    let amount = u64::try_from(amount).map_err(|_| DiagnosticFrameError::SizeOverflow)?;
    owner
        .charge(Charge::new(ChargePoint::GraphEdge).work(filament_exact::Integer::from(amount)))
        .map_err(DiagnosticFrameError::Budget)
}

#[implements("FR-226-AC-13")]
pub(crate) fn native_frame_keys_equal(
    left: &NodeKey,
    right: &NodeKey,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<bool, DiagnosticFrameError> {
    admit_native_frame_key_comparison(left, right, owner)?;
    Ok(left == right)
}

/// The SAME original comparison admission without executing an extra Eq.
/// The original owner can admit every possible tree comparison before get.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn admit_native_frame_key_comparison(
    left: &NodeKey,
    right: &NodeKey,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<(), DiagnosticFrameError> {
    let work = native_frame_key_work(left, owner)?
        .checked_add(native_frame_key_work(right, owner)?)
        .ok_or(DiagnosticFrameError::SizeOverflow)?;
    native_frame_work(owner, work)
}

#[implements("FR-226-AC-13")]
pub(crate) fn native_frame_key_work(
    key: &NodeKey,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<usize, DiagnosticFrameError> {
    let mut sink = NativeFrameKeyWork {
        owner,
        structure: 0,
        text: 0,
    };
    fsl_foundation::node_wire::project_node_key(key, &mut sink)?;
    sink.structure
        .checked_mul(
            sink.structure
                .checked_add(sink.text)
                .ok_or(DiagnosticFrameError::SizeOverflow)?,
        )
        .ok_or(DiagnosticFrameError::SizeOverflow)
}

struct NativeFrameKeyWork<'a> {
    owner: &'a fsl_foundation::budget::DiagnosticBudget,
    structure: usize,
    text: usize,
}

impl fsl_foundation::node_wire::NodeIdentitySink for NativeFrameKeyWork<'_> {
    type Error = DiagnosticFrameError;
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        native_frame_work(self.owner, 1)?;
        self.structure = self
            .structure
            .checked_add(2)
            .ok_or(Self::Error::SizeOverflow)?;
        Ok(())
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn name(&mut self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.text = self
            .text
            .checked_add(text.len())
            .ok_or(Self::Error::SizeOverflow)?;
        Ok(())
    }
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<filament_exact::NodePathIter<'a>>,
        path: filament_exact::NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        native_frame_reserve(stack, 1, self.owner)?;
        stack.push(path);
        Ok(())
    }
}
/// Run only already prepared native reader data. The caller owns the selected
/// projection, original world, admitted observation and Clock declaration table
/// for this same BarePackage. No descriptor, world or Clock table is rebuilt.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn run_prepared_package_protocol_frame(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    declarations: fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    admission: (
        &fsl_foundation::budget::DiagnosticBudget,
        Option<(
            &super::diagnostic::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        )>,
    ),
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (meter, session, identity) = invocation;
    let (owner, points) = admission;
    let (points, copies) = match points {
        Some((points, budget)) => (
            Some(points),
            Some(super::diagnostic::CopyAdmission::new(budget)),
        ),
        None => (None, None),
    };

    let stopped = std::cell::RefCell::new(None);
    let mut allocation = super::diagnostic::Allocation {
        owner,
        stopped: &stopped,
    };
    let denied = || super::diagnostic::allocation_stop(&stopped);
    let work = |units| super::diagnostic::work(owner, units);
    let storage = |bytes| super::diagnostic::storage(owner, bytes);
    let fsl_foundation::diagnostic::ProtocolFrame {
        frame,
        reference_origins,
        unavailable,
        binder_slots,
    } = frame;
    let no_reads = BTreeMap::new();
    let caller_capture = meter.take_charge_accounting().is_some();
    let machine = Machine::with_world(
        World::Bytes(world),
        environment,
        None,
        Some(&no_reads),
        meter,
        &[],
    )
    .with_clock_declarations(declarations)
    .with_reference_origins(reference_origins)
    .with_session_limits(session)
    .with_diagnostic_allocation(&mut allocation, &denied, &work, &storage, identity);
    let machine = match points {
        Some(points) => machine.with_diagnostic_points(points),
        None => machine,
    };
    let machine = match copies.as_ref() {
        Some(copies) => machine.with_diagnostic_copies(copies),
        None => machine,
    };
    let run = machine.run_protocol_frame_diagnostic(
        ReaderNode::root(projection),
        frame,
        unavailable,
        binder_slots,
    );
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    run
}
/// Same original state clause with mandatory prepared native points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_prepared_package_state_clause_frame_with_points_diagnostic<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    world: &BareWorld,
    declarations: &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    projected: &super::evaluate::reader_source::ProjectedClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    admission: (
        &fsl_foundation::budget::DiagnosticBudget,
        &super::diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    let (owner, points, copy_budget) = admission;
    points.clear_invocation();
    if !points.authenticates_package(world) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "package-points-belong-to-the-original-entry-world",
        )));
    }
    points.covers_package(projected.clause.projection(), owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_prepared_package_state_clause_frame_diagnostic_using(
        world,
        declarations,
        projected,
        observations,
        frame,
        invocation,
        (owner, Some((points, copy_budget))),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

#[implements("FR-226-AC-13", "FR-226-AC-16", "FR-380-AC-7")]
fn evaluate_prepared_package_state_clause_frame_diagnostic_using<
    O: std::borrow::Borrow<fsl_semantics::model::observation::Observation>,
>(
    world: &BareWorld,
    declarations: &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    projected: &super::evaluate::reader_source::ProjectedClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    invocation: (
        &mut Meter,
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    admission: (
        &fsl_foundation::budget::DiagnosticBudget,
        Option<(
            &super::diagnostic::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        )>,
    ),
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, InternalFault> {
    let (owner, points) = admission;
    let (points, copies) = match points {
        Some((points, budget)) => (
            Some(points),
            Some(super::diagnostic::CopyAdmission::new(budget)),
        ),
        None => (None, None),
    };

    use filament_checked::model::observation::Observation;
    let (meter, session, identity) = invocation;
    let clause = &projected.clause;
    let bounds = match population::projected(clause.projection(), observations)? {
        Preflight::Passed(bounds) => bounds,
        Preflight::Refused(refusal) => return Ok(population::diagnostic_refusal(refusal)),
    };
    let current = match clause.observation() {
        Observation::Current => observations.current.as_ref(),
        Observation::Pre => observations.pre.as_ref(),
        Observation::Post => observations.post.as_ref(),
    }
    .ok_or_else(|| {
        InternalFault::new("S6a", "clause-observations-missing-the-clause-observation")
    })?;
    let pre = observations
        .pre
        .as_ref()
        .map(|original| &original.borrow().environment);
    let slots = clause
        .projection()
        .frame_slots()
        .max(clause.parameters().len());
    if frame.frame.len() != slots || frame.reference_origins.len() != slots {
        return Err(InternalFault::new(
            "FR-940",
            "native-state-frame-has-its-prepared-local-slots",
        ));
    }
    // The same native declaration table has exactly three immutable Arc roots.
    if let Err(original) = owner.retain(24) {
        return Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
            cause: original.into(),
            location: None,
            locus: None,
        });
    }
    let declarations = declarations.clone();
    let fsl_foundation::diagnostic::ProtocolFrame {
        frame,
        reference_origins,
        unavailable,
        binder_slots,
    } = frame;
    let no_reads = BTreeMap::new();
    let stopped = std::cell::RefCell::new(None);
    let mut allocation = super::diagnostic::Allocation {
        owner,
        stopped: &stopped,
    };
    let denied = || super::diagnostic::allocation_stop(&stopped);
    let work = |units| super::diagnostic::work(owner, units);
    let storage = |bytes| super::diagnostic::storage(owner, bytes);
    let caller_capture = meter.take_charge_accounting().is_some();
    let machine = Machine::with_world(
        World::Bytes(world),
        &current.borrow().environment,
        pre,
        Some(&no_reads),
        meter,
        &[],
    )
    .with_clock_declarations(declarations)
    .with_checked_population_bounds(Some(bounds))
    .with_prepared_pre_reads(clause.projection());
    let run = match machine {
        Ok(machine) => {
            let machine = machine
                .with_reference_origins(reference_origins)
                .with_session_limits(session)
                .with_diagnostic_allocation(&mut allocation, &denied, &work, &storage, identity);
            let machine = match points {
                Some(points) => machine.with_diagnostic_points(points),
                None => machine,
            };
            let machine = match copies.as_ref() {
                Some(copies) => machine.with_diagnostic_copies(copies),
                None => machine,
            };
            machine.run_protocol_frame_diagnostic(
                ReaderNode::root(clause.projection()),
                frame,
                unavailable,
                binder_slots,
            )
        }
        Err(original) => Err(original),
    };
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    run
}

/// Evaluate trusted native roots against this package's actually prepared
/// selected slot, world and Clock declarations. External FR-390 supplied-value
/// admission remains a separate entry point. Values and origins are moved.
///
/// # Errors
/// Returns the original diagnostic allowance denial, exact native storage
/// refusal or invariant fault. No native preparation failure becomes false.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[expect(
    clippy::too_many_arguments,
    reason = "the native port borrows distinct admitted slot, world, clock and observation authorities"
)]
#[cfg(test)]
pub(crate) fn evaluate_generated_package_protocol_frame_diagnostic(
    package: &BarePackage<'_>,
    slot: &BareSlot,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    world: &BareWorld,
    declarations: &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    observation: &fsl_package_read::evaluation_view::AdmittedProtocolObservation<'_>,
    session: SessionLimits,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    // Each owner check borrows the original identity through one temporary
    // shallow Arc handle. The admitted observation already validated its own
    // exact model selection against this same BarePackage owner.
    owner.retain(8).map_err(DiagnosticFrameError::Budget)?;
    if !world.belongs_to(package) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "FR-533",
            "native-frame-world-is-owned-by-admitted-package",
        )));
    }
    owner.retain(8).map_err(DiagnosticFrameError::Budget)?;
    if !observation.is_for_bare_package(package) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "FR-533",
            "native-frame-observation-is-owned-by-admitted-package",
        )));
    }
    evaluate_owned_package_protocol_frame_diagnostic(
        (world, declarations),
        (slot, projection),
        frame,
        observation.environment(),
        (session, identity),
        owner,
    )
}

/// The model owner has authenticated the exact retained observation before
/// lending its environment here. This shares the public entry's reindexing,
/// native Machine and finalizer without admitting another observation.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[cfg(test)]
pub(crate) fn evaluate_owned_package_protocol_frame_diagnostic(
    prepared: (
        &BareWorld,
        &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    ),
    selected: (&BareSlot, &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection),
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    evaluate_owned_package_protocol_frame_diagnostic_using(
        prepared,
        selected,
        frame,
        environment,
        invocation,
        (owner, None),
    )
}

/// Same original owning frame with mandatory, authenticated prepared points.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_owned_package_protocol_frame_with_points_diagnostic(
    prepared: (
        &BareWorld,
        &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    ),
    selected: (&BareSlot, &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection),
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: (
        &super::diagnostic::PreparedDiagnosticPoints<'_>,
        &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
    ),
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    let (points, copy_budget) = points;
    points.clear_invocation();
    if !points.authenticates_package(prepared.0) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "package-points-belong-to-the-original-entry-world",
        )));
    }
    points.covers_package(selected.1, owner)?;
    points.before_invocation(owner)?;
    let result = evaluate_owned_package_protocol_frame_diagnostic_using(
        prepared,
        selected,
        frame,
        environment,
        invocation,
        (owner, Some((points, copy_budget))),
    );
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn evaluate_owned_package_protocol_frame_diagnostic_using(
    prepared: (
        &BareWorld,
        &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    ),
    selected: (&BareSlot, &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection),
    frame: fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    admission: (
        &fsl_foundation::budget::DiagnosticBudget,
        Option<(
            &super::diagnostic::PreparedDiagnosticPoints<'_>,
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        )>,
    ),
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    let (owner, points) = admission;
    let (world, declarations) = prepared;
    let (slot, projection) = selected;
    let (session, identity) = invocation;
    let frame = reindex_package_protocol_frame(slot, projection, frame, owner)?;
    // The table is original prepared authority: its Clone shares exactly the
    // three immutable Arc roots, without rebuilding declarations or origins.
    owner.retain(24).map_err(DiagnosticFrameError::Budget)?;
    let declarations = declarations.clone();
    owner.with_invocation_meter(|meter| {
        let result = run_prepared_package_protocol_frame(
            world,
            projection,
            frame,
            environment,
            declarations,
            (meter, session, identity),
            (owner, points),
        )
        .map_err(DiagnosticFrameError::Fault)?;
        Ok(result)
    })
}

#[implements("FR-533-AC-1", "FR-226-AC-16")]
fn evaluate_selected_protocol_slot_with_mode<const PRESERVE: bool>(
    package: &BarePackage<'_>,
    slot: &BareSlot,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
    session: Option<SessionLimits>,
    admit: impl FnOnce(
        &dyn SlotHost,
        &[SourceView<'_>],
        usize,
        &ProtocolSupply<'_>,
    ) -> Result<AdmittedSupply, CallFailure>,
) -> Result<ProtocolRun, CallFailure> {
    let projection = package
        .project_protocol_slot(slot)
        .map_err(|failure| refusal(package, failure))?;
    evaluate_protocol_projection_with_mode::<PRESERVE>(
        package,
        slot.sources(),
        &projection,
        supply,
        meter,
        session,
        admit,
    )
}

/// Evaluate a checker-selected premise through the same machine and generated
/// binder admission as package runtime expressions.
#[implements("FR-1048-AC-4")]
pub(crate) fn evaluate_generated_package_protocol_proof(
    package: &BarePackage<'_>,
    proof: &fsl_package_read::BareProtocolProof,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    let projection = package
        .project_protocol_proof(proof)
        .map_err(|failure| refusal(package, failure))?;
    evaluate_protocol_projection_with(
        package,
        proof.sources(),
        &projection,
        supply,
        meter,
        super::slot_supply::admit_generated_slot_supply,
    )
}

#[implements("FR-1048-AC-3", "FR-1048-AC-4", "FR-1048-AC-5")]
fn evaluate_protocol_projection_with(
    package: &BarePackage<'_>,
    binders: &[fsl_package_read::BareSource],
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
    admit: impl FnOnce(
        &dyn SlotHost,
        &[SourceView<'_>],
        usize,
        &ProtocolSupply<'_>,
    ) -> Result<AdmittedSupply, CallFailure>,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    let (result, charges) = evaluate_protocol_projection_with_mode::<false>(
        package, binders, projection, supply, meter, None, admit,
    )?;
    Ok(match result {
        Ok((evaluation, _, _)) => ProtocolSlotEvaluation::Evaluated(evaluation, charges),
        Err((binder, cause, location, _)) => ProtocolSlotEvaluation::Unavailable {
            binder,
            cause,
            location,
            charges,
        },
    })
}

#[implements("FR-1048-AC-3", "FR-1048-AC-4", "FR-1048-AC-5", "FR-533-AC-1")]
fn evaluate_protocol_projection_with_mode<const PRESERVE: bool>(
    package: &BarePackage<'_>,
    binders: &[fsl_package_read::BareSource],
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    supply: &ProtocolSupply<'_>,
    meter: &mut Meter,
    session: Option<SessionLimits>,
    admit: impl FnOnce(
        &dyn SlotHost,
        &[SourceView<'_>],
        usize,
        &ProtocolSupply<'_>,
    ) -> Result<AdmittedSupply, CallFailure>,
) -> Result<ProtocolRun, CallFailure> {
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    if binders
        .iter()
        .any(|source| projection.local_slot(source.binder()) != Some(source.index()))
    {
        return Err(CallFailure::Fault(InternalFault::new(
            "FR-533",
            "bare-slot-binder-is-the-selected-frame-slot",
        )));
    }
    let sources = binders
        .iter()
        .map(|source| SourceView {
            index: source.index(),
            value_type: source.value_type(),
            binder: source.binder(),
        })
        .collect::<Vec<_>>();
    let host = BareHost {
        package,
        world: &world,
        levels: binders
            .iter()
            .map(|source| (source.binder().to_owned(), source.level()))
            .collect(),
    };
    let AdmittedSupply {
        mut frame,
        reference_origins,
        unavailable,
        binder_slots,
    } = admit(&host, &sources, binders.len(), supply)?;
    let empty = ObjectEnvironment::default();
    let objects = supply
        .observation
        .and_then(|admission| admission.authority().ok())
        .map(|observation| observation.environment())
        .unwrap_or(&empty);
    let no_reads = BTreeMap::new();
    // The call owns the meter's interval capture while it runs (FR-520-AC-11).
    let caller_capture = meter.take_charge_accounting().is_some();
    meter.enable_charge_accounting();
    frame.resize(projection.frame_slots().max(frame.len()), None);
    let machine = Machine::with_world(
        World::Bytes(&world),
        objects,
        None,
        Some(&no_reads),
        meter,
        &[],
    )
    .with_clock_declarations(clock_declarations(package)?)
    .with_reference_origins(reference_origins);
    let machine = match session {
        Some(session) => machine.with_session_limits(session),
        None => machine,
    };
    let run = machine
        .run_protocol_frame_preserving::<PRESERVE>(
            ReaderNode::root(projection),
            frame,
            unavailable,
            binder_slots,
        )
        .map_err(CallFailure::Fault);
    if !caller_capture {
        meter.disable_charge_accounting();
    }
    run
}

/// A capability of the source route the bytes do not carry (FR-531
/// "Capability inventory"): refused at the `Package` locus, with no charge.
fn unmet(package: &BarePackage<'_>, reason: &'static str) -> CallFailure {
    let mut record = super::occurrence_record(
        "unknown_required_feature",
        "unsupported-feature",
        Vec::new(),
    );
    record
        .fields
        .insert("package", package.package().name().to_owned());
    record.fields.insert("reason", reason.to_owned());
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        filament_eval::CallAdmissionRecord {
            record,
            locus: CallAdmissionLocus::Package,
        },
    )))
}

/// The values of a clause term's local slots, in slot order (FR-337
/// "Captures at S3"): `over` and the trigger binder, which the source route
/// binds to the same object, and each capture the term reads. The slots are
/// the term's own binder positions, so every one is given.
fn clause_arguments(
    term: &BareClauseTerm,
    over: &Value,
    captures: &[Value],
) -> Result<Vec<Value>, CallFailure> {
    let mut arguments = vec![None; term.binders().len()];
    for (slot, binder) in term.binders() {
        let value = match binder {
            ClauseBinder::Over | ClauseBinder::Trigger => over.clone(),
            ClauseBinder::Capture(index) => captures.get(*index).cloned().ok_or_else(|| {
                CallFailure::Fault(InternalFault::new(
                    "FR-860",
                    "clause-term-capture-is-supplied",
                ))
            })?,
        };
        let entry = arguments.get_mut(*slot).ok_or_else(|| {
            CallFailure::Fault(InternalFault::new("FR-940", "clause-binder-slot-in-frame"))
        })?;
        *entry = Some(value);
    }
    arguments
        .into_iter()
        .map(|value| {
            value.ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("FR-940", "clause-binder-slot-is-bound"))
            })
        })
        .collect()
}

/// The operation table a package-route model-check input carries (FR-940;
/// the seam QSL-2404's input struct implements): the declared frame effect of
/// an operation by its declaring object type's effective identity and its
/// name. The source route reads the effect from its checked frame; the
/// package's frame node carries its grants in canonical order but not the
/// declared order a frame witness lists, so the package form reads the
/// declared effect from the input's operation table.
pub trait PackageOperations {
    /// The declared effect of `operation` declared by `declaring`; `None`
    /// when the type declares no such operation.
    fn declared_effect(
        &self,
        declaring: &filament_exact::EffectiveId,
        operation: &str,
    ) -> Option<&filament_checked::model::domain_package::OperationEffect>;
}

impl PackageOperations for filament_checked::model::operation::OperationTable {
    fn declared_effect(
        &self,
        declaring: &filament_exact::EffectiveId,
        operation: &str,
    ) -> Option<&filament_checked::model::domain_package::OperationEffect> {
        self.declared_by(declaring.clone())
            .iter()
            .find(|declared| declared.name() == operation)
            .map(filament_checked::model::operation::OperationDeclaration::effect)
    }
}

/// FR-940 package form of [`CheckedPackageEvaluation::evaluate_frame`]: check
/// `invocation` against the operation frame whose frame node key is `frame`,
/// the operation read from the package's anchor node and its declared effect
/// from `operations`. Returns the source form's value: the same verdict,
/// witness and (empty) location and losses, charging nothing.
///
/// # Errors
///
/// `InputRefusal::ObservationsMismatch` when `invocation` was admitted for
/// another frame, a selection refusal at its locus for a frame the package
/// does not bind, and a fault for an operation `operations` does not declare.
pub fn evaluate_frame(
    package: &BarePackage<'_>,
    operations: &impl PackageOperations,
    frame: &NodeKey,
    invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
) -> Result<FrameEvaluation, CallFailure> {
    if invocation.frame != *frame {
        return Err(InputRefusal::ObservationsMismatch.into());
    }
    let bound = package
        .frame_operation(frame)
        .map_err(|failure| refusal(package, failure))?;
    let effect = operations
        .declared_effect(&bound.declaring, &bound.operation)
        .ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "S6a",
                "checked-identity-not-resolved-by-package",
            ))
        })?;
    let (outcome, witness) = super::s6a::protocol_clause::frame_outcome(invocation, effect)
        .map_err(CallFailure::Fault)?;
    Ok(FrameEvaluation {
        evaluation: Evaluation {
            outcome: outcome.into(),
            location: None,
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        },
        witness,
    })
}

/// The state clause `name` names over `observations`, read from the node the
/// observations were admitted for. The package carries no state clause name
/// until FSpec FR-322 `claim_names` is admitted (QSL-2410): the node is the
/// one `observations` names, `name` locates its body, and a node that is no
/// state clause is `ObservationsMismatch`.
#[implements("FR-940-AC-78")]
fn state_clause(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> Result<fsl_package_read::BareStateClause, CallFailure> {
    let declared = name
        .as_unqualified()
        .ok_or_else(|| InputRefusal::UnknownClause(name.render_double_colon()))?;
    package
        .project_state_clause_with_types(&observations.clause, declared, types)
        .map_err(|failure| match failure {
            BareSelectionFailure::Slot(
                fsl_package_read::SlotSelectionFailure::MissingNode(_)
                | fsl_package_read::SlotSelectionFailure::MalformedNode(_),
            ) => InputRefusal::ObservationsMismatch.into(),
            other => refusal(package, other),
        })
}

/// FR-940 package form of [`CheckedPackageEvaluation::evaluate_clause`]: the
/// clause body read from its admitted node, bound over `observations` as the
/// source form binds it, and run through the shared evaluator with its
/// trail. A `pre(..)` read observes the pre snapshot. `result` is bound
/// exactly when the clause is a postcondition, takes it in slot 1 and the
/// admitted observations carry the invocation's result, which they carry
/// only for an operation that declares one (FR-104).
fn evaluate_state_clause(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    meter: &mut Meter,
) -> Result<ClauseEvaluation, CallFailure> {
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    evaluate_state_clause_with_types(package, name, observations, world.types(), meter)
}

#[implements("FR-940-AC-39")]
#[implements("FR-107-AC-23")]
pub(crate) fn evaluate_state_clause_with_types(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
) -> Result<ClauseEvaluation, CallFailure> {
    evaluate_state_clause_observed(package, name, observations, types, meter, None)
}

#[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
#[implements("FR-1040-AC-13", "FR-262-AC-14")]
fn evaluate_state_clause_observed(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
    limits: Option<super::ConsequentObservationLimits>,
) -> Result<ClauseEvaluation, CallFailure> {
    evaluate_state_clause_observed_using_allocation(
        package,
        name,
        observations,
        types,
        meter,
        limits,
        &mut fsl_foundation::native_allocation::NoQuotaReservation,
    )
}

/// Original strict-package projection, admission and raw result adapter
/// under the explicitly lent ordinary native allocation capability.
#[implements("FR-1040-AC-13", "FR-262-AC-14", "FR-107-AC-23")]
pub(super) fn evaluate_state_clause_observed_using_allocation(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
    limits: Option<super::ConsequentObservationLimits>,
    allocation: &mut dyn filament_exact::Reservation,
) -> Result<ClauseEvaluation, CallFailure> {
    let clause = state_clause(package, name, observations, types)?;
    run_state_clause(package, &clause, observations, types, meter, limits, allocation)
}

#[implements("FR-1040-AC-13", "FR-262-AC-14", "FR-107-AC-23", "FR-380-AC-7")]
fn run_state_clause(
    package: &BarePackage<'_>,
    clause: &fsl_package_read::BareStateClause,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    meter: &mut Meter,
    limits: Option<super::ConsequentObservationLimits>,
    allocation: &mut dyn filament_exact::Reservation,
) -> Result<ClauseEvaluation, CallFailure> {
    use filament_checked::model::observation::Observation;
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let names: Vec<String> = clause
        .parameters()
        .iter()
        .map(|(parameter, _)| parameter.clone())
        .collect();
    if clause
        .parameters()
        .iter()
        .enumerate()
        .any(|(position, (_, slot))| position != *slot)
    {
        return Err(CallFailure::Fault(InternalFault::new(
            "FR-940",
            "state-clause-parameters-take-their-slots-in-order",
        )));
    }
    let binds_result = clause.observation() == Observation::Post
        && names.len() > 1
        && observations.result.is_some();
    let super::ClauseBinding {
        current,
        pre,
        bindings,
        reference_origins,
        mut trail,
        receiver_path,
    } = super::bind_clause(clause.observation(), &names, binds_result, observations)?;
    trail.consequents = limits.map(super::ConsequentObservation::new);
    let bounds = match population::projected(clause.projection(), observations)
        .map_err(CallFailure::Fault)?
    {
        Preflight::Passed(bounds) => bounds,
        Preflight::Refused(refusal) => {
            return Ok(population::clause_refusal(refusal, trail, receiver_path))
        }
    };
    let reads: BTreeMap<filament_semantic_value::location::ExpressionLocation, Observation> =
        clause
            .projection()
            .pre_read_locations()
            .into_iter()
            .map(|location| (location, Observation::Pre))
            .collect();
    let (evaluation, trail) = Machine::with_world(
        World::BytesWithTypes {
            world: &world,
            types,
        },
        current,
        pre,
        Some(&reads),
        meter,
        &[],
    )
    .with_clock_declarations(clock_declarations(package)?)
    .with_checked_population_bounds(Some(bounds))
    .with_ordinary_allocation(allocation)
    .with_reference_origins(reference_origins)
    .with_trail(trail)
    .run_traced(
        ReaderNode::root(clause.projection()),
        clause.projection().frame_slots(),
        bindings,
    )
    .map_err(CallFailure::Fault)?;
    Ok(ClauseEvaluation::new(evaluation, trail, receiver_path))
}

/// FR-940: the state-graph predicate of `role` of the claim at `claim` on
/// the package route, read from its admitted node and run through the shared
/// evaluator at the state whose objects are `current`, with the `over`
/// parameter at slot 0 bound to `over` and `further` after it. A claim
/// instance whose key holds no object (`absent`) reads the parameter as
/// `absent-key` undefined, `key` standing for the reference where it is a
/// `lookup`'s operand.
///
/// # Errors
///
/// An internal fault when the claim or its predicate does not read, which
/// the package form of the claim has already established.
#[expect(
    clippy::too_many_arguments,
    reason = "these are distinct evaluator inputs; a wrapper would duplicate the shared interface"
)]
#[implements("FR-940-AC-39")]
pub(crate) fn evaluate_state_graph_predicate(
    package: &BarePackage<'_>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    role: filament_checked::model::state_graph::PredicateRole,
    objects: &ObjectEnvironment,
    over: StateGraphOver,
    further: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let fault = |cause: &'static str| InternalFault::new("FR-940", cause);
    let predicate = package
        .project_state_graph_predicate(claim, role)
        .map_err(|_| fault("state-graph-predicate-projects"))?;
    evaluate_projected_state_predicate(package, types, &predicate, objects, over, further, meter)
}

#[implements("FR-940-AC-39")]

pub(crate) fn evaluate_probability_predicate(
    package: &BarePackage<'_>,
    input: crate::simulation::model::ProbabilityPredicateInput<'_>,
) -> Result<Evaluation, InternalFault> {
    let crate::simulation::model::ProbabilityPredicateInput {
        types,
        claim,
        predicate,
        objects,
        over,
        further,
        meter,
    } = input;
    let predicate = package
        .project_probability_predicate_node(claim, predicate)
        .map_err(|_| InternalFault::new("FR-940", "probability-predicate-projects"))?;
    let over = over.map_or(StateGraphOver::None, StateGraphOver::Bound);
    evaluate_projected_state_predicate(package, types, &predicate, objects, over, further, meter)
}

fn evaluate_projected_state_predicate(
    package: &BarePackage<'_>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    predicate: &fsl_package_read::bare_state_graph::BareStatePredicate,
    objects: &ObjectEnvironment,
    over: StateGraphOver,
    mut further: Vec<Value>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let fault = |cause: &'static str| InternalFault::new("FR-940", cause);
    let world = package
        .world()
        .map_err(|_| fault("state-graph-predicate-world"))?;
    if predicate
        .parameters()
        .iter()
        .enumerate()
        .any(|(position, (_, slot))| position != *slot)
    {
        return Err(fault("state-graph-parameters-take-their-slots-in-order"));
    }
    // The source route evaluates a state-graph predicate as a state-clause
    // body (`Machine::with_pre`, no observations of its own), so its field
    // reads carry FR-107's model-read charge; the same family here.
    let reads = std::collections::BTreeMap::new();
    let mut machine = Machine::with_world(
        World::BytesWithTypes {
            world: &world,
            types,
        },
        objects,
        None,
        Some(&reads),
        meter,
        &[],
    );
    let mut bindings = Vec::new();
    match over {
        StateGraphOver::None => {}
        StateGraphOver::Bound(reference) => bindings.push(Value::Reference(reference)),
        StateGraphOver::Absent { key, binding } => {
            machine = machine.with_absent_parameter(0, binding);
            bindings.push(Value::Reference(key));
        }
    }
    bindings.append(&mut further);
    machine.run(
        ReaderNode::root(predicate.projection()),
        predicate.projection().frame_slots(),
        bindings,
    )
}

/// How a state-graph predicate's `over` parameter is bound.
pub(crate) enum StateGraphOver {
    /// The claim has no `over` parameter.
    None,
    /// The instance's object.
    Bound(filament_exact::ObjectReference),
    /// The instance's key holds no object: the reference of the parameter's
    /// type under the key, and the population's name for the undefined value.
    Absent {
        key: filament_exact::ObjectReference,
        binding: String,
    },
}

/// FR-940 package form of [`super::source_post_targets`]: the targets of
/// the postcondition `name` read from its admitted node, bound over
/// `observations` as [`evaluate_state_clause`] binds it, each `e` evaluated
/// with a meter from `meter`.
///
/// # Errors
///
/// As [`evaluate_state_clause`].
///
pub(crate) fn post_targets(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    meter: &mut super::MeterFactory<'_>,
) -> Result<super::post_targets::PostTargets, CallFailure> {
    use filament_checked::model::observation::Observation;
    let world = package
        .world()
        .map_err(|failure| refusal(package, failure))?;
    let clause = state_clause(package, name, observations, world.types())?;
    let names: Vec<String> = clause
        .parameters()
        .iter()
        .map(|(parameter, _)| parameter.clone())
        .collect();
    let binds_result = clause.observation() == Observation::Post
        && names.len() > 1
        && observations.result.is_some();
    let binding = super::bind_clause(clause.observation(), &names, binds_result, observations)?;
    let reads: BTreeMap<filament_semantic_value::location::ExpressionLocation, Observation> =
        clause
            .projection()
            .pre_read_locations()
            .into_iter()
            .map(|location| (location, Observation::Pre))
            .collect();
    let mut frame: Vec<Option<Value>> = binding.bindings.into_iter().map(Some).collect();
    frame.resize(clause.projection().frame_slots().max(frame.len()), None);
    super::post_targets::targets(
        ReaderNode::root(clause.projection()),
        binds_result,
        |node| {
            let mut outcome = None;
            meter(&mut |meter: &mut Meter| {
                outcome = Some(
                    Machine::with_world(
                        World::Bytes(&world),
                        binding.current,
                        binding.pre,
                        Some(&reads),
                        meter,
                        &[],
                    )
                    .run_frame(node, frame.clone())
                    .map(|evaluation| evaluation.outcome)
                    .map_err(CallFailure::Fault),
                );
            });
            outcome.expect("the meter lease runs its evaluation")
        },
    )
}

/// A reward a package's `reward` node carries, projected once: the clause
/// function its expression names, and the type of the value it computes
/// (FR-187, ADR-024 PM-5).
pub struct ProjectedReward {
    projection: fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    slots: usize,
    value_type: filament_exact::ValueType,
}

impl ProjectedReward {
    /// The projection of `reward`'s clause function over `package`.
    ///
    /// # Errors
    ///
    /// The [`BareSelectionFailure`] of the first function, type or equality
    /// the projection cannot read, or of a node that is no function.
    pub fn of(
        package: &BarePackage<'_>,
        reward: &filament_checked::model::probabilistic::CheckedReadReward,
    ) -> Result<Self, BareSelectionFailure> {
        let projection = package.project_clause_function(reward.function())?;
        let selected = projection.selected_function().ok_or_else(|| {
            fsl_package_read::SlotSelectionFailure::MalformedNode(reward.function().clone())
        })?;
        let (slots, value_type) = (selected.slots, selected.result_type.clone());
        Ok(Self {
            projection,
            slots,
            value_type,
        })
    }

    /// The type of the value the reward computes.
    pub fn value_type(&self) -> &filament_exact::ValueType {
        &self.value_type
    }

    /// The reward evaluated on `arguments`, one value per parameter of its
    /// operation in declared order, over the package's `world`. A reward
    /// reads its operation's parameters alone, so the object environment is
    /// empty.
    ///
    /// # Errors
    ///
    /// An internal fault, as the evaluator reports it.
    pub fn evaluate(
        &self,
        world: &BareWorld,
        arguments: Vec<Value>,
        meter: &mut Meter,
    ) -> Result<Evaluation, InternalFault> {
        let objects = ObjectEnvironment::default();
        Machine::from_bare_package(world, &objects, meter).run(
            ReaderNode::root(&self.projection),
            self.slots,
            arguments,
        )
    }
}

impl super::clause_set::ClauseHost for BarePackage<'_> {
    #[implements("FR-940-AC-78")]
    fn clause_observation(
        &self,
        name: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> Result<filament_checked::model::observation::Observation, CallFailure> {
        Ok(state_clause(self, name, observations, types)?.observation())
    }

    #[implements("FR-940-AC-78")]
    fn clause(
        &self,
        name: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        evaluate_state_clause_with_types(self, name, observations, types, meter)
    }
}
const SOURCE_DECLARATION: &str = "needs-source-declaration";
const SOURCE_CHECKED_FORM: &str = "needs-source-checked-form";
const OPERATION_TABLE: &str = "needs-operation-table";

impl CheckedPackageEvaluation for BarePackage<'_> {
    #[implements("FR-531-AC-76")]
    fn evaluate_aggregate_component(
        &self,
        clause: &NodeKey,
        slot: &filament_contract_model::CheckedUseLocationSlot,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        context: Option<(
            &filament_semantic_value::provenance::OccurrenceKey,
            &mut filament_contract_model::NativeJoinBudget,
        )>,
    ) -> Result<Option<Evaluation>, super::TemporalUseFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = match context {
            Some((claim, budget)) => {
                if claim.node() != clause {
                    return Err(CallFailure::Fault(InternalFault::new(
                        "FR-940",
                        "consuming-claim-matches-clause",
                    ))
                    .into());
                }
                self.project_aggregate_component_for_use(claim, slot, budget)
                    .map_err(|failure| match failure {
                        fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                            super::TemporalUseFailure::Call(refusal(self, failure))
                        }
                        fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                            super::TemporalUseFailure::Use(failure)
                        }
                    })?
            }
            None => self
                .project_aggregate_component(clause, slot)
                .map_err(|failure| refusal(self, failure))?,
        };
        let Some(term) = term else {
            return Ok(None);
        };
        let arguments = clause_arguments(&term, &over, captures)?;
        let reads = std::collections::BTreeMap::new();
        Machine::with_world(
            World::Bytes(&world),
            objects,
            None,
            Some(&reads),
            meter,
            &[],
        )
        .run(
            ReaderNode::root(term.projection()),
            term.projection().frame_slots(),
            arguments,
        )
        .map(Some)
        .map_err(|fault| super::TemporalUseFailure::Call(CallFailure::Fault(fault)))
    }
    fn call(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let cancel = meter.cancel().cloned().unwrap_or_default();
        let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel)
            .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
        self.call_supplied(function, arguments, objects, meter, &mut run)
    }

    fn call_observing_applications(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        options: ApplicationObservationOptions,
    ) -> ApplicationObservation {
        let displaced_capture = meter.disable_charge_capture();
        let mut capture = super::OperationCapture::new(options);
        capture.start(meter);
        let mut observed = Vec::new();
        let mut unavailable_imported_call = false;
        let mut function_evaluations = 0;
        let mut function_case_limit_reached = false;
        let evaluation = (|| {
            let projection = function_projection(self, function)?;
            let selected = projection.selected_function().ok_or_else(|| {
                CallFailure::Fault(InternalFault::new(
                    "FR-945",
                    "bare-call-has-selected-function",
                ))
            })?;
            let parameters = selected
                .parameters
                .iter()
                .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
                .collect::<Vec<_>>();
            let body_location = selected
                .body_location
                .or_else(|| projection.location(selected.body));
            let world = self.world().map_err(|failure| refusal(self, failure))?;
            let cancel = meter.cancel().cloned().unwrap_or_default();
            let mut run = SuppliedRun::new(SuppliedLimits::default(), cancel)
                .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
            super::admit_arguments(&parameters, &arguments, objects, world.types(), &mut run)?;
            if let Err(incomplete) = meter.charge(Charge::new(ChargePoint::FunctionCall)) {
                return Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)),
                    location: body_location.cloned(),
                    losses: Vec::new(),
                    frame_depth: 0,
                    peak_live_occurrences: 0,
                });
            }
            capture.drain(meter, body_location);
            if options.function_case_limit == 0 {
                function_case_limit_reached = true;
                return Ok(Evaluation {
                    outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(
                        filament_exact::Incomplete {
                            limit_kind: filament_exact::LimitKind::WorkUnits,
                            limit: 0,
                            consumed: 0,
                            next_charge: filament_exact::Integer::from(1_u64),
                            charge_point: ChargePoint::FunctionCall,
                        },
                    )),
                    location: body_location.cloned(),
                    losses: Vec::new(),
                    frame_depth: 0,
                    peak_live_occurrences: 0,
                });
            }
            function_evaluations = 1;
            Machine::observing_bare_package(
                &world,
                objects,
                meter,
                super::ApplicationObserver {
                    observed: &mut observed,
                    unavailable_imported_call: &mut unavailable_imported_call,
                    function_case_limit: options.function_case_limit,
                    function_evaluations: &mut function_evaluations,
                    function_case_limit_reached: &mut function_case_limit_reached,
                    capture: &mut capture,
                },
            )
            .run(ReaderNode::root(&projection), selected.slots, arguments)
            .map_err(CallFailure::Fault)
        })();
        let ledger = capture.finish(meter);
        ApplicationObservation {
            evaluation,
            observed,
            unavailable_imported_call,
            function_evaluations,
            function_case_limit_reached,
            meter_totals: super::ChargeAmounts::from_meter(meter),
            ledger,
            displaced_capture,
        }
    }

    fn call_supplied(
        &self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        run: &mut SuppliedRun,
    ) -> Result<Evaluation, CallFailure> {
        let projection = function_projection(self, function)?;
        let selected = projection.selected_function().ok_or_else(|| {
            CallFailure::Fault(InternalFault::new(
                "FR-945",
                "bare-call-has-selected-function",
            ))
        })?;
        let parameters = selected
            .parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
            .collect::<Vec<_>>();
        let body_location = selected
            .body_location
            .or_else(|| projection.location(selected.body));
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        super::admit_arguments(&parameters, &arguments, objects, world.types(), run)?;
        if let Err(incomplete) = meter.charge(Charge::new(ChargePoint::FunctionCall)) {
            return Ok(Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)),
                location: body_location.cloned(),
                losses: Vec::new(),
                frame_depth: 0,
                peak_live_occurrences: 0,
            });
        }
        Machine::from_bare_package(&world, objects, meter)
            .run(ReaderNode::root(&projection), selected.slots, arguments)
            .map_err(CallFailure::Fault)
    }

    fn evaluate(
        &self,
        _expression: &ExpressionRecord,
        _arguments: Vec<Value>,
        _objects: &ObjectEnvironment,
        _meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        Err(unmet(self, SOURCE_CHECKED_FORM))
    }

    fn evaluate_with_session_limits(
        &self,
        _expression: &ExpressionRecord,
        _arguments: Vec<Value>,
        _objects: &ObjectEnvironment,
        _session: filament_eval::SessionLimits,
        _meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        Err(unmet(self, SOURCE_CHECKED_FORM))
    }

    fn evaluate_protocol_slot(
        &self,
        slot: &ProtocolSlot,
        supply: &ProtocolSupply<'_>,
        meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        let descriptor =
            ProtocolSlotDescriptor::new(slot.node.clone(), slot.member.clone(), slot.index);
        let selected = self
            .select_protocol_slot(&descriptor)
            .map_err(|failure| refusal(self, failure))?;
        evaluate_selected_protocol_slot(self, &selected, supply, meter)
    }

    fn evaluate_selected_protocol_slot(
        &self,
        _view: &fsl_package_read::evaluation_view::AdmittedEvaluationView<'_>,
        selected: &fsl_package_read::evaluation_view::SelectedProtocolTerm<'_, '_>,
        _supply: &ProtocolSupply<'_>,
        _meter: &mut Meter,
    ) -> Result<ProtocolSlotEvaluation, CallFailure> {
        // A view and a selection of the source side belong to a source
        // package, never to this one (use `evaluate_selected_protocol_slot`
        // of this module for a slot selected from the bytes).
        Err(resolve::refused(
            "invalid_model_binding",
            "wrong-model-selection",
            CallAdmissionLocus::Node(selected.root().node().clone()),
        ))
    }

    fn evaluate_holds(
        &self,
        atom: &super::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds(&atom.clause, atom.position)
            .map_err(|failure| refusal(self, failure))?;
        let arguments = clause_arguments(&term, &over, captures)?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(CallFailure::Fault)
    }

    fn evaluate_package_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_capture(clause, index)
            .map_err(|failure| refusal(self, failure))?;
        let arguments = clause_arguments(&term, &over, captures)?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(CallFailure::Fault)
    }

    #[allow(clippy::too_many_arguments)] // each value is an explicit evaluation input
    #[implements("FR-337-AC-11", "FR-125-AC-18")]
    fn evaluate_model_holds(
        &self,
        atom: &super::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds(&atom.clause, atom.position)
            .map_err(|failure| refusal(self, failure))?;
        evaluate_model_term(
            &world,
            &term,
            &over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
        )
    }

    fn evaluate_holds_traced(
        &self,
        atom: &super::HoldsAtom,
        binders: super::HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: super::ObservationIdentity,
        meter: &mut Meter,
    ) -> Result<ClauseEvaluation, CallFailure> {
        let super::HoldsBinders { over, captures } = binders;
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds(&atom.clause, atom.position)
            .map_err(|failure| refusal(self, failure))?;
        let arguments = clause_arguments(&term, &Value::Reference(over.clone()), captures)?;
        // `over` is the condition's receiver: a value read from it is rooted
        // at its declared object identity (FR-107 "The receiver path"), at
        // whichever local slot the projection gave it.
        let subject = super::s6a::separation::ValuePathSubject::Object(over.clone());
        let mut trail = super::s6a::separation::Trail::new(observation.clone(), None);
        trail.receiver = Some(over.clone());
        trail.bindings = term.binders().iter().fold(
            vec![None; arguments.len()],
            |mut bindings, (slot, binder)| {
                if *binder == ClauseBinder::Over {
                    if let Some(entry) = bindings.get_mut(*slot) {
                        *entry = Some(subject.clone());
                    }
                }
                bindings
            },
        );
        let (evaluation, trail) = Machine::from_bare_package(&world, objects, meter)
            .with_trail(trail)
            .run_traced(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(CallFailure::Fault)?;
        Ok(ClauseEvaluation::new(
            evaluation,
            trail,
            Some(super::RuntimeValuePath {
                observation,
                subject,
                steps: Vec::new(),
            }),
        ))
    }

    fn evaluate_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_guard(clause)
            .map_err(|failure| refusal(self, failure))?
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        let arguments = clause_arguments(&term, &over, &[])?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(CallFailure::Fault)
    }

    #[implements("FR-337-AC-11", "FR-125-AC-18")]
    fn evaluate_model_guard(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_guard(clause)
            .map_err(|failure| refusal(self, failure))?
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        evaluate_model_term(
            &world,
            &term,
            &over,
            absent_population,
            &[],
            objects,
            reference_bindings,
            meter,
        )
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_for_use(
        &self,
        atom: &super::HoldsAtom,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Evaluation, super::TemporalUseFailure> {
        if &atom.clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds_for_use(claim, atom.position, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?;
        let arguments = clause_arguments(&term, &over, captures)?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(|fault| super::TemporalUseFailure::Call(CallFailure::Fault(fault)))
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_package_capture_for_use(
        &self,
        clause: &NodeKey,
        index: usize,
        over: Value,
        captures: &[Value],
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Evaluation, super::TemporalUseFailure> {
        if clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_capture_for_use(claim, index, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?;
        let arguments = clause_arguments(&term, &over, captures)?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(|fault| super::TemporalUseFailure::Call(CallFailure::Fault(fault)))
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FR-337-AC-11", "FR-125-AC-18")]
    fn evaluate_model_holds_for_use(
        &self,
        atom: &super::HoldsAtom,
        over: Value,
        absent_population: Option<&PopulationKey>,
        captures: &[Value],
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Evaluation, super::TemporalUseFailure> {
        if &atom.clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds_for_use(claim, atom.position, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?;
        evaluate_model_term(
            &world,
            &term,
            &over,
            absent_population,
            captures,
            objects,
            reference_bindings,
            meter,
        )
        .map_err(super::TemporalUseFailure::Call)
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_holds_traced_for_use(
        &self,
        atom: &super::HoldsAtom,
        binders: super::HoldsBinders<'_>,
        objects: &ObjectEnvironment,
        observation: super::ObservationIdentity,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<ClauseEvaluation, super::TemporalUseFailure> {
        if &atom.clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let super::HoldsBinders { over, captures } = binders;
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_holds_for_use(claim, atom.position, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?;
        let arguments = clause_arguments(&term, &Value::Reference(over.clone()), captures)?;
        // `over` is the condition's receiver: a value read from it is rooted
        // at its declared object identity (FR-107 "The receiver path"), at
        // whichever local slot the projection gave it.
        let subject = super::s6a::separation::ValuePathSubject::Object(over.clone());
        let mut trail = super::s6a::separation::Trail::new(observation.clone(), None);
        trail.receiver = Some(over.clone());
        trail.bindings = term.binders().iter().fold(
            vec![None; arguments.len()],
            |mut bindings, (slot, binder)| {
                if *binder == ClauseBinder::Over {
                    if let Some(entry) = bindings.get_mut(*slot) {
                        *entry = Some(subject.clone());
                    }
                }
                bindings
            },
        );
        let (evaluation, trail) = Machine::from_bare_package(&world, objects, meter)
            .with_trail(trail)
            .run_traced(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(|fault| super::TemporalUseFailure::Call(CallFailure::Fault(fault)))?;
        Ok(ClauseEvaluation::new(
            evaluation,
            trail,
            Some(super::RuntimeValuePath {
                observation,
                subject,
                steps: Vec::new(),
            }),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    fn evaluate_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        objects: &ObjectEnvironment,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Evaluation, super::TemporalUseFailure> {
        if clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_guard_for_use(claim, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        let arguments = clause_arguments(&term, &over, &[])?;
        Machine::from_bare_package(&world, objects, meter)
            .run(
                ReaderNode::root(term.projection()),
                term.projection().frame_slots(),
                arguments,
            )
            .map_err(|fault| super::TemporalUseFailure::Call(CallFailure::Fault(fault)))
    }

    #[allow(clippy::too_many_arguments)]
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FR-337-AC-11", "FR-125-AC-18")]
    fn evaluate_model_guard_for_use(
        &self,
        clause: &NodeKey,
        over: Value,
        absent_population: Option<&PopulationKey>,
        objects: &ObjectEnvironment,
        reference_bindings: &crate::simulation::model::ReferenceBindings,
        meter: &mut Meter,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        native_budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Evaluation, super::TemporalUseFailure> {
        if clause != claim.node() {
            return Err(CallFailure::Fault(InternalFault::new(
                "FR-940",
                "consuming-claim-matches-clause",
            ))
            .into());
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        let term = self
            .project_guard_for_use(claim, native_budget)
            .map_err(|failure| match failure {
                fsl_package_read::BareUseProjectionRefusal::Selection(failure) => {
                    super::TemporalUseFailure::Call(refusal(self, failure))
                }
                fsl_package_read::BareUseProjectionRefusal::Use(failure) => {
                    super::TemporalUseFailure::Use(failure)
                }
            })?
            .ok_or_else(|| {
                CallFailure::Fault(InternalFault::new("S6a", "guard-resolved-by-clause"))
            })?;
        evaluate_model_term(
            &world,
            &term,
            &over,
            absent_population,
            &[],
            objects,
            reference_bindings,
            meter,
        )
        .map_err(super::TemporalUseFailure::Call)
    }

    fn evaluate_hyper_holds(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        atom: filament_checked::model::temporal::FormulaNodeId,
        slots: Vec<crate::hyper::HyperSlot>,
        components: &[&ObjectEnvironment],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_hyper_holds(self, clause, atom, slots, components, meter)
    }

    #[implements("FR-940-AC-16")]
    fn evaluate_step_predicate(
        &self,
        clause: &filament_checked::model::hyper::CheckedHyperClause,
        part: crate::hyper::MatchPart,
        conjunct: usize,
        labels: &[crate::hyper::StepLabel<'_>],
        meter: &mut Meter,
    ) -> Result<Evaluation, CallFailure> {
        evaluate_package_step_predicate(self, clause, part, conjunct, labels, meter)
    }

    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    fn evaluate_clause_with_observation(
        &self,
        clause: &QualifiedName,
        observations: &fsl_semantics::model::observation::AdmittedObservations,
        meter: &mut Meter,
        limits: Option<super::ConsequentObservationLimits>,
    ) -> Result<ClauseEvaluation, CallFailure> {
        if limits.is_none() {
            return evaluate_state_clause(self, clause, observations, meter);
        }
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        evaluate_state_clause_observed(self, clause, observations, world.types(), meter, limits)
    }

    fn evaluate_clause_set(
        &self,
        clauses: &[(
            QualifiedName,
            &fsl_semantics::model::observation::AdmittedObservations,
        )],
        limits: filament_exact::ScalarLimits,
    ) -> Result<ClauseSetEvaluation, CallFailure> {
        let world = self.world().map_err(|failure| refusal(self, failure))?;
        super::clause_set::evaluate(self, clauses, limits, world.types())
    }

    // The three value-invariant entries below carry no native ledger or
    // Cancel. A package reads its invariant table only under the caller's own
    // ledger and handle, through `evaluate_bare_value_invariant_selection`, so
    // these refuse rather than invent an allowance.
    fn evaluate_value_invariants(
        &self,
        _observations: &fsl_semantics::model::observation::AdmittedObservations,
        _meter: &mut Meter,
        _owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, super::ValueInvariantEvaluationFailure> {
        Err(unmet(self, UNFUNDED_INVARIANTS).into())
    }

    fn evaluate_current_value_invariants(
        &self,
        _current: &fsl_semantics::model::observation::Observation,
        _meter: &mut Meter,
        _owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, super::ValueInvariantEvaluationFailure> {
        Err(unmet(self, UNFUNDED_INVARIANTS).into())
    }

    fn evaluate_value_invariant_selection(
        &self,
        _observations: &fsl_semantics::model::observation::ValueInvariantObservations,
        _meter: &mut Meter,
        _owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<ValueInvariantEvaluation, super::ValueInvariantEvaluationFailure> {
        Err(unmet(self, UNFUNDED_INVARIANTS).into())
    }

    fn check_separation(
        &self,
        _clause: &QualifiedName,
        _observations: &fsl_semantics::model::observation::AdmittedObservations,
        _claim: super::WitnessClaim<'_>,
        _meter: &mut Meter,
    ) -> Result<Separation, CallFailure> {
        Err(unmet(self, SOURCE_DECLARATION))
    }

    fn evaluate_frame(
        &self,
        _frame: NodeKey,
        _invocation: &fsl_semantics::model::observation::AdmittedInvocation<'_>,
        _meter: &mut Meter,
    ) -> Result<FrameEvaluation, CallFailure> {
        // The frame's declared effect is the model-check input's operation
        // table, which this call does not take: the package form is
        // [`evaluate_frame`] over that table.
        Err(unmet(self, OPERATION_TABLE))
    }

    fn evaluate_collection_write(
        &self,
        _clause: &QualifiedName,
        _observations: &fsl_semantics::model::observation::AdmittedObservations,
        _field: &str,
        _written: &filament_checked::model::timed::CheckedClockWritten,
        _meter: &mut Meter,
    ) -> Result<Option<super::collection_write::WrittenCollection>, CallFailure> {
        Err(unmet(self, SOURCE_DECLARATION))
    }
}

/// FR-411, FR-940: the `terminal when` condition `predicate` on the package
/// route, read from its admitted node and run through the shared evaluator at
/// the state whose objects are `objects`, with `self` bound to `self_object`
/// when the condition reads it. Like an invariant's, the condition reads no
/// `pre(..)`, so every model read observes `objects`.
///
/// # Errors
///
/// An internal fault when the package's world does not read.
pub(crate) fn evaluate_terminal_predicate(
    package: &BarePackage<'_>,
    predicate: &fsl_package_read::BareTerminalPredicate,
    objects: &ObjectEnvironment,
    self_object: Option<filament_exact::ObjectReference>,
    meter: &mut Meter,
) -> Result<Evaluation, InternalFault> {
    let world = package
        .world()
        .map_err(|_| InternalFault::new("FR-940", "terminal-predicate-world"))?;
    let bindings = if predicate.reads_self() {
        vec![Value::Reference(self_object.ok_or_else(|| {
            InternalFault::new("FR-124", "terminal-self-object")
        })?)]
    } else {
        Vec::new()
    };
    Machine::from_bare_package(&world, objects, meter).run(
        ReaderNode::root(predicate.projection()),
        predicate.projection().frame_slots(),
        bindings,
    )
}

/// FR-940: run an HP-1 body using only its admitted reader projection.
#[implements("FR-940-AC-24")]
pub(crate) fn evaluate_model_relation_tuple(
    package: &BarePackage<'_>,
    relation: &crate::simulation::model::ModelRelationDescriptor,
    tuple: crate::simulation::model::ModelRelationTuple<'_>,
    meter: &mut Meter,
) -> Result<super::ModelRelationEvaluation, InternalFault> {
    use filament_checked::model::observation::Observation;
    use fsl_package_read::analysis_view::AnalysisView;
    let fault = || InternalFault::new("S6a", "relation-package-form-projects");
    let declaration = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| package.node_key(&node.node_id).as_ref() == Some(relation.occurrence().node()))
        .ok_or_else(fault)?
        .node_id
        .clone();
    let claim = fsl_package_read::analysis_view::ClaimOccurrence {
        declaration,
        occurrence: filament_contract_model::CheckedOccurrence {
            role: filament_contract_model::CheckedOccurrenceRole::Claim,
            ordinal: relation.occurrence().origin().ordinal(),
        },
    };
    let form = package.model_relation_form(&claim).map_err(|_| fault())?;
    let body = package.project_model_relation(&form).map_err(|_| fault())?;
    if body.executions() != relation.executions()
        || body.parameters() != relation.parameters()
        || tuple.pre.len() != relation.executions().len()
        || tuple.post.len() != tuple.pre.len()
    {
        return Err(fault());
    }
    let arguments = super::bind_model_relation_transitions(
        relation.executions(),
        body.parameters(),
        tuple.transitions,
        tuple.results,
    )?;
    let current = tuple.post.first().copied().ok_or_else(fault)?;
    let world = package.world().map_err(|_| fault())?;
    let observations = body
        .projection()
        .pre_read_locations()
        .into_iter()
        .map(|location| (location, Observation::Pre))
        .collect::<BTreeMap<_, _>>();
    let evaluation = Machine::from_bare_package(&world, current, meter)
        .with_components(super::evaluate::ComponentReads {
            environments: tuple.post,
            pre_environments: Some(tuple.pre),
            reads: body.components(),
            observations: Some(&observations),
        })
        .run(
            ReaderNode::root(body.projection()),
            body.projection().frame_slots(),
            arguments,
        )?;
    super::settle_model_relation_evaluation(evaluation)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Integer, LimitKind, ScalarLimits};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_forms::{DeclarationSpans, Expression, ExpressionSpans, FunctionDeclaration, TypeForm};
    use fsl_semantics::check::PackageDeclarations;
    use ix_trace_rs::trace;

    const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };
    const UNLIMITED: ScalarLimits = ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    };

    fn package() -> fsl_package_base::CheckedPackage {
        let integer = TypeForm::builtin(fsl_forms::BuiltinType::Integer, SPAN);
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "bare-call-test".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions.push(
            FunctionDeclaration::new(
                "one",
                vec![("a".to_owned(), integer.clone())],
                integer,
                None,
                Expression::name("a".to_owned()),
            )
            .with_spans(DeclarationSpans {
                declaration: fsl_foundation::Span { start: 0, end: 20 },
                body: ExpressionSpans::new(fsl_foundation::Span { start: 10, end: 11 })
                    .expect("the body span is ordered"),
                measure: None,
            })
            .expect("the declaration owns its body span"),
        );
        fsl_package_base::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &crate::value::S6aRewardEvaluator,
                )
                .expect("the identity function checks"),
        )
    }

    include!("bare_tests/qualified_function_refusal.rs");

    include!("bare_tests/population_collection_package.rs");

    /// Public FR-390 supply admission remains strict. The internal engine
    /// can forward its typed owner value, but absent P never authorizes ref.
    #[trace("FR-390-AC-23", "FR-230-AC-71", "TC-3084")]
    #[trace("FR-226-AC-13", "FR-226-AC-16", "FSpec-FR-331-AC-80")]
    #[test]
    fn generated_owner_without_population_keeps_public_admission_strict_and_clock_closed() {
        for clock_field in [false, true] {
            generated_owner_admission_and_native_frame(clock_field);
        }
    }

    fn generated_owner_admission_and_native_frame(clock_field: bool) {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        use super::super::protocol_slot::{ProtocolSuppliedValue, SuppliedValue};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
            "../../../../examples/config-version/model.semantic-ir.json"
        ))
        .expect("real Model fixture");
        let fields = document["types"][1]["fields"]
            .as_array_mut()
            .expect("ConfigVersion fields");
        let mut clock = fields[0].clone();
        clock["identity"] = serde_json::json!("ix://example/config-version/ConfigVersion/x");
        clock["name"] = serde_json::json!("x");
        clock["typeRef"] = serde_json::json!("ix://filament/native/Clock");
        clock["multiplicity"] =
            serde_json::json!({"lower":1,"upper":1,"ordered":false,"unique":false});
        clock["origin"]["generated"]["generatorIdentity"] = clock["identity"].clone();
        if clock_field {
            fields.push(clock);
        }
        let document = serde_json::to_vec(&document).expect("JSON");
        let models = fsl_model_intake::package_input([document.as_slice()]).expect("Model");
        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            profile m = \"filament.model.complete/v1\";\n\
            profile t = \"filament.temporal.complete/v1\";\n\
            profile p = \"filament.protocol.finite-global/v1\";\n\
            model M = \"example/config-version\";\n\
            dimension Time; unit ms : Time = rational(1, 1); time M dense unit ms;\n\
            function echo using v(item: Reference<M::ConfigVersion>): Reference<M::ConfigVersion> pure { item }\n\
            protocol Owners using p over (c: M::ConfigVersion) on each (opened: Boolean) when (opened) {\n\
              capture plain: Reference<M::ConfigVersion> = echo(c);\n\
              capture place: Reference<Clock> = ref(c.x);\n\
              role Observer on M::ConfigVersion;\n\
              run sequence Main { check Ready using v { true }; }\n\
              finish End as (outcome: Boolean) { true };\n\
            }";
        let source = if clock_field {
            source.to_owned()
        } else {
            source.replace(
                "capture place: Reference<Clock> = ref(c.x);",
                "capture place: Integer = 1;",
            )
        };
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "generated-origins"),
            "generated-origins.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("parse");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("forms");
        let admitted = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &models,
            ModelNormalizationLimits::default(),
        )
        .expect("selection");
        let source = fsl_package_base::CheckedPackage::link(
            PackageDeclarations::assemble(
                parsed.source().reference().clone(),
                "generated-origins".to_owned(),
                unit,
                admitted,
                Vec::new(),
            )
            .expect("assembly")
            .with_unwritten_timed_members()
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::value::S6aRewardEvaluator,
            )
            .expect("timed check"),
        );
        let state = fsl_semantics::model::state::StateModel::new(
            source.model_inputs(),
            source.checked().scope().types(),
            &models,
            ModelNormalizationLimits::default(),
        )
        .expect("model");
        let owner = state
            .object_reference(
                &filament_checked::key::DeclarationKey {
                    package: "example/config-version".to_owned(),
                    node: "ix://example/config-version/ConfigVersion".to_owned(),
                },
                "c1",
            )
            .expect("actual declared owner identity");
        let keys = source.checked().protocol_node_keys("Owners").expect("keys");
        let binder = keys
            .binders()
            .iter()
            .find(|binder| binder.name() == "c")
            .expect("owner");
        let supply = ProtocolSupply {
            binders: vec![(
                binder.node().clone(),
                ProtocolSuppliedValue {
                    value: SuppliedValue::Value(Value::Reference(owner.clone())),
                    references: Vec::new(),
                },
            )],
            observation: None,
        };
        let read = fsl_package::read_evaluation_package(
            &source,
            fsl_semantics::library::LibraryName::new("generated-origins").expect("name"),
            &models,
            fsl_package_base::V2ReadLimits::fixture(),
            fsl_package_base::EmitLimits::fixture(),
        )
        .expect("read");
        let rows = fsl_package_read::source_read::identity_rows(
            &read.emission(),
            read.admitted(),
            &mut fsl_package_base::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("rows");
        let equality = fsl_package_read::source_read::equality_witness(
            &read.emission(),
            read.admitted(),
            &mut fsl_package_base::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the actual emitted source-unit equality witness");
        let bare = BarePackage::new(read.admitted())
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &rows,
                    equality: Some(&equality),
                },
                &mut fsl_package_base::V2ReadLimits::fixture().native_join_budget(),
            )
            .expect("Bare");
        let slot = |index| ProtocolSlot {
            node: keys.clause().cloned().expect("root"),
            member: "captures".to_owned(),
            index: Some(index),
        };
        let CallFailure::Admission(failure) = bare
            .evaluate_protocol_slot(&slot(0), &supply, &mut Meter::new(UNLIMITED))
            .expect_err("public supply requires P")
        else {
            panic!("admission");
        };
        let CallAdmissionFailure::Refused(record) = *failure else {
            panic!("refused");
        };
        assert_eq!(
            record.record.catalog,
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "missing-member"
            )
        );
        let ProtocolSlotEvaluation::Evaluated(evaluation, _) =
            evaluate_generated_package_protocol_slot(
                &bare,
                &slot(0),
                &supply,
                &mut Meter::new(UNLIMITED),
            )
            .expect("generated ordinary value")
        else {
            panic!("available");
        };
        let FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(actual))) =
            evaluation.outcome
        else {
            panic!("ordinary reference returns unchanged");
        };
        assert_eq!(actual, owner);
        let clock_refusal = if clock_field {
            let ProtocolSlotEvaluation::Evaluated(evaluation, _) =
                evaluate_generated_package_protocol_slot(
                    &bare,
                    &slot(1),
                    &supply,
                    &mut Meter::new(UNLIMITED),
                )
                .expect("typed Clock boundary")
            else {
                panic!("available");
            };
            let FamilyOutcome::FamilyEvaluated(filament_eval::FamilyResult::Refused(cause)) =
                evaluation.outcome
            else {
                panic!("missing P must refuse Clock consumption");
            };
            assert_eq!(
                cause.catalog_code(),
                filament_semantic_value::catalog::CatalogCode::new(
                    "unknown_required_feature",
                    "unsupported-feature"
                )
            );
            assert_eq!(
                cause
                    .catalog_fields()
                    .expect("fields")
                    .get("reason")
                    .map(String::as_str),
                Some("clock-owner-population-authority")
            );

            Some(cause)
        } else {
            None
        };

        use fsl_foundation::budget::DiagnosticStop;
        use fsl_foundation::diagnostic::{DiagnosticEvaluation, ProtocolFrame};
        use fsl_semantics::model::object_environment::{ReferenceOccurrence, ReferenceOrigins};

        let protocol = source.checked().protocol("Owners").expect("protocol");
        // FR-226-AC-16: positive and body-level controls run under a sufficient
        // diagnostic allowance. Since QSL-3899 a native frame retains its setup
        // (unbound slots and the clock declaration table) and its body storage
        // against `analysis.retained_bytes` before completing, so a zero grant
        // is no longer sufficient. Only the bound under test varies.
        const RETAINED: u64 = 100_000;
        let frame_for = |names: &[String], origins: &ReferenceOrigins, plain: Option<&Value>| {
            let mut frame = Vec::new();
            let mut roots = Vec::new();
            let mut binder_slots = BTreeMap::new();
            for (index, name) in names.iter().enumerate() {
                let (value, root) = match name.as_str() {
                    "c" => (Value::Reference(owner.clone()), origins.clone()),
                    "opened" => (Value::Boolean(true), ReferenceOrigins::default()),
                    "plain" => (
                        plain.expect("the earlier native capture completed").clone(),
                        origins.clone(),
                    ),
                    other => panic!("unexpected caller binder {other}"),
                };
                frame.push(Some(value));
                roots.push(root);
                let binder = keys
                    .binders()
                    .iter()
                    .find(|binder| binder.name() == *name)
                    .expect("actual protocol binder");
                binder_slots.insert(index, binder.node().clone());
            }
            ProtocolFrame {
                frame,
                reference_origins: roots,
                unavailable: BTreeMap::new(),
                binder_slots,
            }
        };
        let population = state
            .populations()
            .into_iter()
            .find(|population| population.key.node == "ix://example/config-version/config_history")
            .expect("the explicitly selected fixture population");
        let population = fsl_semantics::model::key::population_node_key(&population.key)
            .expect("the original population declaration key");
        let snapshot_identity = fsl_semantics::model::observation::DocumentRef {
            authority: "test".to_owned(),
            identity: "generated-origins".to_owned(),
        };
        let snapshot = serde_json::json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "generated-origins"},
            "observation": "current",
            "model": {"identity": "example/config-version"},
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": [{
                "population": "ix://example/config-version/config_history",
                "complete": true,
                "objects": [{
                    "key": "c1",
                    "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "1"}, "parent": {"absent": {}}}
                }]
            }]
        });
        let snapshots = BTreeMap::from([(
            snapshot_identity.clone(),
            serde_json::to_vec(&snapshot).expect("snapshot JSON"),
        )]);
        let observation = if clock_field {
            let failure = read
                .admitted()
                .project_selected_type_declarations(
                    bare.identities()
                        .expect("the exact joined native identities"),
                    &[],
                    equality.source_units(),
                    &mut fsl_package_base::V2ReadLimits::fixture().native_join_budget(),
                )
                .expect_err(
                    "the original Clock field has no selected exact object-field representation",
                );
            assert_eq!(
                failure.code,
                filament_contract_model::ExactTypeProjectionErrorCode::UnsupportedExactType,
            );
            assert_eq!(failure.form.as_deref(), Some("object_field_type"));
            None
        } else {
            read.admitted()
                .project_selected_type_declarations(
                    bare.identities()
                        .expect("the exact joined native identities"),
                    &[],
                    equality.source_units(),
                    &mut fsl_package_base::V2ReadLimits::fixture().native_join_budget(),
                )
                .expect(
                    "the seeded observation requires the actual selected declaration projection",
                );
            let observation = bare.admit_protocol_observation(
                &filament_checked::model::domain_package::DomainPackageRef {
                    identity: "example/config-version".to_owned(),
                },
                &models,
                ModelNormalizationLimits::default(),
                &snapshots,
                &snapshot_identity,
                fsl_semantics::model::observation::ObservationLimits::default(),
            );
            assert!(
                matches!(
                    observation,
                    filament_semantic_value::admission::ObservationAdmission::Admitted(_)
                ),
                "the actual BarePackage authenticates the seeded reference: {observation:?}"
            );
            Some(observation)
        };
        for seeded in [false, true]
            .into_iter()
            .filter(|seeded| !clock_field || !seeded)
        {
            let references = if seeded {
                vec![ReferenceOccurrence {
                    path: Vec::new(),
                    population: population.clone(),
                }]
            } else {
                Vec::new()
            };
            let roots = ReferenceOrigins::from_occurrences(references.clone());
            let mut supplied = supply.clone();
            supplied.binders[0].1.references = references;
            if seeded {
                let CallFailure::Admission(failure) =
                    evaluate_generated_package_protocol_slot_diagnostic(
                        &bare,
                        &slot(0),
                        &supplied,
                        SessionLimits::default(),
                        &fsl_foundation::budget::DiagnosticBudget::new(
                            0,
                            UNLIMITED,
                            &filament_exact::Cancel::new(),
                        ),
                    )
                    .expect_err("provenance alone is not observation authority")
                else {
                    panic!("the missing observation remains an admission failure");
                };
                let CallAdmissionFailure::Incomplete(record) = *failure else {
                    panic!("the missing observation remains incomplete");
                };
                assert_eq!(
                    record.record.catalog,
                    filament_semantic_value::catalog::CatalogCode::new(
                        "unavailable_observation",
                        "missing-required-artifact"
                    )
                );
                assert!(record.record.path.is_empty());
                assert!(matches!(
                    record.locus,
                    CallAdmissionLocus::Binder(ref actual) if actual == binder.node()
                ));
            }
            supplied.observation = if seeded { observation.as_ref() } else { None };
            let capture = &protocol.obligations().captures()[0];
            let frame = frame_for(capture.slot_names(), &roots, None);
            // The native frame's setup, retained before its body: the unbound
            // slots and the clock declaration table.
            let frame_len = frame.frame.len();
            let setup = u64::try_from(
                (capture.initializer().frame_slots(frame_len) - frame_len)
                    * std::mem::size_of::<Option<Value>>()
                    + std::mem::size_of::<
                        fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
                    >(),
            )
            .expect("setup bytes fit u64");
            let mut ordinary_meter = Meter::new(UNLIMITED);
            let ordinary = super::super::evaluate_protocol_slot(
                &source,
                capture.initializer(),
                frame.frame.clone(),
                &ObjectEnvironment::default(),
                &mut ordinary_meter,
            )
            .expect("ordinary source evaluator");
            let source_owner = fsl_foundation::budget::DiagnosticBudget::new(
                RETAINED,
                UNLIMITED,
                &filament_exact::Cancel::new(),
            );
            let source_result = super::super::evaluate_protocol_slot_diagnostic(
                &source,
                capture.initializer(),
                frame,
                &ObjectEnvironment::default(),
                SessionLimits::default(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &source_owner,
            )
            .expect("source native data");
            let package_owner = fsl_foundation::budget::DiagnosticBudget::new(
                RETAINED,
                UNLIMITED,
                &filament_exact::Cancel::new(),
            );
            let package_result = evaluate_generated_package_protocol_slot_diagnostic(
                &bare,
                &slot(0),
                &supplied,
                SessionLimits::default(),
                &package_owner,
            )
            .expect("package native data");
            let DiagnosticEvaluation::Completed { value, origins } = source_result else {
                panic!("source capture completes: {source_result:?}");
            };
            let DiagnosticEvaluation::Completed {
                value: package_value,
                origins: package_origins,
            } = package_result
            else {
                panic!("package capture completes: {package_result:?}");
            };
            assert!(matches!(&value, Value::Reference(actual) if *actual == owner));
            assert!(matches!(
                ordinary.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(actual))) if actual == owner
            ));
            assert!(matches!(&package_value, Value::Reference(actual) if *actual == owner));
            assert_eq!(origins.population(), seeded.then_some(&population));
            assert_eq!(package_origins.population(), origins.population());
            let ordinary_work = ordinary_meter.consumed(filament_exact::LimitKind::WorkUnits);
            assert_eq!(
                package_owner.usage().work_units,
                ordinary_work,
                "preserving native origins changes no ordinary work"
            );
            // FR-226-AC-13: the source diagnostic route also admits its native
            // allocations to the diagnostic owner (QSL-3899). It retains its
            // full frame setup before the body and then at least the body's
            // root task, and charges each task's allocation work on top of
            // the ordinary work. The package adapter above has no allocation
            // accounting, so only the ordinary work is compared across routes.
            assert!(source_owner.usage().work_units > ordinary_work);
            assert!(source_owner.usage().retained_bytes > setup);
            if let Some(cause) = &clock_refusal {
                let capture = &protocol.obligations().captures()[1];
                let source_stop = super::super::evaluate_protocol_slot_diagnostic(
                    &source,
                    capture.initializer(),
                    frame_for(capture.slot_names(), &origins, Some(&value)),
                    &ObjectEnvironment::default(),
                    SessionLimits::default(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &fsl_foundation::budget::DiagnosticBudget::new(
                        RETAINED,
                        UNLIMITED,
                        &filament_exact::Cancel::new(),
                    ),
                )
                .expect("source native refusal");
                let package_stop = evaluate_generated_package_protocol_slot_diagnostic(
                    &bare,
                    &slot(1),
                    &supplied,
                    SessionLimits::default(),
                    &fsl_foundation::budget::DiagnosticBudget::new(
                        RETAINED,
                        UNLIMITED,
                        &filament_exact::Cancel::new(),
                    ),
                )
                .expect("package native refusal");
                let mut sites = Vec::new();
                for stop in [source_stop, package_stop] {
                    let shown = format!("{stop:?}");
                    // QSL-3899: the diagnostic route returns the family's original
                    // refusal box by move, not a projected catalog pair.
                    let DiagnosticEvaluation::FamilyRefused {
                        cause: actual,
                        location,
                        locus,
                    } = stop
                    else {
                        panic!("the original family refusal remains distinct: {shown}");
                    };
                    assert_eq!(actual.catalog_code(), cause.catalog_code());
                    assert_eq!(actual.catalog_fields(), cause.catalog_fields());
                    assert!(location.is_some() && locus.is_some());
                    sites.push((location, locus));
                }
                assert_eq!(sites[0].0, sites[1].0, "the same authored slot location");
                let source_locus = sites[0].1.as_ref().expect("source occurrence");
                assert_eq!(
                    source
                        .checked()
                        .occurrences()
                        .resolve(&source_locus.node().clone(), source_locus.origin()),
                    sites[0].0.as_ref(),
                    "the source evaluator retains its original checked occurrence"
                );
                let descriptor = ProtocolSlotDescriptor::new(
                    keys.clause().cloned().expect("root"),
                    "captures".to_owned(),
                    Some(1),
                );
                let selected = bare
                    .select_protocol_slot(&descriptor)
                    .expect("admitted slot");
                let projection = bare
                    .project_protocol_slot(&selected)
                    .expect("admitted nodes");
                assert_eq!(
                    projection.occurrence(projection.root()),
                    sites[1].1.as_ref(),
                    "the package evaluator retains its original admitted occurrence"
                );
            }
        }
        let capture = &protocol.obligations().captures()[0];
        let session = SessionLimits {
            live_occurrences: 0,
            held: 0,
        };
        let source_stop = super::super::evaluate_protocol_slot_diagnostic(
            &source,
            capture.initializer(),
            frame_for(capture.slot_names(), &ReferenceOrigins::default(), None),
            &ObjectEnvironment::default(),
            session,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &fsl_foundation::budget::DiagnosticBudget::new(
                RETAINED,
                UNLIMITED,
                &filament_exact::Cancel::new(),
            ),
        )
        .expect("source session stop");
        let package_stop = evaluate_generated_package_protocol_slot_diagnostic(
            &bare,
            &slot(0),
            &supply,
            session,
            &fsl_foundation::budget::DiagnosticBudget::new(
                RETAINED,
                UNLIMITED,
                &filament_exact::Cancel::new(),
            ),
        )
        .expect("package session stop");
        let mut records = Vec::new();
        for stop in [source_stop, package_stop] {
            let DiagnosticEvaluation::Stopped {
                cause:
                    DiagnosticStop::KernelAccounting {
                        record,
                        configured_limit,
                    },
                ..
            } = stop
            else {
                panic!("session denial keeps its native accounting record");
            };
            assert_eq!(
                record.limit_kind,
                filament_exact::LimitKind::LiveOccurrences
            );
            assert_eq!(record.limit, 0);
            assert_eq!(configured_limit, 0);
            assert!(record.next_charge > filament_exact::Integer::zero());
            records.push(record);
        }
        assert_eq!(records[0], records[1]);
    }

    fn completed_integer(evaluation: Evaluation) -> Integer {
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => value,
            other => panic!("expected a completed integer call, got {other:?}"),
        }
    }

    /// FR-531/FR-945: a call through a bytes-only package returns the same
    /// value and work usage as the checked package, including observation.
    #[trace("FR-531-AC-1", "FR-945-AC-1")]
    #[test]
    fn call_matches_the_checked_package_from_admitted_bytes() {
        let source = package();
        let models = fsl_model_intake::package_input(std::iter::empty::<&[u8]>())
            .expect("the package selects no models");
        let read = fsl_package::read_evaluation_package(
            &source,
            fsl_semantics::library::LibraryName::new("bare-call-test").expect("library identity"),
            &models,
            fsl_package_base::V2ReadLimits::fixture(),
            fsl_package_base::EmitLimits::fixture(),
        )
        .expect("the package emits and its bytes are admitted");
        let admitted = read.admitted();
        let mut rows_budget = fsl_package_base::V2ReadLimits::fixture().native_join_budget();
        let rows = fsl_package_read::source_read::identity_rows(&read.emission(), admitted, &mut rows_budget)
            .expect("identity rows join the package");
        let mut join_budget = fsl_package_base::V2ReadLimits::fixture().native_join_budget();
        let bare = BarePackage::new(admitted)
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &rows,
                    equality: None,
                },
                &mut join_budget,
            )
            .expect("the bytes view admits its supply");
        let function = QualifiedName::unqualified("one").expect("function name");
        let objects = ObjectEnvironment::default();
        let argument = Value::Integer(Integer::from(17_i64));
        let mut source_meter = Meter::new(UNLIMITED);
        let source_result = source
            .call(
                &function,
                vec![argument.clone()],
                &objects,
                &mut source_meter,
            )
            .expect("source call evaluates");
        let mut bare_meter = Meter::new(UNLIMITED);
        let bare_result = bare
            .call(&function, vec![argument], &objects, &mut bare_meter)
            .expect("bytes call evaluates");
        let source_value = completed_integer(source_result);
        let bare_value = completed_integer(bare_result);
        assert_eq!(source_value, bare_value);
        assert_eq!(
            source_meter.consumed(LimitKind::WorkUnits),
            bare_meter.consumed(LimitKind::WorkUnits)
        );

        let mut observed_meter = Meter::new(UNLIMITED);
        let observed = bare.call_observing_applications(
            &function,
            vec![Value::Integer(Integer::from(17_i64))],
            &objects,
            &mut observed_meter,
            ApplicationObservationOptions {
                function_case_limit: 10,
                max_events: 32,
                max_size_requests: 32,
            },
        );
        let observed_value =
            completed_integer(observed.evaluation.expect("observed bytes call evaluates"));
        assert_eq!(observed_value, Integer::from(17_i64));
        assert_eq!(observed.function_evaluations, 1);
        assert_eq!(
            observed_meter.consumed(LimitKind::WorkUnits),
            bare_meter.consumed(LimitKind::WorkUnits)
        );
    }

    /// FR-945-AC-2 / FR-650: nested population types are refused from the
    /// admitted package before argument admission or a function-call charge.
    #[trace("FR-945-AC-2", "FR-650-AC-6")]
    #[test]
    fn nested_population_parameter_and_result_have_typed_details() {
        let (source, models) = population_collection_package();
        let limits = fsl_package_base::V2ReadLimits::fixture();
        let emit_limits = fsl_package_base::EmitLimits::fixture();
        let original = fsl_package::read_evaluation_package(
            &source,
            fsl_semantics::library::LibraryName::new("bare-call-types-test")
                .expect("library identity"),
            &models,
            limits,
            emit_limits,
        )
        .expect("source package emits and is admitted");
        let mut wire =
            fsl_package_base::wire_id::resolved_package_value(original.emission().package().bytes())
                .expect("emitted package resolves to its node ids");
        let nodes = wire["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("semantic graph has nodes");
        let population_type = nodes
            .iter()
            .find(|node| {
                node["node_tag"] == "bounded_domain" && node["semantic_form"] == "model_population"
            })
            .expect("the admitted package carries its population type")["node_id"]
            .clone();
        let sequence = nodes
            .iter_mut()
            .find(|node| {
                node["node_tag"] == "composite_type" && node["semantic_form"] == "sequence"
            })
            .expect("the admitted package carries its sequence type");
        sequence["body"]["members"][0]["target"] = population_type.clone();
        sequence["dependencies"] = serde_json::json!([population_type]);
        wire["semantic_graph"]
            .as_object_mut()
            .expect("semantic graph is an object")
            .remove("operand_rows");
        fsl_package_base::wire_id::write_operand_rows(&mut wire);
        let nested_population_bytes = serde_json::to_vec(&wire).expect("mutated package encodes");
        let emission = original
            .emission()
            .clone()
            .with_package_bytes(nested_population_bytes);
        let admitted = fsl_package::read_evaluation_emission(
            &source,
            &emission,
            fsl_semantics::library::LibraryName::new("bare-call-types-test")
                .expect("library identity"),
            &models,
            limits,
            emit_limits,
            fsl_package_read::source_read::SourceWitnessSupplier::new(&emission),
        )
        .expect("the checked package with nested-population type nodes admits");
        let mut rows_budget = limits.native_join_budget();
        let rows =
            fsl_package_read::source_read::identity_rows(&admitted.emission(), admitted.admitted(), &mut rows_budget)
                .expect("identity rows join the admitted bytes");
        let mut join_budget = limits.native_join_budget();
        let bare = BarePackage::new(admitted.admitted())
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &rows,
                    equality: None,
                },
                &mut join_budget,
            )
            .expect("the bare view admits its rows");
        let objects = ObjectEnvironment::default();

        let mut parameter_meter = Meter::new(UNLIMITED);
        let parameter_failure = bare
            .call(
                &QualifiedName::unqualified("takes").expect("function name"),
                vec![Value::Boolean(true)],
                &objects,
                &mut parameter_meter,
            )
            .expect_err("the unsupported parameter is refused before argument admission");
        assert_type_refusal(parameter_failure, "position", "0");
        assert_eq!(parameter_meter.consumed(LimitKind::WorkUnits), 0);

        let mut result_meter = Meter::new(UNLIMITED);
        let result_failure = bare
            .call(
                &QualifiedName::unqualified("gives").expect("function name"),
                vec![Value::Boolean(true)],
                &objects,
                &mut result_meter,
            )
            .expect_err("the unsupported result is refused before argument admission");
        assert_type_refusal(result_failure, "function", "gives");
        assert_eq!(result_meter.consumed(LimitKind::WorkUnits), 0);
    }

    /// FR-945-AC-2 / FR-650: a supported checked result type does not turn an
    /// unsupported operation at the body root into a result-type refusal.
    #[trace("FR-945-AC-2", "FR-650-AC-6")]
    #[test]
    fn unsupported_body_root_operation_keeps_generic_refusal_details() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let models = fsl_model_intake::package_input(std::iter::empty::<&[u8]>())
            .expect("the package selects no models");
        let source_text = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function gives using v(): Set<Integer>[0, 3] pure { set[1] }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "bare-call-operation"),
            "bare-call-operation.native",
            source_text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the source unit parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("the source unit builds");
        let selected_models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &models,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .expect("the package selects no models");
        let declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "bare-call-operation-test".to_owned(),
            unit,
            selected_models,
            Vec::new(),
        )
        .expect("the declarations assemble");
        let source = fsl_package_base::CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &crate::value::S6aRewardEvaluator,
                )
                .expect("the set-returning function checks"),
        );
        let limits = fsl_package_base::V2ReadLimits::fixture();
        let emit_limits = fsl_package_base::EmitLimits::fixture();
        let original = fsl_package::read_evaluation_package(
            &source,
            fsl_semantics::library::LibraryName::new("bare-call-operation-test")
                .expect("library identity"),
            &models,
            limits,
            emit_limits,
        )
        .expect("source package emits and is admitted");
        let mut rows_budget = limits.native_join_budget();
        let rows =
            fsl_package_read::source_read::identity_rows(&original.emission(), original.admitted(), &mut rows_budget)
                .expect("identity rows join the package");
        let mut join_budget = limits.native_join_budget();
        let bare = BarePackage::new(original.admitted())
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &rows,
                    equality: None,
                },
                &mut join_budget,
            )
            .expect("the bare view admits its rows");
        let mut meter = Meter::new(UNLIMITED);
        let failure = bare
            .call(
                &QualifiedName::unqualified("gives").expect("function name"),
                vec![Value::Boolean(true)],
                &ObjectEnvironment::default(),
                &mut meter,
            )
            .expect_err("the unsupported operation is refused before argument admission");
        assert_operation_refusal_without_function_detail(failure);
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 0);
    }

    fn assert_operation_refusal_without_function_detail(failure: CallFailure) {
        let CallFailure::Admission(failure) = failure else {
            panic!("expected typed admission refusal, got {failure:?}");
        };
        let CallAdmissionFailure::Refused(failure) = *failure else {
            panic!("expected typed refusal, got {failure:?}");
        };
        assert_eq!(
            (
                failure.record.catalog.code(),
                failure.record.catalog.cause()
            ),
            ("unknown_required_feature", "unsupported-feature")
        );
        assert!(
            failure
                .record
                .fields
                .get("reason")
                .is_some_and(|reason| { reason.starts_with("missing-operation-projection:") }),
            "expected the operation projection reason, fields: {:?}",
            failure.record.fields
        );
        assert!(
            !failure.record.fields.contains_key("function"),
            "a supported checked result type must not add function detail: {:?}",
            failure.record.fields
        );
    }

    fn assert_type_refusal(failure: CallFailure, detail: &str, value: &str) {
        let CallFailure::Admission(failure) = failure else {
            panic!("expected typed admission refusal, got {failure:?}");
        };
        let CallAdmissionFailure::Refused(failure) = *failure else {
            panic!("expected typed refusal, got {failure:?}");
        };
        assert_eq!(
            (
                failure.record.catalog.code(),
                failure.record.catalog.cause()
            ),
            ("unknown_required_feature", "unsupported-feature")
        );
        assert_eq!(
            failure.record.fields.len(),
            1,
            "fields: {:?}",
            failure.record.fields
        );
        assert_eq!(
            failure.record.fields.get(detail).map(String::as_str),
            Some(value)
        );
    }
}

#[cfg(test)]
mod prepared_native_frame_tests {
    use super::super::native_frame_tests::with_fixture;
    use super::*;
    use filament_exact::{Cancel, CollectionKind, ScalarLimits};
    use filament_semantic_value::{admission::PathStep, catalog::CatalogCode};
    use fsl_foundation::{
        budget::DiagnosticBudget,
        diagnostic::{DiagnosticEvaluation, ProtocolFrame},
    };
    use fsl_semantics::model::object_environment::{
        ReferenceOccurrence, UnavailableReferenceOrigin,
    };
    use ix_trace_rs::trace;

    const LIMITS: ScalarLimits = ScalarLimits {
        integer_bits: 1_000_000,
        decimal_digits: 1_000_000,
        scale_expansion: 1_000_000,
        text_input_bytes: 1_000_000,
        text_scalars: 1_000_000,
        normalized_scalars: 1_000_000,
        unit_edges: 1_000_000,
        value_occurrences: 1_000_000,
        work_units: 1_000_000,
        result_units: 1_000_000,
        projection_bytes: 0,
    };
    const SESSION: SessionLimits = SessionLimits {
        live_occurrences: 4096,
        held: 0,
    };

    // These native roots/metadata exist before diagnostic projection. Global
    // slot7 deliberately differs from selected SourceView slot0.
    fn displaced_frame(
        value: Option<Value>,
        origins: ReferenceOrigins,
        binder: NodeKey,
        unavailable: Option<CatalogCode>,
    ) -> ProtocolFrame<ReferenceOrigins> {
        let mut frame = Vec::new();
        frame.resize_with(8, || None);
        frame[7] = value;
        let mut reference_origins = Vec::new();
        reference_origins.resize_with(8, ReferenceOrigins::default);
        reference_origins[7] = origins;
        ProtocolFrame {
            frame,
            reference_origins,
            unavailable: unavailable
                .map(|cause| BTreeMap::from([(7, (binder.clone(), cause))]))
                .unwrap_or_default(),
            binder_slots: BTreeMap::from([(7, binder)]),
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn prepared_native_package_frame_moves_displaced_values_and_explicit_origins() {
        with_fixture(
            |_, bare, reference, binder, population, descriptor, observation| {
                // Actual strict-reader preparation is fixture setup here. This
                // control does not certify the production paid-preparation sibling.
                let selected = bare
                    .select_protocol_slot(&ProtocolSlotDescriptor::new(
                        descriptor.node.clone(),
                        descriptor.member.clone(),
                        descriptor.index,
                    ))
                    .expect("actual admitted selected slot");
                let projection = bare
                    .project_protocol_slot(&selected)
                    .expect("actual reader projection");
                let world = bare.world().expect("same Bare owner's original world");
                let declarations =
                    clock_declarations(bare).expect("actual package Clock authority");
                let observation = observation.authority().expect("actual admitted snapshot");
                let origins = ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
                    path: Vec::new(),
                    population: population.clone(),
                }]);
                let original_population =
                    origins.population().expect("explicit population") as *const NodeKey;
                let frame = displaced_frame(
                    Some(Value::Reference(reference.clone())),
                    origins,
                    binder.clone(),
                    None,
                );
                let cancel = Cancel::new();
                let owner = DiagnosticBudget::new(100_000, LIMITS, &cancel);
                let result = evaluate_generated_package_protocol_frame_diagnostic(
                    bare,
                    &selected,
                    &projection,
                    &world,
                    &declarations,
                    frame,
                    observation,
                    SESSION,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &owner,
                )
                .expect("same generated raw evaluator");
                let DiagnosticEvaluation::Completed { value, origins } = result else {
                    panic!("native reference and original origins must survive projection");
                };
                assert!(matches!(value, Value::Reference(ref value) if value == reference));
                assert_eq!(origins.population(), Some(population));
                assert_eq!(
                    origins.population().expect("same population") as *const NodeKey,
                    original_population,
                    "the original immutable origin backing remains shared"
                );
                assert!(owner.usage().retained_bytes > 0);
                assert!(owner.usage().work_units > 0);
                assert_eq!(cancel.tripped(), None);
            },
        );
    }

    #[trace("FR-226-AC-16")]
    #[test]
    fn prepared_native_package_frame_preserves_selected_set_bag_unavailability_lazily() {
        with_fixture(|_, bare, reference, binder, _, descriptor, observation| {
            let selected = bare
                .select_protocol_slot(&ProtocolSlotDescriptor::new(
                    descriptor.node.clone(),
                    descriptor.member.clone(),
                    descriptor.index,
                ))
                .expect("selected strict-package slot");
            let projection = bare
                .project_protocol_slot(&selected)
                .expect("reader projection");
            let world = bare.world().expect("same owner's world");
            let declarations = clock_declarations(bare).expect("actual Clock declaration context");
            let observation = observation.authority().expect("actual admitted snapshot");
            for collection in [CollectionKind::Set, CollectionKind::Bag] {
                // Supplied original native metadata represents selecting a
                // scalar from a canonicalized Set/Bag. This is native-frame
                // transport/lazy-reader evidence, not H-producer authority.
                let origins = ReferenceOrigins::from_parts(
                    Vec::new(),
                    vec![UnavailableReferenceOrigin {
                        path: Vec::new(),
                        collection,
                    }],
                )
                .select(&PathStep::Index(0));
                assert_eq!(origins.unavailable_selection(), Some(collection));
                let frame = displaced_frame(
                    Some(Value::Reference(reference.clone())),
                    origins,
                    binder.clone(),
                    None,
                );
                let cancel = Cancel::new();
                let owner = DiagnosticBudget::new(100_000, LIMITS, &cancel);
                let result = evaluate_generated_package_protocol_frame_diagnostic(
                    bare,
                    &selected,
                    &projection,
                    &world,
                    &declarations,
                    frame,
                    observation,
                    SESSION,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &owner,
                )
                .expect("echo does not require population-origin evidence");
                let DiagnosticEvaluation::Completed { value, origins } = result else {
                    panic!("an unread metadata marker cannot refuse the whole binder");
                };
                assert!(matches!(value, Value::Reference(_)));
                assert_eq!(
                    origins.unavailable_selection(),
                    Some(collection),
                    "the original selected marker remains for a later required read"
                );
                assert_eq!(origins.population(), None);
            }
        });
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16", "FR-390-AC-64")]
    #[test]
    fn prepared_native_package_frame_reports_original_marker_only_when_binder_is_read() {
        with_fixture(|_, bare, _, binder, _, descriptor, observation| {
            let selected = bare
                .select_protocol_slot(&ProtocolSlotDescriptor::new(
                    descriptor.node.clone(),
                    descriptor.member.clone(),
                    descriptor.index,
                ))
                .expect("actual selected slot");
            let projection = bare
                .project_protocol_slot(&selected)
                .expect("actual reader projection");
            let world = bare.world().expect("actual world");
            let declarations = clock_declarations(bare).expect("actual Clock declarations");
            let cause = CatalogCode::new("unavailable_observation", "missing-required-artifact");
            let frame = displaced_frame(
                None,
                ReferenceOrigins::default(),
                binder.clone(),
                Some(cause),
            );
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(100_000, LIMITS, &cancel);
            let result = evaluate_generated_package_protocol_frame_diagnostic(
                bare,
                &selected,
                &projection,
                &world,
                &declarations,
                frame,
                observation.authority().expect("actual snapshot"),
                SESSION,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &owner,
            )
            .expect("original native read path");
            let DiagnosticEvaluation::Unavailable {
                slot: actual_slot,
                binder: actual_binder,
                cause: actual_cause,
                location,
            } = result
            else {
                panic!("echo actually reads the original unavailable root");
            };
            assert_eq!(&actual_binder, binder);
            assert_eq!(actual_slot, 0);
            assert_eq!(actual_cause, cause);
            assert!(
                location.is_none(),
                "the bytes route does not invent a source leaf location"
            );
        });
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn prepared_native_package_frame_has_zero_and_exact_projection_storage_bounds() {
        use fsl_foundation::budget::{BudgetStop, DiagnosticStop};
        use fsl_foundation::diagnostic::LimitExceeded;
        use fsl_foundation::Setting;

        with_fixture(
            |_, bare, reference, binder, population, descriptor, observation| {
                let selected = bare
                    .select_protocol_slot(&ProtocolSlotDescriptor::new(
                        descriptor.node.clone(),
                        descriptor.member.clone(),
                        descriptor.index,
                    ))
                    .expect("actual selected slot");
                let projection = bare
                    .project_protocol_slot(&selected)
                    .expect("actual reader projection");
                let world = bare.world().expect("actual world");
                let declarations = clock_declarations(bare).expect("actual Clock declarations");
                let observation = observation.authority().expect("actual snapshot");
                let run = |bound| {
                    let origins = ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
                        path: Vec::new(),
                        population: population.clone(),
                    }]);
                    let frame = displaced_frame(
                        Some(Value::Reference(reference.clone())),
                        origins,
                        binder.clone(),
                        None,
                    );
                    let cancel = Cancel::new();
                    let owner = DiagnosticBudget::new(bound, LIMITS, &cancel);
                    let result = evaluate_generated_package_protocol_frame_diagnostic(
                        bare,
                        &selected,
                        &projection,
                        &world,
                        &declarations,
                        frame,
                        observation,
                        SESSION,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &owner,
                    );
                    (result, owner.usage(), cancel.tripped())
                };
                let (result, measured, _) = run(100_000);
                assert!(matches!(result, Ok(DiagnosticEvaluation::Completed { .. })));
                let exact = measured.retained_bytes;
                let (result, used, cancellation) = run(0);
                let Err(DiagnosticFrameError::Budget(BudgetStop::Limit(stop))) = result else {
                    panic!("the first owner-handle retention denies preparation");
                };
                assert_eq!(
                    stop,
                    LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 8)
                );
                assert_eq!(used.retained_bytes, 0);
                assert_eq!(cancellation, None);

                let bound = exact - 1;
                let (result, used, cancellation) = run(bound);
                let Ok(DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Limit(stop)),
                    ..
                }) = result
                else {
                    panic!("the native run preserves its original storage denial");
                };
                assert_eq!(stop.setting(), Setting::AnalysisRetainedBytes);
                assert_eq!(stop.configured_bound(), bound);
                assert!(stop.actual() > u128::from(bound));
                assert!(used.retained_bytes <= bound);
                assert_eq!(cancellation, None);
                for bound in [exact, exact + 1] {
                    let (result, used, cancellation) = run(bound);
                    assert!(matches!(result, Ok(DiagnosticEvaluation::Completed { .. })));
                    assert_eq!(used.retained_bytes, exact);
                    assert_eq!(cancellation, None);
                }
            },
        );
    }
}
