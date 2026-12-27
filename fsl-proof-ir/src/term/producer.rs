// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct the checked-read program of a selected obligation.

use filament_contract_model::{
    CheckedLiteralValue, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2,
    CheckedSemanticNodeV2, CheckedTerm, CorrespondenceForm, ExactTypeProjectionBoundedError,
    FunctionForm, ProtocolForm, RelationForm, RequirementItemRow, RequirementRecord,
    ScalarTypeForm, StateClauseKind, StateForm, TemporalForm,
};
use filament_exact::{Bounds as ExecutionBounds, Stop, StorageBudget};
use ix_trace_rs::implements;

use super::{
    Diagnostic, DiagnosticCode, Instruction, InstructionInput, Invocation, MemberSource,
    Occurrence, Op, Phase, PreparedMember, ProgramBuilder, Resolved, SiteId, Slot, ValueType,
};
use crate::rule::{ClaimRoute, RuleKind};
use crate::shape::{Declarations, ShapeProjectionRefusal};

/// Prepare the shared checked-read program from its original selected member.
///
/// The admitted condition is read through its original checked access path.
/// The producer retains each input's shape and occurrence in the same arena
/// as the mandatory assertion. An implementation invocation, when owed,
/// occurs before result reads. A backend's representation is joined later
/// through the program's single `material` operation.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn prepare_member<'a, Job: MemberSource<'a, Snapshot, Abi>, Snapshot, Abi>(
    original: &'a Job,
    requirement: &'a RequirementItemRow,
    declarations: &impl Declarations<'a>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<PreparedMember<'a, Job, Snapshot, Abi>, ShapeProjectionRefusal<'a>> {
    bounds.poll()?;
    let mut builder = ProgramBuilder::new(original)?;
    let occurrence = builder.original;
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, occurrence);
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, occurrence);
    let package = occurrence.package();
    let mut admitted = false;
    for row in package.requirement_items() {
        bounds.poll()?;
        if std::ptr::eq(row, requirement) {
            admitted = &row.occurrence == occurrence.site()
                && same_node(occurrence, &row.claim, occurrence.node());
            break;
        }
    }
    if !admitted || !checked_rule(builder.kind, occurrence, requirement) {
        return Err(invalid().into());
    }
    builder.requirement = Some(requirement);
    let condition_term = match (builder.kind, &occurrence.original().body) {
        (
            RuleKind::Precondition
            | RuleKind::Postcondition
            | RuleKind::Initial
            | RuleKind::Constraint,
            CheckedTerm::Application { arguments, .. },
        ) => arguments.last().ok_or_else(missing)?,
        (_, body) => body,
    };
    builder.operation = match builder.invocation {
        Invocation::InputsOnly => None,
        Invocation::Call(_, resolved) => Some(checked_call(
            occurrence,
            requirement,
            resolved,
            bounds,
            storage,
        )?),
    };
    let entry = builder.reserve_block()?;
    let mut sites = Vec::new();
    let mut goal = None;
    let mut previous_input = None;
    for read in builder.expected_reads {
        bounds.poll()?;
        let condition =
            read.occurrence().same(occurrence) && std::ptr::eq(read.path(), condition_term);
        if !std::ptr::eq(read.occurrence().package(), package) {
            return Err(invalid().into());
        }
        if !condition {
            let position = input_position(occurrence, requirement, read.occurrence().node())
                .ok_or_else(invalid)?;
            if previous_input.is_some_and(|previous| position <= previous) {
                return Err(invalid().into());
            }
            previous_input = Some(position);
        }
        let type_subject =
            if condition && !std::ptr::eq(condition_term, &occurrence.original().body) {
                if !matches!(read.domain(), ValueType::Boolean)
                    || package.node_kind(&occurrence.original().semantic_type)
                        != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean))
                {
                    return Err(invalid().into());
                }
                occurrence.node()
            } else {
                if !std::ptr::eq(read.path(), &read.occurrence().original().body) {
                    return Err(invalid().into());
                }
                read.occurrence().node()
            };
        let original_type = package
            .project_exact_type_bounded(
                type_subject,
                declarations.exact_identities(),
                bounds,
                storage,
            )
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(_) => {
                    ShapeProjectionRefusal::Admission(invalid())
                }
                ExactTypeProjectionBoundedError::Stopped(stop) => {
                    ShapeProjectionRefusal::Stopped(stop)
                }
            })?;
        if original_type.value_type() != read.domain() {
            return Err(invalid().into());
        }
        let shape = builder.project_shape(read.domain(), declarations, bounds, storage)?;
        let site = builder.site(*read, shape)?;
        let value = builder.slot(shape)?;
        builder.record_read(site)?;
        if condition {
            if !matches!(read.domain(), ValueType::Boolean)
                || builder.operation.is_some() && read.phase() == Phase::Entry
            {
                return Err(invalid().into());
            }
            if goal.replace((site, value)).is_some() {
                return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, occurrence).into());
            }
        }
        sites.push((site, value, shape, *read));
    }
    let (goal_site, condition) = goal.ok_or_else(missing)?;
    let mut body = Vec::new();
    let mut call = builder
        .operation
        .map(|_| builder.call(occurrence))
        .transpose()?;
    let mut phase = Phase::Entry;
    for (site, value, shape, read) in sites {
        if !phase_in_order(phase, read.phase()) {
            return Err(invalid().into());
        }
        if read.phase() != Phase::Entry {
            if let Some(invocation) = call.take() {
                body.push(instruction(&builder, Op::Call(invocation), goal_site, &[])?);
            }
        }
        phase = read.phase();
        body.push(builder.instruction(InstructionInput {
            operation: Op::Read,
            inputs: Box::new([]),
            outputs: Box::new([(value, shape)]),
            children: Box::new([]),
            site,
            origin: read.occurrence(),
        })?);
    }
    if call.is_some() {
        return Err(missing().into());
    }
    let assertion = builder.goal()?;
    body.push(instruction(
        &builder,
        Op::Assert(assertion),
        goal_site,
        &[condition],
    )?);
    let exit = instruction(&builder, Op::Return, goal_site, &[])?;
    builder.define_block(entry, Box::new([]), body.into_boxed_slice(), exit)?;
    bounds.poll()?;
    Ok(builder.seal(entry)?)
}

fn instruction<'a, Job, S, A>(
    builder: &ProgramBuilder<'a, Job, S, A>,
    operation: Op,
    site: SiteId,
    inputs: &[Slot],
) -> Result<Instruction<'a>, Diagnostic<'a>> {
    builder.instruction(InstructionInput {
        operation,
        inputs: inputs.into(),
        outputs: Box::new([]),
        children: Box::new([]),
        site,
        origin: builder.original,
    })
}

fn phase_in_order(previous: Phase, current: Phase) -> bool {
    match previous {
        Phase::Entry => true,
        Phase::Current => current != Phase::Entry,
        Phase::Result => current == Phase::Result,
    }
}

fn same_node(
    occurrence: super::Occurrence<'_>,
    left: &CheckedNodeId,
    right: &CheckedNodeId,
) -> bool {
    let package = occurrence.package();
    package
        .structural_key(left)
        .zip(package.structural_key(right))
        .is_some_and(|(left, right)| std::ptr::eq(left, right))
}

fn input_position(
    original: Occurrence<'_>,
    requirement: &RequirementItemRow,
    node: &CheckedNodeId,
) -> Option<usize> {
    match &requirement.record {
        Some(RequirementRecord::ValueValidity(record)) => record
            .extent_roots
            .iter()
            .position(|key| same_node(original, key, node)),
        Some(RequirementRecord::OperationContract(_)) => {
            let CheckedTerm::Application { arguments, .. } = &original.original().body else {
                return None;
            };
            let Some(CheckedTerm::Aggregate { members, .. }) = arguments.first() else {
                return None;
            };
            members.iter().position(|member| {
                matches!(member,
                CheckedTerm::Reference { target } if same_node(original, target, node))
            })
        }
        None => None,
    }
}

/// The original checked operation's context, name, frame and anchor.
#[derive(Clone, Copy, Debug)]
pub struct CheckedOperation<'a> {
    anchor: &'a CheckedSemanticNodeV2,
    context: &'a CheckedNodeId,
    operation: &'a str,
    frame: &'a CheckedNodeId,
}

impl<'a> CheckedOperation<'a> {
    /// Original operation anchor.
    pub const fn anchor(self) -> &'a CheckedSemanticNodeV2 {
        self.anchor
    }

    /// Original declaring object type.
    pub const fn context(self) -> &'a CheckedNodeId {
        self.context
    }

    /// Original declaring operation name.
    pub const fn operation(self) -> &'a str {
        self.operation
    }

    /// Original checked frame node identifier.
    pub const fn frame(self) -> &'a CheckedNodeId {
        self.frame
    }
}

/// Read the operation identity from its admitted typed anchor.
#[implements("FR-940-AC-85")]
pub fn checked_operation<'a>(
    package: &'a CheckedPackageV2,
    node: &CheckedNodeId,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedOperation<'a>>, Stop> {
    bounds.poll()?;
    let Some(key) = package.structural_key(node) else {
        return Ok(None);
    };
    let Some(anchor) = package
        .structural_keys()
        .iter()
        .zip(&package.resolved_graph().nodes)
        .find_map(|(candidate, node)| std::ptr::eq(candidate.as_ref(), key).then_some(node))
    else {
        return Ok(None);
    };
    let CheckedTerm::OperationAnchorBody(body) = &anchor.body else {
        return Ok(None);
    };
    let [CheckedTerm::Binding { value: context, .. }, CheckedTerm::Binding {
        value: operation, ..
    }, CheckedTerm::Binding { value: frame, .. }] = &body.members
    else {
        return Ok(None);
    };
    let (CheckedTerm::Reference { target: context }, CheckedTerm::Reference { target: frame }) =
        (context.as_ref(), frame.as_ref())
    else {
        return Ok(None);
    };
    let operation = match operation.as_ref() {
        CheckedTerm::Reference { target } => {
            let Some(term) = package.term(target) else {
                return Ok(None);
            };
            term
        }
        value => value,
    };
    let Some(read) = operation.literal_read(bounds, storage)? else {
        return Ok(None);
    };
    let CheckedLiteralValue::Text(operation) = read.value else {
        return Ok(None);
    };
    Ok(Some(CheckedOperation {
        anchor,
        context,
        operation,
        frame,
    }))
}

fn checked_call<'a, Abi>(
    original: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    resolved: &Resolved<'a, Abi>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<CheckedOperation<'a>, ShapeProjectionRefusal<'a>> {
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
    let Some(RequirementRecord::OperationContract(record)) = &requirement.record else {
        return Err(missing().into());
    };
    let package = original.package();
    let anchor = record.operation.as_ref().ok_or_else(missing)?;
    let checked = checked_operation(package, anchor, bounds, storage)?.ok_or_else(missing)?;
    let binding = resolved.frame();
    if !same_node(original, &binding.context, checked.context())
        || binding.operation.as_ref() != checked.operation()
        || !binding
            .function
            .iter()
            .map(AsRef::<str>::as_ref)
            .eq(resolved.item().iter().map(String::as_str))
    {
        return Err(invalid().into());
    }
    let mut retained = false;
    for node in &package.resolved_graph().nodes {
        bounds.poll()?;
        if let CheckedTerm::AbstractionRelation { frames, .. } = &node.body {
            if frames.iter().any(|frame| std::ptr::eq(frame, binding)) {
                retained = true;
                break;
            }
        }
    }
    if !retained {
        return Err(invalid().into());
    }
    Ok(checked)
}

fn checked_rule(
    kind: RuleKind,
    occurrence: super::Occurrence<'_>,
    requirement: &RequirementItemRow,
) -> bool {
    let node = occurrence.package().node_kind(occurrence.node());
    let role = &occurrence.site().role;
    let claim = role == &CheckedOccurrenceRole::Claim;
    let state_clause = if let (
        Some(CheckedNodeKind::State(StateForm::StateClause)),
        CheckedTerm::Application { operation, .. },
    ) = (node, &occurrence.original().body)
    {
        operation.state_clause_kind().ok().flatten()
    } else {
        None
    };
    match kind {
        RuleKind::Value
            if matches!(
                requirement.record,
                Some(RequirementRecord::ValueValidity(_))
            ) =>
        {
            role == &CheckedOccurrenceRole::Expression
        }
        RuleKind::Value | RuleKind::Graph | RuleKind::TwoRun | RuleKind::StepRelation => {
            claim
                && matches!(node, Some(CheckedNodeKind::Claim(form)) if ClaimRoute::from_form(form) == ClaimRoute::Rule(kind))
        }
        RuleKind::Definedness => {
            role == &CheckedOccurrenceRole::Expression
                && matches!(node, Some(CheckedNodeKind::Expression(_)))
        }
        RuleKind::Precondition => claim && state_clause == Some(StateClauseKind::Precondition),
        RuleKind::Postcondition => claim && state_clause == Some(StateClauseKind::Postcondition),
        RuleKind::Frame => {
            role == &CheckedOccurrenceRole::Generated
                && node == Some(CheckedNodeKind::State(StateForm::Frame))
        }
        RuleKind::Initial | RuleKind::Preserved => {
            claim && state_clause == Some(StateClauseKind::Invariant)
        }
        RuleKind::Constraint => claim && state_clause == Some(StateClauseKind::Constraint),
        RuleKind::Function => {
            role == &CheckedOccurrenceRole::Declaration
                && matches!(
                    node,
                    Some(CheckedNodeKind::Function(
                        FunctionForm::PureFunction
                            | FunctionForm::Predicate
                            | FunctionForm::RecursiveFunction
                    ))
                )
        }
        RuleKind::Temporal => {
            claim && node == Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        }
        RuleKind::Fairness => {
            claim && node == Some(CheckedNodeKind::Temporal(TemporalForm::Fairness))
        }
        RuleKind::Timing => {
            node == Some(CheckedNodeKind::Temporal(TemporalForm::MonitorPlan))
                && role == &CheckedOccurrenceRole::Generated
        }
        RuleKind::Protocol => {
            claim
                && matches!(
                    node,
                    Some(CheckedNodeKind::Protocol(
                        ProtocolForm::ProtocolClause | ProtocolForm::Obligation
                    ))
                )
        }
        RuleKind::Refinement => {
            claim
                && matches!(
                    node,
                    Some(
                        CheckedNodeKind::Relation(RelationForm::Refinement)
                            | CheckedNodeKind::Correspondence(
                                CorrespondenceForm::ImplementationGuarantee
                                    | CorrespondenceForm::ComponentComposition
                            )
                    )
                )
        }
    }
}
