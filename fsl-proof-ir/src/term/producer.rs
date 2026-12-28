// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct the checked-read program of a selected obligation.

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedBindingNameKind, CheckedLiteralValue, CheckedNodeId,
    CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
    CorrespondenceForm, ExactTypeProjectionBoundedError, FunctionForm, ProtocolForm, RelationForm,
    RequirementItemRow, RequirementRecord, StateClauseKind, StateForm, TemporalForm,
};
use filament_exact::{Bounds as ExecutionBounds, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use super::lower;
use super::storage as memory;
use super::{
    Diagnostic, DiagnosticCode, Instruction, InstructionInput, Invocation, MemberSource,
    Occurrence, Op, Phase, PreparedMember, ProgramBuilder, ReadSite, SiteId, Slot, ValueType,
};
use super::{InvariantProofMember, ProofRefusal};
use crate::rule::{ClaimRoute, RuleKind};
use crate::shape::Declarations;

/// An original requirement or a generated goal owned by a checked declaration.
#[derive(Clone, Copy, Debug)]
pub enum MemberOrigin<'a> {
    /// A package requirement at its exact admitted occurrence.
    Requirement(&'a RequirementItemRow),
    /// The checked function declaration whose own term supplies the goal.
    Function(Occurrence<'a>),
    /// A generated member of the original ordered invariant census.
    Invariant(InvariantProofMember<'a>),
}

/// Read coordinates derived from the original checked selection.
pub struct ReadCensus<'a> {
    inputs: Inputs<'a>,
    condition: ReadCondition<'a>,
    requirement: Option<&'a RequirementItemRow>,
    operation: Option<CheckedOperation<'a>>,
}

impl<'a> ReadCensus<'a> {
    /// Input targets in original checked binding order.
    pub fn inputs(&self) -> impl Iterator<Item = &'a CheckedNodeId> + Clone + use<'a> {
        self.inputs.clone()
    }

    /// The original binding inputs, independently of their potential uses.
    pub fn bindings(&self) -> impl Iterator<Item = ReadBinding<'a>> + Clone + use<'a> {
        let original = self.condition.original();
        self.inputs()
            .enumerate()
            .map(move |(position, target)| ReadBinding {
                original,
                target,
                position,
            })
    }

    /// The required condition read after the input census.
    pub const fn condition(&self) -> ReadCondition<'a> {
        self.condition
    }
}

/// One binding in an original checked selection's input census.
///
/// Interned parameter or binder nodes can each have multiple expression
/// occurrences. The selected obligation and its binding order own this read.
#[derive(Clone, Copy, Debug)]
pub struct ReadBinding<'a> {
    original: Occurrence<'a>,
    target: &'a CheckedNodeId,
    position: usize,
}

impl<'a> ReadBinding<'a> {
    /// The original selected obligation that owns the binding.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The original type subject and binding identifier.
    pub const fn target(self) -> &'a CheckedNodeId {
        self.target
    }

    /// The position in the checked input census.
    pub const fn position(self) -> usize {
        self.position
    }

    /// Read this binding at entry with the adapter's original Exact type loan.
    pub fn project(self, domain: &'a ValueType) -> Result<ReadSite<'a>, Diagnostic<'a>> {
        let path = self
            .original
            .package()
            .term(self.target)
            .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, self.original))?;
        Ok(ReadSite::for_binding(self, path, domain))
    }

    pub(super) fn same(self, other: Self) -> bool {
        self.original.same(other.original)
            && self.position == other.position
            && std::ptr::eq(self.target, other.target)
    }

    fn admits_read(self, read: ReadSite<'a>) -> bool {
        if let Some(binding) = read.binding() {
            return self.same(binding);
        }
        let original = read.occurrence();
        original.original().occurrences.len() == 1
            && same_node(self.original, self.target, original.node())
            && std::ptr::eq(read.path(), &original.original().body)
    }
}

/// The exact checked occurrence, path and type subject of the goal read.
#[derive(Clone, Copy)]
pub struct ReadCondition<'a> {
    original: Occurrence<'a>,
    path: &'a CheckedTerm,
    phase: Phase,
    type_subject: &'a CheckedNodeId,
}

impl<'a> ReadCondition<'a> {
    /// The selected original checked occurrence.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The exact condition path.
    pub const fn path(self) -> &'a CheckedTerm {
        self.path
    }

    /// The evaluation phase selected by the checked rule.
    pub const fn phase(self) -> Phase {
        self.phase
    }

    /// The node from which the checked condition type is projected.
    pub const fn type_subject(self) -> &'a CheckedNodeId {
        self.type_subject
    }
}

/// Borrow the read census the producer will require when sealing this selection.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn original_reads<'a, Snapshot, Abi>(
    source: MemberOrigin<'a>,
    kind: RuleKind,
    original: Occurrence<'a>,
    invocation: &Invocation<'a, Snapshot, Abi>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<ReadCensus<'a>, ProofRefusal<'a>> {
    bounds.poll()?;
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    let requirement = admit_source(source, kind, original, bounds)?;
    if kind.requires_product() {
        return Err(missing().into());
    }
    if !checked_rule(kind, original, requirement) {
        return Err(invalid().into());
    }
    if matches!(source, MemberOrigin::Invariant(member) if member.operation().is_some()) {
        // A preserved invariant requires a selected transition and premises.
        return Err(missing().into());
    }
    let original_term = &original.original().body;
    let path = match (kind, original_term) {
        (
            RuleKind::Precondition
            | RuleKind::Postcondition
            | RuleKind::Initial
            | RuleKind::Preserved
            | RuleKind::Constraint,
            CheckedTerm::Application { arguments, .. },
        ) => arguments.last().ok_or_else(missing)?,
        (RuleKind::Function, function) => checked_function_parts(function).ok_or_else(missing)?.1,
        (_, body) => body,
    };
    let type_subject = if std::ptr::eq(path, original_term) {
        original.node()
    } else {
        match path {
            CheckedTerm::Reference { target } => target,
            CheckedTerm::Literal { type_id, .. } => type_id,
            CheckedTerm::Application { result_type, .. } => result_type,
            _ => return Err(invalid().into()),
        }
    };
    let operation = admit_invocation(original, requirement, kind, invocation, bounds, storage)?;
    Ok(ReadCensus {
        inputs: original_inputs(original, requirement, kind, operation)?,
        condition: ReadCondition {
            original,
            path,
            phase: goal_phase(kind),
            type_subject,
        },
        requirement,
        operation,
    })
}

/// Prepare the shared program from its original selected member.
///
/// Checked computations are lowered from the admitted condition. Actual
/// observations retain their original checked access paths.
/// The producer retains each input's shape and occurrence in the same arena
/// as the mandatory assertion. An implementation invocation, when owed,
/// occurs before result reads. A backend's representation is joined later
/// through the prepared member's `material` operation.
///
/// A direct downstream call cannot substitute an independent declaration
/// projection for the one retained on its member.
///
/// ```compile_fail,E0061
/// use filament_exact::{Bounds, StorageBudget};
/// use fsl_proof_ir::shape::Declarations;
/// use fsl_proof_ir::term::{prepare_member, MemberSource};
///
/// fn replace_domains<'a, J: MemberSource<'a, (), ()>>(
///     member: &'a J,
///     hostile: &impl Declarations<'a>,
///     bounds: &'a Bounds,
///     storage: &'a StorageBudget,
/// ) {
///     prepare_member(member, member.selection().unwrap(), hostile, bounds, storage);
/// }
/// ```
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn prepare_member<'a, Job: MemberSource<'a, Snapshot, Abi>, Snapshot, Abi>(
    original: &'a Job,
    bounds: &'a ExecutionBounds,
    storage: &'a StorageBudget,
) -> Result<PreparedMember<'a, Job, Snapshot, Abi>, ProofRefusal<'a>> {
    if original
        .execution_scope()
        .is_some_and(|(original_bounds, original_storage)| {
            !std::ptr::eq(original_bounds, bounds) || !std::ptr::eq(original_storage, storage)
        })
    {
        return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original.original()).into());
    }
    bounds.poll()?;
    let mut builder = ProgramBuilder::new(original)?;
    builder.evaluation = Some((bounds, storage));
    let occurrence = builder.original;
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, occurrence);
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, occurrence);
    let source = original.selection().ok_or_else(missing)?;
    let declarations = original.declarations();
    let package = occurrence.package();
    let census = original_reads(
        source,
        builder.kind,
        occurrence,
        builder.invocation,
        bounds,
        storage,
    )?;
    builder.requirement = census.requirement;
    if let MemberOrigin::Invariant(member) = source {
        builder.invariant_member = Some(member);
    }
    builder.operation = census.operation;
    let condition_spec = census.condition();
    let condition_term = condition_spec.path();
    let mut inputs = census.bindings();
    let mut retained = storage.reserve(0)?;
    let mut scratch = storage.reserve(0)?;
    memory::reserve(&mut builder.blocks, 1, &mut retained, storage)?;
    let entry = builder.reserve_block()?;
    let mut body = Vec::new();
    let mut arguments = Vec::new();
    let mut goal = None;
    for read in builder.expected_reads {
        bounds.poll()?;
        let condition = read.binding().is_none()
            && read.occurrence().same(condition_spec.original())
            && std::ptr::eq(read.path(), condition_term);
        if read.lane() != 0 || !std::ptr::eq(read.occurrence().package(), package) {
            return Err(invalid().into());
        }
        let type_subject = if condition {
            condition_spec.type_subject()
        } else {
            let input = inputs.next().ok_or_else(invalid)?;
            if goal.is_some() || read.phase() != Phase::Entry || !input.admits_read(*read) {
                return Err(invalid().into());
            }
            input.target()
        };
        let original_type = package
            .project_exact_type_bounded(
                type_subject,
                declarations.exact_identities(),
                bounds,
                storage,
            )
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(_) => ProofRefusal::Admission(invalid()),
                ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
            })?;
        if original_type.value_type() != read.domain() {
            return Err(invalid().into());
        }
        let shape = builder.project_shape(*read, declarations, bounds, storage)?;
        memory::reserve(&mut builder.sites, 1, &mut retained, storage)?;
        let site = builder.site(*read, shape)?;
        if condition {
            if !builder.kind.completion_goal() && !matches!(read.domain(), ValueType::Boolean)
                || read.phase() != condition_spec.phase()
            {
                return Err(invalid().into());
            }
            if goal.replace((site, shape, *read)).is_some() {
                return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, occurrence).into());
            }
        } else {
            let value = record_read(
                &mut builder,
                site,
                shape,
                *read,
                &mut body,
                (&mut retained, storage),
            )?;
            memory::push(
                &mut arguments,
                lower::Input {
                    read: *read,
                    slot: value,
                },
                &mut scratch,
                storage,
            )?;
        }
    }
    if inputs.next().is_some() {
        return Err(missing().into());
    }
    let (goal_site, goal_shape, goal_read) = goal.ok_or_else(missing)?;
    if builder.operation.is_some() {
        if goal_read.phase() == Phase::Entry {
            return Err(missing().into());
        }
        memory::reserve(&mut builder.calls, 1, &mut retained, storage)?;
        let invocation = builder.call(occurrence)?;
        let slots = memory::boxed(
            arguments.iter().map(|argument| argument.slot),
            &mut retained,
            storage,
        )?;
        let call = instruction(&builder, Op::Call(invocation), goal_site, slots)?;
        memory::push(&mut body, call, &mut retained, storage)?;
    }
    let condition = if builder.kind == RuleKind::Postcondition
        && observes_result(occurrence, builder.operation, condition_term)
    {
        record_read(
            &mut builder,
            goal_site,
            goal_shape,
            goal_read,
            &mut body,
            (&mut retained, storage),
        )?
    } else {
        builder.computed_goal = Some(goal_read);
        lower::condition(
            &mut builder,
            declarations,
            (bounds, storage, &mut retained),
            goal_read,
            (goal_site, goal_shape),
            &arguments,
            &mut body,
        )?
    };
    drop(arguments);
    drop(scratch);
    let assertion = builder.goal()?;
    let slots = memory::boxed(std::iter::once(condition), &mut retained, storage)?;
    let assertion = instruction(&builder, Op::Assert(assertion), goal_site, slots)?;
    memory::push(&mut body, assertion, &mut retained, storage)?;
    if builder.kind == RuleKind::Precondition {
        let slots = memory::boxed(std::iter::once(condition), &mut retained, storage)?;
        let cover = instruction(&builder, Op::Cover, goal_site, slots)?;
        memory::push(&mut body, cover, &mut retained, storage)?;
    }
    let exit = instruction(&builder, Op::Return, goal_site, Box::new([]))?;
    builder.define_block(entry, Box::new([]), body.into_boxed_slice(), exit)?;
    bounds.poll()?;
    if let Some(owner) = &mut builder.shape_storage {
        owner
            .merge(retained)
            .map_err(|_| Diagnostic::at(DiagnosticCode::ForeignOwner, occurrence))?;
    } else {
        builder.shape_storage = Some(retained);
    }
    let prepared = builder.seal(entry)?;
    if prepared.program().requires_observation() && !prepared.program().original_observation {
        return Err(missing().into());
    }
    let scoped = prepared.program().bounds();
    if scoped.steps().is_some()
        || !scoped.widths().iter().copied().eq(prepared
            .program()
            .declared_widths()
            .take(scoped.widths().len()))
    {
        return Err(invalid().into());
    }
    for position in 0..prepared.program().bounds().sizes().len() {
        bounds.poll()?;
        let position = u32::try_from(position)
            .map_err(|_| Diagnostic::at(DiagnosticCode::Capacity, occurrence))?;
        if prepared.program().bound(position).is_none() {
            return Err(invalid().into());
        }
    }
    Ok(prepared)
}

fn goal_phase(kind: RuleKind) -> Phase {
    match kind {
        RuleKind::Value | RuleKind::Definedness | RuleKind::Precondition | RuleKind::Function => {
            Phase::Entry
        }
        RuleKind::Postcondition | RuleKind::Preserved | RuleKind::Frame => Phase::Result,
        RuleKind::Initial
        | RuleKind::Constraint
        | RuleKind::Temporal
        | RuleKind::Fairness
        | RuleKind::Graph
        | RuleKind::TwoRun
        | RuleKind::StepRelation
        | RuleKind::Timing
        | RuleKind::Protocol
        | RuleKind::Refinement => Phase::Current,
    }
}

fn instruction<'a, Job, S, A>(
    builder: &ProgramBuilder<'a, Job, S, A>,
    operation: Op,
    site: SiteId,
    inputs: Box<[Slot]>,
) -> Result<Instruction<'a>, Diagnostic<'a>> {
    builder.instruction(InstructionInput {
        operation,
        inputs,
        outputs: Box::new([]),
        children: Box::new([]),
        site,
        origin: builder.original,
    })
}

fn record_read<'a, Job, S, A>(
    builder: &mut ProgramBuilder<'a, Job, S, A>,
    site: SiteId,
    shape: super::ShapeId,
    read: super::ReadSite<'a>,
    body: &mut Vec<Instruction<'a>>,
    (retained, storage): (&mut StorageLease, &StorageBudget),
) -> Result<Slot, ProofRefusal<'a>> {
    memory::reserve(&mut builder.slots, 1, retained, storage)?;
    let value = builder.slot_at(shape, site)?;
    memory::reserve(&mut builder.reads, 1, retained, storage)?;
    builder.record_read(site)?;
    let outputs = memory::boxed(std::iter::once((value, shape)), retained, storage)?;
    let read = builder.instruction(InstructionInput {
        operation: Op::Read,
        inputs: Box::new([]),
        outputs,
        children: Box::new([]),
        site,
        origin: read.occurrence(),
    })?;
    memory::push(body, read, retained, storage)?;
    Ok(value)
}

fn observes_result(
    original: Occurrence<'_>,
    operation: Option<CheckedOperation<'_>>,
    condition: &CheckedTerm,
) -> bool {
    if operation
        .and_then(|call| call.binding()?.result_view.as_ref())
        .is_none()
    {
        return false;
    }
    let CheckedTerm::Application { arguments, .. } = &original.original().body else {
        return false;
    };
    let Some(CheckedTerm::Aggregate { members, .. }) = arguments.first() else {
        return false;
    };
    // The checked operation-clause binder group is receiver, result,
    // then authored arguments. Join the referenced result, not its name.
    members
        .get(1)
        .and_then(term_reference)
        .zip(term_reference(condition))
        .is_some_and(|(result, condition)| same_node(original, result, condition))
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

fn admit_source<'a>(
    source: MemberOrigin<'a>,
    rule: RuleKind,
    original: Occurrence<'a>,
    bounds: &ExecutionBounds,
) -> Result<Option<&'a RequirementItemRow>, ProofRefusal<'a>> {
    let invalid = || Diagnostic::at(DiagnosticCode::ForeignOwner, original).into();
    match source {
        MemberOrigin::Requirement(selected)
            if !matches!(rule, RuleKind::Initial | RuleKind::Preserved) =>
        {
            admit_requirement(selected, original, bounds).map(Some)
        }
        MemberOrigin::Function(declaration)
            if rule == RuleKind::Function && declaration.same(original) =>
        {
            Ok(None)
        }
        MemberOrigin::Invariant(member)
            if member.original().same(original) && member.kind() == rule =>
        {
            Ok(Some(member.requirement()))
        }
        _ => Err(invalid()),
    }
}

pub(crate) fn admit_requirement<'a>(
    selected: &'a RequirementItemRow,
    original: Occurrence<'a>,
    bounds: &ExecutionBounds,
) -> Result<&'a RequirementItemRow, ProofRefusal<'a>> {
    for row in original.package().requirement_items() {
        bounds.poll()?;
        if std::ptr::eq(row, selected)
            && &row.occurrence == original.site()
            && same_node(original, &row.claim, original.node())
        {
            return Ok(row);
        }
    }
    Err(Diagnostic::at(DiagnosticCode::ForeignOwner, original).into())
}

/// Borrow a checked function's retained parameter list and exact body edge.
pub fn checked_function_parts(term: &CheckedTerm) -> Option<(&[CheckedTerm], &CheckedTerm)> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    let mut parameters = None;
    let mut body = None;
    for member in members {
        let CheckedTerm::Binding { name, value, .. } = member else {
            continue;
        };
        match name.kind() {
            CheckedBindingNameKind::Parameters => {
                let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
                    return None;
                };
                parameters = Some(members.as_slice());
            }
            CheckedBindingNameKind::Body => body = Some(value.as_ref()),
            _ => {}
        }
    }
    Some((parameters?, body?))
}

fn term_reference(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

#[derive(Clone)]
enum Inputs<'a> {
    Nodes(std::slice::Iter<'a, CheckedNodeId>),
    Terms(std::slice::Iter<'a, CheckedTerm>),
}

impl<'a> Iterator for Inputs<'a> {
    type Item = &'a CheckedNodeId;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Nodes(nodes) => nodes.next(),
            Self::Terms(terms) => terms.next().and_then(term_reference),
        }
    }
}

fn original_inputs<'a>(
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    kind: RuleKind,
    operation: Option<CheckedOperation<'a>>,
) -> Result<Inputs<'a>, Diagnostic<'a>> {
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    match requirement.and_then(|row| row.record.as_ref()) {
        Some(RequirementRecord::ValueValidity(record)) => {
            Ok(Inputs::Nodes(record.extent_roots.iter()))
        }
        Some(RequirementRecord::OperationContract(_)) => {
            let CheckedTerm::Application { arguments, .. } = &original.original().body else {
                return Err(missing());
            };
            let Some(CheckedTerm::Aggregate { members, .. }) = arguments.first() else {
                return Err(missing());
            };
            let skip = operation.map_or(0, |call| {
                1 + usize::from(
                    kind == RuleKind::Postcondition
                        && call
                            .binding()
                            .is_some_and(|binding| binding.result_view.is_some()),
                )
            });
            let inputs = members.get(skip..).ok_or_else(missing)?;
            if !inputs.iter().all(|term| term_reference(term).is_some()) {
                return Err(missing());
            }
            Ok(Inputs::Terms(inputs.iter()))
        }
        None if kind == RuleKind::Function => {
            let (parameters, _) =
                checked_function_parts(&original.original().body).ok_or_else(missing)?;
            if !parameters.iter().all(|term| term_reference(term).is_some()) {
                return Err(missing());
            }
            Ok(Inputs::Terms(parameters.iter()))
        }
        None => Ok(Inputs::Nodes([].iter())),
    }
}

/// The original checked operation's context, name, frame and anchor.
#[derive(Clone, Copy, Debug)]
pub struct CheckedOperation<'a> {
    anchor: &'a CheckedSemanticNodeV2,
    context: &'a CheckedNodeId,
    operation: &'a str,
    frame: &'a CheckedNodeId,
    binding: Option<&'a CheckedAbstractionFrame>,
}

impl<'a> CheckedOperation<'a> {
    pub(super) fn same(self, other: CheckedOperation<'_>) -> bool {
        std::ptr::eq(self.anchor, other.anchor)
            && match (self.binding, other.binding) {
                (Some(left), Some(right)) => std::ptr::eq(left, right),
                (None, None) => true,
                _ => false,
            }
    }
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

    /// The original checked abstraction binding of the selected call.
    pub const fn binding(self) -> Option<&'a CheckedAbstractionFrame> {
        self.binding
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
        binding: None,
    }))
}

fn admit_invocation<'a, Snapshot, Abi>(
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    kind: RuleKind,
    invocation: &Invocation<'a, Snapshot, Abi>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedOperation<'a>>, ProofRefusal<'a>> {
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
    let anchor = requirement.and_then(|row| match &row.record {
        Some(RequirementRecord::OperationContract(record)) => record.operation.as_ref(),
        _ => None,
    });
    let Some(anchor) = anchor else {
        return match invocation {
            Invocation::InputsOnly => Ok(None),
            Invocation::Call(..) => Err(missing().into()),
        };
    };
    let package = original.package();
    let mut checked = checked_operation(package, anchor, bounds, storage)?.ok_or_else(missing)?;
    for node in &package.resolved_graph().nodes {
        bounds.poll()?;
        if let CheckedTerm::AbstractionRelation { frames, .. } = &node.body {
            for frame in frames {
                bounds.poll()?;
                if same_node(original, &frame.context, checked.context())
                    && frame.operation.as_ref() == checked.operation()
                    && checked.binding.replace(frame).is_some()
                {
                    return Err(invalid().into());
                }
            }
        }
    }
    match (kind, invocation, checked.binding) {
        (RuleKind::Precondition, Invocation::InputsOnly, _) => Ok(None),
        (_, Invocation::InputsOnly, None) => Ok(None),
        (_, Invocation::Call(_, proposal), Some(binding))
            if std::ptr::eq(proposal.frame(), binding) =>
        {
            Ok(Some(checked))
        }
        _ => Err(invalid().into()),
    }
}

pub(crate) fn checked_rule(
    kind: RuleKind,
    occurrence: super::Occurrence<'_>,
    requirement: Option<&RequirementItemRow>,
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
                requirement.and_then(|row| row.record.as_ref()),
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
