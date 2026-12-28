// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct the checked-read program of a selected obligation.

use filament_contract_model::{
    CheckedAbstractionFrame, CheckedBindingNameKind, CheckedClausePopulation, CheckedLiteralValue,
    CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2,
    CheckedTerm, CorrespondenceForm, ExactTypeProjectionBoundedError, FunctionForm, ProtocolForm,
    RelationForm, RequirementItemRow, RequirementRecord, StateClauseKind, StateForm, TemporalForm,
};
use filament_exact::{
    Bounds as ExecutionBounds, Needed, PhysicalStop, Stop, StorageBudget, StorageLease,
};
use ix_trace_rs::implements;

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
    populations: Vec<CheckedClausePopulation<'a>>,
    condition: ReadCondition<'a>,
    requirement: Option<&'a RequirementItemRow>,
    operation: Option<CheckedOperation<'a>>,
    _population_storage: Option<StorageLease>,
}

impl<'a> ReadCensus<'a> {
    /// Input targets in binding order, followed by original named bounds.
    pub fn inputs(&self) -> impl Iterator<Item = &'a CheckedNodeId> + Clone + use<'_, 'a> {
        self.bindings().map(ReadBinding::target)
    }

    /// The original binding inputs, independently of their potential uses.
    pub fn bindings(&self) -> impl Iterator<Item = ReadBinding<'a>> + Clone + use<'_, 'a> {
        let original = self.condition.original();
        self.inputs
            .clone()
            .map(|target| (target, None))
            .chain(
                self.populations
                    .iter()
                    .map(|population| (population.bound, Some(*population))),
            )
            .enumerate()
            .map(move |(position, (target, population))| ReadBinding {
                original,
                target,
                position,
                population,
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
    population: Option<CheckedClausePopulation<'a>>,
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

    /// A named authored population bound owned by this checked clause.
    pub const fn population(self) -> Option<CheckedClausePopulation<'a>> {
        self.population
    }

    /// The Exact domain supplied by the checked named population guard.
    pub fn population_domain(self) -> Option<ValueType> {
        self.population
            .map(|population| ValueType::Population(Some(population.maximum)))
    }

    /// Read this binding at entry with the adapter's original Exact type loan.
    pub fn project(self, domain: &'a ValueType) -> Result<ReadSite<'a>, Diagnostic<'a>> {
        if self.population_domain().is_some_and(|original| &original != domain) {
            return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, self.original));
        }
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
        if self.population.is_some() {
            return false;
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
        term_reference(path).ok_or_else(invalid)?
    };
    let operation = admit_invocation(original, requirement, kind, invocation, bounds, storage)?;
    let (populations, population_storage) =
        original_population_bounds(original, requirement, bounds, storage)?;
    Ok(ReadCensus {
        inputs: original_inputs(original, requirement, kind, operation)?,
        populations,
        condition: ReadCondition {
            original,
            path,
            phase: goal_phase(kind),
            type_subject,
        },
        requirement,
        operation,
        _population_storage: population_storage,
    })
}

fn original_population_bounds<'a>(
    original: Occurrence<'a>,
    requirement: Option<&RequirementItemRow>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<(Vec<CheckedClausePopulation<'a>>, Option<StorageLease>), ProofRefusal<'a>> {
    if !matches!(
        requirement.and_then(|row| row.record.as_ref()),
        Some(RequirementRecord::OperationContract(_))
    ) {
        return Ok((Vec::new(), None));
    }
    let package = original.package();
    let Some(data) = package.checked_term_data() else {
        return Ok((Vec::new(), None));
    };
    for row in &data.clause_population_bounds {
        bounds.poll()?;
        if &row.occurrence != original.site() || !same_node(original, &row.clause, original.node()) {
            continue;
        }
        if row.bounds.is_empty() {
            break;
        }
        let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
        let borrowed = package
            .clause_population_bounds(original.node(), original.site())
            .ok_or_else(invalid)?;
        let bytes = std::mem::size_of::<CheckedClausePopulation<'_>>()
            .checked_mul(row.bounds.len())
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
        let held = storage.reserve(bytes as u64)?;
        let mut populations = Vec::new();
        populations.try_reserve_exact(row.bounds.len()).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation { requested_bytes: bytes })
        })?;
        for population in borrowed {
            bounds.poll()?;
            populations.push(population);
        }
        if populations.len() != row.bounds.len() {
            return Err(invalid().into());
        }
        return Ok((populations, Some(held)));
    }
    Ok((Vec::new(), None))
}

/// Prepare the shared checked-read program from its original selected member.
///
/// The admitted condition is read through its original checked access path.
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
    builder.operation = census.operation;
    if let MemberOrigin::Invariant(member) = source {
        builder.invariant_member = Some(member);
    }
    let condition_spec = census.condition();
    let mut inputs = census.bindings();
    let entry = builder.reserve_block()?;
    let mut sites = Vec::new();
    let mut goal = None;
    for read in builder.expected_reads {
        bounds.poll()?;
        let condition = read.binding().is_none()
            && read.occurrence().same(condition_spec.original())
            && std::ptr::eq(read.path(), condition_spec.path());
        if read.lane() != 0 || !std::ptr::eq(read.occurrence().package(), package) {
            return Err(invalid().into());
        }
        let (type_subject, population_domain) = if condition {
            (condition_spec.type_subject(), None)
        } else {
            let input = inputs.next().ok_or_else(invalid)?;
            if goal.is_some() || read.phase() != Phase::Entry || !input.admits_read(*read) {
                return Err(invalid().into());
            }
            (input.target(), input.population_domain())
        };
        let exact_type;
        let original_domain = if let Some(domain) = &population_domain {
            domain
        } else {
            exact_type = package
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
            exact_type.value_type()
        };
        if original_domain != read.domain() {
            return Err(invalid().into());
        }
        let shape = builder.project_shape(*read, declarations, bounds, storage)?;
        let site = builder.site(*read, shape)?;
        let value = builder.slot(shape)?;
        builder.record_read(site)?;
        if condition {
            if !builder.kind.completion_goal() && !matches!(read.domain(), ValueType::Boolean)
                || read.phase() != condition_spec.phase()
            {
                return Err(invalid().into());
            }
            if goal.replace((site, value)).is_some() {
                return Err(Diagnostic::at(DiagnosticCode::DuplicateMember, occurrence).into());
            }
        }
        sites.push((site, value, shape, *read));
    }
    if inputs.next().is_some() {
        return Err(missing().into());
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
    if builder.kind == RuleKind::Precondition {
        body.push(instruction(&builder, Op::Cover, goal_site, &[condition])?);
    }
    let exit = instruction(&builder, Op::Return, goal_site, &[])?;
    builder.define_block(entry, Box::new([]), body.into_boxed_slice(), exit)?;
    bounds.poll()?;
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

/// Resolve a selected operation and its exact package-owned abstraction frame.
///
/// This supplies the checked binding before the caller resolves its concrete
/// Rust invocation. Preparing the member checks the actual invocation against
/// the same frame.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub fn original_operation<'a>(
    source: MemberOrigin<'a>,
    kind: RuleKind,
    original: Occurrence<'a>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedOperation<'a>>, ProofRefusal<'a>> {
    bounds.poll()?;
    let requirement = admit_source(source, kind, original, bounds)?;
    if !checked_rule(kind, original, requirement) {
        return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, original).into());
    }
    resolve_operation(original, requirement, bounds, storage)
}

fn admit_invocation<'a, Snapshot, Abi>(
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    kind: RuleKind,
    invocation: &Invocation<'a, Snapshot, Abi>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedOperation<'a>>, ProofRefusal<'a>> {
    let Some(checked) = resolve_operation(original, requirement, bounds, storage)? else {
        return match invocation {
            Invocation::InputsOnly => Ok(None),
            Invocation::Call(..) => {
                Err(Diagnostic::at(DiagnosticCode::MissingMember, original).into())
            }
        };
    };
    match (kind, invocation, checked.binding) {
        (RuleKind::Precondition, Invocation::InputsOnly, _) => Ok(None),
        (_, Invocation::InputsOnly, None) => Ok(None),
        (_, Invocation::Call(_, proposal), Some(binding))
            if std::ptr::eq(proposal.frame(), binding) =>
        {
            Ok(Some(checked))
        }
        _ => Err(Diagnostic::at(DiagnosticCode::InvalidProgram, original).into()),
    }
}

fn resolve_operation<'a>(
    original: Occurrence<'a>,
    requirement: Option<&'a RequirementItemRow>,
    bounds: &ExecutionBounds,
    storage: &StorageBudget,
) -> Result<Option<CheckedOperation<'a>>, ProofRefusal<'a>> {
    let anchor = requirement.and_then(|row| match &row.record {
        Some(RequirementRecord::OperationContract(record)) => record.operation.as_ref(),
        _ => None,
    });
    let Some(anchor) = anchor else {
        return Ok(None);
    };
    let package = original.package();
    let mut checked = checked_operation(package, anchor, bounds, storage)?
        .ok_or_else(|| Diagnostic::at(DiagnosticCode::MissingMember, original))?;
    for node in &package.resolved_graph().nodes {
        bounds.poll()?;
        if let CheckedTerm::AbstractionRelation { frames, .. } = &node.body {
            for frame in frames {
                bounds.poll()?;
                if same_node(original, &frame.context, checked.context())
                    && frame.operation.as_ref() == checked.operation()
                    && checked.binding.replace(frame).is_some()
                {
                    return Err(Diagnostic::at(DiagnosticCode::InvalidProgram, original).into());
                }
            }
        }
    }
    Ok(Some(checked))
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
