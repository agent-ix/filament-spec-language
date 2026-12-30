// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-derived finite induction for a fixed scalar object.

use std::ops::{Deref, DerefMut};

use filament_checked::model::observation::Observation;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::node::{Connective, NodeId, NodeKind, OrderedKind};
use filament_exact::{
    EffectiveId, IntegerInterval, NodeKey, OrderingOperator, Origin, Stop, StorageLease, Value,
    ValueType,
};
use filament_semantic_value::declaration::{EqualityOperator, EqualitySchedule};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_semantics::family::ClassifyFailure;
use fsl_semantics::model::domain_package::DomainPackageRecord;
use fsl_semantics::model::state::StateField;
use ix_trace_rs::implements;

use super::{
    check_model_bounds, AdmissionFailure, Application, EvalContext, ModelSystem, StateClauseEntry,
};
use crate::model_subject::ModelSubject;
use crate::simulation::{ExpansionFailure, NotSimulated};

type Mask = u64;
type Alternatives = Buffer<Cell>;
type Attempt<T> = Result<T, InductionRefusal>;

const MAX_FIELDS: usize = 64;
const MAX_ROOTS: usize = 64;
const MAX_TERMS: usize = 256;
const MAX_EXPRESSION_DEPTH: usize = 128;
const MAX_EXPRESSION_VISITS: usize = MAX_TERMS * MAX_EXPRESSION_DEPTH;
const VALUE_COUNT: u64 = u64::BITS as u64;

enum InductionRefusal {
    Unsupported,
    Interrupted(ExpansionFailure),
}

impl From<ExpansionFailure> for InductionRefusal {
    fn from(failure: ExpansionFailure) -> Self {
        Self::Interrupted(failure)
    }
}

impl From<Stop> for InductionRefusal {
    fn from(stop: Stop) -> Self {
        ExpansionFailure::from_stop(stop).into()
    }
}

fn bound_failure(failure: NotSimulated) -> InductionRefusal {
    match failure {
        NotSimulated::Stopped(record) => ExpansionFailure::Stopped(record).into(),
        NotSimulated::Extent(ClassifyFailure::Stopped(stop)) => stop.into(),
        NotSimulated::KeyEncoding(EncodingRefusal::Allocation { requested }) => {
            ExpansionFailure::allocation(requested).into()
        }
        NotSimulated::KernelFailure(failure) => failure.into(),
        _ => InductionRefusal::Unsupported,
    }
}

#[derive(Clone, Copy, Debug)]
struct Cell {
    masks: [Mask; MAX_FIELDS * 2],
    len: usize,
}

impl Cell {
    fn empty(len: usize) -> Self {
        Self {
            masks: [0; MAX_FIELDS * 2],
            len,
        }
    }

    fn push(&mut self, mask: Mask) {
        self.masks[self.len] = mask;
        self.len += 1;
    }
}

impl Deref for Cell {
    type Target = [Mask];

    fn deref(&self) -> &[Mask] {
        &self.masks[..self.len]
    }
}

impl DerefMut for Cell {
    fn deref_mut(&mut self) -> &mut [Mask] {
        &mut self.masks[..self.len]
    }
}

/// Heap storage actually held by the proof pass. Inline masks need no
/// allocation during an induction check.
#[derive(Debug)]
struct Buffer<T> {
    entries: Vec<T>,
    lease: Option<StorageLease>,
}

impl<T> Buffer<T> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            lease: None,
        }
    }

    fn push(&mut self, item: T, ctx: &EvalContext<'_>) -> Attempt<()> {
        let capacity = self.entries.capacity();
        if self.entries.len() == capacity {
            let extra = capacity.max(1);
            let bytes = extra
                .checked_mul(size_of::<T>())
                .ok_or_else(|| ExpansionFailure::allocation(usize::MAX))?;
            let lease = ctx.builder().reserve(bytes as u64)?;
            self.entries
                .try_reserve_exact(extra)
                .map_err(|_| ExpansionFailure::allocation(bytes))?;
            if let Some(held) = &mut self.lease {
                held.merge(lease)
                    .map_err(|_| ExpansionFailure::allocation(usize::MAX))?;
            } else {
                self.lease = Some(lease);
            }
        }
        self.entries.push(item);
        Ok(())
    }
}

impl<T> Deref for Buffer<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.entries
    }
}

impl<T> DerefMut for Buffer<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        &mut self.entries
    }
}

/// Observations of the completed finite induction, separate from search counts.
pub struct FiniteInductionObservation<'a> {
    subject: &'a ModelSubject<'a>,
    claim_name: String,
    claim_occurrence: Origin,
    /// Checked invariant node this observation establishes.
    invariant: NodeKey,
    /// Discriminator index in checked field order.
    discriminator: usize,
    /// Complete propagation rounds, including the last unchanged round.
    rounds: u64,
    /// Number of original roots verified against the final cells.
    initial_checks: usize,
    /// Number of nonempty cell and operation pairs verified.
    preservation_checks: usize,
    /// Number of nonempty cell and invariant pairs verified.
    invariant_checks: usize,
    /// Number of preservation checks for operations with the original empty frame.
    identity_checks: usize,
    /// Number of valuations covered by the cells if it fits in `u128`.
    covered_valuations: Option<u128>,
    cells: Buffer<Cell>,
}

impl<'a> FiniteInductionObservation<'a> {
    /// Whether the proof used this exact original request subject.
    pub fn belongs_to(&self, subject: &ModelSubject<'a>) -> bool {
        std::ptr::eq(self.subject, subject)
    }

    /// The checked invariant node this observation establishes.
    #[implements("FR-951-AC-6")]
    pub fn invariant(&self) -> &NodeKey {
        &self.invariant
    }

    /// Exact checked claim name and occurrence carried by this proof.
    pub fn checked_claim(&self) -> (&str, &NodeKey, &Origin) {
        (&self.claim_name, &self.invariant, &self.claim_occurrence)
    }

    /// Discriminator index in the checked field order.
    pub fn discriminator(&self) -> usize {
        self.discriminator
    }

    /// Actual fixed-point propagation rounds, including the final unchanged round.
    pub fn rounds(&self) -> u64 {
        self.rounds
    }

    /// Number of original roots checked against the final cells.
    pub fn initial_checks(&self) -> usize {
        self.initial_checks
    }

    /// Number of nonempty cell and operation pairs checked.
    pub fn preservation_checks(&self) -> usize {
        self.preservation_checks
    }

    /// Number of nonempty cell and invariant pairs checked.
    pub fn invariant_checks(&self) -> usize {
        self.invariant_checks
    }

    /// Number of preservation checks for original identity effects.
    pub fn identity_checks(&self) -> usize {
        self.identity_checks
    }

    /// Number of represented valuations, when it fits in `u128`.
    pub fn covered_valuations(&self) -> Option<u128> {
        self.covered_valuations
    }

    /// Verified masks in checked field order, grouped by discriminator value.
    pub fn cells(&self) -> impl Iterator<Item = (usize, &[u64])> {
        self.cells.iter().enumerate().filter_map(|(value, cell)| {
            (cell[self.discriminator] != 0).then_some((value, &cell[..]))
        })
    }
}

/// An admitted model system tied to the subject it was built from.
pub struct FiniteInductionSubject<'a> {
    subject: &'a ModelSubject<'a>,
    system: ModelSystem<'a>,
}

impl<'a> FiniteInductionSubject<'a> {
    /// Admit a system from the original subject's simulation request.
    ///
    /// # Errors
    /// Returns the original refusal or stop from model admission.
    pub fn new(
        subject: &'a ModelSubject<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        let system = ModelSystem::new(subject.simulation.clone(), ctx)?;
        Ok(Self { subject, system })
    }

    /// Establish the selected invariant by finite induction over the original
    /// source subject. An unavailable proof delegates the request to exploration.
    ///
    /// # Errors
    /// Preserves any value, storage or cancellation stop reached by induction.
    #[implements("FR-951-AC-6")]
    pub fn proves_finite_induction(
        &self,
        claim_name: &str,
        invariant: &NodeKey,
        claim_occurrence: &Origin,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<FiniteInductionObservation<'a>>, ExpansionFailure> {
        if !self.subject.proof_bounds.is_empty() {
            return Ok(None);
        }
        match self.system.finite_induction(
            self.subject,
            (claim_name, invariant, claim_occurrence),
            ctx,
        ) {
            Ok(proof) => Ok(Some(proof)),
            Err(InductionRefusal::Unsupported) => Ok(None),
            Err(InductionRefusal::Interrupted(failure)) => Err(failure),
        }
    }
}

impl<'a> ModelSystem<'a> {
    fn finite_induction(
        &self,
        subject: &'a ModelSubject<'a>,
        claim: (&str, &NodeKey, &Origin),
        ctx: &EvalContext<'_>,
    ) -> Attempt<FiniteInductionObservation<'a>> {
        use InductionRefusal::Unsupported;
        ctx.bounds().poll()?;
        let value = ctx.bounds().limits();
        let default = fsl_foundation::setting::default_value_limits();
        let tasks = self.input.source.ok_or(Unsupported)?.checked().task_sets();
        if self.initial_domain
            || !self.initial_stages.is_empty()
            || !self
                .input
                .terminals
                .as_ref()
                .map_err(|_| Unsupported)?
                .is_empty()
            || !self.input.time_sources.is_empty()
            || self.operation_clauses().next().is_some()
            || !self.member_bounds.is_empty()
            || !self.input.probabilistic.random_parameters().is_empty()
            || !self.input.probabilistic.rewards().is_empty()
            || !self.input.probabilistic.workloads().is_empty()
            || !tasks.task_sets().is_empty()
            || !tasks.releases().is_empty()
            || !tasks.mode_switches().is_empty()
            || self.input.session_limits() != filament_eval::SessionLimits::default()
            || value.integer_bits < default.integer_bits
            || value.value_occurrences < default.value_occurrences
            || value.text_input_bytes < default.text_input_bytes
            || value.text_scalars < default.text_scalars
            || value.normalized_scalars < default.normalized_scalars
        {
            return Err(Unsupported);
        }
        check_model_bounds(self, crate::simulation::BOUND_POSITIONS, ctx).map_err(bound_failure)?;
        let [population] = self.populations.as_slice() else {
            return Err(Unsupported);
        };
        let [variant] = population.member_types.as_slice() else {
            return Err(Unsupported);
        };
        let [key] = self
            .universes
            .get(&population.key)
            .ok_or(Unsupported)?
            .as_slice()
        else {
            return Err(Unsupported);
        };
        let receiver = self.model.type_identity(variant).ok_or(Unsupported)?;
        let fields = self.fields.get(variant).ok_or(Unsupported)?.as_slice();
        let records = self.model.views.iter()
            .map(|view| &view.view.domain_package().records)
            .find(|records| records.iter().any(|record| {
                matches!(record, DomainPackageRecord::ObjectType(declared) if &declared.key == variant)
            })).ok_or(Unsupported)?;
        if fields.is_empty()
            || fields.len() > MAX_FIELDS
            || records
                .iter()
                .any(|record| matches!(record, DomainPackageRecord::Relationship(_)))
            || !self.input.state_clauses.iter().any(|clause| {
                clause.invariant
                    && clause.operation.is_none()
                    && clause.observation == Observation::Current
                    && (clause.name.as_str(), &clause.identity, &clause.claim) == claim
            })
        {
            return Err(Unsupported);
        }
        let mut domain = Cell::empty(0);
        for field in fields {
            ctx.bounds().poll()?;
            // Admit only fields from the one original concrete receiver;
            // inherited or redefined fields need a broader field-owner loan.
            if field.optional
                || !records.iter().any(|record| {
                    matches!(record, DomainPackageRecord::FieldMember(declared)
                    if declared.key == field.key && &declared.owner == variant)
                })
            {
                return Err(Unsupported);
            }
            let ValueType::Int(interval) = &*field.value_type else {
                return Err(Unsupported);
            };
            domain.push(integer_domain(interval).ok_or(Unsupported)?);
        }
        let applications = self.applications.get(&receiver).ok_or(Unsupported)?;
        let checked = CheckedRelation {
            system: self,
            fields,
            receiver: &receiver,
            applications,
        };
        checked.validate_clauses(ctx)?;
        let mut rules = Buffer::new();
        for operation in applications {
            ctx.bounds().poll()?;
            rules.push(Relation::project(&checked, &domain, operation, ctx)?, ctx)?;
        }
        let mut initial = self.generated_initial();
        let mut roots = Buffer::new();
        while let Some(state) = initial.pull(ctx).transpose()? {
            if roots.len() == MAX_ROOTS {
                return Err(Unsupported);
            }
            let state = state.state();
            if !state.extents.is_empty()
                || state
                    .populations
                    .values()
                    .map(|objects| objects.len())
                    .sum::<usize>()
                    != 1
            {
                return Err(Unsupported);
            }
            let state_object = state
                .populations
                .get(&population.key)
                .ok_or(Unsupported)?
                .get(key.as_str())
                .ok_or(Unsupported)?;
            if &state_object.type_identity != variant || state_object.fields.len() != fields.len() {
                return Err(Unsupported);
            }
            let mut values = Cell::empty(0);
            for (field, allowed) in fields.iter().zip(domain.iter()) {
                let Value::Integer(integer) =
                    &**state_object.fields.get(&field.key).ok_or(Unsupported)?
                else {
                    return Err(Unsupported);
                };
                let value = integer.to_u64().and_then(singleton).ok_or(Unsupported)?;
                if *allowed & value == 0 {
                    return Err(Unsupported);
                }
                values.push(value);
            }
            roots.push(values, ctx)?;
        }
        if roots.is_empty() {
            return Err(Unsupported);
        }
        for discriminator in 0..domain.len() {
            ctx.bounds().poll()?;
            if !rules
                .iter()
                .any(|rule| rule.guards_discriminator(discriminator, &domain))
            {
                continue;
            }
            let (cells, rounds) = infer(discriminator, &domain, &roots, &rules, ctx)?;
            if let Some(proof) = verify(
                discriminator,
                rounds,
                cells,
                &roots,
                (&checked, &domain),
                (subject, claim),
                ctx,
            )? {
                return Ok(proof);
            }
        }
        Err(Unsupported)
    }
}

fn singleton(value: u64) -> Option<Mask> {
    (value < VALUE_COUNT).then(|| 1 << value)
}

fn integer_domain(domain: &IntegerInterval) -> Option<Mask> {
    let (low, high) = (domain.lower().to_u64()?, domain.upper().to_u64()?);
    if low > high || high >= VALUE_COUNT {
        return None;
    }
    Some((Mask::MAX << low) & (Mask::MAX >> (VALUE_COUNT - 1 - high)))
}

/// Loans from the already admitted source model. Only projected machine
/// masks are owned by induction; action, frame, and clause data remain here.
struct CheckedRelation<'r, 'a> {
    system: &'r ModelSystem<'a>,
    fields: &'r [StateField],
    receiver: &'r EffectiveId,
    applications: &'r [Application<'a>],
}

impl CheckedRelation<'_, '_> {
    fn entries(&self) -> &[StateClauseEntry] {
        &self.system.input.state_clauses
    }

    fn clause(&self, entry: &StateClauseEntry) -> Attempt<&CheckedStateClause> {
        use InductionRefusal::Unsupported;
        let input = &self.system.input;
        let clause = input
            .source
            .ok_or(Unsupported)?
            .checked()
            .state_clause(&entry.name)
            .ok_or(Unsupported)?;
        if clause.identity() != &entry.identity
            || clause.claim() != &entry.claim
            || !input
                .evaluator
                .state_clause(&entry.name)
                .is_some_and(|runtime| std::ptr::eq(runtime, clause))
        {
            return Err(Unsupported);
        }
        Ok(clause)
    }

    fn validate_clauses(&self, ctx: &EvalContext<'_>) -> Attempt<()> {
        use InductionRefusal::Unsupported;
        for entry in self.entries() {
            ctx.bounds().poll()?;
            let clause = self.clause(entry)?;
            if &entry.context != self.receiver
                || clause.context() != self.receiver
                || clause.observation() != entry.observation
                || clause.is_invariant() != entry.invariant
                || clause.binds_result()
                || !clause.population_bounds().is_empty()
                || clause.parameters().iter().any(|(name, typ)| {
                    name != "self"
                        || !matches!(typ, ValueType::Reference(target) if target == self.receiver)
                })
            {
                return Err(Unsupported);
            }
            match (&entry.operation, clause.operation(), entry.observation) {
                (None, None, Observation::Current) if entry.invariant => {}
                (Some((owner, name)), Some(operation), Observation::Pre | Observation::Post)
                    if !entry.invariant
                        && operation.declaring() == owner
                        && operation.declaration().name() == name
                        && self.applications.iter().any(|application| {
                            &application.declaring == owner
                                && &application.name == name
                                && application.declaration == operation.declaration()
                        }) => {}
                _ => return Err(Unsupported),
            }
        }
        Ok(())
    }
}

struct Relation {
    terms: Alternatives,
    /// For each state field, the relation's coordinate after the operation.
    post: [usize; MAX_FIELDS],
}

impl Relation {
    fn project(
        checked: &CheckedRelation<'_, '_>,
        domains: &Cell,
        operation: &Application<'_>,
        ctx: &EvalContext<'_>,
    ) -> Attempt<Self> {
        use InductionRefusal::Unsupported;
        let declaration = operation.declaration;
        let frame = declaration.effect();
        if &operation.declaring != checked.receiver
            || !declaration.parameters().is_empty()
            || declaration.result().is_some()
            || !declaration.clock_parameters().is_empty()
            || declaration.clock_result()
            || !frame.creates.is_empty()
            || !frame.deletes.is_empty()
            || frame.deletes_receiver
            || !frame.deletes_arguments.is_empty()
        {
            return Err(Unsupported);
        }
        let fields = domains.len();
        let mut post = std::array::from_fn(|field| field);
        let mut relation_domains = *domains;
        for written in frame.written_fields() {
            let field = checked
                .fields
                .iter()
                .position(|entry| &entry.key == written)
                .ok_or(Unsupported)?;
            if post[field] != field {
                return Err(Unsupported);
            }
            post[field] = relation_domains.len();
            relation_domains.push(domains[field]);
        }
        let mut terms = Alternatives::new();
        terms.push(relation_domains, ctx)?;
        for entry in checked.entries().iter().filter(|entry| {
            entry.operation.as_ref().is_some_and(|(owner, name)| {
                owner == &operation.declaring && name == &operation.name
            })
        }) {
            let view = ClauseView {
                fields: checked.fields,
                receiver: checked.receiver,
                domains: &relation_domains,
                writes: &post[..fields],
                observation: entry.observation,
            };
            let clause = checked.clause(entry)?;
            terms = intersect(terms, view.project(clause, true, ctx)?, ctx)?;
        }
        Ok(Self { terms, post })
    }

    fn guards_discriminator(&self, field: usize, domains: &Cell) -> bool {
        let updated = self.post[field];
        updated != field
            && self.terms.iter().any(|term| {
                term[updated].count_ones() == 1
                    && term
                        .iter()
                        .zip(domains.iter())
                        .any(|(guarded, declared)| guarded != declared)
            })
    }

    fn images(
        &self,
        source: &Cell,
        discriminator: usize,
        mut image: impl FnMut(usize, &Cell) -> bool,
    ) -> bool {
        for term in self.terms.iter() {
            let mut matched = *term;
            for (slot, &allowed) in matched.iter_mut().zip(source.iter()) {
                *slot &= allowed;
            }
            if matched.contains(&0) {
                continue;
            }
            let mut target_values = matched[self.post[discriminator]];
            let mut post = Cell::empty(source.len());
            for (field, slot) in post.iter_mut().enumerate() {
                *slot = matched[self.post[field]];
            }
            while target_values != 0 {
                let target = target_values.trailing_zeros() as usize;
                let bit = 1 << target;
                target_values &= !bit;
                post[discriminator] = bit;
                if !image(target, &post) {
                    return false;
                }
            }
        }
        true
    }
}

struct ClauseView<'a> {
    fields: &'a [StateField],
    receiver: &'a EffectiveId,
    domains: &'a Cell,
    writes: &'a [usize],
    observation: Observation,
}

#[derive(Clone, Copy)]
enum Operand {
    Literal(u64),
    Field(usize),
}

#[derive(Clone, Copy)]
enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Comparison {
    fn test(self, left: u64, right: u64) -> bool {
        match self {
            Self::Eq => left == right,
            Self::Ne => left != right,
            Self::Lt => left < right,
            Self::Le => left <= right,
            Self::Gt => left > right,
            Self::Ge => left >= right,
        }
    }
}

impl ClauseView<'_> {
    fn project(
        &self,
        clause: &CheckedStateClause,
        wanted: bool,
        ctx: &EvalContext<'_>,
    ) -> Attempt<Alternatives> {
        let mut remaining = MAX_EXPRESSION_VISITS;
        self.condition(
            clause,
            clause.body().root().id(),
            wanted,
            0,
            &mut remaining,
            ctx,
        )
    }

    fn condition(
        &self,
        clause: &CheckedStateClause,
        at: NodeId,
        wanted: bool,
        depth: usize,
        remaining: &mut usize,
        ctx: &EvalContext<'_>,
    ) -> Attempt<Alternatives> {
        use InductionRefusal::Unsupported;
        if depth == MAX_EXPRESSION_DEPTH {
            return Err(Unsupported);
        }
        *remaining = remaining.checked_sub(1).ok_or(Unsupported)?;
        ctx.bounds().poll()?;
        let mut descend =
            |child, wanted| self.condition(clause, child, wanted, depth + 1, remaining, ctx);
        let node = clause.body().node(at);
        if node.value_type() != &ValueType::Boolean {
            return Err(Unsupported);
        }
        let (left, right, cmp) = match node.kind() {
            NodeKind::Literal(literal) => {
                let Value::Boolean(value) = &literal.0 else {
                    return Err(Unsupported);
                };
                return alternative((*value == wanted).then_some(*self.domains), ctx);
            }
            NodeKind::Not(child) => return descend(*child, !wanted),
            NodeKind::Connective(connective, _, left, right) => {
                let conjunction = matches!(connective, Connective::And) == wanted;
                let left_wanted = wanted ^ matches!(connective, Connective::Implies);
                let (left, right) = (descend(*left, left_wanted)?, descend(*right, wanted)?);
                return if conjunction {
                    intersect(left, right, ctx)
                } else {
                    union(left, right, ctx)
                };
            }
            NodeKind::Equality(op, equality, left, right)
                if equality.schedule() == EqualitySchedule::Plan =>
            {
                let comparison = match op {
                    EqualityOperator::Equal => Comparison::Eq,
                    EqualityOperator::NotEqual => Comparison::Ne,
                };
                (*left, *right, comparison)
            }
            NodeKind::Order(op, OrderedKind::Integers, left, right) => {
                let comparison = match op {
                    OrderingOperator::Less => Comparison::Lt,
                    OrderingOperator::LessOrEqual => Comparison::Le,
                    OrderingOperator::Greater => Comparison::Gt,
                    OrderingOperator::GreaterOrEqual => Comparison::Ge,
                };
                (*left, *right, comparison)
            }
            _ => return Err(Unsupported),
        };
        let left = self
            .operand(clause, left, false, depth + 1)
            .ok_or(Unsupported)?;
        let right = self
            .operand(clause, right, false, depth + 1)
            .ok_or(Unsupported)?;
        let (field, literal, swapped) = match (left, right) {
            (Operand::Literal(left), Operand::Literal(right)) => {
                return alternative(
                    (cmp.test(left, right) == wanted).then_some(*self.domains),
                    ctx,
                );
            }
            (Operand::Field(field), Operand::Literal(literal)) => (field, literal, false),
            (Operand::Literal(literal), Operand::Field(field)) => (field, literal, true),
            _ => return Err(Unsupported),
        };
        let allowed = *self.domains.get(field).ok_or(Unsupported)?;
        // Equality assigning a value outside the written field's domain is
        // outside this fragment, even if the relation might then be empty.
        if field >= self.fields.len()
            && matches!(cmp, Comparison::Eq)
            && allowed & singleton(literal).ok_or(Unsupported)? == 0
        {
            return Err(Unsupported);
        }
        let mut mask = 0;
        for value in 0..VALUE_COUNT {
            let result = if swapped {
                cmp.test(literal, value)
            } else {
                cmp.test(value, literal)
            };
            if result == wanted {
                mask |= 1 << value;
            }
        }
        mask &= allowed;
        if mask == 0 {
            return Ok(Alternatives::new());
        }
        let mut cell = *self.domains;
        cell[field] = mask;
        alternative(Some(cell), ctx)
    }

    fn operand(
        &self,
        clause: &CheckedStateClause,
        at: NodeId,
        pre: bool,
        depth: usize,
    ) -> Option<Operand> {
        if depth == MAX_EXPRESSION_DEPTH {
            return None;
        }
        let body = clause.body();
        let node = body.node(at);
        let operand = match node.kind() {
            NodeKind::Literal(literal) => {
                let Value::Integer(integer) = &literal.0 else {
                    return None;
                };
                Operand::Literal(integer.to_u64()?)
            }
            NodeKind::Coerce(child, interval) => {
                let operand = self.operand(clause, *child, pre, depth + 1)?;
                if self.mask(operand)? & !integer_domain(interval)? != 0 {
                    return None;
                }
                operand
            }
            NodeKind::ConvertScalar(conversion, child)
                if conversion
                    .target()
                    .is_none_or(|typ| typ == node.value_type()) =>
            {
                // A read accepted by this recursion is an integer; only an
                // exact integer target containing its entire domain is admitted.
                self.operand(clause, *child, pre, depth + 1)?
            }
            NodeKind::Pre(child) if self.observation != Observation::Current => {
                self.operand(clause, *child, true, depth + 1)?
            }
            NodeKind::Attribute {
                reference,
                field,
                optional: false,
                ..
            } => {
                let NodeKind::Local(slot) = body.node(*reference).kind() else {
                    return None;
                };
                if clause.parameters().get(*slot)?.0 != "self" || &field.owner != self.receiver {
                    return None;
                }
                let field = self
                    .fields
                    .iter()
                    .position(|entry| entry.name == field.name)?;
                let coordinate = if self.observation == Observation::Post && !pre {
                    self.writes[field]
                } else {
                    field
                };
                Operand::Field(coordinate)
            }
            _ => return None,
        };
        let allowed = match node.value_type() {
            ValueType::Integer => Mask::MAX,
            ValueType::Int(interval) => integer_domain(interval)?,
            _ => return None,
        };
        (self.mask(operand)? & !allowed == 0).then_some(operand)
    }

    fn mask(&self, operand: Operand) -> Option<Mask> {
        match operand {
            Operand::Field(field) => self.domains.get(field).copied(),
            Operand::Literal(literal) => singleton(literal),
        }
    }
}

fn alternative(cell: Option<Cell>, ctx: &EvalContext<'_>) -> Attempt<Alternatives> {
    let mut terms = Alternatives::new();
    if let Some(cell) = cell {
        terms.push(cell, ctx)?;
    }
    Ok(terms)
}

fn union(
    mut left: Alternatives,
    right: Alternatives,
    ctx: &EvalContext<'_>,
) -> Attempt<Alternatives> {
    if left.len() + right.len() > MAX_TERMS {
        return Err(InductionRefusal::Unsupported);
    }
    for term in right.entries {
        left.push(term, ctx)?;
    }
    Ok(left)
}

fn intersect(
    left: Alternatives,
    right: Alternatives,
    ctx: &EvalContext<'_>,
) -> Attempt<Alternatives> {
    let mut merged = Alternatives::new();
    for first in left.iter() {
        ctx.bounds().poll()?;
        for second in right.iter() {
            let mut cell = *first;
            for (slot, &values) in cell.iter_mut().zip(second.iter()) {
                *slot &= values;
            }
            if !cell.contains(&0) {
                if merged.len() == MAX_TERMS {
                    return Err(InductionRefusal::Unsupported);
                }
                merged.push(cell, ctx)?;
            }
        }
    }
    Ok(merged)
}

fn infer(
    discriminator: usize,
    domain: &Cell,
    roots: &[Cell],
    rules: &[Relation],
    ctx: &EvalContext<'_>,
) -> Attempt<(Buffer<Cell>, u64)> {
    let mut cells = Buffer::new();
    for _ in 0..u64::BITS - domain[discriminator].leading_zeros() {
        cells.push(Cell::empty(domain.len()), ctx)?;
    }
    for root in roots {
        let cell = &mut cells[root[discriminator].trailing_zeros() as usize];
        for (slot, &value) in cell.iter_mut().zip(root.iter()) {
            *slot |= value;
        }
    }
    let mut rounds = 0;
    loop {
        rounds += 1;
        let mut changed = false;
        for at in 0..cells.len() {
            ctx.bounds().poll()?;
            let source = cells[at];
            if source[discriminator] == 0 {
                continue;
            }
            for rule in rules {
                rule.images(&source, discriminator, |target, image| {
                    let cell = &mut cells[target];
                    for (slot, &values) in cell.iter_mut().zip(image.iter()) {
                        changed |= *slot & values != values;
                        *slot |= values;
                    }
                    true
                });
            }
        }
        if !changed {
            return Ok((cells, rounds));
        }
    }
}

/// Check the inferred cells against fresh projections of the checked
/// source. This pass reads fixed-point masks without growing or repairing them.
fn verify<'a>(
    discriminator: usize,
    rounds: u64,
    cells: Buffer<Cell>,
    roots: &[Cell],
    (checked, domain): (&CheckedRelation<'_, '_>, &Cell),
    (subject, (claim_name, invariant, claim_occurrence)): (
        &'a ModelSubject<'a>,
        (&str, &NodeKey, &Origin),
    ),
    ctx: &EvalContext<'_>,
) -> Attempt<Option<FiniteInductionObservation<'a>>> {
    let includes = |outer: &Cell, inner: &Cell| {
        outer.len() == inner.len()
            && outer
                .iter()
                .zip(inner.iter())
                .all(|(allowed, included)| allowed & included == *included)
    };
    for root in roots {
        ctx.bounds().poll()?;
        let value = root[discriminator].trailing_zeros() as usize;
        if !includes(&cells[value], root) {
            return Ok(None);
        }
    }
    let live = || {
        cells
            .iter()
            .enumerate()
            .filter(|(_, cell)| cell[discriminator] != 0)
    };
    for (value, cell) in live() {
        if cell[discriminator] != 1 << value || cell.contains(&0) || !includes(domain, cell) {
            return Ok(None);
        }
    }
    let mut preservation_checks = 0;
    let mut identity_checks = 0;
    for operation in checked.applications {
        let relation = Relation::project(checked, domain, operation, ctx)?;
        for (_, source) in live() {
            ctx.bounds().poll()?;
            preservation_checks += 1;
            if operation.declaration.effect().is_empty() {
                // The contract determines which valuations enable this
                // operation. Every enabled valuation must keep its identity.
                identity_checks += 1;
                if relation.post[..domain.len()]
                    .iter()
                    .copied()
                    .ne(0..domain.len())
                {
                    return Ok(None);
                }
            }
            if !relation.images(source, discriminator, |target, image| {
                includes(&cells[target], image)
            }) {
                return Ok(None);
            }
        }
    }
    let mut invariant_checks = 0;
    let view = ClauseView {
        fields: checked.fields,
        receiver: checked.receiver,
        domains: domain,
        writes: &[],
        observation: Observation::Current,
    };
    for clause in checked.entries().iter().filter(|entry| entry.invariant) {
        let clause = checked.clause(clause)?;
        let forbidden = view.project(clause, false, ctx)?;
        for (_, cell) in live() {
            ctx.bounds().poll()?;
            invariant_checks += 1;
            if forbidden.iter().any(|bad| {
                cell.iter()
                    .zip(bad.iter())
                    .all(|(values, excluded)| values & excluded != 0)
            }) {
                return Ok(None);
            }
        }
    }
    let covered_valuations = live().try_fold(0_u128, |total, (_, cell)| {
        let count = cell.iter().try_fold(1_u128, |count, mask| {
            count.checked_mul(u128::from(mask.count_ones()))
        })?;
        total.checked_add(count)
    });
    Ok(Some(FiniteInductionObservation {
        subject,
        claim_name: claim_name.to_owned(),
        claim_occurrence: claim_occurrence.clone(),
        invariant: invariant.clone(),
        discriminator,
        rounds,
        initial_checks: roots.len(),
        preservation_checks,
        invariant_checks,
        identity_checks,
        covered_valuations,
        cells,
    }))
}
