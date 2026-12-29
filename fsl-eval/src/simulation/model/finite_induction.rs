// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-derived finite induction for a fixed scalar object.

use std::ops::{Deref, DerefMut};

use filament_exact::{NodeKey, Stop, StorageLease, Value};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_semantics::family::ClassifyFailure;
use fsl_semantics::model::observation::AdmissionFailure;

use super::native_ir::{
    NativeClause, NativeExpression, NativeFrameAction, NativeFrameObject, NativeIrExportError,
    NativeLiteral, NativeModelIr, NativeObservation, NativeOperation, NativeValueDomain,
    NativeVariantLayout,
};
use super::{check_model_bounds, EvalContext, ModelSystem};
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

fn export_failure(failure: NativeIrExportError<Stop>) -> InductionRefusal {
    match failure {
        NativeIrExportError::Meter(stop)
        | NativeIrExportError::Admission(AdmissionFailure::Stopped(stop)) => stop.into(),
        NativeIrExportError::Model(failure) => failure.into(),
        NativeIrExportError::Admission(AdmissionFailure::Recorded(record)) => {
            ExpansionFailure::Stopped(record).into()
        }
        NativeIrExportError::Admission(failure) => failure
            .allocation_requested()
            .map(|bytes| ExpansionFailure::allocation(bytes).into())
            .unwrap_or(InductionRefusal::Unsupported),
        NativeIrExportError::Unsupported { .. } | NativeIrExportError::UnrepresentableLayout => {
            InductionRefusal::Unsupported
        }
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
#[derive(Debug)]
pub struct FiniteInductionObservation {
    /// Discriminator index in checked field order.
    pub discriminator: usize,
    /// Complete propagation rounds, including the last unchanged round.
    pub rounds: u64,
    /// Number of original roots verified against the final cells.
    pub initial_checks: usize,
    /// Number of nonempty cell and operation pairs verified.
    pub preservation_checks: usize,
    /// Number of nonempty cell and invariant pairs verified.
    pub invariant_checks: usize,
    /// Number of preservation checks for operations with the original empty frame.
    pub identity_checks: usize,
    /// Number of valuations covered by the cells if it fits in `u128`.
    pub covered_valuations: Option<u128>,
    cells: Buffer<Cell>,
}

impl FiniteInductionObservation {
    /// Verified masks in checked field order, grouped by discriminator value.
    pub fn cells(&self) -> impl Iterator<Item = (usize, &[u64])> {
        self.cells.iter().enumerate().filter_map(|(value, cell)| {
            (cell[self.discriminator] != 0).then_some((value, &cell[..]))
        })
    }
}

impl ModelSystem<'_> {
    /// Establish the selected invariant by finite induction over the original
    /// source subject. An unavailable proof delegates the request to exploration.
    ///
    /// # Errors
    /// Preserves any value, storage or cancellation stop reached by induction.
    pub fn proves_finite_induction(
        &self,
        invariant: &NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<FiniteInductionObservation>, ExpansionFailure> {
        match self.finite_induction(invariant, ctx) {
            Ok(proof) => Ok(Some(proof)),
            Err(InductionRefusal::Unsupported) => Ok(None),
            Err(InductionRefusal::Interrupted(failure)) => Err(failure),
        }
    }

    fn finite_induction(
        &self,
        invariant: &NodeKey,
        ctx: &EvalContext<'_>,
    ) -> Attempt<FiniteInductionObservation> {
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
        let ir = self
            .native_model_ir(ctx, &mut || ctx.bounds().poll())
            .map_err(export_failure)?
            .ok_or(Unsupported)?;
        let [object] = ir.layout.objects.as_slice() else {
            return Err(Unsupported);
        };
        let [variant] = object.variants.as_slice() else {
            return Err(Unsupported);
        };
        if variant.fields.is_empty()
            || variant.fields.len() > MAX_FIELDS
            || !self
                .model
                .members_declaring(&variant.declaration)
                .ok_or(Unsupported)?
                .relationships
                .is_empty()
            || !ir
                .invariants
                .iter()
                .any(|clause| &clause.identity == invariant)
        {
            return Err(Unsupported);
        }
        let mut domain = Cell::empty(0);
        for field in &variant.fields {
            if field.optional {
                return Err(Unsupported);
            }
            domain.push(integer_domain(&field.domain).ok_or(Unsupported)?);
        }
        let applications = self
            .applications
            .get(variant.effective.as_ref().ok_or(Unsupported)?)
            .ok_or(Unsupported)?;
        if applications.len() != ir.operations.len() {
            return Err(Unsupported);
        }
        let mut rules = Buffer::new();
        for operation in &ir.operations {
            ctx.bounds().poll()?;
            let declaration = applications
                .iter()
                .find(|application| application.key == operation.declaration)
                .ok_or(Unsupported)?
                .declaration;
            let frame = declaration.effect();
            if !frame.creates.is_empty()
                || !frame.deletes.is_empty()
                || frame.deletes_receiver
                || !frame.deletes_arguments.is_empty()
                || !declaration.clock_parameters().is_empty()
                || declaration.clock_result()
                || frame.is_empty() != operation.frame.is_empty()
                || frame.written_fields().any(|field| {
                    !variant
                        .fields
                        .iter()
                        .any(|native| &native.declaration == field)
                })
            {
                return Err(Unsupported);
            }
            rules.push(Relation::project(variant, &domain, operation, ctx)?, ctx)?;
        }
        let key = std::str::from_utf8(&object.identity.key).map_err(|_| Unsupported)?;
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
                .get(&object.identity.population)
                .ok_or(Unsupported)?
                .get(key)
                .ok_or(Unsupported)?;
            if state_object.type_identity != variant.declaration
                || state_object.fields.len() != variant.fields.len()
            {
                return Err(Unsupported);
            }
            let mut values = Cell::empty(0);
            for (field, allowed) in variant.fields.iter().zip(domain.iter()) {
                let Value::Integer(integer) = &**state_object
                    .fields
                    .get(&field.declaration)
                    .ok_or(Unsupported)?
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
                (&ir, variant, &domain),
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

fn integer_domain(domain: &NativeValueDomain) -> Option<Mask> {
    let NativeValueDomain::Integer {
        lower_value,
        upper_value,
        ..
    } = domain
    else {
        return None;
    };
    let (low, high) = (lower_value.to_u64()?, upper_value.to_u64()?);
    if low > high || high >= VALUE_COUNT {
        return None;
    }
    Some((Mask::MAX << low) & (Mask::MAX >> (VALUE_COUNT - 1 - high)))
}

struct Relation {
    terms: Alternatives,
    /// For each state field, the relation's coordinate after the operation.
    post: [usize; MAX_FIELDS],
}

impl Relation {
    fn project(
        variant: &NativeVariantLayout,
        domains: &Cell,
        operation: &NativeOperation,
        ctx: &EvalContext<'_>,
    ) -> Attempt<Self> {
        use InductionRefusal::Unsupported;
        if operation.receiver_variant != variant.declaration || !operation.parameters.is_empty() {
            return Err(Unsupported);
        }
        let fields = domains.len();
        let mut post = std::array::from_fn(|field| field);
        let mut relation_domains = *domains;
        for effect in &operation.frame {
            let NativeFrameAction::WriteField {
                object: NativeFrameObject::Fixed(0) | NativeFrameObject::Receiver(0),
                field,
                ..
            } = effect
            else {
                return Err(Unsupported);
            };
            let field = variant
                .fields
                .iter()
                .position(|entry| entry.index == *field)
                .ok_or(Unsupported)?;
            if post[field] != field {
                return Err(Unsupported);
            }
            post[field] = relation_domains.len();
            relation_domains.push(domains[field]);
        }
        let mut terms = Alternatives::new();
        terms.push(relation_domains, ctx)?;
        for (phase, clauses) in [
            (Phase::Precondition, &operation.preconditions),
            (Phase::Postcondition, &operation.postconditions),
        ] {
            let view = ClauseView {
                variant,
                domains: &relation_domains,
                writes: &post[..fields],
                phase,
            };
            for clause in clauses {
                terms = intersect(terms, view.project(clause, true, ctx)?, ctx)?;
            }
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

#[derive(Clone, Copy)]
enum Phase {
    Invariant,
    Precondition,
    Postcondition,
}

struct ClauseView<'a> {
    variant: &'a NativeVariantLayout,
    domains: &'a Cell,
    writes: &'a [usize],
    phase: Phase,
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
        clause: &NativeClause,
        wanted: bool,
        ctx: &EvalContext<'_>,
    ) -> Attempt<Alternatives> {
        if clause.locus.declaration != self.variant.declaration
            || clause
                .parameters
                .iter()
                .any(|parameter| parameter.name.as_deref() != Some("self"))
        {
            return Err(InductionRefusal::Unsupported);
        }
        let mut remaining = MAX_EXPRESSION_VISITS;
        self.condition(clause, clause.root, wanted, 0, &mut remaining, ctx)
    }

    fn condition(
        &self,
        clause: &NativeClause,
        at: usize,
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
        use NativeExpression as Expr;
        let mut descend =
            |child, wanted| self.condition(clause, child, wanted, depth + 1, remaining, ctx);
        let node = clause.nodes.get(at).ok_or(Unsupported)?;
        if node.domain != NativeValueDomain::Boolean {
            return Err(Unsupported);
        }
        let (left, right, cmp) = match node.expression {
            Expr::Literal(NativeLiteral::Boolean(value)) => {
                return alternative((value == wanted).then_some(*self.domains), ctx);
            }
            Expr::Not(child) => return descend(child, !wanted),
            Expr::And(left, right) | Expr::Or(left, right) | Expr::Implies(left, right) => {
                let conjunction = matches!(node.expression, Expr::And(..)) == wanted;
                let left_wanted = wanted ^ matches!(node.expression, Expr::Implies(..));
                let (left, right) = (descend(left, left_wanted)?, descend(right, wanted)?);
                return if conjunction {
                    intersect(left, right, ctx)
                } else {
                    union(left, right, ctx)
                };
            }
            Expr::Equal(left, right) => (left, right, Comparison::Eq),
            Expr::NotEqual(left, right) => (left, right, Comparison::Ne),
            Expr::Less(left, right) => (left, right, Comparison::Lt),
            Expr::LessEqual(left, right) => (left, right, Comparison::Le),
            Expr::Greater(left, right) => (left, right, Comparison::Gt),
            Expr::GreaterEqual(left, right) => (left, right, Comparison::Ge),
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
        if field >= self.variant.fields.len()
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
        clause: &NativeClause,
        at: usize,
        pre: bool,
        depth: usize,
    ) -> Option<Operand> {
        if depth == MAX_EXPRESSION_DEPTH {
            return None;
        }
        use NativeExpression as Expr;
        let node = clause.nodes.get(at)?;
        let mask = integer_domain(&node.domain)?;
        match node.expression {
            Expr::Literal(NativeLiteral::Integer(ordinal)) => {
                let value = u64::from(mask.trailing_zeros()).checked_add(ordinal)?;
                (mask & singleton(value)? != 0).then_some(Operand::Literal(value))
            }
            Expr::IntegerIdentity(child) | Expr::Coerce { value: child, .. } => {
                // Lowering has already established that the cast is total.
                self.operand(clause, child, pre, depth + 1)
            }
            Expr::Pre(child) if !matches!(self.phase, Phase::Invariant) => {
                self.operand(clause, child, true, depth + 1)
            }
            Expr::Field {
                object,
                field,
                observation,
            } => {
                if let Some(object) = object {
                    let Expr::Local(slot) = clause.nodes.get(object)?.expression else {
                        return None;
                    };
                    if !clause.parameters.iter().any(|parameter| {
                        parameter.slot == slot && parameter.name.as_deref() == Some("self")
                    }) {
                        return None;
                    }
                }
                let field = self
                    .variant
                    .fields
                    .iter()
                    .position(|entry| entry.index == field)?;
                let coordinate = match (self.phase, observation, pre) {
                    (Phase::Invariant, NativeObservation::Current, false)
                    | (Phase::Precondition, NativeObservation::Pre, _)
                    | (Phase::Postcondition, _, true) => field,
                    (Phase::Postcondition, NativeObservation::Post, false) => self.writes[field],
                    _ => return None,
                };
                (self.domains[coordinate] & !mask == 0).then_some(Operand::Field(coordinate))
            }
            _ => None,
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
fn verify(
    discriminator: usize,
    rounds: u64,
    cells: Buffer<Cell>,
    roots: &[Cell],
    (ir, variant, domain): (&NativeModelIr, &NativeVariantLayout, &Cell),
    ctx: &EvalContext<'_>,
) -> Attempt<Option<FiniteInductionObservation>> {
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
    for operation in &ir.operations {
        let relation = Relation::project(variant, domain, operation, ctx)?;
        for (_, source) in live() {
            ctx.bounds().poll()?;
            preservation_checks += 1;
            if operation.frame.is_empty() {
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
        variant,
        domains: domain,
        writes: &[],
        phase: Phase::Invariant,
    };
    for clause in &ir.invariants {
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
