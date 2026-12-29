// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-derived finite induction for a fixed scalar object.

use filament_exact::{NodeKey, Value};

use super::native_ir::{
    NativeClause, NativeExpression, NativeFrameAction, NativeFrameObject, NativeLiteral,
    NativeObservation, NativeOperation, NativeValueDomain, NativeVariantLayout,
};
use super::{check_model_bounds, EvalContext, ModelSystem};

type Mask = u64;
type Cell = Vec<Mask>;
type Alternatives = Vec<Cell>;

const MAX_FIELDS: usize = 64;
const MAX_ROOTS: usize = 64;
const MAX_TERMS: usize = 256;
const MAX_EXPRESSION_DEPTH: usize = 128;
const MAX_EXPRESSION_VISITS: usize = MAX_TERMS * MAX_EXPRESSION_DEPTH;
const VALUE_COUNT: u64 = u64::BITS as u64;

impl ModelSystem<'_> {
    /// Establish the selected invariant by finite induction over the original
    /// source subject. A false return delegates the request to exploration.
    #[must_use]
    pub fn proves_finite_induction(&self, invariant: &NodeKey, ctx: &EvalContext<'_>) -> bool {
        self.finite_induction(invariant, ctx).is_some()
    }

    fn finite_induction(&self, invariant: &NodeKey, ctx: &EvalContext<'_>) -> Option<()> {
        let value = ctx.bounds().limits();
        let default = fsl_foundation::setting::default_value_limits();
        let tasks = self.input.source?.checked().task_sets();
        if self.initial_domain
            || !self.initial_stages.is_empty()
            || !self.input.terminals.as_ref().ok()?.is_empty()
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
            return None;
        }
        check_model_bounds(self, crate::simulation::BOUND_POSITIONS, ctx).ok()?;
        let ir = self
            .native_model_ir(ctx, &mut || ctx.bounds().poll())
            .ok()??;
        let [object] = ir.layout.objects.as_slice() else {
            return None;
        };
        let [variant] = object.variants.as_slice() else {
            return None;
        };
        if variant.fields.is_empty()
            || variant.fields.len() > MAX_FIELDS
            || !self
                .model
                .members_declaring(&variant.declaration)?
                .relationships
                .is_empty()
            || !ir
                .invariants
                .iter()
                .any(|clause| &clause.identity == invariant)
        {
            return None;
        }
        let domain = variant
            .fields
            .iter()
            .map(|field| {
                (!field.optional)
                    .then(|| integer_domain(&field.domain))
                    .flatten()
            })
            .collect::<Option<Cell>>()?;
        let applications = self.applications.get(variant.effective.as_ref()?)?;
        if applications.len() != ir.operations.len() {
            return None;
        }
        let mut rules = Vec::new();
        let mut candidates = 0_u64;
        for operation in &ir.operations {
            ctx.bounds().poll().ok()?;
            let declaration = applications
                .iter()
                .find(|application| application.key == operation.declaration)?
                .declaration;
            let frame = declaration.effect();
            if !frame.creates.is_empty()
                || !frame.deletes.is_empty()
                || frame.deletes_receiver
                || !frame.deletes_arguments.is_empty()
                || !declaration.clock_parameters().is_empty()
                || declaration.clock_result()
                || frame.written_fields().any(|field| {
                    !variant
                        .fields
                        .iter()
                        .any(|native| &native.declaration == field)
                })
            {
                return None;
            }
            let relation = Relation::project(variant, &domain, operation)?;
            // One invocation and at most one candidate/result pair for each
            // possible frame valuation. Test the full domain, before guards.
            candidates = candidates.checked_add(1 + 2 * relation.candidates)?;
            rules.push(relation);
        }
        if candidates > self.limits.max_candidates {
            return None;
        }
        let invariant_view = ClauseView {
            variant,
            domains: &domain,
            writes: &[],
            phase: Phase::Invariant,
        };
        let mut forbidden = Vec::new();
        for clause in &ir.invariants {
            ctx.bounds().poll().ok()?;
            // An unrelated clause can have different receiver semantics. Keep
            // this fragment on the single checked context it projects.
            forbidden.push(invariant_view.project(clause, false)?);
        }
        let key = std::str::from_utf8(&object.identity.key).ok()?;
        let mut initial = self.generated_initial();
        let mut roots = Vec::new();
        while let Some(state) = initial.pull(ctx).transpose().ok()? {
            if roots.len() == MAX_ROOTS {
                return None;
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
                return None;
            }
            let state_object = state
                .populations
                .get(&object.identity.population)?
                .get(key)?;
            if state_object.type_identity != variant.declaration
                || state_object.fields.len() != variant.fields.len()
            {
                return None;
            }
            let values = variant.fields.iter().zip(&domain).map(|(field, allowed)| {
                let Value::Integer(integer) = &**state_object.fields.get(&field.declaration)?
                else {
                    return None;
                };
                let value = singleton(integer.to_u64()?)?;
                (*allowed & value != 0).then_some(value)
            });
            roots.push(values.collect::<Option<Cell>>()?);
        }
        if roots.is_empty() {
            return None;
        }
        for discriminator in 0..domain.len() {
            if let Some(true) = inductive(discriminator, &domain, &roots, &rules, &forbidden, ctx) {
                return Some(());
            }
            ctx.bounds().poll().ok()?;
        }
        None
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
    post: Vec<usize>,
    candidates: u64,
}

impl Relation {
    fn project(
        variant: &NativeVariantLayout,
        domains: &[Mask],
        operation: &NativeOperation,
    ) -> Option<Self> {
        if operation.receiver_variant != variant.declaration || !operation.parameters.is_empty() {
            return None;
        }
        let fields = domains.len();
        let mut post: Vec<_> = (0..fields).collect();
        let mut relation_domains = domains.to_vec();
        let mut candidates = 1_u64;
        for effect in &operation.frame {
            let NativeFrameAction::WriteField {
                object: NativeFrameObject::Fixed(0) | NativeFrameObject::Receiver(0),
                field,
                ..
            } = effect
            else {
                return None;
            };
            let field = variant
                .fields
                .iter()
                .position(|entry| entry.index == *field)?;
            if post[field] != field {
                return None;
            }
            post[field] = relation_domains.len();
            relation_domains.push(domains[field]);
            candidates = candidates.checked_mul(u64::from(domains[field].count_ones()))?;
        }
        if candidates > u64::MAX / 4 {
            return None;
        }
        let mut terms = vec![relation_domains.clone()];
        for (phase, clauses) in [
            (Phase::Precondition, &operation.preconditions),
            (Phase::Postcondition, &operation.postconditions),
        ] {
            let view = ClauseView {
                variant,
                domains: &relation_domains,
                writes: &post,
                phase,
            };
            for clause in clauses {
                terms = intersect(terms, view.project(clause, true)?)?;
            }
        }
        Some(Self {
            terms,
            post,
            candidates,
        })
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
    domains: &'a [Mask],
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
    fn project(&self, clause: &NativeClause, wanted: bool) -> Option<Alternatives> {
        if clause.locus.declaration != self.variant.declaration
            || clause
                .parameters
                .iter()
                .any(|parameter| parameter.name.as_deref() != Some("self"))
        {
            return None;
        }
        let mut remaining = MAX_EXPRESSION_VISITS;
        self.condition(clause, clause.root, wanted, 0, &mut remaining)
    }

    fn condition(
        &self,
        clause: &NativeClause,
        at: usize,
        wanted: bool,
        depth: usize,
        remaining: &mut usize,
    ) -> Option<Alternatives> {
        if depth == MAX_EXPRESSION_DEPTH {
            return None;
        }
        *remaining = remaining.checked_sub(1)?;
        use NativeExpression as Expr;
        let mut descend =
            |child, wanted| self.condition(clause, child, wanted, depth + 1, remaining);
        let node = clause.nodes.get(at)?;
        if node.domain != NativeValueDomain::Boolean {
            return None;
        }
        let (left, right, cmp) = match node.expression {
            Expr::Literal(NativeLiteral::Boolean(value)) => {
                return Some(if value == wanted {
                    vec![self.domains.to_vec()]
                } else {
                    Vec::new()
                });
            }
            Expr::Not(child) => return descend(child, !wanted),
            Expr::And(left, right) | Expr::Or(left, right) | Expr::Implies(left, right) => {
                let conjunction = matches!(node.expression, Expr::And(..)) == wanted;
                let left_wanted = wanted ^ matches!(node.expression, Expr::Implies(..));
                let (left, right) = (descend(left, left_wanted)?, descend(right, wanted)?);
                return if conjunction {
                    intersect(left, right)
                } else {
                    union(left, right)
                };
            }
            Expr::Equal(left, right) => (left, right, Comparison::Eq),
            Expr::NotEqual(left, right) => (left, right, Comparison::Ne),
            Expr::Less(left, right) => (left, right, Comparison::Lt),
            Expr::LessEqual(left, right) => (left, right, Comparison::Le),
            Expr::Greater(left, right) => (left, right, Comparison::Gt),
            Expr::GreaterEqual(left, right) => (left, right, Comparison::Ge),
            _ => return None,
        };
        let left = self.operand(clause, left, false, depth + 1)?;
        let right = self.operand(clause, right, false, depth + 1)?;
        let (field, literal, swapped) = match (left, right) {
            (Operand::Literal(left), Operand::Literal(right)) => {
                return Some(if cmp.test(left, right) == wanted {
                    vec![self.domains.to_vec()]
                } else {
                    Vec::new()
                });
            }
            (Operand::Field(field), Operand::Literal(literal)) => (field, literal, false),
            (Operand::Literal(literal), Operand::Field(field)) => (field, literal, true),
            _ => return None,
        };
        let allowed = *self.domains.get(field)?;
        // Equality assigning a value outside the written field's domain is
        // outside this fragment, even if the relation might then be empty.
        if field >= self.variant.fields.len()
            && matches!(cmp, Comparison::Eq)
            && allowed & singleton(literal)? == 0
        {
            return None;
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
            return Some(Vec::new());
        }
        let mut cell = self.domains.to_vec();
        cell[field] = mask;
        Some(vec![cell])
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

fn union(mut left: Alternatives, right: Alternatives) -> Option<Alternatives> {
    if left.len() + right.len() > MAX_TERMS {
        return None;
    }
    left.extend(right);
    Some(left)
}

fn intersect(left: Alternatives, right: Alternatives) -> Option<Alternatives> {
    let mut merged = Vec::new();
    for first in &left {
        for second in &right {
            let cell: Cell = first.iter().zip(second).map(|(a, b)| a & b).collect();
            if !cell.contains(&0) {
                if merged.len() == MAX_TERMS {
                    return None;
                }
                merged.push(cell);
            }
        }
    }
    Some(merged)
}

fn inductive(
    discriminator: usize,
    domains: &[Mask],
    roots: &[Cell],
    rules: &[Relation],
    forbidden: &[Alternatives],
    ctx: &EvalContext<'_>,
) -> Option<bool> {
    let mut cells = vec![vec![0; domains.len()]; VALUE_COUNT as usize];
    for root in roots {
        let cell = &mut cells[root[discriminator].trailing_zeros() as usize];
        for (slot, &value) in cell.iter_mut().zip(root) {
            *slot |= value;
        }
    }
    loop {
        let mut changed = false;
        for at in 0..cells.len() {
            ctx.bounds().poll().ok()?;
            let source = cells[at].clone();
            if source[discriminator] == 0 {
                continue;
            }
            if forbidden.iter().flatten().any(|bad| {
                source
                    .iter()
                    .zip(bad)
                    .all(|(mask, forbidden)| mask & forbidden != 0)
            }) {
                return Some(false);
            }
            for rule in rules {
                for term in &rule.terms {
                    let mut relation = term.clone();
                    for (slot, &allowed) in relation.iter_mut().zip(&source) {
                        *slot &= allowed;
                    }
                    if relation.contains(&0) {
                        continue;
                    }
                    let mut targets = relation[rule.post[discriminator]];
                    while targets != 0 {
                        let target = targets.trailing_zeros() as usize;
                        let target_bit = 1 << target;
                        targets &= !target_bit;
                        let cell = &mut cells[target];
                        for (field, slot) in cell.iter_mut().enumerate() {
                            let add = if field == discriminator {
                                target_bit
                            } else {
                                relation[rule.post[field]]
                            };
                            changed |= *slot & add != add;
                            *slot |= add;
                        }
                    }
                }
            }
        }
        if !changed {
            return Some(true);
        }
    }
}
